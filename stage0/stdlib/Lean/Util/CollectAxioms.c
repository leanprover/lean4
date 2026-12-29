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
lean_object* l_Lean_determineLakePath();
lean_object* l_Lean_instToJsonImport_toJson(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Json_mkObj(lean_object*);
lean_object* l_Lean_Json_compress(lean_object*);
lean_object* l_IO_Process_output(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* l_Lean_Json_parse(lean_object*);
lean_object* l_Lean_Name_fromJson_x3f(lean_object*);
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
lean_object* l_Lean_instFromJsonImport_fromJson(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Json_getStr_x3f(lean_object*);
lean_object* l_Lean_Json_getObjValD(lean_object*, lean_object*);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_importModules(lean_object*, lean_object*, uint32_t, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, uint8_t);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4_spec__7(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected JSON array, got '"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__0 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__0_value;
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__1 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_instFromJsonRequest_fromJson(lean_object*);
static const lean_closure_object l_Lean_CollectAxioms_instFromJsonRequest___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_CollectAxioms_instFromJsonRequest_fromJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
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
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_handleRequest(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_handleRequest___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn___closed__0_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn___closed__0_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn___closed__0_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn___closed__1_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn___closed__0_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2__value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn___closed__1_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn___closed__1_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolvedRef;
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4(lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported(lean_object*, lean_object*, uint8_t, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__2(lean_object*);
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
lean_object* v_k_84_; lean_object* v_v_85_; lean_object* v_l_86_; lean_object* v_r_87_; lean_object* v___x_89_; uint8_t v_isShared_90_; uint8_t v_isSharedCheck_741_; 
v_k_84_ = lean_ctor_get(v_t_83_, 1);
v_v_85_ = lean_ctor_get(v_t_83_, 2);
v_l_86_ = lean_ctor_get(v_t_83_, 3);
v_r_87_ = lean_ctor_get(v_t_83_, 4);
v_isSharedCheck_741_ = !lean_is_exclusive(v_t_83_);
if (v_isSharedCheck_741_ == 0)
{
lean_object* v_unused_742_; 
v_unused_742_ = lean_ctor_get(v_t_83_, 0);
lean_dec(v_unused_742_);
v___x_89_ = v_t_83_;
v_isShared_90_ = v_isSharedCheck_741_;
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
v_isShared_90_ = v_isSharedCheck_741_;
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
lean_object* v___x_109_; uint8_t v_isShared_110_; uint8_t v_isSharedCheck_171_; 
lean_inc(v_r_99_);
lean_inc(v_v_97_);
lean_inc(v_k_96_);
lean_inc(v_size_95_);
v_isSharedCheck_171_ = !lean_is_exclusive(v_r_87_);
if (v_isSharedCheck_171_ == 0)
{
lean_object* v_unused_172_; lean_object* v_unused_173_; lean_object* v_unused_174_; lean_object* v_unused_175_; lean_object* v_unused_176_; 
v_unused_172_ = lean_ctor_get(v_r_87_, 4);
lean_dec(v_unused_172_);
v_unused_173_ = lean_ctor_get(v_r_87_, 3);
lean_dec(v_unused_173_);
v_unused_174_ = lean_ctor_get(v_r_87_, 2);
lean_dec(v_unused_174_);
v_unused_175_ = lean_ctor_get(v_r_87_, 1);
lean_dec(v_unused_175_);
v_unused_176_ = lean_ctor_get(v_r_87_, 0);
lean_dec(v_unused_176_);
v___x_109_ = v_r_87_;
v_isShared_110_ = v_isSharedCheck_171_;
goto v_resetjp_108_;
}
else
{
lean_dec(v_r_87_);
v___x_109_ = lean_box(0);
v_isShared_110_ = v_isSharedCheck_171_;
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
lean_del_object(v___x_89_);
v___x_153_ = lean_nat_add(v___x_93_, v_size_94_);
v___x_154_ = lean_nat_add(v___x_153_, v_size_95_);
lean_dec(v_size_95_);
v___x_155_ = lean_nat_add(v___x_153_, v_size_111_);
lean_dec(v___x_153_);
lean_inc_ref(v_impl_92_);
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
lean_object* v_reuseFailAlloc_170_; 
v_reuseFailAlloc_170_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_170_, 0, v___x_155_);
lean_ctor_set(v_reuseFailAlloc_170_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_170_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_170_, 3, v_impl_92_);
lean_ctor_set(v_reuseFailAlloc_170_, 4, v_l_98_);
v___x_157_ = v_reuseFailAlloc_170_;
goto v_reusejp_156_;
}
v_reusejp_156_:
{
lean_object* v___x_159_; uint8_t v_isShared_160_; uint8_t v_isSharedCheck_164_; 
v_isSharedCheck_164_ = !lean_is_exclusive(v_impl_92_);
if (v_isSharedCheck_164_ == 0)
{
lean_object* v_unused_165_; lean_object* v_unused_166_; lean_object* v_unused_167_; lean_object* v_unused_168_; lean_object* v_unused_169_; 
v_unused_165_ = lean_ctor_get(v_impl_92_, 4);
lean_dec(v_unused_165_);
v_unused_166_ = lean_ctor_get(v_impl_92_, 3);
lean_dec(v_unused_166_);
v_unused_167_ = lean_ctor_get(v_impl_92_, 2);
lean_dec(v_unused_167_);
v_unused_168_ = lean_ctor_get(v_impl_92_, 1);
lean_dec(v_unused_168_);
v_unused_169_ = lean_ctor_get(v_impl_92_, 0);
lean_dec(v_unused_169_);
v___x_159_ = v_impl_92_;
v_isShared_160_ = v_isSharedCheck_164_;
goto v_resetjp_158_;
}
else
{
lean_dec(v_impl_92_);
v___x_159_ = lean_box(0);
v_isShared_160_ = v_isSharedCheck_164_;
goto v_resetjp_158_;
}
v_resetjp_158_:
{
lean_object* v___x_162_; 
if (v_isShared_160_ == 0)
{
lean_ctor_set(v___x_159_, 4, v_r_99_);
lean_ctor_set(v___x_159_, 3, v___x_157_);
lean_ctor_set(v___x_159_, 2, v_v_97_);
lean_ctor_set(v___x_159_, 1, v_k_96_);
lean_ctor_set(v___x_159_, 0, v___x_154_);
v___x_162_ = v___x_159_;
goto v_reusejp_161_;
}
else
{
lean_object* v_reuseFailAlloc_163_; 
v_reuseFailAlloc_163_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_163_, 0, v___x_154_);
lean_ctor_set(v_reuseFailAlloc_163_, 1, v_k_96_);
lean_ctor_set(v_reuseFailAlloc_163_, 2, v_v_97_);
lean_ctor_set(v_reuseFailAlloc_163_, 3, v___x_157_);
lean_ctor_set(v_reuseFailAlloc_163_, 4, v_r_99_);
v___x_162_ = v_reuseFailAlloc_163_;
goto v_reusejp_161_;
}
v_reusejp_161_:
{
return v___x_162_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_177_; lean_object* v___x_178_; lean_object* v___x_180_; 
v_size_177_ = lean_ctor_get(v_impl_92_, 0);
v___x_178_ = lean_nat_add(v___x_93_, v_size_177_);
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 3, v_impl_92_);
lean_ctor_set(v___x_89_, 0, v___x_178_);
v___x_180_ = v___x_89_;
goto v_reusejp_179_;
}
else
{
lean_object* v_reuseFailAlloc_181_; 
v_reuseFailAlloc_181_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_181_, 0, v___x_178_);
lean_ctor_set(v_reuseFailAlloc_181_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_181_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_181_, 3, v_impl_92_);
lean_ctor_set(v_reuseFailAlloc_181_, 4, v_r_87_);
v___x_180_ = v_reuseFailAlloc_181_;
goto v_reusejp_179_;
}
v_reusejp_179_:
{
return v___x_180_;
}
}
}
else
{
if (!lean_is_scalar(v_r_87_))
{
lean_object* v_l_182_; 
v_l_182_ = lean_ctor_get(v_r_87_, 3);
lean_inc(v_l_182_);
if (!lean_is_scalar(v_l_182_))
{
lean_object* v_r_183_; 
v_r_183_ = lean_ctor_get(v_r_87_, 4);
lean_inc(v_r_183_);
if (!lean_is_scalar(v_r_183_))
{
lean_object* v_size_184_; lean_object* v_k_185_; lean_object* v_v_186_; lean_object* v___x_188_; uint8_t v_isShared_189_; uint8_t v_isSharedCheck_199_; 
v_size_184_ = lean_ctor_get(v_r_87_, 0);
v_k_185_ = lean_ctor_get(v_r_87_, 1);
v_v_186_ = lean_ctor_get(v_r_87_, 2);
v_isSharedCheck_199_ = !lean_is_exclusive(v_r_87_);
if (v_isSharedCheck_199_ == 0)
{
lean_object* v_unused_200_; lean_object* v_unused_201_; 
v_unused_200_ = lean_ctor_get(v_r_87_, 4);
lean_dec(v_unused_200_);
v_unused_201_ = lean_ctor_get(v_r_87_, 3);
lean_dec(v_unused_201_);
v___x_188_ = v_r_87_;
v_isShared_189_ = v_isSharedCheck_199_;
goto v_resetjp_187_;
}
else
{
lean_inc(v_v_186_);
lean_inc(v_k_185_);
lean_inc(v_size_184_);
lean_dec(v_r_87_);
v___x_188_ = lean_box(0);
v_isShared_189_ = v_isSharedCheck_199_;
goto v_resetjp_187_;
}
v_resetjp_187_:
{
lean_object* v_size_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_194_; 
v_size_190_ = lean_ctor_get(v_l_182_, 0);
v___x_191_ = lean_nat_add(v___x_93_, v_size_184_);
lean_dec(v_size_184_);
v___x_192_ = lean_nat_add(v___x_93_, v_size_190_);
if (v_isShared_189_ == 0)
{
lean_ctor_set(v___x_188_, 4, v_l_182_);
lean_ctor_set(v___x_188_, 3, v_impl_92_);
lean_ctor_set(v___x_188_, 2, v_v_85_);
lean_ctor_set(v___x_188_, 1, v_k_84_);
lean_ctor_set(v___x_188_, 0, v___x_192_);
v___x_194_ = v___x_188_;
goto v_reusejp_193_;
}
else
{
lean_object* v_reuseFailAlloc_198_; 
v_reuseFailAlloc_198_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_198_, 0, v___x_192_);
lean_ctor_set(v_reuseFailAlloc_198_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_198_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_198_, 3, v_impl_92_);
lean_ctor_set(v_reuseFailAlloc_198_, 4, v_l_182_);
v___x_194_ = v_reuseFailAlloc_198_;
goto v_reusejp_193_;
}
v_reusejp_193_:
{
lean_object* v___x_196_; 
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v_r_183_);
lean_ctor_set(v___x_89_, 3, v___x_194_);
lean_ctor_set(v___x_89_, 2, v_v_186_);
lean_ctor_set(v___x_89_, 1, v_k_185_);
lean_ctor_set(v___x_89_, 0, v___x_191_);
v___x_196_ = v___x_89_;
goto v_reusejp_195_;
}
else
{
lean_object* v_reuseFailAlloc_197_; 
v_reuseFailAlloc_197_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_197_, 0, v___x_191_);
lean_ctor_set(v_reuseFailAlloc_197_, 1, v_k_185_);
lean_ctor_set(v_reuseFailAlloc_197_, 2, v_v_186_);
lean_ctor_set(v_reuseFailAlloc_197_, 3, v___x_194_);
lean_ctor_set(v_reuseFailAlloc_197_, 4, v_r_183_);
v___x_196_ = v_reuseFailAlloc_197_;
goto v_reusejp_195_;
}
v_reusejp_195_:
{
return v___x_196_;
}
}
}
}
else
{
lean_object* v_k_202_; lean_object* v_v_203_; lean_object* v___x_205_; uint8_t v_isShared_206_; uint8_t v_isSharedCheck_226_; 
v_k_202_ = lean_ctor_get(v_r_87_, 1);
v_v_203_ = lean_ctor_get(v_r_87_, 2);
v_isSharedCheck_226_ = !lean_is_exclusive(v_r_87_);
if (v_isSharedCheck_226_ == 0)
{
lean_object* v_unused_227_; lean_object* v_unused_228_; lean_object* v_unused_229_; 
v_unused_227_ = lean_ctor_get(v_r_87_, 4);
lean_dec(v_unused_227_);
v_unused_228_ = lean_ctor_get(v_r_87_, 3);
lean_dec(v_unused_228_);
v_unused_229_ = lean_ctor_get(v_r_87_, 0);
lean_dec(v_unused_229_);
v___x_205_ = v_r_87_;
v_isShared_206_ = v_isSharedCheck_226_;
goto v_resetjp_204_;
}
else
{
lean_inc(v_v_203_);
lean_inc(v_k_202_);
lean_dec(v_r_87_);
v___x_205_ = lean_box(0);
v_isShared_206_ = v_isSharedCheck_226_;
goto v_resetjp_204_;
}
v_resetjp_204_:
{
lean_object* v_k_207_; lean_object* v_v_208_; lean_object* v___x_210_; uint8_t v_isShared_211_; uint8_t v_isSharedCheck_222_; 
v_k_207_ = lean_ctor_get(v_l_182_, 1);
v_v_208_ = lean_ctor_get(v_l_182_, 2);
v_isSharedCheck_222_ = !lean_is_exclusive(v_l_182_);
if (v_isSharedCheck_222_ == 0)
{
lean_object* v_unused_223_; lean_object* v_unused_224_; lean_object* v_unused_225_; 
v_unused_223_ = lean_ctor_get(v_l_182_, 4);
lean_dec(v_unused_223_);
v_unused_224_ = lean_ctor_get(v_l_182_, 3);
lean_dec(v_unused_224_);
v_unused_225_ = lean_ctor_get(v_l_182_, 0);
lean_dec(v_unused_225_);
v___x_210_ = v_l_182_;
v_isShared_211_ = v_isSharedCheck_222_;
goto v_resetjp_209_;
}
else
{
lean_inc(v_v_208_);
lean_inc(v_k_207_);
lean_dec(v_l_182_);
v___x_210_ = lean_box(0);
v_isShared_211_ = v_isSharedCheck_222_;
goto v_resetjp_209_;
}
v_resetjp_209_:
{
lean_object* v___x_212_; lean_object* v___x_214_; 
v___x_212_ = lean_unsigned_to_nat(3u);
if (v_isShared_211_ == 0)
{
lean_ctor_set(v___x_210_, 4, v_r_183_);
lean_ctor_set(v___x_210_, 3, v_r_183_);
lean_ctor_set(v___x_210_, 2, v_v_85_);
lean_ctor_set(v___x_210_, 1, v_k_84_);
lean_ctor_set(v___x_210_, 0, v___x_93_);
v___x_214_ = v___x_210_;
goto v_reusejp_213_;
}
else
{
lean_object* v_reuseFailAlloc_221_; 
v_reuseFailAlloc_221_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_221_, 0, v___x_93_);
lean_ctor_set(v_reuseFailAlloc_221_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_221_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_221_, 3, v_r_183_);
lean_ctor_set(v_reuseFailAlloc_221_, 4, v_r_183_);
v___x_214_ = v_reuseFailAlloc_221_;
goto v_reusejp_213_;
}
v_reusejp_213_:
{
lean_object* v___x_216_; 
if (v_isShared_206_ == 0)
{
lean_ctor_set(v___x_205_, 3, v_r_183_);
lean_ctor_set(v___x_205_, 0, v___x_93_);
v___x_216_ = v___x_205_;
goto v_reusejp_215_;
}
else
{
lean_object* v_reuseFailAlloc_220_; 
v_reuseFailAlloc_220_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_220_, 0, v___x_93_);
lean_ctor_set(v_reuseFailAlloc_220_, 1, v_k_202_);
lean_ctor_set(v_reuseFailAlloc_220_, 2, v_v_203_);
lean_ctor_set(v_reuseFailAlloc_220_, 3, v_r_183_);
lean_ctor_set(v_reuseFailAlloc_220_, 4, v_r_183_);
v___x_216_ = v_reuseFailAlloc_220_;
goto v_reusejp_215_;
}
v_reusejp_215_:
{
lean_object* v___x_218_; 
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v___x_216_);
lean_ctor_set(v___x_89_, 3, v___x_214_);
lean_ctor_set(v___x_89_, 2, v_v_208_);
lean_ctor_set(v___x_89_, 1, v_k_207_);
lean_ctor_set(v___x_89_, 0, v___x_212_);
v___x_218_ = v___x_89_;
goto v_reusejp_217_;
}
else
{
lean_object* v_reuseFailAlloc_219_; 
v_reuseFailAlloc_219_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_219_, 0, v___x_212_);
lean_ctor_set(v_reuseFailAlloc_219_, 1, v_k_207_);
lean_ctor_set(v_reuseFailAlloc_219_, 2, v_v_208_);
lean_ctor_set(v_reuseFailAlloc_219_, 3, v___x_214_);
lean_ctor_set(v_reuseFailAlloc_219_, 4, v___x_216_);
v___x_218_ = v_reuseFailAlloc_219_;
goto v_reusejp_217_;
}
v_reusejp_217_:
{
return v___x_218_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_230_; 
v_r_230_ = lean_ctor_get(v_r_87_, 4);
lean_inc(v_r_230_);
if (!lean_is_scalar(v_r_230_))
{
lean_object* v_k_231_; lean_object* v_v_232_; lean_object* v___x_234_; uint8_t v_isShared_235_; uint8_t v_isSharedCheck_243_; 
v_k_231_ = lean_ctor_get(v_r_87_, 1);
v_v_232_ = lean_ctor_get(v_r_87_, 2);
v_isSharedCheck_243_ = !lean_is_exclusive(v_r_87_);
if (v_isSharedCheck_243_ == 0)
{
lean_object* v_unused_244_; lean_object* v_unused_245_; lean_object* v_unused_246_; 
v_unused_244_ = lean_ctor_get(v_r_87_, 4);
lean_dec(v_unused_244_);
v_unused_245_ = lean_ctor_get(v_r_87_, 3);
lean_dec(v_unused_245_);
v_unused_246_ = lean_ctor_get(v_r_87_, 0);
lean_dec(v_unused_246_);
v___x_234_ = v_r_87_;
v_isShared_235_ = v_isSharedCheck_243_;
goto v_resetjp_233_;
}
else
{
lean_inc(v_v_232_);
lean_inc(v_k_231_);
lean_dec(v_r_87_);
v___x_234_ = lean_box(0);
v_isShared_235_ = v_isSharedCheck_243_;
goto v_resetjp_233_;
}
v_resetjp_233_:
{
lean_object* v___x_236_; lean_object* v___x_238_; 
v___x_236_ = lean_unsigned_to_nat(3u);
if (v_isShared_235_ == 0)
{
lean_ctor_set(v___x_234_, 4, v_l_182_);
lean_ctor_set(v___x_234_, 2, v_v_85_);
lean_ctor_set(v___x_234_, 1, v_k_84_);
lean_ctor_set(v___x_234_, 0, v___x_93_);
v___x_238_ = v___x_234_;
goto v_reusejp_237_;
}
else
{
lean_object* v_reuseFailAlloc_242_; 
v_reuseFailAlloc_242_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_242_, 0, v___x_93_);
lean_ctor_set(v_reuseFailAlloc_242_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_242_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_242_, 3, v_l_182_);
lean_ctor_set(v_reuseFailAlloc_242_, 4, v_l_182_);
v___x_238_ = v_reuseFailAlloc_242_;
goto v_reusejp_237_;
}
v_reusejp_237_:
{
lean_object* v___x_240_; 
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v_r_230_);
lean_ctor_set(v___x_89_, 3, v___x_238_);
lean_ctor_set(v___x_89_, 2, v_v_232_);
lean_ctor_set(v___x_89_, 1, v_k_231_);
lean_ctor_set(v___x_89_, 0, v___x_236_);
v___x_240_ = v___x_89_;
goto v_reusejp_239_;
}
else
{
lean_object* v_reuseFailAlloc_241_; 
v_reuseFailAlloc_241_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_241_, 0, v___x_236_);
lean_ctor_set(v_reuseFailAlloc_241_, 1, v_k_231_);
lean_ctor_set(v_reuseFailAlloc_241_, 2, v_v_232_);
lean_ctor_set(v_reuseFailAlloc_241_, 3, v___x_238_);
lean_ctor_set(v_reuseFailAlloc_241_, 4, v_r_230_);
v___x_240_ = v_reuseFailAlloc_241_;
goto v_reusejp_239_;
}
v_reusejp_239_:
{
return v___x_240_;
}
}
}
}
else
{
lean_object* v_size_247_; lean_object* v_k_248_; lean_object* v_v_249_; lean_object* v___x_251_; uint8_t v_isShared_252_; uint8_t v_isSharedCheck_260_; 
v_size_247_ = lean_ctor_get(v_r_87_, 0);
v_k_248_ = lean_ctor_get(v_r_87_, 1);
v_v_249_ = lean_ctor_get(v_r_87_, 2);
v_isSharedCheck_260_ = !lean_is_exclusive(v_r_87_);
if (v_isSharedCheck_260_ == 0)
{
lean_object* v_unused_261_; lean_object* v_unused_262_; 
v_unused_261_ = lean_ctor_get(v_r_87_, 4);
lean_dec(v_unused_261_);
v_unused_262_ = lean_ctor_get(v_r_87_, 3);
lean_dec(v_unused_262_);
v___x_251_ = v_r_87_;
v_isShared_252_ = v_isSharedCheck_260_;
goto v_resetjp_250_;
}
else
{
lean_inc(v_v_249_);
lean_inc(v_k_248_);
lean_inc(v_size_247_);
lean_dec(v_r_87_);
v___x_251_ = lean_box(0);
v_isShared_252_ = v_isSharedCheck_260_;
goto v_resetjp_250_;
}
v_resetjp_250_:
{
lean_object* v___x_254_; 
if (v_isShared_252_ == 0)
{
lean_ctor_set(v___x_251_, 3, v_r_230_);
v___x_254_ = v___x_251_;
goto v_reusejp_253_;
}
else
{
lean_object* v_reuseFailAlloc_259_; 
v_reuseFailAlloc_259_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_259_, 0, v_size_247_);
lean_ctor_set(v_reuseFailAlloc_259_, 1, v_k_248_);
lean_ctor_set(v_reuseFailAlloc_259_, 2, v_v_249_);
lean_ctor_set(v_reuseFailAlloc_259_, 3, v_r_230_);
lean_ctor_set(v_reuseFailAlloc_259_, 4, v_r_230_);
v___x_254_ = v_reuseFailAlloc_259_;
goto v_reusejp_253_;
}
v_reusejp_253_:
{
lean_object* v___x_255_; lean_object* v___x_257_; 
v___x_255_ = lean_unsigned_to_nat(2u);
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v___x_254_);
lean_ctor_set(v___x_89_, 3, v_r_230_);
lean_ctor_set(v___x_89_, 0, v___x_255_);
v___x_257_ = v___x_89_;
goto v_reusejp_256_;
}
else
{
lean_object* v_reuseFailAlloc_258_; 
v_reuseFailAlloc_258_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_258_, 0, v___x_255_);
lean_ctor_set(v_reuseFailAlloc_258_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_258_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_258_, 3, v_r_230_);
lean_ctor_set(v_reuseFailAlloc_258_, 4, v___x_254_);
v___x_257_ = v_reuseFailAlloc_258_;
goto v_reusejp_256_;
}
v_reusejp_256_:
{
return v___x_257_;
}
}
}
}
}
}
else
{
lean_object* v___x_264_; 
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 3, v_r_87_);
lean_ctor_set(v___x_89_, 0, v___x_93_);
v___x_264_ = v___x_89_;
goto v_reusejp_263_;
}
else
{
lean_object* v_reuseFailAlloc_265_; 
v_reuseFailAlloc_265_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_265_, 0, v___x_93_);
lean_ctor_set(v_reuseFailAlloc_265_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_265_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_265_, 3, v_r_87_);
lean_ctor_set(v_reuseFailAlloc_265_, 4, v_r_87_);
v___x_264_ = v_reuseFailAlloc_265_;
goto v_reusejp_263_;
}
v_reusejp_263_:
{
return v___x_264_;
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
lean_object* v_size_266_; lean_object* v_k_267_; lean_object* v_v_268_; lean_object* v_l_269_; lean_object* v_r_270_; lean_object* v_size_271_; lean_object* v_k_272_; lean_object* v_v_273_; lean_object* v_l_274_; lean_object* v_r_275_; lean_object* v___x_276_; uint8_t v___x_277_; 
v_size_266_ = lean_ctor_get(v_l_86_, 0);
v_k_267_ = lean_ctor_get(v_l_86_, 1);
v_v_268_ = lean_ctor_get(v_l_86_, 2);
v_l_269_ = lean_ctor_get(v_l_86_, 3);
v_r_270_ = lean_ctor_get(v_l_86_, 4);
lean_inc(v_r_270_);
v_size_271_ = lean_ctor_get(v_r_87_, 0);
v_k_272_ = lean_ctor_get(v_r_87_, 1);
v_v_273_ = lean_ctor_get(v_r_87_, 2);
v_l_274_ = lean_ctor_get(v_r_87_, 3);
lean_inc(v_l_274_);
v_r_275_ = lean_ctor_get(v_r_87_, 4);
v___x_276_ = lean_unsigned_to_nat(1u);
v___x_277_ = lean_nat_dec_lt(v_size_266_, v_size_271_);
if (v___x_277_ == 0)
{
lean_object* v___x_279_; uint8_t v_isShared_280_; uint8_t v_isSharedCheck_413_; 
lean_inc(v_l_269_);
lean_inc(v_v_268_);
lean_inc(v_k_267_);
v_isSharedCheck_413_ = !lean_is_exclusive(v_l_86_);
if (v_isSharedCheck_413_ == 0)
{
lean_object* v_unused_414_; lean_object* v_unused_415_; lean_object* v_unused_416_; lean_object* v_unused_417_; lean_object* v_unused_418_; 
v_unused_414_ = lean_ctor_get(v_l_86_, 4);
lean_dec(v_unused_414_);
v_unused_415_ = lean_ctor_get(v_l_86_, 3);
lean_dec(v_unused_415_);
v_unused_416_ = lean_ctor_get(v_l_86_, 2);
lean_dec(v_unused_416_);
v_unused_417_ = lean_ctor_get(v_l_86_, 1);
lean_dec(v_unused_417_);
v_unused_418_ = lean_ctor_get(v_l_86_, 0);
lean_dec(v_unused_418_);
v___x_279_ = v_l_86_;
v_isShared_280_ = v_isSharedCheck_413_;
goto v_resetjp_278_;
}
else
{
lean_dec(v_l_86_);
v___x_279_ = lean_box(0);
v_isShared_280_ = v_isSharedCheck_413_;
goto v_resetjp_278_;
}
v_resetjp_278_:
{
lean_object* v___x_281_; lean_object* v_tree_282_; 
v___x_281_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_267_, v_v_268_, v_l_269_, v_r_270_);
v_tree_282_ = lean_ctor_get(v___x_281_, 2);
if (!lean_is_scalar(v_tree_282_))
{
lean_object* v_k_283_; lean_object* v_v_284_; lean_object* v_size_285_; lean_object* v___x_286_; lean_object* v___x_287_; uint8_t v___x_288_; 
lean_inc_ref(v_tree_282_);
v_k_283_ = lean_ctor_get(v___x_281_, 0);
lean_inc(v_k_283_);
v_v_284_ = lean_ctor_get(v___x_281_, 1);
lean_inc(v_v_284_);
lean_dec_ref(v___x_281_);
v_size_285_ = lean_ctor_get(v_tree_282_, 0);
v___x_286_ = lean_unsigned_to_nat(3u);
v___x_287_ = lean_nat_mul(v___x_286_, v_size_285_);
v___x_288_ = lean_nat_dec_lt(v___x_287_, v_size_271_);
lean_dec(v___x_287_);
if (v___x_288_ == 0)
{
lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_292_; 
lean_dec(v_l_274_);
v___x_289_ = lean_nat_add(v___x_276_, v_size_285_);
v___x_290_ = lean_nat_add(v___x_289_, v_size_271_);
lean_dec(v___x_289_);
if (v_isShared_280_ == 0)
{
lean_ctor_set(v___x_279_, 4, v_r_87_);
lean_ctor_set(v___x_279_, 3, v_tree_282_);
lean_ctor_set(v___x_279_, 2, v_v_284_);
lean_ctor_set(v___x_279_, 1, v_k_283_);
lean_ctor_set(v___x_279_, 0, v___x_290_);
v___x_292_ = v___x_279_;
goto v_reusejp_291_;
}
else
{
lean_object* v_reuseFailAlloc_293_; 
v_reuseFailAlloc_293_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_293_, 0, v___x_290_);
lean_ctor_set(v_reuseFailAlloc_293_, 1, v_k_283_);
lean_ctor_set(v_reuseFailAlloc_293_, 2, v_v_284_);
lean_ctor_set(v_reuseFailAlloc_293_, 3, v_tree_282_);
lean_ctor_set(v_reuseFailAlloc_293_, 4, v_r_87_);
v___x_292_ = v_reuseFailAlloc_293_;
goto v_reusejp_291_;
}
v_reusejp_291_:
{
return v___x_292_;
}
}
else
{
lean_object* v___x_295_; uint8_t v_isShared_296_; uint8_t v_isSharedCheck_348_; 
lean_inc(v_r_275_);
lean_inc(v_v_273_);
lean_inc(v_k_272_);
lean_inc(v_size_271_);
v_isSharedCheck_348_ = !lean_is_exclusive(v_r_87_);
if (v_isSharedCheck_348_ == 0)
{
lean_object* v_unused_349_; lean_object* v_unused_350_; lean_object* v_unused_351_; lean_object* v_unused_352_; lean_object* v_unused_353_; 
v_unused_349_ = lean_ctor_get(v_r_87_, 4);
lean_dec(v_unused_349_);
v_unused_350_ = lean_ctor_get(v_r_87_, 3);
lean_dec(v_unused_350_);
v_unused_351_ = lean_ctor_get(v_r_87_, 2);
lean_dec(v_unused_351_);
v_unused_352_ = lean_ctor_get(v_r_87_, 1);
lean_dec(v_unused_352_);
v_unused_353_ = lean_ctor_get(v_r_87_, 0);
lean_dec(v_unused_353_);
v___x_295_ = v_r_87_;
v_isShared_296_ = v_isSharedCheck_348_;
goto v_resetjp_294_;
}
else
{
lean_dec(v_r_87_);
v___x_295_ = lean_box(0);
v_isShared_296_ = v_isSharedCheck_348_;
goto v_resetjp_294_;
}
v_resetjp_294_:
{
lean_object* v_size_297_; lean_object* v_k_298_; lean_object* v_v_299_; lean_object* v_l_300_; lean_object* v_r_301_; lean_object* v_size_302_; lean_object* v___x_303_; lean_object* v___x_304_; uint8_t v___x_305_; 
v_size_297_ = lean_ctor_get(v_l_274_, 0);
v_k_298_ = lean_ctor_get(v_l_274_, 1);
v_v_299_ = lean_ctor_get(v_l_274_, 2);
v_l_300_ = lean_ctor_get(v_l_274_, 3);
v_r_301_ = lean_ctor_get(v_l_274_, 4);
v_size_302_ = lean_ctor_get(v_r_275_, 0);
v___x_303_ = lean_unsigned_to_nat(2u);
v___x_304_ = lean_nat_mul(v___x_303_, v_size_302_);
v___x_305_ = lean_nat_dec_lt(v_size_297_, v___x_304_);
lean_dec(v___x_304_);
if (v___x_305_ == 0)
{
lean_object* v___x_307_; uint8_t v_isShared_308_; uint8_t v_isSharedCheck_333_; 
lean_inc(v_r_301_);
lean_inc(v_l_300_);
lean_inc(v_v_299_);
lean_inc(v_k_298_);
v_isSharedCheck_333_ = !lean_is_exclusive(v_l_274_);
if (v_isSharedCheck_333_ == 0)
{
lean_object* v_unused_334_; lean_object* v_unused_335_; lean_object* v_unused_336_; lean_object* v_unused_337_; lean_object* v_unused_338_; 
v_unused_334_ = lean_ctor_get(v_l_274_, 4);
lean_dec(v_unused_334_);
v_unused_335_ = lean_ctor_get(v_l_274_, 3);
lean_dec(v_unused_335_);
v_unused_336_ = lean_ctor_get(v_l_274_, 2);
lean_dec(v_unused_336_);
v_unused_337_ = lean_ctor_get(v_l_274_, 1);
lean_dec(v_unused_337_);
v_unused_338_ = lean_ctor_get(v_l_274_, 0);
lean_dec(v_unused_338_);
v___x_307_ = v_l_274_;
v_isShared_308_ = v_isSharedCheck_333_;
goto v_resetjp_306_;
}
else
{
lean_dec(v_l_274_);
v___x_307_ = lean_box(0);
v_isShared_308_ = v_isSharedCheck_333_;
goto v_resetjp_306_;
}
v_resetjp_306_:
{
lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___y_312_; lean_object* v___y_313_; lean_object* v___y_314_; lean_object* v___y_323_; 
v___x_309_ = lean_nat_add(v___x_276_, v_size_285_);
v___x_310_ = lean_nat_add(v___x_309_, v_size_271_);
lean_dec(v_size_271_);
if (!lean_is_scalar(v_l_300_))
{
lean_object* v_size_331_; 
v_size_331_ = lean_ctor_get(v_l_300_, 0);
lean_inc(v_size_331_);
v___y_323_ = v_size_331_;
goto v___jp_322_;
}
else
{
lean_object* v___x_332_; 
v___x_332_ = lean_unsigned_to_nat(0u);
v___y_323_ = v___x_332_;
goto v___jp_322_;
}
v___jp_311_:
{
lean_object* v___x_315_; lean_object* v___x_317_; 
v___x_315_ = lean_nat_add(v___y_312_, v___y_314_);
lean_dec(v___y_314_);
lean_dec(v___y_312_);
if (v_isShared_308_ == 0)
{
lean_ctor_set(v___x_307_, 4, v_r_275_);
lean_ctor_set(v___x_307_, 3, v_r_301_);
lean_ctor_set(v___x_307_, 2, v_v_273_);
lean_ctor_set(v___x_307_, 1, v_k_272_);
lean_ctor_set(v___x_307_, 0, v___x_315_);
v___x_317_ = v___x_307_;
goto v_reusejp_316_;
}
else
{
lean_object* v_reuseFailAlloc_321_; 
v_reuseFailAlloc_321_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_321_, 0, v___x_315_);
lean_ctor_set(v_reuseFailAlloc_321_, 1, v_k_272_);
lean_ctor_set(v_reuseFailAlloc_321_, 2, v_v_273_);
lean_ctor_set(v_reuseFailAlloc_321_, 3, v_r_301_);
lean_ctor_set(v_reuseFailAlloc_321_, 4, v_r_275_);
v___x_317_ = v_reuseFailAlloc_321_;
goto v_reusejp_316_;
}
v_reusejp_316_:
{
lean_object* v___x_319_; 
if (v_isShared_296_ == 0)
{
lean_ctor_set(v___x_295_, 4, v___x_317_);
lean_ctor_set(v___x_295_, 3, v___y_313_);
lean_ctor_set(v___x_295_, 2, v_v_299_);
lean_ctor_set(v___x_295_, 1, v_k_298_);
lean_ctor_set(v___x_295_, 0, v___x_310_);
v___x_319_ = v___x_295_;
goto v_reusejp_318_;
}
else
{
lean_object* v_reuseFailAlloc_320_; 
v_reuseFailAlloc_320_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_320_, 0, v___x_310_);
lean_ctor_set(v_reuseFailAlloc_320_, 1, v_k_298_);
lean_ctor_set(v_reuseFailAlloc_320_, 2, v_v_299_);
lean_ctor_set(v_reuseFailAlloc_320_, 3, v___y_313_);
lean_ctor_set(v_reuseFailAlloc_320_, 4, v___x_317_);
v___x_319_ = v_reuseFailAlloc_320_;
goto v_reusejp_318_;
}
v_reusejp_318_:
{
return v___x_319_;
}
}
}
v___jp_322_:
{
lean_object* v___x_324_; lean_object* v___x_326_; 
v___x_324_ = lean_nat_add(v___x_309_, v___y_323_);
lean_dec(v___y_323_);
lean_dec(v___x_309_);
if (v_isShared_280_ == 0)
{
lean_ctor_set(v___x_279_, 4, v_l_300_);
lean_ctor_set(v___x_279_, 3, v_tree_282_);
lean_ctor_set(v___x_279_, 2, v_v_284_);
lean_ctor_set(v___x_279_, 1, v_k_283_);
lean_ctor_set(v___x_279_, 0, v___x_324_);
v___x_326_ = v___x_279_;
goto v_reusejp_325_;
}
else
{
lean_object* v_reuseFailAlloc_330_; 
v_reuseFailAlloc_330_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_330_, 0, v___x_324_);
lean_ctor_set(v_reuseFailAlloc_330_, 1, v_k_283_);
lean_ctor_set(v_reuseFailAlloc_330_, 2, v_v_284_);
lean_ctor_set(v_reuseFailAlloc_330_, 3, v_tree_282_);
lean_ctor_set(v_reuseFailAlloc_330_, 4, v_l_300_);
v___x_326_ = v_reuseFailAlloc_330_;
goto v_reusejp_325_;
}
v_reusejp_325_:
{
lean_object* v___x_327_; 
v___x_327_ = lean_nat_add(v___x_276_, v_size_302_);
if (!lean_is_scalar(v_r_301_))
{
lean_object* v_size_328_; 
v_size_328_ = lean_ctor_get(v_r_301_, 0);
lean_inc(v_size_328_);
v___y_312_ = v___x_327_;
v___y_313_ = v___x_326_;
v___y_314_ = v_size_328_;
goto v___jp_311_;
}
else
{
lean_object* v___x_329_; 
v___x_329_ = lean_unsigned_to_nat(0u);
v___y_312_ = v___x_327_;
v___y_313_ = v___x_326_;
v___y_314_ = v___x_329_;
goto v___jp_311_;
}
}
}
}
}
else
{
lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_343_; 
v___x_339_ = lean_nat_add(v___x_276_, v_size_285_);
v___x_340_ = lean_nat_add(v___x_339_, v_size_271_);
lean_dec(v_size_271_);
v___x_341_ = lean_nat_add(v___x_339_, v_size_297_);
lean_dec(v___x_339_);
if (v_isShared_296_ == 0)
{
lean_ctor_set(v___x_295_, 4, v_l_274_);
lean_ctor_set(v___x_295_, 3, v_tree_282_);
lean_ctor_set(v___x_295_, 2, v_v_284_);
lean_ctor_set(v___x_295_, 1, v_k_283_);
lean_ctor_set(v___x_295_, 0, v___x_341_);
v___x_343_ = v___x_295_;
goto v_reusejp_342_;
}
else
{
lean_object* v_reuseFailAlloc_347_; 
v_reuseFailAlloc_347_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_347_, 0, v___x_341_);
lean_ctor_set(v_reuseFailAlloc_347_, 1, v_k_283_);
lean_ctor_set(v_reuseFailAlloc_347_, 2, v_v_284_);
lean_ctor_set(v_reuseFailAlloc_347_, 3, v_tree_282_);
lean_ctor_set(v_reuseFailAlloc_347_, 4, v_l_274_);
v___x_343_ = v_reuseFailAlloc_347_;
goto v_reusejp_342_;
}
v_reusejp_342_:
{
lean_object* v___x_345_; 
if (v_isShared_280_ == 0)
{
lean_ctor_set(v___x_279_, 4, v_r_275_);
lean_ctor_set(v___x_279_, 3, v___x_343_);
lean_ctor_set(v___x_279_, 2, v_v_273_);
lean_ctor_set(v___x_279_, 1, v_k_272_);
lean_ctor_set(v___x_279_, 0, v___x_340_);
v___x_345_ = v___x_279_;
goto v_reusejp_344_;
}
else
{
lean_object* v_reuseFailAlloc_346_; 
v_reuseFailAlloc_346_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_346_, 0, v___x_340_);
lean_ctor_set(v_reuseFailAlloc_346_, 1, v_k_272_);
lean_ctor_set(v_reuseFailAlloc_346_, 2, v_v_273_);
lean_ctor_set(v_reuseFailAlloc_346_, 3, v___x_343_);
lean_ctor_set(v_reuseFailAlloc_346_, 4, v_r_275_);
v___x_345_ = v_reuseFailAlloc_346_;
goto v_reusejp_344_;
}
v_reusejp_344_:
{
return v___x_345_;
}
}
}
}
}
}
else
{
lean_object* v___x_355_; uint8_t v_isShared_356_; uint8_t v_isSharedCheck_407_; 
lean_inc(v_r_275_);
lean_inc(v_v_273_);
lean_inc(v_k_272_);
lean_inc(v_size_271_);
v_isSharedCheck_407_ = !lean_is_exclusive(v_r_87_);
if (v_isSharedCheck_407_ == 0)
{
lean_object* v_unused_408_; lean_object* v_unused_409_; lean_object* v_unused_410_; lean_object* v_unused_411_; lean_object* v_unused_412_; 
v_unused_408_ = lean_ctor_get(v_r_87_, 4);
lean_dec(v_unused_408_);
v_unused_409_ = lean_ctor_get(v_r_87_, 3);
lean_dec(v_unused_409_);
v_unused_410_ = lean_ctor_get(v_r_87_, 2);
lean_dec(v_unused_410_);
v_unused_411_ = lean_ctor_get(v_r_87_, 1);
lean_dec(v_unused_411_);
v_unused_412_ = lean_ctor_get(v_r_87_, 0);
lean_dec(v_unused_412_);
v___x_355_ = v_r_87_;
v_isShared_356_ = v_isSharedCheck_407_;
goto v_resetjp_354_;
}
else
{
lean_dec(v_r_87_);
v___x_355_ = lean_box(0);
v_isShared_356_ = v_isSharedCheck_407_;
goto v_resetjp_354_;
}
v_resetjp_354_:
{
if (!lean_is_scalar(v_l_274_))
{
if (!lean_is_scalar(v_r_275_))
{
lean_object* v_k_357_; lean_object* v_v_358_; lean_object* v_size_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_363_; 
lean_inc(v_tree_282_);
v_k_357_ = lean_ctor_get(v___x_281_, 0);
lean_inc(v_k_357_);
v_v_358_ = lean_ctor_get(v___x_281_, 1);
lean_inc(v_v_358_);
lean_dec_ref(v___x_281_);
v_size_359_ = lean_ctor_get(v_l_274_, 0);
v___x_360_ = lean_nat_add(v___x_276_, v_size_271_);
lean_dec(v_size_271_);
v___x_361_ = lean_nat_add(v___x_276_, v_size_359_);
if (v_isShared_356_ == 0)
{
lean_ctor_set(v___x_355_, 4, v_l_274_);
lean_ctor_set(v___x_355_, 3, v_tree_282_);
lean_ctor_set(v___x_355_, 2, v_v_358_);
lean_ctor_set(v___x_355_, 1, v_k_357_);
lean_ctor_set(v___x_355_, 0, v___x_361_);
v___x_363_ = v___x_355_;
goto v_reusejp_362_;
}
else
{
lean_object* v_reuseFailAlloc_367_; 
v_reuseFailAlloc_367_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_367_, 0, v___x_361_);
lean_ctor_set(v_reuseFailAlloc_367_, 1, v_k_357_);
lean_ctor_set(v_reuseFailAlloc_367_, 2, v_v_358_);
lean_ctor_set(v_reuseFailAlloc_367_, 3, v_tree_282_);
lean_ctor_set(v_reuseFailAlloc_367_, 4, v_l_274_);
v___x_363_ = v_reuseFailAlloc_367_;
goto v_reusejp_362_;
}
v_reusejp_362_:
{
lean_object* v___x_365_; 
if (v_isShared_280_ == 0)
{
lean_ctor_set(v___x_279_, 4, v_r_275_);
lean_ctor_set(v___x_279_, 3, v___x_363_);
lean_ctor_set(v___x_279_, 2, v_v_273_);
lean_ctor_set(v___x_279_, 1, v_k_272_);
lean_ctor_set(v___x_279_, 0, v___x_360_);
v___x_365_ = v___x_279_;
goto v_reusejp_364_;
}
else
{
lean_object* v_reuseFailAlloc_366_; 
v_reuseFailAlloc_366_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_366_, 0, v___x_360_);
lean_ctor_set(v_reuseFailAlloc_366_, 1, v_k_272_);
lean_ctor_set(v_reuseFailAlloc_366_, 2, v_v_273_);
lean_ctor_set(v_reuseFailAlloc_366_, 3, v___x_363_);
lean_ctor_set(v_reuseFailAlloc_366_, 4, v_r_275_);
v___x_365_ = v_reuseFailAlloc_366_;
goto v_reusejp_364_;
}
v_reusejp_364_:
{
return v___x_365_;
}
}
}
else
{
lean_object* v_k_368_; lean_object* v_v_369_; lean_object* v_k_370_; lean_object* v_v_371_; lean_object* v___x_373_; uint8_t v_isShared_374_; uint8_t v_isSharedCheck_385_; 
lean_dec(v_size_271_);
v_k_368_ = lean_ctor_get(v___x_281_, 0);
lean_inc(v_k_368_);
v_v_369_ = lean_ctor_get(v___x_281_, 1);
lean_inc(v_v_369_);
lean_dec_ref(v___x_281_);
v_k_370_ = lean_ctor_get(v_l_274_, 1);
v_v_371_ = lean_ctor_get(v_l_274_, 2);
v_isSharedCheck_385_ = !lean_is_exclusive(v_l_274_);
if (v_isSharedCheck_385_ == 0)
{
lean_object* v_unused_386_; lean_object* v_unused_387_; lean_object* v_unused_388_; 
v_unused_386_ = lean_ctor_get(v_l_274_, 4);
lean_dec(v_unused_386_);
v_unused_387_ = lean_ctor_get(v_l_274_, 3);
lean_dec(v_unused_387_);
v_unused_388_ = lean_ctor_get(v_l_274_, 0);
lean_dec(v_unused_388_);
v___x_373_ = v_l_274_;
v_isShared_374_ = v_isSharedCheck_385_;
goto v_resetjp_372_;
}
else
{
lean_inc(v_v_371_);
lean_inc(v_k_370_);
lean_dec(v_l_274_);
v___x_373_ = lean_box(0);
v_isShared_374_ = v_isSharedCheck_385_;
goto v_resetjp_372_;
}
v_resetjp_372_:
{
lean_object* v___x_375_; lean_object* v___x_377_; 
v___x_375_ = lean_unsigned_to_nat(3u);
if (v_isShared_374_ == 0)
{
lean_ctor_set(v___x_373_, 4, v_r_275_);
lean_ctor_set(v___x_373_, 3, v_r_275_);
lean_ctor_set(v___x_373_, 2, v_v_369_);
lean_ctor_set(v___x_373_, 1, v_k_368_);
lean_ctor_set(v___x_373_, 0, v___x_276_);
v___x_377_ = v___x_373_;
goto v_reusejp_376_;
}
else
{
lean_object* v_reuseFailAlloc_384_; 
v_reuseFailAlloc_384_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_384_, 0, v___x_276_);
lean_ctor_set(v_reuseFailAlloc_384_, 1, v_k_368_);
lean_ctor_set(v_reuseFailAlloc_384_, 2, v_v_369_);
lean_ctor_set(v_reuseFailAlloc_384_, 3, v_r_275_);
lean_ctor_set(v_reuseFailAlloc_384_, 4, v_r_275_);
v___x_377_ = v_reuseFailAlloc_384_;
goto v_reusejp_376_;
}
v_reusejp_376_:
{
lean_object* v___x_379_; 
if (v_isShared_356_ == 0)
{
lean_ctor_set(v___x_355_, 3, v_r_275_);
lean_ctor_set(v___x_355_, 0, v___x_276_);
v___x_379_ = v___x_355_;
goto v_reusejp_378_;
}
else
{
lean_object* v_reuseFailAlloc_383_; 
v_reuseFailAlloc_383_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_383_, 0, v___x_276_);
lean_ctor_set(v_reuseFailAlloc_383_, 1, v_k_272_);
lean_ctor_set(v_reuseFailAlloc_383_, 2, v_v_273_);
lean_ctor_set(v_reuseFailAlloc_383_, 3, v_r_275_);
lean_ctor_set(v_reuseFailAlloc_383_, 4, v_r_275_);
v___x_379_ = v_reuseFailAlloc_383_;
goto v_reusejp_378_;
}
v_reusejp_378_:
{
lean_object* v___x_381_; 
if (v_isShared_280_ == 0)
{
lean_ctor_set(v___x_279_, 4, v___x_379_);
lean_ctor_set(v___x_279_, 3, v___x_377_);
lean_ctor_set(v___x_279_, 2, v_v_371_);
lean_ctor_set(v___x_279_, 1, v_k_370_);
lean_ctor_set(v___x_279_, 0, v___x_375_);
v___x_381_ = v___x_279_;
goto v_reusejp_380_;
}
else
{
lean_object* v_reuseFailAlloc_382_; 
v_reuseFailAlloc_382_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_382_, 0, v___x_375_);
lean_ctor_set(v_reuseFailAlloc_382_, 1, v_k_370_);
lean_ctor_set(v_reuseFailAlloc_382_, 2, v_v_371_);
lean_ctor_set(v_reuseFailAlloc_382_, 3, v___x_377_);
lean_ctor_set(v_reuseFailAlloc_382_, 4, v___x_379_);
v___x_381_ = v_reuseFailAlloc_382_;
goto v_reusejp_380_;
}
v_reusejp_380_:
{
return v___x_381_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_275_))
{
lean_object* v_k_389_; lean_object* v_v_390_; lean_object* v___x_391_; lean_object* v___x_393_; 
lean_dec(v_size_271_);
v_k_389_ = lean_ctor_get(v___x_281_, 0);
lean_inc(v_k_389_);
v_v_390_ = lean_ctor_get(v___x_281_, 1);
lean_inc(v_v_390_);
lean_dec_ref(v___x_281_);
v___x_391_ = lean_unsigned_to_nat(3u);
if (v_isShared_356_ == 0)
{
lean_ctor_set(v___x_355_, 4, v_l_274_);
lean_ctor_set(v___x_355_, 2, v_v_390_);
lean_ctor_set(v___x_355_, 1, v_k_389_);
lean_ctor_set(v___x_355_, 0, v___x_276_);
v___x_393_ = v___x_355_;
goto v_reusejp_392_;
}
else
{
lean_object* v_reuseFailAlloc_397_; 
v_reuseFailAlloc_397_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_397_, 0, v___x_276_);
lean_ctor_set(v_reuseFailAlloc_397_, 1, v_k_389_);
lean_ctor_set(v_reuseFailAlloc_397_, 2, v_v_390_);
lean_ctor_set(v_reuseFailAlloc_397_, 3, v_l_274_);
lean_ctor_set(v_reuseFailAlloc_397_, 4, v_l_274_);
v___x_393_ = v_reuseFailAlloc_397_;
goto v_reusejp_392_;
}
v_reusejp_392_:
{
lean_object* v___x_395_; 
if (v_isShared_280_ == 0)
{
lean_ctor_set(v___x_279_, 4, v_r_275_);
lean_ctor_set(v___x_279_, 3, v___x_393_);
lean_ctor_set(v___x_279_, 2, v_v_273_);
lean_ctor_set(v___x_279_, 1, v_k_272_);
lean_ctor_set(v___x_279_, 0, v___x_391_);
v___x_395_ = v___x_279_;
goto v_reusejp_394_;
}
else
{
lean_object* v_reuseFailAlloc_396_; 
v_reuseFailAlloc_396_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_396_, 0, v___x_391_);
lean_ctor_set(v_reuseFailAlloc_396_, 1, v_k_272_);
lean_ctor_set(v_reuseFailAlloc_396_, 2, v_v_273_);
lean_ctor_set(v_reuseFailAlloc_396_, 3, v___x_393_);
lean_ctor_set(v_reuseFailAlloc_396_, 4, v_r_275_);
v___x_395_ = v_reuseFailAlloc_396_;
goto v_reusejp_394_;
}
v_reusejp_394_:
{
return v___x_395_;
}
}
}
else
{
lean_object* v_k_398_; lean_object* v_v_399_; lean_object* v___x_401_; 
v_k_398_ = lean_ctor_get(v___x_281_, 0);
lean_inc(v_k_398_);
v_v_399_ = lean_ctor_get(v___x_281_, 1);
lean_inc(v_v_399_);
lean_dec_ref(v___x_281_);
if (v_isShared_356_ == 0)
{
lean_ctor_set(v___x_355_, 3, v_r_275_);
v___x_401_ = v___x_355_;
goto v_reusejp_400_;
}
else
{
lean_object* v_reuseFailAlloc_406_; 
v_reuseFailAlloc_406_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_406_, 0, v_size_271_);
lean_ctor_set(v_reuseFailAlloc_406_, 1, v_k_272_);
lean_ctor_set(v_reuseFailAlloc_406_, 2, v_v_273_);
lean_ctor_set(v_reuseFailAlloc_406_, 3, v_r_275_);
lean_ctor_set(v_reuseFailAlloc_406_, 4, v_r_275_);
v___x_401_ = v_reuseFailAlloc_406_;
goto v_reusejp_400_;
}
v_reusejp_400_:
{
lean_object* v___x_402_; lean_object* v___x_404_; 
v___x_402_ = lean_unsigned_to_nat(2u);
if (v_isShared_280_ == 0)
{
lean_ctor_set(v___x_279_, 4, v___x_401_);
lean_ctor_set(v___x_279_, 3, v_r_275_);
lean_ctor_set(v___x_279_, 2, v_v_399_);
lean_ctor_set(v___x_279_, 1, v_k_398_);
lean_ctor_set(v___x_279_, 0, v___x_402_);
v___x_404_ = v___x_279_;
goto v_reusejp_403_;
}
else
{
lean_object* v_reuseFailAlloc_405_; 
v_reuseFailAlloc_405_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_405_, 0, v___x_402_);
lean_ctor_set(v_reuseFailAlloc_405_, 1, v_k_398_);
lean_ctor_set(v_reuseFailAlloc_405_, 2, v_v_399_);
lean_ctor_set(v_reuseFailAlloc_405_, 3, v_r_275_);
lean_ctor_set(v_reuseFailAlloc_405_, 4, v___x_401_);
v___x_404_ = v_reuseFailAlloc_405_;
goto v_reusejp_403_;
}
v_reusejp_403_:
{
return v___x_404_;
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
lean_object* v___x_420_; uint8_t v_isShared_421_; uint8_t v_isSharedCheck_571_; 
lean_inc(v_r_275_);
lean_inc(v_v_273_);
lean_inc(v_k_272_);
v_isSharedCheck_571_ = !lean_is_exclusive(v_r_87_);
if (v_isSharedCheck_571_ == 0)
{
lean_object* v_unused_572_; lean_object* v_unused_573_; lean_object* v_unused_574_; lean_object* v_unused_575_; lean_object* v_unused_576_; 
v_unused_572_ = lean_ctor_get(v_r_87_, 4);
lean_dec(v_unused_572_);
v_unused_573_ = lean_ctor_get(v_r_87_, 3);
lean_dec(v_unused_573_);
v_unused_574_ = lean_ctor_get(v_r_87_, 2);
lean_dec(v_unused_574_);
v_unused_575_ = lean_ctor_get(v_r_87_, 1);
lean_dec(v_unused_575_);
v_unused_576_ = lean_ctor_get(v_r_87_, 0);
lean_dec(v_unused_576_);
v___x_420_ = v_r_87_;
v_isShared_421_ = v_isSharedCheck_571_;
goto v_resetjp_419_;
}
else
{
lean_dec(v_r_87_);
v___x_420_ = lean_box(0);
v_isShared_421_ = v_isSharedCheck_571_;
goto v_resetjp_419_;
}
v_resetjp_419_:
{
lean_object* v___x_422_; lean_object* v_tree_423_; 
v___x_422_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_272_, v_v_273_, v_l_274_, v_r_275_);
v_tree_423_ = lean_ctor_get(v___x_422_, 2);
lean_inc(v_tree_423_);
if (!lean_is_scalar(v_tree_423_))
{
lean_object* v_k_424_; lean_object* v_v_425_; lean_object* v_size_426_; lean_object* v___x_427_; lean_object* v___x_428_; uint8_t v___x_429_; 
v_k_424_ = lean_ctor_get(v___x_422_, 0);
lean_inc(v_k_424_);
v_v_425_ = lean_ctor_get(v___x_422_, 1);
lean_inc(v_v_425_);
lean_dec_ref(v___x_422_);
v_size_426_ = lean_ctor_get(v_tree_423_, 0);
v___x_427_ = lean_unsigned_to_nat(3u);
v___x_428_ = lean_nat_mul(v___x_427_, v_size_426_);
v___x_429_ = lean_nat_dec_lt(v___x_428_, v_size_266_);
lean_dec(v___x_428_);
if (v___x_429_ == 0)
{
lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_433_; 
lean_dec(v_r_270_);
v___x_430_ = lean_nat_add(v___x_276_, v_size_266_);
v___x_431_ = lean_nat_add(v___x_430_, v_size_426_);
lean_dec(v___x_430_);
if (v_isShared_421_ == 0)
{
lean_ctor_set(v___x_420_, 4, v_tree_423_);
lean_ctor_set(v___x_420_, 3, v_l_86_);
lean_ctor_set(v___x_420_, 2, v_v_425_);
lean_ctor_set(v___x_420_, 1, v_k_424_);
lean_ctor_set(v___x_420_, 0, v___x_431_);
v___x_433_ = v___x_420_;
goto v_reusejp_432_;
}
else
{
lean_object* v_reuseFailAlloc_434_; 
v_reuseFailAlloc_434_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_434_, 0, v___x_431_);
lean_ctor_set(v_reuseFailAlloc_434_, 1, v_k_424_);
lean_ctor_set(v_reuseFailAlloc_434_, 2, v_v_425_);
lean_ctor_set(v_reuseFailAlloc_434_, 3, v_l_86_);
lean_ctor_set(v_reuseFailAlloc_434_, 4, v_tree_423_);
v___x_433_ = v_reuseFailAlloc_434_;
goto v_reusejp_432_;
}
v_reusejp_432_:
{
return v___x_433_;
}
}
else
{
lean_object* v___x_436_; uint8_t v_isShared_437_; uint8_t v_isSharedCheck_500_; 
lean_inc(v_l_269_);
lean_inc(v_v_268_);
lean_inc(v_k_267_);
lean_inc(v_size_266_);
v_isSharedCheck_500_ = !lean_is_exclusive(v_l_86_);
if (v_isSharedCheck_500_ == 0)
{
lean_object* v_unused_501_; lean_object* v_unused_502_; lean_object* v_unused_503_; lean_object* v_unused_504_; lean_object* v_unused_505_; 
v_unused_501_ = lean_ctor_get(v_l_86_, 4);
lean_dec(v_unused_501_);
v_unused_502_ = lean_ctor_get(v_l_86_, 3);
lean_dec(v_unused_502_);
v_unused_503_ = lean_ctor_get(v_l_86_, 2);
lean_dec(v_unused_503_);
v_unused_504_ = lean_ctor_get(v_l_86_, 1);
lean_dec(v_unused_504_);
v_unused_505_ = lean_ctor_get(v_l_86_, 0);
lean_dec(v_unused_505_);
v___x_436_ = v_l_86_;
v_isShared_437_ = v_isSharedCheck_500_;
goto v_resetjp_435_;
}
else
{
lean_dec(v_l_86_);
v___x_436_ = lean_box(0);
v_isShared_437_ = v_isSharedCheck_500_;
goto v_resetjp_435_;
}
v_resetjp_435_:
{
lean_object* v_size_438_; lean_object* v_size_439_; lean_object* v_k_440_; lean_object* v_v_441_; lean_object* v_l_442_; lean_object* v_r_443_; lean_object* v___x_444_; lean_object* v___x_445_; uint8_t v___x_446_; 
v_size_438_ = lean_ctor_get(v_l_269_, 0);
v_size_439_ = lean_ctor_get(v_r_270_, 0);
v_k_440_ = lean_ctor_get(v_r_270_, 1);
v_v_441_ = lean_ctor_get(v_r_270_, 2);
v_l_442_ = lean_ctor_get(v_r_270_, 3);
v_r_443_ = lean_ctor_get(v_r_270_, 4);
v___x_444_ = lean_unsigned_to_nat(2u);
v___x_445_ = lean_nat_mul(v___x_444_, v_size_438_);
v___x_446_ = lean_nat_dec_lt(v_size_439_, v___x_445_);
lean_dec(v___x_445_);
if (v___x_446_ == 0)
{
lean_object* v___x_448_; uint8_t v_isShared_449_; uint8_t v_isSharedCheck_484_; 
lean_inc(v_r_443_);
lean_inc(v_l_442_);
lean_inc(v_v_441_);
lean_inc(v_k_440_);
lean_del_object(v___x_436_);
v_isSharedCheck_484_ = !lean_is_exclusive(v_r_270_);
if (v_isSharedCheck_484_ == 0)
{
lean_object* v_unused_485_; lean_object* v_unused_486_; lean_object* v_unused_487_; lean_object* v_unused_488_; lean_object* v_unused_489_; 
v_unused_485_ = lean_ctor_get(v_r_270_, 4);
lean_dec(v_unused_485_);
v_unused_486_ = lean_ctor_get(v_r_270_, 3);
lean_dec(v_unused_486_);
v_unused_487_ = lean_ctor_get(v_r_270_, 2);
lean_dec(v_unused_487_);
v_unused_488_ = lean_ctor_get(v_r_270_, 1);
lean_dec(v_unused_488_);
v_unused_489_ = lean_ctor_get(v_r_270_, 0);
lean_dec(v_unused_489_);
v___x_448_ = v_r_270_;
v_isShared_449_ = v_isSharedCheck_484_;
goto v_resetjp_447_;
}
else
{
lean_dec(v_r_270_);
v___x_448_ = lean_box(0);
v_isShared_449_ = v_isSharedCheck_484_;
goto v_resetjp_447_;
}
v_resetjp_447_:
{
lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___y_453_; lean_object* v___y_454_; lean_object* v___y_455_; lean_object* v___x_472_; lean_object* v___y_474_; 
v___x_450_ = lean_nat_add(v___x_276_, v_size_266_);
lean_dec(v_size_266_);
v___x_451_ = lean_nat_add(v___x_450_, v_size_426_);
lean_dec(v___x_450_);
v___x_472_ = lean_nat_add(v___x_276_, v_size_438_);
if (!lean_is_scalar(v_l_442_))
{
lean_object* v_size_482_; 
v_size_482_ = lean_ctor_get(v_l_442_, 0);
lean_inc(v_size_482_);
v___y_474_ = v_size_482_;
goto v___jp_473_;
}
else
{
lean_object* v___x_483_; 
v___x_483_ = lean_unsigned_to_nat(0u);
v___y_474_ = v___x_483_;
goto v___jp_473_;
}
v___jp_452_:
{
lean_object* v___x_456_; lean_object* v___x_458_; 
v___x_456_ = lean_nat_add(v___y_453_, v___y_455_);
lean_dec(v___y_455_);
lean_dec(v___y_453_);
lean_inc_ref(v_tree_423_);
if (v_isShared_449_ == 0)
{
lean_ctor_set(v___x_448_, 4, v_tree_423_);
lean_ctor_set(v___x_448_, 3, v_r_443_);
lean_ctor_set(v___x_448_, 2, v_v_425_);
lean_ctor_set(v___x_448_, 1, v_k_424_);
lean_ctor_set(v___x_448_, 0, v___x_456_);
v___x_458_ = v___x_448_;
goto v_reusejp_457_;
}
else
{
lean_object* v_reuseFailAlloc_471_; 
v_reuseFailAlloc_471_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_471_, 0, v___x_456_);
lean_ctor_set(v_reuseFailAlloc_471_, 1, v_k_424_);
lean_ctor_set(v_reuseFailAlloc_471_, 2, v_v_425_);
lean_ctor_set(v_reuseFailAlloc_471_, 3, v_r_443_);
lean_ctor_set(v_reuseFailAlloc_471_, 4, v_tree_423_);
v___x_458_ = v_reuseFailAlloc_471_;
goto v_reusejp_457_;
}
v_reusejp_457_:
{
lean_object* v___x_460_; uint8_t v_isShared_461_; uint8_t v_isSharedCheck_465_; 
v_isSharedCheck_465_ = !lean_is_exclusive(v_tree_423_);
if (v_isSharedCheck_465_ == 0)
{
lean_object* v_unused_466_; lean_object* v_unused_467_; lean_object* v_unused_468_; lean_object* v_unused_469_; lean_object* v_unused_470_; 
v_unused_466_ = lean_ctor_get(v_tree_423_, 4);
lean_dec(v_unused_466_);
v_unused_467_ = lean_ctor_get(v_tree_423_, 3);
lean_dec(v_unused_467_);
v_unused_468_ = lean_ctor_get(v_tree_423_, 2);
lean_dec(v_unused_468_);
v_unused_469_ = lean_ctor_get(v_tree_423_, 1);
lean_dec(v_unused_469_);
v_unused_470_ = lean_ctor_get(v_tree_423_, 0);
lean_dec(v_unused_470_);
v___x_460_ = v_tree_423_;
v_isShared_461_ = v_isSharedCheck_465_;
goto v_resetjp_459_;
}
else
{
lean_dec(v_tree_423_);
v___x_460_ = lean_box(0);
v_isShared_461_ = v_isSharedCheck_465_;
goto v_resetjp_459_;
}
v_resetjp_459_:
{
lean_object* v___x_463_; 
if (v_isShared_461_ == 0)
{
lean_ctor_set(v___x_460_, 4, v___x_458_);
lean_ctor_set(v___x_460_, 3, v___y_454_);
lean_ctor_set(v___x_460_, 2, v_v_441_);
lean_ctor_set(v___x_460_, 1, v_k_440_);
lean_ctor_set(v___x_460_, 0, v___x_451_);
v___x_463_ = v___x_460_;
goto v_reusejp_462_;
}
else
{
lean_object* v_reuseFailAlloc_464_; 
v_reuseFailAlloc_464_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_464_, 0, v___x_451_);
lean_ctor_set(v_reuseFailAlloc_464_, 1, v_k_440_);
lean_ctor_set(v_reuseFailAlloc_464_, 2, v_v_441_);
lean_ctor_set(v_reuseFailAlloc_464_, 3, v___y_454_);
lean_ctor_set(v_reuseFailAlloc_464_, 4, v___x_458_);
v___x_463_ = v_reuseFailAlloc_464_;
goto v_reusejp_462_;
}
v_reusejp_462_:
{
return v___x_463_;
}
}
}
}
v___jp_473_:
{
lean_object* v___x_475_; lean_object* v___x_477_; 
v___x_475_ = lean_nat_add(v___x_472_, v___y_474_);
lean_dec(v___y_474_);
lean_dec(v___x_472_);
if (v_isShared_421_ == 0)
{
lean_ctor_set(v___x_420_, 4, v_l_442_);
lean_ctor_set(v___x_420_, 3, v_l_269_);
lean_ctor_set(v___x_420_, 2, v_v_268_);
lean_ctor_set(v___x_420_, 1, v_k_267_);
lean_ctor_set(v___x_420_, 0, v___x_475_);
v___x_477_ = v___x_420_;
goto v_reusejp_476_;
}
else
{
lean_object* v_reuseFailAlloc_481_; 
v_reuseFailAlloc_481_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_481_, 0, v___x_475_);
lean_ctor_set(v_reuseFailAlloc_481_, 1, v_k_267_);
lean_ctor_set(v_reuseFailAlloc_481_, 2, v_v_268_);
lean_ctor_set(v_reuseFailAlloc_481_, 3, v_l_269_);
lean_ctor_set(v_reuseFailAlloc_481_, 4, v_l_442_);
v___x_477_ = v_reuseFailAlloc_481_;
goto v_reusejp_476_;
}
v_reusejp_476_:
{
lean_object* v___x_478_; 
v___x_478_ = lean_nat_add(v___x_276_, v_size_426_);
if (!lean_is_scalar(v_r_443_))
{
lean_object* v_size_479_; 
v_size_479_ = lean_ctor_get(v_r_443_, 0);
lean_inc(v_size_479_);
v___y_453_ = v___x_478_;
v___y_454_ = v___x_477_;
v___y_455_ = v_size_479_;
goto v___jp_452_;
}
else
{
lean_object* v___x_480_; 
v___x_480_ = lean_unsigned_to_nat(0u);
v___y_453_ = v___x_478_;
v___y_454_ = v___x_477_;
v___y_455_ = v___x_480_;
goto v___jp_452_;
}
}
}
}
}
else
{
lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_495_; 
v___x_490_ = lean_nat_add(v___x_276_, v_size_266_);
lean_dec(v_size_266_);
v___x_491_ = lean_nat_add(v___x_490_, v_size_426_);
lean_dec(v___x_490_);
v___x_492_ = lean_nat_add(v___x_276_, v_size_426_);
v___x_493_ = lean_nat_add(v___x_492_, v_size_439_);
lean_dec(v___x_492_);
if (v_isShared_421_ == 0)
{
lean_ctor_set(v___x_420_, 4, v_tree_423_);
lean_ctor_set(v___x_420_, 3, v_r_270_);
lean_ctor_set(v___x_420_, 2, v_v_425_);
lean_ctor_set(v___x_420_, 1, v_k_424_);
lean_ctor_set(v___x_420_, 0, v___x_493_);
v___x_495_ = v___x_420_;
goto v_reusejp_494_;
}
else
{
lean_object* v_reuseFailAlloc_499_; 
v_reuseFailAlloc_499_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_499_, 0, v___x_493_);
lean_ctor_set(v_reuseFailAlloc_499_, 1, v_k_424_);
lean_ctor_set(v_reuseFailAlloc_499_, 2, v_v_425_);
lean_ctor_set(v_reuseFailAlloc_499_, 3, v_r_270_);
lean_ctor_set(v_reuseFailAlloc_499_, 4, v_tree_423_);
v___x_495_ = v_reuseFailAlloc_499_;
goto v_reusejp_494_;
}
v_reusejp_494_:
{
lean_object* v___x_497_; 
if (v_isShared_437_ == 0)
{
lean_ctor_set(v___x_436_, 4, v___x_495_);
lean_ctor_set(v___x_436_, 0, v___x_491_);
v___x_497_ = v___x_436_;
goto v_reusejp_496_;
}
else
{
lean_object* v_reuseFailAlloc_498_; 
v_reuseFailAlloc_498_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_498_, 0, v___x_491_);
lean_ctor_set(v_reuseFailAlloc_498_, 1, v_k_267_);
lean_ctor_set(v_reuseFailAlloc_498_, 2, v_v_268_);
lean_ctor_set(v_reuseFailAlloc_498_, 3, v_l_269_);
lean_ctor_set(v_reuseFailAlloc_498_, 4, v___x_495_);
v___x_497_ = v_reuseFailAlloc_498_;
goto v_reusejp_496_;
}
v_reusejp_496_:
{
return v___x_497_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_l_269_))
{
lean_object* v___x_507_; uint8_t v_isShared_508_; uint8_t v_isSharedCheck_529_; 
lean_inc_ref(v_l_269_);
lean_inc(v_v_268_);
lean_inc(v_k_267_);
lean_inc(v_size_266_);
v_isSharedCheck_529_ = !lean_is_exclusive(v_l_86_);
if (v_isSharedCheck_529_ == 0)
{
lean_object* v_unused_530_; lean_object* v_unused_531_; lean_object* v_unused_532_; lean_object* v_unused_533_; lean_object* v_unused_534_; 
v_unused_530_ = lean_ctor_get(v_l_86_, 4);
lean_dec(v_unused_530_);
v_unused_531_ = lean_ctor_get(v_l_86_, 3);
lean_dec(v_unused_531_);
v_unused_532_ = lean_ctor_get(v_l_86_, 2);
lean_dec(v_unused_532_);
v_unused_533_ = lean_ctor_get(v_l_86_, 1);
lean_dec(v_unused_533_);
v_unused_534_ = lean_ctor_get(v_l_86_, 0);
lean_dec(v_unused_534_);
v___x_507_ = v_l_86_;
v_isShared_508_ = v_isSharedCheck_529_;
goto v_resetjp_506_;
}
else
{
lean_dec(v_l_86_);
v___x_507_ = lean_box(0);
v_isShared_508_ = v_isSharedCheck_529_;
goto v_resetjp_506_;
}
v_resetjp_506_:
{
if (!lean_is_scalar(v_r_270_))
{
lean_object* v_k_509_; lean_object* v_v_510_; lean_object* v_size_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_515_; 
v_k_509_ = lean_ctor_get(v___x_422_, 0);
lean_inc(v_k_509_);
v_v_510_ = lean_ctor_get(v___x_422_, 1);
lean_inc(v_v_510_);
lean_dec_ref(v___x_422_);
v_size_511_ = lean_ctor_get(v_r_270_, 0);
v___x_512_ = lean_nat_add(v___x_276_, v_size_266_);
lean_dec(v_size_266_);
v___x_513_ = lean_nat_add(v___x_276_, v_size_511_);
if (v_isShared_421_ == 0)
{
lean_ctor_set(v___x_420_, 4, v_tree_423_);
lean_ctor_set(v___x_420_, 3, v_r_270_);
lean_ctor_set(v___x_420_, 2, v_v_510_);
lean_ctor_set(v___x_420_, 1, v_k_509_);
lean_ctor_set(v___x_420_, 0, v___x_513_);
v___x_515_ = v___x_420_;
goto v_reusejp_514_;
}
else
{
lean_object* v_reuseFailAlloc_519_; 
v_reuseFailAlloc_519_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_519_, 0, v___x_513_);
lean_ctor_set(v_reuseFailAlloc_519_, 1, v_k_509_);
lean_ctor_set(v_reuseFailAlloc_519_, 2, v_v_510_);
lean_ctor_set(v_reuseFailAlloc_519_, 3, v_r_270_);
lean_ctor_set(v_reuseFailAlloc_519_, 4, v_tree_423_);
v___x_515_ = v_reuseFailAlloc_519_;
goto v_reusejp_514_;
}
v_reusejp_514_:
{
lean_object* v___x_517_; 
if (v_isShared_508_ == 0)
{
lean_ctor_set(v___x_507_, 4, v___x_515_);
lean_ctor_set(v___x_507_, 0, v___x_512_);
v___x_517_ = v___x_507_;
goto v_reusejp_516_;
}
else
{
lean_object* v_reuseFailAlloc_518_; 
v_reuseFailAlloc_518_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_518_, 0, v___x_512_);
lean_ctor_set(v_reuseFailAlloc_518_, 1, v_k_267_);
lean_ctor_set(v_reuseFailAlloc_518_, 2, v_v_268_);
lean_ctor_set(v_reuseFailAlloc_518_, 3, v_l_269_);
lean_ctor_set(v_reuseFailAlloc_518_, 4, v___x_515_);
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
lean_object* v_k_520_; lean_object* v_v_521_; lean_object* v___x_522_; lean_object* v___x_524_; 
lean_dec(v_size_266_);
v_k_520_ = lean_ctor_get(v___x_422_, 0);
lean_inc(v_k_520_);
v_v_521_ = lean_ctor_get(v___x_422_, 1);
lean_inc(v_v_521_);
lean_dec_ref(v___x_422_);
v___x_522_ = lean_unsigned_to_nat(3u);
if (v_isShared_421_ == 0)
{
lean_ctor_set(v___x_420_, 4, v_r_270_);
lean_ctor_set(v___x_420_, 3, v_r_270_);
lean_ctor_set(v___x_420_, 2, v_v_521_);
lean_ctor_set(v___x_420_, 1, v_k_520_);
lean_ctor_set(v___x_420_, 0, v___x_276_);
v___x_524_ = v___x_420_;
goto v_reusejp_523_;
}
else
{
lean_object* v_reuseFailAlloc_528_; 
v_reuseFailAlloc_528_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_528_, 0, v___x_276_);
lean_ctor_set(v_reuseFailAlloc_528_, 1, v_k_520_);
lean_ctor_set(v_reuseFailAlloc_528_, 2, v_v_521_);
lean_ctor_set(v_reuseFailAlloc_528_, 3, v_r_270_);
lean_ctor_set(v_reuseFailAlloc_528_, 4, v_r_270_);
v___x_524_ = v_reuseFailAlloc_528_;
goto v_reusejp_523_;
}
v_reusejp_523_:
{
lean_object* v___x_526_; 
if (v_isShared_508_ == 0)
{
lean_ctor_set(v___x_507_, 4, v___x_524_);
lean_ctor_set(v___x_507_, 0, v___x_522_);
v___x_526_ = v___x_507_;
goto v_reusejp_525_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v___x_522_);
lean_ctor_set(v_reuseFailAlloc_527_, 1, v_k_267_);
lean_ctor_set(v_reuseFailAlloc_527_, 2, v_v_268_);
lean_ctor_set(v_reuseFailAlloc_527_, 3, v_l_269_);
lean_ctor_set(v_reuseFailAlloc_527_, 4, v___x_524_);
v___x_526_ = v_reuseFailAlloc_527_;
goto v_reusejp_525_;
}
v_reusejp_525_:
{
return v___x_526_;
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_270_))
{
lean_object* v___x_536_; uint8_t v_isShared_537_; uint8_t v_isSharedCheck_559_; 
lean_inc(v_l_269_);
lean_inc(v_v_268_);
lean_inc(v_k_267_);
v_isSharedCheck_559_ = !lean_is_exclusive(v_l_86_);
if (v_isSharedCheck_559_ == 0)
{
lean_object* v_unused_560_; lean_object* v_unused_561_; lean_object* v_unused_562_; lean_object* v_unused_563_; lean_object* v_unused_564_; 
v_unused_560_ = lean_ctor_get(v_l_86_, 4);
lean_dec(v_unused_560_);
v_unused_561_ = lean_ctor_get(v_l_86_, 3);
lean_dec(v_unused_561_);
v_unused_562_ = lean_ctor_get(v_l_86_, 2);
lean_dec(v_unused_562_);
v_unused_563_ = lean_ctor_get(v_l_86_, 1);
lean_dec(v_unused_563_);
v_unused_564_ = lean_ctor_get(v_l_86_, 0);
lean_dec(v_unused_564_);
v___x_536_ = v_l_86_;
v_isShared_537_ = v_isSharedCheck_559_;
goto v_resetjp_535_;
}
else
{
lean_dec(v_l_86_);
v___x_536_ = lean_box(0);
v_isShared_537_ = v_isSharedCheck_559_;
goto v_resetjp_535_;
}
v_resetjp_535_:
{
lean_object* v_k_538_; lean_object* v_v_539_; lean_object* v_k_540_; lean_object* v_v_541_; lean_object* v___x_543_; uint8_t v_isShared_544_; uint8_t v_isSharedCheck_555_; 
v_k_538_ = lean_ctor_get(v___x_422_, 0);
lean_inc(v_k_538_);
v_v_539_ = lean_ctor_get(v___x_422_, 1);
lean_inc(v_v_539_);
lean_dec_ref(v___x_422_);
v_k_540_ = lean_ctor_get(v_r_270_, 1);
v_v_541_ = lean_ctor_get(v_r_270_, 2);
v_isSharedCheck_555_ = !lean_is_exclusive(v_r_270_);
if (v_isSharedCheck_555_ == 0)
{
lean_object* v_unused_556_; lean_object* v_unused_557_; lean_object* v_unused_558_; 
v_unused_556_ = lean_ctor_get(v_r_270_, 4);
lean_dec(v_unused_556_);
v_unused_557_ = lean_ctor_get(v_r_270_, 3);
lean_dec(v_unused_557_);
v_unused_558_ = lean_ctor_get(v_r_270_, 0);
lean_dec(v_unused_558_);
v___x_543_ = v_r_270_;
v_isShared_544_ = v_isSharedCheck_555_;
goto v_resetjp_542_;
}
else
{
lean_inc(v_v_541_);
lean_inc(v_k_540_);
lean_dec(v_r_270_);
v___x_543_ = lean_box(0);
v_isShared_544_ = v_isSharedCheck_555_;
goto v_resetjp_542_;
}
v_resetjp_542_:
{
lean_object* v___x_545_; lean_object* v___x_547_; 
v___x_545_ = lean_unsigned_to_nat(3u);
if (v_isShared_544_ == 0)
{
lean_ctor_set(v___x_543_, 4, v_l_269_);
lean_ctor_set(v___x_543_, 3, v_l_269_);
lean_ctor_set(v___x_543_, 2, v_v_268_);
lean_ctor_set(v___x_543_, 1, v_k_267_);
lean_ctor_set(v___x_543_, 0, v___x_276_);
v___x_547_ = v___x_543_;
goto v_reusejp_546_;
}
else
{
lean_object* v_reuseFailAlloc_554_; 
v_reuseFailAlloc_554_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_554_, 0, v___x_276_);
lean_ctor_set(v_reuseFailAlloc_554_, 1, v_k_267_);
lean_ctor_set(v_reuseFailAlloc_554_, 2, v_v_268_);
lean_ctor_set(v_reuseFailAlloc_554_, 3, v_l_269_);
lean_ctor_set(v_reuseFailAlloc_554_, 4, v_l_269_);
v___x_547_ = v_reuseFailAlloc_554_;
goto v_reusejp_546_;
}
v_reusejp_546_:
{
lean_object* v___x_549_; 
if (v_isShared_421_ == 0)
{
lean_ctor_set(v___x_420_, 4, v_l_269_);
lean_ctor_set(v___x_420_, 3, v_l_269_);
lean_ctor_set(v___x_420_, 2, v_v_539_);
lean_ctor_set(v___x_420_, 1, v_k_538_);
lean_ctor_set(v___x_420_, 0, v___x_276_);
v___x_549_ = v___x_420_;
goto v_reusejp_548_;
}
else
{
lean_object* v_reuseFailAlloc_553_; 
v_reuseFailAlloc_553_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_553_, 0, v___x_276_);
lean_ctor_set(v_reuseFailAlloc_553_, 1, v_k_538_);
lean_ctor_set(v_reuseFailAlloc_553_, 2, v_v_539_);
lean_ctor_set(v_reuseFailAlloc_553_, 3, v_l_269_);
lean_ctor_set(v_reuseFailAlloc_553_, 4, v_l_269_);
v___x_549_ = v_reuseFailAlloc_553_;
goto v_reusejp_548_;
}
v_reusejp_548_:
{
lean_object* v___x_551_; 
if (v_isShared_537_ == 0)
{
lean_ctor_set(v___x_536_, 4, v___x_549_);
lean_ctor_set(v___x_536_, 3, v___x_547_);
lean_ctor_set(v___x_536_, 2, v_v_541_);
lean_ctor_set(v___x_536_, 1, v_k_540_);
lean_ctor_set(v___x_536_, 0, v___x_545_);
v___x_551_ = v___x_536_;
goto v_reusejp_550_;
}
else
{
lean_object* v_reuseFailAlloc_552_; 
v_reuseFailAlloc_552_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_552_, 0, v___x_545_);
lean_ctor_set(v_reuseFailAlloc_552_, 1, v_k_540_);
lean_ctor_set(v_reuseFailAlloc_552_, 2, v_v_541_);
lean_ctor_set(v_reuseFailAlloc_552_, 3, v___x_547_);
lean_ctor_set(v_reuseFailAlloc_552_, 4, v___x_549_);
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
else
{
lean_object* v_k_565_; lean_object* v_v_566_; lean_object* v___x_567_; lean_object* v___x_569_; 
v_k_565_ = lean_ctor_get(v___x_422_, 0);
lean_inc(v_k_565_);
v_v_566_ = lean_ctor_get(v___x_422_, 1);
lean_inc(v_v_566_);
lean_dec_ref(v___x_422_);
v___x_567_ = lean_unsigned_to_nat(2u);
if (v_isShared_421_ == 0)
{
lean_ctor_set(v___x_420_, 4, v_r_270_);
lean_ctor_set(v___x_420_, 3, v_l_86_);
lean_ctor_set(v___x_420_, 2, v_v_566_);
lean_ctor_set(v___x_420_, 1, v_k_565_);
lean_ctor_set(v___x_420_, 0, v___x_567_);
v___x_569_ = v___x_420_;
goto v_reusejp_568_;
}
else
{
lean_object* v_reuseFailAlloc_570_; 
v_reuseFailAlloc_570_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_570_, 0, v___x_567_);
lean_ctor_set(v_reuseFailAlloc_570_, 1, v_k_565_);
lean_ctor_set(v_reuseFailAlloc_570_, 2, v_v_566_);
lean_ctor_set(v_reuseFailAlloc_570_, 3, v_l_86_);
lean_ctor_set(v_reuseFailAlloc_570_, 4, v_r_270_);
v___x_569_ = v_reuseFailAlloc_570_;
goto v_reusejp_568_;
}
v_reusejp_568_:
{
return v___x_569_;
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
lean_object* v_impl_577_; lean_object* v___x_578_; 
v_impl_577_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1___redArg(v_k_82_, v_r_87_);
v___x_578_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_577_))
{
if (!lean_is_scalar(v_l_86_))
{
lean_object* v_size_579_; lean_object* v_size_580_; lean_object* v_k_581_; lean_object* v_v_582_; lean_object* v_l_583_; lean_object* v_r_584_; lean_object* v___x_585_; lean_object* v___x_586_; uint8_t v___x_587_; 
v_size_579_ = lean_ctor_get(v_impl_577_, 0);
v_size_580_ = lean_ctor_get(v_l_86_, 0);
v_k_581_ = lean_ctor_get(v_l_86_, 1);
v_v_582_ = lean_ctor_get(v_l_86_, 2);
v_l_583_ = lean_ctor_get(v_l_86_, 3);
v_r_584_ = lean_ctor_get(v_l_86_, 4);
lean_inc(v_r_584_);
v___x_585_ = lean_unsigned_to_nat(3u);
v___x_586_ = lean_nat_mul(v___x_585_, v_size_579_);
v___x_587_ = lean_nat_dec_lt(v___x_586_, v_size_580_);
lean_dec(v___x_586_);
if (v___x_587_ == 0)
{
lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_591_; 
lean_dec(v_r_584_);
v___x_588_ = lean_nat_add(v___x_578_, v_size_580_);
v___x_589_ = lean_nat_add(v___x_588_, v_size_579_);
lean_dec(v___x_588_);
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v_impl_577_);
lean_ctor_set(v___x_89_, 0, v___x_589_);
v___x_591_ = v___x_89_;
goto v_reusejp_590_;
}
else
{
lean_object* v_reuseFailAlloc_592_; 
v_reuseFailAlloc_592_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_592_, 0, v___x_589_);
lean_ctor_set(v_reuseFailAlloc_592_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_592_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_592_, 3, v_l_86_);
lean_ctor_set(v_reuseFailAlloc_592_, 4, v_impl_577_);
v___x_591_ = v_reuseFailAlloc_592_;
goto v_reusejp_590_;
}
v_reusejp_590_:
{
return v___x_591_;
}
}
else
{
lean_object* v___x_594_; uint8_t v_isShared_595_; uint8_t v_isSharedCheck_658_; 
lean_inc(v_l_583_);
lean_inc(v_v_582_);
lean_inc(v_k_581_);
lean_inc(v_size_580_);
v_isSharedCheck_658_ = !lean_is_exclusive(v_l_86_);
if (v_isSharedCheck_658_ == 0)
{
lean_object* v_unused_659_; lean_object* v_unused_660_; lean_object* v_unused_661_; lean_object* v_unused_662_; lean_object* v_unused_663_; 
v_unused_659_ = lean_ctor_get(v_l_86_, 4);
lean_dec(v_unused_659_);
v_unused_660_ = lean_ctor_get(v_l_86_, 3);
lean_dec(v_unused_660_);
v_unused_661_ = lean_ctor_get(v_l_86_, 2);
lean_dec(v_unused_661_);
v_unused_662_ = lean_ctor_get(v_l_86_, 1);
lean_dec(v_unused_662_);
v_unused_663_ = lean_ctor_get(v_l_86_, 0);
lean_dec(v_unused_663_);
v___x_594_ = v_l_86_;
v_isShared_595_ = v_isSharedCheck_658_;
goto v_resetjp_593_;
}
else
{
lean_dec(v_l_86_);
v___x_594_ = lean_box(0);
v_isShared_595_ = v_isSharedCheck_658_;
goto v_resetjp_593_;
}
v_resetjp_593_:
{
lean_object* v_size_596_; lean_object* v_size_597_; lean_object* v_k_598_; lean_object* v_v_599_; lean_object* v_l_600_; lean_object* v_r_601_; lean_object* v___x_602_; lean_object* v___x_603_; uint8_t v___x_604_; 
v_size_596_ = lean_ctor_get(v_l_583_, 0);
v_size_597_ = lean_ctor_get(v_r_584_, 0);
v_k_598_ = lean_ctor_get(v_r_584_, 1);
v_v_599_ = lean_ctor_get(v_r_584_, 2);
v_l_600_ = lean_ctor_get(v_r_584_, 3);
v_r_601_ = lean_ctor_get(v_r_584_, 4);
v___x_602_ = lean_unsigned_to_nat(2u);
v___x_603_ = lean_nat_mul(v___x_602_, v_size_596_);
v___x_604_ = lean_nat_dec_lt(v_size_597_, v___x_603_);
lean_dec(v___x_603_);
if (v___x_604_ == 0)
{
lean_object* v___x_606_; uint8_t v_isShared_607_; uint8_t v_isSharedCheck_633_; 
lean_inc(v_r_601_);
lean_inc(v_l_600_);
lean_inc(v_v_599_);
lean_inc(v_k_598_);
v_isSharedCheck_633_ = !lean_is_exclusive(v_r_584_);
if (v_isSharedCheck_633_ == 0)
{
lean_object* v_unused_634_; lean_object* v_unused_635_; lean_object* v_unused_636_; lean_object* v_unused_637_; lean_object* v_unused_638_; 
v_unused_634_ = lean_ctor_get(v_r_584_, 4);
lean_dec(v_unused_634_);
v_unused_635_ = lean_ctor_get(v_r_584_, 3);
lean_dec(v_unused_635_);
v_unused_636_ = lean_ctor_get(v_r_584_, 2);
lean_dec(v_unused_636_);
v_unused_637_ = lean_ctor_get(v_r_584_, 1);
lean_dec(v_unused_637_);
v_unused_638_ = lean_ctor_get(v_r_584_, 0);
lean_dec(v_unused_638_);
v___x_606_ = v_r_584_;
v_isShared_607_ = v_isSharedCheck_633_;
goto v_resetjp_605_;
}
else
{
lean_dec(v_r_584_);
v___x_606_ = lean_box(0);
v_isShared_607_ = v_isSharedCheck_633_;
goto v_resetjp_605_;
}
v_resetjp_605_:
{
lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___y_611_; lean_object* v___y_612_; lean_object* v___y_613_; lean_object* v___x_621_; lean_object* v___y_623_; 
v___x_608_ = lean_nat_add(v___x_578_, v_size_580_);
lean_dec(v_size_580_);
v___x_609_ = lean_nat_add(v___x_608_, v_size_579_);
lean_dec(v___x_608_);
v___x_621_ = lean_nat_add(v___x_578_, v_size_596_);
if (!lean_is_scalar(v_l_600_))
{
lean_object* v_size_631_; 
v_size_631_ = lean_ctor_get(v_l_600_, 0);
lean_inc(v_size_631_);
v___y_623_ = v_size_631_;
goto v___jp_622_;
}
else
{
lean_object* v___x_632_; 
v___x_632_ = lean_unsigned_to_nat(0u);
v___y_623_ = v___x_632_;
goto v___jp_622_;
}
v___jp_610_:
{
lean_object* v___x_614_; lean_object* v___x_616_; 
v___x_614_ = lean_nat_add(v___y_611_, v___y_613_);
lean_dec(v___y_613_);
lean_dec(v___y_611_);
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 4, v_impl_577_);
lean_ctor_set(v___x_606_, 3, v_r_601_);
lean_ctor_set(v___x_606_, 2, v_v_85_);
lean_ctor_set(v___x_606_, 1, v_k_84_);
lean_ctor_set(v___x_606_, 0, v___x_614_);
v___x_616_ = v___x_606_;
goto v_reusejp_615_;
}
else
{
lean_object* v_reuseFailAlloc_620_; 
v_reuseFailAlloc_620_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_620_, 0, v___x_614_);
lean_ctor_set(v_reuseFailAlloc_620_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_620_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_620_, 3, v_r_601_);
lean_ctor_set(v_reuseFailAlloc_620_, 4, v_impl_577_);
v___x_616_ = v_reuseFailAlloc_620_;
goto v_reusejp_615_;
}
v_reusejp_615_:
{
lean_object* v___x_618_; 
if (v_isShared_595_ == 0)
{
lean_ctor_set(v___x_594_, 4, v___x_616_);
lean_ctor_set(v___x_594_, 3, v___y_612_);
lean_ctor_set(v___x_594_, 2, v_v_599_);
lean_ctor_set(v___x_594_, 1, v_k_598_);
lean_ctor_set(v___x_594_, 0, v___x_609_);
v___x_618_ = v___x_594_;
goto v_reusejp_617_;
}
else
{
lean_object* v_reuseFailAlloc_619_; 
v_reuseFailAlloc_619_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_619_, 0, v___x_609_);
lean_ctor_set(v_reuseFailAlloc_619_, 1, v_k_598_);
lean_ctor_set(v_reuseFailAlloc_619_, 2, v_v_599_);
lean_ctor_set(v_reuseFailAlloc_619_, 3, v___y_612_);
lean_ctor_set(v_reuseFailAlloc_619_, 4, v___x_616_);
v___x_618_ = v_reuseFailAlloc_619_;
goto v_reusejp_617_;
}
v_reusejp_617_:
{
return v___x_618_;
}
}
}
v___jp_622_:
{
lean_object* v___x_624_; lean_object* v___x_626_; 
v___x_624_ = lean_nat_add(v___x_621_, v___y_623_);
lean_dec(v___y_623_);
lean_dec(v___x_621_);
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v_l_600_);
lean_ctor_set(v___x_89_, 3, v_l_583_);
lean_ctor_set(v___x_89_, 2, v_v_582_);
lean_ctor_set(v___x_89_, 1, v_k_581_);
lean_ctor_set(v___x_89_, 0, v___x_624_);
v___x_626_ = v___x_89_;
goto v_reusejp_625_;
}
else
{
lean_object* v_reuseFailAlloc_630_; 
v_reuseFailAlloc_630_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_630_, 0, v___x_624_);
lean_ctor_set(v_reuseFailAlloc_630_, 1, v_k_581_);
lean_ctor_set(v_reuseFailAlloc_630_, 2, v_v_582_);
lean_ctor_set(v_reuseFailAlloc_630_, 3, v_l_583_);
lean_ctor_set(v_reuseFailAlloc_630_, 4, v_l_600_);
v___x_626_ = v_reuseFailAlloc_630_;
goto v_reusejp_625_;
}
v_reusejp_625_:
{
lean_object* v___x_627_; 
v___x_627_ = lean_nat_add(v___x_578_, v_size_579_);
if (!lean_is_scalar(v_r_601_))
{
lean_object* v_size_628_; 
v_size_628_ = lean_ctor_get(v_r_601_, 0);
lean_inc(v_size_628_);
v___y_611_ = v___x_627_;
v___y_612_ = v___x_626_;
v___y_613_ = v_size_628_;
goto v___jp_610_;
}
else
{
lean_object* v___x_629_; 
v___x_629_ = lean_unsigned_to_nat(0u);
v___y_611_ = v___x_627_;
v___y_612_ = v___x_626_;
v___y_613_ = v___x_629_;
goto v___jp_610_;
}
}
}
}
}
else
{
lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_644_; 
lean_del_object(v___x_89_);
v___x_639_ = lean_nat_add(v___x_578_, v_size_580_);
lean_dec(v_size_580_);
v___x_640_ = lean_nat_add(v___x_639_, v_size_579_);
lean_dec(v___x_639_);
v___x_641_ = lean_nat_add(v___x_578_, v_size_579_);
v___x_642_ = lean_nat_add(v___x_641_, v_size_597_);
lean_dec(v___x_641_);
lean_inc_ref(v_impl_577_);
if (v_isShared_595_ == 0)
{
lean_ctor_set(v___x_594_, 4, v_impl_577_);
lean_ctor_set(v___x_594_, 3, v_r_584_);
lean_ctor_set(v___x_594_, 2, v_v_85_);
lean_ctor_set(v___x_594_, 1, v_k_84_);
lean_ctor_set(v___x_594_, 0, v___x_642_);
v___x_644_ = v___x_594_;
goto v_reusejp_643_;
}
else
{
lean_object* v_reuseFailAlloc_657_; 
v_reuseFailAlloc_657_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_657_, 0, v___x_642_);
lean_ctor_set(v_reuseFailAlloc_657_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_657_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_657_, 3, v_r_584_);
lean_ctor_set(v_reuseFailAlloc_657_, 4, v_impl_577_);
v___x_644_ = v_reuseFailAlloc_657_;
goto v_reusejp_643_;
}
v_reusejp_643_:
{
lean_object* v___x_646_; uint8_t v_isShared_647_; uint8_t v_isSharedCheck_651_; 
v_isSharedCheck_651_ = !lean_is_exclusive(v_impl_577_);
if (v_isSharedCheck_651_ == 0)
{
lean_object* v_unused_652_; lean_object* v_unused_653_; lean_object* v_unused_654_; lean_object* v_unused_655_; lean_object* v_unused_656_; 
v_unused_652_ = lean_ctor_get(v_impl_577_, 4);
lean_dec(v_unused_652_);
v_unused_653_ = lean_ctor_get(v_impl_577_, 3);
lean_dec(v_unused_653_);
v_unused_654_ = lean_ctor_get(v_impl_577_, 2);
lean_dec(v_unused_654_);
v_unused_655_ = lean_ctor_get(v_impl_577_, 1);
lean_dec(v_unused_655_);
v_unused_656_ = lean_ctor_get(v_impl_577_, 0);
lean_dec(v_unused_656_);
v___x_646_ = v_impl_577_;
v_isShared_647_ = v_isSharedCheck_651_;
goto v_resetjp_645_;
}
else
{
lean_dec(v_impl_577_);
v___x_646_ = lean_box(0);
v_isShared_647_ = v_isSharedCheck_651_;
goto v_resetjp_645_;
}
v_resetjp_645_:
{
lean_object* v___x_649_; 
if (v_isShared_647_ == 0)
{
lean_ctor_set(v___x_646_, 4, v___x_644_);
lean_ctor_set(v___x_646_, 3, v_l_583_);
lean_ctor_set(v___x_646_, 2, v_v_582_);
lean_ctor_set(v___x_646_, 1, v_k_581_);
lean_ctor_set(v___x_646_, 0, v___x_640_);
v___x_649_ = v___x_646_;
goto v_reusejp_648_;
}
else
{
lean_object* v_reuseFailAlloc_650_; 
v_reuseFailAlloc_650_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_650_, 0, v___x_640_);
lean_ctor_set(v_reuseFailAlloc_650_, 1, v_k_581_);
lean_ctor_set(v_reuseFailAlloc_650_, 2, v_v_582_);
lean_ctor_set(v_reuseFailAlloc_650_, 3, v_l_583_);
lean_ctor_set(v_reuseFailAlloc_650_, 4, v___x_644_);
v___x_649_ = v_reuseFailAlloc_650_;
goto v_reusejp_648_;
}
v_reusejp_648_:
{
return v___x_649_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_664_; lean_object* v___x_665_; lean_object* v___x_667_; 
v_size_664_ = lean_ctor_get(v_impl_577_, 0);
v___x_665_ = lean_nat_add(v___x_578_, v_size_664_);
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v_impl_577_);
lean_ctor_set(v___x_89_, 0, v___x_665_);
v___x_667_ = v___x_89_;
goto v_reusejp_666_;
}
else
{
lean_object* v_reuseFailAlloc_668_; 
v_reuseFailAlloc_668_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_668_, 0, v___x_665_);
lean_ctor_set(v_reuseFailAlloc_668_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_668_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_668_, 3, v_l_86_);
lean_ctor_set(v_reuseFailAlloc_668_, 4, v_impl_577_);
v___x_667_ = v_reuseFailAlloc_668_;
goto v_reusejp_666_;
}
v_reusejp_666_:
{
return v___x_667_;
}
}
}
else
{
if (!lean_is_scalar(v_l_86_))
{
lean_object* v_l_669_; 
v_l_669_ = lean_ctor_get(v_l_86_, 3);
if (!lean_is_scalar(v_l_669_))
{
lean_object* v_r_670_; 
lean_inc_ref(v_l_669_);
v_r_670_ = lean_ctor_get(v_l_86_, 4);
lean_inc(v_r_670_);
if (!lean_is_scalar(v_r_670_))
{
lean_object* v_size_671_; lean_object* v_k_672_; lean_object* v_v_673_; lean_object* v___x_675_; uint8_t v_isShared_676_; uint8_t v_isSharedCheck_686_; 
v_size_671_ = lean_ctor_get(v_l_86_, 0);
v_k_672_ = lean_ctor_get(v_l_86_, 1);
v_v_673_ = lean_ctor_get(v_l_86_, 2);
v_isSharedCheck_686_ = !lean_is_exclusive(v_l_86_);
if (v_isSharedCheck_686_ == 0)
{
lean_object* v_unused_687_; lean_object* v_unused_688_; 
v_unused_687_ = lean_ctor_get(v_l_86_, 4);
lean_dec(v_unused_687_);
v_unused_688_ = lean_ctor_get(v_l_86_, 3);
lean_dec(v_unused_688_);
v___x_675_ = v_l_86_;
v_isShared_676_ = v_isSharedCheck_686_;
goto v_resetjp_674_;
}
else
{
lean_inc(v_v_673_);
lean_inc(v_k_672_);
lean_inc(v_size_671_);
lean_dec(v_l_86_);
v___x_675_ = lean_box(0);
v_isShared_676_ = v_isSharedCheck_686_;
goto v_resetjp_674_;
}
v_resetjp_674_:
{
lean_object* v_size_677_; lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_681_; 
v_size_677_ = lean_ctor_get(v_r_670_, 0);
v___x_678_ = lean_nat_add(v___x_578_, v_size_671_);
lean_dec(v_size_671_);
v___x_679_ = lean_nat_add(v___x_578_, v_size_677_);
if (v_isShared_676_ == 0)
{
lean_ctor_set(v___x_675_, 4, v_impl_577_);
lean_ctor_set(v___x_675_, 3, v_r_670_);
lean_ctor_set(v___x_675_, 2, v_v_85_);
lean_ctor_set(v___x_675_, 1, v_k_84_);
lean_ctor_set(v___x_675_, 0, v___x_679_);
v___x_681_ = v___x_675_;
goto v_reusejp_680_;
}
else
{
lean_object* v_reuseFailAlloc_685_; 
v_reuseFailAlloc_685_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_685_, 0, v___x_679_);
lean_ctor_set(v_reuseFailAlloc_685_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_685_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_685_, 3, v_r_670_);
lean_ctor_set(v_reuseFailAlloc_685_, 4, v_impl_577_);
v___x_681_ = v_reuseFailAlloc_685_;
goto v_reusejp_680_;
}
v_reusejp_680_:
{
lean_object* v___x_683_; 
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v___x_681_);
lean_ctor_set(v___x_89_, 3, v_l_669_);
lean_ctor_set(v___x_89_, 2, v_v_673_);
lean_ctor_set(v___x_89_, 1, v_k_672_);
lean_ctor_set(v___x_89_, 0, v___x_678_);
v___x_683_ = v___x_89_;
goto v_reusejp_682_;
}
else
{
lean_object* v_reuseFailAlloc_684_; 
v_reuseFailAlloc_684_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_684_, 0, v___x_678_);
lean_ctor_set(v_reuseFailAlloc_684_, 1, v_k_672_);
lean_ctor_set(v_reuseFailAlloc_684_, 2, v_v_673_);
lean_ctor_set(v_reuseFailAlloc_684_, 3, v_l_669_);
lean_ctor_set(v_reuseFailAlloc_684_, 4, v___x_681_);
v___x_683_ = v_reuseFailAlloc_684_;
goto v_reusejp_682_;
}
v_reusejp_682_:
{
return v___x_683_;
}
}
}
}
else
{
lean_object* v_k_689_; lean_object* v_v_690_; lean_object* v___x_692_; uint8_t v_isShared_693_; uint8_t v_isSharedCheck_701_; 
v_k_689_ = lean_ctor_get(v_l_86_, 1);
v_v_690_ = lean_ctor_get(v_l_86_, 2);
v_isSharedCheck_701_ = !lean_is_exclusive(v_l_86_);
if (v_isSharedCheck_701_ == 0)
{
lean_object* v_unused_702_; lean_object* v_unused_703_; lean_object* v_unused_704_; 
v_unused_702_ = lean_ctor_get(v_l_86_, 4);
lean_dec(v_unused_702_);
v_unused_703_ = lean_ctor_get(v_l_86_, 3);
lean_dec(v_unused_703_);
v_unused_704_ = lean_ctor_get(v_l_86_, 0);
lean_dec(v_unused_704_);
v___x_692_ = v_l_86_;
v_isShared_693_ = v_isSharedCheck_701_;
goto v_resetjp_691_;
}
else
{
lean_inc(v_v_690_);
lean_inc(v_k_689_);
lean_dec(v_l_86_);
v___x_692_ = lean_box(0);
v_isShared_693_ = v_isSharedCheck_701_;
goto v_resetjp_691_;
}
v_resetjp_691_:
{
lean_object* v___x_694_; lean_object* v___x_696_; 
v___x_694_ = lean_unsigned_to_nat(3u);
if (v_isShared_693_ == 0)
{
lean_ctor_set(v___x_692_, 3, v_r_670_);
lean_ctor_set(v___x_692_, 2, v_v_85_);
lean_ctor_set(v___x_692_, 1, v_k_84_);
lean_ctor_set(v___x_692_, 0, v___x_578_);
v___x_696_ = v___x_692_;
goto v_reusejp_695_;
}
else
{
lean_object* v_reuseFailAlloc_700_; 
v_reuseFailAlloc_700_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_700_, 0, v___x_578_);
lean_ctor_set(v_reuseFailAlloc_700_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_700_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_700_, 3, v_r_670_);
lean_ctor_set(v_reuseFailAlloc_700_, 4, v_r_670_);
v___x_696_ = v_reuseFailAlloc_700_;
goto v_reusejp_695_;
}
v_reusejp_695_:
{
lean_object* v___x_698_; 
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v___x_696_);
lean_ctor_set(v___x_89_, 3, v_l_669_);
lean_ctor_set(v___x_89_, 2, v_v_690_);
lean_ctor_set(v___x_89_, 1, v_k_689_);
lean_ctor_set(v___x_89_, 0, v___x_694_);
v___x_698_ = v___x_89_;
goto v_reusejp_697_;
}
else
{
lean_object* v_reuseFailAlloc_699_; 
v_reuseFailAlloc_699_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_699_, 0, v___x_694_);
lean_ctor_set(v_reuseFailAlloc_699_, 1, v_k_689_);
lean_ctor_set(v_reuseFailAlloc_699_, 2, v_v_690_);
lean_ctor_set(v_reuseFailAlloc_699_, 3, v_l_669_);
lean_ctor_set(v_reuseFailAlloc_699_, 4, v___x_696_);
v___x_698_ = v_reuseFailAlloc_699_;
goto v_reusejp_697_;
}
v_reusejp_697_:
{
return v___x_698_;
}
}
}
}
}
else
{
lean_object* v_r_705_; 
v_r_705_ = lean_ctor_get(v_l_86_, 4);
lean_inc(v_r_705_);
if (!lean_is_scalar(v_r_705_))
{
lean_object* v_k_706_; lean_object* v_v_707_; lean_object* v___x_709_; uint8_t v_isShared_710_; uint8_t v_isSharedCheck_730_; 
lean_inc(v_l_669_);
v_k_706_ = lean_ctor_get(v_l_86_, 1);
v_v_707_ = lean_ctor_get(v_l_86_, 2);
v_isSharedCheck_730_ = !lean_is_exclusive(v_l_86_);
if (v_isSharedCheck_730_ == 0)
{
lean_object* v_unused_731_; lean_object* v_unused_732_; lean_object* v_unused_733_; 
v_unused_731_ = lean_ctor_get(v_l_86_, 4);
lean_dec(v_unused_731_);
v_unused_732_ = lean_ctor_get(v_l_86_, 3);
lean_dec(v_unused_732_);
v_unused_733_ = lean_ctor_get(v_l_86_, 0);
lean_dec(v_unused_733_);
v___x_709_ = v_l_86_;
v_isShared_710_ = v_isSharedCheck_730_;
goto v_resetjp_708_;
}
else
{
lean_inc(v_v_707_);
lean_inc(v_k_706_);
lean_dec(v_l_86_);
v___x_709_ = lean_box(0);
v_isShared_710_ = v_isSharedCheck_730_;
goto v_resetjp_708_;
}
v_resetjp_708_:
{
lean_object* v_k_711_; lean_object* v_v_712_; lean_object* v___x_714_; uint8_t v_isShared_715_; uint8_t v_isSharedCheck_726_; 
v_k_711_ = lean_ctor_get(v_r_705_, 1);
v_v_712_ = lean_ctor_get(v_r_705_, 2);
v_isSharedCheck_726_ = !lean_is_exclusive(v_r_705_);
if (v_isSharedCheck_726_ == 0)
{
lean_object* v_unused_727_; lean_object* v_unused_728_; lean_object* v_unused_729_; 
v_unused_727_ = lean_ctor_get(v_r_705_, 4);
lean_dec(v_unused_727_);
v_unused_728_ = lean_ctor_get(v_r_705_, 3);
lean_dec(v_unused_728_);
v_unused_729_ = lean_ctor_get(v_r_705_, 0);
lean_dec(v_unused_729_);
v___x_714_ = v_r_705_;
v_isShared_715_ = v_isSharedCheck_726_;
goto v_resetjp_713_;
}
else
{
lean_inc(v_v_712_);
lean_inc(v_k_711_);
lean_dec(v_r_705_);
v___x_714_ = lean_box(0);
v_isShared_715_ = v_isSharedCheck_726_;
goto v_resetjp_713_;
}
v_resetjp_713_:
{
lean_object* v___x_716_; lean_object* v___x_718_; 
v___x_716_ = lean_unsigned_to_nat(3u);
if (v_isShared_715_ == 0)
{
lean_ctor_set(v___x_714_, 4, v_l_669_);
lean_ctor_set(v___x_714_, 3, v_l_669_);
lean_ctor_set(v___x_714_, 2, v_v_707_);
lean_ctor_set(v___x_714_, 1, v_k_706_);
lean_ctor_set(v___x_714_, 0, v___x_578_);
v___x_718_ = v___x_714_;
goto v_reusejp_717_;
}
else
{
lean_object* v_reuseFailAlloc_725_; 
v_reuseFailAlloc_725_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_725_, 0, v___x_578_);
lean_ctor_set(v_reuseFailAlloc_725_, 1, v_k_706_);
lean_ctor_set(v_reuseFailAlloc_725_, 2, v_v_707_);
lean_ctor_set(v_reuseFailAlloc_725_, 3, v_l_669_);
lean_ctor_set(v_reuseFailAlloc_725_, 4, v_l_669_);
v___x_718_ = v_reuseFailAlloc_725_;
goto v_reusejp_717_;
}
v_reusejp_717_:
{
lean_object* v___x_720_; 
if (v_isShared_710_ == 0)
{
lean_ctor_set(v___x_709_, 4, v_l_669_);
lean_ctor_set(v___x_709_, 2, v_v_85_);
lean_ctor_set(v___x_709_, 1, v_k_84_);
lean_ctor_set(v___x_709_, 0, v___x_578_);
v___x_720_ = v___x_709_;
goto v_reusejp_719_;
}
else
{
lean_object* v_reuseFailAlloc_724_; 
v_reuseFailAlloc_724_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_724_, 0, v___x_578_);
lean_ctor_set(v_reuseFailAlloc_724_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_724_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_724_, 3, v_l_669_);
lean_ctor_set(v_reuseFailAlloc_724_, 4, v_l_669_);
v___x_720_ = v_reuseFailAlloc_724_;
goto v_reusejp_719_;
}
v_reusejp_719_:
{
lean_object* v___x_722_; 
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v___x_720_);
lean_ctor_set(v___x_89_, 3, v___x_718_);
lean_ctor_set(v___x_89_, 2, v_v_712_);
lean_ctor_set(v___x_89_, 1, v_k_711_);
lean_ctor_set(v___x_89_, 0, v___x_716_);
v___x_722_ = v___x_89_;
goto v_reusejp_721_;
}
else
{
lean_object* v_reuseFailAlloc_723_; 
v_reuseFailAlloc_723_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_723_, 0, v___x_716_);
lean_ctor_set(v_reuseFailAlloc_723_, 1, v_k_711_);
lean_ctor_set(v_reuseFailAlloc_723_, 2, v_v_712_);
lean_ctor_set(v_reuseFailAlloc_723_, 3, v___x_718_);
lean_ctor_set(v_reuseFailAlloc_723_, 4, v___x_720_);
v___x_722_ = v_reuseFailAlloc_723_;
goto v_reusejp_721_;
}
v_reusejp_721_:
{
return v___x_722_;
}
}
}
}
}
}
else
{
lean_object* v___x_734_; lean_object* v___x_736_; 
v___x_734_ = lean_unsigned_to_nat(2u);
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v_r_705_);
lean_ctor_set(v___x_89_, 0, v___x_734_);
v___x_736_ = v___x_89_;
goto v_reusejp_735_;
}
else
{
lean_object* v_reuseFailAlloc_737_; 
v_reuseFailAlloc_737_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_737_, 0, v___x_734_);
lean_ctor_set(v_reuseFailAlloc_737_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_737_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_737_, 3, v_l_86_);
lean_ctor_set(v_reuseFailAlloc_737_, 4, v_r_705_);
v___x_736_ = v_reuseFailAlloc_737_;
goto v_reusejp_735_;
}
v_reusejp_735_:
{
return v___x_736_;
}
}
}
}
else
{
lean_object* v___x_739_; 
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v_l_86_);
lean_ctor_set(v___x_89_, 0, v___x_578_);
v___x_739_ = v___x_89_;
goto v_reusejp_738_;
}
else
{
lean_object* v_reuseFailAlloc_740_; 
v_reuseFailAlloc_740_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_740_, 0, v___x_578_);
lean_ctor_set(v_reuseFailAlloc_740_, 1, v_k_84_);
lean_ctor_set(v_reuseFailAlloc_740_, 2, v_v_85_);
lean_ctor_set(v_reuseFailAlloc_740_, 3, v_l_86_);
lean_ctor_set(v_reuseFailAlloc_740_, 4, v_l_86_);
v___x_739_ = v_reuseFailAlloc_740_;
goto v_reusejp_738_;
}
v_reusejp_738_:
{
return v___x_739_;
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
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1___redArg___boxed(lean_object* v_k_743_, lean_object* v_t_744_){
_start:
{
lean_object* v_res_745_; 
v_res_745_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1___redArg(v_k_743_, v_t_744_);
lean_dec(v_k_743_);
return v_res_745_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__3(lean_object* v_as_746_, size_t v_i_747_, size_t v_stop_748_, lean_object* v_b_749_){
_start:
{
uint8_t v___x_750_; 
v___x_750_ = lean_usize_dec_eq(v_i_747_, v_stop_748_);
if (v___x_750_ == 0)
{
lean_object* v___x_751_; lean_object* v___x_752_; size_t v___x_753_; size_t v___x_754_; 
v___x_751_ = lean_array_uget_borrowed(v_as_746_, v_i_747_);
v___x_752_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1___redArg(v___x_751_, v_b_749_);
v___x_753_ = ((size_t)1ULL);
v___x_754_ = lean_usize_add(v_i_747_, v___x_753_);
v_i_747_ = v___x_754_;
v_b_749_ = v___x_752_;
goto _start;
}
else
{
return v_b_749_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__3___boxed(lean_object* v_as_756_, lean_object* v_i_757_, lean_object* v_stop_758_, lean_object* v_b_759_){
_start:
{
size_t v_i_boxed_760_; size_t v_stop_boxed_761_; lean_object* v_res_762_; 
v_i_boxed_760_ = lean_unbox_usize(v_i_757_);
lean_dec(v_i_757_);
v_stop_boxed_761_ = lean_unbox_usize(v_stop_758_);
lean_dec(v_stop_758_);
v_res_762_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__3(v_as_756_, v_i_boxed_760_, v_stop_boxed_761_, v_b_759_);
lean_dec_ref(v_as_756_);
return v_res_762_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2_spec__2(lean_object* v_init_763_, lean_object* v_x_764_){
_start:
{
if (!lean_is_scalar(v_x_764_))
{
lean_object* v_k_765_; lean_object* v_l_766_; lean_object* v_r_767_; lean_object* v___x_768_; lean_object* v___x_769_; 
v_k_765_ = lean_ctor_get(v_x_764_, 1);
lean_inc(v_k_765_);
v_l_766_ = lean_ctor_get(v_x_764_, 3);
lean_inc(v_l_766_);
v_r_767_ = lean_ctor_get(v_x_764_, 4);
lean_inc(v_r_767_);
lean_dec_ref_known(v_x_764_, 5);
v___x_768_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2_spec__2(v_init_763_, v_l_766_);
v___x_769_ = lean_array_push(v___x_768_, v_k_765_);
v_init_763_ = v___x_769_;
v_x_764_ = v_r_767_;
goto _start;
}
else
{
return v_init_763_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___redArg(lean_object* v_as_771_, size_t v_lo_772_, size_t v_hi_773_, size_t v_i_774_, size_t v_k_775_){
_start:
{
lean_object* v___y_777_; uint8_t v___x_789_; 
v___x_789_ = lean_usize_dec_lt(v_k_775_, v_hi_773_);
if (v___x_789_ == 0)
{
uint8_t v___x_790_; 
v___x_790_ = lean_usize_dec_eq(v_lo_772_, v_hi_773_);
if (v___x_790_ == 0)
{
lean_object* v_as_791_; uint8_t v___x_792_; 
v_as_791_ = lean_array_uswap(v_as_771_, v_i_774_, v_hi_773_);
v___x_792_ = lean_usize_dec_le(v_hi_773_, v_i_774_);
if (v___x_792_ == 0)
{
lean_object* v___x_793_; size_t v___x_794_; size_t v___x_795_; 
v___x_793_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___redArg(v_as_791_, v_lo_772_, v_i_774_, v_lo_772_, v_lo_772_);
v___x_794_ = ((size_t)1ULL);
v___x_795_ = lean_usize_add(v_i_774_, v___x_794_);
v_as_771_ = v___x_793_;
v_lo_772_ = v___x_795_;
v_i_774_ = v___x_795_;
v_k_775_ = v___x_795_;
goto _start;
}
else
{
return v_as_791_;
}
}
else
{
return v_as_771_;
}
}
else
{
uint8_t v___x_797_; 
v___x_797_ = lean_usize_dec_eq(v_k_775_, v_lo_772_);
if (v___x_797_ == 0)
{
v___y_777_ = v_as_771_;
goto v___jp_776_;
}
else
{
size_t v___x_798_; size_t v___x_799_; size_t v___x_800_; size_t v_mid_801_; lean_object* v___y_803_; lean_object* v___y_809_; lean_object* v___x_814_; lean_object* v___x_815_; uint8_t v___x_816_; 
v___x_798_ = lean_usize_sub(v_hi_773_, v_lo_772_);
v___x_799_ = ((size_t)1ULL);
v___x_800_ = lean_usize_shift_right(v___x_798_, v___x_799_);
v_mid_801_ = lean_usize_add(v_lo_772_, v___x_800_);
v___x_814_ = lean_array_uget_borrowed(v_as_771_, v_mid_801_);
v___x_815_ = lean_array_uget_borrowed(v_as_771_, v_lo_772_);
v___x_816_ = l_Lean_Name_lt(v___x_814_, v___x_815_);
if (v___x_816_ == 0)
{
v___y_809_ = v_as_771_;
goto v___jp_808_;
}
else
{
lean_object* v___x_817_; 
v___x_817_ = lean_array_uswap(v_as_771_, v_lo_772_, v_mid_801_);
v___y_809_ = v___x_817_;
goto v___jp_808_;
}
v___jp_802_:
{
lean_object* v___x_804_; lean_object* v___x_805_; uint8_t v___x_806_; 
v___x_804_ = lean_array_uget_borrowed(v___y_803_, v_mid_801_);
v___x_805_ = lean_array_uget_borrowed(v___y_803_, v_hi_773_);
v___x_806_ = l_Lean_Name_lt(v___x_804_, v___x_805_);
if (v___x_806_ == 0)
{
v___y_777_ = v___y_803_;
goto v___jp_776_;
}
else
{
lean_object* v___x_807_; 
v___x_807_ = lean_array_uswap(v___y_803_, v_mid_801_, v_hi_773_);
v___y_777_ = v___x_807_;
goto v___jp_776_;
}
}
v___jp_808_:
{
lean_object* v___x_810_; lean_object* v___x_811_; uint8_t v___x_812_; 
v___x_810_ = lean_array_uget_borrowed(v___y_809_, v_hi_773_);
v___x_811_ = lean_array_uget_borrowed(v___y_809_, v_lo_772_);
v___x_812_ = l_Lean_Name_lt(v___x_810_, v___x_811_);
if (v___x_812_ == 0)
{
v___y_803_ = v___y_809_;
goto v___jp_802_;
}
else
{
lean_object* v___x_813_; 
v___x_813_ = lean_array_uswap(v___y_809_, v_lo_772_, v_hi_773_);
v___y_803_ = v___x_813_;
goto v___jp_802_;
}
}
}
}
v___jp_776_:
{
lean_object* v___x_778_; lean_object* v___x_779_; uint8_t v___x_780_; 
v___x_778_ = lean_array_uget_borrowed(v___y_777_, v_k_775_);
v___x_779_ = lean_array_uget_borrowed(v___y_777_, v_hi_773_);
v___x_780_ = l_Lean_Name_lt(v___x_778_, v___x_779_);
if (v___x_780_ == 0)
{
size_t v___x_781_; size_t v___x_782_; 
v___x_781_ = ((size_t)1ULL);
v___x_782_ = lean_usize_add(v_k_775_, v___x_781_);
v_as_771_ = v___y_777_;
v_k_775_ = v___x_782_;
goto _start;
}
else
{
lean_object* v___x_784_; size_t v___x_785_; size_t v___x_786_; size_t v___x_787_; 
v___x_784_ = lean_array_uswap(v___y_777_, v_i_774_, v_k_775_);
v___x_785_ = ((size_t)1ULL);
v___x_786_ = lean_usize_add(v_i_774_, v___x_785_);
v___x_787_ = lean_usize_add(v_k_775_, v___x_785_);
v_as_771_ = v___x_784_;
v_i_774_ = v___x_786_;
v_k_775_ = v___x_787_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___redArg___boxed(lean_object* v_as_818_, lean_object* v_lo_819_, lean_object* v_hi_820_, lean_object* v_i_821_, lean_object* v_k_822_){
_start:
{
size_t v_lo_boxed_823_; size_t v_hi_boxed_824_; size_t v_i_boxed_825_; size_t v_k_boxed_826_; lean_object* v_res_827_; 
v_lo_boxed_823_ = lean_unbox_usize(v_lo_819_);
lean_dec(v_lo_819_);
v_hi_boxed_824_ = lean_unbox_usize(v_hi_820_);
lean_dec(v_hi_820_);
v_i_boxed_825_ = lean_unbox_usize(v_i_821_);
lean_dec(v_i_821_);
v_k_boxed_826_ = lean_unbox_usize(v_k_822_);
lean_dec(v_k_822_);
v_res_827_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___redArg(v_as_818_, v_lo_boxed_823_, v_hi_boxed_824_, v_i_boxed_825_, v_k_boxed_826_);
return v_res_827_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__0(lean_object* v_as_829_, size_t v_i_830_, size_t v_stop_831_, lean_object* v_b_832_, lean_object* v___y_833_, lean_object* v___y_834_){
_start:
{
uint8_t v___x_835_; 
v___x_835_ = lean_usize_dec_eq(v_i_830_, v_stop_831_);
if (v___x_835_ == 0)
{
lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v_fst_838_; lean_object* v_snd_839_; size_t v___x_840_; size_t v___x_841_; 
v___x_836_ = lean_array_uget_borrowed(v_as_829_, v_i_830_);
lean_inc(v___x_836_);
v___x_837_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect(v___x_836_, v___y_833_, v___y_834_);
v_fst_838_ = lean_ctor_get(v___x_837_, 0);
lean_inc(v_fst_838_);
v_snd_839_ = lean_ctor_get(v___x_837_, 1);
lean_inc(v_snd_839_);
lean_dec_ref(v___x_837_);
v___x_840_ = ((size_t)1ULL);
v___x_841_ = lean_usize_add(v_i_830_, v___x_840_);
v_i_830_ = v___x_841_;
v_b_832_ = v_fst_838_;
v___y_834_ = v_snd_839_;
goto _start;
}
else
{
lean_object* v___x_843_; 
v___x_843_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_843_, 0, v_b_832_);
lean_ctor_set(v___x_843_, 1, v___y_834_);
return v___x_843_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(lean_object* v_e_844_, lean_object* v___y_845_, lean_object* v___y_846_){
_start:
{
lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; uint8_t v___x_851_; 
v___x_847_ = l_Lean_Expr_getUsedConstants(v_e_844_);
v___x_848_ = lean_unsigned_to_nat(0u);
v___x_849_ = lean_array_get_size(v___x_847_);
v___x_850_ = lean_box(0);
v___x_851_ = lean_nat_dec_lt(v___x_848_, v___x_849_);
if (v___x_851_ == 0)
{
lean_object* v___x_852_; 
lean_dec_ref(v___x_847_);
v___x_852_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_852_, 0, v___x_850_);
lean_ctor_set(v___x_852_, 1, v___y_846_);
return v___x_852_;
}
else
{
size_t v___x_853_; size_t v___x_854_; lean_object* v___x_855_; 
v___x_853_ = ((size_t)0ULL);
v___x_854_ = lean_usize_of_nat(v___x_849_);
v___x_855_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__0(v___x_847_, v___x_853_, v___x_854_, v___x_850_, v___y_845_, v___y_846_);
lean_dec_ref(v___x_847_);
return v___x_855_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect(lean_object* v_c_856_, lean_object* v_a_857_, lean_object* v_a_858_){
_start:
{
lean_object* v___y_860_; lean_object* v_env_863_; uint8_t v_localOnly_864_; lean_object* v_seen_865_; lean_object* v_axioms_866_; lean_object* v_unresolved_867_; lean_object* v_index_868_; lean_object* v_stack_869_; lean_object* v_lowlink_870_; lean_object* v___y_872_; lean_object* v___y_873_; lean_object* v_seen_874_; lean_object* v_index_875_; lean_object* v_stack_876_; lean_object* v_lowlink_877_; lean_object* v___x_886_; 
v_env_863_ = lean_ctor_get(v_a_857_, 0);
v_localOnly_864_ = lean_ctor_get_uint8(v_a_857_, sizeof(void*)*1);
v_seen_865_ = lean_ctor_get(v_a_858_, 0);
v_axioms_866_ = lean_ctor_get(v_a_858_, 1);
v_unresolved_867_ = lean_ctor_get(v_a_858_, 2);
v_index_868_ = lean_ctor_get(v_a_858_, 3);
v_stack_869_ = lean_ctor_get(v_a_858_, 4);
v_lowlink_870_ = lean_ctor_get(v_a_858_, 5);
v___x_886_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_seen_865_, v_c_856_);
if (lean_obj_tag(v___x_886_) == 1)
{
lean_object* v___x_888_; uint8_t v_isShared_889_; uint8_t v_isSharedCheck_906_; 
lean_inc(v_lowlink_870_);
lean_inc_ref(v_stack_869_);
lean_inc(v_index_868_);
lean_inc(v_unresolved_867_);
lean_inc(v_axioms_866_);
lean_inc(v_seen_865_);
lean_dec(v_c_856_);
v_isSharedCheck_906_ = !lean_is_exclusive(v_a_858_);
if (v_isSharedCheck_906_ == 0)
{
lean_object* v_unused_907_; lean_object* v_unused_908_; lean_object* v_unused_909_; lean_object* v_unused_910_; lean_object* v_unused_911_; lean_object* v_unused_912_; 
v_unused_907_ = lean_ctor_get(v_a_858_, 5);
lean_dec(v_unused_907_);
v_unused_908_ = lean_ctor_get(v_a_858_, 4);
lean_dec(v_unused_908_);
v_unused_909_ = lean_ctor_get(v_a_858_, 3);
lean_dec(v_unused_909_);
v_unused_910_ = lean_ctor_get(v_a_858_, 2);
lean_dec(v_unused_910_);
v_unused_911_ = lean_ctor_get(v_a_858_, 1);
lean_dec(v_unused_911_);
v_unused_912_ = lean_ctor_get(v_a_858_, 0);
lean_dec(v_unused_912_);
v___x_888_ = v_a_858_;
v_isShared_889_ = v_isSharedCheck_906_;
goto v_resetjp_887_;
}
else
{
lean_dec(v_a_858_);
v___x_888_ = lean_box(0);
v_isShared_889_ = v_isSharedCheck_906_;
goto v_resetjp_887_;
}
v_resetjp_887_:
{
lean_object* v_val_890_; lean_object* v_axioms_891_; lean_object* v_unresolved_892_; lean_object* v___x_894_; uint8_t v_isShared_895_; uint8_t v_isSharedCheck_905_; 
v_val_890_ = lean_ctor_get(v___x_886_, 0);
lean_inc(v_val_890_);
lean_dec_ref_known(v___x_886_, 1);
v_axioms_891_ = lean_ctor_get(v_val_890_, 0);
v_unresolved_892_ = lean_ctor_get(v_val_890_, 1);
v_isSharedCheck_905_ = !lean_is_exclusive(v_val_890_);
if (v_isSharedCheck_905_ == 0)
{
v___x_894_ = v_val_890_;
v_isShared_895_ = v_isSharedCheck_905_;
goto v_resetjp_893_;
}
else
{
lean_inc(v_unresolved_892_);
lean_inc(v_axioms_891_);
lean_dec(v_val_890_);
v___x_894_ = lean_box(0);
v_isShared_895_ = v_isSharedCheck_905_;
goto v_resetjp_893_;
}
v_resetjp_893_:
{
lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_899_; 
v___x_896_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray(v_axioms_866_, v_axioms_891_);
lean_dec_ref(v_axioms_891_);
v___x_897_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray(v_unresolved_867_, v_unresolved_892_);
lean_dec_ref(v_unresolved_892_);
if (v_isShared_889_ == 0)
{
lean_ctor_set(v___x_888_, 2, v___x_897_);
lean_ctor_set(v___x_888_, 1, v___x_896_);
v___x_899_ = v___x_888_;
goto v_reusejp_898_;
}
else
{
lean_object* v_reuseFailAlloc_904_; 
v_reuseFailAlloc_904_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_904_, 0, v_seen_865_);
lean_ctor_set(v_reuseFailAlloc_904_, 1, v___x_896_);
lean_ctor_set(v_reuseFailAlloc_904_, 2, v___x_897_);
lean_ctor_set(v_reuseFailAlloc_904_, 3, v_index_868_);
lean_ctor_set(v_reuseFailAlloc_904_, 4, v_stack_869_);
lean_ctor_set(v_reuseFailAlloc_904_, 5, v_lowlink_870_);
v___x_899_ = v_reuseFailAlloc_904_;
goto v_reusejp_898_;
}
v_reusejp_898_:
{
lean_object* v___x_900_; lean_object* v___x_902_; 
v___x_900_ = lean_box(0);
if (v_isShared_895_ == 0)
{
lean_ctor_set(v___x_894_, 1, v___x_899_);
lean_ctor_set(v___x_894_, 0, v___x_900_);
v___x_902_ = v___x_894_;
goto v_reusejp_901_;
}
else
{
lean_object* v_reuseFailAlloc_903_; 
v_reuseFailAlloc_903_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_903_, 0, v___x_900_);
lean_ctor_set(v_reuseFailAlloc_903_, 1, v___x_899_);
v___x_902_ = v_reuseFailAlloc_903_;
goto v_reusejp_901_;
}
v_reusejp_901_:
{
return v___x_902_;
}
}
}
}
}
else
{
lean_object* v___x_913_; 
lean_dec(v___x_886_);
v___x_913_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_index_868_, v_c_856_);
if (lean_obj_tag(v___x_913_) == 1)
{
lean_object* v_val_914_; uint8_t v___x_915_; 
lean_dec(v_c_856_);
v_val_914_ = lean_ctor_get(v___x_913_, 0);
lean_inc(v_val_914_);
lean_dec_ref_known(v___x_913_, 1);
v___x_915_ = lean_nat_dec_le(v_lowlink_870_, v_val_914_);
if (v___x_915_ == 0)
{
lean_object* v___x_917_; uint8_t v_isShared_918_; uint8_t v_isSharedCheck_922_; 
lean_inc_ref(v_stack_869_);
lean_inc(v_index_868_);
lean_inc(v_unresolved_867_);
lean_inc(v_axioms_866_);
lean_inc(v_seen_865_);
v_isSharedCheck_922_ = !lean_is_exclusive(v_a_858_);
if (v_isSharedCheck_922_ == 0)
{
lean_object* v_unused_923_; lean_object* v_unused_924_; lean_object* v_unused_925_; lean_object* v_unused_926_; lean_object* v_unused_927_; lean_object* v_unused_928_; 
v_unused_923_ = lean_ctor_get(v_a_858_, 5);
lean_dec(v_unused_923_);
v_unused_924_ = lean_ctor_get(v_a_858_, 4);
lean_dec(v_unused_924_);
v_unused_925_ = lean_ctor_get(v_a_858_, 3);
lean_dec(v_unused_925_);
v_unused_926_ = lean_ctor_get(v_a_858_, 2);
lean_dec(v_unused_926_);
v_unused_927_ = lean_ctor_get(v_a_858_, 1);
lean_dec(v_unused_927_);
v_unused_928_ = lean_ctor_get(v_a_858_, 0);
lean_dec(v_unused_928_);
v___x_917_ = v_a_858_;
v_isShared_918_ = v_isSharedCheck_922_;
goto v_resetjp_916_;
}
else
{
lean_dec(v_a_858_);
v___x_917_ = lean_box(0);
v_isShared_918_ = v_isSharedCheck_922_;
goto v_resetjp_916_;
}
v_resetjp_916_:
{
lean_object* v___x_920_; 
if (v_isShared_918_ == 0)
{
lean_ctor_set(v___x_917_, 5, v_val_914_);
v___x_920_ = v___x_917_;
goto v_reusejp_919_;
}
else
{
lean_object* v_reuseFailAlloc_921_; 
v_reuseFailAlloc_921_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_921_, 0, v_seen_865_);
lean_ctor_set(v_reuseFailAlloc_921_, 1, v_axioms_866_);
lean_ctor_set(v_reuseFailAlloc_921_, 2, v_unresolved_867_);
lean_ctor_set(v_reuseFailAlloc_921_, 3, v_index_868_);
lean_ctor_set(v_reuseFailAlloc_921_, 4, v_stack_869_);
lean_ctor_set(v_reuseFailAlloc_921_, 5, v_val_914_);
v___x_920_ = v_reuseFailAlloc_921_;
goto v_reusejp_919_;
}
v_reusejp_919_:
{
v___y_860_ = v___x_920_;
goto v___jp_859_;
}
}
}
else
{
lean_dec(v_val_914_);
v___y_860_ = v_a_858_;
goto v___jp_859_;
}
}
else
{
lean_object* v___x_930_; uint8_t v_isShared_931_; uint8_t v_isSharedCheck_1187_; 
lean_inc(v_lowlink_870_);
lean_inc_ref(v_stack_869_);
lean_inc(v_index_868_);
lean_inc(v_unresolved_867_);
lean_inc(v_axioms_866_);
lean_inc(v_seen_865_);
lean_dec(v___x_913_);
v_isSharedCheck_1187_ = !lean_is_exclusive(v_a_858_);
if (v_isSharedCheck_1187_ == 0)
{
lean_object* v_unused_1188_; lean_object* v_unused_1189_; lean_object* v_unused_1190_; lean_object* v_unused_1191_; lean_object* v_unused_1192_; lean_object* v_unused_1193_; 
v_unused_1188_ = lean_ctor_get(v_a_858_, 5);
lean_dec(v_unused_1188_);
v_unused_1189_ = lean_ctor_get(v_a_858_, 4);
lean_dec(v_unused_1189_);
v_unused_1190_ = lean_ctor_get(v_a_858_, 3);
lean_dec(v_unused_1190_);
v_unused_1191_ = lean_ctor_get(v_a_858_, 2);
lean_dec(v_unused_1191_);
v_unused_1192_ = lean_ctor_get(v_a_858_, 1);
lean_dec(v_unused_1192_);
v_unused_1193_ = lean_ctor_get(v_a_858_, 0);
lean_dec(v_unused_1193_);
v___x_930_ = v_a_858_;
v_isShared_931_ = v_isSharedCheck_1187_;
goto v_resetjp_929_;
}
else
{
lean_dec(v_a_858_);
v___x_930_ = lean_box(0);
v_isShared_931_ = v_isSharedCheck_1187_;
goto v_resetjp_929_;
}
v_resetjp_929_:
{
lean_object* v___x_932_; lean_object* v___y_934_; lean_object* v___y_935_; lean_object* v___y_936_; lean_object* v___y_937_; lean_object* v___y_938_; lean_object* v___y_939_; lean_object* v___y_940_; lean_object* v___y_941_; lean_object* v___y_944_; lean_object* v___y_945_; lean_object* v___y_946_; lean_object* v___y_947_; lean_object* v___y_948_; lean_object* v___y_949_; lean_object* v___y_950_; lean_object* v___y_951_; lean_object* v___y_952_; lean_object* v___y_953_; lean_object* v___y_954_; lean_object* v___y_960_; lean_object* v___y_961_; lean_object* v___y_962_; lean_object* v___y_963_; lean_object* v___y_964_; lean_object* v___y_965_; lean_object* v___y_966_; lean_object* v___y_967_; lean_object* v___y_968_; lean_object* v___y_969_; lean_object* v___y_984_; lean_object* v___y_985_; lean_object* v___y_986_; lean_object* v___y_987_; lean_object* v___y_988_; lean_object* v___y_989_; lean_object* v___y_990_; lean_object* v___y_991_; lean_object* v___y_992_; lean_object* v___y_993_; lean_object* v___y_994_; lean_object* v___y_995_; lean_object* v___y_996_; lean_object* v___y_997_; lean_object* v___y_1006_; lean_object* v___y_1007_; lean_object* v___y_1008_; lean_object* v___y_1009_; lean_object* v___y_1010_; lean_object* v___y_1011_; lean_object* v___y_1012_; lean_object* v___y_1013_; lean_object* v___y_1014_; lean_object* v___y_1015_; lean_object* v___y_1016_; lean_object* v___y_1017_; lean_object* v___y_1018_; lean_object* v___y_1019_; lean_object* v___y_1022_; lean_object* v___y_1023_; lean_object* v___y_1024_; lean_object* v___y_1025_; lean_object* v___y_1026_; lean_object* v___y_1027_; lean_object* v___y_1028_; lean_object* v___y_1029_; lean_object* v___y_1030_; lean_object* v___y_1031_; lean_object* v___y_1032_; lean_object* v___y_1033_; lean_object* v___y_1041_; lean_object* v___y_1042_; lean_object* v___y_1043_; lean_object* v___y_1044_; lean_object* v___y_1045_; lean_object* v___y_1046_; lean_object* v___y_1047_; lean_object* v___y_1048_; lean_object* v___y_1049_; lean_object* v___y_1050_; lean_object* v___y_1051_; lean_object* v___y_1054_; lean_object* v___y_1055_; lean_object* v___y_1056_; lean_object* v___y_1057_; lean_object* v___y_1058_; lean_object* v___y_1059_; lean_object* v___y_1060_; lean_object* v___y_1061_; lean_object* v___y_1062_; lean_object* v___y_1063_; lean_object* v___y_1064_; lean_object* v___y_1065_; lean_object* v___y_1066_; lean_object* v___y_1067_; lean_object* v___y_1076_; lean_object* v___y_1077_; lean_object* v___y_1078_; lean_object* v___y_1079_; lean_object* v___y_1080_; lean_object* v___y_1081_; lean_object* v___y_1082_; lean_object* v___y_1083_; lean_object* v___y_1084_; lean_object* v___y_1085_; lean_object* v___y_1086_; lean_object* v___y_1087_; lean_object* v___y_1088_; lean_object* v___y_1089_; lean_object* v___y_1092_; lean_object* v___y_1093_; lean_object* v___y_1094_; lean_object* v___y_1095_; lean_object* v___y_1096_; lean_object* v___y_1097_; lean_object* v___y_1098_; lean_object* v___y_1099_; lean_object* v___y_1110_; lean_object* v_seen_1111_; lean_object* v_axioms_1112_; lean_object* v_unresolved_1113_; lean_object* v_index_1114_; lean_object* v_stack_1115_; lean_object* v_lowlink_1116_; lean_object* v___y_1120_; lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1131_; 
v___x_932_ = lean_array_get_size(v_stack_869_);
v___x_1127_ = l_Lean_NameSet_empty;
lean_inc_n(v_c_856_, 2);
v___x_1128_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_c_856_, v___x_932_, v_index_868_);
v___x_1129_ = lean_array_push(v_stack_869_, v_c_856_);
lean_inc_ref(v___x_1129_);
lean_inc(v___x_1128_);
lean_inc(v_seen_865_);
if (v_isShared_931_ == 0)
{
lean_ctor_set(v___x_930_, 5, v___x_932_);
lean_ctor_set(v___x_930_, 4, v___x_1129_);
lean_ctor_set(v___x_930_, 3, v___x_1128_);
lean_ctor_set(v___x_930_, 2, v___x_1127_);
lean_ctor_set(v___x_930_, 1, v___x_1127_);
v___x_1131_ = v___x_930_;
goto v_reusejp_1130_;
}
else
{
lean_object* v_reuseFailAlloc_1186_; 
v_reuseFailAlloc_1186_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1186_, 0, v_seen_865_);
lean_ctor_set(v_reuseFailAlloc_1186_, 1, v___x_1127_);
lean_ctor_set(v_reuseFailAlloc_1186_, 2, v___x_1127_);
lean_ctor_set(v_reuseFailAlloc_1186_, 3, v___x_1128_);
lean_ctor_set(v_reuseFailAlloc_1186_, 4, v___x_1129_);
lean_ctor_set(v_reuseFailAlloc_1186_, 5, v___x_932_);
v___x_1131_ = v_reuseFailAlloc_1186_;
goto v_reusejp_1130_;
}
v___jp_933_:
{
lean_object* v___x_942_; 
lean_dec(v___y_939_);
lean_dec(v___y_938_);
v___x_942_ = l_Array_shrink___redArg(v___y_940_, v___x_932_);
v___y_872_ = v___y_935_;
v___y_873_ = v___y_937_;
v_seen_874_ = v___y_934_;
v_index_875_ = v___y_941_;
v_stack_876_ = v___x_942_;
v_lowlink_877_ = v___y_936_;
goto v___jp_871_;
}
v___jp_943_:
{
uint8_t v___x_955_; 
v___x_955_ = lean_nat_dec_lt(v___y_944_, v___y_945_);
lean_dec(v___y_944_);
if (v___x_955_ == 0)
{
lean_dec_ref(v___y_950_);
lean_dec(v___y_945_);
v___y_934_ = v___y_954_;
v___y_935_ = v___y_946_;
v___y_936_ = v___y_947_;
v___y_937_ = v___y_949_;
v___y_938_ = v___y_951_;
v___y_939_ = v___y_953_;
v___y_940_ = v___y_952_;
v___y_941_ = v___y_948_;
goto v___jp_933_;
}
else
{
size_t v___x_956_; size_t v___x_957_; lean_object* v___x_958_; 
v___x_956_ = ((size_t)0ULL);
v___x_957_ = lean_usize_of_nat(v___y_945_);
lean_dec(v___y_945_);
v___x_958_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__3(v___y_950_, v___x_956_, v___x_957_, v___y_948_);
lean_dec_ref(v___y_950_);
v___y_934_ = v___y_954_;
v___y_935_ = v___y_946_;
v___y_936_ = v___y_947_;
v___y_937_ = v___y_949_;
v___y_938_ = v___y_951_;
v___y_939_ = v___y_953_;
v___y_940_ = v___y_952_;
v___y_941_ = v___x_958_;
goto v___jp_933_;
}
}
v___jp_959_:
{
uint8_t v___x_970_; 
v___x_970_ = lean_nat_dec_eq(v___y_963_, v___x_932_);
if (v___x_970_ == 0)
{
lean_object* v_seen_971_; lean_object* v_index_972_; lean_object* v_stack_973_; lean_object* v_lowlink_974_; 
lean_dec_ref(v___y_968_);
lean_dec(v___y_967_);
lean_dec(v___y_966_);
lean_dec(v___y_964_);
lean_dec(v___y_963_);
lean_dec(v___y_961_);
lean_dec(v___y_960_);
v_seen_971_ = lean_ctor_get(v___y_965_, 0);
lean_inc(v_seen_971_);
v_index_972_ = lean_ctor_get(v___y_965_, 3);
lean_inc(v_index_972_);
v_stack_973_ = lean_ctor_get(v___y_965_, 4);
lean_inc_ref(v_stack_973_);
v_lowlink_974_ = lean_ctor_get(v___y_965_, 5);
lean_inc(v_lowlink_974_);
lean_dec_ref(v___y_965_);
v___y_872_ = v___y_962_;
v___y_873_ = v___y_969_;
v_seen_874_ = v_seen_971_;
v_index_875_ = v_index_972_;
v_stack_876_ = v_stack_973_;
v_lowlink_877_ = v_lowlink_974_;
goto v___jp_871_;
}
else
{
lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; uint8_t v___x_978_; 
lean_dec_ref(v___y_965_);
v___x_975_ = lean_array_get_size(v___y_968_);
v___x_976_ = l_Array_extract___redArg(v___y_968_, v___x_932_, v___x_975_);
v___x_977_ = lean_array_get_size(v___x_976_);
v___x_978_ = lean_nat_dec_lt(v___y_960_, v___x_977_);
if (v___x_978_ == 0)
{
v___y_944_ = v___y_960_;
v___y_945_ = v___x_977_;
v___y_946_ = v___y_962_;
v___y_947_ = v___y_963_;
v___y_948_ = v___y_964_;
v___y_949_ = v___y_969_;
v___y_950_ = v___x_976_;
v___y_951_ = v___y_966_;
v___y_952_ = v___y_968_;
v___y_953_ = v___y_967_;
v___y_954_ = v___y_961_;
goto v___jp_943_;
}
else
{
lean_object* v___x_979_; size_t v___x_980_; size_t v___x_981_; lean_object* v___x_982_; 
lean_inc_ref(v___y_969_);
lean_inc_ref(v___y_962_);
v___x_979_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_979_, 0, v___y_962_);
lean_ctor_set(v___x_979_, 1, v___y_969_);
v___x_980_ = ((size_t)0ULL);
v___x_981_ = lean_usize_of_nat(v___x_977_);
v___x_982_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__4(v___x_979_, v___x_976_, v___x_980_, v___x_981_, v___y_961_);
v___y_944_ = v___y_960_;
v___y_945_ = v___x_977_;
v___y_946_ = v___y_962_;
v___y_947_ = v___y_963_;
v___y_948_ = v___y_964_;
v___y_949_ = v___y_969_;
v___y_950_ = v___x_976_;
v___y_951_ = v___y_966_;
v___y_952_ = v___y_968_;
v___y_953_ = v___y_967_;
v___y_954_ = v___x_982_;
goto v___jp_943_;
}
}
}
v___jp_983_:
{
size_t v___x_998_; lean_object* v___x_999_; uint8_t v___x_1000_; 
v___x_998_ = lean_usize_of_nat(v___y_985_);
v___x_999_ = lean_usize_to_nat(v___x_998_);
v___x_1000_ = lean_nat_dec_eq(v___x_999_, v___y_985_);
lean_dec(v___x_999_);
if (v___x_1000_ == 0)
{
lean_object* v___x_1001_; 
lean_inc_ref(v___y_984_);
v___x_1001_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___y_984_, v___y_985_, v___y_988_, v___y_990_, v___y_997_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_997_);
lean_dec(v___y_985_);
v___y_960_ = v___y_993_;
v___y_961_ = v___y_986_;
v___y_962_ = v___y_987_;
v___y_963_ = v___y_994_;
v___y_964_ = v___y_989_;
v___y_965_ = v___y_995_;
v___y_966_ = v___y_991_;
v___y_967_ = v___y_996_;
v___y_968_ = v___y_992_;
v___y_969_ = v___x_1001_;
goto v___jp_959_;
}
else
{
size_t v_lo_1002_; size_t v_hi_1003_; lean_object* v___x_1004_; 
lean_dec(v___y_985_);
v_lo_1002_ = lean_usize_of_nat(v___y_990_);
lean_dec(v___y_990_);
v_hi_1003_ = lean_usize_of_nat(v___y_997_);
lean_dec(v___y_997_);
v___x_1004_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___redArg(v___y_988_, v_lo_1002_, v_hi_1003_, v_lo_1002_, v_lo_1002_);
v___y_960_ = v___y_993_;
v___y_961_ = v___y_986_;
v___y_962_ = v___y_987_;
v___y_963_ = v___y_994_;
v___y_964_ = v___y_989_;
v___y_965_ = v___y_995_;
v___y_966_ = v___y_991_;
v___y_967_ = v___y_996_;
v___y_968_ = v___y_992_;
v___y_969_ = v___x_1004_;
goto v___jp_959_;
}
}
v___jp_1005_:
{
uint8_t v___x_1020_; 
v___x_1020_ = lean_nat_dec_le(v___y_1019_, v___y_1014_);
if (v___x_1020_ == 0)
{
lean_dec(v___y_1014_);
lean_inc(v___y_1019_);
v___y_984_ = v___y_1006_;
v___y_985_ = v___y_1007_;
v___y_986_ = v___y_1008_;
v___y_987_ = v___y_1009_;
v___y_988_ = v___y_1010_;
v___y_989_ = v___y_1011_;
v___y_990_ = v___y_1019_;
v___y_991_ = v___y_1012_;
v___y_992_ = v___y_1013_;
v___y_993_ = v___y_1015_;
v___y_994_ = v___y_1016_;
v___y_995_ = v___y_1017_;
v___y_996_ = v___y_1018_;
v___y_997_ = v___y_1019_;
goto v___jp_983_;
}
else
{
v___y_984_ = v___y_1006_;
v___y_985_ = v___y_1007_;
v___y_986_ = v___y_1008_;
v___y_987_ = v___y_1009_;
v___y_988_ = v___y_1010_;
v___y_989_ = v___y_1011_;
v___y_990_ = v___y_1019_;
v___y_991_ = v___y_1012_;
v___y_992_ = v___y_1013_;
v___y_993_ = v___y_1015_;
v___y_994_ = v___y_1016_;
v___y_995_ = v___y_1017_;
v___y_996_ = v___y_1018_;
v___y_997_ = v___y_1014_;
goto v___jp_983_;
}
}
v___jp_1021_:
{
lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; uint8_t v___x_1037_; 
v___x_1034_ = lean_mk_empty_array_with_capacity(v___y_1033_);
lean_dec(v___y_1033_);
lean_inc(v___y_1030_);
v___x_1035_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2_spec__2(v___x_1034_, v___y_1030_);
v___x_1036_ = lean_array_get_size(v___x_1035_);
v___x_1037_ = lean_nat_dec_eq(v___x_1036_, v___y_1023_);
if (v___x_1037_ == 0)
{
lean_object* v___x_1038_; uint8_t v___x_1039_; 
v___x_1038_ = lean_nat_sub(v___x_1036_, v___y_1027_);
v___x_1039_ = lean_nat_dec_le(v___y_1023_, v___x_1038_);
if (v___x_1039_ == 0)
{
lean_inc(v___x_1038_);
v___y_1006_ = v___y_1022_;
v___y_1007_ = v___x_1036_;
v___y_1008_ = v___y_1024_;
v___y_1009_ = v___y_1025_;
v___y_1010_ = v___x_1035_;
v___y_1011_ = v___y_1028_;
v___y_1012_ = v___y_1030_;
v___y_1013_ = v___y_1032_;
v___y_1014_ = v___x_1038_;
v___y_1015_ = v___y_1023_;
v___y_1016_ = v___y_1026_;
v___y_1017_ = v___y_1029_;
v___y_1018_ = v___y_1031_;
v___y_1019_ = v___x_1038_;
goto v___jp_1005_;
}
else
{
lean_inc(v___y_1023_);
v___y_1006_ = v___y_1022_;
v___y_1007_ = v___x_1036_;
v___y_1008_ = v___y_1024_;
v___y_1009_ = v___y_1025_;
v___y_1010_ = v___x_1035_;
v___y_1011_ = v___y_1028_;
v___y_1012_ = v___y_1030_;
v___y_1013_ = v___y_1032_;
v___y_1014_ = v___x_1038_;
v___y_1015_ = v___y_1023_;
v___y_1016_ = v___y_1026_;
v___y_1017_ = v___y_1029_;
v___y_1018_ = v___y_1031_;
v___y_1019_ = v___y_1023_;
goto v___jp_1005_;
}
}
else
{
v___y_960_ = v___y_1023_;
v___y_961_ = v___y_1024_;
v___y_962_ = v___y_1025_;
v___y_963_ = v___y_1026_;
v___y_964_ = v___y_1028_;
v___y_965_ = v___y_1029_;
v___y_966_ = v___y_1030_;
v___y_967_ = v___y_1031_;
v___y_968_ = v___y_1032_;
v___y_969_ = v___x_1035_;
goto v___jp_959_;
}
}
v___jp_1040_:
{
if (!lean_is_scalar(v___y_1048_))
{
lean_object* v_size_1052_; 
v_size_1052_ = lean_ctor_get(v___y_1048_, 0);
lean_inc(v_size_1052_);
v___y_1022_ = v___y_1041_;
v___y_1023_ = v___y_1042_;
v___y_1024_ = v___y_1043_;
v___y_1025_ = v___y_1051_;
v___y_1026_ = v___y_1044_;
v___y_1027_ = v___y_1045_;
v___y_1028_ = v___y_1046_;
v___y_1029_ = v___y_1047_;
v___y_1030_ = v___y_1048_;
v___y_1031_ = v___y_1050_;
v___y_1032_ = v___y_1049_;
v___y_1033_ = v_size_1052_;
goto v___jp_1021_;
}
else
{
lean_inc(v___y_1042_);
v___y_1022_ = v___y_1041_;
v___y_1023_ = v___y_1042_;
v___y_1024_ = v___y_1043_;
v___y_1025_ = v___y_1051_;
v___y_1026_ = v___y_1044_;
v___y_1027_ = v___y_1045_;
v___y_1028_ = v___y_1046_;
v___y_1029_ = v___y_1047_;
v___y_1030_ = v___y_1048_;
v___y_1031_ = v___y_1050_;
v___y_1032_ = v___y_1049_;
v___y_1033_ = v___y_1042_;
goto v___jp_1021_;
}
}
v___jp_1053_:
{
size_t v___x_1068_; lean_object* v___x_1069_; uint8_t v___x_1070_; 
v___x_1068_ = lean_usize_of_nat(v___y_1064_);
v___x_1069_ = lean_usize_to_nat(v___x_1068_);
v___x_1070_ = lean_nat_dec_eq(v___x_1069_, v___y_1064_);
lean_dec(v___x_1069_);
if (v___x_1070_ == 0)
{
lean_object* v___x_1071_; 
lean_inc_ref(v___y_1054_);
v___x_1071_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___y_1054_, v___y_1064_, v___y_1057_, v___y_1063_, v___y_1067_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1067_);
lean_dec(v___y_1064_);
v___y_1041_ = v___y_1054_;
v___y_1042_ = v___y_1060_;
v___y_1043_ = v___y_1055_;
v___y_1044_ = v___y_1061_;
v___y_1045_ = v___y_1062_;
v___y_1046_ = v___y_1056_;
v___y_1047_ = v___y_1065_;
v___y_1048_ = v___y_1058_;
v___y_1049_ = v___y_1059_;
v___y_1050_ = v___y_1066_;
v___y_1051_ = v___x_1071_;
goto v___jp_1040_;
}
else
{
size_t v_lo_1072_; size_t v_hi_1073_; lean_object* v___x_1074_; 
lean_dec(v___y_1064_);
v_lo_1072_ = lean_usize_of_nat(v___y_1063_);
lean_dec(v___y_1063_);
v_hi_1073_ = lean_usize_of_nat(v___y_1067_);
lean_dec(v___y_1067_);
v___x_1074_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___redArg(v___y_1057_, v_lo_1072_, v_hi_1073_, v_lo_1072_, v_lo_1072_);
v___y_1041_ = v___y_1054_;
v___y_1042_ = v___y_1060_;
v___y_1043_ = v___y_1055_;
v___y_1044_ = v___y_1061_;
v___y_1045_ = v___y_1062_;
v___y_1046_ = v___y_1056_;
v___y_1047_ = v___y_1065_;
v___y_1048_ = v___y_1058_;
v___y_1049_ = v___y_1059_;
v___y_1050_ = v___y_1066_;
v___y_1051_ = v___x_1074_;
goto v___jp_1040_;
}
}
v___jp_1075_:
{
uint8_t v___x_1090_; 
v___x_1090_ = lean_nat_dec_le(v___y_1089_, v___y_1087_);
if (v___x_1090_ == 0)
{
lean_dec(v___y_1087_);
lean_inc(v___y_1089_);
v___y_1054_ = v___y_1076_;
v___y_1055_ = v___y_1077_;
v___y_1056_ = v___y_1078_;
v___y_1057_ = v___y_1079_;
v___y_1058_ = v___y_1080_;
v___y_1059_ = v___y_1081_;
v___y_1060_ = v___y_1082_;
v___y_1061_ = v___y_1083_;
v___y_1062_ = v___y_1084_;
v___y_1063_ = v___y_1089_;
v___y_1064_ = v___y_1085_;
v___y_1065_ = v___y_1086_;
v___y_1066_ = v___y_1088_;
v___y_1067_ = v___y_1089_;
goto v___jp_1053_;
}
else
{
v___y_1054_ = v___y_1076_;
v___y_1055_ = v___y_1077_;
v___y_1056_ = v___y_1078_;
v___y_1057_ = v___y_1079_;
v___y_1058_ = v___y_1080_;
v___y_1059_ = v___y_1081_;
v___y_1060_ = v___y_1082_;
v___y_1061_ = v___y_1083_;
v___y_1062_ = v___y_1084_;
v___y_1063_ = v___y_1089_;
v___y_1064_ = v___y_1085_;
v___y_1065_ = v___y_1086_;
v___y_1066_ = v___y_1088_;
v___y_1067_ = v___y_1087_;
goto v___jp_1053_;
}
}
v___jp_1091_:
{
lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; uint8_t v___x_1106_; 
v___x_1100_ = lean_mk_empty_array_with_capacity(v___y_1099_);
lean_dec(v___y_1099_);
lean_inc(v___y_1098_);
v___x_1101_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2_spec__2(v___x_1100_, v___y_1098_);
v___x_1102_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___closed__0));
v___x_1103_ = lean_unsigned_to_nat(0u);
v___x_1104_ = lean_unsigned_to_nat(1u);
v___x_1105_ = lean_array_get_size(v___x_1101_);
v___x_1106_ = lean_nat_dec_eq(v___x_1105_, v___x_1103_);
if (v___x_1106_ == 0)
{
lean_object* v___x_1107_; uint8_t v___x_1108_; 
v___x_1107_ = lean_nat_sub(v___x_1105_, v___x_1104_);
v___x_1108_ = lean_nat_dec_le(v___x_1103_, v___x_1107_);
if (v___x_1108_ == 0)
{
lean_inc(v___x_1107_);
v___y_1076_ = v___x_1102_;
v___y_1077_ = v___y_1092_;
v___y_1078_ = v___y_1094_;
v___y_1079_ = v___x_1101_;
v___y_1080_ = v___y_1096_;
v___y_1081_ = v___y_1097_;
v___y_1082_ = v___x_1103_;
v___y_1083_ = v___y_1093_;
v___y_1084_ = v___x_1104_;
v___y_1085_ = v___x_1105_;
v___y_1086_ = v___y_1095_;
v___y_1087_ = v___x_1107_;
v___y_1088_ = v___y_1098_;
v___y_1089_ = v___x_1107_;
goto v___jp_1075_;
}
else
{
v___y_1076_ = v___x_1102_;
v___y_1077_ = v___y_1092_;
v___y_1078_ = v___y_1094_;
v___y_1079_ = v___x_1101_;
v___y_1080_ = v___y_1096_;
v___y_1081_ = v___y_1097_;
v___y_1082_ = v___x_1103_;
v___y_1083_ = v___y_1093_;
v___y_1084_ = v___x_1104_;
v___y_1085_ = v___x_1105_;
v___y_1086_ = v___y_1095_;
v___y_1087_ = v___x_1107_;
v___y_1088_ = v___y_1098_;
v___y_1089_ = v___x_1103_;
goto v___jp_1075_;
}
}
else
{
v___y_1041_ = v___x_1102_;
v___y_1042_ = v___x_1103_;
v___y_1043_ = v___y_1092_;
v___y_1044_ = v___y_1093_;
v___y_1045_ = v___x_1104_;
v___y_1046_ = v___y_1094_;
v___y_1047_ = v___y_1095_;
v___y_1048_ = v___y_1096_;
v___y_1049_ = v___y_1097_;
v___y_1050_ = v___y_1098_;
v___y_1051_ = v___x_1101_;
goto v___jp_1040_;
}
}
v___jp_1109_:
{
if (!lean_is_scalar(v_axioms_1112_))
{
lean_object* v_size_1117_; 
v_size_1117_ = lean_ctor_get(v_axioms_1112_, 0);
lean_inc(v_size_1117_);
v___y_1092_ = v_seen_1111_;
v___y_1093_ = v_lowlink_1116_;
v___y_1094_ = v_index_1114_;
v___y_1095_ = v___y_1110_;
v___y_1096_ = v_unresolved_1113_;
v___y_1097_ = v_stack_1115_;
v___y_1098_ = v_axioms_1112_;
v___y_1099_ = v_size_1117_;
goto v___jp_1091_;
}
else
{
lean_object* v___x_1118_; 
v___x_1118_ = lean_unsigned_to_nat(0u);
v___y_1092_ = v_seen_1111_;
v___y_1093_ = v_lowlink_1116_;
v___y_1094_ = v_index_1114_;
v___y_1095_ = v___y_1110_;
v___y_1096_ = v_unresolved_1113_;
v___y_1097_ = v_stack_1115_;
v___y_1098_ = v_axioms_1112_;
v___y_1099_ = v___x_1118_;
goto v___jp_1091_;
}
}
v___jp_1119_:
{
lean_object* v_seen_1121_; lean_object* v_axioms_1122_; lean_object* v_unresolved_1123_; lean_object* v_index_1124_; lean_object* v_stack_1125_; lean_object* v_lowlink_1126_; 
v_seen_1121_ = lean_ctor_get(v___y_1120_, 0);
lean_inc(v_seen_1121_);
v_axioms_1122_ = lean_ctor_get(v___y_1120_, 1);
lean_inc(v_axioms_1122_);
v_unresolved_1123_ = lean_ctor_get(v___y_1120_, 2);
lean_inc(v_unresolved_1123_);
v_index_1124_ = lean_ctor_get(v___y_1120_, 3);
lean_inc(v_index_1124_);
v_stack_1125_ = lean_ctor_get(v___y_1120_, 4);
lean_inc_ref(v_stack_1125_);
v_lowlink_1126_ = lean_ctor_get(v___y_1120_, 5);
lean_inc(v_lowlink_1126_);
v___y_1110_ = v___y_1120_;
v_seen_1111_ = v_seen_1121_;
v_axioms_1112_ = v_axioms_1122_;
v_unresolved_1113_ = v_unresolved_1123_;
v_index_1114_ = v_index_1124_;
v_stack_1115_ = v_stack_1125_;
v_lowlink_1116_ = v_lowlink_1126_;
goto v___jp_1109_;
}
v_reusejp_1130_:
{
lean_object* v_checked_1132_; lean_object* v___y_1134_; lean_object* v___y_1135_; lean_object* v___y_1136_; lean_object* v___y_1142_; lean_object* v___y_1146_; lean_object* v___x_1149_; lean_object* v___x_1150_; 
v_checked_1132_ = lean_ctor_get(v_env_863_, 2);
lean_inc_ref(v_checked_1132_);
v___x_1149_ = lean_task_get_own(v_checked_1132_);
v___x_1150_ = lean_environment_find(v___x_1149_, v_c_856_);
lean_dec(v___x_1149_);
if (v_localOnly_864_ == 0)
{
goto v___jp_1151_;
}
else
{
lean_object* v___x_1184_; 
v___x_1184_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_863_, v_c_856_);
if (!lean_is_scalar(v___x_1184_))
{
lean_dec_ref_known(v___x_1184_, 1);
if (lean_obj_tag(v___x_1150_) == 1)
{
lean_object* v_val_1185_; 
v_val_1185_ = lean_ctor_get(v___x_1150_, 0);
if (lean_obj_tag(v_val_1185_) == 0)
{
goto v___jp_1151_;
}
else
{
lean_dec_ref_known(v___x_1150_, 1);
lean_dec(v_c_856_);
v___y_1110_ = v___x_1131_;
v_seen_1111_ = v_seen_865_;
v_axioms_1112_ = v___x_1127_;
v_unresolved_1113_ = v___x_1127_;
v_index_1114_ = v___x_1128_;
v_stack_1115_ = v___x_1129_;
v_lowlink_1116_ = v___x_932_;
goto v___jp_1109_;
}
}
else
{
lean_dec(v___x_1150_);
lean_dec(v_c_856_);
v___y_1110_ = v___x_1131_;
v_seen_1111_ = v_seen_865_;
v_axioms_1112_ = v___x_1127_;
v_unresolved_1113_ = v___x_1127_;
v_index_1114_ = v___x_1128_;
v_stack_1115_ = v___x_1129_;
v_lowlink_1116_ = v___x_932_;
goto v___jp_1109_;
}
}
else
{
goto v___jp_1151_;
}
}
v___jp_1133_:
{
lean_object* v_toConstantVal_1137_; lean_object* v_type_1138_; lean_object* v___x_1139_; lean_object* v_snd_1140_; 
v_toConstantVal_1137_ = lean_ctor_get(v___y_1134_, 0);
lean_inc_ref(v_toConstantVal_1137_);
lean_dec_ref(v___y_1134_);
v_type_1138_ = lean_ctor_get(v_toConstantVal_1137_, 2);
lean_inc_ref(v_type_1138_);
lean_dec_ref(v_toConstantVal_1137_);
v___x_1139_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(v_type_1138_, v___y_1135_, v___y_1136_);
v_snd_1140_ = lean_ctor_get(v___x_1139_, 1);
lean_inc(v_snd_1140_);
lean_dec_ref(v___x_1139_);
v___y_1120_ = v_snd_1140_;
goto v___jp_1119_;
}
v___jp_1141_:
{
lean_object* v___x_1143_; lean_object* v___x_1144_; 
v___x_1143_ = l_Lean_NameSet_insert(v___x_1127_, v_c_856_);
v___x_1144_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1144_, 0, v_seen_865_);
lean_ctor_set(v___x_1144_, 1, v___x_1127_);
lean_ctor_set(v___x_1144_, 2, v___x_1143_);
lean_ctor_set(v___x_1144_, 3, v___x_1128_);
lean_ctor_set(v___x_1144_, 4, v___x_1129_);
lean_ctor_set(v___x_1144_, 5, v___x_932_);
v___y_1134_ = v___y_1142_;
v___y_1135_ = v_a_857_;
v___y_1136_ = v___x_1144_;
goto v___jp_1133_;
}
v___jp_1145_:
{
lean_object* v___x_1147_; lean_object* v___x_1148_; 
v___x_1147_ = l_Lean_NameSet_insert(v___x_1127_, v_c_856_);
v___x_1148_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1148_, 0, v_seen_865_);
lean_ctor_set(v___x_1148_, 1, v___x_1147_);
lean_ctor_set(v___x_1148_, 2, v___x_1127_);
lean_ctor_set(v___x_1148_, 3, v___x_1128_);
lean_ctor_set(v___x_1148_, 4, v___x_1129_);
lean_ctor_set(v___x_1148_, 5, v___x_932_);
v___y_1134_ = v___y_1146_;
v___y_1135_ = v_a_857_;
v___y_1136_ = v___x_1148_;
goto v___jp_1133_;
}
v___jp_1151_:
{
if (!lean_is_scalar(v___x_1150_))
{
lean_object* v_val_1152_; 
v_val_1152_ = lean_ctor_get(v___x_1150_, 0);
lean_inc(v_val_1152_);
lean_dec_ref_known(v___x_1150_, 1);
switch(lean_obj_tag(v_val_1152_))
{
case 0:
{
lean_object* v_val_1153_; lean_object* v___x_1154_; 
lean_dec_ref(v___x_1131_);
v_val_1153_ = lean_ctor_get(v_val_1152_, 0);
lean_inc_ref(v_val_1153_);
lean_dec_ref_known(v_val_1152_, 1);
v___x_1154_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_863_, v_c_856_);
if (!lean_is_scalar(v___x_1154_))
{
lean_object* v___x_1155_; 
lean_dec_ref_known(v___x_1154_, 1);
lean_inc(v_c_856_);
lean_inc_ref(v_env_863_);
v___x_1155_ = l_Lean_getOriginalConstKind_x3f(v_env_863_, v_c_856_);
if (lean_obj_tag(v___x_1155_) == 1)
{
lean_object* v_val_1156_; uint8_t v___x_1157_; 
v_val_1156_ = lean_ctor_get(v___x_1155_, 0);
lean_inc(v_val_1156_);
lean_dec_ref_known(v___x_1155_, 1);
v___x_1157_ = lean_unbox(v_val_1156_);
lean_dec(v_val_1156_);
if (v___x_1157_ == 2)
{
v___y_1146_ = v_val_1153_;
goto v___jp_1145_;
}
else
{
v___y_1142_ = v_val_1153_;
goto v___jp_1141_;
}
}
else
{
lean_dec(v___x_1155_);
v___y_1142_ = v_val_1153_;
goto v___jp_1141_;
}
}
else
{
v___y_1146_ = v_val_1153_;
goto v___jp_1145_;
}
}
case 4:
{
lean_dec_ref_known(v_val_1152_, 1);
lean_dec(v_c_856_);
v___y_1110_ = v___x_1131_;
v_seen_1111_ = v_seen_865_;
v_axioms_1112_ = v___x_1127_;
v_unresolved_1113_ = v___x_1127_;
v_index_1114_ = v___x_1128_;
v_stack_1115_ = v___x_1129_;
v_lowlink_1116_ = v___x_932_;
goto v___jp_1109_;
}
case 5:
{
lean_object* v_val_1158_; lean_object* v_toConstantVal_1159_; lean_object* v_ctors_1160_; lean_object* v_type_1161_; lean_object* v___x_1162_; lean_object* v_snd_1163_; lean_object* v___x_1164_; lean_object* v_snd_1165_; 
lean_dec_ref(v___x_1129_);
lean_dec(v___x_1128_);
lean_dec(v_seen_865_);
lean_dec(v_c_856_);
v_val_1158_ = lean_ctor_get(v_val_1152_, 0);
lean_inc_ref(v_val_1158_);
lean_dec_ref_known(v_val_1152_, 1);
v_toConstantVal_1159_ = lean_ctor_get(v_val_1158_, 0);
lean_inc_ref(v_toConstantVal_1159_);
v_ctors_1160_ = lean_ctor_get(v_val_1158_, 4);
lean_inc(v_ctors_1160_);
lean_dec_ref(v_val_1158_);
v_type_1161_ = lean_ctor_get(v_toConstantVal_1159_, 2);
lean_inc_ref(v_type_1161_);
lean_dec_ref(v_toConstantVal_1159_);
v___x_1162_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(v_type_1161_, v_a_857_, v___x_1131_);
v_snd_1163_ = lean_ctor_get(v___x_1162_, 1);
lean_inc(v_snd_1163_);
lean_dec_ref(v___x_1162_);
v___x_1164_ = l_List_forM___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__6(v_ctors_1160_, v_a_857_, v_snd_1163_);
v_snd_1165_ = lean_ctor_get(v___x_1164_, 1);
lean_inc(v_snd_1165_);
lean_dec_ref(v___x_1164_);
v___y_1120_ = v_snd_1165_;
goto v___jp_1119_;
}
case 6:
{
lean_object* v_val_1166_; lean_object* v_toConstantVal_1167_; lean_object* v_type_1168_; lean_object* v___x_1169_; lean_object* v_snd_1170_; 
lean_dec_ref(v___x_1129_);
lean_dec(v___x_1128_);
lean_dec(v_seen_865_);
lean_dec(v_c_856_);
v_val_1166_ = lean_ctor_get(v_val_1152_, 0);
lean_inc_ref(v_val_1166_);
lean_dec_ref_known(v_val_1152_, 1);
v_toConstantVal_1167_ = lean_ctor_get(v_val_1166_, 0);
lean_inc_ref(v_toConstantVal_1167_);
lean_dec_ref(v_val_1166_);
v_type_1168_ = lean_ctor_get(v_toConstantVal_1167_, 2);
lean_inc_ref(v_type_1168_);
lean_dec_ref(v_toConstantVal_1167_);
v___x_1169_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(v_type_1168_, v_a_857_, v___x_1131_);
v_snd_1170_ = lean_ctor_get(v___x_1169_, 1);
lean_inc(v_snd_1170_);
lean_dec_ref(v___x_1169_);
v___y_1120_ = v_snd_1170_;
goto v___jp_1119_;
}
case 7:
{
lean_object* v_val_1171_; lean_object* v_toConstantVal_1172_; lean_object* v_type_1173_; lean_object* v___x_1174_; lean_object* v_snd_1175_; 
lean_dec_ref(v___x_1129_);
lean_dec(v___x_1128_);
lean_dec(v_seen_865_);
lean_dec(v_c_856_);
v_val_1171_ = lean_ctor_get(v_val_1152_, 0);
lean_inc_ref(v_val_1171_);
lean_dec_ref_known(v_val_1152_, 1);
v_toConstantVal_1172_ = lean_ctor_get(v_val_1171_, 0);
lean_inc_ref(v_toConstantVal_1172_);
lean_dec_ref(v_val_1171_);
v_type_1173_ = lean_ctor_get(v_toConstantVal_1172_, 2);
lean_inc_ref(v_type_1173_);
lean_dec_ref(v_toConstantVal_1172_);
v___x_1174_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(v_type_1173_, v_a_857_, v___x_1131_);
v_snd_1175_ = lean_ctor_get(v___x_1174_, 1);
lean_inc(v_snd_1175_);
lean_dec_ref(v___x_1174_);
v___y_1120_ = v_snd_1175_;
goto v___jp_1119_;
}
default: 
{
lean_object* v_val_1176_; lean_object* v_toConstantVal_1177_; lean_object* v_value_1178_; lean_object* v_type_1179_; lean_object* v___x_1180_; lean_object* v_snd_1181_; lean_object* v___x_1182_; lean_object* v_snd_1183_; 
lean_dec_ref(v___x_1129_);
lean_dec(v___x_1128_);
lean_dec(v_seen_865_);
lean_dec(v_c_856_);
v_val_1176_ = lean_ctor_get(v_val_1152_, 0);
lean_inc_ref(v_val_1176_);
lean_dec(v_val_1152_);
v_toConstantVal_1177_ = lean_ctor_get(v_val_1176_, 0);
lean_inc_ref(v_toConstantVal_1177_);
v_value_1178_ = lean_ctor_get(v_val_1176_, 1);
lean_inc_ref(v_value_1178_);
lean_dec_ref(v_val_1176_);
v_type_1179_ = lean_ctor_get(v_toConstantVal_1177_, 2);
lean_inc_ref(v_type_1179_);
lean_dec_ref(v_toConstantVal_1177_);
v___x_1180_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(v_type_1179_, v_a_857_, v___x_1131_);
v_snd_1181_ = lean_ctor_get(v___x_1180_, 1);
lean_inc(v_snd_1181_);
lean_dec_ref(v___x_1180_);
v___x_1182_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(v_value_1178_, v_a_857_, v_snd_1181_);
v_snd_1183_ = lean_ctor_get(v___x_1182_, 1);
lean_inc(v_snd_1183_);
lean_dec_ref(v___x_1182_);
v___y_1120_ = v_snd_1183_;
goto v___jp_1119_;
}
}
}
else
{
lean_dec(v_c_856_);
v___y_1110_ = v___x_1131_;
v_seen_1111_ = v_seen_865_;
v_axioms_1112_ = v___x_1127_;
v_unresolved_1113_ = v___x_1127_;
v_index_1114_ = v___x_1128_;
v_stack_1115_ = v___x_1129_;
v_lowlink_1116_ = v___x_932_;
goto v___jp_1109_;
}
}
}
}
}
}
v___jp_859_:
{
lean_object* v___x_861_; lean_object* v___x_862_; 
v___x_861_ = lean_box(0);
v___x_862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_862_, 0, v___x_861_);
lean_ctor_set(v___x_862_, 1, v___y_860_);
return v___x_862_;
}
v___jp_871_:
{
lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; uint8_t v___x_881_; 
v___x_878_ = lean_box(0);
v___x_879_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray(v_axioms_866_, v___y_872_);
lean_dec_ref(v___y_872_);
v___x_880_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray(v_unresolved_867_, v___y_873_);
lean_dec_ref(v___y_873_);
v___x_881_ = lean_nat_dec_le(v_lowlink_870_, v_lowlink_877_);
if (v___x_881_ == 0)
{
lean_object* v___x_882_; lean_object* v___x_883_; 
lean_dec(v_lowlink_870_);
v___x_882_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_882_, 0, v_seen_874_);
lean_ctor_set(v___x_882_, 1, v___x_879_);
lean_ctor_set(v___x_882_, 2, v___x_880_);
lean_ctor_set(v___x_882_, 3, v_index_875_);
lean_ctor_set(v___x_882_, 4, v_stack_876_);
lean_ctor_set(v___x_882_, 5, v_lowlink_877_);
v___x_883_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_883_, 0, v___x_878_);
lean_ctor_set(v___x_883_, 1, v___x_882_);
return v___x_883_;
}
else
{
lean_object* v___x_884_; lean_object* v___x_885_; 
lean_dec(v_lowlink_877_);
v___x_884_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_884_, 0, v_seen_874_);
lean_ctor_set(v___x_884_, 1, v___x_879_);
lean_ctor_set(v___x_884_, 2, v___x_880_);
lean_ctor_set(v___x_884_, 3, v_index_875_);
lean_ctor_set(v___x_884_, 4, v_stack_876_);
lean_ctor_set(v___x_884_, 5, v_lowlink_870_);
v___x_885_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_885_, 0, v___x_878_);
lean_ctor_set(v___x_885_, 1, v___x_884_);
return v___x_885_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__6(lean_object* v_as_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_){
_start:
{
if (!lean_is_scalar(v_as_1194_))
{
lean_object* v_head_1199_; lean_object* v_tail_1200_; lean_object* v___x_1201_; lean_object* v_snd_1202_; 
v_head_1199_ = lean_ctor_get(v_as_1194_, 0);
lean_inc(v_head_1199_);
v_tail_1200_ = lean_ctor_get(v_as_1194_, 1);
lean_inc(v_tail_1200_);
lean_dec_ref_known(v_as_1194_, 2);
v___x_1201_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect(v_head_1199_, v___y_1195_, v___y_1196_);
v_snd_1202_ = lean_ctor_get(v___x_1201_, 1);
lean_inc(v_snd_1202_);
lean_dec_ref(v___x_1201_);
v_as_1194_ = v_tail_1200_;
v___y_1196_ = v_snd_1202_;
goto _start;
}
else
{
lean_object* v___x_1197_; lean_object* v___x_1198_; 
v___x_1197_ = lean_box(0);
v___x_1198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1198_, 0, v___x_1197_);
lean_ctor_set(v___x_1198_, 1, v___y_1196_);
return v___x_1198_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__6___boxed(lean_object* v_as_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_){
_start:
{
lean_object* v_res_1207_; 
v_res_1207_ = l_List_forM___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__6(v_as_1204_, v___y_1205_, v___y_1206_);
lean_dec_ref(v___y_1205_);
return v_res_1207_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__0___boxed(lean_object* v_as_1208_, lean_object* v_i_1209_, lean_object* v_stop_1210_, lean_object* v_b_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_){
_start:
{
size_t v_i_boxed_1214_; size_t v_stop_boxed_1215_; lean_object* v_res_1216_; 
v_i_boxed_1214_ = lean_unbox_usize(v_i_1209_);
lean_dec(v_i_1209_);
v_stop_boxed_1215_ = lean_unbox_usize(v_stop_1210_);
lean_dec(v_stop_1210_);
v_res_1216_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__0(v_as_1208_, v_i_boxed_1214_, v_stop_boxed_1215_, v_b_1211_, v___y_1212_, v___y_1213_);
lean_dec_ref(v___y_1212_);
lean_dec_ref(v_as_1208_);
return v_res_1216_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0___boxed(lean_object* v_e_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_){
_start:
{
lean_object* v_res_1220_; 
v_res_1220_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(v_e_1217_, v___y_1218_, v___y_1219_);
lean_dec_ref(v___y_1218_);
return v_res_1220_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___boxed(lean_object* v_c_1221_, lean_object* v_a_1222_, lean_object* v_a_1223_){
_start:
{
lean_object* v_res_1224_; 
v_res_1224_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect(v_c_1221_, v_a_1222_, v_a_1223_);
lean_dec_ref(v_a_1222_);
return v_res_1224_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1(lean_object* v_00_u03b2_1225_, lean_object* v_k_1226_, lean_object* v_t_1227_, lean_object* v_h_1228_){
_start:
{
lean_object* v___x_1229_; 
v___x_1229_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1___redArg(v_k_1226_, v_t_1227_);
return v___x_1229_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1___boxed(lean_object* v_00_u03b2_1230_, lean_object* v_k_1231_, lean_object* v_t_1232_, lean_object* v_h_1233_){
_start:
{
lean_object* v_res_1234_; 
v_res_1234_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1(v_00_u03b2_1230_, v_k_1231_, v_t_1232_, v_h_1233_);
lean_dec(v_k_1231_);
return v_res_1234_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2(lean_object* v_init_1235_, lean_object* v_t_1236_){
_start:
{
lean_object* v___x_1237_; 
v___x_1237_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2_spec__2(v_init_1235_, v_t_1236_);
return v___x_1237_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5(lean_object* v_n_1238_, lean_object* v_as_1239_, size_t v_lo_1240_, size_t v_hi_1241_, size_t v_i_1242_, size_t v_k_1243_, lean_object* v_hli_1244_, lean_object* v_hik_1245_, lean_object* v_hkh_1246_, lean_object* v_hhn_1247_){
_start:
{
lean_object* v___x_1248_; 
v___x_1248_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___redArg(v_as_1239_, v_lo_1240_, v_hi_1241_, v_i_1242_, v_k_1243_);
return v___x_1248_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___boxed(lean_object* v_n_1249_, lean_object* v_as_1250_, lean_object* v_lo_1251_, lean_object* v_hi_1252_, lean_object* v_i_1253_, lean_object* v_k_1254_, lean_object* v_hli_1255_, lean_object* v_hik_1256_, lean_object* v_hkh_1257_, lean_object* v_hhn_1258_){
_start:
{
size_t v_lo_boxed_1259_; size_t v_hi_boxed_1260_; size_t v_i_boxed_1261_; size_t v_k_boxed_1262_; lean_object* v_res_1263_; 
v_lo_boxed_1259_ = lean_unbox_usize(v_lo_1251_);
lean_dec(v_lo_1251_);
v_hi_boxed_1260_ = lean_unbox_usize(v_hi_1252_);
lean_dec(v_hi_1252_);
v_i_boxed_1261_ = lean_unbox_usize(v_i_1253_);
lean_dec(v_i_1253_);
v_k_boxed_1262_ = lean_unbox_usize(v_k_1254_);
lean_dec(v_k_1254_);
v_res_1263_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5(v_n_1249_, v_as_1250_, v_lo_boxed_1259_, v_hi_boxed_1260_, v_i_boxed_1261_, v_k_boxed_1262_, v_hli_1255_, v_hik_1256_, v_hkh_1257_, v_hhn_1258_);
lean_dec(v_n_1249_);
return v_res_1263_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0(lean_object* v_msg_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_){
_start:
{
lean_object* v___f_1274_; lean_object* v___f_1275_; lean_object* v___f_1276_; lean_object* v___f_1277_; lean_object* v___f_1278_; lean_object* v___f_1279_; lean_object* v___f_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___f_1284_; lean_object* v___f_1285_; lean_object* v___f_1286_; lean_object* v___f_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___f_1296_; lean_object* v___x_483__overap_1297_; lean_object* v___x_1298_; 
v___f_1274_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__0));
v___f_1275_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__1));
v___f_1276_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__2));
v___f_1277_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__3));
v___f_1278_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__4));
v___f_1279_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__5));
v___f_1280_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__6));
v___x_1281_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1281_, 0, v___f_1274_);
lean_ctor_set(v___x_1281_, 1, v___f_1275_);
v___x_1282_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1282_, 0, v___x_1281_);
lean_ctor_set(v___x_1282_, 1, v___f_1276_);
lean_ctor_set(v___x_1282_, 2, v___f_1277_);
lean_ctor_set(v___x_1282_, 3, v___f_1278_);
lean_ctor_set(v___x_1282_, 4, v___f_1279_);
v___x_1283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1283_, 0, v___x_1282_);
lean_ctor_set(v___x_1283_, 1, v___f_1280_);
lean_inc_ref_n(v___x_1283_, 6);
v___f_1284_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1284_, 0, v___x_1283_);
v___f_1285_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1285_, 0, v___x_1283_);
v___f_1286_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_1286_, 0, v___x_1283_);
v___f_1287_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_1287_, 0, v___x_1283_);
v___x_1288_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_1288_, 0, lean_box(0));
lean_closure_set(v___x_1288_, 1, lean_box(0));
lean_closure_set(v___x_1288_, 2, v___x_1283_);
v___x_1289_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1289_, 0, v___x_1288_);
lean_ctor_set(v___x_1289_, 1, v___f_1284_);
v___x_1290_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_1290_, 0, lean_box(0));
lean_closure_set(v___x_1290_, 1, lean_box(0));
lean_closure_set(v___x_1290_, 2, v___x_1283_);
v___x_1291_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1291_, 0, v___x_1289_);
lean_ctor_set(v___x_1291_, 1, v___x_1290_);
lean_ctor_set(v___x_1291_, 2, v___f_1285_);
lean_ctor_set(v___x_1291_, 3, v___f_1286_);
lean_ctor_set(v___x_1291_, 4, v___f_1287_);
v___x_1292_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_1292_, 0, lean_box(0));
lean_closure_set(v___x_1292_, 1, lean_box(0));
lean_closure_set(v___x_1292_, 2, v___x_1283_);
v___x_1293_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1293_, 0, v___x_1291_);
lean_ctor_set(v___x_1293_, 1, v___x_1292_);
v___x_1294_ = ((lean_object*)(l_Lean_instInhabitedCollectedAxioms_default));
v___x_1295_ = l_instInhabitedOfMonad___redArg(v___x_1293_, v___x_1294_);
v___f_1296_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1296_, 0, v___x_1295_);
v___x_483__overap_1297_ = lean_panic_fn_borrowed(v___f_1296_, v_msg_1271_);
lean_dec_ref(v___f_1296_);
lean_inc_ref(v___y_1272_);
v___x_1298_ = lean_apply_2(v___x_483__overap_1297_, v___y_1272_, v___y_1273_);
return v___x_1298_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___boxed(lean_object* v_msg_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_){
_start:
{
lean_object* v_res_1302_; 
v_res_1302_ = l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0(v_msg_1299_, v___y_1300_, v___y_1301_);
lean_dec_ref(v___y_1300_);
return v_res_1302_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet(lean_object* v_c_1307_, lean_object* v_a_1308_, lean_object* v_a_1309_){
_start:
{
lean_object* v___x_1310_; lean_object* v_snd_1311_; lean_object* v___x_1313_; uint8_t v_isShared_1314_; uint8_t v_isSharedCheck_1333_; 
lean_inc(v_c_1307_);
v___x_1310_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect(v_c_1307_, v_a_1308_, v_a_1309_);
v_snd_1311_ = lean_ctor_get(v___x_1310_, 1);
v_isSharedCheck_1333_ = !lean_is_exclusive(v___x_1310_);
if (v_isSharedCheck_1333_ == 0)
{
lean_object* v_unused_1334_; 
v_unused_1334_ = lean_ctor_get(v___x_1310_, 0);
lean_dec(v_unused_1334_);
v___x_1313_ = v___x_1310_;
v_isShared_1314_ = v_isSharedCheck_1333_;
goto v_resetjp_1312_;
}
else
{
lean_inc(v_snd_1311_);
lean_dec(v___x_1310_);
v___x_1313_ = lean_box(0);
v_isShared_1314_ = v_isSharedCheck_1333_;
goto v_resetjp_1312_;
}
v_resetjp_1312_:
{
lean_object* v_seen_1315_; lean_object* v___x_1316_; 
v_seen_1315_ = lean_ctor_get(v_snd_1311_, 0);
v___x_1316_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_seen_1315_, v_c_1307_);
if (lean_obj_tag(v___x_1316_) == 1)
{
lean_object* v_val_1317_; lean_object* v___x_1319_; 
lean_dec(v_c_1307_);
v_val_1317_ = lean_ctor_get(v___x_1316_, 0);
lean_inc(v_val_1317_);
lean_dec_ref_known(v___x_1316_, 1);
if (v_isShared_1314_ == 0)
{
lean_ctor_set(v___x_1313_, 0, v_val_1317_);
v___x_1319_ = v___x_1313_;
goto v_reusejp_1318_;
}
else
{
lean_object* v_reuseFailAlloc_1320_; 
v_reuseFailAlloc_1320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1320_, 0, v_val_1317_);
lean_ctor_set(v_reuseFailAlloc_1320_, 1, v_snd_1311_);
v___x_1319_ = v_reuseFailAlloc_1320_;
goto v_reusejp_1318_;
}
v_reusejp_1318_:
{
return v___x_1319_;
}
}
else
{
lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; uint8_t v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; 
lean_dec(v___x_1316_);
lean_del_object(v___x_1313_);
v___x_1321_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___closed__0));
v___x_1322_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___closed__1));
v___x_1323_ = lean_unsigned_to_nat(141u);
v___x_1324_ = lean_unsigned_to_nat(39u);
v___x_1325_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___closed__2));
v___x_1326_ = 1;
v___x_1327_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_c_1307_, v___x_1326_);
v___x_1328_ = lean_string_append(v___x_1325_, v___x_1327_);
lean_dec_ref(v___x_1327_);
v___x_1329_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___closed__3));
v___x_1330_ = lean_string_append(v___x_1328_, v___x_1329_);
v___x_1331_ = l_mkPanicMessageWithDecl(v___x_1321_, v___x_1322_, v___x_1323_, v___x_1324_, v___x_1330_);
lean_dec_ref(v___x_1330_);
v___x_1332_ = l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0(v___x_1331_, v_a_1308_, v_snd_1311_);
return v___x_1332_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___boxed(lean_object* v_c_1335_, lean_object* v_a_1336_, lean_object* v_a_1337_){
_start:
{
lean_object* v_res_1338_; 
v_res_1338_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet(v_c_1335_, v_a_1336_, v_a_1337_);
lean_dec_ref(v_a_1336_);
return v_res_1338_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore___redArg___lam__0(lean_object* v_constName_1339_, uint8_t v_localOnly_1340_, lean_object* v_toPure_1341_, lean_object* v_____do__lift_1342_){
_start:
{
uint8_t v___x_1343_; lean_object* v_env_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; 
v___x_1343_ = 0;
v_env_1344_ = l_Lean_Environment_setExporting(v_____do__lift_1342_, v___x_1343_);
v___x_1345_ = lean_alloc_closure((void*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___boxed), 3, 1);
lean_closure_set(v___x_1345_, 0, v_constName_1339_);
v___x_1346_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg(v_env_1344_, v___x_1345_, v_localOnly_1340_);
v___x_1347_ = lean_apply_2(v_toPure_1341_, lean_box(0), v___x_1346_);
return v___x_1347_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore___redArg___lam__0___boxed(lean_object* v_constName_1348_, lean_object* v_localOnly_1349_, lean_object* v_toPure_1350_, lean_object* v_____do__lift_1351_){
_start:
{
uint8_t v_localOnly_boxed_1352_; lean_object* v_res_1353_; 
v_localOnly_boxed_1352_ = lean_unbox(v_localOnly_1349_);
v_res_1353_ = l_Lean_collectAxiomsCore___redArg___lam__0(v_constName_1348_, v_localOnly_boxed_1352_, v_toPure_1350_, v_____do__lift_1351_);
return v_res_1353_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore___redArg(lean_object* v_inst_1354_, lean_object* v_inst_1355_, lean_object* v_constName_1356_, uint8_t v_localOnly_1357_){
_start:
{
lean_object* v_toApplicative_1358_; lean_object* v_toBind_1359_; lean_object* v_getEnv_1360_; lean_object* v_toPure_1361_; lean_object* v___x_1362_; lean_object* v___f_1363_; lean_object* v___x_1364_; 
v_toApplicative_1358_ = lean_ctor_get(v_inst_1354_, 0);
lean_inc_ref(v_toApplicative_1358_);
v_toBind_1359_ = lean_ctor_get(v_inst_1354_, 1);
lean_inc(v_toBind_1359_);
lean_dec_ref(v_inst_1354_);
v_getEnv_1360_ = lean_ctor_get(v_inst_1355_, 0);
lean_inc(v_getEnv_1360_);
lean_dec_ref(v_inst_1355_);
v_toPure_1361_ = lean_ctor_get(v_toApplicative_1358_, 1);
lean_inc(v_toPure_1361_);
lean_dec_ref(v_toApplicative_1358_);
v___x_1362_ = lean_box(v_localOnly_1357_);
v___f_1363_ = lean_alloc_closure((void*)(l_Lean_collectAxiomsCore___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1363_, 0, v_constName_1356_);
lean_closure_set(v___f_1363_, 1, v___x_1362_);
lean_closure_set(v___f_1363_, 2, v_toPure_1361_);
v___x_1364_ = lean_apply_4(v_toBind_1359_, lean_box(0), lean_box(0), v_getEnv_1360_, v___f_1363_);
return v___x_1364_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore___redArg___boxed(lean_object* v_inst_1365_, lean_object* v_inst_1366_, lean_object* v_constName_1367_, lean_object* v_localOnly_1368_){
_start:
{
uint8_t v_localOnly_boxed_1369_; lean_object* v_res_1370_; 
v_localOnly_boxed_1369_ = lean_unbox(v_localOnly_1368_);
v_res_1370_ = l_Lean_collectAxiomsCore___redArg(v_inst_1365_, v_inst_1366_, v_constName_1367_, v_localOnly_boxed_1369_);
return v_res_1370_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore(lean_object* v_m_1371_, lean_object* v_inst_1372_, lean_object* v_inst_1373_, lean_object* v_constName_1374_, uint8_t v_localOnly_1375_){
_start:
{
lean_object* v___x_1376_; 
v___x_1376_ = l_Lean_collectAxiomsCore___redArg(v_inst_1372_, v_inst_1373_, v_constName_1374_, v_localOnly_1375_);
return v___x_1376_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore___boxed(lean_object* v_m_1377_, lean_object* v_inst_1378_, lean_object* v_inst_1379_, lean_object* v_constName_1380_, lean_object* v_localOnly_1381_){
_start:
{
uint8_t v_localOnly_boxed_1382_; lean_object* v_res_1383_; 
v_localOnly_boxed_1382_ = lean_unbox(v_localOnly_1381_);
v_res_1383_ = l_Lean_collectAxiomsCore(v_m_1377_, v_inst_1378_, v_inst_1379_, v_constName_1380_, v_localOnly_boxed_1382_);
return v_res_1383_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__0_spec__0(size_t v_sz_1384_, size_t v_i_1385_, lean_object* v_bs_1386_){
_start:
{
uint8_t v___x_1387_; 
v___x_1387_ = lean_usize_dec_lt(v_i_1385_, v_sz_1384_);
if (v___x_1387_ == 0)
{
return v_bs_1386_;
}
else
{
lean_object* v_v_1388_; lean_object* v___x_1389_; lean_object* v_bs_x27_1390_; lean_object* v___x_1391_; size_t v___x_1392_; size_t v___x_1393_; lean_object* v___x_1394_; 
v_v_1388_ = lean_array_uget(v_bs_1386_, v_i_1385_);
v___x_1389_ = lean_unsigned_to_nat(0u);
v_bs_x27_1390_ = lean_array_uset(v_bs_1386_, v_i_1385_, v___x_1389_);
v___x_1391_ = l_Lean_instToJsonImport_toJson(v_v_1388_);
v___x_1392_ = ((size_t)1ULL);
v___x_1393_ = lean_usize_add(v_i_1385_, v___x_1392_);
v___x_1394_ = lean_array_uset(v_bs_x27_1390_, v_i_1385_, v___x_1391_);
v_i_1385_ = v___x_1393_;
v_bs_1386_ = v___x_1394_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__0_spec__0___boxed(lean_object* v_sz_1396_, lean_object* v_i_1397_, lean_object* v_bs_1398_){
_start:
{
size_t v_sz_boxed_1399_; size_t v_i_boxed_1400_; lean_object* v_res_1401_; 
v_sz_boxed_1399_ = lean_unbox_usize(v_sz_1396_);
lean_dec(v_sz_1396_);
v_i_boxed_1400_ = lean_unbox_usize(v_i_1397_);
lean_dec(v_i_1397_);
v_res_1401_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__0_spec__0(v_sz_boxed_1399_, v_i_boxed_1400_, v_bs_1398_);
return v_res_1401_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__0(lean_object* v_a_1402_){
_start:
{
size_t v_sz_1403_; size_t v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; 
v_sz_1403_ = lean_array_size(v_a_1402_);
v___x_1404_ = ((size_t)0ULL);
v___x_1405_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__0_spec__0(v_sz_1403_, v___x_1404_, v_a_1402_);
v___x_1406_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1406_, 0, v___x_1405_);
return v___x_1406_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__2_spec__4(size_t v_sz_1407_, size_t v_i_1408_, lean_object* v_bs_1409_){
_start:
{
uint8_t v___x_1410_; 
v___x_1410_ = lean_usize_dec_lt(v_i_1408_, v_sz_1407_);
if (v___x_1410_ == 0)
{
return v_bs_1409_;
}
else
{
lean_object* v_v_1411_; lean_object* v___x_1412_; lean_object* v_bs_x27_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; size_t v___x_1416_; size_t v___x_1417_; lean_object* v___x_1418_; 
v_v_1411_ = lean_array_uget(v_bs_1409_, v_i_1408_);
v___x_1412_ = lean_unsigned_to_nat(0u);
v_bs_x27_1413_ = lean_array_uset(v_bs_1409_, v_i_1408_, v___x_1412_);
v___x_1414_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_v_1411_, v___x_1410_);
v___x_1415_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1415_, 0, v___x_1414_);
v___x_1416_ = ((size_t)1ULL);
v___x_1417_ = lean_usize_add(v_i_1408_, v___x_1416_);
v___x_1418_ = lean_array_uset(v_bs_x27_1413_, v_i_1408_, v___x_1415_);
v_i_1408_ = v___x_1417_;
v_bs_1409_ = v___x_1418_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__2_spec__4___boxed(lean_object* v_sz_1420_, lean_object* v_i_1421_, lean_object* v_bs_1422_){
_start:
{
size_t v_sz_boxed_1423_; size_t v_i_boxed_1424_; lean_object* v_res_1425_; 
v_sz_boxed_1423_ = lean_unbox_usize(v_sz_1420_);
lean_dec(v_sz_1420_);
v_i_boxed_1424_ = lean_unbox_usize(v_i_1421_);
lean_dec(v_i_1421_);
v_res_1425_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__2_spec__4(v_sz_boxed_1423_, v_i_boxed_1424_, v_bs_1422_);
return v_res_1425_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__2(lean_object* v_a_1426_){
_start:
{
size_t v_sz_1427_; size_t v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; 
v_sz_1427_ = lean_array_size(v_a_1426_);
v___x_1428_ = ((size_t)0ULL);
v___x_1429_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__2_spec__4(v_sz_1427_, v___x_1428_, v_a_1426_);
v___x_1430_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1430_, 0, v___x_1429_);
return v___x_1430_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__3(lean_object* v_a_1431_, lean_object* v_a_1432_){
_start:
{
if (!lean_is_scalar(v_a_1431_))
{
lean_object* v_head_1434_; lean_object* v_tail_1435_; lean_object* v___x_1436_; 
v_head_1434_ = lean_ctor_get(v_a_1431_, 0);
lean_inc(v_head_1434_);
v_tail_1435_ = lean_ctor_get(v_a_1431_, 1);
lean_inc(v_tail_1435_);
lean_dec_ref_known(v_a_1431_, 2);
v___x_1436_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_1432_, v_head_1434_);
v_a_1431_ = v_tail_1435_;
v_a_1432_ = v___x_1436_;
goto _start;
}
else
{
lean_object* v___x_1433_; 
v___x_1433_ = lean_array_to_list(v_a_1432_);
return v___x_1433_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__1_spec__2(size_t v_sz_1438_, size_t v_i_1439_, lean_object* v_bs_1440_){
_start:
{
uint8_t v___x_1441_; 
v___x_1441_ = lean_usize_dec_lt(v_i_1439_, v_sz_1438_);
if (v___x_1441_ == 0)
{
return v_bs_1440_;
}
else
{
lean_object* v_v_1442_; lean_object* v___x_1443_; lean_object* v_bs_x27_1444_; lean_object* v___x_1445_; size_t v___x_1446_; size_t v___x_1447_; lean_object* v___x_1448_; 
v_v_1442_ = lean_array_uget(v_bs_1440_, v_i_1439_);
v___x_1443_ = lean_unsigned_to_nat(0u);
v_bs_x27_1444_ = lean_array_uset(v_bs_1440_, v_i_1439_, v___x_1443_);
v___x_1445_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1445_, 0, v_v_1442_);
v___x_1446_ = ((size_t)1ULL);
v___x_1447_ = lean_usize_add(v_i_1439_, v___x_1446_);
v___x_1448_ = lean_array_uset(v_bs_x27_1444_, v_i_1439_, v___x_1445_);
v_i_1439_ = v___x_1447_;
v_bs_1440_ = v___x_1448_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__1_spec__2___boxed(lean_object* v_sz_1450_, lean_object* v_i_1451_, lean_object* v_bs_1452_){
_start:
{
size_t v_sz_boxed_1453_; size_t v_i_boxed_1454_; lean_object* v_res_1455_; 
v_sz_boxed_1453_ = lean_unbox_usize(v_sz_1450_);
lean_dec(v_sz_1450_);
v_i_boxed_1454_ = lean_unbox_usize(v_i_1451_);
lean_dec(v_i_1451_);
v_res_1455_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__1_spec__2(v_sz_boxed_1453_, v_i_boxed_1454_, v_bs_1452_);
return v_res_1455_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__1(lean_object* v_a_1456_){
_start:
{
size_t v_sz_1457_; size_t v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; 
v_sz_1457_ = lean_array_size(v_a_1456_);
v___x_1458_ = ((size_t)0ULL);
v___x_1459_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__1_spec__2(v_sz_1457_, v___x_1458_, v_a_1456_);
v___x_1460_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1460_, 0, v___x_1459_);
return v___x_1460_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_instToJsonRequest_toJson(lean_object* v_x_1466_){
_start:
{
lean_object* v_imports_1467_; lean_object* v_searchPath_1468_; lean_object* v_consts_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; 
v_imports_1467_ = lean_ctor_get(v_x_1466_, 0);
lean_inc_ref(v_imports_1467_);
v_searchPath_1468_ = lean_ctor_get(v_x_1466_, 1);
lean_inc_ref(v_searchPath_1468_);
v_consts_1469_ = lean_ctor_get(v_x_1466_, 2);
lean_inc_ref(v_consts_1469_);
lean_dec_ref(v_x_1466_);
v___x_1470_ = ((lean_object*)(l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__0));
v___x_1471_ = l_Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__0(v_imports_1467_);
v___x_1472_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1472_, 0, v___x_1470_);
lean_ctor_set(v___x_1472_, 1, v___x_1471_);
v___x_1473_ = lean_box(0);
v___x_1474_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1474_, 0, v___x_1472_);
lean_ctor_set(v___x_1474_, 1, v___x_1473_);
v___x_1475_ = ((lean_object*)(l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__1));
v___x_1476_ = l_Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__1(v_searchPath_1468_);
v___x_1477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1477_, 0, v___x_1475_);
lean_ctor_set(v___x_1477_, 1, v___x_1476_);
v___x_1478_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1478_, 0, v___x_1477_);
lean_ctor_set(v___x_1478_, 1, v___x_1473_);
v___x_1479_ = ((lean_object*)(l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__2));
v___x_1480_ = l_Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__2(v_consts_1469_);
v___x_1481_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1481_, 0, v___x_1479_);
lean_ctor_set(v___x_1481_, 1, v___x_1480_);
v___x_1482_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1482_, 0, v___x_1481_);
lean_ctor_set(v___x_1482_, 1, v___x_1473_);
v___x_1483_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1483_, 0, v___x_1482_);
lean_ctor_set(v___x_1483_, 1, v___x_1473_);
v___x_1484_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1484_, 0, v___x_1478_);
lean_ctor_set(v___x_1484_, 1, v___x_1483_);
v___x_1485_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1485_, 0, v___x_1474_);
lean_ctor_set(v___x_1485_, 1, v___x_1484_);
v___x_1486_ = ((lean_object*)(l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__3));
v___x_1487_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__3(v___x_1485_, v___x_1486_);
v___x_1488_ = l_Lean_Json_mkObj(v___x_1487_);
lean_dec(v___x_1487_);
return v___x_1488_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4_spec__7(size_t v_sz_1491_, size_t v_i_1492_, lean_object* v_bs_1493_){
_start:
{
uint8_t v___x_1494_; 
v___x_1494_ = lean_usize_dec_lt(v_i_1492_, v_sz_1491_);
if (v___x_1494_ == 0)
{
lean_object* v___x_1495_; 
v___x_1495_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1495_, 0, v_bs_1493_);
return v___x_1495_;
}
else
{
lean_object* v_v_1496_; lean_object* v___x_1497_; 
v_v_1496_ = lean_array_uget_borrowed(v_bs_1493_, v_i_1492_);
lean_inc(v_v_1496_);
v___x_1497_ = l_Lean_Name_fromJson_x3f(v_v_1496_);
if (lean_ptr_tag(v___x_1497_) == 0)
{
lean_object* v_a_1498_; lean_object* v___x_1500_; uint8_t v_isShared_1501_; uint8_t v_isSharedCheck_1505_; 
lean_dec_ref(v_bs_1493_);
v_a_1498_ = lean_ctor_get(v___x_1497_, 0);
v_isSharedCheck_1505_ = !lean_is_exclusive(v___x_1497_);
if (v_isSharedCheck_1505_ == 0)
{
v___x_1500_ = v___x_1497_;
v_isShared_1501_ = v_isSharedCheck_1505_;
goto v_resetjp_1499_;
}
else
{
lean_inc(v_a_1498_);
lean_dec(v___x_1497_);
v___x_1500_ = lean_box(0);
v_isShared_1501_ = v_isSharedCheck_1505_;
goto v_resetjp_1499_;
}
v_resetjp_1499_:
{
lean_object* v___x_1503_; 
if (v_isShared_1501_ == 0)
{
v___x_1503_ = v___x_1500_;
goto v_reusejp_1502_;
}
else
{
lean_object* v_reuseFailAlloc_1504_; 
v_reuseFailAlloc_1504_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1504_, 0, v_a_1498_);
v___x_1503_ = v_reuseFailAlloc_1504_;
goto v_reusejp_1502_;
}
v_reusejp_1502_:
{
return v___x_1503_;
}
}
}
else
{
lean_object* v_a_1506_; lean_object* v___x_1507_; lean_object* v_bs_x27_1508_; size_t v___x_1509_; size_t v___x_1510_; lean_object* v___x_1511_; 
v_a_1506_ = lean_ctor_get(v___x_1497_, 0);
lean_inc(v_a_1506_);
lean_dec_ref_known(v___x_1497_, 1);
v___x_1507_ = lean_unsigned_to_nat(0u);
v_bs_x27_1508_ = lean_array_uset(v_bs_1493_, v_i_1492_, v___x_1507_);
v___x_1509_ = ((size_t)1ULL);
v___x_1510_ = lean_usize_add(v_i_1492_, v___x_1509_);
v___x_1511_ = lean_array_uset(v_bs_x27_1508_, v_i_1492_, v_a_1506_);
v_i_1492_ = v___x_1510_;
v_bs_1493_ = v___x_1511_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4_spec__7___boxed(lean_object* v_sz_1513_, lean_object* v_i_1514_, lean_object* v_bs_1515_){
_start:
{
size_t v_sz_boxed_1516_; size_t v_i_boxed_1517_; lean_object* v_res_1518_; 
v_sz_boxed_1516_ = lean_unbox_usize(v_sz_1513_);
lean_dec(v_sz_1513_);
v_i_boxed_1517_ = lean_unbox_usize(v_i_1514_);
lean_dec(v_i_1514_);
v_res_1518_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4_spec__7(v_sz_boxed_1516_, v_i_boxed_1517_, v_bs_1515_);
return v_res_1518_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4(lean_object* v_x_1521_){
_start:
{
if (lean_obj_tag(v_x_1521_) == 4)
{
lean_object* v_elems_1522_; size_t v_sz_1523_; size_t v___x_1524_; lean_object* v___x_1525_; 
v_elems_1522_ = lean_ctor_get(v_x_1521_, 0);
lean_inc_ref(v_elems_1522_);
lean_dec_ref_known(v_x_1521_, 1);
v_sz_1523_ = lean_array_size(v_elems_1522_);
v___x_1524_ = ((size_t)0ULL);
v___x_1525_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4_spec__7(v_sz_1523_, v___x_1524_, v_elems_1522_);
return v___x_1525_;
}
else
{
lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; 
v___x_1526_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__0));
v___x_1527_ = lean_unsigned_to_nat(80u);
v___x_1528_ = l_Lean_Json_pretty(v_x_1521_, v___x_1527_);
v___x_1529_ = lean_string_append(v___x_1526_, v___x_1528_);
lean_dec_ref(v___x_1528_);
v___x_1530_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__1));
v___x_1531_ = lean_string_append(v___x_1529_, v___x_1530_);
v___x_1532_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1532_, 0, v___x_1531_);
return v___x_1532_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2(lean_object* v_j_1533_, lean_object* v_k_1534_){
_start:
{
lean_object* v___x_1535_; lean_object* v___x_1536_; 
v___x_1535_ = l_Lean_Json_getObjValD(v_j_1533_, v_k_1534_);
v___x_1536_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4(v___x_1535_);
return v___x_1536_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2___boxed(lean_object* v_j_1537_, lean_object* v_k_1538_){
_start:
{
lean_object* v_res_1539_; 
v_res_1539_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2(v_j_1537_, v_k_1538_);
lean_dec_ref(v_k_1538_);
return v_res_1539_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2_spec__4(size_t v_sz_1540_, size_t v_i_1541_, lean_object* v_bs_1542_){
_start:
{
uint8_t v___x_1543_; 
v___x_1543_ = lean_usize_dec_lt(v_i_1541_, v_sz_1540_);
if (v___x_1543_ == 0)
{
lean_object* v___x_1544_; 
v___x_1544_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1544_, 0, v_bs_1542_);
return v___x_1544_;
}
else
{
lean_object* v_v_1545_; lean_object* v___x_1546_; 
v_v_1545_ = lean_array_uget_borrowed(v_bs_1542_, v_i_1541_);
lean_inc(v_v_1545_);
v___x_1546_ = l_Lean_Json_getStr_x3f(v_v_1545_);
if (lean_ptr_tag(v___x_1546_) == 0)
{
lean_object* v_a_1547_; lean_object* v___x_1549_; uint8_t v_isShared_1550_; uint8_t v_isSharedCheck_1554_; 
lean_dec_ref(v_bs_1542_);
v_a_1547_ = lean_ctor_get(v___x_1546_, 0);
v_isSharedCheck_1554_ = !lean_is_exclusive(v___x_1546_);
if (v_isSharedCheck_1554_ == 0)
{
v___x_1549_ = v___x_1546_;
v_isShared_1550_ = v_isSharedCheck_1554_;
goto v_resetjp_1548_;
}
else
{
lean_inc(v_a_1547_);
lean_dec(v___x_1546_);
v___x_1549_ = lean_box(0);
v_isShared_1550_ = v_isSharedCheck_1554_;
goto v_resetjp_1548_;
}
v_resetjp_1548_:
{
lean_object* v___x_1552_; 
if (v_isShared_1550_ == 0)
{
v___x_1552_ = v___x_1549_;
goto v_reusejp_1551_;
}
else
{
lean_object* v_reuseFailAlloc_1553_; 
v_reuseFailAlloc_1553_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1553_, 0, v_a_1547_);
v___x_1552_ = v_reuseFailAlloc_1553_;
goto v_reusejp_1551_;
}
v_reusejp_1551_:
{
return v___x_1552_;
}
}
}
else
{
lean_object* v_a_1555_; lean_object* v___x_1556_; lean_object* v_bs_x27_1557_; size_t v___x_1558_; size_t v___x_1559_; lean_object* v___x_1560_; 
v_a_1555_ = lean_ctor_get(v___x_1546_, 0);
lean_inc(v_a_1555_);
lean_dec_ref_known(v___x_1546_, 1);
v___x_1556_ = lean_unsigned_to_nat(0u);
v_bs_x27_1557_ = lean_array_uset(v_bs_1542_, v_i_1541_, v___x_1556_);
v___x_1558_ = ((size_t)1ULL);
v___x_1559_ = lean_usize_add(v_i_1541_, v___x_1558_);
v___x_1560_ = lean_array_uset(v_bs_x27_1557_, v_i_1541_, v_a_1555_);
v_i_1541_ = v___x_1559_;
v_bs_1542_ = v___x_1560_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2_spec__4___boxed(lean_object* v_sz_1562_, lean_object* v_i_1563_, lean_object* v_bs_1564_){
_start:
{
size_t v_sz_boxed_1565_; size_t v_i_boxed_1566_; lean_object* v_res_1567_; 
v_sz_boxed_1565_ = lean_unbox_usize(v_sz_1562_);
lean_dec(v_sz_1562_);
v_i_boxed_1566_ = lean_unbox_usize(v_i_1563_);
lean_dec(v_i_1563_);
v_res_1567_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2_spec__4(v_sz_boxed_1565_, v_i_boxed_1566_, v_bs_1564_);
return v_res_1567_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2(lean_object* v_x_1568_){
_start:
{
if (lean_obj_tag(v_x_1568_) == 4)
{
lean_object* v_elems_1569_; size_t v_sz_1570_; size_t v___x_1571_; lean_object* v___x_1572_; 
v_elems_1569_ = lean_ctor_get(v_x_1568_, 0);
lean_inc_ref(v_elems_1569_);
lean_dec_ref_known(v_x_1568_, 1);
v_sz_1570_ = lean_array_size(v_elems_1569_);
v___x_1571_ = ((size_t)0ULL);
v___x_1572_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2_spec__4(v_sz_1570_, v___x_1571_, v_elems_1569_);
return v___x_1572_;
}
else
{
lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; 
v___x_1573_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__0));
v___x_1574_ = lean_unsigned_to_nat(80u);
v___x_1575_ = l_Lean_Json_pretty(v_x_1568_, v___x_1574_);
v___x_1576_ = lean_string_append(v___x_1573_, v___x_1575_);
lean_dec_ref(v___x_1575_);
v___x_1577_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__1));
v___x_1578_ = lean_string_append(v___x_1576_, v___x_1577_);
v___x_1579_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1579_, 0, v___x_1578_);
return v___x_1579_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1(lean_object* v_j_1580_, lean_object* v_k_1581_){
_start:
{
lean_object* v___x_1582_; lean_object* v___x_1583_; 
v___x_1582_ = l_Lean_Json_getObjValD(v_j_1580_, v_k_1581_);
v___x_1583_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2(v___x_1582_);
return v___x_1583_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1___boxed(lean_object* v_j_1584_, lean_object* v_k_1585_){
_start:
{
lean_object* v_res_1586_; 
v_res_1586_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1(v_j_1584_, v_k_1585_);
lean_dec_ref(v_k_1585_);
return v_res_1586_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0_spec__1(size_t v_sz_1587_, size_t v_i_1588_, lean_object* v_bs_1589_){
_start:
{
uint8_t v___x_1590_; 
v___x_1590_ = lean_usize_dec_lt(v_i_1588_, v_sz_1587_);
if (v___x_1590_ == 0)
{
lean_object* v___x_1591_; 
v___x_1591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1591_, 0, v_bs_1589_);
return v___x_1591_;
}
else
{
lean_object* v_v_1592_; lean_object* v___x_1593_; 
v_v_1592_ = lean_array_uget_borrowed(v_bs_1589_, v_i_1588_);
lean_inc(v_v_1592_);
v___x_1593_ = l_Lean_instFromJsonImport_fromJson(v_v_1592_);
if (lean_ptr_tag(v___x_1593_) == 0)
{
lean_object* v_a_1594_; lean_object* v___x_1596_; uint8_t v_isShared_1597_; uint8_t v_isSharedCheck_1601_; 
lean_dec_ref(v_bs_1589_);
v_a_1594_ = lean_ctor_get(v___x_1593_, 0);
v_isSharedCheck_1601_ = !lean_is_exclusive(v___x_1593_);
if (v_isSharedCheck_1601_ == 0)
{
v___x_1596_ = v___x_1593_;
v_isShared_1597_ = v_isSharedCheck_1601_;
goto v_resetjp_1595_;
}
else
{
lean_inc(v_a_1594_);
lean_dec(v___x_1593_);
v___x_1596_ = lean_box(0);
v_isShared_1597_ = v_isSharedCheck_1601_;
goto v_resetjp_1595_;
}
v_resetjp_1595_:
{
lean_object* v___x_1599_; 
if (v_isShared_1597_ == 0)
{
v___x_1599_ = v___x_1596_;
goto v_reusejp_1598_;
}
else
{
lean_object* v_reuseFailAlloc_1600_; 
v_reuseFailAlloc_1600_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1600_, 0, v_a_1594_);
v___x_1599_ = v_reuseFailAlloc_1600_;
goto v_reusejp_1598_;
}
v_reusejp_1598_:
{
return v___x_1599_;
}
}
}
else
{
lean_object* v_a_1602_; lean_object* v___x_1603_; lean_object* v_bs_x27_1604_; size_t v___x_1605_; size_t v___x_1606_; lean_object* v___x_1607_; 
v_a_1602_ = lean_ctor_get(v___x_1593_, 0);
lean_inc(v_a_1602_);
lean_dec_ref_known(v___x_1593_, 1);
v___x_1603_ = lean_unsigned_to_nat(0u);
v_bs_x27_1604_ = lean_array_uset(v_bs_1589_, v_i_1588_, v___x_1603_);
v___x_1605_ = ((size_t)1ULL);
v___x_1606_ = lean_usize_add(v_i_1588_, v___x_1605_);
v___x_1607_ = lean_array_uset(v_bs_x27_1604_, v_i_1588_, v_a_1602_);
v_i_1588_ = v___x_1606_;
v_bs_1589_ = v___x_1607_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0_spec__1___boxed(lean_object* v_sz_1609_, lean_object* v_i_1610_, lean_object* v_bs_1611_){
_start:
{
size_t v_sz_boxed_1612_; size_t v_i_boxed_1613_; lean_object* v_res_1614_; 
v_sz_boxed_1612_ = lean_unbox_usize(v_sz_1609_);
lean_dec(v_sz_1609_);
v_i_boxed_1613_ = lean_unbox_usize(v_i_1610_);
lean_dec(v_i_1610_);
v_res_1614_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0_spec__1(v_sz_boxed_1612_, v_i_boxed_1613_, v_bs_1611_);
return v_res_1614_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0(lean_object* v_x_1615_){
_start:
{
if (lean_obj_tag(v_x_1615_) == 4)
{
lean_object* v_elems_1616_; size_t v_sz_1617_; size_t v___x_1618_; lean_object* v___x_1619_; 
v_elems_1616_ = lean_ctor_get(v_x_1615_, 0);
lean_inc_ref(v_elems_1616_);
lean_dec_ref_known(v_x_1615_, 1);
v_sz_1617_ = lean_array_size(v_elems_1616_);
v___x_1618_ = ((size_t)0ULL);
v___x_1619_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0_spec__1(v_sz_1617_, v___x_1618_, v_elems_1616_);
return v___x_1619_;
}
else
{
lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; 
v___x_1620_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__0));
v___x_1621_ = lean_unsigned_to_nat(80u);
v___x_1622_ = l_Lean_Json_pretty(v_x_1615_, v___x_1621_);
v___x_1623_ = lean_string_append(v___x_1620_, v___x_1622_);
lean_dec_ref(v___x_1622_);
v___x_1624_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__1));
v___x_1625_ = lean_string_append(v___x_1623_, v___x_1624_);
v___x_1626_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1626_, 0, v___x_1625_);
return v___x_1626_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0(lean_object* v_j_1627_, lean_object* v_k_1628_){
_start:
{
lean_object* v___x_1629_; lean_object* v___x_1630_; 
v___x_1629_ = l_Lean_Json_getObjValD(v_j_1627_, v_k_1628_);
v___x_1630_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0(v___x_1629_);
return v___x_1630_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0___boxed(lean_object* v_j_1631_, lean_object* v_k_1632_){
_start:
{
lean_object* v_res_1633_; 
v_res_1633_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0(v_j_1631_, v_k_1632_);
lean_dec_ref(v_k_1632_);
return v_res_1633_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__4(void){
_start:
{
uint8_t v___x_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; 
v___x_1641_ = 1;
v___x_1642_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__3));
v___x_1643_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1642_, v___x_1641_);
return v___x_1643_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6(void){
_start:
{
lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; 
v___x_1645_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__5));
v___x_1646_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__4, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__4_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__4);
v___x_1647_ = lean_string_append(v___x_1646_, v___x_1645_);
return v___x_1647_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__8(void){
_start:
{
uint8_t v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; 
v___x_1650_ = 1;
v___x_1651_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__7));
v___x_1652_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1651_, v___x_1650_);
return v___x_1652_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__9(void){
_start:
{
lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; 
v___x_1653_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__8, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__8_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__8);
v___x_1654_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6);
v___x_1655_ = lean_string_append(v___x_1654_, v___x_1653_);
return v___x_1655_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__11(void){
_start:
{
lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; 
v___x_1657_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__10));
v___x_1658_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__9, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__9_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__9);
v___x_1659_ = lean_string_append(v___x_1658_, v___x_1657_);
return v___x_1659_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__13(void){
_start:
{
uint8_t v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; 
v___x_1662_ = 1;
v___x_1663_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__12));
v___x_1664_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1663_, v___x_1662_);
return v___x_1664_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__14(void){
_start:
{
lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; 
v___x_1665_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__13, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__13_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__13);
v___x_1666_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6);
v___x_1667_ = lean_string_append(v___x_1666_, v___x_1665_);
return v___x_1667_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__15(void){
_start:
{
lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; 
v___x_1668_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__10));
v___x_1669_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__14, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__14_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__14);
v___x_1670_ = lean_string_append(v___x_1669_, v___x_1668_);
return v___x_1670_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__17(void){
_start:
{
uint8_t v___x_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; 
v___x_1673_ = 1;
v___x_1674_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__16));
v___x_1675_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1674_, v___x_1673_);
return v___x_1675_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__18(void){
_start:
{
lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; 
v___x_1676_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__17, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__17_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__17);
v___x_1677_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6);
v___x_1678_ = lean_string_append(v___x_1677_, v___x_1676_);
return v___x_1678_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__19(void){
_start:
{
lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; 
v___x_1679_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__10));
v___x_1680_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__18, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__18_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__18);
v___x_1681_ = lean_string_append(v___x_1680_, v___x_1679_);
return v___x_1681_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_instFromJsonRequest_fromJson(lean_object* v_json_1682_){
_start:
{
lean_object* v___x_1683_; lean_object* v___x_1684_; 
v___x_1683_ = ((lean_object*)(l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__0));
lean_inc(v_json_1682_);
v___x_1684_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0(v_json_1682_, v___x_1683_);
if (lean_ptr_tag(v___x_1684_) == 0)
{
lean_object* v_a_1685_; lean_object* v___x_1687_; uint8_t v_isShared_1688_; uint8_t v_isSharedCheck_1694_; 
lean_dec(v_json_1682_);
v_a_1685_ = lean_ctor_get(v___x_1684_, 0);
v_isSharedCheck_1694_ = !lean_is_exclusive(v___x_1684_);
if (v_isSharedCheck_1694_ == 0)
{
v___x_1687_ = v___x_1684_;
v_isShared_1688_ = v_isSharedCheck_1694_;
goto v_resetjp_1686_;
}
else
{
lean_inc(v_a_1685_);
lean_dec(v___x_1684_);
v___x_1687_ = lean_box(0);
v_isShared_1688_ = v_isSharedCheck_1694_;
goto v_resetjp_1686_;
}
v_resetjp_1686_:
{
lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1692_; 
v___x_1689_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__11, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__11_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__11);
v___x_1690_ = lean_string_append(v___x_1689_, v_a_1685_);
lean_dec(v_a_1685_);
if (v_isShared_1688_ == 0)
{
lean_ctor_set(v___x_1687_, 0, v___x_1690_);
v___x_1692_ = v___x_1687_;
goto v_reusejp_1691_;
}
else
{
lean_object* v_reuseFailAlloc_1693_; 
v_reuseFailAlloc_1693_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1693_, 0, v___x_1690_);
v___x_1692_ = v_reuseFailAlloc_1693_;
goto v_reusejp_1691_;
}
v_reusejp_1691_:
{
return v___x_1692_;
}
}
}
else
{
lean_object* v_a_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; 
v_a_1695_ = lean_ctor_get(v___x_1684_, 0);
lean_inc(v_a_1695_);
lean_dec_ref_known(v___x_1684_, 1);
v___x_1696_ = ((lean_object*)(l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__1));
lean_inc(v_json_1682_);
v___x_1697_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1(v_json_1682_, v___x_1696_);
if (lean_ptr_tag(v___x_1697_) == 0)
{
lean_object* v_a_1698_; lean_object* v___x_1700_; uint8_t v_isShared_1701_; uint8_t v_isSharedCheck_1707_; 
lean_dec(v_a_1695_);
lean_dec(v_json_1682_);
v_a_1698_ = lean_ctor_get(v___x_1697_, 0);
v_isSharedCheck_1707_ = !lean_is_exclusive(v___x_1697_);
if (v_isSharedCheck_1707_ == 0)
{
v___x_1700_ = v___x_1697_;
v_isShared_1701_ = v_isSharedCheck_1707_;
goto v_resetjp_1699_;
}
else
{
lean_inc(v_a_1698_);
lean_dec(v___x_1697_);
v___x_1700_ = lean_box(0);
v_isShared_1701_ = v_isSharedCheck_1707_;
goto v_resetjp_1699_;
}
v_resetjp_1699_:
{
lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1705_; 
v___x_1702_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__15, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__15_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__15);
v___x_1703_ = lean_string_append(v___x_1702_, v_a_1698_);
lean_dec(v_a_1698_);
if (v_isShared_1701_ == 0)
{
lean_ctor_set(v___x_1700_, 0, v___x_1703_);
v___x_1705_ = v___x_1700_;
goto v_reusejp_1704_;
}
else
{
lean_object* v_reuseFailAlloc_1706_; 
v_reuseFailAlloc_1706_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1706_, 0, v___x_1703_);
v___x_1705_ = v_reuseFailAlloc_1706_;
goto v_reusejp_1704_;
}
v_reusejp_1704_:
{
return v___x_1705_;
}
}
}
else
{
lean_object* v_a_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; 
v_a_1708_ = lean_ctor_get(v___x_1697_, 0);
lean_inc(v_a_1708_);
lean_dec_ref_known(v___x_1697_, 1);
v___x_1709_ = ((lean_object*)(l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__2));
v___x_1710_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2(v_json_1682_, v___x_1709_);
if (lean_ptr_tag(v___x_1710_) == 0)
{
lean_object* v_a_1711_; lean_object* v___x_1713_; uint8_t v_isShared_1714_; uint8_t v_isSharedCheck_1720_; 
lean_dec(v_a_1708_);
lean_dec(v_a_1695_);
v_a_1711_ = lean_ctor_get(v___x_1710_, 0);
v_isSharedCheck_1720_ = !lean_is_exclusive(v___x_1710_);
if (v_isSharedCheck_1720_ == 0)
{
v___x_1713_ = v___x_1710_;
v_isShared_1714_ = v_isSharedCheck_1720_;
goto v_resetjp_1712_;
}
else
{
lean_inc(v_a_1711_);
lean_dec(v___x_1710_);
v___x_1713_ = lean_box(0);
v_isShared_1714_ = v_isSharedCheck_1720_;
goto v_resetjp_1712_;
}
v_resetjp_1712_:
{
lean_object* v___x_1715_; lean_object* v___x_1716_; lean_object* v___x_1718_; 
v___x_1715_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__19, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__19_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__19);
v___x_1716_ = lean_string_append(v___x_1715_, v_a_1711_);
lean_dec(v_a_1711_);
if (v_isShared_1714_ == 0)
{
lean_ctor_set(v___x_1713_, 0, v___x_1716_);
v___x_1718_ = v___x_1713_;
goto v_reusejp_1717_;
}
else
{
lean_object* v_reuseFailAlloc_1719_; 
v_reuseFailAlloc_1719_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1719_, 0, v___x_1716_);
v___x_1718_ = v_reuseFailAlloc_1719_;
goto v_reusejp_1717_;
}
v_reusejp_1717_:
{
return v___x_1718_;
}
}
}
else
{
lean_object* v_a_1721_; lean_object* v___x_1723_; uint8_t v_isShared_1724_; uint8_t v_isSharedCheck_1729_; 
v_a_1721_ = lean_ctor_get(v___x_1710_, 0);
v_isSharedCheck_1729_ = !lean_is_exclusive(v___x_1710_);
if (v_isSharedCheck_1729_ == 0)
{
v___x_1723_ = v___x_1710_;
v_isShared_1724_ = v_isSharedCheck_1729_;
goto v_resetjp_1722_;
}
else
{
lean_inc(v_a_1721_);
lean_dec(v___x_1710_);
v___x_1723_ = lean_box(0);
v_isShared_1724_ = v_isSharedCheck_1729_;
goto v_resetjp_1722_;
}
v_resetjp_1722_:
{
lean_object* v___x_1725_; lean_object* v___x_1727_; 
v___x_1725_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1725_, 0, v_a_1695_);
lean_ctor_set(v___x_1725_, 1, v_a_1708_);
lean_ctor_set(v___x_1725_, 2, v_a_1721_);
if (v_isShared_1724_ == 0)
{
lean_ctor_set(v___x_1723_, 0, v___x_1725_);
v___x_1727_ = v___x_1723_;
goto v_reusejp_1726_;
}
else
{
lean_object* v_reuseFailAlloc_1728_; 
v_reuseFailAlloc_1728_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1728_, 0, v___x_1725_);
v___x_1727_ = v_reuseFailAlloc_1728_;
goto v_reusejp_1726_;
}
v_reusejp_1726_:
{
return v___x_1727_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__1(size_t v_sz_1732_, size_t v_i_1733_, lean_object* v_bs_1734_){
_start:
{
uint8_t v___x_1735_; 
v___x_1735_ = lean_usize_dec_lt(v_i_1733_, v_sz_1732_);
if (v___x_1735_ == 0)
{
return v_bs_1734_;
}
else
{
lean_object* v_v_1736_; lean_object* v_axioms_1737_; lean_object* v___x_1738_; lean_object* v_bs_x27_1739_; size_t v___x_1740_; size_t v___x_1741_; lean_object* v___x_1742_; 
v_v_1736_ = lean_array_uget_borrowed(v_bs_1734_, v_i_1733_);
v_axioms_1737_ = lean_ctor_get(v_v_1736_, 0);
lean_inc_ref(v_axioms_1737_);
v___x_1738_ = lean_unsigned_to_nat(0u);
v_bs_x27_1739_ = lean_array_uset(v_bs_1734_, v_i_1733_, v___x_1738_);
v___x_1740_ = ((size_t)1ULL);
v___x_1741_ = lean_usize_add(v_i_1733_, v___x_1740_);
v___x_1742_ = lean_array_uset(v_bs_x27_1739_, v_i_1733_, v_axioms_1737_);
v_i_1733_ = v___x_1741_;
v_bs_1734_ = v___x_1742_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__1___boxed(lean_object* v_sz_1744_, lean_object* v_i_1745_, lean_object* v_bs_1746_){
_start:
{
size_t v_sz_boxed_1747_; size_t v_i_boxed_1748_; lean_object* v_res_1749_; 
v_sz_boxed_1747_ = lean_unbox_usize(v_sz_1744_);
lean_dec(v_sz_1744_);
v_i_boxed_1748_ = lean_unbox_usize(v_i_1745_);
lean_dec(v_i_1745_);
v_res_1749_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__1(v_sz_boxed_1747_, v_i_boxed_1748_, v_bs_1746_);
return v_res_1749_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__0(size_t v_sz_1750_, size_t v_i_1751_, lean_object* v_bs_1752_, lean_object* v___y_1753_, lean_object* v___y_1754_){
_start:
{
uint8_t v___x_1755_; 
v___x_1755_ = lean_usize_dec_lt(v_i_1751_, v_sz_1750_);
if (v___x_1755_ == 0)
{
lean_object* v___x_1756_; 
v___x_1756_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1756_, 0, v_bs_1752_);
lean_ctor_set(v___x_1756_, 1, v___y_1754_);
return v___x_1756_;
}
else
{
lean_object* v_v_1757_; lean_object* v___x_1758_; lean_object* v_fst_1759_; lean_object* v_snd_1760_; lean_object* v___x_1761_; lean_object* v_bs_x27_1762_; size_t v___x_1763_; size_t v___x_1764_; lean_object* v___x_1765_; 
v_v_1757_ = lean_array_uget_borrowed(v_bs_1752_, v_i_1751_);
lean_inc(v_v_1757_);
v___x_1758_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet(v_v_1757_, v___y_1753_, v___y_1754_);
v_fst_1759_ = lean_ctor_get(v___x_1758_, 0);
lean_inc(v_fst_1759_);
v_snd_1760_ = lean_ctor_get(v___x_1758_, 1);
lean_inc(v_snd_1760_);
lean_dec_ref(v___x_1758_);
v___x_1761_ = lean_unsigned_to_nat(0u);
v_bs_x27_1762_ = lean_array_uset(v_bs_1752_, v_i_1751_, v___x_1761_);
v___x_1763_ = ((size_t)1ULL);
v___x_1764_ = lean_usize_add(v_i_1751_, v___x_1763_);
v___x_1765_ = lean_array_uset(v_bs_x27_1762_, v_i_1751_, v_fst_1759_);
v_i_1751_ = v___x_1764_;
v_bs_1752_ = v___x_1765_;
v___y_1754_ = v_snd_1760_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__0___boxed(lean_object* v_sz_1767_, lean_object* v_i_1768_, lean_object* v_bs_1769_, lean_object* v___y_1770_, lean_object* v___y_1771_){
_start:
{
size_t v_sz_boxed_1772_; size_t v_i_boxed_1773_; lean_object* v_res_1774_; 
v_sz_boxed_1772_ = lean_unbox_usize(v_sz_1767_);
lean_dec(v_sz_1767_);
v_i_boxed_1773_ = lean_unbox_usize(v_i_1768_);
lean_dec(v_i_1768_);
v_res_1774_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__0(v_sz_boxed_1772_, v_i_boxed_1773_, v_bs_1769_, v___y_1770_, v___y_1771_);
lean_dec_ref(v___y_1770_);
return v_res_1774_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_handleRequest(lean_object* v_req_1779_, lean_object* v_importArts_1780_){
_start:
{
lean_object* v_imports_1782_; lean_object* v_searchPath_1783_; lean_object* v_consts_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; uint32_t v___x_1789_; lean_object* v___x_1790_; uint8_t v___x_1791_; uint8_t v___x_1792_; lean_object* v___x_1793_; 
v_imports_1782_ = lean_ctor_get(v_req_1779_, 0);
lean_inc_ref(v_imports_1782_);
v_searchPath_1783_ = lean_ctor_get(v_req_1779_, 1);
lean_inc_ref(v_searchPath_1783_);
v_consts_1784_ = lean_ctor_get(v_req_1779_, 2);
lean_inc_ref(v_consts_1784_);
lean_dec_ref(v_req_1779_);
v___x_1785_ = l_Lean_searchPathRef;
v___x_1786_ = lean_array_to_list(v_searchPath_1783_);
v___x_1787_ = lean_st_ref_swap(v___x_1785_, v___x_1786_);
lean_dec(v___x_1787_);
v___x_1788_ = l_Lean_Options_empty;
v___x_1789_ = 0;
v___x_1790_ = ((lean_object*)(l_Lean_CollectAxioms_handleRequest___closed__0));
v___x_1791_ = 0;
v___x_1792_ = 2;
v___x_1793_ = l_Lean_importModules(v_imports_1782_, v___x_1788_, v___x_1789_, v___x_1790_, v___x_1791_, v___x_1791_, v___x_1792_, v_importArts_1780_, v___x_1791_);
if (lean_ptr_tag(v___x_1793_) == 0)
{
lean_object* v_a_1794_; lean_object* v___x_1796_; uint8_t v_isShared_1797_; uint8_t v_isSharedCheck_1809_; 
v_a_1794_ = lean_ctor_get(v___x_1793_, 0);
v_isSharedCheck_1809_ = !lean_is_exclusive(v___x_1793_);
if (v_isSharedCheck_1809_ == 0)
{
v___x_1796_ = v___x_1793_;
v_isShared_1797_ = v_isSharedCheck_1809_;
goto v_resetjp_1795_;
}
else
{
lean_inc(v_a_1794_);
lean_dec(v___x_1793_);
v___x_1796_ = lean_box(0);
v_isShared_1797_ = v_isSharedCheck_1809_;
goto v_resetjp_1795_;
}
v_resetjp_1795_:
{
size_t v_sz_1798_; size_t v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; size_t v_sz_1804_; lean_object* v___x_1805_; lean_object* v___x_1807_; 
v_sz_1798_ = lean_array_size(v_consts_1784_);
v___x_1799_ = ((size_t)0ULL);
v___x_1800_ = lean_box_usize(v_sz_1798_);
v___x_1801_ = ((lean_object*)(l_Lean_CollectAxioms_handleRequest___boxed__const__1));
v___x_1802_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__0___boxed), 5, 3);
lean_closure_set(v___x_1802_, 0, v___x_1800_);
lean_closure_set(v___x_1802_, 1, v___x_1801_);
lean_closure_set(v___x_1802_, 2, v_consts_1784_);
v___x_1803_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg(v_a_1794_, v___x_1802_, v___x_1791_);
v_sz_1804_ = lean_array_size(v___x_1803_);
v___x_1805_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__1(v_sz_1804_, v___x_1799_, v___x_1803_);
if (v_isShared_1797_ == 0)
{
lean_ctor_set(v___x_1796_, 0, v___x_1805_);
v___x_1807_ = v___x_1796_;
goto v_reusejp_1806_;
}
else
{
lean_object* v_reuseFailAlloc_1808_; 
v_reuseFailAlloc_1808_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1808_, 0, v___x_1805_);
v___x_1807_ = v_reuseFailAlloc_1808_;
goto v_reusejp_1806_;
}
v_reusejp_1806_:
{
return v___x_1807_;
}
}
}
else
{
lean_object* v_a_1810_; lean_object* v___x_1812_; uint8_t v_isShared_1813_; uint8_t v_isSharedCheck_1817_; 
lean_dec_ref(v_consts_1784_);
v_a_1810_ = lean_ctor_get(v___x_1793_, 0);
v_isSharedCheck_1817_ = !lean_is_exclusive(v___x_1793_);
if (v_isSharedCheck_1817_ == 0)
{
v___x_1812_ = v___x_1793_;
v_isShared_1813_ = v_isSharedCheck_1817_;
goto v_resetjp_1811_;
}
else
{
lean_inc(v_a_1810_);
lean_dec(v___x_1793_);
v___x_1812_ = lean_box(0);
v_isShared_1813_ = v_isSharedCheck_1817_;
goto v_resetjp_1811_;
}
v_resetjp_1811_:
{
lean_object* v___x_1815_; 
if (v_isShared_1813_ == 0)
{
v___x_1815_ = v___x_1812_;
goto v_reusejp_1814_;
}
else
{
lean_object* v_reuseFailAlloc_1816_; 
v_reuseFailAlloc_1816_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1816_, 0, v_a_1810_);
v___x_1815_ = v_reuseFailAlloc_1816_;
goto v_reusejp_1814_;
}
v_reusejp_1814_:
{
return v___x_1815_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_handleRequest___boxed(lean_object* v_req_1818_, lean_object* v_importArts_1819_, lean_object* v_a_1820_){
_start:
{
lean_object* v_res_1821_; 
v_res_1821_ = l_Lean_CollectAxioms_handleRequest(v_req_1818_, v_importArts_1819_);
return v_res_1821_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; 
v___x_1828_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn___closed__1_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2_));
v___x_1829_ = lean_st_mk_ref(v___x_1828_);
v___x_1830_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1830_, 0, v___x_1829_);
return v___x_1830_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2____boxed(lean_object* v_a_1831_){
_start:
{
lean_object* v_res_1832_; 
v_res_1832_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2_();
return v_res_1832_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___redArg(lean_object* v_e_1833_){
_start:
{
if (lean_ptr_tag(v_e_1833_) == 0)
{
lean_object* v_a_1835_; lean_object* v___x_1837_; uint8_t v_isShared_1838_; uint8_t v_isSharedCheck_1843_; 
v_a_1835_ = lean_ctor_get(v_e_1833_, 0);
v_isSharedCheck_1843_ = !lean_is_exclusive(v_e_1833_);
if (v_isSharedCheck_1843_ == 0)
{
v___x_1837_ = v_e_1833_;
v_isShared_1838_ = v_isSharedCheck_1843_;
goto v_resetjp_1836_;
}
else
{
lean_inc(v_a_1835_);
lean_dec(v_e_1833_);
v___x_1837_ = lean_box(0);
v_isShared_1838_ = v_isSharedCheck_1843_;
goto v_resetjp_1836_;
}
v_resetjp_1836_:
{
lean_object* v___x_1839_; lean_object* v___x_1841_; 
v___x_1839_ = lean_mk_io_user_error(v_a_1835_);
if (v_isShared_1838_ == 0)
{
lean_ctor_set_tag(v___x_1837_, 1);
lean_ctor_set(v___x_1837_, 0, v___x_1839_);
v___x_1841_ = v___x_1837_;
goto v_reusejp_1840_;
}
else
{
lean_object* v_reuseFailAlloc_1842_; 
v_reuseFailAlloc_1842_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1842_, 0, v___x_1839_);
v___x_1841_ = v_reuseFailAlloc_1842_;
goto v_reusejp_1840_;
}
v_reusejp_1840_:
{
return v___x_1841_;
}
}
}
else
{
lean_object* v_a_1844_; lean_object* v___x_1846_; uint8_t v_isShared_1847_; uint8_t v_isSharedCheck_1851_; 
v_a_1844_ = lean_ctor_get(v_e_1833_, 0);
v_isSharedCheck_1851_ = !lean_is_exclusive(v_e_1833_);
if (v_isSharedCheck_1851_ == 0)
{
v___x_1846_ = v_e_1833_;
v_isShared_1847_ = v_isSharedCheck_1851_;
goto v_resetjp_1845_;
}
else
{
lean_inc(v_a_1844_);
lean_dec(v_e_1833_);
v___x_1846_ = lean_box(0);
v_isShared_1847_ = v_isSharedCheck_1851_;
goto v_resetjp_1845_;
}
v_resetjp_1845_:
{
lean_object* v___x_1849_; 
if (v_isShared_1847_ == 0)
{
lean_ctor_set_tag(v___x_1846_, 0);
v___x_1849_ = v___x_1846_;
goto v_reusejp_1848_;
}
else
{
lean_object* v_reuseFailAlloc_1850_; 
v_reuseFailAlloc_1850_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1850_, 0, v_a_1844_);
v___x_1849_ = v_reuseFailAlloc_1850_;
goto v_reusejp_1848_;
}
v_reusejp_1848_:
{
return v___x_1849_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___redArg___boxed(lean_object* v_e_1852_, lean_object* v_a_1853_){
_start:
{
lean_object* v_res_1854_; 
v_res_1854_ = l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___redArg(v_e_1852_);
return v_res_1854_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2(lean_object* v_00_u03b1_1855_, lean_object* v_e_1856_){
_start:
{
lean_object* v___x_1858_; 
v___x_1858_ = l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___redArg(v_e_1856_);
return v___x_1858_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___boxed(lean_object* v_00_u03b1_1859_, lean_object* v_e_1860_, lean_object* v_a_1861_){
_start:
{
lean_object* v_res_1862_; 
v_res_1862_ = l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2(v_00_u03b1_1859_, v_e_1860_);
return v_res_1862_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0___redArg(lean_object* v_t_1863_, lean_object* v_k_1864_, lean_object* v_fallback_1865_){
_start:
{
if (!lean_is_scalar(v_t_1863_))
{
lean_object* v_k_1866_; lean_object* v_v_1867_; lean_object* v_l_1868_; lean_object* v_r_1869_; uint8_t v___x_1870_; 
v_k_1866_ = lean_ctor_get(v_t_1863_, 1);
v_v_1867_ = lean_ctor_get(v_t_1863_, 2);
v_l_1868_ = lean_ctor_get(v_t_1863_, 3);
v_r_1869_ = lean_ctor_get(v_t_1863_, 4);
v___x_1870_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1864_, v_k_1866_);
switch(v___x_1870_)
{
case 0:
{
v_t_1863_ = v_l_1868_;
goto _start;
}
case 1:
{
lean_inc(v_v_1867_);
return v_v_1867_;
}
case 2:
{
v_t_1863_ = v_r_1869_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_inc(v_fallback_1865_);
return v_fallback_1865_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0___redArg___boxed(lean_object* v_t_1873_, lean_object* v_k_1874_, lean_object* v_fallback_1875_){
_start:
{
lean_object* v_res_1876_; 
v_res_1876_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0___redArg(v_t_1873_, v_k_1874_, v_fallback_1875_);
lean_dec(v_fallback_1875_);
lean_dec(v_k_1874_);
lean_dec(v_t_1873_);
return v_res_1876_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__1(lean_object* v_cached_1877_, lean_object* v_as_1878_, size_t v_i_1879_, size_t v_stop_1880_, lean_object* v_b_1881_){
_start:
{
uint8_t v___x_1882_; 
v___x_1882_ = lean_usize_dec_eq(v_i_1879_, v_stop_1880_);
if (v___x_1882_ == 0)
{
lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; size_t v___x_1887_; size_t v___x_1888_; 
v___x_1883_ = lean_array_uget_borrowed(v_as_1878_, v_i_1879_);
v___x_1884_ = ((lean_object*)(l_Lean_instInhabitedCollectedAxioms_default___closed__0));
v___x_1885_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0___redArg(v_cached_1877_, v___x_1883_, v___x_1884_);
v___x_1886_ = l_Array_append___redArg(v_b_1881_, v___x_1885_);
lean_dec(v___x_1885_);
v___x_1887_ = ((size_t)1ULL);
v___x_1888_ = lean_usize_add(v_i_1879_, v___x_1887_);
v_i_1879_ = v___x_1888_;
v_b_1881_ = v___x_1886_;
goto _start;
}
else
{
return v_b_1881_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__1___boxed(lean_object* v_cached_1890_, lean_object* v_as_1891_, lean_object* v_i_1892_, lean_object* v_stop_1893_, lean_object* v_b_1894_){
_start:
{
size_t v_i_boxed_1895_; size_t v_stop_boxed_1896_; lean_object* v_res_1897_; 
v_i_boxed_1895_ = lean_unbox_usize(v_i_1892_);
lean_dec(v_i_1892_);
v_stop_boxed_1896_ = lean_unbox_usize(v_stop_1893_);
lean_dec(v_stop_1893_);
v_res_1897_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__1(v_cached_1890_, v_as_1891_, v_i_boxed_1895_, v_stop_boxed_1896_, v_b_1894_);
lean_dec_ref(v_as_1891_);
lean_dec(v_cached_1890_);
return v_res_1897_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__3(lean_object* v_as_1898_, size_t v_sz_1899_, size_t v_i_1900_, lean_object* v_b_1901_){
_start:
{
uint8_t v___x_1903_; 
v___x_1903_ = lean_usize_dec_lt(v_i_1900_, v_sz_1899_);
if (v___x_1903_ == 0)
{
lean_object* v___x_1904_; 
v___x_1904_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1904_, 0, v_b_1901_);
return v___x_1904_;
}
else
{
lean_object* v_snd_1905_; lean_object* v_fst_1906_; lean_object* v___x_1908_; uint8_t v_isShared_1909_; uint8_t v_isSharedCheck_1939_; 
v_snd_1905_ = lean_ctor_get(v_b_1901_, 1);
v_fst_1906_ = lean_ctor_get(v_b_1901_, 0);
v_isSharedCheck_1939_ = !lean_is_exclusive(v_b_1901_);
if (v_isSharedCheck_1939_ == 0)
{
v___x_1908_ = v_b_1901_;
v_isShared_1909_ = v_isSharedCheck_1939_;
goto v_resetjp_1907_;
}
else
{
lean_inc(v_snd_1905_);
lean_inc(v_fst_1906_);
lean_dec(v_b_1901_);
v___x_1908_ = lean_box(0);
v_isShared_1909_ = v_isSharedCheck_1939_;
goto v_resetjp_1907_;
}
v_resetjp_1907_:
{
lean_object* v_array_1910_; lean_object* v_start_1911_; lean_object* v_stop_1912_; uint8_t v___x_1913_; 
v_array_1910_ = lean_ctor_get(v_snd_1905_, 0);
v_start_1911_ = lean_ctor_get(v_snd_1905_, 1);
v_stop_1912_ = lean_ctor_get(v_snd_1905_, 2);
v___x_1913_ = lean_nat_dec_lt(v_start_1911_, v_stop_1912_);
if (v___x_1913_ == 0)
{
lean_object* v___x_1915_; 
if (v_isShared_1909_ == 0)
{
v___x_1915_ = v___x_1908_;
goto v_reusejp_1914_;
}
else
{
lean_object* v_reuseFailAlloc_1917_; 
v_reuseFailAlloc_1917_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1917_, 0, v_fst_1906_);
lean_ctor_set(v_reuseFailAlloc_1917_, 1, v_snd_1905_);
v___x_1915_ = v_reuseFailAlloc_1917_;
goto v_reusejp_1914_;
}
v_reusejp_1914_:
{
lean_object* v___x_1916_; 
v___x_1916_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1916_, 0, v___x_1915_);
return v___x_1916_;
}
}
else
{
lean_object* v___x_1919_; uint8_t v_isShared_1920_; uint8_t v_isSharedCheck_1935_; 
lean_inc(v_stop_1912_);
lean_inc(v_start_1911_);
lean_inc_ref(v_array_1910_);
v_isSharedCheck_1935_ = !lean_is_exclusive(v_snd_1905_);
if (v_isSharedCheck_1935_ == 0)
{
lean_object* v_unused_1936_; lean_object* v_unused_1937_; lean_object* v_unused_1938_; 
v_unused_1936_ = lean_ctor_get(v_snd_1905_, 2);
lean_dec(v_unused_1936_);
v_unused_1937_ = lean_ctor_get(v_snd_1905_, 1);
lean_dec(v_unused_1937_);
v_unused_1938_ = lean_ctor_get(v_snd_1905_, 0);
lean_dec(v_unused_1938_);
v___x_1919_ = v_snd_1905_;
v_isShared_1920_ = v_isSharedCheck_1935_;
goto v_resetjp_1918_;
}
else
{
lean_dec(v_snd_1905_);
v___x_1919_ = lean_box(0);
v_isShared_1920_ = v_isSharedCheck_1935_;
goto v_resetjp_1918_;
}
v_resetjp_1918_:
{
lean_object* v_a_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1926_; 
v_a_1921_ = lean_array_uget_borrowed(v_as_1898_, v_i_1900_);
v___x_1922_ = lean_array_fget(v_array_1910_, v_start_1911_);
v___x_1923_ = lean_unsigned_to_nat(1u);
v___x_1924_ = lean_nat_add(v_start_1911_, v___x_1923_);
lean_dec(v_start_1911_);
if (v_isShared_1920_ == 0)
{
lean_ctor_set(v___x_1919_, 1, v___x_1924_);
v___x_1926_ = v___x_1919_;
goto v_reusejp_1925_;
}
else
{
lean_object* v_reuseFailAlloc_1934_; 
v_reuseFailAlloc_1934_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1934_, 0, v_array_1910_);
lean_ctor_set(v_reuseFailAlloc_1934_, 1, v___x_1924_);
lean_ctor_set(v_reuseFailAlloc_1934_, 2, v_stop_1912_);
v___x_1926_ = v_reuseFailAlloc_1934_;
goto v_reusejp_1925_;
}
v_reusejp_1925_:
{
lean_object* v___x_1927_; lean_object* v___x_1929_; 
lean_inc(v_a_1921_);
v___x_1927_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_a_1921_, v___x_1922_, v_fst_1906_);
if (v_isShared_1909_ == 0)
{
lean_ctor_set(v___x_1908_, 1, v___x_1926_);
lean_ctor_set(v___x_1908_, 0, v___x_1927_);
v___x_1929_ = v___x_1908_;
goto v_reusejp_1928_;
}
else
{
lean_object* v_reuseFailAlloc_1933_; 
v_reuseFailAlloc_1933_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1933_, 0, v___x_1927_);
lean_ctor_set(v_reuseFailAlloc_1933_, 1, v___x_1926_);
v___x_1929_ = v_reuseFailAlloc_1933_;
goto v_reusejp_1928_;
}
v_reusejp_1928_:
{
size_t v___x_1930_; size_t v___x_1931_; 
v___x_1930_ = ((size_t)1ULL);
v___x_1931_ = lean_usize_add(v_i_1900_, v___x_1930_);
v_i_1900_ = v___x_1931_;
v_b_1901_ = v___x_1929_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__3___boxed(lean_object* v_as_1940_, lean_object* v_sz_1941_, lean_object* v_i_1942_, lean_object* v_b_1943_, lean_object* v___y_1944_){
_start:
{
size_t v_sz_boxed_1945_; size_t v_i_boxed_1946_; lean_object* v_res_1947_; 
v_sz_boxed_1945_ = lean_unbox_usize(v_sz_1941_);
lean_dec(v_sz_1941_);
v_i_boxed_1946_ = lean_unbox_usize(v_i_1942_);
lean_dec(v_i_1942_);
v_res_1947_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__3(v_as_1940_, v_sz_boxed_1945_, v_i_boxed_1946_, v_b_1943_);
lean_dec_ref(v_as_1940_);
return v_res_1947_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6___redArg(lean_object* v_xs_1948_, lean_object* v_ys_1949_, lean_object* v_x_1950_){
_start:
{
lean_object* v_zero_1951_; uint8_t v_isZero_1952_; 
v_zero_1951_ = lean_unsigned_to_nat(0u);
v_isZero_1952_ = lean_nat_dec_eq(v_x_1950_, v_zero_1951_);
if (v_isZero_1952_ == 1)
{
lean_dec(v_x_1950_);
return v_isZero_1952_;
}
else
{
lean_object* v_one_1953_; lean_object* v_n_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; uint8_t v___x_1957_; 
v_one_1953_ = lean_unsigned_to_nat(1u);
v_n_1954_ = lean_nat_sub(v_x_1950_, v_one_1953_);
lean_dec(v_x_1950_);
v___x_1955_ = lean_array_fget_borrowed(v_xs_1948_, v_n_1954_);
v___x_1956_ = lean_array_fget_borrowed(v_ys_1949_, v_n_1954_);
v___x_1957_ = l_Lean_instBEqImport_beq(v___x_1955_, v___x_1956_);
if (v___x_1957_ == 0)
{
lean_dec(v_n_1954_);
return v___x_1957_;
}
else
{
v_x_1950_ = v_n_1954_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6___redArg___boxed(lean_object* v_xs_1959_, lean_object* v_ys_1960_, lean_object* v_x_1961_){
_start:
{
uint8_t v_res_1962_; lean_object* v_r_1963_; 
v_res_1962_ = l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6___redArg(v_xs_1959_, v_ys_1960_, v_x_1961_);
lean_dec_ref(v_ys_1960_);
lean_dec_ref(v_xs_1959_);
v_r_1963_ = lean_box(v_res_1962_);
return v_r_1963_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__5(lean_object* v___y_1964_, lean_object* v_as_1965_, size_t v_i_1966_, size_t v_stop_1967_, lean_object* v_b_1968_){
_start:
{
lean_object* v___y_1970_; uint8_t v___x_1974_; 
v___x_1974_ = lean_usize_dec_eq(v_i_1966_, v_stop_1967_);
if (v___x_1974_ == 0)
{
lean_object* v___x_1975_; uint8_t v___x_1976_; 
v___x_1975_ = lean_array_uget_borrowed(v_as_1965_, v_i_1966_);
v___x_1976_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v___x_1975_, v___y_1964_);
if (v___x_1976_ == 0)
{
lean_object* v___x_1977_; 
lean_inc(v___x_1975_);
v___x_1977_ = lean_array_push(v_b_1968_, v___x_1975_);
v___y_1970_ = v___x_1977_;
goto v___jp_1969_;
}
else
{
v___y_1970_ = v_b_1968_;
goto v___jp_1969_;
}
}
else
{
return v_b_1968_;
}
v___jp_1969_:
{
size_t v___x_1971_; size_t v___x_1972_; 
v___x_1971_ = ((size_t)1ULL);
v___x_1972_ = lean_usize_add(v_i_1966_, v___x_1971_);
v_i_1966_ = v___x_1972_;
v_b_1968_ = v___y_1970_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__5___boxed(lean_object* v___y_1978_, lean_object* v_as_1979_, lean_object* v_i_1980_, lean_object* v_stop_1981_, lean_object* v_b_1982_){
_start:
{
size_t v_i_boxed_1983_; size_t v_stop_boxed_1984_; lean_object* v_res_1985_; 
v_i_boxed_1983_ = lean_unbox_usize(v_i_1980_);
lean_dec(v_i_1980_);
v_stop_boxed_1984_ = lean_unbox_usize(v_stop_1981_);
lean_dec(v_stop_1981_);
v_res_1985_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__5(v___y_1978_, v_as_1979_, v_i_boxed_1983_, v_stop_boxed_1984_, v_b_1982_);
lean_dec_ref(v_as_1979_);
lean_dec(v___y_1978_);
return v_res_1985_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4_spec__4(size_t v_sz_1986_, size_t v_i_1987_, lean_object* v_bs_1988_){
_start:
{
uint8_t v___x_1989_; 
v___x_1989_ = lean_usize_dec_lt(v_i_1987_, v_sz_1986_);
if (v___x_1989_ == 0)
{
lean_object* v___x_1990_; 
v___x_1990_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1990_, 0, v_bs_1988_);
return v___x_1990_;
}
else
{
lean_object* v_v_1991_; lean_object* v___x_1992_; 
v_v_1991_ = lean_array_uget_borrowed(v_bs_1988_, v_i_1987_);
lean_inc(v_v_1991_);
v___x_1992_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4(v_v_1991_);
if (lean_ptr_tag(v___x_1992_) == 0)
{
lean_object* v_a_1993_; lean_object* v___x_1995_; uint8_t v_isShared_1996_; uint8_t v_isSharedCheck_2000_; 
lean_dec_ref(v_bs_1988_);
v_a_1993_ = lean_ctor_get(v___x_1992_, 0);
v_isSharedCheck_2000_ = !lean_is_exclusive(v___x_1992_);
if (v_isSharedCheck_2000_ == 0)
{
v___x_1995_ = v___x_1992_;
v_isShared_1996_ = v_isSharedCheck_2000_;
goto v_resetjp_1994_;
}
else
{
lean_inc(v_a_1993_);
lean_dec(v___x_1992_);
v___x_1995_ = lean_box(0);
v_isShared_1996_ = v_isSharedCheck_2000_;
goto v_resetjp_1994_;
}
v_resetjp_1994_:
{
lean_object* v___x_1998_; 
if (v_isShared_1996_ == 0)
{
v___x_1998_ = v___x_1995_;
goto v_reusejp_1997_;
}
else
{
lean_object* v_reuseFailAlloc_1999_; 
v_reuseFailAlloc_1999_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1999_, 0, v_a_1993_);
v___x_1998_ = v_reuseFailAlloc_1999_;
goto v_reusejp_1997_;
}
v_reusejp_1997_:
{
return v___x_1998_;
}
}
}
else
{
lean_object* v_a_2001_; lean_object* v___x_2002_; lean_object* v_bs_x27_2003_; size_t v___x_2004_; size_t v___x_2005_; lean_object* v___x_2006_; 
v_a_2001_ = lean_ctor_get(v___x_1992_, 0);
lean_inc(v_a_2001_);
lean_dec_ref_known(v___x_1992_, 1);
v___x_2002_ = lean_unsigned_to_nat(0u);
v_bs_x27_2003_ = lean_array_uset(v_bs_1988_, v_i_1987_, v___x_2002_);
v___x_2004_ = ((size_t)1ULL);
v___x_2005_ = lean_usize_add(v_i_1987_, v___x_2004_);
v___x_2006_ = lean_array_uset(v_bs_x27_2003_, v_i_1987_, v_a_2001_);
v_i_1987_ = v___x_2005_;
v_bs_1988_ = v___x_2006_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4_spec__4___boxed(lean_object* v_sz_2008_, lean_object* v_i_2009_, lean_object* v_bs_2010_){
_start:
{
size_t v_sz_boxed_2011_; size_t v_i_boxed_2012_; lean_object* v_res_2013_; 
v_sz_boxed_2011_ = lean_unbox_usize(v_sz_2008_);
lean_dec(v_sz_2008_);
v_i_boxed_2012_ = lean_unbox_usize(v_i_2009_);
lean_dec(v_i_2009_);
v_res_2013_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4_spec__4(v_sz_boxed_2011_, v_i_boxed_2012_, v_bs_2010_);
return v_res_2013_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4(lean_object* v_x_2014_){
_start:
{
if (lean_obj_tag(v_x_2014_) == 4)
{
lean_object* v_elems_2015_; size_t v_sz_2016_; size_t v___x_2017_; lean_object* v___x_2018_; 
v_elems_2015_ = lean_ctor_get(v_x_2014_, 0);
lean_inc_ref(v_elems_2015_);
lean_dec_ref_known(v_x_2014_, 1);
v_sz_2016_ = lean_array_size(v_elems_2015_);
v___x_2017_ = ((size_t)0ULL);
v___x_2018_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4_spec__4(v_sz_2016_, v___x_2017_, v_elems_2015_);
return v___x_2018_;
}
else
{
lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; 
v___x_2019_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__0));
v___x_2020_ = lean_unsigned_to_nat(80u);
v___x_2021_ = l_Lean_Json_pretty(v_x_2014_, v___x_2020_);
v___x_2022_ = lean_string_append(v___x_2019_, v___x_2021_);
lean_dec_ref(v___x_2021_);
v___x_2023_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__1));
v___x_2024_ = lean_string_append(v___x_2022_, v___x_2023_);
v___x_2025_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2025_, 0, v___x_2024_);
return v___x_2025_;
}
}
}
static lean_object* _init_l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__7(void){
_start:
{
lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; 
v___x_2036_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__4));
v___x_2037_ = lean_unsigned_to_nat(4u);
v___x_2038_ = lean_mk_empty_array_with_capacity(v___x_2037_);
v___x_2039_ = lean_array_push(v___x_2038_, v___x_2036_);
return v___x_2039_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported(lean_object* v_env_2048_, lean_object* v_fileName_2049_, uint8_t v_inServer_2050_, lean_object* v_consts_2051_){
_start:
{
lean_object* v_cached_2054_; lean_object* v___y_2065_; lean_object* v___y_2066_; lean_object* v___x_2070_; lean_object* v_imports_2071_; lean_object* v___x_2072_; lean_object* v___y_2074_; lean_object* v___y_2075_; lean_object* v___y_2076_; lean_object* v___y_2077_; lean_object* v___y_2078_; lean_object* v___x_2123_; uint8_t v___y_2125_; lean_object* v___y_2126_; lean_object* v___y_2127_; uint8_t v___y_2204_; lean_object* v___y_2205_; lean_object* v_fst_2216_; lean_object* v_snd_2217_; lean_object* v___x_2218_; lean_object* v___x_2219_; uint8_t v___x_2220_; 
v___x_2070_ = l_Lean_Environment_header(v_env_2048_);
v_imports_2071_ = lean_ctor_get(v___x_2070_, 1);
lean_inc_ref(v_imports_2071_);
lean_dec_ref(v___x_2070_);
v___x_2072_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolvedRef;
v___x_2123_ = lean_st_ref_get(v___x_2072_);
v_fst_2216_ = lean_ctor_get(v___x_2123_, 0);
lean_inc(v_fst_2216_);
v_snd_2217_ = lean_ctor_get(v___x_2123_, 1);
lean_inc(v_snd_2217_);
lean_dec(v___x_2123_);
v___x_2218_ = lean_array_get_size(v_fst_2216_);
v___x_2219_ = lean_array_get_size(v_imports_2071_);
v___x_2220_ = lean_nat_dec_eq(v___x_2218_, v___x_2219_);
if (v___x_2220_ == 0)
{
lean_dec(v_snd_2217_);
lean_dec(v_fst_2216_);
goto v___jp_2213_;
}
else
{
uint8_t v___x_2221_; 
v___x_2221_ = l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6___redArg(v_fst_2216_, v_imports_2071_, v___x_2218_);
lean_dec(v_fst_2216_);
if (v___x_2221_ == 0)
{
lean_dec(v_snd_2217_);
goto v___jp_2213_;
}
else
{
v___y_2204_ = v___x_2220_;
v___y_2205_ = v_snd_2217_;
goto v___jp_2203_;
}
}
v___jp_2053_:
{
lean_object* v___x_2055_; lean_object* v___x_2056_; lean_object* v___x_2057_; uint8_t v___x_2058_; 
v___x_2055_ = lean_unsigned_to_nat(0u);
v___x_2056_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__0));
v___x_2057_ = lean_array_get_size(v_consts_2051_);
v___x_2058_ = lean_nat_dec_lt(v___x_2055_, v___x_2057_);
if (v___x_2058_ == 0)
{
lean_object* v___x_2059_; 
lean_dec(v_cached_2054_);
v___x_2059_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2059_, 0, v___x_2056_);
return v___x_2059_;
}
else
{
size_t v___x_2060_; size_t v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; 
v___x_2060_ = ((size_t)0ULL);
v___x_2061_ = lean_usize_of_nat(v___x_2057_);
v___x_2062_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__1(v_cached_2054_, v_consts_2051_, v___x_2060_, v___x_2061_, v___x_2056_);
lean_dec(v_cached_2054_);
v___x_2063_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2063_, 0, v___x_2062_);
return v___x_2063_;
}
}
v___jp_2064_:
{
lean_object* v___x_2067_; lean_object* v___x_2068_; lean_object* v___x_2069_; 
lean_inc_ref(v___y_2065_);
v___x_2067_ = lean_string_append(v___y_2065_, v___y_2066_);
v___x_2068_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_2068_, 0, v___x_2067_);
v___x_2069_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2069_, 0, v___x_2068_);
return v___x_2069_;
}
v___jp_2073_:
{
lean_object* v___x_2079_; 
v___x_2079_ = l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___redArg(v___y_2078_);
if (lean_ptr_tag(v___x_2079_) == 0)
{
lean_object* v_a_2080_; lean_object* v___x_2082_; uint8_t v_isShared_2083_; uint8_t v_isSharedCheck_2114_; 
v_a_2080_ = lean_ctor_get(v___x_2079_, 0);
v_isSharedCheck_2114_ = !lean_is_exclusive(v___x_2079_);
if (v_isSharedCheck_2114_ == 0)
{
v___x_2082_ = v___x_2079_;
v_isShared_2083_ = v_isSharedCheck_2114_;
goto v_resetjp_2081_;
}
else
{
lean_inc(v_a_2080_);
lean_dec(v___x_2079_);
v___x_2082_ = lean_box(0);
v_isShared_2083_ = v_isSharedCheck_2114_;
goto v_resetjp_2081_;
}
v_resetjp_2081_:
{
lean_object* v___x_2084_; uint8_t v___x_2085_; 
v___x_2084_ = lean_array_get_size(v_a_2080_);
v___x_2085_ = lean_nat_dec_eq(v___x_2084_, v___y_2075_);
lean_dec(v___y_2075_);
if (v___x_2085_ == 0)
{
lean_object* v___x_2086_; lean_object* v___x_2088_; 
lean_dec(v_a_2080_);
lean_dec(v___y_2077_);
lean_dec(v___y_2076_);
lean_dec_ref(v___y_2074_);
lean_dec_ref(v_imports_2071_);
v___x_2086_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__2));
if (v_isShared_2083_ == 0)
{
lean_ctor_set_tag(v___x_2082_, 1);
lean_ctor_set(v___x_2082_, 0, v___x_2086_);
v___x_2088_ = v___x_2082_;
goto v_reusejp_2087_;
}
else
{
lean_object* v_reuseFailAlloc_2089_; 
v_reuseFailAlloc_2089_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2089_, 0, v___x_2086_);
v___x_2088_ = v_reuseFailAlloc_2089_;
goto v_reusejp_2087_;
}
v_reusejp_2087_:
{
return v___x_2088_;
}
}
else
{
lean_object* v___x_2090_; lean_object* v___x_2091_; size_t v_sz_2092_; size_t v___x_2093_; lean_object* v___x_2094_; 
lean_del_object(v___x_2082_);
v___x_2090_ = l_Array_toSubarray___redArg(v_a_2080_, v___y_2077_, v___x_2084_);
v___x_2091_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2091_, 0, v___y_2076_);
lean_ctor_set(v___x_2091_, 1, v___x_2090_);
v_sz_2092_ = lean_array_size(v___y_2074_);
v___x_2093_ = ((size_t)0ULL);
v___x_2094_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__3(v___y_2074_, v_sz_2092_, v___x_2093_, v___x_2091_);
lean_dec_ref(v___y_2074_);
if (lean_ptr_tag(v___x_2094_) == 0)
{
lean_object* v_a_2095_; lean_object* v_fst_2096_; lean_object* v___x_2098_; uint8_t v_isShared_2099_; uint8_t v_isSharedCheck_2104_; 
v_a_2095_ = lean_ctor_get(v___x_2094_, 0);
lean_inc(v_a_2095_);
lean_dec_ref_known(v___x_2094_, 1);
v_fst_2096_ = lean_ctor_get(v_a_2095_, 0);
v_isSharedCheck_2104_ = !lean_is_exclusive(v_a_2095_);
if (v_isSharedCheck_2104_ == 0)
{
lean_object* v_unused_2105_; 
v_unused_2105_ = lean_ctor_get(v_a_2095_, 1);
lean_dec(v_unused_2105_);
v___x_2098_ = v_a_2095_;
v_isShared_2099_ = v_isSharedCheck_2104_;
goto v_resetjp_2097_;
}
else
{
lean_inc(v_fst_2096_);
lean_dec(v_a_2095_);
v___x_2098_ = lean_box(0);
v_isShared_2099_ = v_isSharedCheck_2104_;
goto v_resetjp_2097_;
}
v_resetjp_2097_:
{
lean_object* v___x_2101_; 
lean_inc(v_fst_2096_);
if (v_isShared_2099_ == 0)
{
lean_ctor_set(v___x_2098_, 1, v_fst_2096_);
lean_ctor_set(v___x_2098_, 0, v_imports_2071_);
v___x_2101_ = v___x_2098_;
goto v_reusejp_2100_;
}
else
{
lean_object* v_reuseFailAlloc_2103_; 
v_reuseFailAlloc_2103_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2103_, 0, v_imports_2071_);
lean_ctor_set(v_reuseFailAlloc_2103_, 1, v_fst_2096_);
v___x_2101_ = v_reuseFailAlloc_2103_;
goto v_reusejp_2100_;
}
v_reusejp_2100_:
{
lean_object* v___x_2102_; 
v___x_2102_ = lean_st_ref_swap(v___x_2072_, v___x_2101_);
lean_dec(v___x_2102_);
v_cached_2054_ = v_fst_2096_;
goto v___jp_2053_;
}
}
}
else
{
lean_object* v_a_2106_; lean_object* v___x_2108_; uint8_t v_isShared_2109_; uint8_t v_isSharedCheck_2113_; 
lean_dec_ref(v_imports_2071_);
v_a_2106_ = lean_ctor_get(v___x_2094_, 0);
v_isSharedCheck_2113_ = !lean_is_exclusive(v___x_2094_);
if (v_isSharedCheck_2113_ == 0)
{
v___x_2108_ = v___x_2094_;
v_isShared_2109_ = v_isSharedCheck_2113_;
goto v_resetjp_2107_;
}
else
{
lean_inc(v_a_2106_);
lean_dec(v___x_2094_);
v___x_2108_ = lean_box(0);
v_isShared_2109_ = v_isSharedCheck_2113_;
goto v_resetjp_2107_;
}
v_resetjp_2107_:
{
lean_object* v___x_2111_; 
if (v_isShared_2109_ == 0)
{
v___x_2111_ = v___x_2108_;
goto v_reusejp_2110_;
}
else
{
lean_object* v_reuseFailAlloc_2112_; 
v_reuseFailAlloc_2112_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2112_, 0, v_a_2106_);
v___x_2111_ = v_reuseFailAlloc_2112_;
goto v_reusejp_2110_;
}
v_reusejp_2110_:
{
return v___x_2111_;
}
}
}
}
}
}
else
{
lean_object* v_a_2115_; lean_object* v___x_2117_; uint8_t v_isShared_2118_; uint8_t v_isSharedCheck_2122_; 
lean_dec(v___y_2077_);
lean_dec(v___y_2076_);
lean_dec(v___y_2075_);
lean_dec_ref(v___y_2074_);
lean_dec_ref(v_imports_2071_);
v_a_2115_ = lean_ctor_get(v___x_2079_, 0);
v_isSharedCheck_2122_ = !lean_is_exclusive(v___x_2079_);
if (v_isSharedCheck_2122_ == 0)
{
v___x_2117_ = v___x_2079_;
v_isShared_2118_ = v_isSharedCheck_2122_;
goto v_resetjp_2116_;
}
else
{
lean_inc(v_a_2115_);
lean_dec(v___x_2079_);
v___x_2117_ = lean_box(0);
v_isShared_2118_ = v_isSharedCheck_2122_;
goto v_resetjp_2116_;
}
v_resetjp_2116_:
{
lean_object* v___x_2120_; 
if (v_isShared_2118_ == 0)
{
v___x_2120_ = v___x_2117_;
goto v_reusejp_2119_;
}
else
{
lean_object* v_reuseFailAlloc_2121_; 
v_reuseFailAlloc_2121_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2121_, 0, v_a_2115_);
v___x_2120_ = v_reuseFailAlloc_2121_;
goto v_reusejp_2119_;
}
v_reusejp_2119_:
{
return v___x_2120_;
}
}
}
}
v___jp_2124_:
{
lean_object* v___x_2128_; lean_object* v___x_2129_; uint8_t v___x_2130_; 
v___x_2128_ = lean_array_get_size(v___y_2127_);
v___x_2129_ = lean_unsigned_to_nat(0u);
v___x_2130_ = lean_nat_dec_eq(v___x_2128_, v___x_2129_);
if (v___x_2130_ == 0)
{
lean_object* v___x_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; 
v___x_2131_ = l_Lean_searchPathRef;
v___x_2132_ = lean_st_ref_get(v___x_2131_);
v___x_2133_ = lean_array_mk(v___x_2132_);
lean_inc_ref(v___y_2127_);
lean_inc_ref(v_imports_2071_);
v___x_2134_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2134_, 0, v_imports_2071_);
lean_ctor_set(v___x_2134_, 1, v___x_2133_);
lean_ctor_set(v___x_2134_, 2, v___y_2127_);
v___x_2135_ = l_Lean_determineLakePath();
if (lean_ptr_tag(v___x_2135_) == 0)
{
lean_object* v_a_2136_; lean_object* v___x_2137_; lean_object* v___x_2138_; lean_object* v___x_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; 
v_a_2136_ = lean_ctor_get(v___x_2135_, 0);
lean_inc(v_a_2136_);
lean_dec_ref_known(v___x_2135_, 1);
v___x_2137_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__3));
v___x_2138_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__5));
v___x_2139_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__6));
v___x_2140_ = lean_obj_once(&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__7, &l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__7_once, _init_l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__7);
v___x_2141_ = lean_array_push(v___x_2140_, v_fileName_2049_);
v___x_2142_ = lean_array_push(v___x_2141_, v___x_2138_);
v___x_2143_ = lean_array_push(v___x_2142_, v___x_2139_);
v___x_2144_ = lean_box(0);
v___x_2145_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__8));
v___x_2146_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_2146_, 0, v___x_2137_);
lean_ctor_set(v___x_2146_, 1, v_a_2136_);
lean_ctor_set(v___x_2146_, 2, v___x_2143_);
lean_ctor_set(v___x_2146_, 3, v___x_2144_);
lean_ctor_set(v___x_2146_, 4, v___x_2145_);
lean_ctor_set_uint8(v___x_2146_, sizeof(void*)*5, v___y_2125_);
lean_ctor_set_uint8(v___x_2146_, sizeof(void*)*5 + 1, v___x_2130_);
v___x_2147_ = l_Lean_CollectAxioms_instToJsonRequest_toJson(v___x_2134_);
v___x_2148_ = l_Lean_Json_compress(v___x_2147_);
v___x_2149_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__9));
v___x_2150_ = lean_string_append(v___x_2148_, v___x_2149_);
v___x_2151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2151_, 0, v___x_2150_);
v___x_2152_ = l_IO_Process_output(v___x_2146_, v___x_2151_);
if (lean_ptr_tag(v___x_2152_) == 0)
{
lean_object* v_a_2153_; lean_object* v___x_2155_; uint8_t v_isShared_2156_; uint8_t v_isSharedCheck_2186_; 
v_a_2153_ = lean_ctor_get(v___x_2152_, 0);
v_isSharedCheck_2186_ = !lean_is_exclusive(v___x_2152_);
if (v_isSharedCheck_2186_ == 0)
{
v___x_2155_ = v___x_2152_;
v_isShared_2156_ = v_isSharedCheck_2186_;
goto v_resetjp_2154_;
}
else
{
lean_inc(v_a_2153_);
lean_dec(v___x_2152_);
v___x_2155_ = lean_box(0);
v_isShared_2156_ = v_isSharedCheck_2186_;
goto v_resetjp_2154_;
}
v_resetjp_2154_:
{
uint32_t v_exitCode_2157_; lean_object* v_stdout_2158_; lean_object* v_stderr_2159_; uint32_t v___x_2160_; uint8_t v___x_2161_; 
v_exitCode_2157_ = lean_ctor_get_uint32(v_a_2153_, sizeof(void*)*2);
v_stdout_2158_ = lean_ctor_get(v_a_2153_, 0);
lean_inc_ref(v_stdout_2158_);
v_stderr_2159_ = lean_ctor_get(v_a_2153_, 1);
lean_inc_ref(v_stderr_2159_);
lean_dec(v_a_2153_);
v___x_2160_ = 0;
v___x_2161_ = lean_uint32_dec_eq(v_exitCode_2157_, v___x_2160_);
if (v___x_2161_ == 0)
{
uint32_t v___x_2162_; uint8_t v___x_2163_; 
lean_dec_ref(v_stdout_2158_);
lean_dec_ref(v___y_2127_);
lean_dec(v___y_2126_);
lean_dec_ref(v_imports_2071_);
v___x_2162_ = 3;
v___x_2163_ = lean_uint32_dec_eq(v_exitCode_2157_, v___x_2162_);
if (v___x_2163_ == 0)
{
lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v___x_2170_; 
v___x_2164_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__10));
v___x_2165_ = lean_string_append(v___x_2164_, v_stderr_2159_);
lean_dec_ref(v_stderr_2159_);
v___x_2166_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__11));
v___x_2167_ = lean_string_append(v___x_2165_, v___x_2166_);
v___x_2168_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_2168_, 0, v___x_2167_);
if (v_isShared_2156_ == 0)
{
lean_ctor_set_tag(v___x_2155_, 1);
lean_ctor_set(v___x_2155_, 0, v___x_2168_);
v___x_2170_ = v___x_2155_;
goto v_reusejp_2169_;
}
else
{
lean_object* v_reuseFailAlloc_2171_; 
v_reuseFailAlloc_2171_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2171_, 0, v___x_2168_);
v___x_2170_ = v_reuseFailAlloc_2171_;
goto v_reusejp_2169_;
}
v_reusejp_2169_:
{
return v___x_2170_;
}
}
else
{
lean_object* v___x_2172_; 
lean_dec_ref(v_stderr_2159_);
lean_del_object(v___x_2155_);
v___x_2172_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__12));
if (v_inServer_2050_ == 0)
{
lean_object* v___x_2173_; 
v___x_2173_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__13));
v___y_2065_ = v___x_2172_;
v___y_2066_ = v___x_2173_;
goto v___jp_2064_;
}
else
{
lean_object* v___x_2174_; 
v___x_2174_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__14));
v___y_2065_ = v___x_2172_;
v___y_2066_ = v___x_2174_;
goto v___jp_2064_;
}
}
}
else
{
lean_object* v___x_2175_; 
lean_dec_ref(v_stderr_2159_);
lean_del_object(v___x_2155_);
v___x_2175_ = l_Lean_Json_parse(v_stdout_2158_);
if (lean_ptr_tag(v___x_2175_) == 0)
{
lean_object* v_a_2176_; lean_object* v___x_2178_; uint8_t v_isShared_2179_; uint8_t v_isSharedCheck_2183_; 
v_a_2176_ = lean_ctor_get(v___x_2175_, 0);
v_isSharedCheck_2183_ = !lean_is_exclusive(v___x_2175_);
if (v_isSharedCheck_2183_ == 0)
{
v___x_2178_ = v___x_2175_;
v_isShared_2179_ = v_isSharedCheck_2183_;
goto v_resetjp_2177_;
}
else
{
lean_inc(v_a_2176_);
lean_dec(v___x_2175_);
v___x_2178_ = lean_box(0);
v_isShared_2179_ = v_isSharedCheck_2183_;
goto v_resetjp_2177_;
}
v_resetjp_2177_:
{
lean_object* v___x_2181_; 
if (v_isShared_2179_ == 0)
{
v___x_2181_ = v___x_2178_;
goto v_reusejp_2180_;
}
else
{
lean_object* v_reuseFailAlloc_2182_; 
v_reuseFailAlloc_2182_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2182_, 0, v_a_2176_);
v___x_2181_ = v_reuseFailAlloc_2182_;
goto v_reusejp_2180_;
}
v_reusejp_2180_:
{
v___y_2074_ = v___y_2127_;
v___y_2075_ = v___x_2128_;
v___y_2076_ = v___y_2126_;
v___y_2077_ = v___x_2129_;
v___y_2078_ = v___x_2181_;
goto v___jp_2073_;
}
}
}
else
{
lean_object* v_a_2184_; lean_object* v___x_2185_; 
v_a_2184_ = lean_ctor_get(v___x_2175_, 0);
lean_inc(v_a_2184_);
lean_dec_ref_known(v___x_2175_, 1);
v___x_2185_ = l_Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4(v_a_2184_);
v___y_2074_ = v___y_2127_;
v___y_2075_ = v___x_2128_;
v___y_2076_ = v___y_2126_;
v___y_2077_ = v___x_2129_;
v___y_2078_ = v___x_2185_;
goto v___jp_2073_;
}
}
}
}
else
{
lean_object* v_a_2187_; lean_object* v___x_2189_; uint8_t v_isShared_2190_; uint8_t v_isSharedCheck_2194_; 
lean_dec_ref(v___y_2127_);
lean_dec(v___y_2126_);
lean_dec_ref(v_imports_2071_);
v_a_2187_ = lean_ctor_get(v___x_2152_, 0);
v_isSharedCheck_2194_ = !lean_is_exclusive(v___x_2152_);
if (v_isSharedCheck_2194_ == 0)
{
v___x_2189_ = v___x_2152_;
v_isShared_2190_ = v_isSharedCheck_2194_;
goto v_resetjp_2188_;
}
else
{
lean_inc(v_a_2187_);
lean_dec(v___x_2152_);
v___x_2189_ = lean_box(0);
v_isShared_2190_ = v_isSharedCheck_2194_;
goto v_resetjp_2188_;
}
v_resetjp_2188_:
{
lean_object* v___x_2192_; 
if (v_isShared_2190_ == 0)
{
v___x_2192_ = v___x_2189_;
goto v_reusejp_2191_;
}
else
{
lean_object* v_reuseFailAlloc_2193_; 
v_reuseFailAlloc_2193_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2193_, 0, v_a_2187_);
v___x_2192_ = v_reuseFailAlloc_2193_;
goto v_reusejp_2191_;
}
v_reusejp_2191_:
{
return v___x_2192_;
}
}
}
}
else
{
lean_object* v_a_2195_; lean_object* v___x_2197_; uint8_t v_isShared_2198_; uint8_t v_isSharedCheck_2202_; 
lean_dec_ref_known(v___x_2134_, 3);
lean_dec_ref(v___y_2127_);
lean_dec(v___y_2126_);
lean_dec_ref(v_imports_2071_);
lean_dec_ref(v_fileName_2049_);
v_a_2195_ = lean_ctor_get(v___x_2135_, 0);
v_isSharedCheck_2202_ = !lean_is_exclusive(v___x_2135_);
if (v_isSharedCheck_2202_ == 0)
{
v___x_2197_ = v___x_2135_;
v_isShared_2198_ = v_isSharedCheck_2202_;
goto v_resetjp_2196_;
}
else
{
lean_inc(v_a_2195_);
lean_dec(v___x_2135_);
v___x_2197_ = lean_box(0);
v_isShared_2198_ = v_isSharedCheck_2202_;
goto v_resetjp_2196_;
}
v_resetjp_2196_:
{
lean_object* v___x_2200_; 
if (v_isShared_2198_ == 0)
{
v___x_2200_ = v___x_2197_;
goto v_reusejp_2199_;
}
else
{
lean_object* v_reuseFailAlloc_2201_; 
v_reuseFailAlloc_2201_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2201_, 0, v_a_2195_);
v___x_2200_ = v_reuseFailAlloc_2201_;
goto v_reusejp_2199_;
}
v_reusejp_2199_:
{
return v___x_2200_;
}
}
}
}
else
{
lean_dec_ref(v___y_2127_);
lean_dec_ref(v_imports_2071_);
lean_dec_ref(v_fileName_2049_);
v_cached_2054_ = v___y_2126_;
goto v___jp_2053_;
}
}
v___jp_2203_:
{
lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; uint8_t v___x_2209_; 
v___x_2206_ = lean_unsigned_to_nat(0u);
v___x_2207_ = lean_array_get_size(v_consts_2051_);
v___x_2208_ = ((lean_object*)(l_Lean_instInhabitedCollectedAxioms_default___closed__0));
v___x_2209_ = lean_nat_dec_lt(v___x_2206_, v___x_2207_);
if (v___x_2209_ == 0)
{
v___y_2125_ = v___y_2204_;
v___y_2126_ = v___y_2205_;
v___y_2127_ = v___x_2208_;
goto v___jp_2124_;
}
else
{
size_t v___x_2210_; size_t v___x_2211_; lean_object* v___x_2212_; 
v___x_2210_ = ((size_t)0ULL);
v___x_2211_ = lean_usize_of_nat(v___x_2207_);
v___x_2212_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__5(v___y_2205_, v_consts_2051_, v___x_2210_, v___x_2211_, v___x_2208_);
v___y_2125_ = v___y_2204_;
v___y_2126_ = v___y_2205_;
v___y_2127_ = v___x_2212_;
goto v___jp_2124_;
}
}
v___jp_2213_:
{
uint8_t v___x_2214_; lean_object* v___x_2215_; 
v___x_2214_ = 1;
v___x_2215_ = lean_box(1);
v___y_2204_ = v___x_2214_;
v___y_2205_ = v___x_2215_;
goto v___jp_2203_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___boxed(lean_object* v_env_2222_, lean_object* v_fileName_2223_, lean_object* v_inServer_2224_, lean_object* v_consts_2225_, lean_object* v_a_2226_){
_start:
{
uint8_t v_inServer_boxed_2227_; lean_object* v_res_2228_; 
v_inServer_boxed_2227_ = lean_unbox(v_inServer_2224_);
v_res_2228_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported(v_env_2222_, v_fileName_2223_, v_inServer_boxed_2227_, v_consts_2225_);
lean_dec_ref(v_consts_2225_);
lean_dec_ref(v_env_2222_);
return v_res_2228_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0(lean_object* v_00_u03b4_2229_, lean_object* v_t_2230_, lean_object* v_k_2231_, lean_object* v_fallback_2232_){
_start:
{
lean_object* v___x_2233_; 
v___x_2233_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0___redArg(v_t_2230_, v_k_2231_, v_fallback_2232_);
return v___x_2233_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0___boxed(lean_object* v_00_u03b4_2234_, lean_object* v_t_2235_, lean_object* v_k_2236_, lean_object* v_fallback_2237_){
_start:
{
lean_object* v_res_2238_; 
v_res_2238_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0(v_00_u03b4_2234_, v_t_2235_, v_k_2236_, v_fallback_2237_);
lean_dec(v_fallback_2237_);
lean_dec(v_k_2236_);
lean_dec(v_t_2235_);
return v_res_2238_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6(lean_object* v_xs_2239_, lean_object* v_ys_2240_, lean_object* v_hsz_2241_, lean_object* v_x_2242_, lean_object* v_x_2243_){
_start:
{
uint8_t v___x_2244_; 
v___x_2244_ = l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6___redArg(v_xs_2239_, v_ys_2240_, v_x_2242_);
return v___x_2244_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6___boxed(lean_object* v_xs_2245_, lean_object* v_ys_2246_, lean_object* v_hsz_2247_, lean_object* v_x_2248_, lean_object* v_x_2249_){
_start:
{
uint8_t v_res_2250_; lean_object* v_r_2251_; 
v_res_2250_ = l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6(v_xs_2245_, v_ys_2246_, v_hsz_2247_, v_x_2248_, v_x_2249_);
lean_dec_ref(v_ys_2246_);
lean_dec_ref(v_xs_2245_);
v_r_2251_ = lean_box(v_res_2250_);
return v_r_2251_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ctorIdx___impl(uint8_t v_x_2252_){
_start:
{
lean_object* v___x_2253_; lean_object* v___x_2254_; 
v___x_2253_ = lean_box(v_x_2252_);
v___x_2254_ = lean_obj_tag_nat(v___x_2253_);
lean_dec(v___x_2253_);
return v___x_2254_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ctorIdx___impl___boxed(lean_object* v_x_2255_){
_start:
{
uint8_t v_x_4__boxed_2256_; lean_object* v_res_2257_; 
v_x_4__boxed_2256_ = lean_unbox(v_x_2255_);
v_res_2257_ = l_Lean_CollectAxioms_OnUnresolved_ctorIdx___impl(v_x_4__boxed_2256_);
return v_res_2257_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ctorElim___redArg(lean_object* v_k_2258_){
_start:
{
lean_inc(v_k_2258_);
return v_k_2258_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ctorElim___redArg___boxed(lean_object* v_k_2259_){
_start:
{
lean_object* v_res_2260_; 
v_res_2260_ = l_Lean_CollectAxioms_OnUnresolved_ctorElim___redArg(v_k_2259_);
lean_dec(v_k_2259_);
return v_res_2260_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ctorElim(lean_object* v_motive_2261_, lean_object* v_ctorIdx_2262_, uint8_t v_t_2263_, lean_object* v_h_2264_, lean_object* v_k_2265_){
_start:
{
lean_inc(v_k_2265_);
return v_k_2265_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ctorElim___boxed(lean_object* v_motive_2266_, lean_object* v_ctorIdx_2267_, lean_object* v_t_2268_, lean_object* v_h_2269_, lean_object* v_k_2270_){
_start:
{
uint8_t v_t_boxed_2271_; lean_object* v_res_2272_; 
v_t_boxed_2271_ = lean_unbox(v_t_2268_);
v_res_2272_ = l_Lean_CollectAxioms_OnUnresolved_ctorElim(v_motive_2266_, v_ctorIdx_2267_, v_t_boxed_2271_, v_h_2269_, v_k_2270_);
lean_dec(v_k_2270_);
lean_dec(v_ctorIdx_2267_);
return v_res_2272_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_error_elim___redArg(lean_object* v_error_2273_){
_start:
{
lean_inc(v_error_2273_);
return v_error_2273_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_error_elim___redArg___boxed(lean_object* v_error_2274_){
_start:
{
lean_object* v_res_2275_; 
v_res_2275_ = l_Lean_CollectAxioms_OnUnresolved_error_elim___redArg(v_error_2274_);
lean_dec(v_error_2274_);
return v_res_2275_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_error_elim(lean_object* v_motive_2276_, uint8_t v_t_2277_, lean_object* v_h_2278_, lean_object* v_error_2279_){
_start:
{
lean_inc(v_error_2279_);
return v_error_2279_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_error_elim___boxed(lean_object* v_motive_2280_, lean_object* v_t_2281_, lean_object* v_h_2282_, lean_object* v_error_2283_){
_start:
{
uint8_t v_t_boxed_2284_; lean_object* v_res_2285_; 
v_t_boxed_2284_ = lean_unbox(v_t_2281_);
v_res_2285_ = l_Lean_CollectAxioms_OnUnresolved_error_elim(v_motive_2280_, v_t_boxed_2284_, v_h_2282_, v_error_2283_);
lean_dec(v_error_2283_);
return v_res_2285_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_interactive_elim___redArg(lean_object* v_interactive_2286_){
_start:
{
lean_inc(v_interactive_2286_);
return v_interactive_2286_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_interactive_elim___redArg___boxed(lean_object* v_interactive_2287_){
_start:
{
lean_object* v_res_2288_; 
v_res_2288_ = l_Lean_CollectAxioms_OnUnresolved_interactive_elim___redArg(v_interactive_2287_);
lean_dec(v_interactive_2287_);
return v_res_2288_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_interactive_elim(lean_object* v_motive_2289_, uint8_t v_t_2290_, lean_object* v_h_2291_, lean_object* v_interactive_2292_){
_start:
{
lean_inc(v_interactive_2292_);
return v_interactive_2292_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_interactive_elim___boxed(lean_object* v_motive_2293_, lean_object* v_t_2294_, lean_object* v_h_2295_, lean_object* v_interactive_2296_){
_start:
{
uint8_t v_t_boxed_2297_; lean_object* v_res_2298_; 
v_t_boxed_2297_ = lean_unbox(v_t_2294_);
v_res_2298_ = l_Lean_CollectAxioms_OnUnresolved_interactive_elim(v_motive_2293_, v_t_boxed_2297_, v_h_2295_, v_interactive_2296_);
lean_dec(v_interactive_2296_);
return v_res_2298_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ignore_elim___redArg(lean_object* v_ignore_2299_){
_start:
{
lean_inc(v_ignore_2299_);
return v_ignore_2299_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ignore_elim___redArg___boxed(lean_object* v_ignore_2300_){
_start:
{
lean_object* v_res_2301_; 
v_res_2301_ = l_Lean_CollectAxioms_OnUnresolved_ignore_elim___redArg(v_ignore_2300_);
lean_dec(v_ignore_2300_);
return v_res_2301_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ignore_elim(lean_object* v_motive_2302_, uint8_t v_t_2303_, lean_object* v_h_2304_, lean_object* v_ignore_2305_){
_start:
{
lean_inc(v_ignore_2305_);
return v_ignore_2305_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ignore_elim___boxed(lean_object* v_motive_2306_, lean_object* v_t_2307_, lean_object* v_h_2308_, lean_object* v_ignore_2309_){
_start:
{
uint8_t v_t_boxed_2310_; lean_object* v_res_2311_; 
v_t_boxed_2310_ = lean_unbox(v_t_2307_);
v_res_2311_ = l_Lean_CollectAxioms_OnUnresolved_ignore_elim(v_motive_2306_, v_t_boxed_2310_, v_h_2308_, v_ignore_2309_);
lean_dec(v_ignore_2309_);
return v_res_2311_;
}
}
static uint8_t _init_l_Lean_CollectAxioms_instInhabitedOnUnresolved_default(void){
_start:
{
uint8_t v___x_2312_; 
v___x_2312_ = 0;
return v___x_2312_;
}
}
static uint8_t _init_l_Lean_CollectAxioms_instInhabitedOnUnresolved(void){
_start:
{
uint8_t v___x_2313_; 
v___x_2313_ = 0;
return v___x_2313_;
}
}
LEAN_EXPORT uint8_t l_Lean_CollectAxioms_instBEqOnUnresolved_beq(uint8_t v_x_2314_, uint8_t v_y_2315_){
_start:
{
lean_object* v___x_2316_; lean_object* v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; uint8_t v___x_2320_; 
v___x_2316_ = lean_box(v_x_2314_);
v___x_2317_ = lean_obj_tag_nat(v___x_2316_);
lean_dec(v___x_2316_);
v___x_2318_ = lean_box(v_y_2315_);
v___x_2319_ = lean_obj_tag_nat(v___x_2318_);
lean_dec(v___x_2318_);
v___x_2320_ = lean_nat_dec_eq(v___x_2317_, v___x_2319_);
return v___x_2320_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_instBEqOnUnresolved_beq___boxed(lean_object* v_x_2321_, lean_object* v_y_2322_){
_start:
{
uint8_t v_x_24__boxed_2323_; uint8_t v_y_25__boxed_2324_; uint8_t v_res_2325_; lean_object* v_r_2326_; 
v_x_24__boxed_2323_ = lean_unbox(v_x_2321_);
v_y_25__boxed_2324_ = lean_unbox(v_y_2322_);
v_res_2325_ = l_Lean_CollectAxioms_instBEqOnUnresolved_beq(v_x_24__boxed_2323_, v_y_25__boxed_2324_);
v_r_2326_ = lean_box(v_res_2325_);
return v_r_2326_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__0(lean_object* v_it_2329_, lean_object* v_acc_2330_, lean_object* v_recur_2331_){
_start:
{
lean_object* v_array_2332_; lean_object* v_start_2333_; lean_object* v_stop_2334_; lean_object* v___x_2336_; uint8_t v_isShared_2337_; uint8_t v_isSharedCheck_2347_; 
v_array_2332_ = lean_ctor_get(v_it_2329_, 0);
v_start_2333_ = lean_ctor_get(v_it_2329_, 1);
v_stop_2334_ = lean_ctor_get(v_it_2329_, 2);
v_isSharedCheck_2347_ = !lean_is_exclusive(v_it_2329_);
if (v_isSharedCheck_2347_ == 0)
{
v___x_2336_ = v_it_2329_;
v_isShared_2337_ = v_isSharedCheck_2347_;
goto v_resetjp_2335_;
}
else
{
lean_inc(v_stop_2334_);
lean_inc(v_start_2333_);
lean_inc(v_array_2332_);
lean_dec(v_it_2329_);
v___x_2336_ = lean_box(0);
v_isShared_2337_ = v_isSharedCheck_2347_;
goto v_resetjp_2335_;
}
v_resetjp_2335_:
{
uint8_t v___x_2338_; 
v___x_2338_ = lean_nat_dec_lt(v_start_2333_, v_stop_2334_);
if (v___x_2338_ == 0)
{
lean_del_object(v___x_2336_);
lean_dec(v_stop_2334_);
lean_dec(v_start_2333_);
lean_dec_ref(v_array_2332_);
lean_dec_ref(v_recur_2331_);
return v_acc_2330_;
}
else
{
lean_object* v___x_2339_; lean_object* v___x_2340_; lean_object* v___x_2342_; 
v___x_2339_ = lean_unsigned_to_nat(1u);
v___x_2340_ = lean_nat_add(v_start_2333_, v___x_2339_);
lean_inc_ref(v_array_2332_);
if (v_isShared_2337_ == 0)
{
lean_ctor_set(v___x_2336_, 1, v___x_2340_);
v___x_2342_ = v___x_2336_;
goto v_reusejp_2341_;
}
else
{
lean_object* v_reuseFailAlloc_2346_; 
v_reuseFailAlloc_2346_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2346_, 0, v_array_2332_);
lean_ctor_set(v_reuseFailAlloc_2346_, 1, v___x_2340_);
lean_ctor_set(v_reuseFailAlloc_2346_, 2, v_stop_2334_);
v___x_2342_ = v_reuseFailAlloc_2346_;
goto v_reusejp_2341_;
}
v_reusejp_2341_:
{
lean_object* v___x_2343_; lean_object* v___x_2344_; lean_object* v___x_2345_; 
v___x_2343_ = lean_array_fget(v_array_2332_, v_start_2333_);
lean_dec(v_start_2333_);
lean_dec_ref(v_array_2332_);
v___x_2344_ = lean_array_push(v_acc_2330_, v___x_2343_);
v___x_2345_ = lean_apply_3(v_recur_2331_, v___x_2342_, v___x_2344_, lean_box(0));
return v___x_2345_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__1(lean_object* v_l_2348_, lean_object* v_k_2349_, lean_object* v_x_2350_){
_start:
{
lean_object* v___x_2351_; 
v___x_2351_ = lean_array_push(v_l_2348_, v_k_2349_);
return v___x_2351_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__2(lean_object* v_e_2353_){
_start:
{
lean_object* v___x_2355_; lean_object* v___x_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; 
v___x_2355_ = ((lean_object*)(l_Lean_collectAxioms___redArg___lam__2___closed__0));
v___x_2356_ = lean_io_error_to_string(v_e_2353_);
v___x_2357_ = lean_string_append(v___x_2355_, v___x_2356_);
lean_dec_ref(v___x_2356_);
v___x_2358_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_2358_, 0, v___x_2357_);
v___x_2359_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2359_, 0, v___x_2358_);
return v___x_2359_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__2___boxed(lean_object* v_e_2360_, lean_object* v___y_2361_){
_start:
{
lean_object* v_res_2362_; 
v_res_2362_ = l_Lean_collectAxioms___redArg___lam__2(v_e_2360_);
return v_res_2362_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__3(lean_object* v_toPure_2363_, lean_object* v___f_2364_, lean_object* v___f_2365_, lean_object* v_axioms_2366_, lean_object* v___f_2367_, lean_object* v_resolved_2368_){
_start:
{
lean_object* v___y_2370_; lean_object* v___y_2371_; lean_object* v___y_2372_; lean_object* v___y_2373_; lean_object* v___y_2374_; lean_object* v___y_2385_; lean_object* v___y_2386_; lean_object* v___y_2387_; lean_object* v___y_2388_; lean_object* v___y_2389_; lean_object* v___x_2391_; lean_object* v___x_2392_; lean_object* v___y_2394_; lean_object* v___y_2395_; lean_object* v___y_2406_; lean_object* v___y_2409_; lean_object* v___x_2425_; lean_object* v___f_2426_; lean_object* v___f_2427_; lean_object* v___f_2428_; lean_object* v___f_2429_; lean_object* v___f_2430_; lean_object* v___f_2431_; lean_object* v___f_2432_; lean_object* v___x_2433_; lean_object* v___x_2434_; lean_object* v___x_2435_; uint8_t v___x_2436_; 
v___x_2391_ = l_Lean_NameSet_empty;
v___x_2392_ = lean_unsigned_to_nat(0u);
v___x_2425_ = lean_array_get_size(v_axioms_2366_);
v___f_2426_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__0));
v___f_2427_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__1));
v___f_2428_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__2));
v___f_2429_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__3));
v___f_2430_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__4));
v___f_2431_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__5));
v___f_2432_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__6));
v___x_2433_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2433_, 0, v___f_2426_);
lean_ctor_set(v___x_2433_, 1, v___f_2427_);
v___x_2434_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2434_, 0, v___x_2433_);
lean_ctor_set(v___x_2434_, 1, v___f_2428_);
lean_ctor_set(v___x_2434_, 2, v___f_2429_);
lean_ctor_set(v___x_2434_, 3, v___f_2430_);
lean_ctor_set(v___x_2434_, 4, v___f_2431_);
v___x_2435_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2435_, 0, v___x_2434_);
lean_ctor_set(v___x_2435_, 1, v___f_2432_);
v___x_2436_ = lean_nat_dec_lt(v___x_2392_, v___x_2425_);
if (v___x_2436_ == 0)
{
lean_dec_ref_known(v___x_2435_, 2);
lean_dec_ref(v___f_2367_);
lean_dec_ref(v_axioms_2366_);
v___y_2409_ = v___x_2391_;
goto v___jp_2408_;
}
else
{
size_t v___x_2437_; size_t v___x_2438_; lean_object* v___x_2439_; 
v___x_2437_ = ((size_t)0ULL);
v___x_2438_ = lean_usize_of_nat(v___x_2425_);
v___x_2439_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2435_, v___f_2367_, v_axioms_2366_, v___x_2437_, v___x_2438_, v___x_2391_);
v___y_2409_ = v___x_2439_;
goto v___jp_2408_;
}
v___jp_2369_:
{
size_t v___x_2375_; lean_object* v___x_2376_; uint8_t v___x_2377_; 
v___x_2375_ = lean_usize_of_nat(v___y_2370_);
v___x_2376_ = lean_usize_to_nat(v___x_2375_);
v___x_2377_ = lean_nat_dec_eq(v___x_2376_, v___y_2370_);
lean_dec(v___x_2376_);
if (v___x_2377_ == 0)
{
lean_object* v___x_2378_; lean_object* v___x_2379_; 
lean_inc_ref(v___y_2371_);
v___x_2378_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___y_2371_, v___y_2370_, v___y_2372_, v___y_2373_, v___y_2374_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2374_);
lean_dec(v___y_2370_);
v___x_2379_ = lean_apply_2(v_toPure_2363_, lean_box(0), v___x_2378_);
return v___x_2379_;
}
else
{
size_t v_lo_2380_; size_t v_hi_2381_; lean_object* v___x_2382_; lean_object* v___x_2383_; 
v_lo_2380_ = lean_usize_of_nat(v___y_2373_);
lean_dec(v___y_2373_);
v_hi_2381_ = lean_usize_of_nat(v___y_2374_);
lean_dec(v___y_2374_);
lean_inc_ref(v___y_2371_);
v___x_2382_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_box(0), v___y_2371_, v___y_2370_, v___y_2372_, v_lo_2380_, v_hi_2381_, v_lo_2380_, v_lo_2380_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2370_);
v___x_2383_ = lean_apply_2(v_toPure_2363_, lean_box(0), v___x_2382_);
return v___x_2383_;
}
}
v___jp_2384_:
{
uint8_t v___x_2390_; 
v___x_2390_ = lean_nat_dec_le(v___y_2389_, v___y_2387_);
if (v___x_2390_ == 0)
{
lean_dec(v___y_2387_);
lean_inc(v___y_2389_);
v___y_2370_ = v___y_2385_;
v___y_2371_ = v___y_2386_;
v___y_2372_ = v___y_2388_;
v___y_2373_ = v___y_2389_;
v___y_2374_ = v___y_2389_;
goto v___jp_2369_;
}
else
{
v___y_2370_ = v___y_2385_;
v___y_2371_ = v___y_2386_;
v___y_2372_ = v___y_2388_;
v___y_2373_ = v___y_2389_;
v___y_2374_ = v___y_2387_;
goto v___jp_2369_;
}
}
v___jp_2393_:
{
lean_object* v___x_2396_; lean_object* v___x_2397_; lean_object* v___x_2398_; uint8_t v___x_2399_; 
v___x_2396_ = lean_mk_empty_array_with_capacity(v___y_2395_);
lean_dec(v___y_2395_);
v___x_2397_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_2364_, v___x_2396_, v___y_2394_);
v___x_2398_ = lean_array_get_size(v___x_2397_);
v___x_2399_ = lean_nat_dec_eq(v___x_2398_, v___x_2392_);
if (v___x_2399_ == 0)
{
lean_object* v___x_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; uint8_t v___x_2403_; 
v___x_2400_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___closed__0));
v___x_2401_ = lean_unsigned_to_nat(1u);
v___x_2402_ = lean_nat_sub(v___x_2398_, v___x_2401_);
v___x_2403_ = lean_nat_dec_le(v___x_2392_, v___x_2402_);
if (v___x_2403_ == 0)
{
lean_inc(v___x_2402_);
v___y_2385_ = v___x_2398_;
v___y_2386_ = v___x_2400_;
v___y_2387_ = v___x_2402_;
v___y_2388_ = v___x_2397_;
v___y_2389_ = v___x_2402_;
goto v___jp_2384_;
}
else
{
v___y_2385_ = v___x_2398_;
v___y_2386_ = v___x_2400_;
v___y_2387_ = v___x_2402_;
v___y_2388_ = v___x_2397_;
v___y_2389_ = v___x_2392_;
goto v___jp_2384_;
}
}
else
{
lean_object* v___x_2404_; 
v___x_2404_ = lean_apply_2(v_toPure_2363_, lean_box(0), v___x_2397_);
return v___x_2404_;
}
}
v___jp_2405_:
{
if (!lean_is_scalar(v___y_2406_))
{
lean_object* v_size_2407_; 
v_size_2407_ = lean_ctor_get(v___y_2406_, 0);
lean_inc(v_size_2407_);
v___y_2394_ = v___y_2406_;
v___y_2395_ = v_size_2407_;
goto v___jp_2393_;
}
else
{
v___y_2394_ = v___y_2406_;
v___y_2395_ = v___x_2392_;
goto v___jp_2393_;
}
}
v___jp_2408_:
{
lean_object* v___x_2410_; lean_object* v___f_2411_; lean_object* v___f_2412_; lean_object* v___f_2413_; lean_object* v___f_2414_; lean_object* v___f_2415_; lean_object* v___f_2416_; lean_object* v___f_2417_; lean_object* v___x_2418_; lean_object* v___x_2419_; lean_object* v___x_2420_; uint8_t v___x_2421_; 
v___x_2410_ = lean_array_get_size(v_resolved_2368_);
v___f_2411_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__0));
v___f_2412_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__1));
v___f_2413_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__2));
v___f_2414_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__3));
v___f_2415_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__4));
v___f_2416_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__5));
v___f_2417_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__6));
v___x_2418_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2418_, 0, v___f_2411_);
lean_ctor_set(v___x_2418_, 1, v___f_2412_);
v___x_2419_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2419_, 0, v___x_2418_);
lean_ctor_set(v___x_2419_, 1, v___f_2413_);
lean_ctor_set(v___x_2419_, 2, v___f_2414_);
lean_ctor_set(v___x_2419_, 3, v___f_2415_);
lean_ctor_set(v___x_2419_, 4, v___f_2416_);
v___x_2420_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2420_, 0, v___x_2419_);
lean_ctor_set(v___x_2420_, 1, v___f_2417_);
v___x_2421_ = lean_nat_dec_lt(v___x_2392_, v___x_2410_);
if (v___x_2421_ == 0)
{
lean_dec_ref_known(v___x_2420_, 2);
lean_dec_ref(v_resolved_2368_);
lean_dec_ref(v___f_2365_);
v___y_2406_ = v___y_2409_;
goto v___jp_2405_;
}
else
{
size_t v___x_2422_; size_t v___x_2423_; lean_object* v___x_2424_; 
v___x_2422_ = ((size_t)0ULL);
v___x_2423_ = lean_usize_of_nat(v___x_2410_);
v___x_2424_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2420_, v___f_2365_, v_resolved_2368_, v___x_2422_, v___x_2423_, v___y_2409_);
v___y_2406_ = v___x_2424_;
goto v___jp_2405_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__4(lean_object* v___x_2440_, lean_object* v_env_2441_, lean_object* v_fileName_2442_, lean_object* v_unresolved_2443_, lean_object* v___f_2444_, lean_object* v_inst_2445_, lean_object* v_toBind_2446_, lean_object* v___f_2447_, lean_object* v_____do__lift_2448_){
_start:
{
lean_object* v___x_2449_; lean_object* v_inServer_2450_; lean_object* v___x_2451_; lean_object* v_this_2452_; lean_object* v___x_2453_; lean_object* v___x_2454_; 
v___x_2449_ = l_Lean_Elab_inServer;
v_inServer_2450_ = l_Lean_Option_get___redArg(v___x_2440_, v_____do__lift_2448_, v___x_2449_);
v___x_2451_ = lean_alloc_closure((void*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___boxed), 5, 4);
lean_closure_set(v___x_2451_, 0, v_env_2441_);
lean_closure_set(v___x_2451_, 1, v_fileName_2442_);
lean_closure_set(v___x_2451_, 2, v_inServer_2450_);
lean_closure_set(v___x_2451_, 3, v_unresolved_2443_);
v_this_2452_ = lean_alloc_closure((void*)(l_instMonadExceptOfEIO___aux__3___boxed), 5, 4);
lean_closure_set(v_this_2452_, 0, lean_box(0));
lean_closure_set(v_this_2452_, 1, lean_box(0));
lean_closure_set(v_this_2452_, 2, v___x_2451_);
lean_closure_set(v_this_2452_, 3, v___f_2444_);
v___x_2453_ = lean_apply_2(v_inst_2445_, lean_box(0), v_this_2452_);
v___x_2454_ = lean_apply_4(v_toBind_2446_, lean_box(0), lean_box(0), v___x_2453_, v___f_2447_);
return v___x_2454_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__4___boxed(lean_object* v___x_2455_, lean_object* v_env_2456_, lean_object* v_fileName_2457_, lean_object* v_unresolved_2458_, lean_object* v___f_2459_, lean_object* v_inst_2460_, lean_object* v_toBind_2461_, lean_object* v___f_2462_, lean_object* v_____do__lift_2463_){
_start:
{
lean_object* v_res_2464_; 
v_res_2464_ = l_Lean_collectAxioms___redArg___lam__4(v___x_2455_, v_env_2456_, v_fileName_2457_, v_unresolved_2458_, v___f_2459_, v_inst_2460_, v_toBind_2461_, v___f_2462_, v_____do__lift_2463_);
lean_dec_ref(v_____do__lift_2463_);
return v_res_2464_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__5(lean_object* v_inst_2465_, lean_object* v___x_2466_, lean_object* v_env_2467_, lean_object* v_unresolved_2468_, lean_object* v___f_2469_, lean_object* v_inst_2470_, lean_object* v_toBind_2471_, lean_object* v___f_2472_, lean_object* v_fileName_2473_){
_start:
{
lean_object* v_getOptions_2474_; lean_object* v___f_2475_; lean_object* v___x_2476_; 
v_getOptions_2474_ = lean_ctor_get(v_inst_2465_, 0);
lean_inc(v_getOptions_2474_);
lean_dec_ref(v_inst_2465_);
lean_inc(v_toBind_2471_);
v___f_2475_ = lean_alloc_closure((void*)(l_Lean_collectAxioms___redArg___lam__4___boxed), 9, 8);
lean_closure_set(v___f_2475_, 0, v___x_2466_);
lean_closure_set(v___f_2475_, 1, v_env_2467_);
lean_closure_set(v___f_2475_, 2, v_fileName_2473_);
lean_closure_set(v___f_2475_, 3, v_unresolved_2468_);
lean_closure_set(v___f_2475_, 4, v___f_2469_);
lean_closure_set(v___f_2475_, 5, v_inst_2470_);
lean_closure_set(v___f_2475_, 6, v_toBind_2471_);
lean_closure_set(v___f_2475_, 7, v___f_2472_);
v___x_2476_ = lean_apply_4(v_toBind_2471_, lean_box(0), lean_box(0), v_getOptions_2474_, v___f_2475_);
return v___x_2476_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__6(lean_object* v_inst_2477_, lean_object* v_inst_2478_, lean_object* v___x_2479_, lean_object* v_unresolved_2480_, lean_object* v___f_2481_, lean_object* v_inst_2482_, lean_object* v_toBind_2483_, lean_object* v___f_2484_, lean_object* v_env_2485_){
_start:
{
lean_object* v_getFileName_2486_; lean_object* v___f_2487_; lean_object* v___x_2488_; 
v_getFileName_2486_ = lean_ctor_get(v_inst_2477_, 2);
lean_inc(v_getFileName_2486_);
lean_dec_ref(v_inst_2477_);
lean_inc(v_toBind_2483_);
v___f_2487_ = lean_alloc_closure((void*)(l_Lean_collectAxioms___redArg___lam__5), 9, 8);
lean_closure_set(v___f_2487_, 0, v_inst_2478_);
lean_closure_set(v___f_2487_, 1, v___x_2479_);
lean_closure_set(v___f_2487_, 2, v_env_2485_);
lean_closure_set(v___f_2487_, 3, v_unresolved_2480_);
lean_closure_set(v___f_2487_, 4, v___f_2481_);
lean_closure_set(v___f_2487_, 5, v_inst_2482_);
lean_closure_set(v___f_2487_, 6, v_toBind_2483_);
lean_closure_set(v___f_2487_, 7, v___f_2484_);
v___x_2488_ = lean_apply_4(v_toBind_2483_, lean_box(0), lean_box(0), v_getFileName_2486_, v___f_2487_);
return v___x_2488_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__7(lean_object* v_inst_2489_, lean_object* v_toBind_2490_, lean_object* v___f_2491_, lean_object* v_____r_2492_){
_start:
{
lean_object* v_getEnv_2493_; lean_object* v___x_2494_; 
v_getEnv_2493_ = lean_ctor_get(v_inst_2489_, 0);
lean_inc(v_getEnv_2493_);
lean_dec_ref(v_inst_2489_);
v___x_2494_ = lean_apply_4(v_toBind_2490_, lean_box(0), lean_box(0), v_getEnv_2493_, v___f_2491_);
return v___x_2494_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__8(lean_object* v___f_2495_, lean_object* v_____r_2496_){
_start:
{
lean_object* v___x_2497_; 
v___x_2497_ = lean_apply_1(v___f_2495_, v_____r_2496_);
return v___x_2497_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__9(lean_object* v_toPure_2503_, lean_object* v___f_2504_, lean_object* v___f_2505_, lean_object* v___f_2506_, lean_object* v_inst_2507_, lean_object* v_inst_2508_, lean_object* v___x_2509_, lean_object* v___f_2510_, lean_object* v_inst_2511_, lean_object* v_toBind_2512_, lean_object* v_inst_2513_, uint8_t v_onUnresolved_2514_, lean_object* v___f_2515_, lean_object* v_constName_2516_, lean_object* v___f_2517_, lean_object* v_____x_2518_){
_start:
{
lean_object* v_axioms_2519_; lean_object* v_unresolved_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; uint8_t v___x_2523_; 
v_axioms_2519_ = lean_ctor_get(v_____x_2518_, 0);
lean_inc_ref(v_axioms_2519_);
v_unresolved_2520_ = lean_ctor_get(v_____x_2518_, 1);
lean_inc_ref(v_unresolved_2520_);
lean_dec_ref(v_____x_2518_);
v___x_2521_ = lean_array_get_size(v_unresolved_2520_);
v___x_2522_ = lean_unsigned_to_nat(0u);
v___x_2523_ = lean_nat_dec_eq(v___x_2521_, v___x_2522_);
if (v___x_2523_ == 0)
{
lean_object* v___f_2524_; lean_object* v___f_2525_; lean_object* v___f_2526_; 
lean_inc_ref(v_axioms_2519_);
lean_inc(v_toPure_2503_);
v___f_2524_ = lean_alloc_closure((void*)(l_Lean_collectAxioms___redArg___lam__3), 6, 5);
lean_closure_set(v___f_2524_, 0, v_toPure_2503_);
lean_closure_set(v___f_2524_, 1, v___f_2504_);
lean_closure_set(v___f_2524_, 2, v___f_2505_);
lean_closure_set(v___f_2524_, 3, v_axioms_2519_);
lean_closure_set(v___f_2524_, 4, v___f_2506_);
lean_inc_n(v_toBind_2512_, 2);
lean_inc(v_inst_2511_);
lean_inc_ref(v_unresolved_2520_);
v___f_2525_ = lean_alloc_closure((void*)(l_Lean_collectAxioms___redArg___lam__6), 9, 8);
lean_closure_set(v___f_2525_, 0, v_inst_2507_);
lean_closure_set(v___f_2525_, 1, v_inst_2508_);
lean_closure_set(v___f_2525_, 2, v___x_2509_);
lean_closure_set(v___f_2525_, 3, v_unresolved_2520_);
lean_closure_set(v___f_2525_, 4, v___f_2510_);
lean_closure_set(v___f_2525_, 5, v_inst_2511_);
lean_closure_set(v___f_2525_, 6, v_toBind_2512_);
lean_closure_set(v___f_2525_, 7, v___f_2524_);
lean_inc_ref(v___f_2525_);
lean_inc_ref(v_inst_2513_);
v___f_2526_ = lean_alloc_closure((void*)(l_Lean_collectAxioms___redArg___lam__7), 4, 3);
lean_closure_set(v___f_2526_, 0, v_inst_2513_);
lean_closure_set(v___f_2526_, 1, v_toBind_2512_);
lean_closure_set(v___f_2526_, 2, v___f_2525_);
switch(v_onUnresolved_2514_)
{
case 0:
{
lean_object* v___f_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v_shown_2532_; lean_object* v___y_2534_; uint8_t v___x_2550_; 
lean_dec_ref(v___f_2525_);
lean_dec_ref(v_axioms_2519_);
lean_dec_ref(v_inst_2513_);
lean_dec(v_toPure_2503_);
v___f_2527_ = lean_alloc_closure((void*)(l_Lean_collectAxioms___redArg___lam__8), 2, 1);
lean_closure_set(v___f_2527_, 0, v___f_2526_);
v___x_2528_ = lean_unsigned_to_nat(5u);
v___x_2529_ = l_Array_toSubarray___redArg(v_unresolved_2520_, v___x_2522_, v___x_2528_);
v___x_2530_ = ((lean_object*)(l_Lean_instInhabitedCollectedAxioms_default___closed__0));
v___x_2531_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___redArg(v___f_2515_, v___x_2529_, v___x_2530_);
v_shown_2532_ = lean_array_to_list(v___x_2531_);
v___x_2550_ = lean_nat_dec_lt(v___x_2528_, v___x_2521_);
if (v___x_2550_ == 0)
{
lean_object* v___x_2551_; 
v___x_2551_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__13));
v___y_2534_ = v___x_2551_;
goto v___jp_2533_;
}
else
{
lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; 
v___x_2552_ = ((lean_object*)(l_Lean_collectAxioms___redArg___lam__9___closed__3));
v___x_2553_ = lean_nat_sub(v___x_2521_, v___x_2528_);
v___x_2554_ = l_Nat_reprFast(v___x_2553_);
lean_dec(v___x_2553_);
v___x_2555_ = lean_string_append(v___x_2552_, v___x_2554_);
lean_dec_ref(v___x_2554_);
v___x_2556_ = ((lean_object*)(l_Lean_collectAxioms___redArg___lam__9___closed__4));
v___x_2557_ = lean_string_append(v___x_2555_, v___x_2556_);
v___y_2534_ = v___x_2557_;
goto v___jp_2533_;
}
v___jp_2533_:
{
lean_object* v___x_2535_; uint8_t v___x_2536_; lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; 
v___x_2535_ = ((lean_object*)(l_Lean_collectAxioms___redArg___lam__9___closed__0));
v___x_2536_ = 1;
v___x_2537_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_constName_2516_, v___x_2536_);
v___x_2538_ = lean_string_append(v___x_2535_, v___x_2537_);
lean_dec_ref(v___x_2537_);
v___x_2539_ = ((lean_object*)(l_Lean_collectAxioms___redArg___lam__9___closed__1));
v___x_2540_ = lean_string_append(v___x_2538_, v___x_2539_);
v___x_2541_ = l_List_toString___redArg(v___f_2517_, v_shown_2532_);
v___x_2542_ = lean_string_append(v___x_2540_, v___x_2541_);
lean_dec_ref(v___x_2541_);
v___x_2543_ = lean_string_append(v___x_2542_, v___y_2534_);
lean_dec_ref(v___y_2534_);
v___x_2544_ = ((lean_object*)(l_Lean_collectAxioms___redArg___lam__9___closed__2));
v___x_2545_ = lean_string_append(v___x_2543_, v___x_2544_);
v___x_2546_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_2546_, 0, v___x_2545_);
v___x_2547_ = lean_alloc_closure((void*)(l_instMonadExceptOfEIO___aux__1___boxed), 4, 3);
lean_closure_set(v___x_2547_, 0, lean_box(0));
lean_closure_set(v___x_2547_, 1, lean_box(0));
lean_closure_set(v___x_2547_, 2, v___x_2546_);
v___x_2548_ = lean_apply_2(v_inst_2511_, lean_box(0), v___x_2547_);
v___x_2549_ = lean_apply_4(v_toBind_2512_, lean_box(0), lean_box(0), v___x_2548_, v___f_2527_);
return v___x_2549_;
}
}
case 1:
{
lean_object* v___x_2558_; lean_object* v___x_2559_; 
lean_dec_ref(v___f_2526_);
lean_dec_ref(v_unresolved_2520_);
lean_dec_ref(v_axioms_2519_);
lean_dec_ref(v___f_2517_);
lean_dec(v_constName_2516_);
lean_dec_ref(v___f_2515_);
lean_dec(v_inst_2511_);
lean_dec(v_toPure_2503_);
v___x_2558_ = lean_box(0);
v___x_2559_ = l_Lean_collectAxioms___redArg___lam__7(v_inst_2513_, v_toBind_2512_, v___f_2525_, v___x_2558_);
return v___x_2559_;
}
case 2:
{
lean_object* v___x_2560_; 
lean_dec_ref(v___f_2526_);
lean_dec_ref(v___f_2525_);
lean_dec_ref(v_unresolved_2520_);
lean_dec_ref(v___f_2517_);
lean_dec(v_constName_2516_);
lean_dec_ref(v___f_2515_);
lean_dec_ref(v_inst_2513_);
lean_dec(v_toBind_2512_);
lean_dec(v_inst_2511_);
v___x_2560_ = lean_apply_2(v_toPure_2503_, lean_box(0), v_axioms_2519_);
return v___x_2560_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_2561_; 
lean_dec_ref(v_unresolved_2520_);
lean_dec_ref(v___f_2517_);
lean_dec(v_constName_2516_);
lean_dec_ref(v___f_2515_);
lean_dec_ref(v_inst_2513_);
lean_dec(v_toBind_2512_);
lean_dec(v_inst_2511_);
lean_dec_ref(v___f_2510_);
lean_dec_ref(v___x_2509_);
lean_dec_ref(v_inst_2508_);
lean_dec_ref(v_inst_2507_);
lean_dec_ref(v___f_2506_);
lean_dec_ref(v___f_2505_);
lean_dec_ref(v___f_2504_);
v___x_2561_ = lean_apply_2(v_toPure_2503_, lean_box(0), v_axioms_2519_);
return v___x_2561_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__9___boxed(lean_object* v_toPure_2562_, lean_object* v___f_2563_, lean_object* v___f_2564_, lean_object* v___f_2565_, lean_object* v_inst_2566_, lean_object* v_inst_2567_, lean_object* v___x_2568_, lean_object* v___f_2569_, lean_object* v_inst_2570_, lean_object* v_toBind_2571_, lean_object* v_inst_2572_, lean_object* v_onUnresolved_2573_, lean_object* v___f_2574_, lean_object* v_constName_2575_, lean_object* v___f_2576_, lean_object* v_____x_2577_){
_start:
{
uint8_t v_onUnresolved_boxed_2578_; lean_object* v_res_2579_; 
v_onUnresolved_boxed_2578_ = lean_unbox(v_onUnresolved_2573_);
v_res_2579_ = l_Lean_collectAxioms___redArg___lam__9(v_toPure_2562_, v___f_2563_, v___f_2564_, v___f_2565_, v_inst_2566_, v_inst_2567_, v___x_2568_, v___f_2569_, v_inst_2570_, v_toBind_2571_, v_inst_2572_, v_onUnresolved_boxed_2578_, v___f_2574_, v_constName_2575_, v___f_2576_, v_____x_2577_);
return v_res_2579_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg(lean_object* v_inst_2585_, lean_object* v_inst_2586_, lean_object* v_inst_2587_, lean_object* v_inst_2588_, lean_object* v_inst_2589_, lean_object* v_constName_2590_, uint8_t v_onUnresolved_2591_){
_start:
{
lean_object* v___x_2592_; lean_object* v_toApplicative_2593_; lean_object* v_toBind_2594_; lean_object* v_toPure_2595_; lean_object* v___f_2596_; lean_object* v___f_2597_; lean_object* v___f_2598_; lean_object* v___f_2599_; lean_object* v___f_2600_; uint8_t v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v___f_2604_; lean_object* v___x_2605_; 
v___x_2592_ = l_Lean_KVMap_instValueBool;
v_toApplicative_2593_ = lean_ctor_get(v_inst_2585_, 0);
v_toBind_2594_ = lean_ctor_get(v_inst_2585_, 1);
lean_inc_n(v_toBind_2594_, 2);
v_toPure_2595_ = lean_ctor_get(v_toApplicative_2593_, 1);
lean_inc(v_toPure_2595_);
v___f_2596_ = ((lean_object*)(l_Lean_collectAxioms___redArg___closed__0));
v___f_2597_ = ((lean_object*)(l_Lean_collectAxioms___redArg___closed__1));
v___f_2598_ = ((lean_object*)(l_Lean_collectAxioms___redArg___closed__2));
v___f_2599_ = ((lean_object*)(l_Lean_collectAxioms___redArg___closed__3));
v___f_2600_ = ((lean_object*)(l_Lean_collectAxioms___redArg___closed__4));
v___x_2601_ = 0;
lean_inc(v_constName_2590_);
lean_inc_ref(v_inst_2586_);
v___x_2602_ = l_Lean_collectAxiomsCore___redArg(v_inst_2585_, v_inst_2586_, v_constName_2590_, v___x_2601_);
v___x_2603_ = lean_box(v_onUnresolved_2591_);
v___f_2604_ = lean_alloc_closure((void*)(l_Lean_collectAxioms___redArg___lam__9___boxed), 16, 15);
lean_closure_set(v___f_2604_, 0, v_toPure_2595_);
lean_closure_set(v___f_2604_, 1, v___f_2597_);
lean_closure_set(v___f_2604_, 2, v___f_2598_);
lean_closure_set(v___f_2604_, 3, v___f_2598_);
lean_closure_set(v___f_2604_, 4, v_inst_2587_);
lean_closure_set(v___f_2604_, 5, v_inst_2588_);
lean_closure_set(v___f_2604_, 6, v___x_2592_);
lean_closure_set(v___f_2604_, 7, v___f_2599_);
lean_closure_set(v___f_2604_, 8, v_inst_2589_);
lean_closure_set(v___f_2604_, 9, v_toBind_2594_);
lean_closure_set(v___f_2604_, 10, v_inst_2586_);
lean_closure_set(v___f_2604_, 11, v___x_2603_);
lean_closure_set(v___f_2604_, 12, v___f_2596_);
lean_closure_set(v___f_2604_, 13, v_constName_2590_);
lean_closure_set(v___f_2604_, 14, v___f_2600_);
v___x_2605_ = lean_apply_4(v_toBind_2594_, lean_box(0), lean_box(0), v___x_2602_, v___f_2604_);
return v___x_2605_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___boxed(lean_object* v_inst_2606_, lean_object* v_inst_2607_, lean_object* v_inst_2608_, lean_object* v_inst_2609_, lean_object* v_inst_2610_, lean_object* v_constName_2611_, lean_object* v_onUnresolved_2612_){
_start:
{
uint8_t v_onUnresolved_boxed_2613_; lean_object* v_res_2614_; 
v_onUnresolved_boxed_2613_ = lean_unbox(v_onUnresolved_2612_);
v_res_2614_ = l_Lean_collectAxioms___redArg(v_inst_2606_, v_inst_2607_, v_inst_2608_, v_inst_2609_, v_inst_2610_, v_constName_2611_, v_onUnresolved_boxed_2613_);
return v_res_2614_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms(lean_object* v_m_2615_, lean_object* v_inst_2616_, lean_object* v_inst_2617_, lean_object* v_inst_2618_, lean_object* v_inst_2619_, lean_object* v_inst_2620_, lean_object* v_constName_2621_, uint8_t v_onUnresolved_2622_){
_start:
{
lean_object* v___x_2623_; 
v___x_2623_ = l_Lean_collectAxioms___redArg(v_inst_2616_, v_inst_2617_, v_inst_2618_, v_inst_2619_, v_inst_2620_, v_constName_2621_, v_onUnresolved_2622_);
return v___x_2623_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___boxed(lean_object* v_m_2624_, lean_object* v_inst_2625_, lean_object* v_inst_2626_, lean_object* v_inst_2627_, lean_object* v_inst_2628_, lean_object* v_inst_2629_, lean_object* v_constName_2630_, lean_object* v_onUnresolved_2631_){
_start:
{
uint8_t v_onUnresolved_boxed_2632_; lean_object* v_res_2633_; 
v_onUnresolved_boxed_2632_ = lean_unbox(v_onUnresolved_2631_);
v_res_2633_ = l_Lean_collectAxioms(v_m_2624_, v_inst_2625_, v_inst_2626_, v_inst_2627_, v_inst_2628_, v_inst_2629_, v_constName_2630_, v_onUnresolved_boxed_2632_);
return v_res_2633_;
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
res = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2_();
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
