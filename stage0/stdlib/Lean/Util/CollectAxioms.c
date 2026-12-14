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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_Name_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
size_t lean_usize_add(size_t, size_t);
extern lean_object* l_Lean_KVMap_instValueBool;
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
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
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
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_foldl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_lt___boxed(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2_spec__2(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static const lean_closure_object l_Lean_collectAxioms___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_lt___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_collectAxioms___redArg___lam__3___closed__0 = (const lean_object*)&l_Lean_collectAxioms___redArg___lam__3___closed__0_value;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5_spec__6___redArg(lean_object* v_hi_63_, lean_object* v_pivot_64_, lean_object* v_as_65_, lean_object* v_i_66_, lean_object* v_k_67_){
_start:
{
uint8_t v___x_68_; 
v___x_68_ = lean_nat_dec_lt(v_k_67_, v_hi_63_);
if (v___x_68_ == 0)
{
lean_object* v___x_69_; lean_object* v___x_70_; 
lean_dec(v_k_67_);
v___x_69_ = lean_array_fswap(v_as_65_, v_i_66_, v_hi_63_);
v___x_70_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_70_, 0, v_i_66_);
lean_ctor_set(v___x_70_, 1, v___x_69_);
return v___x_70_;
}
else
{
lean_object* v___x_71_; uint8_t v___x_72_; 
v___x_71_ = lean_array_fget_borrowed(v_as_65_, v_k_67_);
v___x_72_ = l_Lean_Name_lt(v___x_71_, v_pivot_64_);
if (v___x_72_ == 0)
{
lean_object* v___x_73_; lean_object* v___x_74_; 
v___x_73_ = lean_unsigned_to_nat(1u);
v___x_74_ = lean_nat_add(v_k_67_, v___x_73_);
lean_dec(v_k_67_);
v_k_67_ = v___x_74_;
goto _start;
}
else
{
lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; 
v___x_76_ = lean_array_fswap(v_as_65_, v_i_66_, v_k_67_);
v___x_77_ = lean_unsigned_to_nat(1u);
v___x_78_ = lean_nat_add(v_i_66_, v___x_77_);
lean_dec(v_i_66_);
v___x_79_ = lean_nat_add(v_k_67_, v___x_77_);
lean_dec(v_k_67_);
v_as_65_ = v___x_76_;
v_i_66_ = v___x_78_;
v_k_67_ = v___x_79_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5_spec__6___redArg___boxed(lean_object* v_hi_81_, lean_object* v_pivot_82_, lean_object* v_as_83_, lean_object* v_i_84_, lean_object* v_k_85_){
_start:
{
lean_object* v_res_86_; 
v_res_86_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5_spec__6___redArg(v_hi_81_, v_pivot_82_, v_as_83_, v_i_84_, v_k_85_);
lean_dec(v_pivot_82_);
lean_dec(v_hi_81_);
return v_res_86_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___redArg(lean_object* v_n_87_, lean_object* v_as_88_, lean_object* v_lo_89_, lean_object* v_hi_90_){
_start:
{
lean_object* v___y_92_; uint8_t v___x_102_; 
v___x_102_ = lean_nat_dec_lt(v_lo_89_, v_hi_90_);
if (v___x_102_ == 0)
{
lean_dec(v_lo_89_);
return v_as_88_;
}
else
{
lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v_mid_105_; lean_object* v___y_107_; lean_object* v___y_113_; lean_object* v___x_118_; lean_object* v___x_119_; uint8_t v___x_120_; 
v___x_103_ = lean_nat_add(v_lo_89_, v_hi_90_);
v___x_104_ = lean_unsigned_to_nat(1u);
v_mid_105_ = lean_nat_shiftr(v___x_103_, v___x_104_);
lean_dec(v___x_103_);
v___x_118_ = lean_array_fget_borrowed(v_as_88_, v_mid_105_);
v___x_119_ = lean_array_fget_borrowed(v_as_88_, v_lo_89_);
v___x_120_ = l_Lean_Name_lt(v___x_118_, v___x_119_);
if (v___x_120_ == 0)
{
v___y_113_ = v_as_88_;
goto v___jp_112_;
}
else
{
lean_object* v___x_121_; 
v___x_121_ = lean_array_fswap(v_as_88_, v_lo_89_, v_mid_105_);
v___y_113_ = v___x_121_;
goto v___jp_112_;
}
v___jp_106_:
{
lean_object* v___x_108_; lean_object* v___x_109_; uint8_t v___x_110_; 
v___x_108_ = lean_array_fget_borrowed(v___y_107_, v_mid_105_);
v___x_109_ = lean_array_fget_borrowed(v___y_107_, v_hi_90_);
v___x_110_ = l_Lean_Name_lt(v___x_108_, v___x_109_);
if (v___x_110_ == 0)
{
lean_dec(v_mid_105_);
v___y_92_ = v___y_107_;
goto v___jp_91_;
}
else
{
lean_object* v___x_111_; 
v___x_111_ = lean_array_fswap(v___y_107_, v_mid_105_, v_hi_90_);
lean_dec(v_mid_105_);
v___y_92_ = v___x_111_;
goto v___jp_91_;
}
}
v___jp_112_:
{
lean_object* v___x_114_; lean_object* v___x_115_; uint8_t v___x_116_; 
v___x_114_ = lean_array_fget_borrowed(v___y_113_, v_hi_90_);
v___x_115_ = lean_array_fget_borrowed(v___y_113_, v_lo_89_);
v___x_116_ = l_Lean_Name_lt(v___x_114_, v___x_115_);
if (v___x_116_ == 0)
{
v___y_107_ = v___y_113_;
goto v___jp_106_;
}
else
{
lean_object* v___x_117_; 
v___x_117_ = lean_array_fswap(v___y_113_, v_lo_89_, v_hi_90_);
v___y_107_ = v___x_117_;
goto v___jp_106_;
}
}
}
v___jp_91_:
{
lean_object* v_pivot_93_; lean_object* v___x_94_; lean_object* v_fst_95_; lean_object* v_snd_96_; uint8_t v___x_97_; 
v_pivot_93_ = lean_array_fget(v___y_92_, v_hi_90_);
lean_inc_n(v_lo_89_, 2);
v___x_94_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5_spec__6___redArg(v_hi_90_, v_pivot_93_, v___y_92_, v_lo_89_, v_lo_89_);
lean_dec(v_pivot_93_);
v_fst_95_ = lean_ctor_get(v___x_94_, 0);
lean_inc(v_fst_95_);
v_snd_96_ = lean_ctor_get(v___x_94_, 1);
lean_inc(v_snd_96_);
lean_dec_ref(v___x_94_);
v___x_97_ = lean_nat_dec_le(v_hi_90_, v_fst_95_);
if (v___x_97_ == 0)
{
lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; 
v___x_98_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___redArg(v_n_87_, v_snd_96_, v_lo_89_, v_fst_95_);
v___x_99_ = lean_unsigned_to_nat(1u);
v___x_100_ = lean_nat_add(v_fst_95_, v___x_99_);
lean_dec(v_fst_95_);
v_as_88_ = v___x_98_;
v_lo_89_ = v___x_100_;
goto _start;
}
else
{
lean_dec(v_fst_95_);
lean_dec(v_lo_89_);
return v_snd_96_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___redArg___boxed(lean_object* v_n_122_, lean_object* v_as_123_, lean_object* v_lo_124_, lean_object* v_hi_125_){
_start:
{
lean_object* v_res_126_; 
v_res_126_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___redArg(v_n_122_, v_as_123_, v_lo_124_, v_hi_125_);
lean_dec(v_hi_125_);
lean_dec(v_n_122_);
return v_res_126_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__4(lean_object* v___x_127_, lean_object* v_as_128_, size_t v_i_129_, size_t v_stop_130_, lean_object* v_b_131_){
_start:
{
uint8_t v___x_132_; 
v___x_132_ = lean_usize_dec_eq(v_i_129_, v_stop_130_);
if (v___x_132_ == 0)
{
lean_object* v___x_133_; lean_object* v___x_134_; size_t v___x_135_; size_t v___x_136_; 
v___x_133_ = lean_array_uget_borrowed(v_as_128_, v_i_129_);
lean_inc_ref(v___x_127_);
lean_inc(v___x_133_);
v___x_134_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v___x_133_, v___x_127_, v_b_131_);
v___x_135_ = ((size_t)1ULL);
v___x_136_ = lean_usize_add(v_i_129_, v___x_135_);
v_i_129_ = v___x_136_;
v_b_131_ = v___x_134_;
goto _start;
}
else
{
lean_dec_ref(v___x_127_);
return v_b_131_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__4___boxed(lean_object* v___x_138_, lean_object* v_as_139_, lean_object* v_i_140_, lean_object* v_stop_141_, lean_object* v_b_142_){
_start:
{
size_t v_i_boxed_143_; size_t v_stop_boxed_144_; lean_object* v_res_145_; 
v_i_boxed_143_ = lean_unbox_usize(v_i_140_);
lean_dec(v_i_140_);
v_stop_boxed_144_ = lean_unbox_usize(v_stop_141_);
lean_dec(v_stop_141_);
v_res_145_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__4(v___x_138_, v_as_139_, v_i_boxed_143_, v_stop_boxed_144_, v_b_142_);
lean_dec_ref(v_as_139_);
return v_res_145_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1___redArg(lean_object* v_k_146_, lean_object* v_t_147_){
_start:
{
if (lean_obj_tag(v_t_147_) == 0)
{
lean_object* v_k_148_; lean_object* v_v_149_; lean_object* v_l_150_; lean_object* v_r_151_; lean_object* v___x_153_; uint8_t v_isShared_154_; uint8_t v_isSharedCheck_805_; 
v_k_148_ = lean_ctor_get(v_t_147_, 1);
v_v_149_ = lean_ctor_get(v_t_147_, 2);
v_l_150_ = lean_ctor_get(v_t_147_, 3);
v_r_151_ = lean_ctor_get(v_t_147_, 4);
v_isSharedCheck_805_ = !lean_is_exclusive(v_t_147_);
if (v_isSharedCheck_805_ == 0)
{
lean_object* v_unused_806_; 
v_unused_806_ = lean_ctor_get(v_t_147_, 0);
lean_dec(v_unused_806_);
v___x_153_ = v_t_147_;
v_isShared_154_ = v_isSharedCheck_805_;
goto v_resetjp_152_;
}
else
{
lean_inc(v_r_151_);
lean_inc(v_l_150_);
lean_inc(v_v_149_);
lean_inc(v_k_148_);
lean_dec(v_t_147_);
v___x_153_ = lean_box(0);
v_isShared_154_ = v_isSharedCheck_805_;
goto v_resetjp_152_;
}
v_resetjp_152_:
{
uint8_t v___x_155_; 
v___x_155_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_146_, v_k_148_);
switch(v___x_155_)
{
case 0:
{
lean_object* v_impl_156_; lean_object* v___x_157_; 
v_impl_156_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1___redArg(v_k_146_, v_l_150_);
v___x_157_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_156_) == 0)
{
if (lean_obj_tag(v_r_151_) == 0)
{
lean_object* v_size_158_; lean_object* v_size_159_; lean_object* v_k_160_; lean_object* v_v_161_; lean_object* v_l_162_; lean_object* v_r_163_; lean_object* v___x_164_; lean_object* v___x_165_; uint8_t v___x_166_; 
v_size_158_ = lean_ctor_get(v_impl_156_, 0);
v_size_159_ = lean_ctor_get(v_r_151_, 0);
v_k_160_ = lean_ctor_get(v_r_151_, 1);
v_v_161_ = lean_ctor_get(v_r_151_, 2);
v_l_162_ = lean_ctor_get(v_r_151_, 3);
lean_inc(v_l_162_);
v_r_163_ = lean_ctor_get(v_r_151_, 4);
v___x_164_ = lean_unsigned_to_nat(3u);
v___x_165_ = lean_nat_mul(v___x_164_, v_size_158_);
v___x_166_ = lean_nat_dec_lt(v___x_165_, v_size_159_);
lean_dec(v___x_165_);
if (v___x_166_ == 0)
{
lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_170_; 
lean_dec(v_l_162_);
v___x_167_ = lean_nat_add(v___x_157_, v_size_158_);
v___x_168_ = lean_nat_add(v___x_167_, v_size_159_);
lean_dec(v___x_167_);
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 3, v_impl_156_);
lean_ctor_set(v___x_153_, 0, v___x_168_);
v___x_170_ = v___x_153_;
goto v_reusejp_169_;
}
else
{
lean_object* v_reuseFailAlloc_171_; 
v_reuseFailAlloc_171_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_171_, 0, v___x_168_);
lean_ctor_set(v_reuseFailAlloc_171_, 1, v_k_148_);
lean_ctor_set(v_reuseFailAlloc_171_, 2, v_v_149_);
lean_ctor_set(v_reuseFailAlloc_171_, 3, v_impl_156_);
lean_ctor_set(v_reuseFailAlloc_171_, 4, v_r_151_);
v___x_170_ = v_reuseFailAlloc_171_;
goto v_reusejp_169_;
}
v_reusejp_169_:
{
return v___x_170_;
}
}
else
{
lean_object* v___x_173_; uint8_t v_isShared_174_; uint8_t v_isSharedCheck_235_; 
lean_inc(v_r_163_);
lean_inc(v_v_161_);
lean_inc(v_k_160_);
lean_inc(v_size_159_);
v_isSharedCheck_235_ = !lean_is_exclusive(v_r_151_);
if (v_isSharedCheck_235_ == 0)
{
lean_object* v_unused_236_; lean_object* v_unused_237_; lean_object* v_unused_238_; lean_object* v_unused_239_; lean_object* v_unused_240_; 
v_unused_236_ = lean_ctor_get(v_r_151_, 4);
lean_dec(v_unused_236_);
v_unused_237_ = lean_ctor_get(v_r_151_, 3);
lean_dec(v_unused_237_);
v_unused_238_ = lean_ctor_get(v_r_151_, 2);
lean_dec(v_unused_238_);
v_unused_239_ = lean_ctor_get(v_r_151_, 1);
lean_dec(v_unused_239_);
v_unused_240_ = lean_ctor_get(v_r_151_, 0);
lean_dec(v_unused_240_);
v___x_173_ = v_r_151_;
v_isShared_174_ = v_isSharedCheck_235_;
goto v_resetjp_172_;
}
else
{
lean_dec(v_r_151_);
v___x_173_ = lean_box(0);
v_isShared_174_ = v_isSharedCheck_235_;
goto v_resetjp_172_;
}
v_resetjp_172_:
{
lean_object* v_size_175_; lean_object* v_k_176_; lean_object* v_v_177_; lean_object* v_l_178_; lean_object* v_r_179_; lean_object* v_size_180_; lean_object* v___x_181_; lean_object* v___x_182_; uint8_t v___x_183_; 
v_size_175_ = lean_ctor_get(v_l_162_, 0);
v_k_176_ = lean_ctor_get(v_l_162_, 1);
v_v_177_ = lean_ctor_get(v_l_162_, 2);
v_l_178_ = lean_ctor_get(v_l_162_, 3);
v_r_179_ = lean_ctor_get(v_l_162_, 4);
v_size_180_ = lean_ctor_get(v_r_163_, 0);
v___x_181_ = lean_unsigned_to_nat(2u);
v___x_182_ = lean_nat_mul(v___x_181_, v_size_180_);
v___x_183_ = lean_nat_dec_lt(v_size_175_, v___x_182_);
lean_dec(v___x_182_);
if (v___x_183_ == 0)
{
lean_object* v___x_185_; uint8_t v_isShared_186_; uint8_t v_isSharedCheck_211_; 
lean_inc(v_r_179_);
lean_inc(v_l_178_);
lean_inc(v_v_177_);
lean_inc(v_k_176_);
v_isSharedCheck_211_ = !lean_is_exclusive(v_l_162_);
if (v_isSharedCheck_211_ == 0)
{
lean_object* v_unused_212_; lean_object* v_unused_213_; lean_object* v_unused_214_; lean_object* v_unused_215_; lean_object* v_unused_216_; 
v_unused_212_ = lean_ctor_get(v_l_162_, 4);
lean_dec(v_unused_212_);
v_unused_213_ = lean_ctor_get(v_l_162_, 3);
lean_dec(v_unused_213_);
v_unused_214_ = lean_ctor_get(v_l_162_, 2);
lean_dec(v_unused_214_);
v_unused_215_ = lean_ctor_get(v_l_162_, 1);
lean_dec(v_unused_215_);
v_unused_216_ = lean_ctor_get(v_l_162_, 0);
lean_dec(v_unused_216_);
v___x_185_ = v_l_162_;
v_isShared_186_ = v_isSharedCheck_211_;
goto v_resetjp_184_;
}
else
{
lean_dec(v_l_162_);
v___x_185_ = lean_box(0);
v_isShared_186_ = v_isSharedCheck_211_;
goto v_resetjp_184_;
}
v_resetjp_184_:
{
lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___y_190_; lean_object* v___y_191_; lean_object* v___y_192_; lean_object* v___y_201_; 
v___x_187_ = lean_nat_add(v___x_157_, v_size_158_);
v___x_188_ = lean_nat_add(v___x_187_, v_size_159_);
lean_dec(v_size_159_);
if (lean_obj_tag(v_l_178_) == 0)
{
lean_object* v_size_209_; 
v_size_209_ = lean_ctor_get(v_l_178_, 0);
lean_inc(v_size_209_);
v___y_201_ = v_size_209_;
goto v___jp_200_;
}
else
{
lean_object* v___x_210_; 
v___x_210_ = lean_unsigned_to_nat(0u);
v___y_201_ = v___x_210_;
goto v___jp_200_;
}
v___jp_189_:
{
lean_object* v___x_193_; lean_object* v___x_195_; 
v___x_193_ = lean_nat_add(v___y_190_, v___y_192_);
lean_dec(v___y_192_);
lean_dec(v___y_190_);
if (v_isShared_186_ == 0)
{
lean_ctor_set(v___x_185_, 4, v_r_163_);
lean_ctor_set(v___x_185_, 3, v_r_179_);
lean_ctor_set(v___x_185_, 2, v_v_161_);
lean_ctor_set(v___x_185_, 1, v_k_160_);
lean_ctor_set(v___x_185_, 0, v___x_193_);
v___x_195_ = v___x_185_;
goto v_reusejp_194_;
}
else
{
lean_object* v_reuseFailAlloc_199_; 
v_reuseFailAlloc_199_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_199_, 0, v___x_193_);
lean_ctor_set(v_reuseFailAlloc_199_, 1, v_k_160_);
lean_ctor_set(v_reuseFailAlloc_199_, 2, v_v_161_);
lean_ctor_set(v_reuseFailAlloc_199_, 3, v_r_179_);
lean_ctor_set(v_reuseFailAlloc_199_, 4, v_r_163_);
v___x_195_ = v_reuseFailAlloc_199_;
goto v_reusejp_194_;
}
v_reusejp_194_:
{
lean_object* v___x_197_; 
if (v_isShared_174_ == 0)
{
lean_ctor_set(v___x_173_, 4, v___x_195_);
lean_ctor_set(v___x_173_, 3, v___y_191_);
lean_ctor_set(v___x_173_, 2, v_v_177_);
lean_ctor_set(v___x_173_, 1, v_k_176_);
lean_ctor_set(v___x_173_, 0, v___x_188_);
v___x_197_ = v___x_173_;
goto v_reusejp_196_;
}
else
{
lean_object* v_reuseFailAlloc_198_; 
v_reuseFailAlloc_198_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_198_, 0, v___x_188_);
lean_ctor_set(v_reuseFailAlloc_198_, 1, v_k_176_);
lean_ctor_set(v_reuseFailAlloc_198_, 2, v_v_177_);
lean_ctor_set(v_reuseFailAlloc_198_, 3, v___y_191_);
lean_ctor_set(v_reuseFailAlloc_198_, 4, v___x_195_);
v___x_197_ = v_reuseFailAlloc_198_;
goto v_reusejp_196_;
}
v_reusejp_196_:
{
return v___x_197_;
}
}
}
v___jp_200_:
{
lean_object* v___x_202_; lean_object* v___x_204_; 
v___x_202_ = lean_nat_add(v___x_187_, v___y_201_);
lean_dec(v___y_201_);
lean_dec(v___x_187_);
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 4, v_l_178_);
lean_ctor_set(v___x_153_, 3, v_impl_156_);
lean_ctor_set(v___x_153_, 0, v___x_202_);
v___x_204_ = v___x_153_;
goto v_reusejp_203_;
}
else
{
lean_object* v_reuseFailAlloc_208_; 
v_reuseFailAlloc_208_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_208_, 0, v___x_202_);
lean_ctor_set(v_reuseFailAlloc_208_, 1, v_k_148_);
lean_ctor_set(v_reuseFailAlloc_208_, 2, v_v_149_);
lean_ctor_set(v_reuseFailAlloc_208_, 3, v_impl_156_);
lean_ctor_set(v_reuseFailAlloc_208_, 4, v_l_178_);
v___x_204_ = v_reuseFailAlloc_208_;
goto v_reusejp_203_;
}
v_reusejp_203_:
{
lean_object* v___x_205_; 
v___x_205_ = lean_nat_add(v___x_157_, v_size_180_);
if (lean_obj_tag(v_r_179_) == 0)
{
lean_object* v_size_206_; 
v_size_206_ = lean_ctor_get(v_r_179_, 0);
lean_inc(v_size_206_);
v___y_190_ = v___x_205_;
v___y_191_ = v___x_204_;
v___y_192_ = v_size_206_;
goto v___jp_189_;
}
else
{
lean_object* v___x_207_; 
v___x_207_ = lean_unsigned_to_nat(0u);
v___y_190_ = v___x_205_;
v___y_191_ = v___x_204_;
v___y_192_ = v___x_207_;
goto v___jp_189_;
}
}
}
}
}
else
{
lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_221_; 
lean_del_object(v___x_153_);
v___x_217_ = lean_nat_add(v___x_157_, v_size_158_);
v___x_218_ = lean_nat_add(v___x_217_, v_size_159_);
lean_dec(v_size_159_);
v___x_219_ = lean_nat_add(v___x_217_, v_size_175_);
lean_dec(v___x_217_);
lean_inc_ref(v_impl_156_);
if (v_isShared_174_ == 0)
{
lean_ctor_set(v___x_173_, 4, v_l_162_);
lean_ctor_set(v___x_173_, 3, v_impl_156_);
lean_ctor_set(v___x_173_, 2, v_v_149_);
lean_ctor_set(v___x_173_, 1, v_k_148_);
lean_ctor_set(v___x_173_, 0, v___x_219_);
v___x_221_ = v___x_173_;
goto v_reusejp_220_;
}
else
{
lean_object* v_reuseFailAlloc_234_; 
v_reuseFailAlloc_234_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_234_, 0, v___x_219_);
lean_ctor_set(v_reuseFailAlloc_234_, 1, v_k_148_);
lean_ctor_set(v_reuseFailAlloc_234_, 2, v_v_149_);
lean_ctor_set(v_reuseFailAlloc_234_, 3, v_impl_156_);
lean_ctor_set(v_reuseFailAlloc_234_, 4, v_l_162_);
v___x_221_ = v_reuseFailAlloc_234_;
goto v_reusejp_220_;
}
v_reusejp_220_:
{
lean_object* v___x_223_; uint8_t v_isShared_224_; uint8_t v_isSharedCheck_228_; 
v_isSharedCheck_228_ = !lean_is_exclusive(v_impl_156_);
if (v_isSharedCheck_228_ == 0)
{
lean_object* v_unused_229_; lean_object* v_unused_230_; lean_object* v_unused_231_; lean_object* v_unused_232_; lean_object* v_unused_233_; 
v_unused_229_ = lean_ctor_get(v_impl_156_, 4);
lean_dec(v_unused_229_);
v_unused_230_ = lean_ctor_get(v_impl_156_, 3);
lean_dec(v_unused_230_);
v_unused_231_ = lean_ctor_get(v_impl_156_, 2);
lean_dec(v_unused_231_);
v_unused_232_ = lean_ctor_get(v_impl_156_, 1);
lean_dec(v_unused_232_);
v_unused_233_ = lean_ctor_get(v_impl_156_, 0);
lean_dec(v_unused_233_);
v___x_223_ = v_impl_156_;
v_isShared_224_ = v_isSharedCheck_228_;
goto v_resetjp_222_;
}
else
{
lean_dec(v_impl_156_);
v___x_223_ = lean_box(0);
v_isShared_224_ = v_isSharedCheck_228_;
goto v_resetjp_222_;
}
v_resetjp_222_:
{
lean_object* v___x_226_; 
if (v_isShared_224_ == 0)
{
lean_ctor_set(v___x_223_, 4, v_r_163_);
lean_ctor_set(v___x_223_, 3, v___x_221_);
lean_ctor_set(v___x_223_, 2, v_v_161_);
lean_ctor_set(v___x_223_, 1, v_k_160_);
lean_ctor_set(v___x_223_, 0, v___x_218_);
v___x_226_ = v___x_223_;
goto v_reusejp_225_;
}
else
{
lean_object* v_reuseFailAlloc_227_; 
v_reuseFailAlloc_227_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_227_, 0, v___x_218_);
lean_ctor_set(v_reuseFailAlloc_227_, 1, v_k_160_);
lean_ctor_set(v_reuseFailAlloc_227_, 2, v_v_161_);
lean_ctor_set(v_reuseFailAlloc_227_, 3, v___x_221_);
lean_ctor_set(v_reuseFailAlloc_227_, 4, v_r_163_);
v___x_226_ = v_reuseFailAlloc_227_;
goto v_reusejp_225_;
}
v_reusejp_225_:
{
return v___x_226_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_241_; lean_object* v___x_242_; lean_object* v___x_244_; 
v_size_241_ = lean_ctor_get(v_impl_156_, 0);
v___x_242_ = lean_nat_add(v___x_157_, v_size_241_);
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 3, v_impl_156_);
lean_ctor_set(v___x_153_, 0, v___x_242_);
v___x_244_ = v___x_153_;
goto v_reusejp_243_;
}
else
{
lean_object* v_reuseFailAlloc_245_; 
v_reuseFailAlloc_245_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_245_, 0, v___x_242_);
lean_ctor_set(v_reuseFailAlloc_245_, 1, v_k_148_);
lean_ctor_set(v_reuseFailAlloc_245_, 2, v_v_149_);
lean_ctor_set(v_reuseFailAlloc_245_, 3, v_impl_156_);
lean_ctor_set(v_reuseFailAlloc_245_, 4, v_r_151_);
v___x_244_ = v_reuseFailAlloc_245_;
goto v_reusejp_243_;
}
v_reusejp_243_:
{
return v___x_244_;
}
}
}
else
{
if (lean_obj_tag(v_r_151_) == 0)
{
lean_object* v_l_246_; 
v_l_246_ = lean_ctor_get(v_r_151_, 3);
lean_inc(v_l_246_);
if (lean_obj_tag(v_l_246_) == 0)
{
lean_object* v_r_247_; 
v_r_247_ = lean_ctor_get(v_r_151_, 4);
lean_inc(v_r_247_);
if (lean_obj_tag(v_r_247_) == 0)
{
lean_object* v_size_248_; lean_object* v_k_249_; lean_object* v_v_250_; lean_object* v___x_252_; uint8_t v_isShared_253_; uint8_t v_isSharedCheck_263_; 
v_size_248_ = lean_ctor_get(v_r_151_, 0);
v_k_249_ = lean_ctor_get(v_r_151_, 1);
v_v_250_ = lean_ctor_get(v_r_151_, 2);
v_isSharedCheck_263_ = !lean_is_exclusive(v_r_151_);
if (v_isSharedCheck_263_ == 0)
{
lean_object* v_unused_264_; lean_object* v_unused_265_; 
v_unused_264_ = lean_ctor_get(v_r_151_, 4);
lean_dec(v_unused_264_);
v_unused_265_ = lean_ctor_get(v_r_151_, 3);
lean_dec(v_unused_265_);
v___x_252_ = v_r_151_;
v_isShared_253_ = v_isSharedCheck_263_;
goto v_resetjp_251_;
}
else
{
lean_inc(v_v_250_);
lean_inc(v_k_249_);
lean_inc(v_size_248_);
lean_dec(v_r_151_);
v___x_252_ = lean_box(0);
v_isShared_253_ = v_isSharedCheck_263_;
goto v_resetjp_251_;
}
v_resetjp_251_:
{
lean_object* v_size_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_258_; 
v_size_254_ = lean_ctor_get(v_l_246_, 0);
v___x_255_ = lean_nat_add(v___x_157_, v_size_248_);
lean_dec(v_size_248_);
v___x_256_ = lean_nat_add(v___x_157_, v_size_254_);
if (v_isShared_253_ == 0)
{
lean_ctor_set(v___x_252_, 4, v_l_246_);
lean_ctor_set(v___x_252_, 3, v_impl_156_);
lean_ctor_set(v___x_252_, 2, v_v_149_);
lean_ctor_set(v___x_252_, 1, v_k_148_);
lean_ctor_set(v___x_252_, 0, v___x_256_);
v___x_258_ = v___x_252_;
goto v_reusejp_257_;
}
else
{
lean_object* v_reuseFailAlloc_262_; 
v_reuseFailAlloc_262_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_262_, 0, v___x_256_);
lean_ctor_set(v_reuseFailAlloc_262_, 1, v_k_148_);
lean_ctor_set(v_reuseFailAlloc_262_, 2, v_v_149_);
lean_ctor_set(v_reuseFailAlloc_262_, 3, v_impl_156_);
lean_ctor_set(v_reuseFailAlloc_262_, 4, v_l_246_);
v___x_258_ = v_reuseFailAlloc_262_;
goto v_reusejp_257_;
}
v_reusejp_257_:
{
lean_object* v___x_260_; 
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 4, v_r_247_);
lean_ctor_set(v___x_153_, 3, v___x_258_);
lean_ctor_set(v___x_153_, 2, v_v_250_);
lean_ctor_set(v___x_153_, 1, v_k_249_);
lean_ctor_set(v___x_153_, 0, v___x_255_);
v___x_260_ = v___x_153_;
goto v_reusejp_259_;
}
else
{
lean_object* v_reuseFailAlloc_261_; 
v_reuseFailAlloc_261_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_261_, 0, v___x_255_);
lean_ctor_set(v_reuseFailAlloc_261_, 1, v_k_249_);
lean_ctor_set(v_reuseFailAlloc_261_, 2, v_v_250_);
lean_ctor_set(v_reuseFailAlloc_261_, 3, v___x_258_);
lean_ctor_set(v_reuseFailAlloc_261_, 4, v_r_247_);
v___x_260_ = v_reuseFailAlloc_261_;
goto v_reusejp_259_;
}
v_reusejp_259_:
{
return v___x_260_;
}
}
}
}
else
{
lean_object* v_k_266_; lean_object* v_v_267_; lean_object* v___x_269_; uint8_t v_isShared_270_; uint8_t v_isSharedCheck_290_; 
v_k_266_ = lean_ctor_get(v_r_151_, 1);
v_v_267_ = lean_ctor_get(v_r_151_, 2);
v_isSharedCheck_290_ = !lean_is_exclusive(v_r_151_);
if (v_isSharedCheck_290_ == 0)
{
lean_object* v_unused_291_; lean_object* v_unused_292_; lean_object* v_unused_293_; 
v_unused_291_ = lean_ctor_get(v_r_151_, 4);
lean_dec(v_unused_291_);
v_unused_292_ = lean_ctor_get(v_r_151_, 3);
lean_dec(v_unused_292_);
v_unused_293_ = lean_ctor_get(v_r_151_, 0);
lean_dec(v_unused_293_);
v___x_269_ = v_r_151_;
v_isShared_270_ = v_isSharedCheck_290_;
goto v_resetjp_268_;
}
else
{
lean_inc(v_v_267_);
lean_inc(v_k_266_);
lean_dec(v_r_151_);
v___x_269_ = lean_box(0);
v_isShared_270_ = v_isSharedCheck_290_;
goto v_resetjp_268_;
}
v_resetjp_268_:
{
lean_object* v_k_271_; lean_object* v_v_272_; lean_object* v___x_274_; uint8_t v_isShared_275_; uint8_t v_isSharedCheck_286_; 
v_k_271_ = lean_ctor_get(v_l_246_, 1);
v_v_272_ = lean_ctor_get(v_l_246_, 2);
v_isSharedCheck_286_ = !lean_is_exclusive(v_l_246_);
if (v_isSharedCheck_286_ == 0)
{
lean_object* v_unused_287_; lean_object* v_unused_288_; lean_object* v_unused_289_; 
v_unused_287_ = lean_ctor_get(v_l_246_, 4);
lean_dec(v_unused_287_);
v_unused_288_ = lean_ctor_get(v_l_246_, 3);
lean_dec(v_unused_288_);
v_unused_289_ = lean_ctor_get(v_l_246_, 0);
lean_dec(v_unused_289_);
v___x_274_ = v_l_246_;
v_isShared_275_ = v_isSharedCheck_286_;
goto v_resetjp_273_;
}
else
{
lean_inc(v_v_272_);
lean_inc(v_k_271_);
lean_dec(v_l_246_);
v___x_274_ = lean_box(0);
v_isShared_275_ = v_isSharedCheck_286_;
goto v_resetjp_273_;
}
v_resetjp_273_:
{
lean_object* v___x_276_; lean_object* v___x_278_; 
v___x_276_ = lean_unsigned_to_nat(3u);
if (v_isShared_275_ == 0)
{
lean_ctor_set(v___x_274_, 4, v_r_247_);
lean_ctor_set(v___x_274_, 3, v_r_247_);
lean_ctor_set(v___x_274_, 2, v_v_149_);
lean_ctor_set(v___x_274_, 1, v_k_148_);
lean_ctor_set(v___x_274_, 0, v___x_157_);
v___x_278_ = v___x_274_;
goto v_reusejp_277_;
}
else
{
lean_object* v_reuseFailAlloc_285_; 
v_reuseFailAlloc_285_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_285_, 0, v___x_157_);
lean_ctor_set(v_reuseFailAlloc_285_, 1, v_k_148_);
lean_ctor_set(v_reuseFailAlloc_285_, 2, v_v_149_);
lean_ctor_set(v_reuseFailAlloc_285_, 3, v_r_247_);
lean_ctor_set(v_reuseFailAlloc_285_, 4, v_r_247_);
v___x_278_ = v_reuseFailAlloc_285_;
goto v_reusejp_277_;
}
v_reusejp_277_:
{
lean_object* v___x_280_; 
if (v_isShared_270_ == 0)
{
lean_ctor_set(v___x_269_, 3, v_r_247_);
lean_ctor_set(v___x_269_, 0, v___x_157_);
v___x_280_ = v___x_269_;
goto v_reusejp_279_;
}
else
{
lean_object* v_reuseFailAlloc_284_; 
v_reuseFailAlloc_284_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_284_, 0, v___x_157_);
lean_ctor_set(v_reuseFailAlloc_284_, 1, v_k_266_);
lean_ctor_set(v_reuseFailAlloc_284_, 2, v_v_267_);
lean_ctor_set(v_reuseFailAlloc_284_, 3, v_r_247_);
lean_ctor_set(v_reuseFailAlloc_284_, 4, v_r_247_);
v___x_280_ = v_reuseFailAlloc_284_;
goto v_reusejp_279_;
}
v_reusejp_279_:
{
lean_object* v___x_282_; 
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 4, v___x_280_);
lean_ctor_set(v___x_153_, 3, v___x_278_);
lean_ctor_set(v___x_153_, 2, v_v_272_);
lean_ctor_set(v___x_153_, 1, v_k_271_);
lean_ctor_set(v___x_153_, 0, v___x_276_);
v___x_282_ = v___x_153_;
goto v_reusejp_281_;
}
else
{
lean_object* v_reuseFailAlloc_283_; 
v_reuseFailAlloc_283_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_283_, 0, v___x_276_);
lean_ctor_set(v_reuseFailAlloc_283_, 1, v_k_271_);
lean_ctor_set(v_reuseFailAlloc_283_, 2, v_v_272_);
lean_ctor_set(v_reuseFailAlloc_283_, 3, v___x_278_);
lean_ctor_set(v_reuseFailAlloc_283_, 4, v___x_280_);
v___x_282_ = v_reuseFailAlloc_283_;
goto v_reusejp_281_;
}
v_reusejp_281_:
{
return v___x_282_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_294_; 
v_r_294_ = lean_ctor_get(v_r_151_, 4);
lean_inc(v_r_294_);
if (lean_obj_tag(v_r_294_) == 0)
{
lean_object* v_k_295_; lean_object* v_v_296_; lean_object* v___x_298_; uint8_t v_isShared_299_; uint8_t v_isSharedCheck_307_; 
v_k_295_ = lean_ctor_get(v_r_151_, 1);
v_v_296_ = lean_ctor_get(v_r_151_, 2);
v_isSharedCheck_307_ = !lean_is_exclusive(v_r_151_);
if (v_isSharedCheck_307_ == 0)
{
lean_object* v_unused_308_; lean_object* v_unused_309_; lean_object* v_unused_310_; 
v_unused_308_ = lean_ctor_get(v_r_151_, 4);
lean_dec(v_unused_308_);
v_unused_309_ = lean_ctor_get(v_r_151_, 3);
lean_dec(v_unused_309_);
v_unused_310_ = lean_ctor_get(v_r_151_, 0);
lean_dec(v_unused_310_);
v___x_298_ = v_r_151_;
v_isShared_299_ = v_isSharedCheck_307_;
goto v_resetjp_297_;
}
else
{
lean_inc(v_v_296_);
lean_inc(v_k_295_);
lean_dec(v_r_151_);
v___x_298_ = lean_box(0);
v_isShared_299_ = v_isSharedCheck_307_;
goto v_resetjp_297_;
}
v_resetjp_297_:
{
lean_object* v___x_300_; lean_object* v___x_302_; 
v___x_300_ = lean_unsigned_to_nat(3u);
if (v_isShared_299_ == 0)
{
lean_ctor_set(v___x_298_, 4, v_l_246_);
lean_ctor_set(v___x_298_, 2, v_v_149_);
lean_ctor_set(v___x_298_, 1, v_k_148_);
lean_ctor_set(v___x_298_, 0, v___x_157_);
v___x_302_ = v___x_298_;
goto v_reusejp_301_;
}
else
{
lean_object* v_reuseFailAlloc_306_; 
v_reuseFailAlloc_306_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_306_, 0, v___x_157_);
lean_ctor_set(v_reuseFailAlloc_306_, 1, v_k_148_);
lean_ctor_set(v_reuseFailAlloc_306_, 2, v_v_149_);
lean_ctor_set(v_reuseFailAlloc_306_, 3, v_l_246_);
lean_ctor_set(v_reuseFailAlloc_306_, 4, v_l_246_);
v___x_302_ = v_reuseFailAlloc_306_;
goto v_reusejp_301_;
}
v_reusejp_301_:
{
lean_object* v___x_304_; 
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 4, v_r_294_);
lean_ctor_set(v___x_153_, 3, v___x_302_);
lean_ctor_set(v___x_153_, 2, v_v_296_);
lean_ctor_set(v___x_153_, 1, v_k_295_);
lean_ctor_set(v___x_153_, 0, v___x_300_);
v___x_304_ = v___x_153_;
goto v_reusejp_303_;
}
else
{
lean_object* v_reuseFailAlloc_305_; 
v_reuseFailAlloc_305_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_305_, 0, v___x_300_);
lean_ctor_set(v_reuseFailAlloc_305_, 1, v_k_295_);
lean_ctor_set(v_reuseFailAlloc_305_, 2, v_v_296_);
lean_ctor_set(v_reuseFailAlloc_305_, 3, v___x_302_);
lean_ctor_set(v_reuseFailAlloc_305_, 4, v_r_294_);
v___x_304_ = v_reuseFailAlloc_305_;
goto v_reusejp_303_;
}
v_reusejp_303_:
{
return v___x_304_;
}
}
}
}
else
{
lean_object* v_size_311_; lean_object* v_k_312_; lean_object* v_v_313_; lean_object* v___x_315_; uint8_t v_isShared_316_; uint8_t v_isSharedCheck_324_; 
v_size_311_ = lean_ctor_get(v_r_151_, 0);
v_k_312_ = lean_ctor_get(v_r_151_, 1);
v_v_313_ = lean_ctor_get(v_r_151_, 2);
v_isSharedCheck_324_ = !lean_is_exclusive(v_r_151_);
if (v_isSharedCheck_324_ == 0)
{
lean_object* v_unused_325_; lean_object* v_unused_326_; 
v_unused_325_ = lean_ctor_get(v_r_151_, 4);
lean_dec(v_unused_325_);
v_unused_326_ = lean_ctor_get(v_r_151_, 3);
lean_dec(v_unused_326_);
v___x_315_ = v_r_151_;
v_isShared_316_ = v_isSharedCheck_324_;
goto v_resetjp_314_;
}
else
{
lean_inc(v_v_313_);
lean_inc(v_k_312_);
lean_inc(v_size_311_);
lean_dec(v_r_151_);
v___x_315_ = lean_box(0);
v_isShared_316_ = v_isSharedCheck_324_;
goto v_resetjp_314_;
}
v_resetjp_314_:
{
lean_object* v___x_318_; 
if (v_isShared_316_ == 0)
{
lean_ctor_set(v___x_315_, 3, v_r_294_);
v___x_318_ = v___x_315_;
goto v_reusejp_317_;
}
else
{
lean_object* v_reuseFailAlloc_323_; 
v_reuseFailAlloc_323_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_323_, 0, v_size_311_);
lean_ctor_set(v_reuseFailAlloc_323_, 1, v_k_312_);
lean_ctor_set(v_reuseFailAlloc_323_, 2, v_v_313_);
lean_ctor_set(v_reuseFailAlloc_323_, 3, v_r_294_);
lean_ctor_set(v_reuseFailAlloc_323_, 4, v_r_294_);
v___x_318_ = v_reuseFailAlloc_323_;
goto v_reusejp_317_;
}
v_reusejp_317_:
{
lean_object* v___x_319_; lean_object* v___x_321_; 
v___x_319_ = lean_unsigned_to_nat(2u);
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 4, v___x_318_);
lean_ctor_set(v___x_153_, 3, v_r_294_);
lean_ctor_set(v___x_153_, 0, v___x_319_);
v___x_321_ = v___x_153_;
goto v_reusejp_320_;
}
else
{
lean_object* v_reuseFailAlloc_322_; 
v_reuseFailAlloc_322_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_322_, 0, v___x_319_);
lean_ctor_set(v_reuseFailAlloc_322_, 1, v_k_148_);
lean_ctor_set(v_reuseFailAlloc_322_, 2, v_v_149_);
lean_ctor_set(v_reuseFailAlloc_322_, 3, v_r_294_);
lean_ctor_set(v_reuseFailAlloc_322_, 4, v___x_318_);
v___x_321_ = v_reuseFailAlloc_322_;
goto v_reusejp_320_;
}
v_reusejp_320_:
{
return v___x_321_;
}
}
}
}
}
}
else
{
lean_object* v___x_328_; 
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 3, v_r_151_);
lean_ctor_set(v___x_153_, 0, v___x_157_);
v___x_328_ = v___x_153_;
goto v_reusejp_327_;
}
else
{
lean_object* v_reuseFailAlloc_329_; 
v_reuseFailAlloc_329_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_329_, 0, v___x_157_);
lean_ctor_set(v_reuseFailAlloc_329_, 1, v_k_148_);
lean_ctor_set(v_reuseFailAlloc_329_, 2, v_v_149_);
lean_ctor_set(v_reuseFailAlloc_329_, 3, v_r_151_);
lean_ctor_set(v_reuseFailAlloc_329_, 4, v_r_151_);
v___x_328_ = v_reuseFailAlloc_329_;
goto v_reusejp_327_;
}
v_reusejp_327_:
{
return v___x_328_;
}
}
}
}
case 1:
{
lean_del_object(v___x_153_);
lean_dec(v_v_149_);
lean_dec(v_k_148_);
if (lean_obj_tag(v_l_150_) == 0)
{
if (lean_obj_tag(v_r_151_) == 0)
{
lean_object* v_size_330_; lean_object* v_k_331_; lean_object* v_v_332_; lean_object* v_l_333_; lean_object* v_r_334_; lean_object* v_size_335_; lean_object* v_k_336_; lean_object* v_v_337_; lean_object* v_l_338_; lean_object* v_r_339_; lean_object* v___x_340_; uint8_t v___x_341_; 
v_size_330_ = lean_ctor_get(v_l_150_, 0);
v_k_331_ = lean_ctor_get(v_l_150_, 1);
v_v_332_ = lean_ctor_get(v_l_150_, 2);
v_l_333_ = lean_ctor_get(v_l_150_, 3);
v_r_334_ = lean_ctor_get(v_l_150_, 4);
lean_inc(v_r_334_);
v_size_335_ = lean_ctor_get(v_r_151_, 0);
v_k_336_ = lean_ctor_get(v_r_151_, 1);
v_v_337_ = lean_ctor_get(v_r_151_, 2);
v_l_338_ = lean_ctor_get(v_r_151_, 3);
lean_inc(v_l_338_);
v_r_339_ = lean_ctor_get(v_r_151_, 4);
v___x_340_ = lean_unsigned_to_nat(1u);
v___x_341_ = lean_nat_dec_lt(v_size_330_, v_size_335_);
if (v___x_341_ == 0)
{
lean_object* v___x_343_; uint8_t v_isShared_344_; uint8_t v_isSharedCheck_477_; 
lean_inc(v_l_333_);
lean_inc(v_v_332_);
lean_inc(v_k_331_);
v_isSharedCheck_477_ = !lean_is_exclusive(v_l_150_);
if (v_isSharedCheck_477_ == 0)
{
lean_object* v_unused_478_; lean_object* v_unused_479_; lean_object* v_unused_480_; lean_object* v_unused_481_; lean_object* v_unused_482_; 
v_unused_478_ = lean_ctor_get(v_l_150_, 4);
lean_dec(v_unused_478_);
v_unused_479_ = lean_ctor_get(v_l_150_, 3);
lean_dec(v_unused_479_);
v_unused_480_ = lean_ctor_get(v_l_150_, 2);
lean_dec(v_unused_480_);
v_unused_481_ = lean_ctor_get(v_l_150_, 1);
lean_dec(v_unused_481_);
v_unused_482_ = lean_ctor_get(v_l_150_, 0);
lean_dec(v_unused_482_);
v___x_343_ = v_l_150_;
v_isShared_344_ = v_isSharedCheck_477_;
goto v_resetjp_342_;
}
else
{
lean_dec(v_l_150_);
v___x_343_ = lean_box(0);
v_isShared_344_ = v_isSharedCheck_477_;
goto v_resetjp_342_;
}
v_resetjp_342_:
{
lean_object* v___x_345_; lean_object* v_tree_346_; 
v___x_345_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_331_, v_v_332_, v_l_333_, v_r_334_);
v_tree_346_ = lean_ctor_get(v___x_345_, 2);
if (lean_obj_tag(v_tree_346_) == 0)
{
lean_object* v_k_347_; lean_object* v_v_348_; lean_object* v_size_349_; lean_object* v___x_350_; lean_object* v___x_351_; uint8_t v___x_352_; 
lean_inc_ref(v_tree_346_);
v_k_347_ = lean_ctor_get(v___x_345_, 0);
lean_inc(v_k_347_);
v_v_348_ = lean_ctor_get(v___x_345_, 1);
lean_inc(v_v_348_);
lean_dec_ref(v___x_345_);
v_size_349_ = lean_ctor_get(v_tree_346_, 0);
v___x_350_ = lean_unsigned_to_nat(3u);
v___x_351_ = lean_nat_mul(v___x_350_, v_size_349_);
v___x_352_ = lean_nat_dec_lt(v___x_351_, v_size_335_);
lean_dec(v___x_351_);
if (v___x_352_ == 0)
{
lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_356_; 
lean_dec(v_l_338_);
v___x_353_ = lean_nat_add(v___x_340_, v_size_349_);
v___x_354_ = lean_nat_add(v___x_353_, v_size_335_);
lean_dec(v___x_353_);
if (v_isShared_344_ == 0)
{
lean_ctor_set(v___x_343_, 4, v_r_151_);
lean_ctor_set(v___x_343_, 3, v_tree_346_);
lean_ctor_set(v___x_343_, 2, v_v_348_);
lean_ctor_set(v___x_343_, 1, v_k_347_);
lean_ctor_set(v___x_343_, 0, v___x_354_);
v___x_356_ = v___x_343_;
goto v_reusejp_355_;
}
else
{
lean_object* v_reuseFailAlloc_357_; 
v_reuseFailAlloc_357_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_357_, 0, v___x_354_);
lean_ctor_set(v_reuseFailAlloc_357_, 1, v_k_347_);
lean_ctor_set(v_reuseFailAlloc_357_, 2, v_v_348_);
lean_ctor_set(v_reuseFailAlloc_357_, 3, v_tree_346_);
lean_ctor_set(v_reuseFailAlloc_357_, 4, v_r_151_);
v___x_356_ = v_reuseFailAlloc_357_;
goto v_reusejp_355_;
}
v_reusejp_355_:
{
return v___x_356_;
}
}
else
{
lean_object* v___x_359_; uint8_t v_isShared_360_; uint8_t v_isSharedCheck_412_; 
lean_inc(v_r_339_);
lean_inc(v_v_337_);
lean_inc(v_k_336_);
lean_inc(v_size_335_);
v_isSharedCheck_412_ = !lean_is_exclusive(v_r_151_);
if (v_isSharedCheck_412_ == 0)
{
lean_object* v_unused_413_; lean_object* v_unused_414_; lean_object* v_unused_415_; lean_object* v_unused_416_; lean_object* v_unused_417_; 
v_unused_413_ = lean_ctor_get(v_r_151_, 4);
lean_dec(v_unused_413_);
v_unused_414_ = lean_ctor_get(v_r_151_, 3);
lean_dec(v_unused_414_);
v_unused_415_ = lean_ctor_get(v_r_151_, 2);
lean_dec(v_unused_415_);
v_unused_416_ = lean_ctor_get(v_r_151_, 1);
lean_dec(v_unused_416_);
v_unused_417_ = lean_ctor_get(v_r_151_, 0);
lean_dec(v_unused_417_);
v___x_359_ = v_r_151_;
v_isShared_360_ = v_isSharedCheck_412_;
goto v_resetjp_358_;
}
else
{
lean_dec(v_r_151_);
v___x_359_ = lean_box(0);
v_isShared_360_ = v_isSharedCheck_412_;
goto v_resetjp_358_;
}
v_resetjp_358_:
{
lean_object* v_size_361_; lean_object* v_k_362_; lean_object* v_v_363_; lean_object* v_l_364_; lean_object* v_r_365_; lean_object* v_size_366_; lean_object* v___x_367_; lean_object* v___x_368_; uint8_t v___x_369_; 
v_size_361_ = lean_ctor_get(v_l_338_, 0);
v_k_362_ = lean_ctor_get(v_l_338_, 1);
v_v_363_ = lean_ctor_get(v_l_338_, 2);
v_l_364_ = lean_ctor_get(v_l_338_, 3);
v_r_365_ = lean_ctor_get(v_l_338_, 4);
v_size_366_ = lean_ctor_get(v_r_339_, 0);
v___x_367_ = lean_unsigned_to_nat(2u);
v___x_368_ = lean_nat_mul(v___x_367_, v_size_366_);
v___x_369_ = lean_nat_dec_lt(v_size_361_, v___x_368_);
lean_dec(v___x_368_);
if (v___x_369_ == 0)
{
lean_object* v___x_371_; uint8_t v_isShared_372_; uint8_t v_isSharedCheck_397_; 
lean_inc(v_r_365_);
lean_inc(v_l_364_);
lean_inc(v_v_363_);
lean_inc(v_k_362_);
v_isSharedCheck_397_ = !lean_is_exclusive(v_l_338_);
if (v_isSharedCheck_397_ == 0)
{
lean_object* v_unused_398_; lean_object* v_unused_399_; lean_object* v_unused_400_; lean_object* v_unused_401_; lean_object* v_unused_402_; 
v_unused_398_ = lean_ctor_get(v_l_338_, 4);
lean_dec(v_unused_398_);
v_unused_399_ = lean_ctor_get(v_l_338_, 3);
lean_dec(v_unused_399_);
v_unused_400_ = lean_ctor_get(v_l_338_, 2);
lean_dec(v_unused_400_);
v_unused_401_ = lean_ctor_get(v_l_338_, 1);
lean_dec(v_unused_401_);
v_unused_402_ = lean_ctor_get(v_l_338_, 0);
lean_dec(v_unused_402_);
v___x_371_ = v_l_338_;
v_isShared_372_ = v_isSharedCheck_397_;
goto v_resetjp_370_;
}
else
{
lean_dec(v_l_338_);
v___x_371_ = lean_box(0);
v_isShared_372_ = v_isSharedCheck_397_;
goto v_resetjp_370_;
}
v_resetjp_370_:
{
lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___y_376_; lean_object* v___y_377_; lean_object* v___y_378_; lean_object* v___y_387_; 
v___x_373_ = lean_nat_add(v___x_340_, v_size_349_);
v___x_374_ = lean_nat_add(v___x_373_, v_size_335_);
lean_dec(v_size_335_);
if (lean_obj_tag(v_l_364_) == 0)
{
lean_object* v_size_395_; 
v_size_395_ = lean_ctor_get(v_l_364_, 0);
lean_inc(v_size_395_);
v___y_387_ = v_size_395_;
goto v___jp_386_;
}
else
{
lean_object* v___x_396_; 
v___x_396_ = lean_unsigned_to_nat(0u);
v___y_387_ = v___x_396_;
goto v___jp_386_;
}
v___jp_375_:
{
lean_object* v___x_379_; lean_object* v___x_381_; 
v___x_379_ = lean_nat_add(v___y_376_, v___y_378_);
lean_dec(v___y_378_);
lean_dec(v___y_376_);
if (v_isShared_372_ == 0)
{
lean_ctor_set(v___x_371_, 4, v_r_339_);
lean_ctor_set(v___x_371_, 3, v_r_365_);
lean_ctor_set(v___x_371_, 2, v_v_337_);
lean_ctor_set(v___x_371_, 1, v_k_336_);
lean_ctor_set(v___x_371_, 0, v___x_379_);
v___x_381_ = v___x_371_;
goto v_reusejp_380_;
}
else
{
lean_object* v_reuseFailAlloc_385_; 
v_reuseFailAlloc_385_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_385_, 0, v___x_379_);
lean_ctor_set(v_reuseFailAlloc_385_, 1, v_k_336_);
lean_ctor_set(v_reuseFailAlloc_385_, 2, v_v_337_);
lean_ctor_set(v_reuseFailAlloc_385_, 3, v_r_365_);
lean_ctor_set(v_reuseFailAlloc_385_, 4, v_r_339_);
v___x_381_ = v_reuseFailAlloc_385_;
goto v_reusejp_380_;
}
v_reusejp_380_:
{
lean_object* v___x_383_; 
if (v_isShared_360_ == 0)
{
lean_ctor_set(v___x_359_, 4, v___x_381_);
lean_ctor_set(v___x_359_, 3, v___y_377_);
lean_ctor_set(v___x_359_, 2, v_v_363_);
lean_ctor_set(v___x_359_, 1, v_k_362_);
lean_ctor_set(v___x_359_, 0, v___x_374_);
v___x_383_ = v___x_359_;
goto v_reusejp_382_;
}
else
{
lean_object* v_reuseFailAlloc_384_; 
v_reuseFailAlloc_384_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_384_, 0, v___x_374_);
lean_ctor_set(v_reuseFailAlloc_384_, 1, v_k_362_);
lean_ctor_set(v_reuseFailAlloc_384_, 2, v_v_363_);
lean_ctor_set(v_reuseFailAlloc_384_, 3, v___y_377_);
lean_ctor_set(v_reuseFailAlloc_384_, 4, v___x_381_);
v___x_383_ = v_reuseFailAlloc_384_;
goto v_reusejp_382_;
}
v_reusejp_382_:
{
return v___x_383_;
}
}
}
v___jp_386_:
{
lean_object* v___x_388_; lean_object* v___x_390_; 
v___x_388_ = lean_nat_add(v___x_373_, v___y_387_);
lean_dec(v___y_387_);
lean_dec(v___x_373_);
if (v_isShared_344_ == 0)
{
lean_ctor_set(v___x_343_, 4, v_l_364_);
lean_ctor_set(v___x_343_, 3, v_tree_346_);
lean_ctor_set(v___x_343_, 2, v_v_348_);
lean_ctor_set(v___x_343_, 1, v_k_347_);
lean_ctor_set(v___x_343_, 0, v___x_388_);
v___x_390_ = v___x_343_;
goto v_reusejp_389_;
}
else
{
lean_object* v_reuseFailAlloc_394_; 
v_reuseFailAlloc_394_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_394_, 0, v___x_388_);
lean_ctor_set(v_reuseFailAlloc_394_, 1, v_k_347_);
lean_ctor_set(v_reuseFailAlloc_394_, 2, v_v_348_);
lean_ctor_set(v_reuseFailAlloc_394_, 3, v_tree_346_);
lean_ctor_set(v_reuseFailAlloc_394_, 4, v_l_364_);
v___x_390_ = v_reuseFailAlloc_394_;
goto v_reusejp_389_;
}
v_reusejp_389_:
{
lean_object* v___x_391_; 
v___x_391_ = lean_nat_add(v___x_340_, v_size_366_);
if (lean_obj_tag(v_r_365_) == 0)
{
lean_object* v_size_392_; 
v_size_392_ = lean_ctor_get(v_r_365_, 0);
lean_inc(v_size_392_);
v___y_376_ = v___x_391_;
v___y_377_ = v___x_390_;
v___y_378_ = v_size_392_;
goto v___jp_375_;
}
else
{
lean_object* v___x_393_; 
v___x_393_ = lean_unsigned_to_nat(0u);
v___y_376_ = v___x_391_;
v___y_377_ = v___x_390_;
v___y_378_ = v___x_393_;
goto v___jp_375_;
}
}
}
}
}
else
{
lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_407_; 
v___x_403_ = lean_nat_add(v___x_340_, v_size_349_);
v___x_404_ = lean_nat_add(v___x_403_, v_size_335_);
lean_dec(v_size_335_);
v___x_405_ = lean_nat_add(v___x_403_, v_size_361_);
lean_dec(v___x_403_);
if (v_isShared_360_ == 0)
{
lean_ctor_set(v___x_359_, 4, v_l_338_);
lean_ctor_set(v___x_359_, 3, v_tree_346_);
lean_ctor_set(v___x_359_, 2, v_v_348_);
lean_ctor_set(v___x_359_, 1, v_k_347_);
lean_ctor_set(v___x_359_, 0, v___x_405_);
v___x_407_ = v___x_359_;
goto v_reusejp_406_;
}
else
{
lean_object* v_reuseFailAlloc_411_; 
v_reuseFailAlloc_411_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_411_, 0, v___x_405_);
lean_ctor_set(v_reuseFailAlloc_411_, 1, v_k_347_);
lean_ctor_set(v_reuseFailAlloc_411_, 2, v_v_348_);
lean_ctor_set(v_reuseFailAlloc_411_, 3, v_tree_346_);
lean_ctor_set(v_reuseFailAlloc_411_, 4, v_l_338_);
v___x_407_ = v_reuseFailAlloc_411_;
goto v_reusejp_406_;
}
v_reusejp_406_:
{
lean_object* v___x_409_; 
if (v_isShared_344_ == 0)
{
lean_ctor_set(v___x_343_, 4, v_r_339_);
lean_ctor_set(v___x_343_, 3, v___x_407_);
lean_ctor_set(v___x_343_, 2, v_v_337_);
lean_ctor_set(v___x_343_, 1, v_k_336_);
lean_ctor_set(v___x_343_, 0, v___x_404_);
v___x_409_ = v___x_343_;
goto v_reusejp_408_;
}
else
{
lean_object* v_reuseFailAlloc_410_; 
v_reuseFailAlloc_410_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_410_, 0, v___x_404_);
lean_ctor_set(v_reuseFailAlloc_410_, 1, v_k_336_);
lean_ctor_set(v_reuseFailAlloc_410_, 2, v_v_337_);
lean_ctor_set(v_reuseFailAlloc_410_, 3, v___x_407_);
lean_ctor_set(v_reuseFailAlloc_410_, 4, v_r_339_);
v___x_409_ = v_reuseFailAlloc_410_;
goto v_reusejp_408_;
}
v_reusejp_408_:
{
return v___x_409_;
}
}
}
}
}
}
else
{
lean_object* v___x_419_; uint8_t v_isShared_420_; uint8_t v_isSharedCheck_471_; 
lean_inc(v_r_339_);
lean_inc(v_v_337_);
lean_inc(v_k_336_);
lean_inc(v_size_335_);
v_isSharedCheck_471_ = !lean_is_exclusive(v_r_151_);
if (v_isSharedCheck_471_ == 0)
{
lean_object* v_unused_472_; lean_object* v_unused_473_; lean_object* v_unused_474_; lean_object* v_unused_475_; lean_object* v_unused_476_; 
v_unused_472_ = lean_ctor_get(v_r_151_, 4);
lean_dec(v_unused_472_);
v_unused_473_ = lean_ctor_get(v_r_151_, 3);
lean_dec(v_unused_473_);
v_unused_474_ = lean_ctor_get(v_r_151_, 2);
lean_dec(v_unused_474_);
v_unused_475_ = lean_ctor_get(v_r_151_, 1);
lean_dec(v_unused_475_);
v_unused_476_ = lean_ctor_get(v_r_151_, 0);
lean_dec(v_unused_476_);
v___x_419_ = v_r_151_;
v_isShared_420_ = v_isSharedCheck_471_;
goto v_resetjp_418_;
}
else
{
lean_dec(v_r_151_);
v___x_419_ = lean_box(0);
v_isShared_420_ = v_isSharedCheck_471_;
goto v_resetjp_418_;
}
v_resetjp_418_:
{
if (lean_obj_tag(v_l_338_) == 0)
{
if (lean_obj_tag(v_r_339_) == 0)
{
lean_object* v_k_421_; lean_object* v_v_422_; lean_object* v_size_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_427_; 
lean_inc(v_tree_346_);
v_k_421_ = lean_ctor_get(v___x_345_, 0);
lean_inc(v_k_421_);
v_v_422_ = lean_ctor_get(v___x_345_, 1);
lean_inc(v_v_422_);
lean_dec_ref(v___x_345_);
v_size_423_ = lean_ctor_get(v_l_338_, 0);
v___x_424_ = lean_nat_add(v___x_340_, v_size_335_);
lean_dec(v_size_335_);
v___x_425_ = lean_nat_add(v___x_340_, v_size_423_);
if (v_isShared_420_ == 0)
{
lean_ctor_set(v___x_419_, 4, v_l_338_);
lean_ctor_set(v___x_419_, 3, v_tree_346_);
lean_ctor_set(v___x_419_, 2, v_v_422_);
lean_ctor_set(v___x_419_, 1, v_k_421_);
lean_ctor_set(v___x_419_, 0, v___x_425_);
v___x_427_ = v___x_419_;
goto v_reusejp_426_;
}
else
{
lean_object* v_reuseFailAlloc_431_; 
v_reuseFailAlloc_431_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_431_, 0, v___x_425_);
lean_ctor_set(v_reuseFailAlloc_431_, 1, v_k_421_);
lean_ctor_set(v_reuseFailAlloc_431_, 2, v_v_422_);
lean_ctor_set(v_reuseFailAlloc_431_, 3, v_tree_346_);
lean_ctor_set(v_reuseFailAlloc_431_, 4, v_l_338_);
v___x_427_ = v_reuseFailAlloc_431_;
goto v_reusejp_426_;
}
v_reusejp_426_:
{
lean_object* v___x_429_; 
if (v_isShared_344_ == 0)
{
lean_ctor_set(v___x_343_, 4, v_r_339_);
lean_ctor_set(v___x_343_, 3, v___x_427_);
lean_ctor_set(v___x_343_, 2, v_v_337_);
lean_ctor_set(v___x_343_, 1, v_k_336_);
lean_ctor_set(v___x_343_, 0, v___x_424_);
v___x_429_ = v___x_343_;
goto v_reusejp_428_;
}
else
{
lean_object* v_reuseFailAlloc_430_; 
v_reuseFailAlloc_430_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_430_, 0, v___x_424_);
lean_ctor_set(v_reuseFailAlloc_430_, 1, v_k_336_);
lean_ctor_set(v_reuseFailAlloc_430_, 2, v_v_337_);
lean_ctor_set(v_reuseFailAlloc_430_, 3, v___x_427_);
lean_ctor_set(v_reuseFailAlloc_430_, 4, v_r_339_);
v___x_429_ = v_reuseFailAlloc_430_;
goto v_reusejp_428_;
}
v_reusejp_428_:
{
return v___x_429_;
}
}
}
else
{
lean_object* v_k_432_; lean_object* v_v_433_; lean_object* v_k_434_; lean_object* v_v_435_; lean_object* v___x_437_; uint8_t v_isShared_438_; uint8_t v_isSharedCheck_449_; 
lean_dec(v_size_335_);
v_k_432_ = lean_ctor_get(v___x_345_, 0);
lean_inc(v_k_432_);
v_v_433_ = lean_ctor_get(v___x_345_, 1);
lean_inc(v_v_433_);
lean_dec_ref(v___x_345_);
v_k_434_ = lean_ctor_get(v_l_338_, 1);
v_v_435_ = lean_ctor_get(v_l_338_, 2);
v_isSharedCheck_449_ = !lean_is_exclusive(v_l_338_);
if (v_isSharedCheck_449_ == 0)
{
lean_object* v_unused_450_; lean_object* v_unused_451_; lean_object* v_unused_452_; 
v_unused_450_ = lean_ctor_get(v_l_338_, 4);
lean_dec(v_unused_450_);
v_unused_451_ = lean_ctor_get(v_l_338_, 3);
lean_dec(v_unused_451_);
v_unused_452_ = lean_ctor_get(v_l_338_, 0);
lean_dec(v_unused_452_);
v___x_437_ = v_l_338_;
v_isShared_438_ = v_isSharedCheck_449_;
goto v_resetjp_436_;
}
else
{
lean_inc(v_v_435_);
lean_inc(v_k_434_);
lean_dec(v_l_338_);
v___x_437_ = lean_box(0);
v_isShared_438_ = v_isSharedCheck_449_;
goto v_resetjp_436_;
}
v_resetjp_436_:
{
lean_object* v___x_439_; lean_object* v___x_441_; 
v___x_439_ = lean_unsigned_to_nat(3u);
if (v_isShared_438_ == 0)
{
lean_ctor_set(v___x_437_, 4, v_r_339_);
lean_ctor_set(v___x_437_, 3, v_r_339_);
lean_ctor_set(v___x_437_, 2, v_v_433_);
lean_ctor_set(v___x_437_, 1, v_k_432_);
lean_ctor_set(v___x_437_, 0, v___x_340_);
v___x_441_ = v___x_437_;
goto v_reusejp_440_;
}
else
{
lean_object* v_reuseFailAlloc_448_; 
v_reuseFailAlloc_448_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_448_, 0, v___x_340_);
lean_ctor_set(v_reuseFailAlloc_448_, 1, v_k_432_);
lean_ctor_set(v_reuseFailAlloc_448_, 2, v_v_433_);
lean_ctor_set(v_reuseFailAlloc_448_, 3, v_r_339_);
lean_ctor_set(v_reuseFailAlloc_448_, 4, v_r_339_);
v___x_441_ = v_reuseFailAlloc_448_;
goto v_reusejp_440_;
}
v_reusejp_440_:
{
lean_object* v___x_443_; 
if (v_isShared_420_ == 0)
{
lean_ctor_set(v___x_419_, 3, v_r_339_);
lean_ctor_set(v___x_419_, 0, v___x_340_);
v___x_443_ = v___x_419_;
goto v_reusejp_442_;
}
else
{
lean_object* v_reuseFailAlloc_447_; 
v_reuseFailAlloc_447_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_447_, 0, v___x_340_);
lean_ctor_set(v_reuseFailAlloc_447_, 1, v_k_336_);
lean_ctor_set(v_reuseFailAlloc_447_, 2, v_v_337_);
lean_ctor_set(v_reuseFailAlloc_447_, 3, v_r_339_);
lean_ctor_set(v_reuseFailAlloc_447_, 4, v_r_339_);
v___x_443_ = v_reuseFailAlloc_447_;
goto v_reusejp_442_;
}
v_reusejp_442_:
{
lean_object* v___x_445_; 
if (v_isShared_344_ == 0)
{
lean_ctor_set(v___x_343_, 4, v___x_443_);
lean_ctor_set(v___x_343_, 3, v___x_441_);
lean_ctor_set(v___x_343_, 2, v_v_435_);
lean_ctor_set(v___x_343_, 1, v_k_434_);
lean_ctor_set(v___x_343_, 0, v___x_439_);
v___x_445_ = v___x_343_;
goto v_reusejp_444_;
}
else
{
lean_object* v_reuseFailAlloc_446_; 
v_reuseFailAlloc_446_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_446_, 0, v___x_439_);
lean_ctor_set(v_reuseFailAlloc_446_, 1, v_k_434_);
lean_ctor_set(v_reuseFailAlloc_446_, 2, v_v_435_);
lean_ctor_set(v_reuseFailAlloc_446_, 3, v___x_441_);
lean_ctor_set(v_reuseFailAlloc_446_, 4, v___x_443_);
v___x_445_ = v_reuseFailAlloc_446_;
goto v_reusejp_444_;
}
v_reusejp_444_:
{
return v___x_445_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_339_) == 0)
{
lean_object* v_k_453_; lean_object* v_v_454_; lean_object* v___x_455_; lean_object* v___x_457_; 
lean_dec(v_size_335_);
v_k_453_ = lean_ctor_get(v___x_345_, 0);
lean_inc(v_k_453_);
v_v_454_ = lean_ctor_get(v___x_345_, 1);
lean_inc(v_v_454_);
lean_dec_ref(v___x_345_);
v___x_455_ = lean_unsigned_to_nat(3u);
if (v_isShared_420_ == 0)
{
lean_ctor_set(v___x_419_, 4, v_l_338_);
lean_ctor_set(v___x_419_, 2, v_v_454_);
lean_ctor_set(v___x_419_, 1, v_k_453_);
lean_ctor_set(v___x_419_, 0, v___x_340_);
v___x_457_ = v___x_419_;
goto v_reusejp_456_;
}
else
{
lean_object* v_reuseFailAlloc_461_; 
v_reuseFailAlloc_461_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_461_, 0, v___x_340_);
lean_ctor_set(v_reuseFailAlloc_461_, 1, v_k_453_);
lean_ctor_set(v_reuseFailAlloc_461_, 2, v_v_454_);
lean_ctor_set(v_reuseFailAlloc_461_, 3, v_l_338_);
lean_ctor_set(v_reuseFailAlloc_461_, 4, v_l_338_);
v___x_457_ = v_reuseFailAlloc_461_;
goto v_reusejp_456_;
}
v_reusejp_456_:
{
lean_object* v___x_459_; 
if (v_isShared_344_ == 0)
{
lean_ctor_set(v___x_343_, 4, v_r_339_);
lean_ctor_set(v___x_343_, 3, v___x_457_);
lean_ctor_set(v___x_343_, 2, v_v_337_);
lean_ctor_set(v___x_343_, 1, v_k_336_);
lean_ctor_set(v___x_343_, 0, v___x_455_);
v___x_459_ = v___x_343_;
goto v_reusejp_458_;
}
else
{
lean_object* v_reuseFailAlloc_460_; 
v_reuseFailAlloc_460_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_460_, 0, v___x_455_);
lean_ctor_set(v_reuseFailAlloc_460_, 1, v_k_336_);
lean_ctor_set(v_reuseFailAlloc_460_, 2, v_v_337_);
lean_ctor_set(v_reuseFailAlloc_460_, 3, v___x_457_);
lean_ctor_set(v_reuseFailAlloc_460_, 4, v_r_339_);
v___x_459_ = v_reuseFailAlloc_460_;
goto v_reusejp_458_;
}
v_reusejp_458_:
{
return v___x_459_;
}
}
}
else
{
lean_object* v_k_462_; lean_object* v_v_463_; lean_object* v___x_465_; 
v_k_462_ = lean_ctor_get(v___x_345_, 0);
lean_inc(v_k_462_);
v_v_463_ = lean_ctor_get(v___x_345_, 1);
lean_inc(v_v_463_);
lean_dec_ref(v___x_345_);
if (v_isShared_420_ == 0)
{
lean_ctor_set(v___x_419_, 3, v_r_339_);
v___x_465_ = v___x_419_;
goto v_reusejp_464_;
}
else
{
lean_object* v_reuseFailAlloc_470_; 
v_reuseFailAlloc_470_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_470_, 0, v_size_335_);
lean_ctor_set(v_reuseFailAlloc_470_, 1, v_k_336_);
lean_ctor_set(v_reuseFailAlloc_470_, 2, v_v_337_);
lean_ctor_set(v_reuseFailAlloc_470_, 3, v_r_339_);
lean_ctor_set(v_reuseFailAlloc_470_, 4, v_r_339_);
v___x_465_ = v_reuseFailAlloc_470_;
goto v_reusejp_464_;
}
v_reusejp_464_:
{
lean_object* v___x_466_; lean_object* v___x_468_; 
v___x_466_ = lean_unsigned_to_nat(2u);
if (v_isShared_344_ == 0)
{
lean_ctor_set(v___x_343_, 4, v___x_465_);
lean_ctor_set(v___x_343_, 3, v_r_339_);
lean_ctor_set(v___x_343_, 2, v_v_463_);
lean_ctor_set(v___x_343_, 1, v_k_462_);
lean_ctor_set(v___x_343_, 0, v___x_466_);
v___x_468_ = v___x_343_;
goto v_reusejp_467_;
}
else
{
lean_object* v_reuseFailAlloc_469_; 
v_reuseFailAlloc_469_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_469_, 0, v___x_466_);
lean_ctor_set(v_reuseFailAlloc_469_, 1, v_k_462_);
lean_ctor_set(v_reuseFailAlloc_469_, 2, v_v_463_);
lean_ctor_set(v_reuseFailAlloc_469_, 3, v_r_339_);
lean_ctor_set(v_reuseFailAlloc_469_, 4, v___x_465_);
v___x_468_ = v_reuseFailAlloc_469_;
goto v_reusejp_467_;
}
v_reusejp_467_:
{
return v___x_468_;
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
lean_object* v___x_484_; uint8_t v_isShared_485_; uint8_t v_isSharedCheck_635_; 
lean_inc(v_r_339_);
lean_inc(v_v_337_);
lean_inc(v_k_336_);
v_isSharedCheck_635_ = !lean_is_exclusive(v_r_151_);
if (v_isSharedCheck_635_ == 0)
{
lean_object* v_unused_636_; lean_object* v_unused_637_; lean_object* v_unused_638_; lean_object* v_unused_639_; lean_object* v_unused_640_; 
v_unused_636_ = lean_ctor_get(v_r_151_, 4);
lean_dec(v_unused_636_);
v_unused_637_ = lean_ctor_get(v_r_151_, 3);
lean_dec(v_unused_637_);
v_unused_638_ = lean_ctor_get(v_r_151_, 2);
lean_dec(v_unused_638_);
v_unused_639_ = lean_ctor_get(v_r_151_, 1);
lean_dec(v_unused_639_);
v_unused_640_ = lean_ctor_get(v_r_151_, 0);
lean_dec(v_unused_640_);
v___x_484_ = v_r_151_;
v_isShared_485_ = v_isSharedCheck_635_;
goto v_resetjp_483_;
}
else
{
lean_dec(v_r_151_);
v___x_484_ = lean_box(0);
v_isShared_485_ = v_isSharedCheck_635_;
goto v_resetjp_483_;
}
v_resetjp_483_:
{
lean_object* v___x_486_; lean_object* v_tree_487_; 
v___x_486_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_336_, v_v_337_, v_l_338_, v_r_339_);
v_tree_487_ = lean_ctor_get(v___x_486_, 2);
lean_inc(v_tree_487_);
if (lean_obj_tag(v_tree_487_) == 0)
{
lean_object* v_k_488_; lean_object* v_v_489_; lean_object* v_size_490_; lean_object* v___x_491_; lean_object* v___x_492_; uint8_t v___x_493_; 
v_k_488_ = lean_ctor_get(v___x_486_, 0);
lean_inc(v_k_488_);
v_v_489_ = lean_ctor_get(v___x_486_, 1);
lean_inc(v_v_489_);
lean_dec_ref(v___x_486_);
v_size_490_ = lean_ctor_get(v_tree_487_, 0);
v___x_491_ = lean_unsigned_to_nat(3u);
v___x_492_ = lean_nat_mul(v___x_491_, v_size_490_);
v___x_493_ = lean_nat_dec_lt(v___x_492_, v_size_330_);
lean_dec(v___x_492_);
if (v___x_493_ == 0)
{
lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_497_; 
lean_dec(v_r_334_);
v___x_494_ = lean_nat_add(v___x_340_, v_size_330_);
v___x_495_ = lean_nat_add(v___x_494_, v_size_490_);
lean_dec(v___x_494_);
if (v_isShared_485_ == 0)
{
lean_ctor_set(v___x_484_, 4, v_tree_487_);
lean_ctor_set(v___x_484_, 3, v_l_150_);
lean_ctor_set(v___x_484_, 2, v_v_489_);
lean_ctor_set(v___x_484_, 1, v_k_488_);
lean_ctor_set(v___x_484_, 0, v___x_495_);
v___x_497_ = v___x_484_;
goto v_reusejp_496_;
}
else
{
lean_object* v_reuseFailAlloc_498_; 
v_reuseFailAlloc_498_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_498_, 0, v___x_495_);
lean_ctor_set(v_reuseFailAlloc_498_, 1, v_k_488_);
lean_ctor_set(v_reuseFailAlloc_498_, 2, v_v_489_);
lean_ctor_set(v_reuseFailAlloc_498_, 3, v_l_150_);
lean_ctor_set(v_reuseFailAlloc_498_, 4, v_tree_487_);
v___x_497_ = v_reuseFailAlloc_498_;
goto v_reusejp_496_;
}
v_reusejp_496_:
{
return v___x_497_;
}
}
else
{
lean_object* v___x_500_; uint8_t v_isShared_501_; uint8_t v_isSharedCheck_564_; 
lean_inc(v_l_333_);
lean_inc(v_v_332_);
lean_inc(v_k_331_);
lean_inc(v_size_330_);
v_isSharedCheck_564_ = !lean_is_exclusive(v_l_150_);
if (v_isSharedCheck_564_ == 0)
{
lean_object* v_unused_565_; lean_object* v_unused_566_; lean_object* v_unused_567_; lean_object* v_unused_568_; lean_object* v_unused_569_; 
v_unused_565_ = lean_ctor_get(v_l_150_, 4);
lean_dec(v_unused_565_);
v_unused_566_ = lean_ctor_get(v_l_150_, 3);
lean_dec(v_unused_566_);
v_unused_567_ = lean_ctor_get(v_l_150_, 2);
lean_dec(v_unused_567_);
v_unused_568_ = lean_ctor_get(v_l_150_, 1);
lean_dec(v_unused_568_);
v_unused_569_ = lean_ctor_get(v_l_150_, 0);
lean_dec(v_unused_569_);
v___x_500_ = v_l_150_;
v_isShared_501_ = v_isSharedCheck_564_;
goto v_resetjp_499_;
}
else
{
lean_dec(v_l_150_);
v___x_500_ = lean_box(0);
v_isShared_501_ = v_isSharedCheck_564_;
goto v_resetjp_499_;
}
v_resetjp_499_:
{
lean_object* v_size_502_; lean_object* v_size_503_; lean_object* v_k_504_; lean_object* v_v_505_; lean_object* v_l_506_; lean_object* v_r_507_; lean_object* v___x_508_; lean_object* v___x_509_; uint8_t v___x_510_; 
v_size_502_ = lean_ctor_get(v_l_333_, 0);
v_size_503_ = lean_ctor_get(v_r_334_, 0);
v_k_504_ = lean_ctor_get(v_r_334_, 1);
v_v_505_ = lean_ctor_get(v_r_334_, 2);
v_l_506_ = lean_ctor_get(v_r_334_, 3);
v_r_507_ = lean_ctor_get(v_r_334_, 4);
v___x_508_ = lean_unsigned_to_nat(2u);
v___x_509_ = lean_nat_mul(v___x_508_, v_size_502_);
v___x_510_ = lean_nat_dec_lt(v_size_503_, v___x_509_);
lean_dec(v___x_509_);
if (v___x_510_ == 0)
{
lean_object* v___x_512_; uint8_t v_isShared_513_; uint8_t v_isSharedCheck_548_; 
lean_inc(v_r_507_);
lean_inc(v_l_506_);
lean_inc(v_v_505_);
lean_inc(v_k_504_);
lean_del_object(v___x_500_);
v_isSharedCheck_548_ = !lean_is_exclusive(v_r_334_);
if (v_isSharedCheck_548_ == 0)
{
lean_object* v_unused_549_; lean_object* v_unused_550_; lean_object* v_unused_551_; lean_object* v_unused_552_; lean_object* v_unused_553_; 
v_unused_549_ = lean_ctor_get(v_r_334_, 4);
lean_dec(v_unused_549_);
v_unused_550_ = lean_ctor_get(v_r_334_, 3);
lean_dec(v_unused_550_);
v_unused_551_ = lean_ctor_get(v_r_334_, 2);
lean_dec(v_unused_551_);
v_unused_552_ = lean_ctor_get(v_r_334_, 1);
lean_dec(v_unused_552_);
v_unused_553_ = lean_ctor_get(v_r_334_, 0);
lean_dec(v_unused_553_);
v___x_512_ = v_r_334_;
v_isShared_513_ = v_isSharedCheck_548_;
goto v_resetjp_511_;
}
else
{
lean_dec(v_r_334_);
v___x_512_ = lean_box(0);
v_isShared_513_ = v_isSharedCheck_548_;
goto v_resetjp_511_;
}
v_resetjp_511_:
{
lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___y_517_; lean_object* v___y_518_; lean_object* v___y_519_; lean_object* v___x_536_; lean_object* v___y_538_; 
v___x_514_ = lean_nat_add(v___x_340_, v_size_330_);
lean_dec(v_size_330_);
v___x_515_ = lean_nat_add(v___x_514_, v_size_490_);
lean_dec(v___x_514_);
v___x_536_ = lean_nat_add(v___x_340_, v_size_502_);
if (lean_obj_tag(v_l_506_) == 0)
{
lean_object* v_size_546_; 
v_size_546_ = lean_ctor_get(v_l_506_, 0);
lean_inc(v_size_546_);
v___y_538_ = v_size_546_;
goto v___jp_537_;
}
else
{
lean_object* v___x_547_; 
v___x_547_ = lean_unsigned_to_nat(0u);
v___y_538_ = v___x_547_;
goto v___jp_537_;
}
v___jp_516_:
{
lean_object* v___x_520_; lean_object* v___x_522_; 
v___x_520_ = lean_nat_add(v___y_518_, v___y_519_);
lean_dec(v___y_519_);
lean_dec(v___y_518_);
lean_inc_ref(v_tree_487_);
if (v_isShared_513_ == 0)
{
lean_ctor_set(v___x_512_, 4, v_tree_487_);
lean_ctor_set(v___x_512_, 3, v_r_507_);
lean_ctor_set(v___x_512_, 2, v_v_489_);
lean_ctor_set(v___x_512_, 1, v_k_488_);
lean_ctor_set(v___x_512_, 0, v___x_520_);
v___x_522_ = v___x_512_;
goto v_reusejp_521_;
}
else
{
lean_object* v_reuseFailAlloc_535_; 
v_reuseFailAlloc_535_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_535_, 0, v___x_520_);
lean_ctor_set(v_reuseFailAlloc_535_, 1, v_k_488_);
lean_ctor_set(v_reuseFailAlloc_535_, 2, v_v_489_);
lean_ctor_set(v_reuseFailAlloc_535_, 3, v_r_507_);
lean_ctor_set(v_reuseFailAlloc_535_, 4, v_tree_487_);
v___x_522_ = v_reuseFailAlloc_535_;
goto v_reusejp_521_;
}
v_reusejp_521_:
{
lean_object* v___x_524_; uint8_t v_isShared_525_; uint8_t v_isSharedCheck_529_; 
v_isSharedCheck_529_ = !lean_is_exclusive(v_tree_487_);
if (v_isSharedCheck_529_ == 0)
{
lean_object* v_unused_530_; lean_object* v_unused_531_; lean_object* v_unused_532_; lean_object* v_unused_533_; lean_object* v_unused_534_; 
v_unused_530_ = lean_ctor_get(v_tree_487_, 4);
lean_dec(v_unused_530_);
v_unused_531_ = lean_ctor_get(v_tree_487_, 3);
lean_dec(v_unused_531_);
v_unused_532_ = lean_ctor_get(v_tree_487_, 2);
lean_dec(v_unused_532_);
v_unused_533_ = lean_ctor_get(v_tree_487_, 1);
lean_dec(v_unused_533_);
v_unused_534_ = lean_ctor_get(v_tree_487_, 0);
lean_dec(v_unused_534_);
v___x_524_ = v_tree_487_;
v_isShared_525_ = v_isSharedCheck_529_;
goto v_resetjp_523_;
}
else
{
lean_dec(v_tree_487_);
v___x_524_ = lean_box(0);
v_isShared_525_ = v_isSharedCheck_529_;
goto v_resetjp_523_;
}
v_resetjp_523_:
{
lean_object* v___x_527_; 
if (v_isShared_525_ == 0)
{
lean_ctor_set(v___x_524_, 4, v___x_522_);
lean_ctor_set(v___x_524_, 3, v___y_517_);
lean_ctor_set(v___x_524_, 2, v_v_505_);
lean_ctor_set(v___x_524_, 1, v_k_504_);
lean_ctor_set(v___x_524_, 0, v___x_515_);
v___x_527_ = v___x_524_;
goto v_reusejp_526_;
}
else
{
lean_object* v_reuseFailAlloc_528_; 
v_reuseFailAlloc_528_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_528_, 0, v___x_515_);
lean_ctor_set(v_reuseFailAlloc_528_, 1, v_k_504_);
lean_ctor_set(v_reuseFailAlloc_528_, 2, v_v_505_);
lean_ctor_set(v_reuseFailAlloc_528_, 3, v___y_517_);
lean_ctor_set(v_reuseFailAlloc_528_, 4, v___x_522_);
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
v___jp_537_:
{
lean_object* v___x_539_; lean_object* v___x_541_; 
v___x_539_ = lean_nat_add(v___x_536_, v___y_538_);
lean_dec(v___y_538_);
lean_dec(v___x_536_);
if (v_isShared_485_ == 0)
{
lean_ctor_set(v___x_484_, 4, v_l_506_);
lean_ctor_set(v___x_484_, 3, v_l_333_);
lean_ctor_set(v___x_484_, 2, v_v_332_);
lean_ctor_set(v___x_484_, 1, v_k_331_);
lean_ctor_set(v___x_484_, 0, v___x_539_);
v___x_541_ = v___x_484_;
goto v_reusejp_540_;
}
else
{
lean_object* v_reuseFailAlloc_545_; 
v_reuseFailAlloc_545_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_545_, 0, v___x_539_);
lean_ctor_set(v_reuseFailAlloc_545_, 1, v_k_331_);
lean_ctor_set(v_reuseFailAlloc_545_, 2, v_v_332_);
lean_ctor_set(v_reuseFailAlloc_545_, 3, v_l_333_);
lean_ctor_set(v_reuseFailAlloc_545_, 4, v_l_506_);
v___x_541_ = v_reuseFailAlloc_545_;
goto v_reusejp_540_;
}
v_reusejp_540_:
{
lean_object* v___x_542_; 
v___x_542_ = lean_nat_add(v___x_340_, v_size_490_);
if (lean_obj_tag(v_r_507_) == 0)
{
lean_object* v_size_543_; 
v_size_543_ = lean_ctor_get(v_r_507_, 0);
lean_inc(v_size_543_);
v___y_517_ = v___x_541_;
v___y_518_ = v___x_542_;
v___y_519_ = v_size_543_;
goto v___jp_516_;
}
else
{
lean_object* v___x_544_; 
v___x_544_ = lean_unsigned_to_nat(0u);
v___y_517_ = v___x_541_;
v___y_518_ = v___x_542_;
v___y_519_ = v___x_544_;
goto v___jp_516_;
}
}
}
}
}
else
{
lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_559_; 
v___x_554_ = lean_nat_add(v___x_340_, v_size_330_);
lean_dec(v_size_330_);
v___x_555_ = lean_nat_add(v___x_554_, v_size_490_);
lean_dec(v___x_554_);
v___x_556_ = lean_nat_add(v___x_340_, v_size_490_);
v___x_557_ = lean_nat_add(v___x_556_, v_size_503_);
lean_dec(v___x_556_);
if (v_isShared_485_ == 0)
{
lean_ctor_set(v___x_484_, 4, v_tree_487_);
lean_ctor_set(v___x_484_, 3, v_r_334_);
lean_ctor_set(v___x_484_, 2, v_v_489_);
lean_ctor_set(v___x_484_, 1, v_k_488_);
lean_ctor_set(v___x_484_, 0, v___x_557_);
v___x_559_ = v___x_484_;
goto v_reusejp_558_;
}
else
{
lean_object* v_reuseFailAlloc_563_; 
v_reuseFailAlloc_563_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_563_, 0, v___x_557_);
lean_ctor_set(v_reuseFailAlloc_563_, 1, v_k_488_);
lean_ctor_set(v_reuseFailAlloc_563_, 2, v_v_489_);
lean_ctor_set(v_reuseFailAlloc_563_, 3, v_r_334_);
lean_ctor_set(v_reuseFailAlloc_563_, 4, v_tree_487_);
v___x_559_ = v_reuseFailAlloc_563_;
goto v_reusejp_558_;
}
v_reusejp_558_:
{
lean_object* v___x_561_; 
if (v_isShared_501_ == 0)
{
lean_ctor_set(v___x_500_, 4, v___x_559_);
lean_ctor_set(v___x_500_, 0, v___x_555_);
v___x_561_ = v___x_500_;
goto v_reusejp_560_;
}
else
{
lean_object* v_reuseFailAlloc_562_; 
v_reuseFailAlloc_562_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_562_, 0, v___x_555_);
lean_ctor_set(v_reuseFailAlloc_562_, 1, v_k_331_);
lean_ctor_set(v_reuseFailAlloc_562_, 2, v_v_332_);
lean_ctor_set(v_reuseFailAlloc_562_, 3, v_l_333_);
lean_ctor_set(v_reuseFailAlloc_562_, 4, v___x_559_);
v___x_561_ = v_reuseFailAlloc_562_;
goto v_reusejp_560_;
}
v_reusejp_560_:
{
return v___x_561_;
}
}
}
}
}
}
else
{
if (lean_obj_tag(v_l_333_) == 0)
{
lean_object* v___x_571_; uint8_t v_isShared_572_; uint8_t v_isSharedCheck_593_; 
lean_inc_ref(v_l_333_);
lean_inc(v_v_332_);
lean_inc(v_k_331_);
lean_inc(v_size_330_);
v_isSharedCheck_593_ = !lean_is_exclusive(v_l_150_);
if (v_isSharedCheck_593_ == 0)
{
lean_object* v_unused_594_; lean_object* v_unused_595_; lean_object* v_unused_596_; lean_object* v_unused_597_; lean_object* v_unused_598_; 
v_unused_594_ = lean_ctor_get(v_l_150_, 4);
lean_dec(v_unused_594_);
v_unused_595_ = lean_ctor_get(v_l_150_, 3);
lean_dec(v_unused_595_);
v_unused_596_ = lean_ctor_get(v_l_150_, 2);
lean_dec(v_unused_596_);
v_unused_597_ = lean_ctor_get(v_l_150_, 1);
lean_dec(v_unused_597_);
v_unused_598_ = lean_ctor_get(v_l_150_, 0);
lean_dec(v_unused_598_);
v___x_571_ = v_l_150_;
v_isShared_572_ = v_isSharedCheck_593_;
goto v_resetjp_570_;
}
else
{
lean_dec(v_l_150_);
v___x_571_ = lean_box(0);
v_isShared_572_ = v_isSharedCheck_593_;
goto v_resetjp_570_;
}
v_resetjp_570_:
{
if (lean_obj_tag(v_r_334_) == 0)
{
lean_object* v_k_573_; lean_object* v_v_574_; lean_object* v_size_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_579_; 
v_k_573_ = lean_ctor_get(v___x_486_, 0);
lean_inc(v_k_573_);
v_v_574_ = lean_ctor_get(v___x_486_, 1);
lean_inc(v_v_574_);
lean_dec_ref(v___x_486_);
v_size_575_ = lean_ctor_get(v_r_334_, 0);
v___x_576_ = lean_nat_add(v___x_340_, v_size_330_);
lean_dec(v_size_330_);
v___x_577_ = lean_nat_add(v___x_340_, v_size_575_);
if (v_isShared_485_ == 0)
{
lean_ctor_set(v___x_484_, 4, v_tree_487_);
lean_ctor_set(v___x_484_, 3, v_r_334_);
lean_ctor_set(v___x_484_, 2, v_v_574_);
lean_ctor_set(v___x_484_, 1, v_k_573_);
lean_ctor_set(v___x_484_, 0, v___x_577_);
v___x_579_ = v___x_484_;
goto v_reusejp_578_;
}
else
{
lean_object* v_reuseFailAlloc_583_; 
v_reuseFailAlloc_583_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_583_, 0, v___x_577_);
lean_ctor_set(v_reuseFailAlloc_583_, 1, v_k_573_);
lean_ctor_set(v_reuseFailAlloc_583_, 2, v_v_574_);
lean_ctor_set(v_reuseFailAlloc_583_, 3, v_r_334_);
lean_ctor_set(v_reuseFailAlloc_583_, 4, v_tree_487_);
v___x_579_ = v_reuseFailAlloc_583_;
goto v_reusejp_578_;
}
v_reusejp_578_:
{
lean_object* v___x_581_; 
if (v_isShared_572_ == 0)
{
lean_ctor_set(v___x_571_, 4, v___x_579_);
lean_ctor_set(v___x_571_, 0, v___x_576_);
v___x_581_ = v___x_571_;
goto v_reusejp_580_;
}
else
{
lean_object* v_reuseFailAlloc_582_; 
v_reuseFailAlloc_582_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_582_, 0, v___x_576_);
lean_ctor_set(v_reuseFailAlloc_582_, 1, v_k_331_);
lean_ctor_set(v_reuseFailAlloc_582_, 2, v_v_332_);
lean_ctor_set(v_reuseFailAlloc_582_, 3, v_l_333_);
lean_ctor_set(v_reuseFailAlloc_582_, 4, v___x_579_);
v___x_581_ = v_reuseFailAlloc_582_;
goto v_reusejp_580_;
}
v_reusejp_580_:
{
return v___x_581_;
}
}
}
else
{
lean_object* v_k_584_; lean_object* v_v_585_; lean_object* v___x_586_; lean_object* v___x_588_; 
lean_dec(v_size_330_);
v_k_584_ = lean_ctor_get(v___x_486_, 0);
lean_inc(v_k_584_);
v_v_585_ = lean_ctor_get(v___x_486_, 1);
lean_inc(v_v_585_);
lean_dec_ref(v___x_486_);
v___x_586_ = lean_unsigned_to_nat(3u);
if (v_isShared_485_ == 0)
{
lean_ctor_set(v___x_484_, 4, v_r_334_);
lean_ctor_set(v___x_484_, 3, v_r_334_);
lean_ctor_set(v___x_484_, 2, v_v_585_);
lean_ctor_set(v___x_484_, 1, v_k_584_);
lean_ctor_set(v___x_484_, 0, v___x_340_);
v___x_588_ = v___x_484_;
goto v_reusejp_587_;
}
else
{
lean_object* v_reuseFailAlloc_592_; 
v_reuseFailAlloc_592_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_592_, 0, v___x_340_);
lean_ctor_set(v_reuseFailAlloc_592_, 1, v_k_584_);
lean_ctor_set(v_reuseFailAlloc_592_, 2, v_v_585_);
lean_ctor_set(v_reuseFailAlloc_592_, 3, v_r_334_);
lean_ctor_set(v_reuseFailAlloc_592_, 4, v_r_334_);
v___x_588_ = v_reuseFailAlloc_592_;
goto v_reusejp_587_;
}
v_reusejp_587_:
{
lean_object* v___x_590_; 
if (v_isShared_572_ == 0)
{
lean_ctor_set(v___x_571_, 4, v___x_588_);
lean_ctor_set(v___x_571_, 0, v___x_586_);
v___x_590_ = v___x_571_;
goto v_reusejp_589_;
}
else
{
lean_object* v_reuseFailAlloc_591_; 
v_reuseFailAlloc_591_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_591_, 0, v___x_586_);
lean_ctor_set(v_reuseFailAlloc_591_, 1, v_k_331_);
lean_ctor_set(v_reuseFailAlloc_591_, 2, v_v_332_);
lean_ctor_set(v_reuseFailAlloc_591_, 3, v_l_333_);
lean_ctor_set(v_reuseFailAlloc_591_, 4, v___x_588_);
v___x_590_ = v_reuseFailAlloc_591_;
goto v_reusejp_589_;
}
v_reusejp_589_:
{
return v___x_590_;
}
}
}
}
}
else
{
if (lean_obj_tag(v_r_334_) == 0)
{
lean_object* v___x_600_; uint8_t v_isShared_601_; uint8_t v_isSharedCheck_623_; 
lean_inc(v_l_333_);
lean_inc(v_v_332_);
lean_inc(v_k_331_);
v_isSharedCheck_623_ = !lean_is_exclusive(v_l_150_);
if (v_isSharedCheck_623_ == 0)
{
lean_object* v_unused_624_; lean_object* v_unused_625_; lean_object* v_unused_626_; lean_object* v_unused_627_; lean_object* v_unused_628_; 
v_unused_624_ = lean_ctor_get(v_l_150_, 4);
lean_dec(v_unused_624_);
v_unused_625_ = lean_ctor_get(v_l_150_, 3);
lean_dec(v_unused_625_);
v_unused_626_ = lean_ctor_get(v_l_150_, 2);
lean_dec(v_unused_626_);
v_unused_627_ = lean_ctor_get(v_l_150_, 1);
lean_dec(v_unused_627_);
v_unused_628_ = lean_ctor_get(v_l_150_, 0);
lean_dec(v_unused_628_);
v___x_600_ = v_l_150_;
v_isShared_601_ = v_isSharedCheck_623_;
goto v_resetjp_599_;
}
else
{
lean_dec(v_l_150_);
v___x_600_ = lean_box(0);
v_isShared_601_ = v_isSharedCheck_623_;
goto v_resetjp_599_;
}
v_resetjp_599_:
{
lean_object* v_k_602_; lean_object* v_v_603_; lean_object* v_k_604_; lean_object* v_v_605_; lean_object* v___x_607_; uint8_t v_isShared_608_; uint8_t v_isSharedCheck_619_; 
v_k_602_ = lean_ctor_get(v___x_486_, 0);
lean_inc(v_k_602_);
v_v_603_ = lean_ctor_get(v___x_486_, 1);
lean_inc(v_v_603_);
lean_dec_ref(v___x_486_);
v_k_604_ = lean_ctor_get(v_r_334_, 1);
v_v_605_ = lean_ctor_get(v_r_334_, 2);
v_isSharedCheck_619_ = !lean_is_exclusive(v_r_334_);
if (v_isSharedCheck_619_ == 0)
{
lean_object* v_unused_620_; lean_object* v_unused_621_; lean_object* v_unused_622_; 
v_unused_620_ = lean_ctor_get(v_r_334_, 4);
lean_dec(v_unused_620_);
v_unused_621_ = lean_ctor_get(v_r_334_, 3);
lean_dec(v_unused_621_);
v_unused_622_ = lean_ctor_get(v_r_334_, 0);
lean_dec(v_unused_622_);
v___x_607_ = v_r_334_;
v_isShared_608_ = v_isSharedCheck_619_;
goto v_resetjp_606_;
}
else
{
lean_inc(v_v_605_);
lean_inc(v_k_604_);
lean_dec(v_r_334_);
v___x_607_ = lean_box(0);
v_isShared_608_ = v_isSharedCheck_619_;
goto v_resetjp_606_;
}
v_resetjp_606_:
{
lean_object* v___x_609_; lean_object* v___x_611_; 
v___x_609_ = lean_unsigned_to_nat(3u);
if (v_isShared_608_ == 0)
{
lean_ctor_set(v___x_607_, 4, v_l_333_);
lean_ctor_set(v___x_607_, 3, v_l_333_);
lean_ctor_set(v___x_607_, 2, v_v_332_);
lean_ctor_set(v___x_607_, 1, v_k_331_);
lean_ctor_set(v___x_607_, 0, v___x_340_);
v___x_611_ = v___x_607_;
goto v_reusejp_610_;
}
else
{
lean_object* v_reuseFailAlloc_618_; 
v_reuseFailAlloc_618_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_618_, 0, v___x_340_);
lean_ctor_set(v_reuseFailAlloc_618_, 1, v_k_331_);
lean_ctor_set(v_reuseFailAlloc_618_, 2, v_v_332_);
lean_ctor_set(v_reuseFailAlloc_618_, 3, v_l_333_);
lean_ctor_set(v_reuseFailAlloc_618_, 4, v_l_333_);
v___x_611_ = v_reuseFailAlloc_618_;
goto v_reusejp_610_;
}
v_reusejp_610_:
{
lean_object* v___x_613_; 
if (v_isShared_485_ == 0)
{
lean_ctor_set(v___x_484_, 4, v_l_333_);
lean_ctor_set(v___x_484_, 3, v_l_333_);
lean_ctor_set(v___x_484_, 2, v_v_603_);
lean_ctor_set(v___x_484_, 1, v_k_602_);
lean_ctor_set(v___x_484_, 0, v___x_340_);
v___x_613_ = v___x_484_;
goto v_reusejp_612_;
}
else
{
lean_object* v_reuseFailAlloc_617_; 
v_reuseFailAlloc_617_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_617_, 0, v___x_340_);
lean_ctor_set(v_reuseFailAlloc_617_, 1, v_k_602_);
lean_ctor_set(v_reuseFailAlloc_617_, 2, v_v_603_);
lean_ctor_set(v_reuseFailAlloc_617_, 3, v_l_333_);
lean_ctor_set(v_reuseFailAlloc_617_, 4, v_l_333_);
v___x_613_ = v_reuseFailAlloc_617_;
goto v_reusejp_612_;
}
v_reusejp_612_:
{
lean_object* v___x_615_; 
if (v_isShared_601_ == 0)
{
lean_ctor_set(v___x_600_, 4, v___x_613_);
lean_ctor_set(v___x_600_, 3, v___x_611_);
lean_ctor_set(v___x_600_, 2, v_v_605_);
lean_ctor_set(v___x_600_, 1, v_k_604_);
lean_ctor_set(v___x_600_, 0, v___x_609_);
v___x_615_ = v___x_600_;
goto v_reusejp_614_;
}
else
{
lean_object* v_reuseFailAlloc_616_; 
v_reuseFailAlloc_616_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_616_, 0, v___x_609_);
lean_ctor_set(v_reuseFailAlloc_616_, 1, v_k_604_);
lean_ctor_set(v_reuseFailAlloc_616_, 2, v_v_605_);
lean_ctor_set(v_reuseFailAlloc_616_, 3, v___x_611_);
lean_ctor_set(v_reuseFailAlloc_616_, 4, v___x_613_);
v___x_615_ = v_reuseFailAlloc_616_;
goto v_reusejp_614_;
}
v_reusejp_614_:
{
return v___x_615_;
}
}
}
}
}
}
else
{
lean_object* v_k_629_; lean_object* v_v_630_; lean_object* v___x_631_; lean_object* v___x_633_; 
v_k_629_ = lean_ctor_get(v___x_486_, 0);
lean_inc(v_k_629_);
v_v_630_ = lean_ctor_get(v___x_486_, 1);
lean_inc(v_v_630_);
lean_dec_ref(v___x_486_);
v___x_631_ = lean_unsigned_to_nat(2u);
if (v_isShared_485_ == 0)
{
lean_ctor_set(v___x_484_, 4, v_r_334_);
lean_ctor_set(v___x_484_, 3, v_l_150_);
lean_ctor_set(v___x_484_, 2, v_v_630_);
lean_ctor_set(v___x_484_, 1, v_k_629_);
lean_ctor_set(v___x_484_, 0, v___x_631_);
v___x_633_ = v___x_484_;
goto v_reusejp_632_;
}
else
{
lean_object* v_reuseFailAlloc_634_; 
v_reuseFailAlloc_634_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_634_, 0, v___x_631_);
lean_ctor_set(v_reuseFailAlloc_634_, 1, v_k_629_);
lean_ctor_set(v_reuseFailAlloc_634_, 2, v_v_630_);
lean_ctor_set(v_reuseFailAlloc_634_, 3, v_l_150_);
lean_ctor_set(v_reuseFailAlloc_634_, 4, v_r_334_);
v___x_633_ = v_reuseFailAlloc_634_;
goto v_reusejp_632_;
}
v_reusejp_632_:
{
return v___x_633_;
}
}
}
}
}
}
}
else
{
return v_l_150_;
}
}
else
{
return v_r_151_;
}
}
default: 
{
lean_object* v_impl_641_; lean_object* v___x_642_; 
v_impl_641_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1___redArg(v_k_146_, v_r_151_);
v___x_642_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_impl_641_) == 0)
{
if (lean_obj_tag(v_l_150_) == 0)
{
lean_object* v_size_643_; lean_object* v_size_644_; lean_object* v_k_645_; lean_object* v_v_646_; lean_object* v_l_647_; lean_object* v_r_648_; lean_object* v___x_649_; lean_object* v___x_650_; uint8_t v___x_651_; 
v_size_643_ = lean_ctor_get(v_impl_641_, 0);
v_size_644_ = lean_ctor_get(v_l_150_, 0);
v_k_645_ = lean_ctor_get(v_l_150_, 1);
v_v_646_ = lean_ctor_get(v_l_150_, 2);
v_l_647_ = lean_ctor_get(v_l_150_, 3);
v_r_648_ = lean_ctor_get(v_l_150_, 4);
lean_inc(v_r_648_);
v___x_649_ = lean_unsigned_to_nat(3u);
v___x_650_ = lean_nat_mul(v___x_649_, v_size_643_);
v___x_651_ = lean_nat_dec_lt(v___x_650_, v_size_644_);
lean_dec(v___x_650_);
if (v___x_651_ == 0)
{
lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_655_; 
lean_dec(v_r_648_);
v___x_652_ = lean_nat_add(v___x_642_, v_size_644_);
v___x_653_ = lean_nat_add(v___x_652_, v_size_643_);
lean_dec(v___x_652_);
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 4, v_impl_641_);
lean_ctor_set(v___x_153_, 0, v___x_653_);
v___x_655_ = v___x_153_;
goto v_reusejp_654_;
}
else
{
lean_object* v_reuseFailAlloc_656_; 
v_reuseFailAlloc_656_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_656_, 0, v___x_653_);
lean_ctor_set(v_reuseFailAlloc_656_, 1, v_k_148_);
lean_ctor_set(v_reuseFailAlloc_656_, 2, v_v_149_);
lean_ctor_set(v_reuseFailAlloc_656_, 3, v_l_150_);
lean_ctor_set(v_reuseFailAlloc_656_, 4, v_impl_641_);
v___x_655_ = v_reuseFailAlloc_656_;
goto v_reusejp_654_;
}
v_reusejp_654_:
{
return v___x_655_;
}
}
else
{
lean_object* v___x_658_; uint8_t v_isShared_659_; uint8_t v_isSharedCheck_722_; 
lean_inc(v_l_647_);
lean_inc(v_v_646_);
lean_inc(v_k_645_);
lean_inc(v_size_644_);
v_isSharedCheck_722_ = !lean_is_exclusive(v_l_150_);
if (v_isSharedCheck_722_ == 0)
{
lean_object* v_unused_723_; lean_object* v_unused_724_; lean_object* v_unused_725_; lean_object* v_unused_726_; lean_object* v_unused_727_; 
v_unused_723_ = lean_ctor_get(v_l_150_, 4);
lean_dec(v_unused_723_);
v_unused_724_ = lean_ctor_get(v_l_150_, 3);
lean_dec(v_unused_724_);
v_unused_725_ = lean_ctor_get(v_l_150_, 2);
lean_dec(v_unused_725_);
v_unused_726_ = lean_ctor_get(v_l_150_, 1);
lean_dec(v_unused_726_);
v_unused_727_ = lean_ctor_get(v_l_150_, 0);
lean_dec(v_unused_727_);
v___x_658_ = v_l_150_;
v_isShared_659_ = v_isSharedCheck_722_;
goto v_resetjp_657_;
}
else
{
lean_dec(v_l_150_);
v___x_658_ = lean_box(0);
v_isShared_659_ = v_isSharedCheck_722_;
goto v_resetjp_657_;
}
v_resetjp_657_:
{
lean_object* v_size_660_; lean_object* v_size_661_; lean_object* v_k_662_; lean_object* v_v_663_; lean_object* v_l_664_; lean_object* v_r_665_; lean_object* v___x_666_; lean_object* v___x_667_; uint8_t v___x_668_; 
v_size_660_ = lean_ctor_get(v_l_647_, 0);
v_size_661_ = lean_ctor_get(v_r_648_, 0);
v_k_662_ = lean_ctor_get(v_r_648_, 1);
v_v_663_ = lean_ctor_get(v_r_648_, 2);
v_l_664_ = lean_ctor_get(v_r_648_, 3);
v_r_665_ = lean_ctor_get(v_r_648_, 4);
v___x_666_ = lean_unsigned_to_nat(2u);
v___x_667_ = lean_nat_mul(v___x_666_, v_size_660_);
v___x_668_ = lean_nat_dec_lt(v_size_661_, v___x_667_);
lean_dec(v___x_667_);
if (v___x_668_ == 0)
{
lean_object* v___x_670_; uint8_t v_isShared_671_; uint8_t v_isSharedCheck_697_; 
lean_inc(v_r_665_);
lean_inc(v_l_664_);
lean_inc(v_v_663_);
lean_inc(v_k_662_);
v_isSharedCheck_697_ = !lean_is_exclusive(v_r_648_);
if (v_isSharedCheck_697_ == 0)
{
lean_object* v_unused_698_; lean_object* v_unused_699_; lean_object* v_unused_700_; lean_object* v_unused_701_; lean_object* v_unused_702_; 
v_unused_698_ = lean_ctor_get(v_r_648_, 4);
lean_dec(v_unused_698_);
v_unused_699_ = lean_ctor_get(v_r_648_, 3);
lean_dec(v_unused_699_);
v_unused_700_ = lean_ctor_get(v_r_648_, 2);
lean_dec(v_unused_700_);
v_unused_701_ = lean_ctor_get(v_r_648_, 1);
lean_dec(v_unused_701_);
v_unused_702_ = lean_ctor_get(v_r_648_, 0);
lean_dec(v_unused_702_);
v___x_670_ = v_r_648_;
v_isShared_671_ = v_isSharedCheck_697_;
goto v_resetjp_669_;
}
else
{
lean_dec(v_r_648_);
v___x_670_ = lean_box(0);
v_isShared_671_ = v_isSharedCheck_697_;
goto v_resetjp_669_;
}
v_resetjp_669_:
{
lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___y_675_; lean_object* v___y_676_; lean_object* v___y_677_; lean_object* v___x_685_; lean_object* v___y_687_; 
v___x_672_ = lean_nat_add(v___x_642_, v_size_644_);
lean_dec(v_size_644_);
v___x_673_ = lean_nat_add(v___x_672_, v_size_643_);
lean_dec(v___x_672_);
v___x_685_ = lean_nat_add(v___x_642_, v_size_660_);
if (lean_obj_tag(v_l_664_) == 0)
{
lean_object* v_size_695_; 
v_size_695_ = lean_ctor_get(v_l_664_, 0);
lean_inc(v_size_695_);
v___y_687_ = v_size_695_;
goto v___jp_686_;
}
else
{
lean_object* v___x_696_; 
v___x_696_ = lean_unsigned_to_nat(0u);
v___y_687_ = v___x_696_;
goto v___jp_686_;
}
v___jp_674_:
{
lean_object* v___x_678_; lean_object* v___x_680_; 
v___x_678_ = lean_nat_add(v___y_676_, v___y_677_);
lean_dec(v___y_677_);
lean_dec(v___y_676_);
if (v_isShared_671_ == 0)
{
lean_ctor_set(v___x_670_, 4, v_impl_641_);
lean_ctor_set(v___x_670_, 3, v_r_665_);
lean_ctor_set(v___x_670_, 2, v_v_149_);
lean_ctor_set(v___x_670_, 1, v_k_148_);
lean_ctor_set(v___x_670_, 0, v___x_678_);
v___x_680_ = v___x_670_;
goto v_reusejp_679_;
}
else
{
lean_object* v_reuseFailAlloc_684_; 
v_reuseFailAlloc_684_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_684_, 0, v___x_678_);
lean_ctor_set(v_reuseFailAlloc_684_, 1, v_k_148_);
lean_ctor_set(v_reuseFailAlloc_684_, 2, v_v_149_);
lean_ctor_set(v_reuseFailAlloc_684_, 3, v_r_665_);
lean_ctor_set(v_reuseFailAlloc_684_, 4, v_impl_641_);
v___x_680_ = v_reuseFailAlloc_684_;
goto v_reusejp_679_;
}
v_reusejp_679_:
{
lean_object* v___x_682_; 
if (v_isShared_659_ == 0)
{
lean_ctor_set(v___x_658_, 4, v___x_680_);
lean_ctor_set(v___x_658_, 3, v___y_675_);
lean_ctor_set(v___x_658_, 2, v_v_663_);
lean_ctor_set(v___x_658_, 1, v_k_662_);
lean_ctor_set(v___x_658_, 0, v___x_673_);
v___x_682_ = v___x_658_;
goto v_reusejp_681_;
}
else
{
lean_object* v_reuseFailAlloc_683_; 
v_reuseFailAlloc_683_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_683_, 0, v___x_673_);
lean_ctor_set(v_reuseFailAlloc_683_, 1, v_k_662_);
lean_ctor_set(v_reuseFailAlloc_683_, 2, v_v_663_);
lean_ctor_set(v_reuseFailAlloc_683_, 3, v___y_675_);
lean_ctor_set(v_reuseFailAlloc_683_, 4, v___x_680_);
v___x_682_ = v_reuseFailAlloc_683_;
goto v_reusejp_681_;
}
v_reusejp_681_:
{
return v___x_682_;
}
}
}
v___jp_686_:
{
lean_object* v___x_688_; lean_object* v___x_690_; 
v___x_688_ = lean_nat_add(v___x_685_, v___y_687_);
lean_dec(v___y_687_);
lean_dec(v___x_685_);
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 4, v_l_664_);
lean_ctor_set(v___x_153_, 3, v_l_647_);
lean_ctor_set(v___x_153_, 2, v_v_646_);
lean_ctor_set(v___x_153_, 1, v_k_645_);
lean_ctor_set(v___x_153_, 0, v___x_688_);
v___x_690_ = v___x_153_;
goto v_reusejp_689_;
}
else
{
lean_object* v_reuseFailAlloc_694_; 
v_reuseFailAlloc_694_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_694_, 0, v___x_688_);
lean_ctor_set(v_reuseFailAlloc_694_, 1, v_k_645_);
lean_ctor_set(v_reuseFailAlloc_694_, 2, v_v_646_);
lean_ctor_set(v_reuseFailAlloc_694_, 3, v_l_647_);
lean_ctor_set(v_reuseFailAlloc_694_, 4, v_l_664_);
v___x_690_ = v_reuseFailAlloc_694_;
goto v_reusejp_689_;
}
v_reusejp_689_:
{
lean_object* v___x_691_; 
v___x_691_ = lean_nat_add(v___x_642_, v_size_643_);
if (lean_obj_tag(v_r_665_) == 0)
{
lean_object* v_size_692_; 
v_size_692_ = lean_ctor_get(v_r_665_, 0);
lean_inc(v_size_692_);
v___y_675_ = v___x_690_;
v___y_676_ = v___x_691_;
v___y_677_ = v_size_692_;
goto v___jp_674_;
}
else
{
lean_object* v___x_693_; 
v___x_693_ = lean_unsigned_to_nat(0u);
v___y_675_ = v___x_690_;
v___y_676_ = v___x_691_;
v___y_677_ = v___x_693_;
goto v___jp_674_;
}
}
}
}
}
else
{
lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_708_; 
lean_del_object(v___x_153_);
v___x_703_ = lean_nat_add(v___x_642_, v_size_644_);
lean_dec(v_size_644_);
v___x_704_ = lean_nat_add(v___x_703_, v_size_643_);
lean_dec(v___x_703_);
v___x_705_ = lean_nat_add(v___x_642_, v_size_643_);
v___x_706_ = lean_nat_add(v___x_705_, v_size_661_);
lean_dec(v___x_705_);
lean_inc_ref(v_impl_641_);
if (v_isShared_659_ == 0)
{
lean_ctor_set(v___x_658_, 4, v_impl_641_);
lean_ctor_set(v___x_658_, 3, v_r_648_);
lean_ctor_set(v___x_658_, 2, v_v_149_);
lean_ctor_set(v___x_658_, 1, v_k_148_);
lean_ctor_set(v___x_658_, 0, v___x_706_);
v___x_708_ = v___x_658_;
goto v_reusejp_707_;
}
else
{
lean_object* v_reuseFailAlloc_721_; 
v_reuseFailAlloc_721_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_721_, 0, v___x_706_);
lean_ctor_set(v_reuseFailAlloc_721_, 1, v_k_148_);
lean_ctor_set(v_reuseFailAlloc_721_, 2, v_v_149_);
lean_ctor_set(v_reuseFailAlloc_721_, 3, v_r_648_);
lean_ctor_set(v_reuseFailAlloc_721_, 4, v_impl_641_);
v___x_708_ = v_reuseFailAlloc_721_;
goto v_reusejp_707_;
}
v_reusejp_707_:
{
lean_object* v___x_710_; uint8_t v_isShared_711_; uint8_t v_isSharedCheck_715_; 
v_isSharedCheck_715_ = !lean_is_exclusive(v_impl_641_);
if (v_isSharedCheck_715_ == 0)
{
lean_object* v_unused_716_; lean_object* v_unused_717_; lean_object* v_unused_718_; lean_object* v_unused_719_; lean_object* v_unused_720_; 
v_unused_716_ = lean_ctor_get(v_impl_641_, 4);
lean_dec(v_unused_716_);
v_unused_717_ = lean_ctor_get(v_impl_641_, 3);
lean_dec(v_unused_717_);
v_unused_718_ = lean_ctor_get(v_impl_641_, 2);
lean_dec(v_unused_718_);
v_unused_719_ = lean_ctor_get(v_impl_641_, 1);
lean_dec(v_unused_719_);
v_unused_720_ = lean_ctor_get(v_impl_641_, 0);
lean_dec(v_unused_720_);
v___x_710_ = v_impl_641_;
v_isShared_711_ = v_isSharedCheck_715_;
goto v_resetjp_709_;
}
else
{
lean_dec(v_impl_641_);
v___x_710_ = lean_box(0);
v_isShared_711_ = v_isSharedCheck_715_;
goto v_resetjp_709_;
}
v_resetjp_709_:
{
lean_object* v___x_713_; 
if (v_isShared_711_ == 0)
{
lean_ctor_set(v___x_710_, 4, v___x_708_);
lean_ctor_set(v___x_710_, 3, v_l_647_);
lean_ctor_set(v___x_710_, 2, v_v_646_);
lean_ctor_set(v___x_710_, 1, v_k_645_);
lean_ctor_set(v___x_710_, 0, v___x_704_);
v___x_713_ = v___x_710_;
goto v_reusejp_712_;
}
else
{
lean_object* v_reuseFailAlloc_714_; 
v_reuseFailAlloc_714_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_714_, 0, v___x_704_);
lean_ctor_set(v_reuseFailAlloc_714_, 1, v_k_645_);
lean_ctor_set(v_reuseFailAlloc_714_, 2, v_v_646_);
lean_ctor_set(v_reuseFailAlloc_714_, 3, v_l_647_);
lean_ctor_set(v_reuseFailAlloc_714_, 4, v___x_708_);
v___x_713_ = v_reuseFailAlloc_714_;
goto v_reusejp_712_;
}
v_reusejp_712_:
{
return v___x_713_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_728_; lean_object* v___x_729_; lean_object* v___x_731_; 
v_size_728_ = lean_ctor_get(v_impl_641_, 0);
v___x_729_ = lean_nat_add(v___x_642_, v_size_728_);
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 4, v_impl_641_);
lean_ctor_set(v___x_153_, 0, v___x_729_);
v___x_731_ = v___x_153_;
goto v_reusejp_730_;
}
else
{
lean_object* v_reuseFailAlloc_732_; 
v_reuseFailAlloc_732_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_732_, 0, v___x_729_);
lean_ctor_set(v_reuseFailAlloc_732_, 1, v_k_148_);
lean_ctor_set(v_reuseFailAlloc_732_, 2, v_v_149_);
lean_ctor_set(v_reuseFailAlloc_732_, 3, v_l_150_);
lean_ctor_set(v_reuseFailAlloc_732_, 4, v_impl_641_);
v___x_731_ = v_reuseFailAlloc_732_;
goto v_reusejp_730_;
}
v_reusejp_730_:
{
return v___x_731_;
}
}
}
else
{
if (lean_obj_tag(v_l_150_) == 0)
{
lean_object* v_l_733_; 
v_l_733_ = lean_ctor_get(v_l_150_, 3);
if (lean_obj_tag(v_l_733_) == 0)
{
lean_object* v_r_734_; 
lean_inc_ref(v_l_733_);
v_r_734_ = lean_ctor_get(v_l_150_, 4);
lean_inc(v_r_734_);
if (lean_obj_tag(v_r_734_) == 0)
{
lean_object* v_size_735_; lean_object* v_k_736_; lean_object* v_v_737_; lean_object* v___x_739_; uint8_t v_isShared_740_; uint8_t v_isSharedCheck_750_; 
v_size_735_ = lean_ctor_get(v_l_150_, 0);
v_k_736_ = lean_ctor_get(v_l_150_, 1);
v_v_737_ = lean_ctor_get(v_l_150_, 2);
v_isSharedCheck_750_ = !lean_is_exclusive(v_l_150_);
if (v_isSharedCheck_750_ == 0)
{
lean_object* v_unused_751_; lean_object* v_unused_752_; 
v_unused_751_ = lean_ctor_get(v_l_150_, 4);
lean_dec(v_unused_751_);
v_unused_752_ = lean_ctor_get(v_l_150_, 3);
lean_dec(v_unused_752_);
v___x_739_ = v_l_150_;
v_isShared_740_ = v_isSharedCheck_750_;
goto v_resetjp_738_;
}
else
{
lean_inc(v_v_737_);
lean_inc(v_k_736_);
lean_inc(v_size_735_);
lean_dec(v_l_150_);
v___x_739_ = lean_box(0);
v_isShared_740_ = v_isSharedCheck_750_;
goto v_resetjp_738_;
}
v_resetjp_738_:
{
lean_object* v_size_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_745_; 
v_size_741_ = lean_ctor_get(v_r_734_, 0);
v___x_742_ = lean_nat_add(v___x_642_, v_size_735_);
lean_dec(v_size_735_);
v___x_743_ = lean_nat_add(v___x_642_, v_size_741_);
if (v_isShared_740_ == 0)
{
lean_ctor_set(v___x_739_, 4, v_impl_641_);
lean_ctor_set(v___x_739_, 3, v_r_734_);
lean_ctor_set(v___x_739_, 2, v_v_149_);
lean_ctor_set(v___x_739_, 1, v_k_148_);
lean_ctor_set(v___x_739_, 0, v___x_743_);
v___x_745_ = v___x_739_;
goto v_reusejp_744_;
}
else
{
lean_object* v_reuseFailAlloc_749_; 
v_reuseFailAlloc_749_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_749_, 0, v___x_743_);
lean_ctor_set(v_reuseFailAlloc_749_, 1, v_k_148_);
lean_ctor_set(v_reuseFailAlloc_749_, 2, v_v_149_);
lean_ctor_set(v_reuseFailAlloc_749_, 3, v_r_734_);
lean_ctor_set(v_reuseFailAlloc_749_, 4, v_impl_641_);
v___x_745_ = v_reuseFailAlloc_749_;
goto v_reusejp_744_;
}
v_reusejp_744_:
{
lean_object* v___x_747_; 
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 4, v___x_745_);
lean_ctor_set(v___x_153_, 3, v_l_733_);
lean_ctor_set(v___x_153_, 2, v_v_737_);
lean_ctor_set(v___x_153_, 1, v_k_736_);
lean_ctor_set(v___x_153_, 0, v___x_742_);
v___x_747_ = v___x_153_;
goto v_reusejp_746_;
}
else
{
lean_object* v_reuseFailAlloc_748_; 
v_reuseFailAlloc_748_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_748_, 0, v___x_742_);
lean_ctor_set(v_reuseFailAlloc_748_, 1, v_k_736_);
lean_ctor_set(v_reuseFailAlloc_748_, 2, v_v_737_);
lean_ctor_set(v_reuseFailAlloc_748_, 3, v_l_733_);
lean_ctor_set(v_reuseFailAlloc_748_, 4, v___x_745_);
v___x_747_ = v_reuseFailAlloc_748_;
goto v_reusejp_746_;
}
v_reusejp_746_:
{
return v___x_747_;
}
}
}
}
else
{
lean_object* v_k_753_; lean_object* v_v_754_; lean_object* v___x_756_; uint8_t v_isShared_757_; uint8_t v_isSharedCheck_765_; 
v_k_753_ = lean_ctor_get(v_l_150_, 1);
v_v_754_ = lean_ctor_get(v_l_150_, 2);
v_isSharedCheck_765_ = !lean_is_exclusive(v_l_150_);
if (v_isSharedCheck_765_ == 0)
{
lean_object* v_unused_766_; lean_object* v_unused_767_; lean_object* v_unused_768_; 
v_unused_766_ = lean_ctor_get(v_l_150_, 4);
lean_dec(v_unused_766_);
v_unused_767_ = lean_ctor_get(v_l_150_, 3);
lean_dec(v_unused_767_);
v_unused_768_ = lean_ctor_get(v_l_150_, 0);
lean_dec(v_unused_768_);
v___x_756_ = v_l_150_;
v_isShared_757_ = v_isSharedCheck_765_;
goto v_resetjp_755_;
}
else
{
lean_inc(v_v_754_);
lean_inc(v_k_753_);
lean_dec(v_l_150_);
v___x_756_ = lean_box(0);
v_isShared_757_ = v_isSharedCheck_765_;
goto v_resetjp_755_;
}
v_resetjp_755_:
{
lean_object* v___x_758_; lean_object* v___x_760_; 
v___x_758_ = lean_unsigned_to_nat(3u);
if (v_isShared_757_ == 0)
{
lean_ctor_set(v___x_756_, 3, v_r_734_);
lean_ctor_set(v___x_756_, 2, v_v_149_);
lean_ctor_set(v___x_756_, 1, v_k_148_);
lean_ctor_set(v___x_756_, 0, v___x_642_);
v___x_760_ = v___x_756_;
goto v_reusejp_759_;
}
else
{
lean_object* v_reuseFailAlloc_764_; 
v_reuseFailAlloc_764_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_764_, 0, v___x_642_);
lean_ctor_set(v_reuseFailAlloc_764_, 1, v_k_148_);
lean_ctor_set(v_reuseFailAlloc_764_, 2, v_v_149_);
lean_ctor_set(v_reuseFailAlloc_764_, 3, v_r_734_);
lean_ctor_set(v_reuseFailAlloc_764_, 4, v_r_734_);
v___x_760_ = v_reuseFailAlloc_764_;
goto v_reusejp_759_;
}
v_reusejp_759_:
{
lean_object* v___x_762_; 
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 4, v___x_760_);
lean_ctor_set(v___x_153_, 3, v_l_733_);
lean_ctor_set(v___x_153_, 2, v_v_754_);
lean_ctor_set(v___x_153_, 1, v_k_753_);
lean_ctor_set(v___x_153_, 0, v___x_758_);
v___x_762_ = v___x_153_;
goto v_reusejp_761_;
}
else
{
lean_object* v_reuseFailAlloc_763_; 
v_reuseFailAlloc_763_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_763_, 0, v___x_758_);
lean_ctor_set(v_reuseFailAlloc_763_, 1, v_k_753_);
lean_ctor_set(v_reuseFailAlloc_763_, 2, v_v_754_);
lean_ctor_set(v_reuseFailAlloc_763_, 3, v_l_733_);
lean_ctor_set(v_reuseFailAlloc_763_, 4, v___x_760_);
v___x_762_ = v_reuseFailAlloc_763_;
goto v_reusejp_761_;
}
v_reusejp_761_:
{
return v___x_762_;
}
}
}
}
}
else
{
lean_object* v_r_769_; 
v_r_769_ = lean_ctor_get(v_l_150_, 4);
lean_inc(v_r_769_);
if (lean_obj_tag(v_r_769_) == 0)
{
lean_object* v_k_770_; lean_object* v_v_771_; lean_object* v___x_773_; uint8_t v_isShared_774_; uint8_t v_isSharedCheck_794_; 
lean_inc(v_l_733_);
v_k_770_ = lean_ctor_get(v_l_150_, 1);
v_v_771_ = lean_ctor_get(v_l_150_, 2);
v_isSharedCheck_794_ = !lean_is_exclusive(v_l_150_);
if (v_isSharedCheck_794_ == 0)
{
lean_object* v_unused_795_; lean_object* v_unused_796_; lean_object* v_unused_797_; 
v_unused_795_ = lean_ctor_get(v_l_150_, 4);
lean_dec(v_unused_795_);
v_unused_796_ = lean_ctor_get(v_l_150_, 3);
lean_dec(v_unused_796_);
v_unused_797_ = lean_ctor_get(v_l_150_, 0);
lean_dec(v_unused_797_);
v___x_773_ = v_l_150_;
v_isShared_774_ = v_isSharedCheck_794_;
goto v_resetjp_772_;
}
else
{
lean_inc(v_v_771_);
lean_inc(v_k_770_);
lean_dec(v_l_150_);
v___x_773_ = lean_box(0);
v_isShared_774_ = v_isSharedCheck_794_;
goto v_resetjp_772_;
}
v_resetjp_772_:
{
lean_object* v_k_775_; lean_object* v_v_776_; lean_object* v___x_778_; uint8_t v_isShared_779_; uint8_t v_isSharedCheck_790_; 
v_k_775_ = lean_ctor_get(v_r_769_, 1);
v_v_776_ = lean_ctor_get(v_r_769_, 2);
v_isSharedCheck_790_ = !lean_is_exclusive(v_r_769_);
if (v_isSharedCheck_790_ == 0)
{
lean_object* v_unused_791_; lean_object* v_unused_792_; lean_object* v_unused_793_; 
v_unused_791_ = lean_ctor_get(v_r_769_, 4);
lean_dec(v_unused_791_);
v_unused_792_ = lean_ctor_get(v_r_769_, 3);
lean_dec(v_unused_792_);
v_unused_793_ = lean_ctor_get(v_r_769_, 0);
lean_dec(v_unused_793_);
v___x_778_ = v_r_769_;
v_isShared_779_ = v_isSharedCheck_790_;
goto v_resetjp_777_;
}
else
{
lean_inc(v_v_776_);
lean_inc(v_k_775_);
lean_dec(v_r_769_);
v___x_778_ = lean_box(0);
v_isShared_779_ = v_isSharedCheck_790_;
goto v_resetjp_777_;
}
v_resetjp_777_:
{
lean_object* v___x_780_; lean_object* v___x_782_; 
v___x_780_ = lean_unsigned_to_nat(3u);
if (v_isShared_779_ == 0)
{
lean_ctor_set(v___x_778_, 4, v_l_733_);
lean_ctor_set(v___x_778_, 3, v_l_733_);
lean_ctor_set(v___x_778_, 2, v_v_771_);
lean_ctor_set(v___x_778_, 1, v_k_770_);
lean_ctor_set(v___x_778_, 0, v___x_642_);
v___x_782_ = v___x_778_;
goto v_reusejp_781_;
}
else
{
lean_object* v_reuseFailAlloc_789_; 
v_reuseFailAlloc_789_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_789_, 0, v___x_642_);
lean_ctor_set(v_reuseFailAlloc_789_, 1, v_k_770_);
lean_ctor_set(v_reuseFailAlloc_789_, 2, v_v_771_);
lean_ctor_set(v_reuseFailAlloc_789_, 3, v_l_733_);
lean_ctor_set(v_reuseFailAlloc_789_, 4, v_l_733_);
v___x_782_ = v_reuseFailAlloc_789_;
goto v_reusejp_781_;
}
v_reusejp_781_:
{
lean_object* v___x_784_; 
if (v_isShared_774_ == 0)
{
lean_ctor_set(v___x_773_, 4, v_l_733_);
lean_ctor_set(v___x_773_, 2, v_v_149_);
lean_ctor_set(v___x_773_, 1, v_k_148_);
lean_ctor_set(v___x_773_, 0, v___x_642_);
v___x_784_ = v___x_773_;
goto v_reusejp_783_;
}
else
{
lean_object* v_reuseFailAlloc_788_; 
v_reuseFailAlloc_788_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_788_, 0, v___x_642_);
lean_ctor_set(v_reuseFailAlloc_788_, 1, v_k_148_);
lean_ctor_set(v_reuseFailAlloc_788_, 2, v_v_149_);
lean_ctor_set(v_reuseFailAlloc_788_, 3, v_l_733_);
lean_ctor_set(v_reuseFailAlloc_788_, 4, v_l_733_);
v___x_784_ = v_reuseFailAlloc_788_;
goto v_reusejp_783_;
}
v_reusejp_783_:
{
lean_object* v___x_786_; 
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 4, v___x_784_);
lean_ctor_set(v___x_153_, 3, v___x_782_);
lean_ctor_set(v___x_153_, 2, v_v_776_);
lean_ctor_set(v___x_153_, 1, v_k_775_);
lean_ctor_set(v___x_153_, 0, v___x_780_);
v___x_786_ = v___x_153_;
goto v_reusejp_785_;
}
else
{
lean_object* v_reuseFailAlloc_787_; 
v_reuseFailAlloc_787_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_787_, 0, v___x_780_);
lean_ctor_set(v_reuseFailAlloc_787_, 1, v_k_775_);
lean_ctor_set(v_reuseFailAlloc_787_, 2, v_v_776_);
lean_ctor_set(v_reuseFailAlloc_787_, 3, v___x_782_);
lean_ctor_set(v_reuseFailAlloc_787_, 4, v___x_784_);
v___x_786_ = v_reuseFailAlloc_787_;
goto v_reusejp_785_;
}
v_reusejp_785_:
{
return v___x_786_;
}
}
}
}
}
}
else
{
lean_object* v___x_798_; lean_object* v___x_800_; 
v___x_798_ = lean_unsigned_to_nat(2u);
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 4, v_r_769_);
lean_ctor_set(v___x_153_, 0, v___x_798_);
v___x_800_ = v___x_153_;
goto v_reusejp_799_;
}
else
{
lean_object* v_reuseFailAlloc_801_; 
v_reuseFailAlloc_801_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_801_, 0, v___x_798_);
lean_ctor_set(v_reuseFailAlloc_801_, 1, v_k_148_);
lean_ctor_set(v_reuseFailAlloc_801_, 2, v_v_149_);
lean_ctor_set(v_reuseFailAlloc_801_, 3, v_l_150_);
lean_ctor_set(v_reuseFailAlloc_801_, 4, v_r_769_);
v___x_800_ = v_reuseFailAlloc_801_;
goto v_reusejp_799_;
}
v_reusejp_799_:
{
return v___x_800_;
}
}
}
}
else
{
lean_object* v___x_803_; 
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 4, v_l_150_);
lean_ctor_set(v___x_153_, 0, v___x_642_);
v___x_803_ = v___x_153_;
goto v_reusejp_802_;
}
else
{
lean_object* v_reuseFailAlloc_804_; 
v_reuseFailAlloc_804_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_804_, 0, v___x_642_);
lean_ctor_set(v_reuseFailAlloc_804_, 1, v_k_148_);
lean_ctor_set(v_reuseFailAlloc_804_, 2, v_v_149_);
lean_ctor_set(v_reuseFailAlloc_804_, 3, v_l_150_);
lean_ctor_set(v_reuseFailAlloc_804_, 4, v_l_150_);
v___x_803_ = v_reuseFailAlloc_804_;
goto v_reusejp_802_;
}
v_reusejp_802_:
{
return v___x_803_;
}
}
}
}
}
}
}
else
{
return v_t_147_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1___redArg___boxed(lean_object* v_k_807_, lean_object* v_t_808_){
_start:
{
lean_object* v_res_809_; 
v_res_809_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1___redArg(v_k_807_, v_t_808_);
lean_dec(v_k_807_);
return v_res_809_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__3(lean_object* v_as_810_, size_t v_i_811_, size_t v_stop_812_, lean_object* v_b_813_){
_start:
{
uint8_t v___x_814_; 
v___x_814_ = lean_usize_dec_eq(v_i_811_, v_stop_812_);
if (v___x_814_ == 0)
{
lean_object* v___x_815_; lean_object* v___x_816_; size_t v___x_817_; size_t v___x_818_; 
v___x_815_ = lean_array_uget_borrowed(v_as_810_, v_i_811_);
v___x_816_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1___redArg(v___x_815_, v_b_813_);
v___x_817_ = ((size_t)1ULL);
v___x_818_ = lean_usize_add(v_i_811_, v___x_817_);
v_i_811_ = v___x_818_;
v_b_813_ = v___x_816_;
goto _start;
}
else
{
return v_b_813_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__3___boxed(lean_object* v_as_820_, lean_object* v_i_821_, lean_object* v_stop_822_, lean_object* v_b_823_){
_start:
{
size_t v_i_boxed_824_; size_t v_stop_boxed_825_; lean_object* v_res_826_; 
v_i_boxed_824_ = lean_unbox_usize(v_i_821_);
lean_dec(v_i_821_);
v_stop_boxed_825_ = lean_unbox_usize(v_stop_822_);
lean_dec(v_stop_822_);
v_res_826_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__3(v_as_820_, v_i_boxed_824_, v_stop_boxed_825_, v_b_823_);
lean_dec_ref(v_as_820_);
return v_res_826_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2_spec__2(lean_object* v_init_827_, lean_object* v_x_828_){
_start:
{
if (lean_obj_tag(v_x_828_) == 0)
{
lean_object* v_k_829_; lean_object* v_l_830_; lean_object* v_r_831_; lean_object* v___x_832_; lean_object* v___x_833_; 
v_k_829_ = lean_ctor_get(v_x_828_, 1);
lean_inc(v_k_829_);
v_l_830_ = lean_ctor_get(v_x_828_, 3);
lean_inc(v_l_830_);
v_r_831_ = lean_ctor_get(v_x_828_, 4);
lean_inc(v_r_831_);
lean_dec_ref_known(v_x_828_, 5);
v___x_832_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2_spec__2(v_init_827_, v_l_830_);
v___x_833_ = lean_array_push(v___x_832_, v_k_829_);
v_init_827_ = v___x_833_;
v_x_828_ = v_r_831_;
goto _start;
}
else
{
return v_init_827_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__0(lean_object* v_as_835_, size_t v_i_836_, size_t v_stop_837_, lean_object* v_b_838_, lean_object* v___y_839_, lean_object* v___y_840_){
_start:
{
uint8_t v___x_841_; 
v___x_841_ = lean_usize_dec_eq(v_i_836_, v_stop_837_);
if (v___x_841_ == 0)
{
lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v_fst_844_; lean_object* v_snd_845_; size_t v___x_846_; size_t v___x_847_; 
v___x_842_ = lean_array_uget_borrowed(v_as_835_, v_i_836_);
lean_inc(v___x_842_);
v___x_843_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect(v___x_842_, v___y_839_, v___y_840_);
v_fst_844_ = lean_ctor_get(v___x_843_, 0);
lean_inc(v_fst_844_);
v_snd_845_ = lean_ctor_get(v___x_843_, 1);
lean_inc(v_snd_845_);
lean_dec_ref(v___x_843_);
v___x_846_ = ((size_t)1ULL);
v___x_847_ = lean_usize_add(v_i_836_, v___x_846_);
v_i_836_ = v___x_847_;
v_b_838_ = v_fst_844_;
v___y_840_ = v_snd_845_;
goto _start;
}
else
{
lean_object* v___x_849_; 
v___x_849_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_849_, 0, v_b_838_);
lean_ctor_set(v___x_849_, 1, v___y_840_);
return v___x_849_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(lean_object* v_e_850_, lean_object* v___y_851_, lean_object* v___y_852_){
_start:
{
lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; uint8_t v___x_857_; 
v___x_853_ = l_Lean_Expr_getUsedConstants(v_e_850_);
v___x_854_ = lean_unsigned_to_nat(0u);
v___x_855_ = lean_array_get_size(v___x_853_);
v___x_856_ = lean_box(0);
v___x_857_ = lean_nat_dec_lt(v___x_854_, v___x_855_);
if (v___x_857_ == 0)
{
lean_object* v___x_858_; 
lean_dec_ref(v___x_853_);
v___x_858_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_858_, 0, v___x_856_);
lean_ctor_set(v___x_858_, 1, v___y_852_);
return v___x_858_;
}
else
{
size_t v___x_859_; size_t v___x_860_; lean_object* v___x_861_; 
v___x_859_ = ((size_t)0ULL);
v___x_860_ = lean_usize_of_nat(v___x_855_);
v___x_861_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__0(v___x_853_, v___x_859_, v___x_860_, v___x_856_, v___y_851_, v___y_852_);
lean_dec_ref(v___x_853_);
return v___x_861_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect(lean_object* v_c_862_, lean_object* v_a_863_, lean_object* v_a_864_){
_start:
{
lean_object* v___y_866_; lean_object* v_env_869_; uint8_t v_localOnly_870_; lean_object* v_seen_871_; lean_object* v_axioms_872_; lean_object* v_unresolved_873_; lean_object* v_index_874_; lean_object* v_stack_875_; lean_object* v_lowlink_876_; lean_object* v___y_878_; lean_object* v___y_879_; lean_object* v_seen_880_; lean_object* v_index_881_; lean_object* v_stack_882_; lean_object* v_lowlink_883_; lean_object* v___x_892_; 
v_env_869_ = lean_ctor_get(v_a_863_, 0);
v_localOnly_870_ = lean_ctor_get_uint8(v_a_863_, sizeof(void*)*1);
v_seen_871_ = lean_ctor_get(v_a_864_, 0);
v_axioms_872_ = lean_ctor_get(v_a_864_, 1);
v_unresolved_873_ = lean_ctor_get(v_a_864_, 2);
v_index_874_ = lean_ctor_get(v_a_864_, 3);
v_stack_875_ = lean_ctor_get(v_a_864_, 4);
v_lowlink_876_ = lean_ctor_get(v_a_864_, 5);
v___x_892_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_seen_871_, v_c_862_);
if (lean_obj_tag(v___x_892_) == 1)
{
lean_object* v___x_894_; uint8_t v_isShared_895_; uint8_t v_isSharedCheck_912_; 
lean_inc(v_lowlink_876_);
lean_inc_ref(v_stack_875_);
lean_inc(v_index_874_);
lean_inc(v_unresolved_873_);
lean_inc(v_axioms_872_);
lean_inc(v_seen_871_);
lean_dec(v_c_862_);
v_isSharedCheck_912_ = !lean_is_exclusive(v_a_864_);
if (v_isSharedCheck_912_ == 0)
{
lean_object* v_unused_913_; lean_object* v_unused_914_; lean_object* v_unused_915_; lean_object* v_unused_916_; lean_object* v_unused_917_; lean_object* v_unused_918_; 
v_unused_913_ = lean_ctor_get(v_a_864_, 5);
lean_dec(v_unused_913_);
v_unused_914_ = lean_ctor_get(v_a_864_, 4);
lean_dec(v_unused_914_);
v_unused_915_ = lean_ctor_get(v_a_864_, 3);
lean_dec(v_unused_915_);
v_unused_916_ = lean_ctor_get(v_a_864_, 2);
lean_dec(v_unused_916_);
v_unused_917_ = lean_ctor_get(v_a_864_, 1);
lean_dec(v_unused_917_);
v_unused_918_ = lean_ctor_get(v_a_864_, 0);
lean_dec(v_unused_918_);
v___x_894_ = v_a_864_;
v_isShared_895_ = v_isSharedCheck_912_;
goto v_resetjp_893_;
}
else
{
lean_dec(v_a_864_);
v___x_894_ = lean_box(0);
v_isShared_895_ = v_isSharedCheck_912_;
goto v_resetjp_893_;
}
v_resetjp_893_:
{
lean_object* v_val_896_; lean_object* v_axioms_897_; lean_object* v_unresolved_898_; lean_object* v___x_900_; uint8_t v_isShared_901_; uint8_t v_isSharedCheck_911_; 
v_val_896_ = lean_ctor_get(v___x_892_, 0);
lean_inc(v_val_896_);
lean_dec_ref_known(v___x_892_, 1);
v_axioms_897_ = lean_ctor_get(v_val_896_, 0);
v_unresolved_898_ = lean_ctor_get(v_val_896_, 1);
v_isSharedCheck_911_ = !lean_is_exclusive(v_val_896_);
if (v_isSharedCheck_911_ == 0)
{
v___x_900_ = v_val_896_;
v_isShared_901_ = v_isSharedCheck_911_;
goto v_resetjp_899_;
}
else
{
lean_inc(v_unresolved_898_);
lean_inc(v_axioms_897_);
lean_dec(v_val_896_);
v___x_900_ = lean_box(0);
v_isShared_901_ = v_isSharedCheck_911_;
goto v_resetjp_899_;
}
v_resetjp_899_:
{
lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_905_; 
v___x_902_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray(v_axioms_872_, v_axioms_897_);
lean_dec_ref(v_axioms_897_);
v___x_903_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray(v_unresolved_873_, v_unresolved_898_);
lean_dec_ref(v_unresolved_898_);
if (v_isShared_895_ == 0)
{
lean_ctor_set(v___x_894_, 2, v___x_903_);
lean_ctor_set(v___x_894_, 1, v___x_902_);
v___x_905_ = v___x_894_;
goto v_reusejp_904_;
}
else
{
lean_object* v_reuseFailAlloc_910_; 
v_reuseFailAlloc_910_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_910_, 0, v_seen_871_);
lean_ctor_set(v_reuseFailAlloc_910_, 1, v___x_902_);
lean_ctor_set(v_reuseFailAlloc_910_, 2, v___x_903_);
lean_ctor_set(v_reuseFailAlloc_910_, 3, v_index_874_);
lean_ctor_set(v_reuseFailAlloc_910_, 4, v_stack_875_);
lean_ctor_set(v_reuseFailAlloc_910_, 5, v_lowlink_876_);
v___x_905_ = v_reuseFailAlloc_910_;
goto v_reusejp_904_;
}
v_reusejp_904_:
{
lean_object* v___x_906_; lean_object* v___x_908_; 
v___x_906_ = lean_box(0);
if (v_isShared_901_ == 0)
{
lean_ctor_set(v___x_900_, 1, v___x_905_);
lean_ctor_set(v___x_900_, 0, v___x_906_);
v___x_908_ = v___x_900_;
goto v_reusejp_907_;
}
else
{
lean_object* v_reuseFailAlloc_909_; 
v_reuseFailAlloc_909_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_909_, 0, v___x_906_);
lean_ctor_set(v_reuseFailAlloc_909_, 1, v___x_905_);
v___x_908_ = v_reuseFailAlloc_909_;
goto v_reusejp_907_;
}
v_reusejp_907_:
{
return v___x_908_;
}
}
}
}
}
else
{
lean_object* v___x_919_; 
lean_dec(v___x_892_);
v___x_919_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_index_874_, v_c_862_);
if (lean_obj_tag(v___x_919_) == 1)
{
lean_object* v_val_920_; uint8_t v___x_921_; 
lean_dec(v_c_862_);
v_val_920_ = lean_ctor_get(v___x_919_, 0);
lean_inc(v_val_920_);
lean_dec_ref_known(v___x_919_, 1);
v___x_921_ = lean_nat_dec_le(v_lowlink_876_, v_val_920_);
if (v___x_921_ == 0)
{
lean_object* v___x_923_; uint8_t v_isShared_924_; uint8_t v_isSharedCheck_928_; 
lean_inc_ref(v_stack_875_);
lean_inc(v_index_874_);
lean_inc(v_unresolved_873_);
lean_inc(v_axioms_872_);
lean_inc(v_seen_871_);
v_isSharedCheck_928_ = !lean_is_exclusive(v_a_864_);
if (v_isSharedCheck_928_ == 0)
{
lean_object* v_unused_929_; lean_object* v_unused_930_; lean_object* v_unused_931_; lean_object* v_unused_932_; lean_object* v_unused_933_; lean_object* v_unused_934_; 
v_unused_929_ = lean_ctor_get(v_a_864_, 5);
lean_dec(v_unused_929_);
v_unused_930_ = lean_ctor_get(v_a_864_, 4);
lean_dec(v_unused_930_);
v_unused_931_ = lean_ctor_get(v_a_864_, 3);
lean_dec(v_unused_931_);
v_unused_932_ = lean_ctor_get(v_a_864_, 2);
lean_dec(v_unused_932_);
v_unused_933_ = lean_ctor_get(v_a_864_, 1);
lean_dec(v_unused_933_);
v_unused_934_ = lean_ctor_get(v_a_864_, 0);
lean_dec(v_unused_934_);
v___x_923_ = v_a_864_;
v_isShared_924_ = v_isSharedCheck_928_;
goto v_resetjp_922_;
}
else
{
lean_dec(v_a_864_);
v___x_923_ = lean_box(0);
v_isShared_924_ = v_isSharedCheck_928_;
goto v_resetjp_922_;
}
v_resetjp_922_:
{
lean_object* v___x_926_; 
if (v_isShared_924_ == 0)
{
lean_ctor_set(v___x_923_, 5, v_val_920_);
v___x_926_ = v___x_923_;
goto v_reusejp_925_;
}
else
{
lean_object* v_reuseFailAlloc_927_; 
v_reuseFailAlloc_927_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_927_, 0, v_seen_871_);
lean_ctor_set(v_reuseFailAlloc_927_, 1, v_axioms_872_);
lean_ctor_set(v_reuseFailAlloc_927_, 2, v_unresolved_873_);
lean_ctor_set(v_reuseFailAlloc_927_, 3, v_index_874_);
lean_ctor_set(v_reuseFailAlloc_927_, 4, v_stack_875_);
lean_ctor_set(v_reuseFailAlloc_927_, 5, v_val_920_);
v___x_926_ = v_reuseFailAlloc_927_;
goto v_reusejp_925_;
}
v_reusejp_925_:
{
v___y_866_ = v___x_926_;
goto v___jp_865_;
}
}
}
else
{
lean_dec(v_val_920_);
v___y_866_ = v_a_864_;
goto v___jp_865_;
}
}
else
{
lean_object* v___x_936_; uint8_t v_isShared_937_; uint8_t v_isSharedCheck_1174_; 
lean_inc(v_lowlink_876_);
lean_inc_ref(v_stack_875_);
lean_inc(v_index_874_);
lean_inc(v_unresolved_873_);
lean_inc(v_axioms_872_);
lean_inc(v_seen_871_);
lean_dec(v___x_919_);
v_isSharedCheck_1174_ = !lean_is_exclusive(v_a_864_);
if (v_isSharedCheck_1174_ == 0)
{
lean_object* v_unused_1175_; lean_object* v_unused_1176_; lean_object* v_unused_1177_; lean_object* v_unused_1178_; lean_object* v_unused_1179_; lean_object* v_unused_1180_; 
v_unused_1175_ = lean_ctor_get(v_a_864_, 5);
lean_dec(v_unused_1175_);
v_unused_1176_ = lean_ctor_get(v_a_864_, 4);
lean_dec(v_unused_1176_);
v_unused_1177_ = lean_ctor_get(v_a_864_, 3);
lean_dec(v_unused_1177_);
v_unused_1178_ = lean_ctor_get(v_a_864_, 2);
lean_dec(v_unused_1178_);
v_unused_1179_ = lean_ctor_get(v_a_864_, 1);
lean_dec(v_unused_1179_);
v_unused_1180_ = lean_ctor_get(v_a_864_, 0);
lean_dec(v_unused_1180_);
v___x_936_ = v_a_864_;
v_isShared_937_ = v_isSharedCheck_1174_;
goto v_resetjp_935_;
}
else
{
lean_dec(v_a_864_);
v___x_936_ = lean_box(0);
v_isShared_937_ = v_isSharedCheck_1174_;
goto v_resetjp_935_;
}
v_resetjp_935_:
{
lean_object* v___x_938_; lean_object* v___y_940_; lean_object* v___y_941_; lean_object* v___y_942_; lean_object* v___y_943_; lean_object* v___y_944_; lean_object* v___y_945_; lean_object* v___y_946_; lean_object* v___y_947_; lean_object* v___y_950_; lean_object* v___y_951_; lean_object* v___y_952_; lean_object* v___y_953_; lean_object* v___y_954_; lean_object* v___y_955_; lean_object* v___y_956_; lean_object* v___y_957_; lean_object* v___y_958_; lean_object* v___y_959_; lean_object* v___y_960_; lean_object* v___y_966_; lean_object* v___y_967_; lean_object* v___y_968_; lean_object* v___y_969_; lean_object* v___y_970_; lean_object* v___y_971_; lean_object* v___y_972_; lean_object* v___y_973_; lean_object* v___y_974_; lean_object* v___y_975_; lean_object* v___y_990_; lean_object* v___y_991_; lean_object* v___y_992_; lean_object* v___y_993_; lean_object* v___y_994_; lean_object* v___y_995_; lean_object* v___y_996_; lean_object* v___y_997_; lean_object* v___y_998_; lean_object* v___y_999_; lean_object* v___y_1000_; lean_object* v___y_1001_; lean_object* v___y_1002_; lean_object* v___y_1005_; lean_object* v___y_1006_; lean_object* v___y_1007_; lean_object* v___y_1008_; lean_object* v___y_1009_; lean_object* v___y_1010_; lean_object* v___y_1011_; lean_object* v___y_1012_; lean_object* v___y_1013_; lean_object* v___y_1014_; lean_object* v___y_1015_; lean_object* v___y_1016_; lean_object* v___y_1017_; lean_object* v___y_1020_; lean_object* v___y_1021_; lean_object* v___y_1022_; lean_object* v___y_1023_; lean_object* v___y_1024_; lean_object* v___y_1025_; lean_object* v___y_1026_; lean_object* v___y_1027_; lean_object* v___y_1028_; lean_object* v___y_1029_; lean_object* v___y_1030_; lean_object* v___y_1038_; lean_object* v___y_1039_; lean_object* v___y_1040_; lean_object* v___y_1041_; lean_object* v___y_1042_; lean_object* v___y_1043_; lean_object* v___y_1044_; lean_object* v___y_1045_; lean_object* v___y_1046_; lean_object* v___y_1047_; lean_object* v___y_1050_; lean_object* v___y_1051_; lean_object* v___y_1052_; lean_object* v___y_1053_; lean_object* v___y_1054_; lean_object* v___y_1055_; lean_object* v___y_1056_; lean_object* v___y_1057_; lean_object* v___y_1058_; lean_object* v___y_1059_; lean_object* v___y_1060_; lean_object* v___y_1061_; lean_object* v___y_1062_; lean_object* v___y_1065_; lean_object* v___y_1066_; lean_object* v___y_1067_; lean_object* v___y_1068_; lean_object* v___y_1069_; lean_object* v___y_1070_; lean_object* v___y_1071_; lean_object* v___y_1072_; lean_object* v___y_1073_; lean_object* v___y_1074_; lean_object* v___y_1075_; lean_object* v___y_1076_; lean_object* v___y_1077_; lean_object* v___y_1080_; lean_object* v___y_1081_; lean_object* v___y_1082_; lean_object* v___y_1083_; lean_object* v___y_1084_; lean_object* v___y_1085_; lean_object* v___y_1086_; lean_object* v___y_1087_; lean_object* v___y_1097_; lean_object* v_seen_1098_; lean_object* v_axioms_1099_; lean_object* v_unresolved_1100_; lean_object* v_index_1101_; lean_object* v_stack_1102_; lean_object* v_lowlink_1103_; lean_object* v___y_1107_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1118_; 
v___x_938_ = lean_array_get_size(v_stack_875_);
v___x_1114_ = l_Lean_NameSet_empty;
lean_inc_n(v_c_862_, 2);
v___x_1115_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_c_862_, v___x_938_, v_index_874_);
v___x_1116_ = lean_array_push(v_stack_875_, v_c_862_);
lean_inc_ref(v___x_1116_);
lean_inc(v___x_1115_);
lean_inc(v_seen_871_);
if (v_isShared_937_ == 0)
{
lean_ctor_set(v___x_936_, 5, v___x_938_);
lean_ctor_set(v___x_936_, 4, v___x_1116_);
lean_ctor_set(v___x_936_, 3, v___x_1115_);
lean_ctor_set(v___x_936_, 2, v___x_1114_);
lean_ctor_set(v___x_936_, 1, v___x_1114_);
v___x_1118_ = v___x_936_;
goto v_reusejp_1117_;
}
else
{
lean_object* v_reuseFailAlloc_1173_; 
v_reuseFailAlloc_1173_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1173_, 0, v_seen_871_);
lean_ctor_set(v_reuseFailAlloc_1173_, 1, v___x_1114_);
lean_ctor_set(v_reuseFailAlloc_1173_, 2, v___x_1114_);
lean_ctor_set(v_reuseFailAlloc_1173_, 3, v___x_1115_);
lean_ctor_set(v_reuseFailAlloc_1173_, 4, v___x_1116_);
lean_ctor_set(v_reuseFailAlloc_1173_, 5, v___x_938_);
v___x_1118_ = v_reuseFailAlloc_1173_;
goto v_reusejp_1117_;
}
v___jp_939_:
{
lean_object* v___x_948_; 
lean_dec(v___y_946_);
lean_dec(v___y_942_);
v___x_948_ = l_Array_shrink___redArg(v___y_943_, v___x_938_);
v___y_878_ = v___y_941_;
v___y_879_ = v___y_944_;
v_seen_880_ = v___y_940_;
v_index_881_ = v___y_947_;
v_stack_882_ = v___x_948_;
v_lowlink_883_ = v___y_945_;
goto v___jp_877_;
}
v___jp_949_:
{
uint8_t v___x_961_; 
v___x_961_ = lean_nat_dec_lt(v___y_951_, v___y_956_);
lean_dec(v___y_951_);
if (v___x_961_ == 0)
{
lean_dec(v___y_956_);
lean_dec_ref(v___y_950_);
v___y_940_ = v___y_960_;
v___y_941_ = v___y_955_;
v___y_942_ = v___y_954_;
v___y_943_ = v___y_953_;
v___y_944_ = v___y_958_;
v___y_945_ = v___y_957_;
v___y_946_ = v___y_959_;
v___y_947_ = v___y_952_;
goto v___jp_939_;
}
else
{
size_t v___x_962_; size_t v___x_963_; lean_object* v___x_964_; 
v___x_962_ = ((size_t)0ULL);
v___x_963_ = lean_usize_of_nat(v___y_956_);
lean_dec(v___y_956_);
v___x_964_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__3(v___y_950_, v___x_962_, v___x_963_, v___y_952_);
lean_dec_ref(v___y_950_);
v___y_940_ = v___y_960_;
v___y_941_ = v___y_955_;
v___y_942_ = v___y_954_;
v___y_943_ = v___y_953_;
v___y_944_ = v___y_958_;
v___y_945_ = v___y_957_;
v___y_946_ = v___y_959_;
v___y_947_ = v___x_964_;
goto v___jp_939_;
}
}
v___jp_965_:
{
uint8_t v___x_976_; 
v___x_976_ = lean_nat_dec_eq(v___y_972_, v___x_938_);
if (v___x_976_ == 0)
{
lean_object* v_seen_977_; lean_object* v_index_978_; lean_object* v_stack_979_; lean_object* v_lowlink_980_; 
lean_dec(v___y_974_);
lean_dec(v___y_973_);
lean_dec(v___y_972_);
lean_dec_ref(v___y_970_);
lean_dec(v___y_969_);
lean_dec(v___y_968_);
lean_dec(v___y_966_);
v_seen_977_ = lean_ctor_get(v___y_967_, 0);
lean_inc(v_seen_977_);
v_index_978_ = lean_ctor_get(v___y_967_, 3);
lean_inc(v_index_978_);
v_stack_979_ = lean_ctor_get(v___y_967_, 4);
lean_inc_ref(v_stack_979_);
v_lowlink_980_ = lean_ctor_get(v___y_967_, 5);
lean_inc(v_lowlink_980_);
lean_dec_ref(v___y_967_);
v___y_878_ = v___y_971_;
v___y_879_ = v___y_975_;
v_seen_880_ = v_seen_977_;
v_index_881_ = v_index_978_;
v_stack_882_ = v_stack_979_;
v_lowlink_883_ = v_lowlink_980_;
goto v___jp_877_;
}
else
{
lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; uint8_t v___x_984_; 
lean_dec_ref(v___y_967_);
v___x_981_ = lean_array_get_size(v___y_970_);
v___x_982_ = l_Array_extract___redArg(v___y_970_, v___x_938_, v___x_981_);
v___x_983_ = lean_array_get_size(v___x_982_);
v___x_984_ = lean_nat_dec_lt(v___y_966_, v___x_983_);
if (v___x_984_ == 0)
{
v___y_950_ = v___x_982_;
v___y_951_ = v___y_966_;
v___y_952_ = v___y_968_;
v___y_953_ = v___y_970_;
v___y_954_ = v___y_969_;
v___y_955_ = v___y_971_;
v___y_956_ = v___x_983_;
v___y_957_ = v___y_972_;
v___y_958_ = v___y_975_;
v___y_959_ = v___y_973_;
v___y_960_ = v___y_974_;
goto v___jp_949_;
}
else
{
lean_object* v___x_985_; size_t v___x_986_; size_t v___x_987_; lean_object* v___x_988_; 
lean_inc_ref(v___y_975_);
lean_inc_ref(v___y_971_);
v___x_985_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_985_, 0, v___y_971_);
lean_ctor_set(v___x_985_, 1, v___y_975_);
v___x_986_ = ((size_t)0ULL);
v___x_987_ = lean_usize_of_nat(v___x_983_);
v___x_988_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__4(v___x_985_, v___x_982_, v___x_986_, v___x_987_, v___y_974_);
v___y_950_ = v___x_982_;
v___y_951_ = v___y_966_;
v___y_952_ = v___y_968_;
v___y_953_ = v___y_970_;
v___y_954_ = v___y_969_;
v___y_955_ = v___y_971_;
v___y_956_ = v___x_983_;
v___y_957_ = v___y_972_;
v___y_958_ = v___y_975_;
v___y_959_ = v___y_973_;
v___y_960_ = v___x_988_;
goto v___jp_949_;
}
}
}
v___jp_989_:
{
lean_object* v___x_1003_; 
v___x_1003_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___redArg(v___y_1000_, v___y_990_, v___y_997_, v___y_1002_);
lean_dec(v___y_1002_);
lean_dec(v___y_1000_);
v___y_966_ = v___y_992_;
v___y_967_ = v___y_991_;
v___y_968_ = v___y_993_;
v___y_969_ = v___y_996_;
v___y_970_ = v___y_995_;
v___y_971_ = v___y_994_;
v___y_972_ = v___y_998_;
v___y_973_ = v___y_999_;
v___y_974_ = v___y_1001_;
v___y_975_ = v___x_1003_;
goto v___jp_965_;
}
v___jp_1004_:
{
uint8_t v___x_1018_; 
v___x_1018_ = lean_nat_dec_le(v___y_1017_, v___y_1013_);
if (v___x_1018_ == 0)
{
lean_dec(v___y_1013_);
lean_inc(v___y_1017_);
v___y_990_ = v___y_1005_;
v___y_991_ = v___y_1007_;
v___y_992_ = v___y_1006_;
v___y_993_ = v___y_1008_;
v___y_994_ = v___y_1011_;
v___y_995_ = v___y_1010_;
v___y_996_ = v___y_1009_;
v___y_997_ = v___y_1017_;
v___y_998_ = v___y_1012_;
v___y_999_ = v___y_1015_;
v___y_1000_ = v___y_1014_;
v___y_1001_ = v___y_1016_;
v___y_1002_ = v___y_1017_;
goto v___jp_989_;
}
else
{
v___y_990_ = v___y_1005_;
v___y_991_ = v___y_1007_;
v___y_992_ = v___y_1006_;
v___y_993_ = v___y_1008_;
v___y_994_ = v___y_1011_;
v___y_995_ = v___y_1010_;
v___y_996_ = v___y_1009_;
v___y_997_ = v___y_1017_;
v___y_998_ = v___y_1012_;
v___y_999_ = v___y_1015_;
v___y_1000_ = v___y_1014_;
v___y_1001_ = v___y_1016_;
v___y_1002_ = v___y_1013_;
goto v___jp_989_;
}
}
v___jp_1019_:
{
lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; uint8_t v___x_1034_; 
v___x_1031_ = lean_mk_empty_array_with_capacity(v___y_1030_);
lean_dec(v___y_1030_);
lean_inc(v___y_1026_);
v___x_1032_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2_spec__2(v___x_1031_, v___y_1026_);
v___x_1033_ = lean_array_get_size(v___x_1032_);
v___x_1034_ = lean_nat_dec_eq(v___x_1033_, v___y_1022_);
if (v___x_1034_ == 0)
{
lean_object* v___x_1035_; uint8_t v___x_1036_; 
v___x_1035_ = lean_nat_sub(v___x_1033_, v___y_1020_);
v___x_1036_ = lean_nat_dec_le(v___y_1022_, v___x_1035_);
if (v___x_1036_ == 0)
{
lean_inc(v___x_1035_);
v___y_1005_ = v___x_1032_;
v___y_1006_ = v___y_1022_;
v___y_1007_ = v___y_1021_;
v___y_1008_ = v___y_1023_;
v___y_1009_ = v___y_1026_;
v___y_1010_ = v___y_1025_;
v___y_1011_ = v___y_1024_;
v___y_1012_ = v___y_1027_;
v___y_1013_ = v___x_1035_;
v___y_1014_ = v___x_1033_;
v___y_1015_ = v___y_1028_;
v___y_1016_ = v___y_1029_;
v___y_1017_ = v___x_1035_;
goto v___jp_1004_;
}
else
{
lean_inc(v___y_1022_);
v___y_1005_ = v___x_1032_;
v___y_1006_ = v___y_1022_;
v___y_1007_ = v___y_1021_;
v___y_1008_ = v___y_1023_;
v___y_1009_ = v___y_1026_;
v___y_1010_ = v___y_1025_;
v___y_1011_ = v___y_1024_;
v___y_1012_ = v___y_1027_;
v___y_1013_ = v___x_1035_;
v___y_1014_ = v___x_1033_;
v___y_1015_ = v___y_1028_;
v___y_1016_ = v___y_1029_;
v___y_1017_ = v___y_1022_;
goto v___jp_1004_;
}
}
else
{
v___y_966_ = v___y_1022_;
v___y_967_ = v___y_1021_;
v___y_968_ = v___y_1023_;
v___y_969_ = v___y_1026_;
v___y_970_ = v___y_1025_;
v___y_971_ = v___y_1024_;
v___y_972_ = v___y_1027_;
v___y_973_ = v___y_1028_;
v___y_974_ = v___y_1029_;
v___y_975_ = v___x_1032_;
goto v___jp_965_;
}
}
v___jp_1037_:
{
if (lean_obj_tag(v___y_1043_) == 0)
{
lean_object* v_size_1048_; 
v_size_1048_ = lean_ctor_get(v___y_1043_, 0);
lean_inc(v_size_1048_);
v___y_1020_ = v___y_1038_;
v___y_1021_ = v___y_1039_;
v___y_1022_ = v___y_1040_;
v___y_1023_ = v___y_1041_;
v___y_1024_ = v___y_1047_;
v___y_1025_ = v___y_1042_;
v___y_1026_ = v___y_1043_;
v___y_1027_ = v___y_1044_;
v___y_1028_ = v___y_1045_;
v___y_1029_ = v___y_1046_;
v___y_1030_ = v_size_1048_;
goto v___jp_1019_;
}
else
{
lean_inc(v___y_1040_);
v___y_1020_ = v___y_1038_;
v___y_1021_ = v___y_1039_;
v___y_1022_ = v___y_1040_;
v___y_1023_ = v___y_1041_;
v___y_1024_ = v___y_1047_;
v___y_1025_ = v___y_1042_;
v___y_1026_ = v___y_1043_;
v___y_1027_ = v___y_1044_;
v___y_1028_ = v___y_1045_;
v___y_1029_ = v___y_1046_;
v___y_1030_ = v___y_1040_;
goto v___jp_1019_;
}
}
v___jp_1049_:
{
lean_object* v___x_1063_; 
v___x_1063_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___redArg(v___y_1051_, v___y_1056_, v___y_1055_, v___y_1062_);
lean_dec(v___y_1062_);
lean_dec(v___y_1051_);
v___y_1038_ = v___y_1050_;
v___y_1039_ = v___y_1053_;
v___y_1040_ = v___y_1052_;
v___y_1041_ = v___y_1054_;
v___y_1042_ = v___y_1058_;
v___y_1043_ = v___y_1057_;
v___y_1044_ = v___y_1059_;
v___y_1045_ = v___y_1060_;
v___y_1046_ = v___y_1061_;
v___y_1047_ = v___x_1063_;
goto v___jp_1037_;
}
v___jp_1064_:
{
uint8_t v___x_1078_; 
v___x_1078_ = lean_nat_dec_le(v___y_1077_, v___y_1070_);
if (v___x_1078_ == 0)
{
lean_dec(v___y_1070_);
lean_inc(v___y_1077_);
v___y_1050_ = v___y_1065_;
v___y_1051_ = v___y_1066_;
v___y_1052_ = v___y_1068_;
v___y_1053_ = v___y_1067_;
v___y_1054_ = v___y_1069_;
v___y_1055_ = v___y_1077_;
v___y_1056_ = v___y_1071_;
v___y_1057_ = v___y_1073_;
v___y_1058_ = v___y_1072_;
v___y_1059_ = v___y_1074_;
v___y_1060_ = v___y_1075_;
v___y_1061_ = v___y_1076_;
v___y_1062_ = v___y_1077_;
goto v___jp_1049_;
}
else
{
v___y_1050_ = v___y_1065_;
v___y_1051_ = v___y_1066_;
v___y_1052_ = v___y_1068_;
v___y_1053_ = v___y_1067_;
v___y_1054_ = v___y_1069_;
v___y_1055_ = v___y_1077_;
v___y_1056_ = v___y_1071_;
v___y_1057_ = v___y_1073_;
v___y_1058_ = v___y_1072_;
v___y_1059_ = v___y_1074_;
v___y_1060_ = v___y_1075_;
v___y_1061_ = v___y_1076_;
v___y_1062_ = v___y_1070_;
goto v___jp_1049_;
}
}
v___jp_1079_:
{
lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; uint8_t v___x_1093_; 
v___x_1088_ = lean_mk_empty_array_with_capacity(v___y_1087_);
lean_dec(v___y_1087_);
lean_inc(v___y_1085_);
v___x_1089_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2_spec__2(v___x_1088_, v___y_1085_);
v___x_1090_ = lean_unsigned_to_nat(0u);
v___x_1091_ = lean_unsigned_to_nat(1u);
v___x_1092_ = lean_array_get_size(v___x_1089_);
v___x_1093_ = lean_nat_dec_eq(v___x_1092_, v___x_1090_);
if (v___x_1093_ == 0)
{
lean_object* v___x_1094_; uint8_t v___x_1095_; 
v___x_1094_ = lean_nat_sub(v___x_1092_, v___x_1091_);
v___x_1095_ = lean_nat_dec_le(v___x_1090_, v___x_1094_);
if (v___x_1095_ == 0)
{
lean_inc(v___x_1094_);
v___y_1065_ = v___x_1091_;
v___y_1066_ = v___x_1092_;
v___y_1067_ = v___y_1080_;
v___y_1068_ = v___x_1090_;
v___y_1069_ = v___y_1081_;
v___y_1070_ = v___x_1094_;
v___y_1071_ = v___x_1089_;
v___y_1072_ = v___y_1083_;
v___y_1073_ = v___y_1082_;
v___y_1074_ = v___y_1084_;
v___y_1075_ = v___y_1085_;
v___y_1076_ = v___y_1086_;
v___y_1077_ = v___x_1094_;
goto v___jp_1064_;
}
else
{
v___y_1065_ = v___x_1091_;
v___y_1066_ = v___x_1092_;
v___y_1067_ = v___y_1080_;
v___y_1068_ = v___x_1090_;
v___y_1069_ = v___y_1081_;
v___y_1070_ = v___x_1094_;
v___y_1071_ = v___x_1089_;
v___y_1072_ = v___y_1083_;
v___y_1073_ = v___y_1082_;
v___y_1074_ = v___y_1084_;
v___y_1075_ = v___y_1085_;
v___y_1076_ = v___y_1086_;
v___y_1077_ = v___x_1090_;
goto v___jp_1064_;
}
}
else
{
v___y_1038_ = v___x_1091_;
v___y_1039_ = v___y_1080_;
v___y_1040_ = v___x_1090_;
v___y_1041_ = v___y_1081_;
v___y_1042_ = v___y_1083_;
v___y_1043_ = v___y_1082_;
v___y_1044_ = v___y_1084_;
v___y_1045_ = v___y_1085_;
v___y_1046_ = v___y_1086_;
v___y_1047_ = v___x_1089_;
goto v___jp_1037_;
}
}
v___jp_1096_:
{
if (lean_obj_tag(v_axioms_1099_) == 0)
{
lean_object* v_size_1104_; 
v_size_1104_ = lean_ctor_get(v_axioms_1099_, 0);
lean_inc(v_size_1104_);
v___y_1080_ = v___y_1097_;
v___y_1081_ = v_index_1101_;
v___y_1082_ = v_unresolved_1100_;
v___y_1083_ = v_stack_1102_;
v___y_1084_ = v_lowlink_1103_;
v___y_1085_ = v_axioms_1099_;
v___y_1086_ = v_seen_1098_;
v___y_1087_ = v_size_1104_;
goto v___jp_1079_;
}
else
{
lean_object* v___x_1105_; 
v___x_1105_ = lean_unsigned_to_nat(0u);
v___y_1080_ = v___y_1097_;
v___y_1081_ = v_index_1101_;
v___y_1082_ = v_unresolved_1100_;
v___y_1083_ = v_stack_1102_;
v___y_1084_ = v_lowlink_1103_;
v___y_1085_ = v_axioms_1099_;
v___y_1086_ = v_seen_1098_;
v___y_1087_ = v___x_1105_;
goto v___jp_1079_;
}
}
v___jp_1106_:
{
lean_object* v_seen_1108_; lean_object* v_axioms_1109_; lean_object* v_unresolved_1110_; lean_object* v_index_1111_; lean_object* v_stack_1112_; lean_object* v_lowlink_1113_; 
v_seen_1108_ = lean_ctor_get(v___y_1107_, 0);
lean_inc(v_seen_1108_);
v_axioms_1109_ = lean_ctor_get(v___y_1107_, 1);
lean_inc(v_axioms_1109_);
v_unresolved_1110_ = lean_ctor_get(v___y_1107_, 2);
lean_inc(v_unresolved_1110_);
v_index_1111_ = lean_ctor_get(v___y_1107_, 3);
lean_inc(v_index_1111_);
v_stack_1112_ = lean_ctor_get(v___y_1107_, 4);
lean_inc_ref(v_stack_1112_);
v_lowlink_1113_ = lean_ctor_get(v___y_1107_, 5);
lean_inc(v_lowlink_1113_);
v___y_1097_ = v___y_1107_;
v_seen_1098_ = v_seen_1108_;
v_axioms_1099_ = v_axioms_1109_;
v_unresolved_1100_ = v_unresolved_1110_;
v_index_1101_ = v_index_1111_;
v_stack_1102_ = v_stack_1112_;
v_lowlink_1103_ = v_lowlink_1113_;
goto v___jp_1096_;
}
v_reusejp_1117_:
{
lean_object* v_checked_1119_; lean_object* v___y_1121_; lean_object* v___y_1122_; lean_object* v___y_1123_; lean_object* v___y_1129_; lean_object* v___y_1133_; lean_object* v___x_1136_; lean_object* v___x_1137_; 
v_checked_1119_ = lean_ctor_get(v_env_869_, 2);
lean_inc_ref(v_checked_1119_);
v___x_1136_ = lean_task_get_own(v_checked_1119_);
v___x_1137_ = lean_environment_find(v___x_1136_, v_c_862_);
lean_dec(v___x_1136_);
if (v_localOnly_870_ == 0)
{
goto v___jp_1138_;
}
else
{
lean_object* v___x_1171_; 
v___x_1171_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_869_, v_c_862_);
if (lean_obj_tag(v___x_1171_) == 0)
{
goto v___jp_1138_;
}
else
{
lean_dec_ref_known(v___x_1171_, 1);
if (lean_obj_tag(v___x_1137_) == 1)
{
lean_object* v_val_1172_; 
v_val_1172_ = lean_ctor_get(v___x_1137_, 0);
if (lean_obj_tag(v_val_1172_) == 0)
{
goto v___jp_1138_;
}
else
{
lean_dec_ref_known(v___x_1137_, 1);
lean_dec(v_c_862_);
v___y_1097_ = v___x_1118_;
v_seen_1098_ = v_seen_871_;
v_axioms_1099_ = v___x_1114_;
v_unresolved_1100_ = v___x_1114_;
v_index_1101_ = v___x_1115_;
v_stack_1102_ = v___x_1116_;
v_lowlink_1103_ = v___x_938_;
goto v___jp_1096_;
}
}
else
{
lean_dec(v___x_1137_);
lean_dec(v_c_862_);
v___y_1097_ = v___x_1118_;
v_seen_1098_ = v_seen_871_;
v_axioms_1099_ = v___x_1114_;
v_unresolved_1100_ = v___x_1114_;
v_index_1101_ = v___x_1115_;
v_stack_1102_ = v___x_1116_;
v_lowlink_1103_ = v___x_938_;
goto v___jp_1096_;
}
}
}
v___jp_1120_:
{
lean_object* v_toConstantVal_1124_; lean_object* v_type_1125_; lean_object* v___x_1126_; lean_object* v_snd_1127_; 
v_toConstantVal_1124_ = lean_ctor_get(v___y_1121_, 0);
lean_inc_ref(v_toConstantVal_1124_);
lean_dec_ref(v___y_1121_);
v_type_1125_ = lean_ctor_get(v_toConstantVal_1124_, 2);
lean_inc_ref(v_type_1125_);
lean_dec_ref(v_toConstantVal_1124_);
v___x_1126_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(v_type_1125_, v___y_1122_, v___y_1123_);
v_snd_1127_ = lean_ctor_get(v___x_1126_, 1);
lean_inc(v_snd_1127_);
lean_dec_ref(v___x_1126_);
v___y_1107_ = v_snd_1127_;
goto v___jp_1106_;
}
v___jp_1128_:
{
lean_object* v___x_1130_; lean_object* v___x_1131_; 
v___x_1130_ = l_Lean_NameSet_insert(v___x_1114_, v_c_862_);
v___x_1131_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1131_, 0, v_seen_871_);
lean_ctor_set(v___x_1131_, 1, v___x_1114_);
lean_ctor_set(v___x_1131_, 2, v___x_1130_);
lean_ctor_set(v___x_1131_, 3, v___x_1115_);
lean_ctor_set(v___x_1131_, 4, v___x_1116_);
lean_ctor_set(v___x_1131_, 5, v___x_938_);
v___y_1121_ = v___y_1129_;
v___y_1122_ = v_a_863_;
v___y_1123_ = v___x_1131_;
goto v___jp_1120_;
}
v___jp_1132_:
{
lean_object* v___x_1134_; lean_object* v___x_1135_; 
v___x_1134_ = l_Lean_NameSet_insert(v___x_1114_, v_c_862_);
v___x_1135_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1135_, 0, v_seen_871_);
lean_ctor_set(v___x_1135_, 1, v___x_1134_);
lean_ctor_set(v___x_1135_, 2, v___x_1114_);
lean_ctor_set(v___x_1135_, 3, v___x_1115_);
lean_ctor_set(v___x_1135_, 4, v___x_1116_);
lean_ctor_set(v___x_1135_, 5, v___x_938_);
v___y_1121_ = v___y_1133_;
v___y_1122_ = v_a_863_;
v___y_1123_ = v___x_1135_;
goto v___jp_1120_;
}
v___jp_1138_:
{
if (lean_obj_tag(v___x_1137_) == 0)
{
lean_dec(v_c_862_);
v___y_1097_ = v___x_1118_;
v_seen_1098_ = v_seen_871_;
v_axioms_1099_ = v___x_1114_;
v_unresolved_1100_ = v___x_1114_;
v_index_1101_ = v___x_1115_;
v_stack_1102_ = v___x_1116_;
v_lowlink_1103_ = v___x_938_;
goto v___jp_1096_;
}
else
{
lean_object* v_val_1139_; 
v_val_1139_ = lean_ctor_get(v___x_1137_, 0);
lean_inc(v_val_1139_);
lean_dec_ref_known(v___x_1137_, 1);
switch(lean_obj_tag(v_val_1139_))
{
case 0:
{
lean_object* v_val_1140_; lean_object* v___x_1141_; 
lean_dec_ref(v___x_1118_);
v_val_1140_ = lean_ctor_get(v_val_1139_, 0);
lean_inc_ref(v_val_1140_);
lean_dec_ref_known(v_val_1139_, 1);
v___x_1141_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_869_, v_c_862_);
if (lean_obj_tag(v___x_1141_) == 0)
{
v___y_1133_ = v_val_1140_;
goto v___jp_1132_;
}
else
{
lean_object* v___x_1142_; 
lean_dec_ref_known(v___x_1141_, 1);
lean_inc(v_c_862_);
lean_inc_ref(v_env_869_);
v___x_1142_ = l_Lean_getOriginalConstKind_x3f(v_env_869_, v_c_862_);
if (lean_obj_tag(v___x_1142_) == 1)
{
lean_object* v_val_1143_; uint8_t v___x_1144_; 
v_val_1143_ = lean_ctor_get(v___x_1142_, 0);
lean_inc(v_val_1143_);
lean_dec_ref_known(v___x_1142_, 1);
v___x_1144_ = lean_unbox(v_val_1143_);
lean_dec(v_val_1143_);
if (v___x_1144_ == 2)
{
v___y_1133_ = v_val_1140_;
goto v___jp_1132_;
}
else
{
v___y_1129_ = v_val_1140_;
goto v___jp_1128_;
}
}
else
{
lean_dec(v___x_1142_);
v___y_1129_ = v_val_1140_;
goto v___jp_1128_;
}
}
}
case 4:
{
lean_dec_ref_known(v_val_1139_, 1);
lean_dec(v_c_862_);
v___y_1097_ = v___x_1118_;
v_seen_1098_ = v_seen_871_;
v_axioms_1099_ = v___x_1114_;
v_unresolved_1100_ = v___x_1114_;
v_index_1101_ = v___x_1115_;
v_stack_1102_ = v___x_1116_;
v_lowlink_1103_ = v___x_938_;
goto v___jp_1096_;
}
case 5:
{
lean_object* v_val_1145_; lean_object* v_toConstantVal_1146_; lean_object* v_ctors_1147_; lean_object* v_type_1148_; lean_object* v___x_1149_; lean_object* v_snd_1150_; lean_object* v___x_1151_; lean_object* v_snd_1152_; 
lean_dec_ref(v___x_1116_);
lean_dec(v___x_1115_);
lean_dec(v_seen_871_);
lean_dec(v_c_862_);
v_val_1145_ = lean_ctor_get(v_val_1139_, 0);
lean_inc_ref(v_val_1145_);
lean_dec_ref_known(v_val_1139_, 1);
v_toConstantVal_1146_ = lean_ctor_get(v_val_1145_, 0);
lean_inc_ref(v_toConstantVal_1146_);
v_ctors_1147_ = lean_ctor_get(v_val_1145_, 4);
lean_inc(v_ctors_1147_);
lean_dec_ref(v_val_1145_);
v_type_1148_ = lean_ctor_get(v_toConstantVal_1146_, 2);
lean_inc_ref(v_type_1148_);
lean_dec_ref(v_toConstantVal_1146_);
v___x_1149_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(v_type_1148_, v_a_863_, v___x_1118_);
v_snd_1150_ = lean_ctor_get(v___x_1149_, 1);
lean_inc(v_snd_1150_);
lean_dec_ref(v___x_1149_);
v___x_1151_ = l_List_forM___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__6(v_ctors_1147_, v_a_863_, v_snd_1150_);
v_snd_1152_ = lean_ctor_get(v___x_1151_, 1);
lean_inc(v_snd_1152_);
lean_dec_ref(v___x_1151_);
v___y_1107_ = v_snd_1152_;
goto v___jp_1106_;
}
case 6:
{
lean_object* v_val_1153_; lean_object* v_toConstantVal_1154_; lean_object* v_type_1155_; lean_object* v___x_1156_; lean_object* v_snd_1157_; 
lean_dec_ref(v___x_1116_);
lean_dec(v___x_1115_);
lean_dec(v_seen_871_);
lean_dec(v_c_862_);
v_val_1153_ = lean_ctor_get(v_val_1139_, 0);
lean_inc_ref(v_val_1153_);
lean_dec_ref_known(v_val_1139_, 1);
v_toConstantVal_1154_ = lean_ctor_get(v_val_1153_, 0);
lean_inc_ref(v_toConstantVal_1154_);
lean_dec_ref(v_val_1153_);
v_type_1155_ = lean_ctor_get(v_toConstantVal_1154_, 2);
lean_inc_ref(v_type_1155_);
lean_dec_ref(v_toConstantVal_1154_);
v___x_1156_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(v_type_1155_, v_a_863_, v___x_1118_);
v_snd_1157_ = lean_ctor_get(v___x_1156_, 1);
lean_inc(v_snd_1157_);
lean_dec_ref(v___x_1156_);
v___y_1107_ = v_snd_1157_;
goto v___jp_1106_;
}
case 7:
{
lean_object* v_val_1158_; lean_object* v_toConstantVal_1159_; lean_object* v_type_1160_; lean_object* v___x_1161_; lean_object* v_snd_1162_; 
lean_dec_ref(v___x_1116_);
lean_dec(v___x_1115_);
lean_dec(v_seen_871_);
lean_dec(v_c_862_);
v_val_1158_ = lean_ctor_get(v_val_1139_, 0);
lean_inc_ref(v_val_1158_);
lean_dec_ref_known(v_val_1139_, 1);
v_toConstantVal_1159_ = lean_ctor_get(v_val_1158_, 0);
lean_inc_ref(v_toConstantVal_1159_);
lean_dec_ref(v_val_1158_);
v_type_1160_ = lean_ctor_get(v_toConstantVal_1159_, 2);
lean_inc_ref(v_type_1160_);
lean_dec_ref(v_toConstantVal_1159_);
v___x_1161_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(v_type_1160_, v_a_863_, v___x_1118_);
v_snd_1162_ = lean_ctor_get(v___x_1161_, 1);
lean_inc(v_snd_1162_);
lean_dec_ref(v___x_1161_);
v___y_1107_ = v_snd_1162_;
goto v___jp_1106_;
}
default: 
{
lean_object* v_val_1163_; lean_object* v_toConstantVal_1164_; lean_object* v_value_1165_; lean_object* v_type_1166_; lean_object* v___x_1167_; lean_object* v_snd_1168_; lean_object* v___x_1169_; lean_object* v_snd_1170_; 
lean_dec_ref(v___x_1116_);
lean_dec(v___x_1115_);
lean_dec(v_seen_871_);
lean_dec(v_c_862_);
v_val_1163_ = lean_ctor_get(v_val_1139_, 0);
lean_inc_ref(v_val_1163_);
lean_dec(v_val_1139_);
v_toConstantVal_1164_ = lean_ctor_get(v_val_1163_, 0);
lean_inc_ref(v_toConstantVal_1164_);
v_value_1165_ = lean_ctor_get(v_val_1163_, 1);
lean_inc_ref(v_value_1165_);
lean_dec_ref(v_val_1163_);
v_type_1166_ = lean_ctor_get(v_toConstantVal_1164_, 2);
lean_inc_ref(v_type_1166_);
lean_dec_ref(v_toConstantVal_1164_);
v___x_1167_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(v_type_1166_, v_a_863_, v___x_1118_);
v_snd_1168_ = lean_ctor_get(v___x_1167_, 1);
lean_inc(v_snd_1168_);
lean_dec_ref(v___x_1167_);
v___x_1169_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(v_value_1165_, v_a_863_, v_snd_1168_);
v_snd_1170_ = lean_ctor_get(v___x_1169_, 1);
lean_inc(v_snd_1170_);
lean_dec_ref(v___x_1169_);
v___y_1107_ = v_snd_1170_;
goto v___jp_1106_;
}
}
}
}
}
}
}
}
v___jp_865_:
{
lean_object* v___x_867_; lean_object* v___x_868_; 
v___x_867_ = lean_box(0);
v___x_868_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_868_, 0, v___x_867_);
lean_ctor_set(v___x_868_, 1, v___y_866_);
return v___x_868_;
}
v___jp_877_:
{
lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; uint8_t v___x_887_; 
v___x_884_ = lean_box(0);
v___x_885_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray(v_axioms_872_, v___y_878_);
lean_dec_ref(v___y_878_);
v___x_886_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray(v_unresolved_873_, v___y_879_);
lean_dec_ref(v___y_879_);
v___x_887_ = lean_nat_dec_le(v_lowlink_876_, v_lowlink_883_);
if (v___x_887_ == 0)
{
lean_object* v___x_888_; lean_object* v___x_889_; 
lean_dec(v_lowlink_876_);
v___x_888_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_888_, 0, v_seen_880_);
lean_ctor_set(v___x_888_, 1, v___x_885_);
lean_ctor_set(v___x_888_, 2, v___x_886_);
lean_ctor_set(v___x_888_, 3, v_index_881_);
lean_ctor_set(v___x_888_, 4, v_stack_882_);
lean_ctor_set(v___x_888_, 5, v_lowlink_883_);
v___x_889_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_889_, 0, v___x_884_);
lean_ctor_set(v___x_889_, 1, v___x_888_);
return v___x_889_;
}
else
{
lean_object* v___x_890_; lean_object* v___x_891_; 
lean_dec(v_lowlink_883_);
v___x_890_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_890_, 0, v_seen_880_);
lean_ctor_set(v___x_890_, 1, v___x_885_);
lean_ctor_set(v___x_890_, 2, v___x_886_);
lean_ctor_set(v___x_890_, 3, v_index_881_);
lean_ctor_set(v___x_890_, 4, v_stack_882_);
lean_ctor_set(v___x_890_, 5, v_lowlink_876_);
v___x_891_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_891_, 0, v___x_884_);
lean_ctor_set(v___x_891_, 1, v___x_890_);
return v___x_891_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__6(lean_object* v_as_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_){
_start:
{
if (lean_obj_tag(v_as_1181_) == 0)
{
lean_object* v___x_1184_; lean_object* v___x_1185_; 
v___x_1184_ = lean_box(0);
v___x_1185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1185_, 0, v___x_1184_);
lean_ctor_set(v___x_1185_, 1, v___y_1183_);
return v___x_1185_;
}
else
{
lean_object* v_head_1186_; lean_object* v_tail_1187_; lean_object* v___x_1188_; lean_object* v_snd_1189_; 
v_head_1186_ = lean_ctor_get(v_as_1181_, 0);
lean_inc(v_head_1186_);
v_tail_1187_ = lean_ctor_get(v_as_1181_, 1);
lean_inc(v_tail_1187_);
lean_dec_ref_known(v_as_1181_, 2);
v___x_1188_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect(v_head_1186_, v___y_1182_, v___y_1183_);
v_snd_1189_ = lean_ctor_get(v___x_1188_, 1);
lean_inc(v_snd_1189_);
lean_dec_ref(v___x_1188_);
v_as_1181_ = v_tail_1187_;
v___y_1183_ = v_snd_1189_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__6___boxed(lean_object* v_as_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_){
_start:
{
lean_object* v_res_1194_; 
v_res_1194_ = l_List_forM___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__6(v_as_1191_, v___y_1192_, v___y_1193_);
lean_dec_ref(v___y_1192_);
return v_res_1194_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__0___boxed(lean_object* v_as_1195_, lean_object* v_i_1196_, lean_object* v_stop_1197_, lean_object* v_b_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_){
_start:
{
size_t v_i_boxed_1201_; size_t v_stop_boxed_1202_; lean_object* v_res_1203_; 
v_i_boxed_1201_ = lean_unbox_usize(v_i_1196_);
lean_dec(v_i_1196_);
v_stop_boxed_1202_ = lean_unbox_usize(v_stop_1197_);
lean_dec(v_stop_1197_);
v_res_1203_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__0(v_as_1195_, v_i_boxed_1201_, v_stop_boxed_1202_, v_b_1198_, v___y_1199_, v___y_1200_);
lean_dec_ref(v___y_1199_);
lean_dec_ref(v_as_1195_);
return v_res_1203_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0___boxed(lean_object* v_e_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_){
_start:
{
lean_object* v_res_1207_; 
v_res_1207_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(v_e_1204_, v___y_1205_, v___y_1206_);
lean_dec_ref(v___y_1205_);
return v_res_1207_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___boxed(lean_object* v_c_1208_, lean_object* v_a_1209_, lean_object* v_a_1210_){
_start:
{
lean_object* v_res_1211_; 
v_res_1211_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect(v_c_1208_, v_a_1209_, v_a_1210_);
lean_dec_ref(v_a_1209_);
return v_res_1211_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1(lean_object* v_00_u03b2_1212_, lean_object* v_k_1213_, lean_object* v_t_1214_, lean_object* v_h_1215_){
_start:
{
lean_object* v___x_1216_; 
v___x_1216_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1___redArg(v_k_1213_, v_t_1214_);
return v___x_1216_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1___boxed(lean_object* v_00_u03b2_1217_, lean_object* v_k_1218_, lean_object* v_t_1219_, lean_object* v_h_1220_){
_start:
{
lean_object* v_res_1221_; 
v_res_1221_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1(v_00_u03b2_1217_, v_k_1218_, v_t_1219_, v_h_1220_);
lean_dec(v_k_1218_);
return v_res_1221_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2(lean_object* v_init_1222_, lean_object* v_t_1223_){
_start:
{
lean_object* v___x_1224_; 
v___x_1224_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2_spec__2(v_init_1222_, v_t_1223_);
return v___x_1224_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5(lean_object* v_n_1225_, lean_object* v_as_1226_, lean_object* v_lo_1227_, lean_object* v_hi_1228_, lean_object* v_w_1229_, lean_object* v_hlo_1230_, lean_object* v_hhi_1231_){
_start:
{
lean_object* v___x_1232_; 
v___x_1232_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___redArg(v_n_1225_, v_as_1226_, v_lo_1227_, v_hi_1228_);
return v___x_1232_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5___boxed(lean_object* v_n_1233_, lean_object* v_as_1234_, lean_object* v_lo_1235_, lean_object* v_hi_1236_, lean_object* v_w_1237_, lean_object* v_hlo_1238_, lean_object* v_hhi_1239_){
_start:
{
lean_object* v_res_1240_; 
v_res_1240_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5(v_n_1233_, v_as_1234_, v_lo_1235_, v_hi_1236_, v_w_1237_, v_hlo_1238_, v_hhi_1239_);
lean_dec(v_hi_1236_);
lean_dec(v_n_1233_);
return v_res_1240_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5_spec__6(lean_object* v_n_1241_, lean_object* v_lo_1242_, lean_object* v_hi_1243_, lean_object* v_hhi_1244_, lean_object* v_pivot_1245_, lean_object* v_as_1246_, lean_object* v_i_1247_, lean_object* v_k_1248_, lean_object* v_ilo_1249_, lean_object* v_ik_1250_, lean_object* v_w_1251_){
_start:
{
lean_object* v___x_1252_; 
v___x_1252_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5_spec__6___redArg(v_hi_1243_, v_pivot_1245_, v_as_1246_, v_i_1247_, v_k_1248_);
return v___x_1252_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5_spec__6___boxed(lean_object* v_n_1253_, lean_object* v_lo_1254_, lean_object* v_hi_1255_, lean_object* v_hhi_1256_, lean_object* v_pivot_1257_, lean_object* v_as_1258_, lean_object* v_i_1259_, lean_object* v_k_1260_, lean_object* v_ilo_1261_, lean_object* v_ik_1262_, lean_object* v_w_1263_){
_start:
{
lean_object* v_res_1264_; 
v_res_1264_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__5_spec__6(v_n_1253_, v_lo_1254_, v_hi_1255_, v_hhi_1256_, v_pivot_1257_, v_as_1258_, v_i_1259_, v_k_1260_, v_ilo_1261_, v_ik_1262_, v_w_1263_);
lean_dec(v_pivot_1257_);
lean_dec(v_hi_1255_);
lean_dec(v_lo_1254_);
lean_dec(v_n_1253_);
return v_res_1264_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0(lean_object* v_msg_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_){
_start:
{
lean_object* v___f_1275_; lean_object* v___f_1276_; lean_object* v___f_1277_; lean_object* v___f_1278_; lean_object* v___f_1279_; lean_object* v___f_1280_; lean_object* v___f_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___f_1285_; lean_object* v___f_1286_; lean_object* v___f_1287_; lean_object* v___f_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___f_1297_; lean_object* v___x_981__overap_1298_; lean_object* v___x_1299_; 
v___f_1275_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__0));
v___f_1276_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__1));
v___f_1277_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__2));
v___f_1278_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__3));
v___f_1279_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__4));
v___f_1280_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__5));
v___f_1281_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__6));
v___x_1282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1282_, 0, v___f_1275_);
lean_ctor_set(v___x_1282_, 1, v___f_1276_);
v___x_1283_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1283_, 0, v___x_1282_);
lean_ctor_set(v___x_1283_, 1, v___f_1277_);
lean_ctor_set(v___x_1283_, 2, v___f_1278_);
lean_ctor_set(v___x_1283_, 3, v___f_1279_);
lean_ctor_set(v___x_1283_, 4, v___f_1280_);
v___x_1284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1284_, 0, v___x_1283_);
lean_ctor_set(v___x_1284_, 1, v___f_1281_);
lean_inc_ref_n(v___x_1284_, 6);
v___f_1285_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1285_, 0, v___x_1284_);
v___f_1286_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1286_, 0, v___x_1284_);
v___f_1287_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_1287_, 0, v___x_1284_);
v___f_1288_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_1288_, 0, v___x_1284_);
v___x_1289_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_1289_, 0, lean_box(0));
lean_closure_set(v___x_1289_, 1, lean_box(0));
lean_closure_set(v___x_1289_, 2, v___x_1284_);
v___x_1290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1290_, 0, v___x_1289_);
lean_ctor_set(v___x_1290_, 1, v___f_1285_);
v___x_1291_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_1291_, 0, lean_box(0));
lean_closure_set(v___x_1291_, 1, lean_box(0));
lean_closure_set(v___x_1291_, 2, v___x_1284_);
v___x_1292_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1292_, 0, v___x_1290_);
lean_ctor_set(v___x_1292_, 1, v___x_1291_);
lean_ctor_set(v___x_1292_, 2, v___f_1286_);
lean_ctor_set(v___x_1292_, 3, v___f_1287_);
lean_ctor_set(v___x_1292_, 4, v___f_1288_);
v___x_1293_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_1293_, 0, lean_box(0));
lean_closure_set(v___x_1293_, 1, lean_box(0));
lean_closure_set(v___x_1293_, 2, v___x_1284_);
v___x_1294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1294_, 0, v___x_1292_);
lean_ctor_set(v___x_1294_, 1, v___x_1293_);
v___x_1295_ = ((lean_object*)(l_Lean_instInhabitedCollectedAxioms_default));
v___x_1296_ = l_instInhabitedOfMonad___redArg(v___x_1294_, v___x_1295_);
v___f_1297_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1297_, 0, v___x_1296_);
v___x_981__overap_1298_ = lean_panic_fn_borrowed(v___f_1297_, v_msg_1272_);
lean_dec_ref(v___f_1297_);
lean_inc_ref(v___y_1273_);
v___x_1299_ = lean_apply_2(v___x_981__overap_1298_, v___y_1273_, v___y_1274_);
return v___x_1299_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___boxed(lean_object* v_msg_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_){
_start:
{
lean_object* v_res_1303_; 
v_res_1303_ = l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0(v_msg_1300_, v___y_1301_, v___y_1302_);
lean_dec_ref(v___y_1301_);
return v_res_1303_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet(lean_object* v_c_1308_, lean_object* v_a_1309_, lean_object* v_a_1310_){
_start:
{
lean_object* v___x_1311_; lean_object* v_snd_1312_; lean_object* v___x_1314_; uint8_t v_isShared_1315_; uint8_t v_isSharedCheck_1334_; 
lean_inc(v_c_1308_);
v___x_1311_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect(v_c_1308_, v_a_1309_, v_a_1310_);
v_snd_1312_ = lean_ctor_get(v___x_1311_, 1);
v_isSharedCheck_1334_ = !lean_is_exclusive(v___x_1311_);
if (v_isSharedCheck_1334_ == 0)
{
lean_object* v_unused_1335_; 
v_unused_1335_ = lean_ctor_get(v___x_1311_, 0);
lean_dec(v_unused_1335_);
v___x_1314_ = v___x_1311_;
v_isShared_1315_ = v_isSharedCheck_1334_;
goto v_resetjp_1313_;
}
else
{
lean_inc(v_snd_1312_);
lean_dec(v___x_1311_);
v___x_1314_ = lean_box(0);
v_isShared_1315_ = v_isSharedCheck_1334_;
goto v_resetjp_1313_;
}
v_resetjp_1313_:
{
lean_object* v_seen_1316_; lean_object* v___x_1317_; 
v_seen_1316_ = lean_ctor_get(v_snd_1312_, 0);
v___x_1317_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_seen_1316_, v_c_1308_);
if (lean_obj_tag(v___x_1317_) == 1)
{
lean_object* v_val_1318_; lean_object* v___x_1320_; 
lean_dec(v_c_1308_);
v_val_1318_ = lean_ctor_get(v___x_1317_, 0);
lean_inc(v_val_1318_);
lean_dec_ref_known(v___x_1317_, 1);
if (v_isShared_1315_ == 0)
{
lean_ctor_set(v___x_1314_, 0, v_val_1318_);
v___x_1320_ = v___x_1314_;
goto v_reusejp_1319_;
}
else
{
lean_object* v_reuseFailAlloc_1321_; 
v_reuseFailAlloc_1321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1321_, 0, v_val_1318_);
lean_ctor_set(v_reuseFailAlloc_1321_, 1, v_snd_1312_);
v___x_1320_ = v_reuseFailAlloc_1321_;
goto v_reusejp_1319_;
}
v_reusejp_1319_:
{
return v___x_1320_;
}
}
else
{
lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; uint8_t v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; 
lean_dec(v___x_1317_);
lean_del_object(v___x_1314_);
v___x_1322_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___closed__0));
v___x_1323_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___closed__1));
v___x_1324_ = lean_unsigned_to_nat(141u);
v___x_1325_ = lean_unsigned_to_nat(39u);
v___x_1326_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___closed__2));
v___x_1327_ = 1;
v___x_1328_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_c_1308_, v___x_1327_);
v___x_1329_ = lean_string_append(v___x_1326_, v___x_1328_);
lean_dec_ref(v___x_1328_);
v___x_1330_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___closed__3));
v___x_1331_ = lean_string_append(v___x_1329_, v___x_1330_);
v___x_1332_ = l_mkPanicMessageWithDecl(v___x_1322_, v___x_1323_, v___x_1324_, v___x_1325_, v___x_1331_);
lean_dec_ref(v___x_1331_);
v___x_1333_ = l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0(v___x_1332_, v_a_1309_, v_snd_1312_);
return v___x_1333_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___boxed(lean_object* v_c_1336_, lean_object* v_a_1337_, lean_object* v_a_1338_){
_start:
{
lean_object* v_res_1339_; 
v_res_1339_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet(v_c_1336_, v_a_1337_, v_a_1338_);
lean_dec_ref(v_a_1337_);
return v_res_1339_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore___redArg___lam__0(lean_object* v_constName_1340_, uint8_t v_localOnly_1341_, lean_object* v_toPure_1342_, lean_object* v_____do__lift_1343_){
_start:
{
uint8_t v___x_1344_; lean_object* v_env_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; 
v___x_1344_ = 0;
v_env_1345_ = l_Lean_Environment_setExporting(v_____do__lift_1343_, v___x_1344_);
v___x_1346_ = lean_alloc_closure((void*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___boxed), 3, 1);
lean_closure_set(v___x_1346_, 0, v_constName_1340_);
v___x_1347_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg(v_env_1345_, v___x_1346_, v_localOnly_1341_);
v___x_1348_ = lean_apply_2(v_toPure_1342_, lean_box(0), v___x_1347_);
return v___x_1348_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore___redArg___lam__0___boxed(lean_object* v_constName_1349_, lean_object* v_localOnly_1350_, lean_object* v_toPure_1351_, lean_object* v_____do__lift_1352_){
_start:
{
uint8_t v_localOnly_boxed_1353_; lean_object* v_res_1354_; 
v_localOnly_boxed_1353_ = lean_unbox(v_localOnly_1350_);
v_res_1354_ = l_Lean_collectAxiomsCore___redArg___lam__0(v_constName_1349_, v_localOnly_boxed_1353_, v_toPure_1351_, v_____do__lift_1352_);
return v_res_1354_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore___redArg(lean_object* v_inst_1355_, lean_object* v_inst_1356_, lean_object* v_constName_1357_, uint8_t v_localOnly_1358_){
_start:
{
lean_object* v_toApplicative_1359_; lean_object* v_toBind_1360_; lean_object* v_getEnv_1361_; lean_object* v_toPure_1362_; lean_object* v___x_1363_; lean_object* v___f_1364_; lean_object* v___x_1365_; 
v_toApplicative_1359_ = lean_ctor_get(v_inst_1355_, 0);
lean_inc_ref(v_toApplicative_1359_);
v_toBind_1360_ = lean_ctor_get(v_inst_1355_, 1);
lean_inc(v_toBind_1360_);
lean_dec_ref(v_inst_1355_);
v_getEnv_1361_ = lean_ctor_get(v_inst_1356_, 0);
lean_inc(v_getEnv_1361_);
lean_dec_ref(v_inst_1356_);
v_toPure_1362_ = lean_ctor_get(v_toApplicative_1359_, 1);
lean_inc(v_toPure_1362_);
lean_dec_ref(v_toApplicative_1359_);
v___x_1363_ = lean_box(v_localOnly_1358_);
v___f_1364_ = lean_alloc_closure((void*)(l_Lean_collectAxiomsCore___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1364_, 0, v_constName_1357_);
lean_closure_set(v___f_1364_, 1, v___x_1363_);
lean_closure_set(v___f_1364_, 2, v_toPure_1362_);
v___x_1365_ = lean_apply_4(v_toBind_1360_, lean_box(0), lean_box(0), v_getEnv_1361_, v___f_1364_);
return v___x_1365_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore___redArg___boxed(lean_object* v_inst_1366_, lean_object* v_inst_1367_, lean_object* v_constName_1368_, lean_object* v_localOnly_1369_){
_start:
{
uint8_t v_localOnly_boxed_1370_; lean_object* v_res_1371_; 
v_localOnly_boxed_1370_ = lean_unbox(v_localOnly_1369_);
v_res_1371_ = l_Lean_collectAxiomsCore___redArg(v_inst_1366_, v_inst_1367_, v_constName_1368_, v_localOnly_boxed_1370_);
return v_res_1371_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore(lean_object* v_m_1372_, lean_object* v_inst_1373_, lean_object* v_inst_1374_, lean_object* v_constName_1375_, uint8_t v_localOnly_1376_){
_start:
{
lean_object* v___x_1377_; 
v___x_1377_ = l_Lean_collectAxiomsCore___redArg(v_inst_1373_, v_inst_1374_, v_constName_1375_, v_localOnly_1376_);
return v___x_1377_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore___boxed(lean_object* v_m_1378_, lean_object* v_inst_1379_, lean_object* v_inst_1380_, lean_object* v_constName_1381_, lean_object* v_localOnly_1382_){
_start:
{
uint8_t v_localOnly_boxed_1383_; lean_object* v_res_1384_; 
v_localOnly_boxed_1383_ = lean_unbox(v_localOnly_1382_);
v_res_1384_ = l_Lean_collectAxiomsCore(v_m_1378_, v_inst_1379_, v_inst_1380_, v_constName_1381_, v_localOnly_boxed_1383_);
return v_res_1384_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__0_spec__0(size_t v_sz_1385_, size_t v_i_1386_, lean_object* v_bs_1387_){
_start:
{
uint8_t v___x_1388_; 
v___x_1388_ = lean_usize_dec_lt(v_i_1386_, v_sz_1385_);
if (v___x_1388_ == 0)
{
return v_bs_1387_;
}
else
{
lean_object* v_v_1389_; lean_object* v___x_1390_; lean_object* v_bs_x27_1391_; lean_object* v___x_1392_; size_t v___x_1393_; size_t v___x_1394_; lean_object* v___x_1395_; 
v_v_1389_ = lean_array_uget(v_bs_1387_, v_i_1386_);
v___x_1390_ = lean_unsigned_to_nat(0u);
v_bs_x27_1391_ = lean_array_uset(v_bs_1387_, v_i_1386_, v___x_1390_);
v___x_1392_ = l_Lean_instToJsonImport_toJson(v_v_1389_);
v___x_1393_ = ((size_t)1ULL);
v___x_1394_ = lean_usize_add(v_i_1386_, v___x_1393_);
v___x_1395_ = lean_array_uset(v_bs_x27_1391_, v_i_1386_, v___x_1392_);
v_i_1386_ = v___x_1394_;
v_bs_1387_ = v___x_1395_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__0_spec__0___boxed(lean_object* v_sz_1397_, lean_object* v_i_1398_, lean_object* v_bs_1399_){
_start:
{
size_t v_sz_boxed_1400_; size_t v_i_boxed_1401_; lean_object* v_res_1402_; 
v_sz_boxed_1400_ = lean_unbox_usize(v_sz_1397_);
lean_dec(v_sz_1397_);
v_i_boxed_1401_ = lean_unbox_usize(v_i_1398_);
lean_dec(v_i_1398_);
v_res_1402_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__0_spec__0(v_sz_boxed_1400_, v_i_boxed_1401_, v_bs_1399_);
return v_res_1402_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__0(lean_object* v_a_1403_){
_start:
{
size_t v_sz_1404_; size_t v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; 
v_sz_1404_ = lean_array_size(v_a_1403_);
v___x_1405_ = ((size_t)0ULL);
v___x_1406_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__0_spec__0(v_sz_1404_, v___x_1405_, v_a_1403_);
v___x_1407_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1407_, 0, v___x_1406_);
return v___x_1407_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__2_spec__4(size_t v_sz_1408_, size_t v_i_1409_, lean_object* v_bs_1410_){
_start:
{
uint8_t v___x_1411_; 
v___x_1411_ = lean_usize_dec_lt(v_i_1409_, v_sz_1408_);
if (v___x_1411_ == 0)
{
return v_bs_1410_;
}
else
{
lean_object* v_v_1412_; lean_object* v___x_1413_; lean_object* v_bs_x27_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; size_t v___x_1417_; size_t v___x_1418_; lean_object* v___x_1419_; 
v_v_1412_ = lean_array_uget(v_bs_1410_, v_i_1409_);
v___x_1413_ = lean_unsigned_to_nat(0u);
v_bs_x27_1414_ = lean_array_uset(v_bs_1410_, v_i_1409_, v___x_1413_);
v___x_1415_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_v_1412_, v___x_1411_);
v___x_1416_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1416_, 0, v___x_1415_);
v___x_1417_ = ((size_t)1ULL);
v___x_1418_ = lean_usize_add(v_i_1409_, v___x_1417_);
v___x_1419_ = lean_array_uset(v_bs_x27_1414_, v_i_1409_, v___x_1416_);
v_i_1409_ = v___x_1418_;
v_bs_1410_ = v___x_1419_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__2_spec__4___boxed(lean_object* v_sz_1421_, lean_object* v_i_1422_, lean_object* v_bs_1423_){
_start:
{
size_t v_sz_boxed_1424_; size_t v_i_boxed_1425_; lean_object* v_res_1426_; 
v_sz_boxed_1424_ = lean_unbox_usize(v_sz_1421_);
lean_dec(v_sz_1421_);
v_i_boxed_1425_ = lean_unbox_usize(v_i_1422_);
lean_dec(v_i_1422_);
v_res_1426_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__2_spec__4(v_sz_boxed_1424_, v_i_boxed_1425_, v_bs_1423_);
return v_res_1426_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__2(lean_object* v_a_1427_){
_start:
{
size_t v_sz_1428_; size_t v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; 
v_sz_1428_ = lean_array_size(v_a_1427_);
v___x_1429_ = ((size_t)0ULL);
v___x_1430_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__2_spec__4(v_sz_1428_, v___x_1429_, v_a_1427_);
v___x_1431_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1431_, 0, v___x_1430_);
return v___x_1431_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__3(lean_object* v_a_1432_, lean_object* v_a_1433_){
_start:
{
if (lean_obj_tag(v_a_1432_) == 0)
{
lean_object* v___x_1434_; 
v___x_1434_ = lean_array_to_list(v_a_1433_);
return v___x_1434_;
}
else
{
lean_object* v_head_1435_; lean_object* v_tail_1436_; lean_object* v___x_1437_; 
v_head_1435_ = lean_ctor_get(v_a_1432_, 0);
lean_inc(v_head_1435_);
v_tail_1436_ = lean_ctor_get(v_a_1432_, 1);
lean_inc(v_tail_1436_);
lean_dec_ref_known(v_a_1432_, 2);
v___x_1437_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_1433_, v_head_1435_);
v_a_1432_ = v_tail_1436_;
v_a_1433_ = v___x_1437_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__1_spec__2(size_t v_sz_1439_, size_t v_i_1440_, lean_object* v_bs_1441_){
_start:
{
uint8_t v___x_1442_; 
v___x_1442_ = lean_usize_dec_lt(v_i_1440_, v_sz_1439_);
if (v___x_1442_ == 0)
{
return v_bs_1441_;
}
else
{
lean_object* v_v_1443_; lean_object* v___x_1444_; lean_object* v_bs_x27_1445_; lean_object* v___x_1446_; size_t v___x_1447_; size_t v___x_1448_; lean_object* v___x_1449_; 
v_v_1443_ = lean_array_uget(v_bs_1441_, v_i_1440_);
v___x_1444_ = lean_unsigned_to_nat(0u);
v_bs_x27_1445_ = lean_array_uset(v_bs_1441_, v_i_1440_, v___x_1444_);
v___x_1446_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1446_, 0, v_v_1443_);
v___x_1447_ = ((size_t)1ULL);
v___x_1448_ = lean_usize_add(v_i_1440_, v___x_1447_);
v___x_1449_ = lean_array_uset(v_bs_x27_1445_, v_i_1440_, v___x_1446_);
v_i_1440_ = v___x_1448_;
v_bs_1441_ = v___x_1449_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__1_spec__2___boxed(lean_object* v_sz_1451_, lean_object* v_i_1452_, lean_object* v_bs_1453_){
_start:
{
size_t v_sz_boxed_1454_; size_t v_i_boxed_1455_; lean_object* v_res_1456_; 
v_sz_boxed_1454_ = lean_unbox_usize(v_sz_1451_);
lean_dec(v_sz_1451_);
v_i_boxed_1455_ = lean_unbox_usize(v_i_1452_);
lean_dec(v_i_1452_);
v_res_1456_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__1_spec__2(v_sz_boxed_1454_, v_i_boxed_1455_, v_bs_1453_);
return v_res_1456_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__1(lean_object* v_a_1457_){
_start:
{
size_t v_sz_1458_; size_t v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; 
v_sz_1458_ = lean_array_size(v_a_1457_);
v___x_1459_ = ((size_t)0ULL);
v___x_1460_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__1_spec__2(v_sz_1458_, v___x_1459_, v_a_1457_);
v___x_1461_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1461_, 0, v___x_1460_);
return v___x_1461_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_instToJsonRequest_toJson(lean_object* v_x_1467_){
_start:
{
lean_object* v_imports_1468_; lean_object* v_searchPath_1469_; lean_object* v_consts_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; 
v_imports_1468_ = lean_ctor_get(v_x_1467_, 0);
lean_inc_ref(v_imports_1468_);
v_searchPath_1469_ = lean_ctor_get(v_x_1467_, 1);
lean_inc_ref(v_searchPath_1469_);
v_consts_1470_ = lean_ctor_get(v_x_1467_, 2);
lean_inc_ref(v_consts_1470_);
lean_dec_ref(v_x_1467_);
v___x_1471_ = ((lean_object*)(l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__0));
v___x_1472_ = l_Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__0(v_imports_1468_);
v___x_1473_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1473_, 0, v___x_1471_);
lean_ctor_set(v___x_1473_, 1, v___x_1472_);
v___x_1474_ = lean_box(0);
v___x_1475_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1475_, 0, v___x_1473_);
lean_ctor_set(v___x_1475_, 1, v___x_1474_);
v___x_1476_ = ((lean_object*)(l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__1));
v___x_1477_ = l_Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__1(v_searchPath_1469_);
v___x_1478_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1478_, 0, v___x_1476_);
lean_ctor_set(v___x_1478_, 1, v___x_1477_);
v___x_1479_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1479_, 0, v___x_1478_);
lean_ctor_set(v___x_1479_, 1, v___x_1474_);
v___x_1480_ = ((lean_object*)(l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__2));
v___x_1481_ = l_Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__2(v_consts_1470_);
v___x_1482_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1482_, 0, v___x_1480_);
lean_ctor_set(v___x_1482_, 1, v___x_1481_);
v___x_1483_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1483_, 0, v___x_1482_);
lean_ctor_set(v___x_1483_, 1, v___x_1474_);
v___x_1484_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1484_, 0, v___x_1483_);
lean_ctor_set(v___x_1484_, 1, v___x_1474_);
v___x_1485_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1485_, 0, v___x_1479_);
lean_ctor_set(v___x_1485_, 1, v___x_1484_);
v___x_1486_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1486_, 0, v___x_1475_);
lean_ctor_set(v___x_1486_, 1, v___x_1485_);
v___x_1487_ = ((lean_object*)(l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__3));
v___x_1488_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__3(v___x_1486_, v___x_1487_);
v___x_1489_ = l_Lean_Json_mkObj(v___x_1488_);
lean_dec(v___x_1488_);
return v___x_1489_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4_spec__7(size_t v_sz_1492_, size_t v_i_1493_, lean_object* v_bs_1494_){
_start:
{
uint8_t v___x_1495_; 
v___x_1495_ = lean_usize_dec_lt(v_i_1493_, v_sz_1492_);
if (v___x_1495_ == 0)
{
lean_object* v___x_1496_; 
v___x_1496_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1496_, 0, v_bs_1494_);
return v___x_1496_;
}
else
{
lean_object* v_v_1497_; lean_object* v___x_1498_; 
v_v_1497_ = lean_array_uget_borrowed(v_bs_1494_, v_i_1493_);
lean_inc(v_v_1497_);
v___x_1498_ = l_Lean_Name_fromJson_x3f(v_v_1497_);
if (lean_obj_tag(v___x_1498_) == 0)
{
lean_object* v_a_1499_; lean_object* v___x_1501_; uint8_t v_isShared_1502_; uint8_t v_isSharedCheck_1506_; 
lean_dec_ref(v_bs_1494_);
v_a_1499_ = lean_ctor_get(v___x_1498_, 0);
v_isSharedCheck_1506_ = !lean_is_exclusive(v___x_1498_);
if (v_isSharedCheck_1506_ == 0)
{
v___x_1501_ = v___x_1498_;
v_isShared_1502_ = v_isSharedCheck_1506_;
goto v_resetjp_1500_;
}
else
{
lean_inc(v_a_1499_);
lean_dec(v___x_1498_);
v___x_1501_ = lean_box(0);
v_isShared_1502_ = v_isSharedCheck_1506_;
goto v_resetjp_1500_;
}
v_resetjp_1500_:
{
lean_object* v___x_1504_; 
if (v_isShared_1502_ == 0)
{
v___x_1504_ = v___x_1501_;
goto v_reusejp_1503_;
}
else
{
lean_object* v_reuseFailAlloc_1505_; 
v_reuseFailAlloc_1505_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1505_, 0, v_a_1499_);
v___x_1504_ = v_reuseFailAlloc_1505_;
goto v_reusejp_1503_;
}
v_reusejp_1503_:
{
return v___x_1504_;
}
}
}
else
{
lean_object* v_a_1507_; lean_object* v___x_1508_; lean_object* v_bs_x27_1509_; size_t v___x_1510_; size_t v___x_1511_; lean_object* v___x_1512_; 
v_a_1507_ = lean_ctor_get(v___x_1498_, 0);
lean_inc(v_a_1507_);
lean_dec_ref_known(v___x_1498_, 1);
v___x_1508_ = lean_unsigned_to_nat(0u);
v_bs_x27_1509_ = lean_array_uset(v_bs_1494_, v_i_1493_, v___x_1508_);
v___x_1510_ = ((size_t)1ULL);
v___x_1511_ = lean_usize_add(v_i_1493_, v___x_1510_);
v___x_1512_ = lean_array_uset(v_bs_x27_1509_, v_i_1493_, v_a_1507_);
v_i_1493_ = v___x_1511_;
v_bs_1494_ = v___x_1512_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4_spec__7___boxed(lean_object* v_sz_1514_, lean_object* v_i_1515_, lean_object* v_bs_1516_){
_start:
{
size_t v_sz_boxed_1517_; size_t v_i_boxed_1518_; lean_object* v_res_1519_; 
v_sz_boxed_1517_ = lean_unbox_usize(v_sz_1514_);
lean_dec(v_sz_1514_);
v_i_boxed_1518_ = lean_unbox_usize(v_i_1515_);
lean_dec(v_i_1515_);
v_res_1519_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4_spec__7(v_sz_boxed_1517_, v_i_boxed_1518_, v_bs_1516_);
return v_res_1519_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4(lean_object* v_x_1522_){
_start:
{
if (lean_obj_tag(v_x_1522_) == 4)
{
lean_object* v_elems_1523_; size_t v_sz_1524_; size_t v___x_1525_; lean_object* v___x_1526_; 
v_elems_1523_ = lean_ctor_get(v_x_1522_, 0);
lean_inc_ref(v_elems_1523_);
lean_dec_ref_known(v_x_1522_, 1);
v_sz_1524_ = lean_array_size(v_elems_1523_);
v___x_1525_ = ((size_t)0ULL);
v___x_1526_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4_spec__7(v_sz_1524_, v___x_1525_, v_elems_1523_);
return v___x_1526_;
}
else
{
lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; 
v___x_1527_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__0));
v___x_1528_ = lean_unsigned_to_nat(80u);
v___x_1529_ = l_Lean_Json_pretty(v_x_1522_, v___x_1528_);
v___x_1530_ = lean_string_append(v___x_1527_, v___x_1529_);
lean_dec_ref(v___x_1529_);
v___x_1531_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__1));
v___x_1532_ = lean_string_append(v___x_1530_, v___x_1531_);
v___x_1533_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1533_, 0, v___x_1532_);
return v___x_1533_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2(lean_object* v_j_1534_, lean_object* v_k_1535_){
_start:
{
lean_object* v___x_1536_; lean_object* v___x_1537_; 
v___x_1536_ = l_Lean_Json_getObjValD(v_j_1534_, v_k_1535_);
v___x_1537_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4(v___x_1536_);
return v___x_1537_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2___boxed(lean_object* v_j_1538_, lean_object* v_k_1539_){
_start:
{
lean_object* v_res_1540_; 
v_res_1540_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2(v_j_1538_, v_k_1539_);
lean_dec_ref(v_k_1539_);
return v_res_1540_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2_spec__4(size_t v_sz_1541_, size_t v_i_1542_, lean_object* v_bs_1543_){
_start:
{
uint8_t v___x_1544_; 
v___x_1544_ = lean_usize_dec_lt(v_i_1542_, v_sz_1541_);
if (v___x_1544_ == 0)
{
lean_object* v___x_1545_; 
v___x_1545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1545_, 0, v_bs_1543_);
return v___x_1545_;
}
else
{
lean_object* v_v_1546_; lean_object* v___x_1547_; 
v_v_1546_ = lean_array_uget_borrowed(v_bs_1543_, v_i_1542_);
lean_inc(v_v_1546_);
v___x_1547_ = l_Lean_Json_getStr_x3f(v_v_1546_);
if (lean_obj_tag(v___x_1547_) == 0)
{
lean_object* v_a_1548_; lean_object* v___x_1550_; uint8_t v_isShared_1551_; uint8_t v_isSharedCheck_1555_; 
lean_dec_ref(v_bs_1543_);
v_a_1548_ = lean_ctor_get(v___x_1547_, 0);
v_isSharedCheck_1555_ = !lean_is_exclusive(v___x_1547_);
if (v_isSharedCheck_1555_ == 0)
{
v___x_1550_ = v___x_1547_;
v_isShared_1551_ = v_isSharedCheck_1555_;
goto v_resetjp_1549_;
}
else
{
lean_inc(v_a_1548_);
lean_dec(v___x_1547_);
v___x_1550_ = lean_box(0);
v_isShared_1551_ = v_isSharedCheck_1555_;
goto v_resetjp_1549_;
}
v_resetjp_1549_:
{
lean_object* v___x_1553_; 
if (v_isShared_1551_ == 0)
{
v___x_1553_ = v___x_1550_;
goto v_reusejp_1552_;
}
else
{
lean_object* v_reuseFailAlloc_1554_; 
v_reuseFailAlloc_1554_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1554_, 0, v_a_1548_);
v___x_1553_ = v_reuseFailAlloc_1554_;
goto v_reusejp_1552_;
}
v_reusejp_1552_:
{
return v___x_1553_;
}
}
}
else
{
lean_object* v_a_1556_; lean_object* v___x_1557_; lean_object* v_bs_x27_1558_; size_t v___x_1559_; size_t v___x_1560_; lean_object* v___x_1561_; 
v_a_1556_ = lean_ctor_get(v___x_1547_, 0);
lean_inc(v_a_1556_);
lean_dec_ref_known(v___x_1547_, 1);
v___x_1557_ = lean_unsigned_to_nat(0u);
v_bs_x27_1558_ = lean_array_uset(v_bs_1543_, v_i_1542_, v___x_1557_);
v___x_1559_ = ((size_t)1ULL);
v___x_1560_ = lean_usize_add(v_i_1542_, v___x_1559_);
v___x_1561_ = lean_array_uset(v_bs_x27_1558_, v_i_1542_, v_a_1556_);
v_i_1542_ = v___x_1560_;
v_bs_1543_ = v___x_1561_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2_spec__4___boxed(lean_object* v_sz_1563_, lean_object* v_i_1564_, lean_object* v_bs_1565_){
_start:
{
size_t v_sz_boxed_1566_; size_t v_i_boxed_1567_; lean_object* v_res_1568_; 
v_sz_boxed_1566_ = lean_unbox_usize(v_sz_1563_);
lean_dec(v_sz_1563_);
v_i_boxed_1567_ = lean_unbox_usize(v_i_1564_);
lean_dec(v_i_1564_);
v_res_1568_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2_spec__4(v_sz_boxed_1566_, v_i_boxed_1567_, v_bs_1565_);
return v_res_1568_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2(lean_object* v_x_1569_){
_start:
{
if (lean_obj_tag(v_x_1569_) == 4)
{
lean_object* v_elems_1570_; size_t v_sz_1571_; size_t v___x_1572_; lean_object* v___x_1573_; 
v_elems_1570_ = lean_ctor_get(v_x_1569_, 0);
lean_inc_ref(v_elems_1570_);
lean_dec_ref_known(v_x_1569_, 1);
v_sz_1571_ = lean_array_size(v_elems_1570_);
v___x_1572_ = ((size_t)0ULL);
v___x_1573_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2_spec__4(v_sz_1571_, v___x_1572_, v_elems_1570_);
return v___x_1573_;
}
else
{
lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; 
v___x_1574_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__0));
v___x_1575_ = lean_unsigned_to_nat(80u);
v___x_1576_ = l_Lean_Json_pretty(v_x_1569_, v___x_1575_);
v___x_1577_ = lean_string_append(v___x_1574_, v___x_1576_);
lean_dec_ref(v___x_1576_);
v___x_1578_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__1));
v___x_1579_ = lean_string_append(v___x_1577_, v___x_1578_);
v___x_1580_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1580_, 0, v___x_1579_);
return v___x_1580_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1(lean_object* v_j_1581_, lean_object* v_k_1582_){
_start:
{
lean_object* v___x_1583_; lean_object* v___x_1584_; 
v___x_1583_ = l_Lean_Json_getObjValD(v_j_1581_, v_k_1582_);
v___x_1584_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2(v___x_1583_);
return v___x_1584_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1___boxed(lean_object* v_j_1585_, lean_object* v_k_1586_){
_start:
{
lean_object* v_res_1587_; 
v_res_1587_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1(v_j_1585_, v_k_1586_);
lean_dec_ref(v_k_1586_);
return v_res_1587_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0_spec__1(size_t v_sz_1588_, size_t v_i_1589_, lean_object* v_bs_1590_){
_start:
{
uint8_t v___x_1591_; 
v___x_1591_ = lean_usize_dec_lt(v_i_1589_, v_sz_1588_);
if (v___x_1591_ == 0)
{
lean_object* v___x_1592_; 
v___x_1592_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1592_, 0, v_bs_1590_);
return v___x_1592_;
}
else
{
lean_object* v_v_1593_; lean_object* v___x_1594_; 
v_v_1593_ = lean_array_uget_borrowed(v_bs_1590_, v_i_1589_);
lean_inc(v_v_1593_);
v___x_1594_ = l_Lean_instFromJsonImport_fromJson(v_v_1593_);
if (lean_obj_tag(v___x_1594_) == 0)
{
lean_object* v_a_1595_; lean_object* v___x_1597_; uint8_t v_isShared_1598_; uint8_t v_isSharedCheck_1602_; 
lean_dec_ref(v_bs_1590_);
v_a_1595_ = lean_ctor_get(v___x_1594_, 0);
v_isSharedCheck_1602_ = !lean_is_exclusive(v___x_1594_);
if (v_isSharedCheck_1602_ == 0)
{
v___x_1597_ = v___x_1594_;
v_isShared_1598_ = v_isSharedCheck_1602_;
goto v_resetjp_1596_;
}
else
{
lean_inc(v_a_1595_);
lean_dec(v___x_1594_);
v___x_1597_ = lean_box(0);
v_isShared_1598_ = v_isSharedCheck_1602_;
goto v_resetjp_1596_;
}
v_resetjp_1596_:
{
lean_object* v___x_1600_; 
if (v_isShared_1598_ == 0)
{
v___x_1600_ = v___x_1597_;
goto v_reusejp_1599_;
}
else
{
lean_object* v_reuseFailAlloc_1601_; 
v_reuseFailAlloc_1601_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1601_, 0, v_a_1595_);
v___x_1600_ = v_reuseFailAlloc_1601_;
goto v_reusejp_1599_;
}
v_reusejp_1599_:
{
return v___x_1600_;
}
}
}
else
{
lean_object* v_a_1603_; lean_object* v___x_1604_; lean_object* v_bs_x27_1605_; size_t v___x_1606_; size_t v___x_1607_; lean_object* v___x_1608_; 
v_a_1603_ = lean_ctor_get(v___x_1594_, 0);
lean_inc(v_a_1603_);
lean_dec_ref_known(v___x_1594_, 1);
v___x_1604_ = lean_unsigned_to_nat(0u);
v_bs_x27_1605_ = lean_array_uset(v_bs_1590_, v_i_1589_, v___x_1604_);
v___x_1606_ = ((size_t)1ULL);
v___x_1607_ = lean_usize_add(v_i_1589_, v___x_1606_);
v___x_1608_ = lean_array_uset(v_bs_x27_1605_, v_i_1589_, v_a_1603_);
v_i_1589_ = v___x_1607_;
v_bs_1590_ = v___x_1608_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0_spec__1___boxed(lean_object* v_sz_1610_, lean_object* v_i_1611_, lean_object* v_bs_1612_){
_start:
{
size_t v_sz_boxed_1613_; size_t v_i_boxed_1614_; lean_object* v_res_1615_; 
v_sz_boxed_1613_ = lean_unbox_usize(v_sz_1610_);
lean_dec(v_sz_1610_);
v_i_boxed_1614_ = lean_unbox_usize(v_i_1611_);
lean_dec(v_i_1611_);
v_res_1615_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0_spec__1(v_sz_boxed_1613_, v_i_boxed_1614_, v_bs_1612_);
return v_res_1615_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0(lean_object* v_x_1616_){
_start:
{
if (lean_obj_tag(v_x_1616_) == 4)
{
lean_object* v_elems_1617_; size_t v_sz_1618_; size_t v___x_1619_; lean_object* v___x_1620_; 
v_elems_1617_ = lean_ctor_get(v_x_1616_, 0);
lean_inc_ref(v_elems_1617_);
lean_dec_ref_known(v_x_1616_, 1);
v_sz_1618_ = lean_array_size(v_elems_1617_);
v___x_1619_ = ((size_t)0ULL);
v___x_1620_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0_spec__1(v_sz_1618_, v___x_1619_, v_elems_1617_);
return v___x_1620_;
}
else
{
lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; 
v___x_1621_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__0));
v___x_1622_ = lean_unsigned_to_nat(80u);
v___x_1623_ = l_Lean_Json_pretty(v_x_1616_, v___x_1622_);
v___x_1624_ = lean_string_append(v___x_1621_, v___x_1623_);
lean_dec_ref(v___x_1623_);
v___x_1625_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__1));
v___x_1626_ = lean_string_append(v___x_1624_, v___x_1625_);
v___x_1627_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1627_, 0, v___x_1626_);
return v___x_1627_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0(lean_object* v_j_1628_, lean_object* v_k_1629_){
_start:
{
lean_object* v___x_1630_; lean_object* v___x_1631_; 
v___x_1630_ = l_Lean_Json_getObjValD(v_j_1628_, v_k_1629_);
v___x_1631_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0(v___x_1630_);
return v___x_1631_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0___boxed(lean_object* v_j_1632_, lean_object* v_k_1633_){
_start:
{
lean_object* v_res_1634_; 
v_res_1634_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0(v_j_1632_, v_k_1633_);
lean_dec_ref(v_k_1633_);
return v_res_1634_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__4(void){
_start:
{
uint8_t v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; 
v___x_1642_ = 1;
v___x_1643_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__3));
v___x_1644_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1643_, v___x_1642_);
return v___x_1644_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6(void){
_start:
{
lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; 
v___x_1646_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__5));
v___x_1647_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__4, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__4_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__4);
v___x_1648_ = lean_string_append(v___x_1647_, v___x_1646_);
return v___x_1648_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__8(void){
_start:
{
uint8_t v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; 
v___x_1651_ = 1;
v___x_1652_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__7));
v___x_1653_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1652_, v___x_1651_);
return v___x_1653_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__9(void){
_start:
{
lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; 
v___x_1654_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__8, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__8_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__8);
v___x_1655_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6);
v___x_1656_ = lean_string_append(v___x_1655_, v___x_1654_);
return v___x_1656_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__11(void){
_start:
{
lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; 
v___x_1658_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__10));
v___x_1659_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__9, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__9_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__9);
v___x_1660_ = lean_string_append(v___x_1659_, v___x_1658_);
return v___x_1660_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__13(void){
_start:
{
uint8_t v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; 
v___x_1663_ = 1;
v___x_1664_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__12));
v___x_1665_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1664_, v___x_1663_);
return v___x_1665_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__14(void){
_start:
{
lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; 
v___x_1666_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__13, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__13_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__13);
v___x_1667_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6);
v___x_1668_ = lean_string_append(v___x_1667_, v___x_1666_);
return v___x_1668_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__15(void){
_start:
{
lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; 
v___x_1669_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__10));
v___x_1670_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__14, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__14_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__14);
v___x_1671_ = lean_string_append(v___x_1670_, v___x_1669_);
return v___x_1671_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__17(void){
_start:
{
uint8_t v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; 
v___x_1674_ = 1;
v___x_1675_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__16));
v___x_1676_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1675_, v___x_1674_);
return v___x_1676_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__18(void){
_start:
{
lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___x_1679_; 
v___x_1677_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__17, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__17_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__17);
v___x_1678_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6);
v___x_1679_ = lean_string_append(v___x_1678_, v___x_1677_);
return v___x_1679_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__19(void){
_start:
{
lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; 
v___x_1680_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__10));
v___x_1681_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__18, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__18_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__18);
v___x_1682_ = lean_string_append(v___x_1681_, v___x_1680_);
return v___x_1682_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_instFromJsonRequest_fromJson(lean_object* v_json_1683_){
_start:
{
lean_object* v___x_1684_; lean_object* v___x_1685_; 
v___x_1684_ = ((lean_object*)(l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__0));
lean_inc(v_json_1683_);
v___x_1685_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0(v_json_1683_, v___x_1684_);
if (lean_obj_tag(v___x_1685_) == 0)
{
lean_object* v_a_1686_; lean_object* v___x_1688_; uint8_t v_isShared_1689_; uint8_t v_isSharedCheck_1695_; 
lean_dec(v_json_1683_);
v_a_1686_ = lean_ctor_get(v___x_1685_, 0);
v_isSharedCheck_1695_ = !lean_is_exclusive(v___x_1685_);
if (v_isSharedCheck_1695_ == 0)
{
v___x_1688_ = v___x_1685_;
v_isShared_1689_ = v_isSharedCheck_1695_;
goto v_resetjp_1687_;
}
else
{
lean_inc(v_a_1686_);
lean_dec(v___x_1685_);
v___x_1688_ = lean_box(0);
v_isShared_1689_ = v_isSharedCheck_1695_;
goto v_resetjp_1687_;
}
v_resetjp_1687_:
{
lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1693_; 
v___x_1690_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__11, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__11_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__11);
v___x_1691_ = lean_string_append(v___x_1690_, v_a_1686_);
lean_dec(v_a_1686_);
if (v_isShared_1689_ == 0)
{
lean_ctor_set(v___x_1688_, 0, v___x_1691_);
v___x_1693_ = v___x_1688_;
goto v_reusejp_1692_;
}
else
{
lean_object* v_reuseFailAlloc_1694_; 
v_reuseFailAlloc_1694_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1694_, 0, v___x_1691_);
v___x_1693_ = v_reuseFailAlloc_1694_;
goto v_reusejp_1692_;
}
v_reusejp_1692_:
{
return v___x_1693_;
}
}
}
else
{
lean_object* v_a_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; 
v_a_1696_ = lean_ctor_get(v___x_1685_, 0);
lean_inc(v_a_1696_);
lean_dec_ref_known(v___x_1685_, 1);
v___x_1697_ = ((lean_object*)(l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__1));
lean_inc(v_json_1683_);
v___x_1698_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1(v_json_1683_, v___x_1697_);
if (lean_obj_tag(v___x_1698_) == 0)
{
lean_object* v_a_1699_; lean_object* v___x_1701_; uint8_t v_isShared_1702_; uint8_t v_isSharedCheck_1708_; 
lean_dec(v_a_1696_);
lean_dec(v_json_1683_);
v_a_1699_ = lean_ctor_get(v___x_1698_, 0);
v_isSharedCheck_1708_ = !lean_is_exclusive(v___x_1698_);
if (v_isSharedCheck_1708_ == 0)
{
v___x_1701_ = v___x_1698_;
v_isShared_1702_ = v_isSharedCheck_1708_;
goto v_resetjp_1700_;
}
else
{
lean_inc(v_a_1699_);
lean_dec(v___x_1698_);
v___x_1701_ = lean_box(0);
v_isShared_1702_ = v_isSharedCheck_1708_;
goto v_resetjp_1700_;
}
v_resetjp_1700_:
{
lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1706_; 
v___x_1703_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__15, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__15_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__15);
v___x_1704_ = lean_string_append(v___x_1703_, v_a_1699_);
lean_dec(v_a_1699_);
if (v_isShared_1702_ == 0)
{
lean_ctor_set(v___x_1701_, 0, v___x_1704_);
v___x_1706_ = v___x_1701_;
goto v_reusejp_1705_;
}
else
{
lean_object* v_reuseFailAlloc_1707_; 
v_reuseFailAlloc_1707_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1707_, 0, v___x_1704_);
v___x_1706_ = v_reuseFailAlloc_1707_;
goto v_reusejp_1705_;
}
v_reusejp_1705_:
{
return v___x_1706_;
}
}
}
else
{
lean_object* v_a_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; 
v_a_1709_ = lean_ctor_get(v___x_1698_, 0);
lean_inc(v_a_1709_);
lean_dec_ref_known(v___x_1698_, 1);
v___x_1710_ = ((lean_object*)(l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__2));
v___x_1711_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2(v_json_1683_, v___x_1710_);
if (lean_obj_tag(v___x_1711_) == 0)
{
lean_object* v_a_1712_; lean_object* v___x_1714_; uint8_t v_isShared_1715_; uint8_t v_isSharedCheck_1721_; 
lean_dec(v_a_1709_);
lean_dec(v_a_1696_);
v_a_1712_ = lean_ctor_get(v___x_1711_, 0);
v_isSharedCheck_1721_ = !lean_is_exclusive(v___x_1711_);
if (v_isSharedCheck_1721_ == 0)
{
v___x_1714_ = v___x_1711_;
v_isShared_1715_ = v_isSharedCheck_1721_;
goto v_resetjp_1713_;
}
else
{
lean_inc(v_a_1712_);
lean_dec(v___x_1711_);
v___x_1714_ = lean_box(0);
v_isShared_1715_ = v_isSharedCheck_1721_;
goto v_resetjp_1713_;
}
v_resetjp_1713_:
{
lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1719_; 
v___x_1716_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__19, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__19_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__19);
v___x_1717_ = lean_string_append(v___x_1716_, v_a_1712_);
lean_dec(v_a_1712_);
if (v_isShared_1715_ == 0)
{
lean_ctor_set(v___x_1714_, 0, v___x_1717_);
v___x_1719_ = v___x_1714_;
goto v_reusejp_1718_;
}
else
{
lean_object* v_reuseFailAlloc_1720_; 
v_reuseFailAlloc_1720_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1720_, 0, v___x_1717_);
v___x_1719_ = v_reuseFailAlloc_1720_;
goto v_reusejp_1718_;
}
v_reusejp_1718_:
{
return v___x_1719_;
}
}
}
else
{
lean_object* v_a_1722_; lean_object* v___x_1724_; uint8_t v_isShared_1725_; uint8_t v_isSharedCheck_1730_; 
v_a_1722_ = lean_ctor_get(v___x_1711_, 0);
v_isSharedCheck_1730_ = !lean_is_exclusive(v___x_1711_);
if (v_isSharedCheck_1730_ == 0)
{
v___x_1724_ = v___x_1711_;
v_isShared_1725_ = v_isSharedCheck_1730_;
goto v_resetjp_1723_;
}
else
{
lean_inc(v_a_1722_);
lean_dec(v___x_1711_);
v___x_1724_ = lean_box(0);
v_isShared_1725_ = v_isSharedCheck_1730_;
goto v_resetjp_1723_;
}
v_resetjp_1723_:
{
lean_object* v___x_1726_; lean_object* v___x_1728_; 
v___x_1726_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1726_, 0, v_a_1696_);
lean_ctor_set(v___x_1726_, 1, v_a_1709_);
lean_ctor_set(v___x_1726_, 2, v_a_1722_);
if (v_isShared_1725_ == 0)
{
lean_ctor_set(v___x_1724_, 0, v___x_1726_);
v___x_1728_ = v___x_1724_;
goto v_reusejp_1727_;
}
else
{
lean_object* v_reuseFailAlloc_1729_; 
v_reuseFailAlloc_1729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1729_, 0, v___x_1726_);
v___x_1728_ = v_reuseFailAlloc_1729_;
goto v_reusejp_1727_;
}
v_reusejp_1727_:
{
return v___x_1728_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__1(size_t v_sz_1733_, size_t v_i_1734_, lean_object* v_bs_1735_){
_start:
{
uint8_t v___x_1736_; 
v___x_1736_ = lean_usize_dec_lt(v_i_1734_, v_sz_1733_);
if (v___x_1736_ == 0)
{
return v_bs_1735_;
}
else
{
lean_object* v_v_1737_; lean_object* v_axioms_1738_; lean_object* v___x_1739_; lean_object* v_bs_x27_1740_; size_t v___x_1741_; size_t v___x_1742_; lean_object* v___x_1743_; 
v_v_1737_ = lean_array_uget_borrowed(v_bs_1735_, v_i_1734_);
v_axioms_1738_ = lean_ctor_get(v_v_1737_, 0);
lean_inc_ref(v_axioms_1738_);
v___x_1739_ = lean_unsigned_to_nat(0u);
v_bs_x27_1740_ = lean_array_uset(v_bs_1735_, v_i_1734_, v___x_1739_);
v___x_1741_ = ((size_t)1ULL);
v___x_1742_ = lean_usize_add(v_i_1734_, v___x_1741_);
v___x_1743_ = lean_array_uset(v_bs_x27_1740_, v_i_1734_, v_axioms_1738_);
v_i_1734_ = v___x_1742_;
v_bs_1735_ = v___x_1743_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__1___boxed(lean_object* v_sz_1745_, lean_object* v_i_1746_, lean_object* v_bs_1747_){
_start:
{
size_t v_sz_boxed_1748_; size_t v_i_boxed_1749_; lean_object* v_res_1750_; 
v_sz_boxed_1748_ = lean_unbox_usize(v_sz_1745_);
lean_dec(v_sz_1745_);
v_i_boxed_1749_ = lean_unbox_usize(v_i_1746_);
lean_dec(v_i_1746_);
v_res_1750_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__1(v_sz_boxed_1748_, v_i_boxed_1749_, v_bs_1747_);
return v_res_1750_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__0(size_t v_sz_1751_, size_t v_i_1752_, lean_object* v_bs_1753_, lean_object* v___y_1754_, lean_object* v___y_1755_){
_start:
{
uint8_t v___x_1756_; 
v___x_1756_ = lean_usize_dec_lt(v_i_1752_, v_sz_1751_);
if (v___x_1756_ == 0)
{
lean_object* v___x_1757_; 
v___x_1757_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1757_, 0, v_bs_1753_);
lean_ctor_set(v___x_1757_, 1, v___y_1755_);
return v___x_1757_;
}
else
{
lean_object* v_v_1758_; lean_object* v___x_1759_; lean_object* v_fst_1760_; lean_object* v_snd_1761_; lean_object* v___x_1762_; lean_object* v_bs_x27_1763_; size_t v___x_1764_; size_t v___x_1765_; lean_object* v___x_1766_; 
v_v_1758_ = lean_array_uget_borrowed(v_bs_1753_, v_i_1752_);
lean_inc(v_v_1758_);
v___x_1759_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet(v_v_1758_, v___y_1754_, v___y_1755_);
v_fst_1760_ = lean_ctor_get(v___x_1759_, 0);
lean_inc(v_fst_1760_);
v_snd_1761_ = lean_ctor_get(v___x_1759_, 1);
lean_inc(v_snd_1761_);
lean_dec_ref(v___x_1759_);
v___x_1762_ = lean_unsigned_to_nat(0u);
v_bs_x27_1763_ = lean_array_uset(v_bs_1753_, v_i_1752_, v___x_1762_);
v___x_1764_ = ((size_t)1ULL);
v___x_1765_ = lean_usize_add(v_i_1752_, v___x_1764_);
v___x_1766_ = lean_array_uset(v_bs_x27_1763_, v_i_1752_, v_fst_1760_);
v_i_1752_ = v___x_1765_;
v_bs_1753_ = v___x_1766_;
v___y_1755_ = v_snd_1761_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__0___boxed(lean_object* v_sz_1768_, lean_object* v_i_1769_, lean_object* v_bs_1770_, lean_object* v___y_1771_, lean_object* v___y_1772_){
_start:
{
size_t v_sz_boxed_1773_; size_t v_i_boxed_1774_; lean_object* v_res_1775_; 
v_sz_boxed_1773_ = lean_unbox_usize(v_sz_1768_);
lean_dec(v_sz_1768_);
v_i_boxed_1774_ = lean_unbox_usize(v_i_1769_);
lean_dec(v_i_1769_);
v_res_1775_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__0(v_sz_boxed_1773_, v_i_boxed_1774_, v_bs_1770_, v___y_1771_, v___y_1772_);
lean_dec_ref(v___y_1771_);
return v_res_1775_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_handleRequest(lean_object* v_req_1780_, lean_object* v_importArts_1781_){
_start:
{
lean_object* v_imports_1783_; lean_object* v_searchPath_1784_; lean_object* v_consts_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; uint32_t v___x_1790_; lean_object* v___x_1791_; uint8_t v___x_1792_; uint8_t v___x_1793_; lean_object* v___x_1794_; 
v_imports_1783_ = lean_ctor_get(v_req_1780_, 0);
lean_inc_ref(v_imports_1783_);
v_searchPath_1784_ = lean_ctor_get(v_req_1780_, 1);
lean_inc_ref(v_searchPath_1784_);
v_consts_1785_ = lean_ctor_get(v_req_1780_, 2);
lean_inc_ref(v_consts_1785_);
lean_dec_ref(v_req_1780_);
v___x_1786_ = l_Lean_searchPathRef;
v___x_1787_ = lean_array_to_list(v_searchPath_1784_);
v___x_1788_ = lean_st_ref_swap(v___x_1786_, v___x_1787_);
lean_dec(v___x_1788_);
v___x_1789_ = l_Lean_Options_empty;
v___x_1790_ = 0;
v___x_1791_ = ((lean_object*)(l_Lean_CollectAxioms_handleRequest___closed__0));
v___x_1792_ = 0;
v___x_1793_ = 2;
v___x_1794_ = l_Lean_importModules(v_imports_1783_, v___x_1789_, v___x_1790_, v___x_1791_, v___x_1792_, v___x_1792_, v___x_1793_, v_importArts_1781_, v___x_1792_);
if (lean_obj_tag(v___x_1794_) == 0)
{
lean_object* v_a_1795_; lean_object* v___x_1797_; uint8_t v_isShared_1798_; uint8_t v_isSharedCheck_1810_; 
v_a_1795_ = lean_ctor_get(v___x_1794_, 0);
v_isSharedCheck_1810_ = !lean_is_exclusive(v___x_1794_);
if (v_isSharedCheck_1810_ == 0)
{
v___x_1797_ = v___x_1794_;
v_isShared_1798_ = v_isSharedCheck_1810_;
goto v_resetjp_1796_;
}
else
{
lean_inc(v_a_1795_);
lean_dec(v___x_1794_);
v___x_1797_ = lean_box(0);
v_isShared_1798_ = v_isSharedCheck_1810_;
goto v_resetjp_1796_;
}
v_resetjp_1796_:
{
size_t v_sz_1799_; size_t v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; size_t v_sz_1805_; lean_object* v___x_1806_; lean_object* v___x_1808_; 
v_sz_1799_ = lean_array_size(v_consts_1785_);
v___x_1800_ = ((size_t)0ULL);
v___x_1801_ = lean_box_usize(v_sz_1799_);
v___x_1802_ = ((lean_object*)(l_Lean_CollectAxioms_handleRequest___boxed__const__1));
v___x_1803_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__0___boxed), 5, 3);
lean_closure_set(v___x_1803_, 0, v___x_1801_);
lean_closure_set(v___x_1803_, 1, v___x_1802_);
lean_closure_set(v___x_1803_, 2, v_consts_1785_);
v___x_1804_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg(v_a_1795_, v___x_1803_, v___x_1792_);
v_sz_1805_ = lean_array_size(v___x_1804_);
v___x_1806_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__1(v_sz_1805_, v___x_1800_, v___x_1804_);
if (v_isShared_1798_ == 0)
{
lean_ctor_set(v___x_1797_, 0, v___x_1806_);
v___x_1808_ = v___x_1797_;
goto v_reusejp_1807_;
}
else
{
lean_object* v_reuseFailAlloc_1809_; 
v_reuseFailAlloc_1809_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1809_, 0, v___x_1806_);
v___x_1808_ = v_reuseFailAlloc_1809_;
goto v_reusejp_1807_;
}
v_reusejp_1807_:
{
return v___x_1808_;
}
}
}
else
{
lean_object* v_a_1811_; lean_object* v___x_1813_; uint8_t v_isShared_1814_; uint8_t v_isSharedCheck_1818_; 
lean_dec_ref(v_consts_1785_);
v_a_1811_ = lean_ctor_get(v___x_1794_, 0);
v_isSharedCheck_1818_ = !lean_is_exclusive(v___x_1794_);
if (v_isSharedCheck_1818_ == 0)
{
v___x_1813_ = v___x_1794_;
v_isShared_1814_ = v_isSharedCheck_1818_;
goto v_resetjp_1812_;
}
else
{
lean_inc(v_a_1811_);
lean_dec(v___x_1794_);
v___x_1813_ = lean_box(0);
v_isShared_1814_ = v_isSharedCheck_1818_;
goto v_resetjp_1812_;
}
v_resetjp_1812_:
{
lean_object* v___x_1816_; 
if (v_isShared_1814_ == 0)
{
v___x_1816_ = v___x_1813_;
goto v_reusejp_1815_;
}
else
{
lean_object* v_reuseFailAlloc_1817_; 
v_reuseFailAlloc_1817_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1817_, 0, v_a_1811_);
v___x_1816_ = v_reuseFailAlloc_1817_;
goto v_reusejp_1815_;
}
v_reusejp_1815_:
{
return v___x_1816_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_handleRequest___boxed(lean_object* v_req_1819_, lean_object* v_importArts_1820_, lean_object* v_a_1821_){
_start:
{
lean_object* v_res_1822_; 
v_res_1822_ = l_Lean_CollectAxioms_handleRequest(v_req_1819_, v_importArts_1820_);
return v_res_1822_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; 
v___x_1829_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn___closed__1_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2_));
v___x_1830_ = lean_st_mk_ref(v___x_1829_);
v___x_1831_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1831_, 0, v___x_1830_);
return v___x_1831_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2____boxed(lean_object* v_a_1832_){
_start:
{
lean_object* v_res_1833_; 
v_res_1833_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2_();
return v_res_1833_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___redArg(lean_object* v_e_1834_){
_start:
{
if (lean_obj_tag(v_e_1834_) == 0)
{
lean_object* v_a_1836_; lean_object* v___x_1838_; uint8_t v_isShared_1839_; uint8_t v_isSharedCheck_1844_; 
v_a_1836_ = lean_ctor_get(v_e_1834_, 0);
v_isSharedCheck_1844_ = !lean_is_exclusive(v_e_1834_);
if (v_isSharedCheck_1844_ == 0)
{
v___x_1838_ = v_e_1834_;
v_isShared_1839_ = v_isSharedCheck_1844_;
goto v_resetjp_1837_;
}
else
{
lean_inc(v_a_1836_);
lean_dec(v_e_1834_);
v___x_1838_ = lean_box(0);
v_isShared_1839_ = v_isSharedCheck_1844_;
goto v_resetjp_1837_;
}
v_resetjp_1837_:
{
lean_object* v___x_1840_; lean_object* v___x_1842_; 
v___x_1840_ = lean_mk_io_user_error(v_a_1836_);
if (v_isShared_1839_ == 0)
{
lean_ctor_set_tag(v___x_1838_, 1);
lean_ctor_set(v___x_1838_, 0, v___x_1840_);
v___x_1842_ = v___x_1838_;
goto v_reusejp_1841_;
}
else
{
lean_object* v_reuseFailAlloc_1843_; 
v_reuseFailAlloc_1843_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1843_, 0, v___x_1840_);
v___x_1842_ = v_reuseFailAlloc_1843_;
goto v_reusejp_1841_;
}
v_reusejp_1841_:
{
return v___x_1842_;
}
}
}
else
{
lean_object* v_a_1845_; lean_object* v___x_1847_; uint8_t v_isShared_1848_; uint8_t v_isSharedCheck_1852_; 
v_a_1845_ = lean_ctor_get(v_e_1834_, 0);
v_isSharedCheck_1852_ = !lean_is_exclusive(v_e_1834_);
if (v_isSharedCheck_1852_ == 0)
{
v___x_1847_ = v_e_1834_;
v_isShared_1848_ = v_isSharedCheck_1852_;
goto v_resetjp_1846_;
}
else
{
lean_inc(v_a_1845_);
lean_dec(v_e_1834_);
v___x_1847_ = lean_box(0);
v_isShared_1848_ = v_isSharedCheck_1852_;
goto v_resetjp_1846_;
}
v_resetjp_1846_:
{
lean_object* v___x_1850_; 
if (v_isShared_1848_ == 0)
{
lean_ctor_set_tag(v___x_1847_, 0);
v___x_1850_ = v___x_1847_;
goto v_reusejp_1849_;
}
else
{
lean_object* v_reuseFailAlloc_1851_; 
v_reuseFailAlloc_1851_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1851_, 0, v_a_1845_);
v___x_1850_ = v_reuseFailAlloc_1851_;
goto v_reusejp_1849_;
}
v_reusejp_1849_:
{
return v___x_1850_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___redArg___boxed(lean_object* v_e_1853_, lean_object* v_a_1854_){
_start:
{
lean_object* v_res_1855_; 
v_res_1855_ = l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___redArg(v_e_1853_);
return v_res_1855_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2(lean_object* v_00_u03b1_1856_, lean_object* v_e_1857_){
_start:
{
lean_object* v___x_1859_; 
v___x_1859_ = l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___redArg(v_e_1857_);
return v___x_1859_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___boxed(lean_object* v_00_u03b1_1860_, lean_object* v_e_1861_, lean_object* v_a_1862_){
_start:
{
lean_object* v_res_1863_; 
v_res_1863_ = l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2(v_00_u03b1_1860_, v_e_1861_);
return v_res_1863_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0___redArg(lean_object* v_t_1864_, lean_object* v_k_1865_, lean_object* v_fallback_1866_){
_start:
{
if (lean_obj_tag(v_t_1864_) == 0)
{
lean_object* v_k_1867_; lean_object* v_v_1868_; lean_object* v_l_1869_; lean_object* v_r_1870_; uint8_t v___x_1871_; 
v_k_1867_ = lean_ctor_get(v_t_1864_, 1);
v_v_1868_ = lean_ctor_get(v_t_1864_, 2);
v_l_1869_ = lean_ctor_get(v_t_1864_, 3);
v_r_1870_ = lean_ctor_get(v_t_1864_, 4);
v___x_1871_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1865_, v_k_1867_);
switch(v___x_1871_)
{
case 0:
{
v_t_1864_ = v_l_1869_;
goto _start;
}
case 1:
{
lean_inc(v_v_1868_);
return v_v_1868_;
}
default: 
{
v_t_1864_ = v_r_1870_;
goto _start;
}
}
}
else
{
lean_inc(v_fallback_1866_);
return v_fallback_1866_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0___redArg___boxed(lean_object* v_t_1874_, lean_object* v_k_1875_, lean_object* v_fallback_1876_){
_start:
{
lean_object* v_res_1877_; 
v_res_1877_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0___redArg(v_t_1874_, v_k_1875_, v_fallback_1876_);
lean_dec(v_fallback_1876_);
lean_dec(v_k_1875_);
lean_dec(v_t_1874_);
return v_res_1877_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__1(lean_object* v_cached_1878_, lean_object* v_as_1879_, size_t v_i_1880_, size_t v_stop_1881_, lean_object* v_b_1882_){
_start:
{
uint8_t v___x_1883_; 
v___x_1883_ = lean_usize_dec_eq(v_i_1880_, v_stop_1881_);
if (v___x_1883_ == 0)
{
lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; size_t v___x_1888_; size_t v___x_1889_; 
v___x_1884_ = lean_array_uget_borrowed(v_as_1879_, v_i_1880_);
v___x_1885_ = ((lean_object*)(l_Lean_instInhabitedCollectedAxioms_default___closed__0));
v___x_1886_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0___redArg(v_cached_1878_, v___x_1884_, v___x_1885_);
v___x_1887_ = l_Array_append___redArg(v_b_1882_, v___x_1886_);
lean_dec(v___x_1886_);
v___x_1888_ = ((size_t)1ULL);
v___x_1889_ = lean_usize_add(v_i_1880_, v___x_1888_);
v_i_1880_ = v___x_1889_;
v_b_1882_ = v___x_1887_;
goto _start;
}
else
{
return v_b_1882_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__1___boxed(lean_object* v_cached_1891_, lean_object* v_as_1892_, lean_object* v_i_1893_, lean_object* v_stop_1894_, lean_object* v_b_1895_){
_start:
{
size_t v_i_boxed_1896_; size_t v_stop_boxed_1897_; lean_object* v_res_1898_; 
v_i_boxed_1896_ = lean_unbox_usize(v_i_1893_);
lean_dec(v_i_1893_);
v_stop_boxed_1897_ = lean_unbox_usize(v_stop_1894_);
lean_dec(v_stop_1894_);
v_res_1898_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__1(v_cached_1891_, v_as_1892_, v_i_boxed_1896_, v_stop_boxed_1897_, v_b_1895_);
lean_dec_ref(v_as_1892_);
lean_dec(v_cached_1891_);
return v_res_1898_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__3(lean_object* v_as_1899_, size_t v_sz_1900_, size_t v_i_1901_, lean_object* v_b_1902_){
_start:
{
uint8_t v___x_1904_; 
v___x_1904_ = lean_usize_dec_lt(v_i_1901_, v_sz_1900_);
if (v___x_1904_ == 0)
{
lean_object* v___x_1905_; 
v___x_1905_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1905_, 0, v_b_1902_);
return v___x_1905_;
}
else
{
lean_object* v_snd_1906_; lean_object* v_fst_1907_; lean_object* v___x_1909_; uint8_t v_isShared_1910_; uint8_t v_isSharedCheck_1940_; 
v_snd_1906_ = lean_ctor_get(v_b_1902_, 1);
v_fst_1907_ = lean_ctor_get(v_b_1902_, 0);
v_isSharedCheck_1940_ = !lean_is_exclusive(v_b_1902_);
if (v_isSharedCheck_1940_ == 0)
{
v___x_1909_ = v_b_1902_;
v_isShared_1910_ = v_isSharedCheck_1940_;
goto v_resetjp_1908_;
}
else
{
lean_inc(v_snd_1906_);
lean_inc(v_fst_1907_);
lean_dec(v_b_1902_);
v___x_1909_ = lean_box(0);
v_isShared_1910_ = v_isSharedCheck_1940_;
goto v_resetjp_1908_;
}
v_resetjp_1908_:
{
lean_object* v_array_1911_; lean_object* v_start_1912_; lean_object* v_stop_1913_; uint8_t v___x_1914_; 
v_array_1911_ = lean_ctor_get(v_snd_1906_, 0);
v_start_1912_ = lean_ctor_get(v_snd_1906_, 1);
v_stop_1913_ = lean_ctor_get(v_snd_1906_, 2);
v___x_1914_ = lean_nat_dec_lt(v_start_1912_, v_stop_1913_);
if (v___x_1914_ == 0)
{
lean_object* v___x_1916_; 
if (v_isShared_1910_ == 0)
{
v___x_1916_ = v___x_1909_;
goto v_reusejp_1915_;
}
else
{
lean_object* v_reuseFailAlloc_1918_; 
v_reuseFailAlloc_1918_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1918_, 0, v_fst_1907_);
lean_ctor_set(v_reuseFailAlloc_1918_, 1, v_snd_1906_);
v___x_1916_ = v_reuseFailAlloc_1918_;
goto v_reusejp_1915_;
}
v_reusejp_1915_:
{
lean_object* v___x_1917_; 
v___x_1917_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1917_, 0, v___x_1916_);
return v___x_1917_;
}
}
else
{
lean_object* v___x_1920_; uint8_t v_isShared_1921_; uint8_t v_isSharedCheck_1936_; 
lean_inc(v_stop_1913_);
lean_inc(v_start_1912_);
lean_inc_ref(v_array_1911_);
v_isSharedCheck_1936_ = !lean_is_exclusive(v_snd_1906_);
if (v_isSharedCheck_1936_ == 0)
{
lean_object* v_unused_1937_; lean_object* v_unused_1938_; lean_object* v_unused_1939_; 
v_unused_1937_ = lean_ctor_get(v_snd_1906_, 2);
lean_dec(v_unused_1937_);
v_unused_1938_ = lean_ctor_get(v_snd_1906_, 1);
lean_dec(v_unused_1938_);
v_unused_1939_ = lean_ctor_get(v_snd_1906_, 0);
lean_dec(v_unused_1939_);
v___x_1920_ = v_snd_1906_;
v_isShared_1921_ = v_isSharedCheck_1936_;
goto v_resetjp_1919_;
}
else
{
lean_dec(v_snd_1906_);
v___x_1920_ = lean_box(0);
v_isShared_1921_ = v_isSharedCheck_1936_;
goto v_resetjp_1919_;
}
v_resetjp_1919_:
{
lean_object* v_a_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1927_; 
v_a_1922_ = lean_array_uget_borrowed(v_as_1899_, v_i_1901_);
v___x_1923_ = lean_array_fget(v_array_1911_, v_start_1912_);
v___x_1924_ = lean_unsigned_to_nat(1u);
v___x_1925_ = lean_nat_add(v_start_1912_, v___x_1924_);
lean_dec(v_start_1912_);
if (v_isShared_1921_ == 0)
{
lean_ctor_set(v___x_1920_, 1, v___x_1925_);
v___x_1927_ = v___x_1920_;
goto v_reusejp_1926_;
}
else
{
lean_object* v_reuseFailAlloc_1935_; 
v_reuseFailAlloc_1935_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1935_, 0, v_array_1911_);
lean_ctor_set(v_reuseFailAlloc_1935_, 1, v___x_1925_);
lean_ctor_set(v_reuseFailAlloc_1935_, 2, v_stop_1913_);
v___x_1927_ = v_reuseFailAlloc_1935_;
goto v_reusejp_1926_;
}
v_reusejp_1926_:
{
lean_object* v___x_1928_; lean_object* v___x_1930_; 
lean_inc(v_a_1922_);
v___x_1928_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_a_1922_, v___x_1923_, v_fst_1907_);
if (v_isShared_1910_ == 0)
{
lean_ctor_set(v___x_1909_, 1, v___x_1927_);
lean_ctor_set(v___x_1909_, 0, v___x_1928_);
v___x_1930_ = v___x_1909_;
goto v_reusejp_1929_;
}
else
{
lean_object* v_reuseFailAlloc_1934_; 
v_reuseFailAlloc_1934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1934_, 0, v___x_1928_);
lean_ctor_set(v_reuseFailAlloc_1934_, 1, v___x_1927_);
v___x_1930_ = v_reuseFailAlloc_1934_;
goto v_reusejp_1929_;
}
v_reusejp_1929_:
{
size_t v___x_1931_; size_t v___x_1932_; 
v___x_1931_ = ((size_t)1ULL);
v___x_1932_ = lean_usize_add(v_i_1901_, v___x_1931_);
v_i_1901_ = v___x_1932_;
v_b_1902_ = v___x_1930_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__3___boxed(lean_object* v_as_1941_, lean_object* v_sz_1942_, lean_object* v_i_1943_, lean_object* v_b_1944_, lean_object* v___y_1945_){
_start:
{
size_t v_sz_boxed_1946_; size_t v_i_boxed_1947_; lean_object* v_res_1948_; 
v_sz_boxed_1946_ = lean_unbox_usize(v_sz_1942_);
lean_dec(v_sz_1942_);
v_i_boxed_1947_ = lean_unbox_usize(v_i_1943_);
lean_dec(v_i_1943_);
v_res_1948_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__3(v_as_1941_, v_sz_boxed_1946_, v_i_boxed_1947_, v_b_1944_);
lean_dec_ref(v_as_1941_);
return v_res_1948_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6___redArg(lean_object* v_xs_1949_, lean_object* v_ys_1950_, lean_object* v_x_1951_){
_start:
{
lean_object* v_zero_1952_; uint8_t v_isZero_1953_; 
v_zero_1952_ = lean_unsigned_to_nat(0u);
v_isZero_1953_ = lean_nat_dec_eq(v_x_1951_, v_zero_1952_);
if (v_isZero_1953_ == 1)
{
lean_dec(v_x_1951_);
return v_isZero_1953_;
}
else
{
lean_object* v_one_1954_; lean_object* v_n_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; uint8_t v___x_1958_; 
v_one_1954_ = lean_unsigned_to_nat(1u);
v_n_1955_ = lean_nat_sub(v_x_1951_, v_one_1954_);
lean_dec(v_x_1951_);
v___x_1956_ = lean_array_fget_borrowed(v_xs_1949_, v_n_1955_);
v___x_1957_ = lean_array_fget_borrowed(v_ys_1950_, v_n_1955_);
v___x_1958_ = l_Lean_instBEqImport_beq(v___x_1956_, v___x_1957_);
if (v___x_1958_ == 0)
{
lean_dec(v_n_1955_);
return v___x_1958_;
}
else
{
v_x_1951_ = v_n_1955_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6___redArg___boxed(lean_object* v_xs_1960_, lean_object* v_ys_1961_, lean_object* v_x_1962_){
_start:
{
uint8_t v_res_1963_; lean_object* v_r_1964_; 
v_res_1963_ = l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6___redArg(v_xs_1960_, v_ys_1961_, v_x_1962_);
lean_dec_ref(v_ys_1961_);
lean_dec_ref(v_xs_1960_);
v_r_1964_ = lean_box(v_res_1963_);
return v_r_1964_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__5(lean_object* v___y_1965_, lean_object* v_as_1966_, size_t v_i_1967_, size_t v_stop_1968_, lean_object* v_b_1969_){
_start:
{
lean_object* v___y_1971_; uint8_t v___x_1975_; 
v___x_1975_ = lean_usize_dec_eq(v_i_1967_, v_stop_1968_);
if (v___x_1975_ == 0)
{
lean_object* v___x_1976_; uint8_t v___x_1977_; 
v___x_1976_ = lean_array_uget_borrowed(v_as_1966_, v_i_1967_);
v___x_1977_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v___x_1976_, v___y_1965_);
if (v___x_1977_ == 0)
{
lean_object* v___x_1978_; 
lean_inc(v___x_1976_);
v___x_1978_ = lean_array_push(v_b_1969_, v___x_1976_);
v___y_1971_ = v___x_1978_;
goto v___jp_1970_;
}
else
{
v___y_1971_ = v_b_1969_;
goto v___jp_1970_;
}
}
else
{
return v_b_1969_;
}
v___jp_1970_:
{
size_t v___x_1972_; size_t v___x_1973_; 
v___x_1972_ = ((size_t)1ULL);
v___x_1973_ = lean_usize_add(v_i_1967_, v___x_1972_);
v_i_1967_ = v___x_1973_;
v_b_1969_ = v___y_1971_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__5___boxed(lean_object* v___y_1979_, lean_object* v_as_1980_, lean_object* v_i_1981_, lean_object* v_stop_1982_, lean_object* v_b_1983_){
_start:
{
size_t v_i_boxed_1984_; size_t v_stop_boxed_1985_; lean_object* v_res_1986_; 
v_i_boxed_1984_ = lean_unbox_usize(v_i_1981_);
lean_dec(v_i_1981_);
v_stop_boxed_1985_ = lean_unbox_usize(v_stop_1982_);
lean_dec(v_stop_1982_);
v_res_1986_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__5(v___y_1979_, v_as_1980_, v_i_boxed_1984_, v_stop_boxed_1985_, v_b_1983_);
lean_dec_ref(v_as_1980_);
lean_dec(v___y_1979_);
return v_res_1986_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4_spec__4(size_t v_sz_1987_, size_t v_i_1988_, lean_object* v_bs_1989_){
_start:
{
uint8_t v___x_1990_; 
v___x_1990_ = lean_usize_dec_lt(v_i_1988_, v_sz_1987_);
if (v___x_1990_ == 0)
{
lean_object* v___x_1991_; 
v___x_1991_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1991_, 0, v_bs_1989_);
return v___x_1991_;
}
else
{
lean_object* v_v_1992_; lean_object* v___x_1993_; 
v_v_1992_ = lean_array_uget_borrowed(v_bs_1989_, v_i_1988_);
lean_inc(v_v_1992_);
v___x_1993_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4(v_v_1992_);
if (lean_obj_tag(v___x_1993_) == 0)
{
lean_object* v_a_1994_; lean_object* v___x_1996_; uint8_t v_isShared_1997_; uint8_t v_isSharedCheck_2001_; 
lean_dec_ref(v_bs_1989_);
v_a_1994_ = lean_ctor_get(v___x_1993_, 0);
v_isSharedCheck_2001_ = !lean_is_exclusive(v___x_1993_);
if (v_isSharedCheck_2001_ == 0)
{
v___x_1996_ = v___x_1993_;
v_isShared_1997_ = v_isSharedCheck_2001_;
goto v_resetjp_1995_;
}
else
{
lean_inc(v_a_1994_);
lean_dec(v___x_1993_);
v___x_1996_ = lean_box(0);
v_isShared_1997_ = v_isSharedCheck_2001_;
goto v_resetjp_1995_;
}
v_resetjp_1995_:
{
lean_object* v___x_1999_; 
if (v_isShared_1997_ == 0)
{
v___x_1999_ = v___x_1996_;
goto v_reusejp_1998_;
}
else
{
lean_object* v_reuseFailAlloc_2000_; 
v_reuseFailAlloc_2000_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2000_, 0, v_a_1994_);
v___x_1999_ = v_reuseFailAlloc_2000_;
goto v_reusejp_1998_;
}
v_reusejp_1998_:
{
return v___x_1999_;
}
}
}
else
{
lean_object* v_a_2002_; lean_object* v___x_2003_; lean_object* v_bs_x27_2004_; size_t v___x_2005_; size_t v___x_2006_; lean_object* v___x_2007_; 
v_a_2002_ = lean_ctor_get(v___x_1993_, 0);
lean_inc(v_a_2002_);
lean_dec_ref_known(v___x_1993_, 1);
v___x_2003_ = lean_unsigned_to_nat(0u);
v_bs_x27_2004_ = lean_array_uset(v_bs_1989_, v_i_1988_, v___x_2003_);
v___x_2005_ = ((size_t)1ULL);
v___x_2006_ = lean_usize_add(v_i_1988_, v___x_2005_);
v___x_2007_ = lean_array_uset(v_bs_x27_2004_, v_i_1988_, v_a_2002_);
v_i_1988_ = v___x_2006_;
v_bs_1989_ = v___x_2007_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4_spec__4___boxed(lean_object* v_sz_2009_, lean_object* v_i_2010_, lean_object* v_bs_2011_){
_start:
{
size_t v_sz_boxed_2012_; size_t v_i_boxed_2013_; lean_object* v_res_2014_; 
v_sz_boxed_2012_ = lean_unbox_usize(v_sz_2009_);
lean_dec(v_sz_2009_);
v_i_boxed_2013_ = lean_unbox_usize(v_i_2010_);
lean_dec(v_i_2010_);
v_res_2014_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4_spec__4(v_sz_boxed_2012_, v_i_boxed_2013_, v_bs_2011_);
return v_res_2014_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4(lean_object* v_x_2015_){
_start:
{
if (lean_obj_tag(v_x_2015_) == 4)
{
lean_object* v_elems_2016_; size_t v_sz_2017_; size_t v___x_2018_; lean_object* v___x_2019_; 
v_elems_2016_ = lean_ctor_get(v_x_2015_, 0);
lean_inc_ref(v_elems_2016_);
lean_dec_ref_known(v_x_2015_, 1);
v_sz_2017_ = lean_array_size(v_elems_2016_);
v___x_2018_ = ((size_t)0ULL);
v___x_2019_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4_spec__4(v_sz_2017_, v___x_2018_, v_elems_2016_);
return v___x_2019_;
}
else
{
lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; 
v___x_2020_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__0));
v___x_2021_ = lean_unsigned_to_nat(80u);
v___x_2022_ = l_Lean_Json_pretty(v_x_2015_, v___x_2021_);
v___x_2023_ = lean_string_append(v___x_2020_, v___x_2022_);
lean_dec_ref(v___x_2022_);
v___x_2024_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__1));
v___x_2025_ = lean_string_append(v___x_2023_, v___x_2024_);
v___x_2026_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2026_, 0, v___x_2025_);
return v___x_2026_;
}
}
}
static lean_object* _init_l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__7(void){
_start:
{
lean_object* v___x_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; lean_object* v___x_2040_; 
v___x_2037_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__4));
v___x_2038_ = lean_unsigned_to_nat(4u);
v___x_2039_ = lean_mk_empty_array_with_capacity(v___x_2038_);
v___x_2040_ = lean_array_push(v___x_2039_, v___x_2037_);
return v___x_2040_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported(lean_object* v_env_2049_, lean_object* v_fileName_2050_, uint8_t v_inServer_2051_, lean_object* v_consts_2052_){
_start:
{
lean_object* v_cached_2055_; lean_object* v___y_2066_; lean_object* v___y_2067_; lean_object* v___x_2071_; lean_object* v_imports_2072_; lean_object* v___x_2073_; lean_object* v___y_2075_; lean_object* v___y_2076_; lean_object* v___y_2077_; lean_object* v___y_2078_; lean_object* v___y_2079_; lean_object* v___x_2124_; lean_object* v___y_2126_; uint8_t v___y_2127_; lean_object* v___y_2128_; uint8_t v___y_2205_; lean_object* v___y_2206_; lean_object* v_fst_2217_; lean_object* v_snd_2218_; lean_object* v___x_2219_; lean_object* v___x_2220_; uint8_t v___x_2221_; 
v___x_2071_ = l_Lean_Environment_header(v_env_2049_);
v_imports_2072_ = lean_ctor_get(v___x_2071_, 1);
lean_inc_ref(v_imports_2072_);
lean_dec_ref(v___x_2071_);
v___x_2073_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolvedRef;
v___x_2124_ = lean_st_ref_get(v___x_2073_);
v_fst_2217_ = lean_ctor_get(v___x_2124_, 0);
lean_inc(v_fst_2217_);
v_snd_2218_ = lean_ctor_get(v___x_2124_, 1);
lean_inc(v_snd_2218_);
lean_dec(v___x_2124_);
v___x_2219_ = lean_array_get_size(v_fst_2217_);
v___x_2220_ = lean_array_get_size(v_imports_2072_);
v___x_2221_ = lean_nat_dec_eq(v___x_2219_, v___x_2220_);
if (v___x_2221_ == 0)
{
lean_dec(v_snd_2218_);
lean_dec(v_fst_2217_);
goto v___jp_2214_;
}
else
{
uint8_t v___x_2222_; 
v___x_2222_ = l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6___redArg(v_fst_2217_, v_imports_2072_, v___x_2219_);
lean_dec(v_fst_2217_);
if (v___x_2222_ == 0)
{
lean_dec(v_snd_2218_);
goto v___jp_2214_;
}
else
{
v___y_2205_ = v___x_2221_;
v___y_2206_ = v_snd_2218_;
goto v___jp_2204_;
}
}
v___jp_2054_:
{
lean_object* v___x_2056_; lean_object* v___x_2057_; lean_object* v___x_2058_; uint8_t v___x_2059_; 
v___x_2056_ = lean_unsigned_to_nat(0u);
v___x_2057_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__0));
v___x_2058_ = lean_array_get_size(v_consts_2052_);
v___x_2059_ = lean_nat_dec_lt(v___x_2056_, v___x_2058_);
if (v___x_2059_ == 0)
{
lean_object* v___x_2060_; 
lean_dec(v_cached_2055_);
v___x_2060_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2060_, 0, v___x_2057_);
return v___x_2060_;
}
else
{
size_t v___x_2061_; size_t v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; 
v___x_2061_ = ((size_t)0ULL);
v___x_2062_ = lean_usize_of_nat(v___x_2058_);
v___x_2063_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__1(v_cached_2055_, v_consts_2052_, v___x_2061_, v___x_2062_, v___x_2057_);
lean_dec(v_cached_2055_);
v___x_2064_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2064_, 0, v___x_2063_);
return v___x_2064_;
}
}
v___jp_2065_:
{
lean_object* v___x_2068_; lean_object* v___x_2069_; lean_object* v___x_2070_; 
lean_inc_ref(v___y_2066_);
v___x_2068_ = lean_string_append(v___y_2066_, v___y_2067_);
v___x_2069_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_2069_, 0, v___x_2068_);
v___x_2070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2070_, 0, v___x_2069_);
return v___x_2070_;
}
v___jp_2074_:
{
lean_object* v___x_2080_; 
v___x_2080_ = l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___redArg(v___y_2079_);
if (lean_obj_tag(v___x_2080_) == 0)
{
lean_object* v_a_2081_; lean_object* v___x_2083_; uint8_t v_isShared_2084_; uint8_t v_isSharedCheck_2115_; 
v_a_2081_ = lean_ctor_get(v___x_2080_, 0);
v_isSharedCheck_2115_ = !lean_is_exclusive(v___x_2080_);
if (v_isSharedCheck_2115_ == 0)
{
v___x_2083_ = v___x_2080_;
v_isShared_2084_ = v_isSharedCheck_2115_;
goto v_resetjp_2082_;
}
else
{
lean_inc(v_a_2081_);
lean_dec(v___x_2080_);
v___x_2083_ = lean_box(0);
v_isShared_2084_ = v_isSharedCheck_2115_;
goto v_resetjp_2082_;
}
v_resetjp_2082_:
{
lean_object* v___x_2085_; uint8_t v___x_2086_; 
v___x_2085_ = lean_array_get_size(v_a_2081_);
v___x_2086_ = lean_nat_dec_eq(v___x_2085_, v___y_2076_);
lean_dec(v___y_2076_);
if (v___x_2086_ == 0)
{
lean_object* v___x_2087_; lean_object* v___x_2089_; 
lean_dec(v_a_2081_);
lean_dec(v___y_2078_);
lean_dec(v___y_2077_);
lean_dec_ref(v___y_2075_);
lean_dec_ref(v_imports_2072_);
v___x_2087_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__2));
if (v_isShared_2084_ == 0)
{
lean_ctor_set_tag(v___x_2083_, 1);
lean_ctor_set(v___x_2083_, 0, v___x_2087_);
v___x_2089_ = v___x_2083_;
goto v_reusejp_2088_;
}
else
{
lean_object* v_reuseFailAlloc_2090_; 
v_reuseFailAlloc_2090_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2090_, 0, v___x_2087_);
v___x_2089_ = v_reuseFailAlloc_2090_;
goto v_reusejp_2088_;
}
v_reusejp_2088_:
{
return v___x_2089_;
}
}
else
{
lean_object* v___x_2091_; lean_object* v___x_2092_; size_t v_sz_2093_; size_t v___x_2094_; lean_object* v___x_2095_; 
lean_del_object(v___x_2083_);
v___x_2091_ = l_Array_toSubarray___redArg(v_a_2081_, v___y_2077_, v___x_2085_);
v___x_2092_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2092_, 0, v___y_2078_);
lean_ctor_set(v___x_2092_, 1, v___x_2091_);
v_sz_2093_ = lean_array_size(v___y_2075_);
v___x_2094_ = ((size_t)0ULL);
v___x_2095_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__3(v___y_2075_, v_sz_2093_, v___x_2094_, v___x_2092_);
lean_dec_ref(v___y_2075_);
if (lean_obj_tag(v___x_2095_) == 0)
{
lean_object* v_a_2096_; lean_object* v_fst_2097_; lean_object* v___x_2099_; uint8_t v_isShared_2100_; uint8_t v_isSharedCheck_2105_; 
v_a_2096_ = lean_ctor_get(v___x_2095_, 0);
lean_inc(v_a_2096_);
lean_dec_ref_known(v___x_2095_, 1);
v_fst_2097_ = lean_ctor_get(v_a_2096_, 0);
v_isSharedCheck_2105_ = !lean_is_exclusive(v_a_2096_);
if (v_isSharedCheck_2105_ == 0)
{
lean_object* v_unused_2106_; 
v_unused_2106_ = lean_ctor_get(v_a_2096_, 1);
lean_dec(v_unused_2106_);
v___x_2099_ = v_a_2096_;
v_isShared_2100_ = v_isSharedCheck_2105_;
goto v_resetjp_2098_;
}
else
{
lean_inc(v_fst_2097_);
lean_dec(v_a_2096_);
v___x_2099_ = lean_box(0);
v_isShared_2100_ = v_isSharedCheck_2105_;
goto v_resetjp_2098_;
}
v_resetjp_2098_:
{
lean_object* v___x_2102_; 
lean_inc(v_fst_2097_);
if (v_isShared_2100_ == 0)
{
lean_ctor_set(v___x_2099_, 1, v_fst_2097_);
lean_ctor_set(v___x_2099_, 0, v_imports_2072_);
v___x_2102_ = v___x_2099_;
goto v_reusejp_2101_;
}
else
{
lean_object* v_reuseFailAlloc_2104_; 
v_reuseFailAlloc_2104_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2104_, 0, v_imports_2072_);
lean_ctor_set(v_reuseFailAlloc_2104_, 1, v_fst_2097_);
v___x_2102_ = v_reuseFailAlloc_2104_;
goto v_reusejp_2101_;
}
v_reusejp_2101_:
{
lean_object* v___x_2103_; 
v___x_2103_ = lean_st_ref_swap(v___x_2073_, v___x_2102_);
lean_dec(v___x_2103_);
v_cached_2055_ = v_fst_2097_;
goto v___jp_2054_;
}
}
}
else
{
lean_object* v_a_2107_; lean_object* v___x_2109_; uint8_t v_isShared_2110_; uint8_t v_isSharedCheck_2114_; 
lean_dec_ref(v_imports_2072_);
v_a_2107_ = lean_ctor_get(v___x_2095_, 0);
v_isSharedCheck_2114_ = !lean_is_exclusive(v___x_2095_);
if (v_isSharedCheck_2114_ == 0)
{
v___x_2109_ = v___x_2095_;
v_isShared_2110_ = v_isSharedCheck_2114_;
goto v_resetjp_2108_;
}
else
{
lean_inc(v_a_2107_);
lean_dec(v___x_2095_);
v___x_2109_ = lean_box(0);
v_isShared_2110_ = v_isSharedCheck_2114_;
goto v_resetjp_2108_;
}
v_resetjp_2108_:
{
lean_object* v___x_2112_; 
if (v_isShared_2110_ == 0)
{
v___x_2112_ = v___x_2109_;
goto v_reusejp_2111_;
}
else
{
lean_object* v_reuseFailAlloc_2113_; 
v_reuseFailAlloc_2113_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2113_, 0, v_a_2107_);
v___x_2112_ = v_reuseFailAlloc_2113_;
goto v_reusejp_2111_;
}
v_reusejp_2111_:
{
return v___x_2112_;
}
}
}
}
}
}
else
{
lean_object* v_a_2116_; lean_object* v___x_2118_; uint8_t v_isShared_2119_; uint8_t v_isSharedCheck_2123_; 
lean_dec(v___y_2078_);
lean_dec(v___y_2077_);
lean_dec(v___y_2076_);
lean_dec_ref(v___y_2075_);
lean_dec_ref(v_imports_2072_);
v_a_2116_ = lean_ctor_get(v___x_2080_, 0);
v_isSharedCheck_2123_ = !lean_is_exclusive(v___x_2080_);
if (v_isSharedCheck_2123_ == 0)
{
v___x_2118_ = v___x_2080_;
v_isShared_2119_ = v_isSharedCheck_2123_;
goto v_resetjp_2117_;
}
else
{
lean_inc(v_a_2116_);
lean_dec(v___x_2080_);
v___x_2118_ = lean_box(0);
v_isShared_2119_ = v_isSharedCheck_2123_;
goto v_resetjp_2117_;
}
v_resetjp_2117_:
{
lean_object* v___x_2121_; 
if (v_isShared_2119_ == 0)
{
v___x_2121_ = v___x_2118_;
goto v_reusejp_2120_;
}
else
{
lean_object* v_reuseFailAlloc_2122_; 
v_reuseFailAlloc_2122_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2122_, 0, v_a_2116_);
v___x_2121_ = v_reuseFailAlloc_2122_;
goto v_reusejp_2120_;
}
v_reusejp_2120_:
{
return v___x_2121_;
}
}
}
}
v___jp_2125_:
{
lean_object* v___x_2129_; lean_object* v___x_2130_; uint8_t v___x_2131_; 
v___x_2129_ = lean_array_get_size(v___y_2128_);
v___x_2130_ = lean_unsigned_to_nat(0u);
v___x_2131_ = lean_nat_dec_eq(v___x_2129_, v___x_2130_);
if (v___x_2131_ == 0)
{
lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; 
v___x_2132_ = l_Lean_searchPathRef;
v___x_2133_ = lean_st_ref_get(v___x_2132_);
v___x_2134_ = lean_array_mk(v___x_2133_);
lean_inc_ref(v___y_2128_);
lean_inc_ref(v_imports_2072_);
v___x_2135_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2135_, 0, v_imports_2072_);
lean_ctor_set(v___x_2135_, 1, v___x_2134_);
lean_ctor_set(v___x_2135_, 2, v___y_2128_);
v___x_2136_ = l_Lean_determineLakePath();
if (lean_obj_tag(v___x_2136_) == 0)
{
lean_object* v_a_2137_; lean_object* v___x_2138_; lean_object* v___x_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; 
v_a_2137_ = lean_ctor_get(v___x_2136_, 0);
lean_inc(v_a_2137_);
lean_dec_ref_known(v___x_2136_, 1);
v___x_2138_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__3));
v___x_2139_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__5));
v___x_2140_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__6));
v___x_2141_ = lean_obj_once(&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__7, &l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__7_once, _init_l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__7);
v___x_2142_ = lean_array_push(v___x_2141_, v_fileName_2050_);
v___x_2143_ = lean_array_push(v___x_2142_, v___x_2139_);
v___x_2144_ = lean_array_push(v___x_2143_, v___x_2140_);
v___x_2145_ = lean_box(0);
v___x_2146_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__8));
v___x_2147_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_2147_, 0, v___x_2138_);
lean_ctor_set(v___x_2147_, 1, v_a_2137_);
lean_ctor_set(v___x_2147_, 2, v___x_2144_);
lean_ctor_set(v___x_2147_, 3, v___x_2145_);
lean_ctor_set(v___x_2147_, 4, v___x_2146_);
lean_ctor_set_uint8(v___x_2147_, sizeof(void*)*5, v___y_2127_);
lean_ctor_set_uint8(v___x_2147_, sizeof(void*)*5 + 1, v___x_2131_);
v___x_2148_ = l_Lean_CollectAxioms_instToJsonRequest_toJson(v___x_2135_);
v___x_2149_ = l_Lean_Json_compress(v___x_2148_);
v___x_2150_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__9));
v___x_2151_ = lean_string_append(v___x_2149_, v___x_2150_);
v___x_2152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2152_, 0, v___x_2151_);
v___x_2153_ = l_IO_Process_output(v___x_2147_, v___x_2152_);
if (lean_obj_tag(v___x_2153_) == 0)
{
lean_object* v_a_2154_; lean_object* v___x_2156_; uint8_t v_isShared_2157_; uint8_t v_isSharedCheck_2187_; 
v_a_2154_ = lean_ctor_get(v___x_2153_, 0);
v_isSharedCheck_2187_ = !lean_is_exclusive(v___x_2153_);
if (v_isSharedCheck_2187_ == 0)
{
v___x_2156_ = v___x_2153_;
v_isShared_2157_ = v_isSharedCheck_2187_;
goto v_resetjp_2155_;
}
else
{
lean_inc(v_a_2154_);
lean_dec(v___x_2153_);
v___x_2156_ = lean_box(0);
v_isShared_2157_ = v_isSharedCheck_2187_;
goto v_resetjp_2155_;
}
v_resetjp_2155_:
{
uint32_t v_exitCode_2158_; lean_object* v_stdout_2159_; lean_object* v_stderr_2160_; uint32_t v___x_2161_; uint8_t v___x_2162_; 
v_exitCode_2158_ = lean_ctor_get_uint32(v_a_2154_, sizeof(void*)*2);
v_stdout_2159_ = lean_ctor_get(v_a_2154_, 0);
lean_inc_ref(v_stdout_2159_);
v_stderr_2160_ = lean_ctor_get(v_a_2154_, 1);
lean_inc_ref(v_stderr_2160_);
lean_dec(v_a_2154_);
v___x_2161_ = 0;
v___x_2162_ = lean_uint32_dec_eq(v_exitCode_2158_, v___x_2161_);
if (v___x_2162_ == 0)
{
uint32_t v___x_2163_; uint8_t v___x_2164_; 
lean_dec_ref(v_stdout_2159_);
lean_dec_ref(v___y_2128_);
lean_dec(v___y_2126_);
lean_dec_ref(v_imports_2072_);
v___x_2163_ = 3;
v___x_2164_ = lean_uint32_dec_eq(v_exitCode_2158_, v___x_2163_);
if (v___x_2164_ == 0)
{
lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_2171_; 
v___x_2165_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__10));
v___x_2166_ = lean_string_append(v___x_2165_, v_stderr_2160_);
lean_dec_ref(v_stderr_2160_);
v___x_2167_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__11));
v___x_2168_ = lean_string_append(v___x_2166_, v___x_2167_);
v___x_2169_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_2169_, 0, v___x_2168_);
if (v_isShared_2157_ == 0)
{
lean_ctor_set_tag(v___x_2156_, 1);
lean_ctor_set(v___x_2156_, 0, v___x_2169_);
v___x_2171_ = v___x_2156_;
goto v_reusejp_2170_;
}
else
{
lean_object* v_reuseFailAlloc_2172_; 
v_reuseFailAlloc_2172_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2172_, 0, v___x_2169_);
v___x_2171_ = v_reuseFailAlloc_2172_;
goto v_reusejp_2170_;
}
v_reusejp_2170_:
{
return v___x_2171_;
}
}
else
{
lean_object* v___x_2173_; 
lean_dec_ref(v_stderr_2160_);
lean_del_object(v___x_2156_);
v___x_2173_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__12));
if (v_inServer_2051_ == 0)
{
lean_object* v___x_2174_; 
v___x_2174_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__13));
v___y_2066_ = v___x_2173_;
v___y_2067_ = v___x_2174_;
goto v___jp_2065_;
}
else
{
lean_object* v___x_2175_; 
v___x_2175_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__14));
v___y_2066_ = v___x_2173_;
v___y_2067_ = v___x_2175_;
goto v___jp_2065_;
}
}
}
else
{
lean_object* v___x_2176_; 
lean_dec_ref(v_stderr_2160_);
lean_del_object(v___x_2156_);
v___x_2176_ = l_Lean_Json_parse(v_stdout_2159_);
if (lean_obj_tag(v___x_2176_) == 0)
{
lean_object* v_a_2177_; lean_object* v___x_2179_; uint8_t v_isShared_2180_; uint8_t v_isSharedCheck_2184_; 
v_a_2177_ = lean_ctor_get(v___x_2176_, 0);
v_isSharedCheck_2184_ = !lean_is_exclusive(v___x_2176_);
if (v_isSharedCheck_2184_ == 0)
{
v___x_2179_ = v___x_2176_;
v_isShared_2180_ = v_isSharedCheck_2184_;
goto v_resetjp_2178_;
}
else
{
lean_inc(v_a_2177_);
lean_dec(v___x_2176_);
v___x_2179_ = lean_box(0);
v_isShared_2180_ = v_isSharedCheck_2184_;
goto v_resetjp_2178_;
}
v_resetjp_2178_:
{
lean_object* v___x_2182_; 
if (v_isShared_2180_ == 0)
{
v___x_2182_ = v___x_2179_;
goto v_reusejp_2181_;
}
else
{
lean_object* v_reuseFailAlloc_2183_; 
v_reuseFailAlloc_2183_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2183_, 0, v_a_2177_);
v___x_2182_ = v_reuseFailAlloc_2183_;
goto v_reusejp_2181_;
}
v_reusejp_2181_:
{
v___y_2075_ = v___y_2128_;
v___y_2076_ = v___x_2129_;
v___y_2077_ = v___x_2130_;
v___y_2078_ = v___y_2126_;
v___y_2079_ = v___x_2182_;
goto v___jp_2074_;
}
}
}
else
{
lean_object* v_a_2185_; lean_object* v___x_2186_; 
v_a_2185_ = lean_ctor_get(v___x_2176_, 0);
lean_inc(v_a_2185_);
lean_dec_ref_known(v___x_2176_, 1);
v___x_2186_ = l_Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4(v_a_2185_);
v___y_2075_ = v___y_2128_;
v___y_2076_ = v___x_2129_;
v___y_2077_ = v___x_2130_;
v___y_2078_ = v___y_2126_;
v___y_2079_ = v___x_2186_;
goto v___jp_2074_;
}
}
}
}
else
{
lean_object* v_a_2188_; lean_object* v___x_2190_; uint8_t v_isShared_2191_; uint8_t v_isSharedCheck_2195_; 
lean_dec_ref(v___y_2128_);
lean_dec(v___y_2126_);
lean_dec_ref(v_imports_2072_);
v_a_2188_ = lean_ctor_get(v___x_2153_, 0);
v_isSharedCheck_2195_ = !lean_is_exclusive(v___x_2153_);
if (v_isSharedCheck_2195_ == 0)
{
v___x_2190_ = v___x_2153_;
v_isShared_2191_ = v_isSharedCheck_2195_;
goto v_resetjp_2189_;
}
else
{
lean_inc(v_a_2188_);
lean_dec(v___x_2153_);
v___x_2190_ = lean_box(0);
v_isShared_2191_ = v_isSharedCheck_2195_;
goto v_resetjp_2189_;
}
v_resetjp_2189_:
{
lean_object* v___x_2193_; 
if (v_isShared_2191_ == 0)
{
v___x_2193_ = v___x_2190_;
goto v_reusejp_2192_;
}
else
{
lean_object* v_reuseFailAlloc_2194_; 
v_reuseFailAlloc_2194_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2194_, 0, v_a_2188_);
v___x_2193_ = v_reuseFailAlloc_2194_;
goto v_reusejp_2192_;
}
v_reusejp_2192_:
{
return v___x_2193_;
}
}
}
}
else
{
lean_object* v_a_2196_; lean_object* v___x_2198_; uint8_t v_isShared_2199_; uint8_t v_isSharedCheck_2203_; 
lean_dec_ref_known(v___x_2135_, 3);
lean_dec_ref(v___y_2128_);
lean_dec(v___y_2126_);
lean_dec_ref(v_imports_2072_);
lean_dec_ref(v_fileName_2050_);
v_a_2196_ = lean_ctor_get(v___x_2136_, 0);
v_isSharedCheck_2203_ = !lean_is_exclusive(v___x_2136_);
if (v_isSharedCheck_2203_ == 0)
{
v___x_2198_ = v___x_2136_;
v_isShared_2199_ = v_isSharedCheck_2203_;
goto v_resetjp_2197_;
}
else
{
lean_inc(v_a_2196_);
lean_dec(v___x_2136_);
v___x_2198_ = lean_box(0);
v_isShared_2199_ = v_isSharedCheck_2203_;
goto v_resetjp_2197_;
}
v_resetjp_2197_:
{
lean_object* v___x_2201_; 
if (v_isShared_2199_ == 0)
{
v___x_2201_ = v___x_2198_;
goto v_reusejp_2200_;
}
else
{
lean_object* v_reuseFailAlloc_2202_; 
v_reuseFailAlloc_2202_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2202_, 0, v_a_2196_);
v___x_2201_ = v_reuseFailAlloc_2202_;
goto v_reusejp_2200_;
}
v_reusejp_2200_:
{
return v___x_2201_;
}
}
}
}
else
{
lean_dec_ref(v___y_2128_);
lean_dec_ref(v_imports_2072_);
lean_dec_ref(v_fileName_2050_);
v_cached_2055_ = v___y_2126_;
goto v___jp_2054_;
}
}
v___jp_2204_:
{
lean_object* v___x_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; uint8_t v___x_2210_; 
v___x_2207_ = lean_unsigned_to_nat(0u);
v___x_2208_ = lean_array_get_size(v_consts_2052_);
v___x_2209_ = ((lean_object*)(l_Lean_instInhabitedCollectedAxioms_default___closed__0));
v___x_2210_ = lean_nat_dec_lt(v___x_2207_, v___x_2208_);
if (v___x_2210_ == 0)
{
v___y_2126_ = v___y_2206_;
v___y_2127_ = v___y_2205_;
v___y_2128_ = v___x_2209_;
goto v___jp_2125_;
}
else
{
size_t v___x_2211_; size_t v___x_2212_; lean_object* v___x_2213_; 
v___x_2211_ = ((size_t)0ULL);
v___x_2212_ = lean_usize_of_nat(v___x_2208_);
v___x_2213_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__5(v___y_2206_, v_consts_2052_, v___x_2211_, v___x_2212_, v___x_2209_);
v___y_2126_ = v___y_2206_;
v___y_2127_ = v___y_2205_;
v___y_2128_ = v___x_2213_;
goto v___jp_2125_;
}
}
v___jp_2214_:
{
uint8_t v___x_2215_; lean_object* v___x_2216_; 
v___x_2215_ = 1;
v___x_2216_ = lean_box(1);
v___y_2205_ = v___x_2215_;
v___y_2206_ = v___x_2216_;
goto v___jp_2204_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___boxed(lean_object* v_env_2223_, lean_object* v_fileName_2224_, lean_object* v_inServer_2225_, lean_object* v_consts_2226_, lean_object* v_a_2227_){
_start:
{
uint8_t v_inServer_boxed_2228_; lean_object* v_res_2229_; 
v_inServer_boxed_2228_ = lean_unbox(v_inServer_2225_);
v_res_2229_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported(v_env_2223_, v_fileName_2224_, v_inServer_boxed_2228_, v_consts_2226_);
lean_dec_ref(v_consts_2226_);
lean_dec_ref(v_env_2223_);
return v_res_2229_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0(lean_object* v_00_u03b4_2230_, lean_object* v_t_2231_, lean_object* v_k_2232_, lean_object* v_fallback_2233_){
_start:
{
lean_object* v___x_2234_; 
v___x_2234_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0___redArg(v_t_2231_, v_k_2232_, v_fallback_2233_);
return v___x_2234_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0___boxed(lean_object* v_00_u03b4_2235_, lean_object* v_t_2236_, lean_object* v_k_2237_, lean_object* v_fallback_2238_){
_start:
{
lean_object* v_res_2239_; 
v_res_2239_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0(v_00_u03b4_2235_, v_t_2236_, v_k_2237_, v_fallback_2238_);
lean_dec(v_fallback_2238_);
lean_dec(v_k_2237_);
lean_dec(v_t_2236_);
return v_res_2239_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6(lean_object* v_xs_2240_, lean_object* v_ys_2241_, lean_object* v_hsz_2242_, lean_object* v_x_2243_, lean_object* v_x_2244_){
_start:
{
uint8_t v___x_2245_; 
v___x_2245_ = l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6___redArg(v_xs_2240_, v_ys_2241_, v_x_2243_);
return v___x_2245_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6___boxed(lean_object* v_xs_2246_, lean_object* v_ys_2247_, lean_object* v_hsz_2248_, lean_object* v_x_2249_, lean_object* v_x_2250_){
_start:
{
uint8_t v_res_2251_; lean_object* v_r_2252_; 
v_res_2251_ = l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6(v_xs_2246_, v_ys_2247_, v_hsz_2248_, v_x_2249_, v_x_2250_);
lean_dec_ref(v_ys_2247_);
lean_dec_ref(v_xs_2246_);
v_r_2252_ = lean_box(v_res_2251_);
return v_r_2252_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ctorIdx___impl(uint8_t v_x_2253_){
_start:
{
lean_object* v___x_2254_; lean_object* v___x_2255_; 
v___x_2254_ = lean_box(v_x_2253_);
v___x_2255_ = lean_obj_tag_nat(v___x_2254_);
lean_dec(v___x_2254_);
return v___x_2255_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ctorIdx___impl___boxed(lean_object* v_x_2256_){
_start:
{
uint8_t v_x_4__boxed_2257_; lean_object* v_res_2258_; 
v_x_4__boxed_2257_ = lean_unbox(v_x_2256_);
v_res_2258_ = l_Lean_CollectAxioms_OnUnresolved_ctorIdx___impl(v_x_4__boxed_2257_);
return v_res_2258_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ctorElim___redArg(lean_object* v_k_2259_){
_start:
{
lean_inc(v_k_2259_);
return v_k_2259_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ctorElim___redArg___boxed(lean_object* v_k_2260_){
_start:
{
lean_object* v_res_2261_; 
v_res_2261_ = l_Lean_CollectAxioms_OnUnresolved_ctorElim___redArg(v_k_2260_);
lean_dec(v_k_2260_);
return v_res_2261_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ctorElim(lean_object* v_motive_2262_, lean_object* v_ctorIdx_2263_, uint8_t v_t_2264_, lean_object* v_h_2265_, lean_object* v_k_2266_){
_start:
{
lean_inc(v_k_2266_);
return v_k_2266_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ctorElim___boxed(lean_object* v_motive_2267_, lean_object* v_ctorIdx_2268_, lean_object* v_t_2269_, lean_object* v_h_2270_, lean_object* v_k_2271_){
_start:
{
uint8_t v_t_boxed_2272_; lean_object* v_res_2273_; 
v_t_boxed_2272_ = lean_unbox(v_t_2269_);
v_res_2273_ = l_Lean_CollectAxioms_OnUnresolved_ctorElim(v_motive_2267_, v_ctorIdx_2268_, v_t_boxed_2272_, v_h_2270_, v_k_2271_);
lean_dec(v_k_2271_);
lean_dec(v_ctorIdx_2268_);
return v_res_2273_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_error_elim___redArg(lean_object* v_error_2274_){
_start:
{
lean_inc(v_error_2274_);
return v_error_2274_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_error_elim___redArg___boxed(lean_object* v_error_2275_){
_start:
{
lean_object* v_res_2276_; 
v_res_2276_ = l_Lean_CollectAxioms_OnUnresolved_error_elim___redArg(v_error_2275_);
lean_dec(v_error_2275_);
return v_res_2276_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_error_elim(lean_object* v_motive_2277_, uint8_t v_t_2278_, lean_object* v_h_2279_, lean_object* v_error_2280_){
_start:
{
lean_inc(v_error_2280_);
return v_error_2280_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_error_elim___boxed(lean_object* v_motive_2281_, lean_object* v_t_2282_, lean_object* v_h_2283_, lean_object* v_error_2284_){
_start:
{
uint8_t v_t_boxed_2285_; lean_object* v_res_2286_; 
v_t_boxed_2285_ = lean_unbox(v_t_2282_);
v_res_2286_ = l_Lean_CollectAxioms_OnUnresolved_error_elim(v_motive_2281_, v_t_boxed_2285_, v_h_2283_, v_error_2284_);
lean_dec(v_error_2284_);
return v_res_2286_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_interactive_elim___redArg(lean_object* v_interactive_2287_){
_start:
{
lean_inc(v_interactive_2287_);
return v_interactive_2287_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_interactive_elim___redArg___boxed(lean_object* v_interactive_2288_){
_start:
{
lean_object* v_res_2289_; 
v_res_2289_ = l_Lean_CollectAxioms_OnUnresolved_interactive_elim___redArg(v_interactive_2288_);
lean_dec(v_interactive_2288_);
return v_res_2289_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_interactive_elim(lean_object* v_motive_2290_, uint8_t v_t_2291_, lean_object* v_h_2292_, lean_object* v_interactive_2293_){
_start:
{
lean_inc(v_interactive_2293_);
return v_interactive_2293_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_interactive_elim___boxed(lean_object* v_motive_2294_, lean_object* v_t_2295_, lean_object* v_h_2296_, lean_object* v_interactive_2297_){
_start:
{
uint8_t v_t_boxed_2298_; lean_object* v_res_2299_; 
v_t_boxed_2298_ = lean_unbox(v_t_2295_);
v_res_2299_ = l_Lean_CollectAxioms_OnUnresolved_interactive_elim(v_motive_2294_, v_t_boxed_2298_, v_h_2296_, v_interactive_2297_);
lean_dec(v_interactive_2297_);
return v_res_2299_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ignore_elim___redArg(lean_object* v_ignore_2300_){
_start:
{
lean_inc(v_ignore_2300_);
return v_ignore_2300_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ignore_elim___redArg___boxed(lean_object* v_ignore_2301_){
_start:
{
lean_object* v_res_2302_; 
v_res_2302_ = l_Lean_CollectAxioms_OnUnresolved_ignore_elim___redArg(v_ignore_2301_);
lean_dec(v_ignore_2301_);
return v_res_2302_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ignore_elim(lean_object* v_motive_2303_, uint8_t v_t_2304_, lean_object* v_h_2305_, lean_object* v_ignore_2306_){
_start:
{
lean_inc(v_ignore_2306_);
return v_ignore_2306_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_OnUnresolved_ignore_elim___boxed(lean_object* v_motive_2307_, lean_object* v_t_2308_, lean_object* v_h_2309_, lean_object* v_ignore_2310_){
_start:
{
uint8_t v_t_boxed_2311_; lean_object* v_res_2312_; 
v_t_boxed_2311_ = lean_unbox(v_t_2308_);
v_res_2312_ = l_Lean_CollectAxioms_OnUnresolved_ignore_elim(v_motive_2307_, v_t_boxed_2311_, v_h_2309_, v_ignore_2310_);
lean_dec(v_ignore_2310_);
return v_res_2312_;
}
}
static uint8_t _init_l_Lean_CollectAxioms_instInhabitedOnUnresolved_default(void){
_start:
{
uint8_t v___x_2313_; 
v___x_2313_ = 0;
return v___x_2313_;
}
}
static uint8_t _init_l_Lean_CollectAxioms_instInhabitedOnUnresolved(void){
_start:
{
uint8_t v___x_2314_; 
v___x_2314_ = 0;
return v___x_2314_;
}
}
LEAN_EXPORT uint8_t l_Lean_CollectAxioms_instBEqOnUnresolved_beq(uint8_t v_x_2315_, uint8_t v_y_2316_){
_start:
{
lean_object* v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; uint8_t v___x_2321_; 
v___x_2317_ = lean_box(v_x_2315_);
v___x_2318_ = lean_obj_tag_nat(v___x_2317_);
lean_dec(v___x_2317_);
v___x_2319_ = lean_box(v_y_2316_);
v___x_2320_ = lean_obj_tag_nat(v___x_2319_);
lean_dec(v___x_2319_);
v___x_2321_ = lean_nat_dec_eq(v___x_2318_, v___x_2320_);
return v___x_2321_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_instBEqOnUnresolved_beq___boxed(lean_object* v_x_2322_, lean_object* v_y_2323_){
_start:
{
uint8_t v_x_24__boxed_2324_; uint8_t v_y_25__boxed_2325_; uint8_t v_res_2326_; lean_object* v_r_2327_; 
v_x_24__boxed_2324_ = lean_unbox(v_x_2322_);
v_y_25__boxed_2325_ = lean_unbox(v_y_2323_);
v_res_2326_ = l_Lean_CollectAxioms_instBEqOnUnresolved_beq(v_x_24__boxed_2324_, v_y_25__boxed_2325_);
v_r_2327_ = lean_box(v_res_2326_);
return v_r_2327_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__0(lean_object* v_it_2330_, lean_object* v_acc_2331_, lean_object* v_recur_2332_){
_start:
{
lean_object* v_array_2333_; lean_object* v_start_2334_; lean_object* v_stop_2335_; lean_object* v___x_2337_; uint8_t v_isShared_2338_; uint8_t v_isSharedCheck_2348_; 
v_array_2333_ = lean_ctor_get(v_it_2330_, 0);
v_start_2334_ = lean_ctor_get(v_it_2330_, 1);
v_stop_2335_ = lean_ctor_get(v_it_2330_, 2);
v_isSharedCheck_2348_ = !lean_is_exclusive(v_it_2330_);
if (v_isSharedCheck_2348_ == 0)
{
v___x_2337_ = v_it_2330_;
v_isShared_2338_ = v_isSharedCheck_2348_;
goto v_resetjp_2336_;
}
else
{
lean_inc(v_stop_2335_);
lean_inc(v_start_2334_);
lean_inc(v_array_2333_);
lean_dec(v_it_2330_);
v___x_2337_ = lean_box(0);
v_isShared_2338_ = v_isSharedCheck_2348_;
goto v_resetjp_2336_;
}
v_resetjp_2336_:
{
uint8_t v___x_2339_; 
v___x_2339_ = lean_nat_dec_lt(v_start_2334_, v_stop_2335_);
if (v___x_2339_ == 0)
{
lean_del_object(v___x_2337_);
lean_dec(v_stop_2335_);
lean_dec(v_start_2334_);
lean_dec_ref(v_array_2333_);
lean_dec_ref(v_recur_2332_);
return v_acc_2331_;
}
else
{
lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v___x_2343_; 
v___x_2340_ = lean_unsigned_to_nat(1u);
v___x_2341_ = lean_nat_add(v_start_2334_, v___x_2340_);
lean_inc_ref(v_array_2333_);
if (v_isShared_2338_ == 0)
{
lean_ctor_set(v___x_2337_, 1, v___x_2341_);
v___x_2343_ = v___x_2337_;
goto v_reusejp_2342_;
}
else
{
lean_object* v_reuseFailAlloc_2347_; 
v_reuseFailAlloc_2347_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2347_, 0, v_array_2333_);
lean_ctor_set(v_reuseFailAlloc_2347_, 1, v___x_2341_);
lean_ctor_set(v_reuseFailAlloc_2347_, 2, v_stop_2335_);
v___x_2343_ = v_reuseFailAlloc_2347_;
goto v_reusejp_2342_;
}
v_reusejp_2342_:
{
lean_object* v___x_2344_; lean_object* v___x_2345_; lean_object* v___x_2346_; 
v___x_2344_ = lean_array_fget(v_array_2333_, v_start_2334_);
lean_dec(v_start_2334_);
lean_dec_ref(v_array_2333_);
v___x_2345_ = lean_array_push(v_acc_2331_, v___x_2344_);
v___x_2346_ = lean_apply_3(v_recur_2332_, v___x_2343_, v___x_2345_, lean_box(0));
return v___x_2346_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__1(lean_object* v_l_2349_, lean_object* v_k_2350_, lean_object* v_x_2351_){
_start:
{
lean_object* v___x_2352_; 
v___x_2352_ = lean_array_push(v_l_2349_, v_k_2350_);
return v___x_2352_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__2(lean_object* v_e_2354_){
_start:
{
lean_object* v___x_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v___x_2360_; 
v___x_2356_ = ((lean_object*)(l_Lean_collectAxioms___redArg___lam__2___closed__0));
v___x_2357_ = lean_io_error_to_string(v_e_2354_);
v___x_2358_ = lean_string_append(v___x_2356_, v___x_2357_);
lean_dec_ref(v___x_2357_);
v___x_2359_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_2359_, 0, v___x_2358_);
v___x_2360_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2360_, 0, v___x_2359_);
return v___x_2360_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__2___boxed(lean_object* v_e_2361_, lean_object* v___y_2362_){
_start:
{
lean_object* v_res_2363_; 
v_res_2363_ = l_Lean_collectAxioms___redArg___lam__2(v_e_2361_);
return v_res_2363_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__3(lean_object* v_toPure_2365_, lean_object* v___f_2366_, lean_object* v___f_2367_, lean_object* v_axioms_2368_, lean_object* v___f_2369_, lean_object* v_resolved_2370_){
_start:
{
lean_object* v___y_2372_; lean_object* v___y_2373_; lean_object* v___y_2374_; lean_object* v___y_2375_; lean_object* v___y_2376_; lean_object* v___y_2380_; lean_object* v___y_2381_; lean_object* v___y_2382_; lean_object* v___y_2383_; lean_object* v___y_2384_; lean_object* v___x_2386_; lean_object* v___x_2387_; lean_object* v___y_2389_; lean_object* v___y_2390_; lean_object* v___y_2401_; lean_object* v___y_2404_; lean_object* v___x_2420_; lean_object* v___f_2421_; lean_object* v___f_2422_; lean_object* v___f_2423_; lean_object* v___f_2424_; lean_object* v___f_2425_; lean_object* v___f_2426_; lean_object* v___f_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; uint8_t v___x_2431_; 
v___x_2386_ = l_Lean_NameSet_empty;
v___x_2387_ = lean_unsigned_to_nat(0u);
v___x_2420_ = lean_array_get_size(v_axioms_2368_);
v___f_2421_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__0));
v___f_2422_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__1));
v___f_2423_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__2));
v___f_2424_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__3));
v___f_2425_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__4));
v___f_2426_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__5));
v___f_2427_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__6));
v___x_2428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2428_, 0, v___f_2421_);
lean_ctor_set(v___x_2428_, 1, v___f_2422_);
v___x_2429_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2429_, 0, v___x_2428_);
lean_ctor_set(v___x_2429_, 1, v___f_2423_);
lean_ctor_set(v___x_2429_, 2, v___f_2424_);
lean_ctor_set(v___x_2429_, 3, v___f_2425_);
lean_ctor_set(v___x_2429_, 4, v___f_2426_);
v___x_2430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2430_, 0, v___x_2429_);
lean_ctor_set(v___x_2430_, 1, v___f_2427_);
v___x_2431_ = lean_nat_dec_lt(v___x_2387_, v___x_2420_);
if (v___x_2431_ == 0)
{
lean_dec_ref_known(v___x_2430_, 2);
lean_dec_ref(v___f_2369_);
lean_dec_ref(v_axioms_2368_);
v___y_2404_ = v___x_2386_;
goto v___jp_2403_;
}
else
{
size_t v___x_2432_; size_t v___x_2433_; lean_object* v___x_2434_; 
v___x_2432_ = ((size_t)0ULL);
v___x_2433_ = lean_usize_of_nat(v___x_2420_);
v___x_2434_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2430_, v___f_2369_, v_axioms_2368_, v___x_2432_, v___x_2433_, v___x_2386_);
v___y_2404_ = v___x_2434_;
goto v___jp_2403_;
}
v___jp_2371_:
{
lean_object* v___x_2377_; lean_object* v___x_2378_; 
lean_inc_ref(v___y_2375_);
v___x_2377_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___y_2375_, v___y_2374_, v___y_2373_, v___y_2372_, v___y_2376_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2376_);
lean_dec(v___y_2374_);
v___x_2378_ = lean_apply_2(v_toPure_2365_, lean_box(0), v___x_2377_);
return v___x_2378_;
}
v___jp_2379_:
{
uint8_t v___x_2385_; 
v___x_2385_ = lean_nat_dec_le(v___y_2384_, v___y_2383_);
if (v___x_2385_ == 0)
{
lean_dec(v___y_2383_);
lean_inc(v___y_2384_);
v___y_2372_ = v___y_2384_;
v___y_2373_ = v___y_2380_;
v___y_2374_ = v___y_2381_;
v___y_2375_ = v___y_2382_;
v___y_2376_ = v___y_2384_;
goto v___jp_2371_;
}
else
{
v___y_2372_ = v___y_2384_;
v___y_2373_ = v___y_2380_;
v___y_2374_ = v___y_2381_;
v___y_2375_ = v___y_2382_;
v___y_2376_ = v___y_2383_;
goto v___jp_2371_;
}
}
v___jp_2388_:
{
lean_object* v___x_2391_; lean_object* v___x_2392_; lean_object* v___x_2393_; uint8_t v___x_2394_; 
v___x_2391_ = lean_mk_empty_array_with_capacity(v___y_2390_);
lean_dec(v___y_2390_);
v___x_2392_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_2366_, v___x_2391_, v___y_2389_);
v___x_2393_ = lean_array_get_size(v___x_2392_);
v___x_2394_ = lean_nat_dec_eq(v___x_2393_, v___x_2387_);
if (v___x_2394_ == 0)
{
lean_object* v___x_2395_; lean_object* v___x_2396_; lean_object* v___x_2397_; uint8_t v___x_2398_; 
v___x_2395_ = ((lean_object*)(l_Lean_collectAxioms___redArg___lam__3___closed__0));
v___x_2396_ = lean_unsigned_to_nat(1u);
v___x_2397_ = lean_nat_sub(v___x_2393_, v___x_2396_);
v___x_2398_ = lean_nat_dec_le(v___x_2387_, v___x_2397_);
if (v___x_2398_ == 0)
{
lean_inc(v___x_2397_);
v___y_2380_ = v___x_2392_;
v___y_2381_ = v___x_2393_;
v___y_2382_ = v___x_2395_;
v___y_2383_ = v___x_2397_;
v___y_2384_ = v___x_2397_;
goto v___jp_2379_;
}
else
{
v___y_2380_ = v___x_2392_;
v___y_2381_ = v___x_2393_;
v___y_2382_ = v___x_2395_;
v___y_2383_ = v___x_2397_;
v___y_2384_ = v___x_2387_;
goto v___jp_2379_;
}
}
else
{
lean_object* v___x_2399_; 
v___x_2399_ = lean_apply_2(v_toPure_2365_, lean_box(0), v___x_2392_);
return v___x_2399_;
}
}
v___jp_2400_:
{
if (lean_obj_tag(v___y_2401_) == 0)
{
lean_object* v_size_2402_; 
v_size_2402_ = lean_ctor_get(v___y_2401_, 0);
lean_inc(v_size_2402_);
v___y_2389_ = v___y_2401_;
v___y_2390_ = v_size_2402_;
goto v___jp_2388_;
}
else
{
v___y_2389_ = v___y_2401_;
v___y_2390_ = v___x_2387_;
goto v___jp_2388_;
}
}
v___jp_2403_:
{
lean_object* v___x_2405_; lean_object* v___f_2406_; lean_object* v___f_2407_; lean_object* v___f_2408_; lean_object* v___f_2409_; lean_object* v___f_2410_; lean_object* v___f_2411_; lean_object* v___f_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; uint8_t v___x_2416_; 
v___x_2405_ = lean_array_get_size(v_resolved_2370_);
v___f_2406_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__0));
v___f_2407_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__1));
v___f_2408_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__2));
v___f_2409_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__3));
v___f_2410_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__4));
v___f_2411_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__5));
v___f_2412_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__6));
v___x_2413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2413_, 0, v___f_2406_);
lean_ctor_set(v___x_2413_, 1, v___f_2407_);
v___x_2414_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2414_, 0, v___x_2413_);
lean_ctor_set(v___x_2414_, 1, v___f_2408_);
lean_ctor_set(v___x_2414_, 2, v___f_2409_);
lean_ctor_set(v___x_2414_, 3, v___f_2410_);
lean_ctor_set(v___x_2414_, 4, v___f_2411_);
v___x_2415_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2415_, 0, v___x_2414_);
lean_ctor_set(v___x_2415_, 1, v___f_2412_);
v___x_2416_ = lean_nat_dec_lt(v___x_2387_, v___x_2405_);
if (v___x_2416_ == 0)
{
lean_dec_ref_known(v___x_2415_, 2);
lean_dec_ref(v_resolved_2370_);
lean_dec_ref(v___f_2367_);
v___y_2401_ = v___y_2404_;
goto v___jp_2400_;
}
else
{
size_t v___x_2417_; size_t v___x_2418_; lean_object* v___x_2419_; 
v___x_2417_ = ((size_t)0ULL);
v___x_2418_ = lean_usize_of_nat(v___x_2405_);
v___x_2419_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2415_, v___f_2367_, v_resolved_2370_, v___x_2417_, v___x_2418_, v___y_2404_);
v___y_2401_ = v___x_2419_;
goto v___jp_2400_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__4(lean_object* v___x_2435_, lean_object* v_env_2436_, lean_object* v_fileName_2437_, lean_object* v_unresolved_2438_, lean_object* v___f_2439_, lean_object* v_inst_2440_, lean_object* v_toBind_2441_, lean_object* v___f_2442_, lean_object* v_____do__lift_2443_){
_start:
{
lean_object* v___x_2444_; lean_object* v_inServer_2445_; lean_object* v___x_2446_; lean_object* v_this_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; 
v___x_2444_ = l_Lean_Elab_inServer;
v_inServer_2445_ = l_Lean_Option_get___redArg(v___x_2435_, v_____do__lift_2443_, v___x_2444_);
v___x_2446_ = lean_alloc_closure((void*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___boxed), 5, 4);
lean_closure_set(v___x_2446_, 0, v_env_2436_);
lean_closure_set(v___x_2446_, 1, v_fileName_2437_);
lean_closure_set(v___x_2446_, 2, v_inServer_2445_);
lean_closure_set(v___x_2446_, 3, v_unresolved_2438_);
v_this_2447_ = lean_alloc_closure((void*)(l_instMonadExceptOfEIO___aux__3___boxed), 5, 4);
lean_closure_set(v_this_2447_, 0, lean_box(0));
lean_closure_set(v_this_2447_, 1, lean_box(0));
lean_closure_set(v_this_2447_, 2, v___x_2446_);
lean_closure_set(v_this_2447_, 3, v___f_2439_);
v___x_2448_ = lean_apply_2(v_inst_2440_, lean_box(0), v_this_2447_);
v___x_2449_ = lean_apply_4(v_toBind_2441_, lean_box(0), lean_box(0), v___x_2448_, v___f_2442_);
return v___x_2449_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__4___boxed(lean_object* v___x_2450_, lean_object* v_env_2451_, lean_object* v_fileName_2452_, lean_object* v_unresolved_2453_, lean_object* v___f_2454_, lean_object* v_inst_2455_, lean_object* v_toBind_2456_, lean_object* v___f_2457_, lean_object* v_____do__lift_2458_){
_start:
{
lean_object* v_res_2459_; 
v_res_2459_ = l_Lean_collectAxioms___redArg___lam__4(v___x_2450_, v_env_2451_, v_fileName_2452_, v_unresolved_2453_, v___f_2454_, v_inst_2455_, v_toBind_2456_, v___f_2457_, v_____do__lift_2458_);
lean_dec_ref(v_____do__lift_2458_);
return v_res_2459_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__5(lean_object* v_inst_2460_, lean_object* v___x_2461_, lean_object* v_env_2462_, lean_object* v_unresolved_2463_, lean_object* v___f_2464_, lean_object* v_inst_2465_, lean_object* v_toBind_2466_, lean_object* v___f_2467_, lean_object* v_fileName_2468_){
_start:
{
lean_object* v_getOptions_2469_; lean_object* v___f_2470_; lean_object* v___x_2471_; 
v_getOptions_2469_ = lean_ctor_get(v_inst_2460_, 0);
lean_inc(v_getOptions_2469_);
lean_dec_ref(v_inst_2460_);
lean_inc(v_toBind_2466_);
v___f_2470_ = lean_alloc_closure((void*)(l_Lean_collectAxioms___redArg___lam__4___boxed), 9, 8);
lean_closure_set(v___f_2470_, 0, v___x_2461_);
lean_closure_set(v___f_2470_, 1, v_env_2462_);
lean_closure_set(v___f_2470_, 2, v_fileName_2468_);
lean_closure_set(v___f_2470_, 3, v_unresolved_2463_);
lean_closure_set(v___f_2470_, 4, v___f_2464_);
lean_closure_set(v___f_2470_, 5, v_inst_2465_);
lean_closure_set(v___f_2470_, 6, v_toBind_2466_);
lean_closure_set(v___f_2470_, 7, v___f_2467_);
v___x_2471_ = lean_apply_4(v_toBind_2466_, lean_box(0), lean_box(0), v_getOptions_2469_, v___f_2470_);
return v___x_2471_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__6(lean_object* v_inst_2472_, lean_object* v_inst_2473_, lean_object* v___x_2474_, lean_object* v_unresolved_2475_, lean_object* v___f_2476_, lean_object* v_inst_2477_, lean_object* v_toBind_2478_, lean_object* v___f_2479_, lean_object* v_env_2480_){
_start:
{
lean_object* v_getFileName_2481_; lean_object* v___f_2482_; lean_object* v___x_2483_; 
v_getFileName_2481_ = lean_ctor_get(v_inst_2472_, 2);
lean_inc(v_getFileName_2481_);
lean_dec_ref(v_inst_2472_);
lean_inc(v_toBind_2478_);
v___f_2482_ = lean_alloc_closure((void*)(l_Lean_collectAxioms___redArg___lam__5), 9, 8);
lean_closure_set(v___f_2482_, 0, v_inst_2473_);
lean_closure_set(v___f_2482_, 1, v___x_2474_);
lean_closure_set(v___f_2482_, 2, v_env_2480_);
lean_closure_set(v___f_2482_, 3, v_unresolved_2475_);
lean_closure_set(v___f_2482_, 4, v___f_2476_);
lean_closure_set(v___f_2482_, 5, v_inst_2477_);
lean_closure_set(v___f_2482_, 6, v_toBind_2478_);
lean_closure_set(v___f_2482_, 7, v___f_2479_);
v___x_2483_ = lean_apply_4(v_toBind_2478_, lean_box(0), lean_box(0), v_getFileName_2481_, v___f_2482_);
return v___x_2483_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__7(lean_object* v_inst_2484_, lean_object* v_toBind_2485_, lean_object* v___f_2486_, lean_object* v_____r_2487_){
_start:
{
lean_object* v_getEnv_2488_; lean_object* v___x_2489_; 
v_getEnv_2488_ = lean_ctor_get(v_inst_2484_, 0);
lean_inc(v_getEnv_2488_);
lean_dec_ref(v_inst_2484_);
v___x_2489_ = lean_apply_4(v_toBind_2485_, lean_box(0), lean_box(0), v_getEnv_2488_, v___f_2486_);
return v___x_2489_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__8(lean_object* v___f_2490_, lean_object* v_____r_2491_){
_start:
{
lean_object* v___x_2492_; 
v___x_2492_ = lean_apply_1(v___f_2490_, v_____r_2491_);
return v___x_2492_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__9(lean_object* v_toPure_2498_, lean_object* v___f_2499_, lean_object* v___f_2500_, lean_object* v___f_2501_, lean_object* v_inst_2502_, lean_object* v_inst_2503_, lean_object* v___x_2504_, lean_object* v___f_2505_, lean_object* v_inst_2506_, lean_object* v_toBind_2507_, lean_object* v_inst_2508_, uint8_t v_onUnresolved_2509_, lean_object* v___f_2510_, lean_object* v_constName_2511_, lean_object* v___f_2512_, lean_object* v_____x_2513_){
_start:
{
lean_object* v_axioms_2514_; lean_object* v_unresolved_2515_; lean_object* v___x_2516_; lean_object* v___x_2517_; uint8_t v___x_2518_; 
v_axioms_2514_ = lean_ctor_get(v_____x_2513_, 0);
lean_inc_ref(v_axioms_2514_);
v_unresolved_2515_ = lean_ctor_get(v_____x_2513_, 1);
lean_inc_ref(v_unresolved_2515_);
lean_dec_ref(v_____x_2513_);
v___x_2516_ = lean_array_get_size(v_unresolved_2515_);
v___x_2517_ = lean_unsigned_to_nat(0u);
v___x_2518_ = lean_nat_dec_eq(v___x_2516_, v___x_2517_);
if (v___x_2518_ == 0)
{
lean_object* v___f_2519_; lean_object* v___f_2520_; lean_object* v___f_2521_; 
lean_inc_ref(v_axioms_2514_);
lean_inc(v_toPure_2498_);
v___f_2519_ = lean_alloc_closure((void*)(l_Lean_collectAxioms___redArg___lam__3), 6, 5);
lean_closure_set(v___f_2519_, 0, v_toPure_2498_);
lean_closure_set(v___f_2519_, 1, v___f_2499_);
lean_closure_set(v___f_2519_, 2, v___f_2500_);
lean_closure_set(v___f_2519_, 3, v_axioms_2514_);
lean_closure_set(v___f_2519_, 4, v___f_2501_);
lean_inc_n(v_toBind_2507_, 2);
lean_inc(v_inst_2506_);
lean_inc_ref(v_unresolved_2515_);
v___f_2520_ = lean_alloc_closure((void*)(l_Lean_collectAxioms___redArg___lam__6), 9, 8);
lean_closure_set(v___f_2520_, 0, v_inst_2502_);
lean_closure_set(v___f_2520_, 1, v_inst_2503_);
lean_closure_set(v___f_2520_, 2, v___x_2504_);
lean_closure_set(v___f_2520_, 3, v_unresolved_2515_);
lean_closure_set(v___f_2520_, 4, v___f_2505_);
lean_closure_set(v___f_2520_, 5, v_inst_2506_);
lean_closure_set(v___f_2520_, 6, v_toBind_2507_);
lean_closure_set(v___f_2520_, 7, v___f_2519_);
lean_inc_ref(v___f_2520_);
lean_inc_ref(v_inst_2508_);
v___f_2521_ = lean_alloc_closure((void*)(l_Lean_collectAxioms___redArg___lam__7), 4, 3);
lean_closure_set(v___f_2521_, 0, v_inst_2508_);
lean_closure_set(v___f_2521_, 1, v_toBind_2507_);
lean_closure_set(v___f_2521_, 2, v___f_2520_);
switch(v_onUnresolved_2509_)
{
case 0:
{
lean_object* v___f_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; lean_object* v___x_2525_; lean_object* v___x_2526_; lean_object* v_shown_2527_; lean_object* v___y_2529_; uint8_t v___x_2545_; 
lean_dec_ref(v___f_2520_);
lean_dec_ref(v_axioms_2514_);
lean_dec_ref(v_inst_2508_);
lean_dec(v_toPure_2498_);
v___f_2522_ = lean_alloc_closure((void*)(l_Lean_collectAxioms___redArg___lam__8), 2, 1);
lean_closure_set(v___f_2522_, 0, v___f_2521_);
v___x_2523_ = lean_unsigned_to_nat(5u);
v___x_2524_ = l_Array_toSubarray___redArg(v_unresolved_2515_, v___x_2517_, v___x_2523_);
v___x_2525_ = ((lean_object*)(l_Lean_instInhabitedCollectedAxioms_default___closed__0));
v___x_2526_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___redArg(v___f_2510_, v___x_2524_, v___x_2525_);
v_shown_2527_ = lean_array_to_list(v___x_2526_);
v___x_2545_ = lean_nat_dec_lt(v___x_2523_, v___x_2516_);
if (v___x_2545_ == 0)
{
lean_object* v___x_2546_; 
v___x_2546_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__13));
v___y_2529_ = v___x_2546_;
goto v___jp_2528_;
}
else
{
lean_object* v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2550_; lean_object* v___x_2551_; lean_object* v___x_2552_; 
v___x_2547_ = ((lean_object*)(l_Lean_collectAxioms___redArg___lam__9___closed__3));
v___x_2548_ = lean_nat_sub(v___x_2516_, v___x_2523_);
v___x_2549_ = l_Nat_reprFast(v___x_2548_);
lean_dec(v___x_2548_);
v___x_2550_ = lean_string_append(v___x_2547_, v___x_2549_);
lean_dec_ref(v___x_2549_);
v___x_2551_ = ((lean_object*)(l_Lean_collectAxioms___redArg___lam__9___closed__4));
v___x_2552_ = lean_string_append(v___x_2550_, v___x_2551_);
v___y_2529_ = v___x_2552_;
goto v___jp_2528_;
}
v___jp_2528_:
{
lean_object* v___x_2530_; uint8_t v___x_2531_; lean_object* v___x_2532_; lean_object* v___x_2533_; lean_object* v___x_2534_; lean_object* v___x_2535_; lean_object* v___x_2536_; lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; 
v___x_2530_ = ((lean_object*)(l_Lean_collectAxioms___redArg___lam__9___closed__0));
v___x_2531_ = 1;
v___x_2532_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_constName_2511_, v___x_2531_);
v___x_2533_ = lean_string_append(v___x_2530_, v___x_2532_);
lean_dec_ref(v___x_2532_);
v___x_2534_ = ((lean_object*)(l_Lean_collectAxioms___redArg___lam__9___closed__1));
v___x_2535_ = lean_string_append(v___x_2533_, v___x_2534_);
v___x_2536_ = l_List_toString___redArg(v___f_2512_, v_shown_2527_);
v___x_2537_ = lean_string_append(v___x_2535_, v___x_2536_);
lean_dec_ref(v___x_2536_);
v___x_2538_ = lean_string_append(v___x_2537_, v___y_2529_);
lean_dec_ref(v___y_2529_);
v___x_2539_ = ((lean_object*)(l_Lean_collectAxioms___redArg___lam__9___closed__2));
v___x_2540_ = lean_string_append(v___x_2538_, v___x_2539_);
v___x_2541_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_2541_, 0, v___x_2540_);
v___x_2542_ = lean_alloc_closure((void*)(l_instMonadExceptOfEIO___aux__1___boxed), 4, 3);
lean_closure_set(v___x_2542_, 0, lean_box(0));
lean_closure_set(v___x_2542_, 1, lean_box(0));
lean_closure_set(v___x_2542_, 2, v___x_2541_);
v___x_2543_ = lean_apply_2(v_inst_2506_, lean_box(0), v___x_2542_);
v___x_2544_ = lean_apply_4(v_toBind_2507_, lean_box(0), lean_box(0), v___x_2543_, v___f_2522_);
return v___x_2544_;
}
}
case 1:
{
lean_object* v___x_2553_; lean_object* v___x_2554_; 
lean_dec_ref(v___f_2521_);
lean_dec_ref(v_unresolved_2515_);
lean_dec_ref(v_axioms_2514_);
lean_dec_ref(v___f_2512_);
lean_dec(v_constName_2511_);
lean_dec_ref(v___f_2510_);
lean_dec(v_inst_2506_);
lean_dec(v_toPure_2498_);
v___x_2553_ = lean_box(0);
v___x_2554_ = l_Lean_collectAxioms___redArg___lam__7(v_inst_2508_, v_toBind_2507_, v___f_2520_, v___x_2553_);
return v___x_2554_;
}
default: 
{
lean_object* v___x_2555_; 
lean_dec_ref(v___f_2521_);
lean_dec_ref(v___f_2520_);
lean_dec_ref(v_unresolved_2515_);
lean_dec_ref(v___f_2512_);
lean_dec(v_constName_2511_);
lean_dec_ref(v___f_2510_);
lean_dec_ref(v_inst_2508_);
lean_dec(v_toBind_2507_);
lean_dec(v_inst_2506_);
v___x_2555_ = lean_apply_2(v_toPure_2498_, lean_box(0), v_axioms_2514_);
return v___x_2555_;
}
}
}
else
{
lean_object* v___x_2556_; 
lean_dec_ref(v_unresolved_2515_);
lean_dec_ref(v___f_2512_);
lean_dec(v_constName_2511_);
lean_dec_ref(v___f_2510_);
lean_dec_ref(v_inst_2508_);
lean_dec(v_toBind_2507_);
lean_dec(v_inst_2506_);
lean_dec_ref(v___f_2505_);
lean_dec_ref(v___x_2504_);
lean_dec_ref(v_inst_2503_);
lean_dec_ref(v_inst_2502_);
lean_dec_ref(v___f_2501_);
lean_dec_ref(v___f_2500_);
lean_dec_ref(v___f_2499_);
v___x_2556_ = lean_apply_2(v_toPure_2498_, lean_box(0), v_axioms_2514_);
return v___x_2556_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__9___boxed(lean_object* v_toPure_2557_, lean_object* v___f_2558_, lean_object* v___f_2559_, lean_object* v___f_2560_, lean_object* v_inst_2561_, lean_object* v_inst_2562_, lean_object* v___x_2563_, lean_object* v___f_2564_, lean_object* v_inst_2565_, lean_object* v_toBind_2566_, lean_object* v_inst_2567_, lean_object* v_onUnresolved_2568_, lean_object* v___f_2569_, lean_object* v_constName_2570_, lean_object* v___f_2571_, lean_object* v_____x_2572_){
_start:
{
uint8_t v_onUnresolved_boxed_2573_; lean_object* v_res_2574_; 
v_onUnresolved_boxed_2573_ = lean_unbox(v_onUnresolved_2568_);
v_res_2574_ = l_Lean_collectAxioms___redArg___lam__9(v_toPure_2557_, v___f_2558_, v___f_2559_, v___f_2560_, v_inst_2561_, v_inst_2562_, v___x_2563_, v___f_2564_, v_inst_2565_, v_toBind_2566_, v_inst_2567_, v_onUnresolved_boxed_2573_, v___f_2569_, v_constName_2570_, v___f_2571_, v_____x_2572_);
return v_res_2574_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg(lean_object* v_inst_2580_, lean_object* v_inst_2581_, lean_object* v_inst_2582_, lean_object* v_inst_2583_, lean_object* v_inst_2584_, lean_object* v_constName_2585_, uint8_t v_onUnresolved_2586_){
_start:
{
lean_object* v___x_2587_; lean_object* v_toApplicative_2588_; lean_object* v_toBind_2589_; lean_object* v_toPure_2590_; lean_object* v___f_2591_; lean_object* v___f_2592_; lean_object* v___f_2593_; lean_object* v___f_2594_; lean_object* v___f_2595_; uint8_t v___x_2596_; lean_object* v___x_2597_; lean_object* v___x_2598_; lean_object* v___f_2599_; lean_object* v___x_2600_; 
v___x_2587_ = l_Lean_KVMap_instValueBool;
v_toApplicative_2588_ = lean_ctor_get(v_inst_2580_, 0);
v_toBind_2589_ = lean_ctor_get(v_inst_2580_, 1);
lean_inc_n(v_toBind_2589_, 2);
v_toPure_2590_ = lean_ctor_get(v_toApplicative_2588_, 1);
lean_inc(v_toPure_2590_);
v___f_2591_ = ((lean_object*)(l_Lean_collectAxioms___redArg___closed__0));
v___f_2592_ = ((lean_object*)(l_Lean_collectAxioms___redArg___closed__1));
v___f_2593_ = ((lean_object*)(l_Lean_collectAxioms___redArg___closed__2));
v___f_2594_ = ((lean_object*)(l_Lean_collectAxioms___redArg___closed__3));
v___f_2595_ = ((lean_object*)(l_Lean_collectAxioms___redArg___closed__4));
v___x_2596_ = 0;
lean_inc(v_constName_2585_);
lean_inc_ref(v_inst_2581_);
v___x_2597_ = l_Lean_collectAxiomsCore___redArg(v_inst_2580_, v_inst_2581_, v_constName_2585_, v___x_2596_);
v___x_2598_ = lean_box(v_onUnresolved_2586_);
v___f_2599_ = lean_alloc_closure((void*)(l_Lean_collectAxioms___redArg___lam__9___boxed), 16, 15);
lean_closure_set(v___f_2599_, 0, v_toPure_2590_);
lean_closure_set(v___f_2599_, 1, v___f_2592_);
lean_closure_set(v___f_2599_, 2, v___f_2593_);
lean_closure_set(v___f_2599_, 3, v___f_2593_);
lean_closure_set(v___f_2599_, 4, v_inst_2582_);
lean_closure_set(v___f_2599_, 5, v_inst_2583_);
lean_closure_set(v___f_2599_, 6, v___x_2587_);
lean_closure_set(v___f_2599_, 7, v___f_2594_);
lean_closure_set(v___f_2599_, 8, v_inst_2584_);
lean_closure_set(v___f_2599_, 9, v_toBind_2589_);
lean_closure_set(v___f_2599_, 10, v_inst_2581_);
lean_closure_set(v___f_2599_, 11, v___x_2598_);
lean_closure_set(v___f_2599_, 12, v___f_2591_);
lean_closure_set(v___f_2599_, 13, v_constName_2585_);
lean_closure_set(v___f_2599_, 14, v___f_2595_);
v___x_2600_ = lean_apply_4(v_toBind_2589_, lean_box(0), lean_box(0), v___x_2597_, v___f_2599_);
return v___x_2600_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___boxed(lean_object* v_inst_2601_, lean_object* v_inst_2602_, lean_object* v_inst_2603_, lean_object* v_inst_2604_, lean_object* v_inst_2605_, lean_object* v_constName_2606_, lean_object* v_onUnresolved_2607_){
_start:
{
uint8_t v_onUnresolved_boxed_2608_; lean_object* v_res_2609_; 
v_onUnresolved_boxed_2608_ = lean_unbox(v_onUnresolved_2607_);
v_res_2609_ = l_Lean_collectAxioms___redArg(v_inst_2601_, v_inst_2602_, v_inst_2603_, v_inst_2604_, v_inst_2605_, v_constName_2606_, v_onUnresolved_boxed_2608_);
return v_res_2609_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms(lean_object* v_m_2610_, lean_object* v_inst_2611_, lean_object* v_inst_2612_, lean_object* v_inst_2613_, lean_object* v_inst_2614_, lean_object* v_inst_2615_, lean_object* v_constName_2616_, uint8_t v_onUnresolved_2617_){
_start:
{
lean_object* v___x_2618_; 
v___x_2618_ = l_Lean_collectAxioms___redArg(v_inst_2611_, v_inst_2612_, v_inst_2613_, v_inst_2614_, v_inst_2615_, v_constName_2616_, v_onUnresolved_2617_);
return v___x_2618_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___boxed(lean_object* v_m_2619_, lean_object* v_inst_2620_, lean_object* v_inst_2621_, lean_object* v_inst_2622_, lean_object* v_inst_2623_, lean_object* v_inst_2624_, lean_object* v_constName_2625_, lean_object* v_onUnresolved_2626_){
_start:
{
uint8_t v_onUnresolved_boxed_2627_; lean_object* v_res_2628_; 
v_onUnresolved_boxed_2627_ = lean_unbox(v_onUnresolved_2626_);
v_res_2628_ = l_Lean_collectAxioms(v_m_2619_, v_inst_2620_, v_inst_2621_, v_inst_2622_, v_inst_2623_, v_inst_2624_, v_constName_2625_, v_onUnresolved_boxed_2627_);
return v_res_2628_;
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
