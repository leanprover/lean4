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
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Name_fromJson_x3f(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
extern lean_object* l_Lean_searchPathRef;
lean_object* lean_array_mk(lean_object*);
lean_object* l_Lean_determineLakePath();
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_instToJsonImport_toJson(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Json_mkObj(lean_object*);
lean_object* l_Lean_Json_compress(lean_object*);
lean_object* l_IO_Process_output(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* l_Lean_Json_parse(lean_object*);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_instBEqImport_beq(lean_object*, lean_object*);
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_NameSet_empty;
lean_object* l_Lean_Expr_getUsedConstants(lean_object*);
lean_object* lean_task_get_own(lean_object*);
lean_object* lean_environment_find(lean_object*, lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_getOriginalConstKind_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_instFromJsonImport_fromJson(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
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
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Json_getStr_x3f(lean_object*);
lean_object* l_Lean_Json_getObjValD(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_inServer;
lean_object* l_Lean_Option_get___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadExceptOfEIO___aux__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_foldl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_lt___boxed(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
extern lean_object* l_Lean_KVMap_instValueBool;
lean_object* lean_io_error_to_string(lean_object*);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_importModules(lean_object*, lean_object*, uint32_t, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*);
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
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static const lean_string_object l_Lean_collectAxioms___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "failed to collect the axioms of imported declarations: "};
static const lean_object* l_Lean_collectAxioms___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_collectAxioms___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__1(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_collectAxioms___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_lt___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_collectAxioms___redArg___lam__2___closed__0 = (const lean_object*)&l_Lean_collectAxioms___redArg___lam__2___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_collectAxioms___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_collectAxioms___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_collectAxioms___redArg___closed__0 = (const lean_object*)&l_Lean_collectAxioms___redArg___closed__0_value;
static const lean_closure_object l_Lean_collectAxioms___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_NameSet_insert, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_collectAxioms___redArg___closed__1 = (const lean_object*)&l_Lean_collectAxioms___redArg___closed__1_value;
static const lean_closure_object l_Lean_collectAxioms___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_collectAxioms___redArg___lam__1, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_collectAxioms___redArg___closed__2 = (const lean_object*)&l_Lean_collectAxioms___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_collectAxioms(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg___closed__0(void){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_7_ = l_Lean_NameSet_empty;
v___x_8_ = lean_box(1);
v___x_9_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_9_, 0, v___x_8_);
lean_ctor_set(v___x_9_, 1, v___x_7_);
lean_ctor_set(v___x_9_, 2, v___x_7_);
return v___x_9_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg(lean_object* v_env_10_, lean_object* v_x_11_, uint8_t v_localOnly_12_){
_start:
{
lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; lean_object* v_fst_16_; 
v___x_13_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_13_, 0, v_env_10_);
lean_ctor_set_uint8(v___x_13_, sizeof(void*)*1, v_localOnly_12_);
v___x_14_ = lean_obj_once(&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg___closed__0, &l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg___closed__0_once, _init_l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg___closed__0);
v___x_15_ = lean_apply_2(v_x_11_, v___x_13_, v___x_14_);
v_fst_16_ = lean_ctor_get(v___x_15_, 0);
lean_inc(v_fst_16_);
lean_dec_ref(v___x_15_);
return v_fst_16_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg___boxed(lean_object* v_env_17_, lean_object* v_x_18_, lean_object* v_localOnly_19_){
_start:
{
uint8_t v_localOnly_boxed_20_; lean_object* v_res_21_; 
v_localOnly_boxed_20_ = lean_unbox(v_localOnly_19_);
v_res_21_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg(v_env_17_, v_x_18_, v_localOnly_boxed_20_);
return v_res_21_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM(lean_object* v_00_u03b1_22_, lean_object* v_env_23_, lean_object* v_x_24_, uint8_t v_localOnly_25_){
_start:
{
lean_object* v___x_26_; 
v___x_26_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg(v_env_23_, v_x_24_, v_localOnly_25_);
return v___x_26_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___boxed(lean_object* v_00_u03b1_27_, lean_object* v_env_28_, lean_object* v_x_29_, lean_object* v_localOnly_30_){
_start:
{
uint8_t v_localOnly_boxed_31_; lean_object* v_res_32_; 
v_localOnly_boxed_31_ = lean_unbox(v_localOnly_30_);
v_res_32_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM(v_00_u03b1_27_, v_env_28_, v_x_29_, v_localOnly_boxed_31_);
return v_res_32_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray_spec__0(lean_object* v_as_33_, size_t v_i_34_, size_t v_stop_35_, lean_object* v_b_36_){
_start:
{
uint8_t v___x_37_; 
v___x_37_ = lean_usize_dec_eq(v_i_34_, v_stop_35_);
if (v___x_37_ == 0)
{
lean_object* v___x_38_; lean_object* v___x_39_; size_t v___x_40_; size_t v___x_41_; 
v___x_38_ = lean_array_uget_borrowed(v_as_33_, v_i_34_);
lean_inc(v___x_38_);
v___x_39_ = l_Lean_NameSet_insert(v_b_36_, v___x_38_);
v___x_40_ = ((size_t)1ULL);
v___x_41_ = lean_usize_add(v_i_34_, v___x_40_);
v_i_34_ = v___x_41_;
v_b_36_ = v___x_39_;
goto _start;
}
else
{
return v_b_36_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray_spec__0___boxed(lean_object* v_as_43_, lean_object* v_i_44_, lean_object* v_stop_45_, lean_object* v_b_46_){
_start:
{
size_t v_i_boxed_47_; size_t v_stop_boxed_48_; lean_object* v_res_49_; 
v_i_boxed_47_ = lean_unbox_usize(v_i_44_);
lean_dec(v_i_44_);
v_stop_boxed_48_ = lean_unbox_usize(v_stop_45_);
lean_dec(v_stop_45_);
v_res_49_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray_spec__0(v_as_43_, v_i_boxed_47_, v_stop_boxed_48_, v_b_46_);
lean_dec_ref(v_as_43_);
return v_res_49_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray(lean_object* v_s_50_, lean_object* v_axs_51_){
_start:
{
lean_object* v___x_52_; lean_object* v___x_53_; uint8_t v___x_54_; 
v___x_52_ = lean_unsigned_to_nat(0u);
v___x_53_ = lean_array_get_size(v_axs_51_);
v___x_54_ = lean_nat_dec_lt(v___x_52_, v___x_53_);
if (v___x_54_ == 0)
{
return v_s_50_;
}
else
{
size_t v___x_55_; size_t v___x_56_; lean_object* v___x_57_; 
v___x_55_ = ((size_t)0ULL);
v___x_56_ = lean_usize_of_nat(v___x_53_);
v___x_57_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray_spec__0(v_axs_51_, v___x_55_, v___x_56_, v_s_50_);
return v___x_57_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray___boxed(lean_object* v_s_58_, lean_object* v_axs_59_){
_start:
{
lean_object* v_res_60_; 
v_res_60_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray(v_s_58_, v_axs_59_);
lean_dec_ref(v_axs_59_);
return v_res_60_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1_spec__1(lean_object* v_init_61_, lean_object* v_x_62_){
_start:
{
if (lean_obj_tag(v_x_62_) == 0)
{
lean_object* v_k_63_; lean_object* v_l_64_; lean_object* v_r_65_; lean_object* v___x_66_; lean_object* v___x_67_; 
v_k_63_ = lean_ctor_get(v_x_62_, 1);
lean_inc(v_k_63_);
v_l_64_ = lean_ctor_get(v_x_62_, 3);
lean_inc(v_l_64_);
v_r_65_ = lean_ctor_get(v_x_62_, 4);
lean_inc(v_r_65_);
lean_dec_ref_known(v_x_62_, 5);
v___x_66_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1_spec__1(v_init_61_, v_l_64_);
v___x_67_ = lean_array_push(v___x_66_, v_k_63_);
v_init_61_ = v___x_67_;
v_x_62_ = v_r_65_;
goto _start;
}
else
{
return v_init_61_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2_spec__3___redArg(lean_object* v_hi_69_, lean_object* v_pivot_70_, lean_object* v_as_71_, lean_object* v_i_72_, lean_object* v_k_73_){
_start:
{
uint8_t v___x_74_; 
v___x_74_ = lean_nat_dec_lt(v_k_73_, v_hi_69_);
if (v___x_74_ == 0)
{
lean_object* v___x_75_; lean_object* v___x_76_; 
lean_dec(v_k_73_);
v___x_75_ = lean_array_fswap(v_as_71_, v_i_72_, v_hi_69_);
v___x_76_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_76_, 0, v_i_72_);
lean_ctor_set(v___x_76_, 1, v___x_75_);
return v___x_76_;
}
else
{
lean_object* v___x_77_; uint8_t v___x_78_; 
v___x_77_ = lean_array_fget_borrowed(v_as_71_, v_k_73_);
v___x_78_ = l_Lean_Name_lt(v___x_77_, v_pivot_70_);
if (v___x_78_ == 0)
{
lean_object* v___x_79_; lean_object* v___x_80_; 
v___x_79_ = lean_unsigned_to_nat(1u);
v___x_80_ = lean_nat_add(v_k_73_, v___x_79_);
lean_dec(v_k_73_);
v_k_73_ = v___x_80_;
goto _start;
}
else
{
lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; 
v___x_82_ = lean_array_fswap(v_as_71_, v_i_72_, v_k_73_);
v___x_83_ = lean_unsigned_to_nat(1u);
v___x_84_ = lean_nat_add(v_i_72_, v___x_83_);
lean_dec(v_i_72_);
v___x_85_ = lean_nat_add(v_k_73_, v___x_83_);
lean_dec(v_k_73_);
v_as_71_ = v___x_82_;
v_i_72_ = v___x_84_;
v_k_73_ = v___x_85_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2_spec__3___redArg___boxed(lean_object* v_hi_87_, lean_object* v_pivot_88_, lean_object* v_as_89_, lean_object* v_i_90_, lean_object* v_k_91_){
_start:
{
lean_object* v_res_92_; 
v_res_92_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2_spec__3___redArg(v_hi_87_, v_pivot_88_, v_as_89_, v_i_90_, v_k_91_);
lean_dec(v_pivot_88_);
lean_dec(v_hi_87_);
return v_res_92_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2___redArg(lean_object* v_n_93_, lean_object* v_as_94_, lean_object* v_lo_95_, lean_object* v_hi_96_){
_start:
{
lean_object* v___y_98_; uint8_t v___x_108_; 
v___x_108_ = lean_nat_dec_lt(v_lo_95_, v_hi_96_);
if (v___x_108_ == 0)
{
lean_dec(v_lo_95_);
return v_as_94_;
}
else
{
lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v_mid_111_; lean_object* v___y_113_; lean_object* v___y_119_; lean_object* v___x_124_; lean_object* v___x_125_; uint8_t v___x_126_; 
v___x_109_ = lean_nat_add(v_lo_95_, v_hi_96_);
v___x_110_ = lean_unsigned_to_nat(1u);
v_mid_111_ = lean_nat_shiftr(v___x_109_, v___x_110_);
lean_dec(v___x_109_);
v___x_124_ = lean_array_fget_borrowed(v_as_94_, v_mid_111_);
v___x_125_ = lean_array_fget_borrowed(v_as_94_, v_lo_95_);
v___x_126_ = l_Lean_Name_lt(v___x_124_, v___x_125_);
if (v___x_126_ == 0)
{
v___y_119_ = v_as_94_;
goto v___jp_118_;
}
else
{
lean_object* v___x_127_; 
v___x_127_ = lean_array_fswap(v_as_94_, v_lo_95_, v_mid_111_);
v___y_119_ = v___x_127_;
goto v___jp_118_;
}
v___jp_112_:
{
lean_object* v___x_114_; lean_object* v___x_115_; uint8_t v___x_116_; 
v___x_114_ = lean_array_fget_borrowed(v___y_113_, v_mid_111_);
v___x_115_ = lean_array_fget_borrowed(v___y_113_, v_hi_96_);
v___x_116_ = l_Lean_Name_lt(v___x_114_, v___x_115_);
if (v___x_116_ == 0)
{
lean_dec(v_mid_111_);
v___y_98_ = v___y_113_;
goto v___jp_97_;
}
else
{
lean_object* v___x_117_; 
v___x_117_ = lean_array_fswap(v___y_113_, v_mid_111_, v_hi_96_);
lean_dec(v_mid_111_);
v___y_98_ = v___x_117_;
goto v___jp_97_;
}
}
v___jp_118_:
{
lean_object* v___x_120_; lean_object* v___x_121_; uint8_t v___x_122_; 
v___x_120_ = lean_array_fget_borrowed(v___y_119_, v_hi_96_);
v___x_121_ = lean_array_fget_borrowed(v___y_119_, v_lo_95_);
v___x_122_ = l_Lean_Name_lt(v___x_120_, v___x_121_);
if (v___x_122_ == 0)
{
v___y_113_ = v___y_119_;
goto v___jp_112_;
}
else
{
lean_object* v___x_123_; 
v___x_123_ = lean_array_fswap(v___y_119_, v_lo_95_, v_hi_96_);
v___y_113_ = v___x_123_;
goto v___jp_112_;
}
}
}
v___jp_97_:
{
lean_object* v_pivot_99_; lean_object* v___x_100_; lean_object* v_fst_101_; lean_object* v_snd_102_; uint8_t v___x_103_; 
v_pivot_99_ = lean_array_fget(v___y_98_, v_hi_96_);
lean_inc_n(v_lo_95_, 2);
v___x_100_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2_spec__3___redArg(v_hi_96_, v_pivot_99_, v___y_98_, v_lo_95_, v_lo_95_);
lean_dec(v_pivot_99_);
v_fst_101_ = lean_ctor_get(v___x_100_, 0);
lean_inc(v_fst_101_);
v_snd_102_ = lean_ctor_get(v___x_100_, 1);
lean_inc(v_snd_102_);
lean_dec_ref(v___x_100_);
v___x_103_ = lean_nat_dec_le(v_hi_96_, v_fst_101_);
if (v___x_103_ == 0)
{
lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; 
v___x_104_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2___redArg(v_n_93_, v_snd_102_, v_lo_95_, v_fst_101_);
v___x_105_ = lean_unsigned_to_nat(1u);
v___x_106_ = lean_nat_add(v_fst_101_, v___x_105_);
lean_dec(v_fst_101_);
v_as_94_ = v___x_104_;
v_lo_95_ = v___x_106_;
goto _start;
}
else
{
lean_dec(v_fst_101_);
lean_dec(v_lo_95_);
return v_snd_102_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2___redArg___boxed(lean_object* v_n_128_, lean_object* v_as_129_, lean_object* v_lo_130_, lean_object* v_hi_131_){
_start:
{
lean_object* v_res_132_; 
v_res_132_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2___redArg(v_n_128_, v_as_129_, v_lo_130_, v_hi_131_);
lean_dec(v_hi_131_);
lean_dec(v_n_128_);
return v_res_132_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__0(lean_object* v_as_133_, size_t v_i_134_, size_t v_stop_135_, lean_object* v_b_136_, lean_object* v___y_137_, lean_object* v___y_138_){
_start:
{
uint8_t v___x_139_; 
v___x_139_ = lean_usize_dec_eq(v_i_134_, v_stop_135_);
if (v___x_139_ == 0)
{
lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v_fst_142_; lean_object* v_snd_143_; size_t v___x_144_; size_t v___x_145_; 
v___x_140_ = lean_array_uget_borrowed(v_as_133_, v_i_134_);
lean_inc(v___x_140_);
v___x_141_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect(v___x_140_, v___y_137_, v___y_138_);
v_fst_142_ = lean_ctor_get(v___x_141_, 0);
lean_inc(v_fst_142_);
v_snd_143_ = lean_ctor_get(v___x_141_, 1);
lean_inc(v_snd_143_);
lean_dec_ref(v___x_141_);
v___x_144_ = ((size_t)1ULL);
v___x_145_ = lean_usize_add(v_i_134_, v___x_144_);
v_i_134_ = v___x_145_;
v_b_136_ = v_fst_142_;
v___y_138_ = v_snd_143_;
goto _start;
}
else
{
lean_object* v___x_147_; 
v___x_147_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_147_, 0, v_b_136_);
lean_ctor_set(v___x_147_, 1, v___y_138_);
return v___x_147_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(lean_object* v_e_148_, lean_object* v___y_149_, lean_object* v___y_150_){
_start:
{
lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; uint8_t v___x_155_; 
v___x_151_ = l_Lean_Expr_getUsedConstants(v_e_148_);
v___x_152_ = lean_unsigned_to_nat(0u);
v___x_153_ = lean_array_get_size(v___x_151_);
v___x_154_ = lean_box(0);
v___x_155_ = lean_nat_dec_lt(v___x_152_, v___x_153_);
if (v___x_155_ == 0)
{
lean_object* v___x_156_; 
lean_dec_ref(v___x_151_);
v___x_156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_156_, 0, v___x_154_);
lean_ctor_set(v___x_156_, 1, v___y_150_);
return v___x_156_;
}
else
{
size_t v___x_157_; size_t v___x_158_; lean_object* v___x_159_; 
v___x_157_ = ((size_t)0ULL);
v___x_158_ = lean_usize_of_nat(v___x_153_);
v___x_159_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__0(v___x_151_, v___x_157_, v___x_158_, v___x_154_, v___y_149_, v___y_150_);
lean_dec_ref(v___x_151_);
return v___x_159_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect(lean_object* v_c_160_, lean_object* v_a_161_, lean_object* v_a_162_){
_start:
{
lean_object* v_env_163_; uint8_t v_localOnly_164_; lean_object* v_seen_165_; lean_object* v_axioms_166_; lean_object* v_unresolved_167_; lean_object* v___x_169_; uint8_t v_isShared_170_; uint8_t v_isSharedCheck_337_; 
v_env_163_ = lean_ctor_get(v_a_161_, 0);
v_localOnly_164_ = lean_ctor_get_uint8(v_a_161_, sizeof(void*)*1);
v_seen_165_ = lean_ctor_get(v_a_162_, 0);
v_axioms_166_ = lean_ctor_get(v_a_162_, 1);
v_unresolved_167_ = lean_ctor_get(v_a_162_, 2);
v_isSharedCheck_337_ = !lean_is_exclusive(v_a_162_);
if (v_isSharedCheck_337_ == 0)
{
v___x_169_ = v_a_162_;
v_isShared_170_ = v_isSharedCheck_337_;
goto v_resetjp_168_;
}
else
{
lean_inc(v_unresolved_167_);
lean_inc(v_axioms_166_);
lean_inc(v_seen_165_);
lean_dec(v_a_162_);
v___x_169_ = lean_box(0);
v_isShared_170_ = v_isSharedCheck_337_;
goto v_resetjp_168_;
}
v_resetjp_168_:
{
lean_object* v___y_172_; lean_object* v___y_173_; lean_object* v___y_174_; lean_object* v___y_185_; lean_object* v___y_186_; lean_object* v___y_187_; lean_object* v___y_188_; lean_object* v___y_189_; lean_object* v___y_190_; lean_object* v___y_193_; lean_object* v___y_194_; lean_object* v___y_195_; lean_object* v___y_196_; lean_object* v___y_197_; lean_object* v___y_198_; lean_object* v___y_201_; lean_object* v___y_202_; lean_object* v___y_203_; lean_object* v___y_204_; lean_object* v___y_205_; lean_object* v___y_206_; lean_object* v___y_214_; lean_object* v___y_215_; lean_object* v___y_216_; lean_object* v___y_217_; lean_object* v___y_218_; lean_object* v___y_221_; lean_object* v___y_222_; lean_object* v___y_223_; lean_object* v___y_224_; lean_object* v___y_225_; lean_object* v___y_226_; lean_object* v___y_227_; lean_object* v___y_228_; lean_object* v___y_231_; lean_object* v___y_232_; lean_object* v___y_233_; lean_object* v___y_234_; lean_object* v___y_235_; lean_object* v___y_236_; lean_object* v___y_237_; lean_object* v___y_238_; lean_object* v___y_241_; lean_object* v___y_242_; lean_object* v___y_243_; lean_object* v___y_244_; lean_object* v_seen_254_; lean_object* v_axioms_255_; lean_object* v_unresolved_256_; lean_object* v___y_260_; lean_object* v___x_264_; 
v___x_264_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_seen_165_, v_c_160_);
if (lean_obj_tag(v___x_264_) == 1)
{
lean_object* v_val_265_; lean_object* v_axioms_266_; lean_object* v_unresolved_267_; lean_object* v___x_269_; uint8_t v_isShared_270_; uint8_t v_isSharedCheck_278_; 
lean_del_object(v___x_169_);
lean_dec(v_c_160_);
v_val_265_ = lean_ctor_get(v___x_264_, 0);
lean_inc(v_val_265_);
lean_dec_ref_known(v___x_264_, 1);
v_axioms_266_ = lean_ctor_get(v_val_265_, 0);
v_unresolved_267_ = lean_ctor_get(v_val_265_, 1);
v_isSharedCheck_278_ = !lean_is_exclusive(v_val_265_);
if (v_isSharedCheck_278_ == 0)
{
v___x_269_ = v_val_265_;
v_isShared_270_ = v_isSharedCheck_278_;
goto v_resetjp_268_;
}
else
{
lean_inc(v_unresolved_267_);
lean_inc(v_axioms_266_);
lean_dec(v_val_265_);
v___x_269_ = lean_box(0);
v_isShared_270_ = v_isSharedCheck_278_;
goto v_resetjp_268_;
}
v_resetjp_268_:
{
lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_276_; 
v___x_271_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray(v_axioms_166_, v_axioms_266_);
lean_dec_ref(v_axioms_266_);
v___x_272_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray(v_unresolved_167_, v_unresolved_267_);
lean_dec_ref(v_unresolved_267_);
v___x_273_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_273_, 0, v_seen_165_);
lean_ctor_set(v___x_273_, 1, v___x_271_);
lean_ctor_set(v___x_273_, 2, v___x_272_);
v___x_274_ = lean_box(0);
if (v_isShared_270_ == 0)
{
lean_ctor_set(v___x_269_, 1, v___x_273_);
lean_ctor_set(v___x_269_, 0, v___x_274_);
v___x_276_ = v___x_269_;
goto v_reusejp_275_;
}
else
{
lean_object* v_reuseFailAlloc_277_; 
v_reuseFailAlloc_277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_277_, 0, v___x_274_);
lean_ctor_set(v_reuseFailAlloc_277_, 1, v___x_273_);
v___x_276_ = v_reuseFailAlloc_277_;
goto v_reusejp_275_;
}
v_reusejp_275_:
{
return v___x_276_;
}
}
}
else
{
lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v_checked_283_; lean_object* v___y_285_; lean_object* v___y_286_; lean_object* v___y_287_; lean_object* v___y_293_; lean_object* v___y_297_; lean_object* v___x_300_; lean_object* v___x_301_; 
lean_dec(v___x_264_);
v___x_279_ = ((lean_object*)(l_Lean_instInhabitedCollectedAxioms_default___closed__1));
lean_inc_n(v_c_160_, 2);
v___x_280_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_c_160_, v___x_279_, v_seen_165_);
v___x_281_ = l_Lean_NameSet_empty;
lean_inc(v___x_280_);
v___x_282_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_282_, 0, v___x_280_);
lean_ctor_set(v___x_282_, 1, v___x_281_);
lean_ctor_set(v___x_282_, 2, v___x_281_);
v_checked_283_ = lean_ctor_get(v_env_163_, 2);
lean_inc_ref(v_checked_283_);
v___x_300_ = lean_task_get_own(v_checked_283_);
v___x_301_ = lean_environment_find(v___x_300_, v_c_160_);
if (v_localOnly_164_ == 0)
{
goto v___jp_302_;
}
else
{
lean_object* v___x_335_; 
v___x_335_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_163_, v_c_160_);
if (lean_obj_tag(v___x_335_) == 0)
{
goto v___jp_302_;
}
else
{
lean_dec_ref_known(v___x_335_, 1);
if (lean_obj_tag(v___x_301_) == 1)
{
lean_object* v_val_336_; 
v_val_336_ = lean_ctor_get(v___x_301_, 0);
if (lean_obj_tag(v_val_336_) == 0)
{
goto v___jp_302_;
}
else
{
lean_dec_ref_known(v___x_301_, 1);
lean_dec_ref_known(v___x_282_, 3);
v_seen_254_ = v___x_280_;
v_axioms_255_ = v___x_281_;
v_unresolved_256_ = v___x_281_;
goto v___jp_253_;
}
}
else
{
lean_dec(v___x_301_);
lean_dec_ref_known(v___x_282_, 3);
v_seen_254_ = v___x_280_;
v_axioms_255_ = v___x_281_;
v_unresolved_256_ = v___x_281_;
goto v___jp_253_;
}
}
}
v___jp_284_:
{
lean_object* v_toConstantVal_288_; lean_object* v_type_289_; lean_object* v___x_290_; lean_object* v_snd_291_; 
v_toConstantVal_288_ = lean_ctor_get(v___y_285_, 0);
lean_inc_ref(v_toConstantVal_288_);
lean_dec_ref(v___y_285_);
v_type_289_ = lean_ctor_get(v_toConstantVal_288_, 2);
lean_inc_ref(v_type_289_);
lean_dec_ref(v_toConstantVal_288_);
v___x_290_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(v_type_289_, v___y_286_, v___y_287_);
v_snd_291_ = lean_ctor_get(v___x_290_, 1);
lean_inc(v_snd_291_);
lean_dec_ref(v___x_290_);
v___y_260_ = v_snd_291_;
goto v___jp_259_;
}
v___jp_292_:
{
lean_object* v___x_294_; lean_object* v___x_295_; 
lean_inc(v_c_160_);
v___x_294_ = l_Lean_NameSet_insert(v___x_281_, v_c_160_);
v___x_295_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_295_, 0, v___x_280_);
lean_ctor_set(v___x_295_, 1, v___x_281_);
lean_ctor_set(v___x_295_, 2, v___x_294_);
v___y_285_ = v___y_293_;
v___y_286_ = v_a_161_;
v___y_287_ = v___x_295_;
goto v___jp_284_;
}
v___jp_296_:
{
lean_object* v___x_298_; lean_object* v___x_299_; 
lean_inc(v_c_160_);
v___x_298_ = l_Lean_NameSet_insert(v___x_281_, v_c_160_);
v___x_299_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_299_, 0, v___x_280_);
lean_ctor_set(v___x_299_, 1, v___x_298_);
lean_ctor_set(v___x_299_, 2, v___x_281_);
v___y_285_ = v___y_297_;
v___y_286_ = v_a_161_;
v___y_287_ = v___x_299_;
goto v___jp_284_;
}
v___jp_302_:
{
if (lean_obj_tag(v___x_301_) == 0)
{
lean_dec_ref_known(v___x_282_, 3);
v_seen_254_ = v___x_280_;
v_axioms_255_ = v___x_281_;
v_unresolved_256_ = v___x_281_;
goto v___jp_253_;
}
else
{
lean_object* v_val_303_; 
v_val_303_ = lean_ctor_get(v___x_301_, 0);
lean_inc(v_val_303_);
lean_dec_ref_known(v___x_301_, 1);
switch(lean_obj_tag(v_val_303_))
{
case 0:
{
lean_object* v_val_304_; lean_object* v___x_305_; 
lean_dec_ref_known(v___x_282_, 3);
v_val_304_ = lean_ctor_get(v_val_303_, 0);
lean_inc_ref(v_val_304_);
lean_dec_ref_known(v_val_303_, 1);
v___x_305_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_163_, v_c_160_);
if (lean_obj_tag(v___x_305_) == 0)
{
v___y_297_ = v_val_304_;
goto v___jp_296_;
}
else
{
lean_object* v___x_306_; 
lean_dec_ref_known(v___x_305_, 1);
lean_inc(v_c_160_);
lean_inc_ref(v_env_163_);
v___x_306_ = l_Lean_getOriginalConstKind_x3f(v_env_163_, v_c_160_);
if (lean_obj_tag(v___x_306_) == 1)
{
lean_object* v_val_307_; uint8_t v___x_308_; 
v_val_307_ = lean_ctor_get(v___x_306_, 0);
lean_inc(v_val_307_);
lean_dec_ref_known(v___x_306_, 1);
v___x_308_ = lean_unbox(v_val_307_);
lean_dec(v_val_307_);
if (v___x_308_ == 2)
{
v___y_297_ = v_val_304_;
goto v___jp_296_;
}
else
{
v___y_293_ = v_val_304_;
goto v___jp_292_;
}
}
else
{
lean_dec(v___x_306_);
v___y_293_ = v_val_304_;
goto v___jp_292_;
}
}
}
case 4:
{
lean_dec_ref_known(v_val_303_, 1);
lean_dec_ref_known(v___x_282_, 3);
v_seen_254_ = v___x_280_;
v_axioms_255_ = v___x_281_;
v_unresolved_256_ = v___x_281_;
goto v___jp_253_;
}
case 5:
{
lean_object* v_val_309_; lean_object* v_toConstantVal_310_; lean_object* v_ctors_311_; lean_object* v_type_312_; lean_object* v___x_313_; lean_object* v_snd_314_; lean_object* v___x_315_; lean_object* v_snd_316_; 
lean_dec(v___x_280_);
v_val_309_ = lean_ctor_get(v_val_303_, 0);
lean_inc_ref(v_val_309_);
lean_dec_ref_known(v_val_303_, 1);
v_toConstantVal_310_ = lean_ctor_get(v_val_309_, 0);
lean_inc_ref(v_toConstantVal_310_);
v_ctors_311_ = lean_ctor_get(v_val_309_, 4);
lean_inc(v_ctors_311_);
lean_dec_ref(v_val_309_);
v_type_312_ = lean_ctor_get(v_toConstantVal_310_, 2);
lean_inc_ref(v_type_312_);
lean_dec_ref(v_toConstantVal_310_);
v___x_313_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(v_type_312_, v_a_161_, v___x_282_);
v_snd_314_ = lean_ctor_get(v___x_313_, 1);
lean_inc(v_snd_314_);
lean_dec_ref(v___x_313_);
v___x_315_ = l_List_forM___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__3(v_ctors_311_, v_a_161_, v_snd_314_);
v_snd_316_ = lean_ctor_get(v___x_315_, 1);
lean_inc(v_snd_316_);
lean_dec_ref(v___x_315_);
v___y_260_ = v_snd_316_;
goto v___jp_259_;
}
case 6:
{
lean_object* v_val_317_; lean_object* v_toConstantVal_318_; lean_object* v_type_319_; lean_object* v___x_320_; lean_object* v_snd_321_; 
lean_dec(v___x_280_);
v_val_317_ = lean_ctor_get(v_val_303_, 0);
lean_inc_ref(v_val_317_);
lean_dec_ref_known(v_val_303_, 1);
v_toConstantVal_318_ = lean_ctor_get(v_val_317_, 0);
lean_inc_ref(v_toConstantVal_318_);
lean_dec_ref(v_val_317_);
v_type_319_ = lean_ctor_get(v_toConstantVal_318_, 2);
lean_inc_ref(v_type_319_);
lean_dec_ref(v_toConstantVal_318_);
v___x_320_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(v_type_319_, v_a_161_, v___x_282_);
v_snd_321_ = lean_ctor_get(v___x_320_, 1);
lean_inc(v_snd_321_);
lean_dec_ref(v___x_320_);
v___y_260_ = v_snd_321_;
goto v___jp_259_;
}
case 7:
{
lean_object* v_val_322_; lean_object* v_toConstantVal_323_; lean_object* v_type_324_; lean_object* v___x_325_; lean_object* v_snd_326_; 
lean_dec(v___x_280_);
v_val_322_ = lean_ctor_get(v_val_303_, 0);
lean_inc_ref(v_val_322_);
lean_dec_ref_known(v_val_303_, 1);
v_toConstantVal_323_ = lean_ctor_get(v_val_322_, 0);
lean_inc_ref(v_toConstantVal_323_);
lean_dec_ref(v_val_322_);
v_type_324_ = lean_ctor_get(v_toConstantVal_323_, 2);
lean_inc_ref(v_type_324_);
lean_dec_ref(v_toConstantVal_323_);
v___x_325_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(v_type_324_, v_a_161_, v___x_282_);
v_snd_326_ = lean_ctor_get(v___x_325_, 1);
lean_inc(v_snd_326_);
lean_dec_ref(v___x_325_);
v___y_260_ = v_snd_326_;
goto v___jp_259_;
}
default: 
{
lean_object* v_val_327_; lean_object* v_toConstantVal_328_; lean_object* v_value_329_; lean_object* v_type_330_; lean_object* v___x_331_; lean_object* v_snd_332_; lean_object* v___x_333_; lean_object* v_snd_334_; 
lean_dec(v___x_280_);
v_val_327_ = lean_ctor_get(v_val_303_, 0);
lean_inc_ref(v_val_327_);
lean_dec(v_val_303_);
v_toConstantVal_328_ = lean_ctor_get(v_val_327_, 0);
lean_inc_ref(v_toConstantVal_328_);
v_value_329_ = lean_ctor_get(v_val_327_, 1);
lean_inc_ref(v_value_329_);
lean_dec_ref(v_val_327_);
v_type_330_ = lean_ctor_get(v_toConstantVal_328_, 2);
lean_inc_ref(v_type_330_);
lean_dec_ref(v_toConstantVal_328_);
v___x_331_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(v_type_330_, v_a_161_, v___x_282_);
v_snd_332_ = lean_ctor_get(v___x_331_, 1);
lean_inc(v_snd_332_);
lean_dec_ref(v___x_331_);
v___x_333_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(v_value_329_, v_a_161_, v_snd_332_);
v_snd_334_ = lean_ctor_get(v___x_333_, 1);
lean_inc(v_snd_334_);
lean_dec_ref(v___x_333_);
v___y_260_ = v_snd_334_;
goto v___jp_259_;
}
}
}
}
}
v___jp_171_:
{
lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_181_; 
lean_inc_ref(v___y_174_);
lean_inc_ref(v___y_172_);
v___x_175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_175_, 0, v___y_172_);
lean_ctor_set(v___x_175_, 1, v___y_174_);
v___x_176_ = lean_box(0);
v___x_177_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_c_160_, v___x_175_, v___y_173_);
v___x_178_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray(v_axioms_166_, v___y_172_);
lean_dec_ref(v___y_172_);
v___x_179_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_insertArray(v_unresolved_167_, v___y_174_);
lean_dec_ref(v___y_174_);
if (v_isShared_170_ == 0)
{
lean_ctor_set(v___x_169_, 2, v___x_179_);
lean_ctor_set(v___x_169_, 1, v___x_178_);
lean_ctor_set(v___x_169_, 0, v___x_177_);
v___x_181_ = v___x_169_;
goto v_reusejp_180_;
}
else
{
lean_object* v_reuseFailAlloc_183_; 
v_reuseFailAlloc_183_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_183_, 0, v___x_177_);
lean_ctor_set(v_reuseFailAlloc_183_, 1, v___x_178_);
lean_ctor_set(v_reuseFailAlloc_183_, 2, v___x_179_);
v___x_181_ = v_reuseFailAlloc_183_;
goto v_reusejp_180_;
}
v_reusejp_180_:
{
lean_object* v___x_182_; 
v___x_182_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_182_, 0, v___x_176_);
lean_ctor_set(v___x_182_, 1, v___x_181_);
return v___x_182_;
}
}
v___jp_184_:
{
lean_object* v___x_191_; 
v___x_191_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2___redArg(v___y_189_, v___y_188_, v___y_185_, v___y_190_);
lean_dec(v___y_190_);
lean_dec(v___y_189_);
v___y_172_ = v___y_186_;
v___y_173_ = v___y_187_;
v___y_174_ = v___x_191_;
goto v___jp_171_;
}
v___jp_192_:
{
uint8_t v___x_199_; 
v___x_199_ = lean_nat_dec_le(v___y_198_, v___y_193_);
if (v___x_199_ == 0)
{
lean_dec(v___y_193_);
lean_inc(v___y_198_);
v___y_185_ = v___y_198_;
v___y_186_ = v___y_194_;
v___y_187_ = v___y_195_;
v___y_188_ = v___y_197_;
v___y_189_ = v___y_196_;
v___y_190_ = v___y_198_;
goto v___jp_184_;
}
else
{
v___y_185_ = v___y_198_;
v___y_186_ = v___y_194_;
v___y_187_ = v___y_195_;
v___y_188_ = v___y_197_;
v___y_189_ = v___y_196_;
v___y_190_ = v___y_193_;
goto v___jp_184_;
}
}
v___jp_200_:
{
lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; uint8_t v___x_210_; 
v___x_207_ = lean_mk_empty_array_with_capacity(v___y_206_);
lean_dec(v___y_206_);
v___x_208_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1_spec__1(v___x_207_, v___y_205_);
v___x_209_ = lean_array_get_size(v___x_208_);
v___x_210_ = lean_nat_dec_eq(v___x_209_, v___y_204_);
if (v___x_210_ == 0)
{
lean_object* v___x_211_; uint8_t v___x_212_; 
v___x_211_ = lean_nat_sub(v___x_209_, v___y_203_);
v___x_212_ = lean_nat_dec_le(v___y_204_, v___x_211_);
if (v___x_212_ == 0)
{
lean_dec(v___y_204_);
lean_inc(v___x_211_);
v___y_193_ = v___x_211_;
v___y_194_ = v___y_201_;
v___y_195_ = v___y_202_;
v___y_196_ = v___x_209_;
v___y_197_ = v___x_208_;
v___y_198_ = v___x_211_;
goto v___jp_192_;
}
else
{
v___y_193_ = v___x_211_;
v___y_194_ = v___y_201_;
v___y_195_ = v___y_202_;
v___y_196_ = v___x_209_;
v___y_197_ = v___x_208_;
v___y_198_ = v___y_204_;
goto v___jp_192_;
}
}
else
{
lean_dec(v___y_204_);
v___y_172_ = v___y_201_;
v___y_173_ = v___y_202_;
v___y_174_ = v___x_208_;
goto v___jp_171_;
}
}
v___jp_213_:
{
if (lean_obj_tag(v___y_215_) == 0)
{
lean_object* v_size_219_; 
v_size_219_ = lean_ctor_get(v___y_215_, 0);
lean_inc(v_size_219_);
v___y_201_ = v___y_218_;
v___y_202_ = v___y_214_;
v___y_203_ = v___y_217_;
v___y_204_ = v___y_216_;
v___y_205_ = v___y_215_;
v___y_206_ = v_size_219_;
goto v___jp_200_;
}
else
{
lean_inc(v___y_216_);
v___y_201_ = v___y_218_;
v___y_202_ = v___y_214_;
v___y_203_ = v___y_217_;
v___y_204_ = v___y_216_;
v___y_205_ = v___y_215_;
v___y_206_ = v___y_216_;
goto v___jp_200_;
}
}
v___jp_220_:
{
lean_object* v___x_229_; 
v___x_229_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2___redArg(v___y_223_, v___y_227_, v___y_221_, v___y_228_);
lean_dec(v___y_228_);
lean_dec(v___y_223_);
v___y_214_ = v___y_222_;
v___y_215_ = v___y_226_;
v___y_216_ = v___y_225_;
v___y_217_ = v___y_224_;
v___y_218_ = v___x_229_;
goto v___jp_213_;
}
v___jp_230_:
{
uint8_t v___x_239_; 
v___x_239_ = lean_nat_dec_le(v___y_238_, v___y_231_);
if (v___x_239_ == 0)
{
lean_dec(v___y_231_);
lean_inc(v___y_238_);
v___y_221_ = v___y_238_;
v___y_222_ = v___y_233_;
v___y_223_ = v___y_232_;
v___y_224_ = v___y_236_;
v___y_225_ = v___y_235_;
v___y_226_ = v___y_234_;
v___y_227_ = v___y_237_;
v___y_228_ = v___y_238_;
goto v___jp_220_;
}
else
{
v___y_221_ = v___y_238_;
v___y_222_ = v___y_233_;
v___y_223_ = v___y_232_;
v___y_224_ = v___y_236_;
v___y_225_ = v___y_235_;
v___y_226_ = v___y_234_;
v___y_227_ = v___y_237_;
v___y_228_ = v___y_231_;
goto v___jp_220_;
}
}
v___jp_240_:
{
lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; uint8_t v___x_250_; 
v___x_245_ = lean_mk_empty_array_with_capacity(v___y_244_);
lean_dec(v___y_244_);
v___x_246_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1_spec__1(v___x_245_, v___y_242_);
v___x_247_ = lean_unsigned_to_nat(0u);
v___x_248_ = lean_unsigned_to_nat(1u);
v___x_249_ = lean_array_get_size(v___x_246_);
v___x_250_ = lean_nat_dec_eq(v___x_249_, v___x_247_);
if (v___x_250_ == 0)
{
lean_object* v___x_251_; uint8_t v___x_252_; 
v___x_251_ = lean_nat_sub(v___x_249_, v___x_248_);
v___x_252_ = lean_nat_dec_le(v___x_247_, v___x_251_);
if (v___x_252_ == 0)
{
lean_inc(v___x_251_);
v___y_231_ = v___x_251_;
v___y_232_ = v___x_249_;
v___y_233_ = v___y_241_;
v___y_234_ = v___y_243_;
v___y_235_ = v___x_247_;
v___y_236_ = v___x_248_;
v___y_237_ = v___x_246_;
v___y_238_ = v___x_251_;
goto v___jp_230_;
}
else
{
v___y_231_ = v___x_251_;
v___y_232_ = v___x_249_;
v___y_233_ = v___y_241_;
v___y_234_ = v___y_243_;
v___y_235_ = v___x_247_;
v___y_236_ = v___x_248_;
v___y_237_ = v___x_246_;
v___y_238_ = v___x_247_;
goto v___jp_230_;
}
}
else
{
v___y_214_ = v___y_241_;
v___y_215_ = v___y_243_;
v___y_216_ = v___x_247_;
v___y_217_ = v___x_248_;
v___y_218_ = v___x_246_;
goto v___jp_213_;
}
}
v___jp_253_:
{
if (lean_obj_tag(v_axioms_255_) == 0)
{
lean_object* v_size_257_; 
v_size_257_ = lean_ctor_get(v_axioms_255_, 0);
lean_inc(v_size_257_);
v___y_241_ = v_seen_254_;
v___y_242_ = v_axioms_255_;
v___y_243_ = v_unresolved_256_;
v___y_244_ = v_size_257_;
goto v___jp_240_;
}
else
{
lean_object* v___x_258_; 
v___x_258_ = lean_unsigned_to_nat(0u);
v___y_241_ = v_seen_254_;
v___y_242_ = v_axioms_255_;
v___y_243_ = v_unresolved_256_;
v___y_244_ = v___x_258_;
goto v___jp_240_;
}
}
v___jp_259_:
{
lean_object* v_seen_261_; lean_object* v_axioms_262_; lean_object* v_unresolved_263_; 
v_seen_261_ = lean_ctor_get(v___y_260_, 0);
lean_inc(v_seen_261_);
v_axioms_262_ = lean_ctor_get(v___y_260_, 1);
lean_inc(v_axioms_262_);
v_unresolved_263_ = lean_ctor_get(v___y_260_, 2);
lean_inc(v_unresolved_263_);
lean_dec_ref(v___y_260_);
v_seen_254_ = v_seen_261_;
v_axioms_255_ = v_axioms_262_;
v_unresolved_256_ = v_unresolved_263_;
goto v___jp_253_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__3(lean_object* v_as_338_, lean_object* v___y_339_, lean_object* v___y_340_){
_start:
{
if (lean_obj_tag(v_as_338_) == 0)
{
lean_object* v___x_341_; lean_object* v___x_342_; 
v___x_341_ = lean_box(0);
v___x_342_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_342_, 0, v___x_341_);
lean_ctor_set(v___x_342_, 1, v___y_340_);
return v___x_342_;
}
else
{
lean_object* v_head_343_; lean_object* v_tail_344_; lean_object* v___x_345_; lean_object* v_snd_346_; 
v_head_343_ = lean_ctor_get(v_as_338_, 0);
lean_inc(v_head_343_);
v_tail_344_ = lean_ctor_get(v_as_338_, 1);
lean_inc(v_tail_344_);
lean_dec_ref_known(v_as_338_, 2);
v___x_345_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect(v_head_343_, v___y_339_, v___y_340_);
v_snd_346_ = lean_ctor_get(v___x_345_, 1);
lean_inc(v_snd_346_);
lean_dec_ref(v___x_345_);
v_as_338_ = v_tail_344_;
v___y_340_ = v_snd_346_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__3___boxed(lean_object* v_as_348_, lean_object* v___y_349_, lean_object* v___y_350_){
_start:
{
lean_object* v_res_351_; 
v_res_351_ = l_List_forM___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__3(v_as_348_, v___y_349_, v___y_350_);
lean_dec_ref(v___y_349_);
return v_res_351_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__0___boxed(lean_object* v_as_352_, lean_object* v_i_353_, lean_object* v_stop_354_, lean_object* v_b_355_, lean_object* v___y_356_, lean_object* v___y_357_){
_start:
{
size_t v_i_boxed_358_; size_t v_stop_boxed_359_; lean_object* v_res_360_; 
v_i_boxed_358_ = lean_unbox_usize(v_i_353_);
lean_dec(v_i_353_);
v_stop_boxed_359_ = lean_unbox_usize(v_stop_354_);
lean_dec(v_stop_354_);
v_res_360_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__0(v_as_352_, v_i_boxed_358_, v_stop_boxed_359_, v_b_355_, v___y_356_, v___y_357_);
lean_dec_ref(v___y_356_);
lean_dec_ref(v_as_352_);
return v_res_360_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0___boxed(lean_object* v_e_361_, lean_object* v___y_362_, lean_object* v___y_363_){
_start:
{
lean_object* v_res_364_; 
v_res_364_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___lam__0(v_e_361_, v___y_362_, v___y_363_);
lean_dec_ref(v___y_362_);
return v_res_364_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect___boxed(lean_object* v_c_365_, lean_object* v_a_366_, lean_object* v_a_367_){
_start:
{
lean_object* v_res_368_; 
v_res_368_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect(v_c_365_, v_a_366_, v_a_367_);
lean_dec_ref(v_a_366_);
return v_res_368_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1(lean_object* v_init_369_, lean_object* v_t_370_){
_start:
{
lean_object* v___x_371_; 
v___x_371_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__1_spec__1(v_init_369_, v_t_370_);
return v___x_371_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2(lean_object* v_n_372_, lean_object* v_as_373_, lean_object* v_lo_374_, lean_object* v_hi_375_, lean_object* v_w_376_, lean_object* v_hlo_377_, lean_object* v_hhi_378_){
_start:
{
lean_object* v___x_379_; 
v___x_379_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2___redArg(v_n_372_, v_as_373_, v_lo_374_, v_hi_375_);
return v___x_379_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2___boxed(lean_object* v_n_380_, lean_object* v_as_381_, lean_object* v_lo_382_, lean_object* v_hi_383_, lean_object* v_w_384_, lean_object* v_hlo_385_, lean_object* v_hhi_386_){
_start:
{
lean_object* v_res_387_; 
v_res_387_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2(v_n_380_, v_as_381_, v_lo_382_, v_hi_383_, v_w_384_, v_hlo_385_, v_hhi_386_);
lean_dec(v_hi_383_);
lean_dec(v_n_380_);
return v_res_387_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2_spec__3(lean_object* v_n_388_, lean_object* v_lo_389_, lean_object* v_hi_390_, lean_object* v_hhi_391_, lean_object* v_pivot_392_, lean_object* v_as_393_, lean_object* v_i_394_, lean_object* v_k_395_, lean_object* v_ilo_396_, lean_object* v_ik_397_, lean_object* v_w_398_){
_start:
{
lean_object* v___x_399_; 
v___x_399_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2_spec__3___redArg(v_hi_390_, v_pivot_392_, v_as_393_, v_i_394_, v_k_395_);
return v___x_399_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2_spec__3___boxed(lean_object* v_n_400_, lean_object* v_lo_401_, lean_object* v_hi_402_, lean_object* v_hhi_403_, lean_object* v_pivot_404_, lean_object* v_as_405_, lean_object* v_i_406_, lean_object* v_k_407_, lean_object* v_ilo_408_, lean_object* v_ik_409_, lean_object* v_w_410_){
_start:
{
lean_object* v_res_411_; 
v_res_411_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect_spec__2_spec__3(v_n_400_, v_lo_401_, v_hi_402_, v_hhi_403_, v_pivot_404_, v_as_405_, v_i_406_, v_k_407_, v_ilo_408_, v_ik_409_, v_w_410_);
lean_dec(v_pivot_404_);
lean_dec(v_hi_402_);
lean_dec(v_lo_401_);
lean_dec(v_n_400_);
return v_res_411_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0(lean_object* v_msg_419_, lean_object* v___y_420_, lean_object* v___y_421_){
_start:
{
lean_object* v___f_422_; lean_object* v___f_423_; lean_object* v___f_424_; lean_object* v___f_425_; lean_object* v___f_426_; lean_object* v___f_427_; lean_object* v___f_428_; lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___f_432_; lean_object* v___f_433_; lean_object* v___f_434_; lean_object* v___f_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___f_444_; lean_object* v___x_981__overap_445_; lean_object* v___x_446_; 
v___f_422_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__0));
v___f_423_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__1));
v___f_424_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__2));
v___f_425_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__3));
v___f_426_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__4));
v___f_427_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__5));
v___f_428_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__6));
v___x_429_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_429_, 0, v___f_422_);
lean_ctor_set(v___x_429_, 1, v___f_423_);
v___x_430_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_430_, 0, v___x_429_);
lean_ctor_set(v___x_430_, 1, v___f_424_);
lean_ctor_set(v___x_430_, 2, v___f_425_);
lean_ctor_set(v___x_430_, 3, v___f_426_);
lean_ctor_set(v___x_430_, 4, v___f_427_);
v___x_431_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_431_, 0, v___x_430_);
lean_ctor_set(v___x_431_, 1, v___f_428_);
lean_inc_ref_n(v___x_431_, 6);
v___f_432_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_432_, 0, v___x_431_);
v___f_433_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_433_, 0, v___x_431_);
v___f_434_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_434_, 0, v___x_431_);
v___f_435_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_435_, 0, v___x_431_);
v___x_436_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_436_, 0, lean_box(0));
lean_closure_set(v___x_436_, 1, lean_box(0));
lean_closure_set(v___x_436_, 2, v___x_431_);
v___x_437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_437_, 0, v___x_436_);
lean_ctor_set(v___x_437_, 1, v___f_432_);
v___x_438_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_438_, 0, lean_box(0));
lean_closure_set(v___x_438_, 1, lean_box(0));
lean_closure_set(v___x_438_, 2, v___x_431_);
v___x_439_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_439_, 0, v___x_437_);
lean_ctor_set(v___x_439_, 1, v___x_438_);
lean_ctor_set(v___x_439_, 2, v___f_433_);
lean_ctor_set(v___x_439_, 3, v___f_434_);
lean_ctor_set(v___x_439_, 4, v___f_435_);
v___x_440_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_440_, 0, lean_box(0));
lean_closure_set(v___x_440_, 1, lean_box(0));
lean_closure_set(v___x_440_, 2, v___x_431_);
v___x_441_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_441_, 0, v___x_439_);
lean_ctor_set(v___x_441_, 1, v___x_440_);
v___x_442_ = ((lean_object*)(l_Lean_instInhabitedCollectedAxioms_default));
v___x_443_ = l_instInhabitedOfMonad___redArg(v___x_441_, v___x_442_);
v___f_444_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_444_, 0, v___x_443_);
v___x_981__overap_445_ = lean_panic_fn_borrowed(v___f_444_, v_msg_419_);
lean_dec_ref(v___f_444_);
lean_inc_ref(v___y_420_);
v___x_446_ = lean_apply_2(v___x_981__overap_445_, v___y_420_, v___y_421_);
return v___x_446_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___boxed(lean_object* v_msg_447_, lean_object* v___y_448_, lean_object* v___y_449_){
_start:
{
lean_object* v_res_450_; 
v_res_450_ = l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0(v_msg_447_, v___y_448_, v___y_449_);
lean_dec_ref(v___y_448_);
return v_res_450_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet(lean_object* v_c_455_, lean_object* v_a_456_, lean_object* v_a_457_){
_start:
{
lean_object* v___x_458_; lean_object* v_snd_459_; lean_object* v___x_461_; uint8_t v_isShared_462_; uint8_t v_isSharedCheck_481_; 
lean_inc(v_c_455_);
v___x_458_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collect(v_c_455_, v_a_456_, v_a_457_);
v_snd_459_ = lean_ctor_get(v___x_458_, 1);
v_isSharedCheck_481_ = !lean_is_exclusive(v___x_458_);
if (v_isSharedCheck_481_ == 0)
{
lean_object* v_unused_482_; 
v_unused_482_ = lean_ctor_get(v___x_458_, 0);
lean_dec(v_unused_482_);
v___x_461_ = v___x_458_;
v_isShared_462_ = v_isSharedCheck_481_;
goto v_resetjp_460_;
}
else
{
lean_inc(v_snd_459_);
lean_dec(v___x_458_);
v___x_461_ = lean_box(0);
v_isShared_462_ = v_isSharedCheck_481_;
goto v_resetjp_460_;
}
v_resetjp_460_:
{
lean_object* v_seen_463_; lean_object* v___x_464_; 
v_seen_463_ = lean_ctor_get(v_snd_459_, 0);
v___x_464_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_seen_463_, v_c_455_);
if (lean_obj_tag(v___x_464_) == 1)
{
lean_object* v_val_465_; lean_object* v___x_467_; 
lean_dec(v_c_455_);
v_val_465_ = lean_ctor_get(v___x_464_, 0);
lean_inc(v_val_465_);
lean_dec_ref_known(v___x_464_, 1);
if (v_isShared_462_ == 0)
{
lean_ctor_set(v___x_461_, 0, v_val_465_);
v___x_467_ = v___x_461_;
goto v_reusejp_466_;
}
else
{
lean_object* v_reuseFailAlloc_468_; 
v_reuseFailAlloc_468_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_468_, 0, v_val_465_);
lean_ctor_set(v_reuseFailAlloc_468_, 1, v_snd_459_);
v___x_467_ = v_reuseFailAlloc_468_;
goto v_reusejp_466_;
}
v_reusejp_466_:
{
return v___x_467_;
}
}
else
{
lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; uint8_t v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; 
lean_dec(v___x_464_);
lean_del_object(v___x_461_);
v___x_469_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___closed__0));
v___x_470_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___closed__1));
v___x_471_ = lean_unsigned_to_nat(114u);
v___x_472_ = lean_unsigned_to_nat(39u);
v___x_473_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___closed__2));
v___x_474_ = 1;
v___x_475_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_c_455_, v___x_474_);
v___x_476_ = lean_string_append(v___x_473_, v___x_475_);
lean_dec_ref(v___x_475_);
v___x_477_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___closed__3));
v___x_478_ = lean_string_append(v___x_476_, v___x_477_);
v___x_479_ = l_mkPanicMessageWithDecl(v___x_469_, v___x_470_, v___x_471_, v___x_472_, v___x_478_);
lean_dec_ref(v___x_478_);
v___x_480_ = l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0(v___x_479_, v_a_456_, v_snd_459_);
return v___x_480_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___boxed(lean_object* v_c_483_, lean_object* v_a_484_, lean_object* v_a_485_){
_start:
{
lean_object* v_res_486_; 
v_res_486_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet(v_c_483_, v_a_484_, v_a_485_);
lean_dec_ref(v_a_484_);
return v_res_486_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore___redArg___lam__0(lean_object* v_constName_487_, uint8_t v_localOnly_488_, lean_object* v_toPure_489_, lean_object* v_____do__lift_490_){
_start:
{
uint8_t v___x_491_; lean_object* v_env_492_; lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; 
v___x_491_ = 0;
v_env_492_ = l_Lean_Environment_setExporting(v_____do__lift_490_, v___x_491_);
v___x_493_ = lean_alloc_closure((void*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___boxed), 3, 1);
lean_closure_set(v___x_493_, 0, v_constName_487_);
v___x_494_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg(v_env_492_, v___x_493_, v_localOnly_488_);
v___x_495_ = lean_apply_2(v_toPure_489_, lean_box(0), v___x_494_);
return v___x_495_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore___redArg___lam__0___boxed(lean_object* v_constName_496_, lean_object* v_localOnly_497_, lean_object* v_toPure_498_, lean_object* v_____do__lift_499_){
_start:
{
uint8_t v_localOnly_boxed_500_; lean_object* v_res_501_; 
v_localOnly_boxed_500_ = lean_unbox(v_localOnly_497_);
v_res_501_ = l_Lean_collectAxiomsCore___redArg___lam__0(v_constName_496_, v_localOnly_boxed_500_, v_toPure_498_, v_____do__lift_499_);
return v_res_501_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore___redArg(lean_object* v_inst_502_, lean_object* v_inst_503_, lean_object* v_constName_504_, uint8_t v_localOnly_505_){
_start:
{
lean_object* v_toApplicative_506_; lean_object* v_toBind_507_; lean_object* v_getEnv_508_; lean_object* v_toPure_509_; lean_object* v___x_510_; lean_object* v___f_511_; lean_object* v___x_512_; 
v_toApplicative_506_ = lean_ctor_get(v_inst_502_, 0);
lean_inc_ref(v_toApplicative_506_);
v_toBind_507_ = lean_ctor_get(v_inst_502_, 1);
lean_inc(v_toBind_507_);
lean_dec_ref(v_inst_502_);
v_getEnv_508_ = lean_ctor_get(v_inst_503_, 0);
lean_inc(v_getEnv_508_);
lean_dec_ref(v_inst_503_);
v_toPure_509_ = lean_ctor_get(v_toApplicative_506_, 1);
lean_inc(v_toPure_509_);
lean_dec_ref(v_toApplicative_506_);
v___x_510_ = lean_box(v_localOnly_505_);
v___f_511_ = lean_alloc_closure((void*)(l_Lean_collectAxiomsCore___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_511_, 0, v_constName_504_);
lean_closure_set(v___f_511_, 1, v___x_510_);
lean_closure_set(v___f_511_, 2, v_toPure_509_);
v___x_512_ = lean_apply_4(v_toBind_507_, lean_box(0), lean_box(0), v_getEnv_508_, v___f_511_);
return v___x_512_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore___redArg___boxed(lean_object* v_inst_513_, lean_object* v_inst_514_, lean_object* v_constName_515_, lean_object* v_localOnly_516_){
_start:
{
uint8_t v_localOnly_boxed_517_; lean_object* v_res_518_; 
v_localOnly_boxed_517_ = lean_unbox(v_localOnly_516_);
v_res_518_ = l_Lean_collectAxiomsCore___redArg(v_inst_513_, v_inst_514_, v_constName_515_, v_localOnly_boxed_517_);
return v_res_518_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore(lean_object* v_m_519_, lean_object* v_inst_520_, lean_object* v_inst_521_, lean_object* v_constName_522_, uint8_t v_localOnly_523_){
_start:
{
lean_object* v___x_524_; 
v___x_524_ = l_Lean_collectAxiomsCore___redArg(v_inst_520_, v_inst_521_, v_constName_522_, v_localOnly_523_);
return v___x_524_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxiomsCore___boxed(lean_object* v_m_525_, lean_object* v_inst_526_, lean_object* v_inst_527_, lean_object* v_constName_528_, lean_object* v_localOnly_529_){
_start:
{
uint8_t v_localOnly_boxed_530_; lean_object* v_res_531_; 
v_localOnly_boxed_530_ = lean_unbox(v_localOnly_529_);
v_res_531_ = l_Lean_collectAxiomsCore(v_m_525_, v_inst_526_, v_inst_527_, v_constName_528_, v_localOnly_boxed_530_);
return v_res_531_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__0_spec__0(size_t v_sz_532_, size_t v_i_533_, lean_object* v_bs_534_){
_start:
{
uint8_t v___x_535_; 
v___x_535_ = lean_usize_dec_lt(v_i_533_, v_sz_532_);
if (v___x_535_ == 0)
{
return v_bs_534_;
}
else
{
lean_object* v_v_536_; lean_object* v___x_537_; lean_object* v_bs_x27_538_; lean_object* v___x_539_; size_t v___x_540_; size_t v___x_541_; lean_object* v___x_542_; 
v_v_536_ = lean_array_uget(v_bs_534_, v_i_533_);
v___x_537_ = lean_unsigned_to_nat(0u);
v_bs_x27_538_ = lean_array_uset(v_bs_534_, v_i_533_, v___x_537_);
v___x_539_ = l_Lean_instToJsonImport_toJson(v_v_536_);
v___x_540_ = ((size_t)1ULL);
v___x_541_ = lean_usize_add(v_i_533_, v___x_540_);
v___x_542_ = lean_array_uset(v_bs_x27_538_, v_i_533_, v___x_539_);
v_i_533_ = v___x_541_;
v_bs_534_ = v___x_542_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__0_spec__0___boxed(lean_object* v_sz_544_, lean_object* v_i_545_, lean_object* v_bs_546_){
_start:
{
size_t v_sz_boxed_547_; size_t v_i_boxed_548_; lean_object* v_res_549_; 
v_sz_boxed_547_ = lean_unbox_usize(v_sz_544_);
lean_dec(v_sz_544_);
v_i_boxed_548_ = lean_unbox_usize(v_i_545_);
lean_dec(v_i_545_);
v_res_549_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__0_spec__0(v_sz_boxed_547_, v_i_boxed_548_, v_bs_546_);
return v_res_549_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__0(lean_object* v_a_550_){
_start:
{
size_t v_sz_551_; size_t v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; 
v_sz_551_ = lean_array_size(v_a_550_);
v___x_552_ = ((size_t)0ULL);
v___x_553_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__0_spec__0(v_sz_551_, v___x_552_, v_a_550_);
v___x_554_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_554_, 0, v___x_553_);
return v___x_554_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__2_spec__4(size_t v_sz_555_, size_t v_i_556_, lean_object* v_bs_557_){
_start:
{
uint8_t v___x_558_; 
v___x_558_ = lean_usize_dec_lt(v_i_556_, v_sz_555_);
if (v___x_558_ == 0)
{
return v_bs_557_;
}
else
{
lean_object* v_v_559_; lean_object* v___x_560_; lean_object* v_bs_x27_561_; lean_object* v___x_562_; lean_object* v___x_563_; size_t v___x_564_; size_t v___x_565_; lean_object* v___x_566_; 
v_v_559_ = lean_array_uget(v_bs_557_, v_i_556_);
v___x_560_ = lean_unsigned_to_nat(0u);
v_bs_x27_561_ = lean_array_uset(v_bs_557_, v_i_556_, v___x_560_);
v___x_562_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_v_559_, v___x_558_);
v___x_563_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_563_, 0, v___x_562_);
v___x_564_ = ((size_t)1ULL);
v___x_565_ = lean_usize_add(v_i_556_, v___x_564_);
v___x_566_ = lean_array_uset(v_bs_x27_561_, v_i_556_, v___x_563_);
v_i_556_ = v___x_565_;
v_bs_557_ = v___x_566_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__2_spec__4___boxed(lean_object* v_sz_568_, lean_object* v_i_569_, lean_object* v_bs_570_){
_start:
{
size_t v_sz_boxed_571_; size_t v_i_boxed_572_; lean_object* v_res_573_; 
v_sz_boxed_571_ = lean_unbox_usize(v_sz_568_);
lean_dec(v_sz_568_);
v_i_boxed_572_ = lean_unbox_usize(v_i_569_);
lean_dec(v_i_569_);
v_res_573_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__2_spec__4(v_sz_boxed_571_, v_i_boxed_572_, v_bs_570_);
return v_res_573_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__2(lean_object* v_a_574_){
_start:
{
size_t v_sz_575_; size_t v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; 
v_sz_575_ = lean_array_size(v_a_574_);
v___x_576_ = ((size_t)0ULL);
v___x_577_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__2_spec__4(v_sz_575_, v___x_576_, v_a_574_);
v___x_578_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_578_, 0, v___x_577_);
return v___x_578_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__3(lean_object* v_a_579_, lean_object* v_a_580_){
_start:
{
if (lean_obj_tag(v_a_579_) == 0)
{
lean_object* v___x_581_; 
v___x_581_ = lean_array_to_list(v_a_580_);
return v___x_581_;
}
else
{
lean_object* v_head_582_; lean_object* v_tail_583_; lean_object* v___x_584_; 
v_head_582_ = lean_ctor_get(v_a_579_, 0);
lean_inc(v_head_582_);
v_tail_583_ = lean_ctor_get(v_a_579_, 1);
lean_inc(v_tail_583_);
lean_dec_ref_known(v_a_579_, 2);
v___x_584_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_580_, v_head_582_);
v_a_579_ = v_tail_583_;
v_a_580_ = v___x_584_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__1_spec__2(size_t v_sz_586_, size_t v_i_587_, lean_object* v_bs_588_){
_start:
{
uint8_t v___x_589_; 
v___x_589_ = lean_usize_dec_lt(v_i_587_, v_sz_586_);
if (v___x_589_ == 0)
{
return v_bs_588_;
}
else
{
lean_object* v_v_590_; lean_object* v___x_591_; lean_object* v_bs_x27_592_; lean_object* v___x_593_; size_t v___x_594_; size_t v___x_595_; lean_object* v___x_596_; 
v_v_590_ = lean_array_uget(v_bs_588_, v_i_587_);
v___x_591_ = lean_unsigned_to_nat(0u);
v_bs_x27_592_ = lean_array_uset(v_bs_588_, v_i_587_, v___x_591_);
v___x_593_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_593_, 0, v_v_590_);
v___x_594_ = ((size_t)1ULL);
v___x_595_ = lean_usize_add(v_i_587_, v___x_594_);
v___x_596_ = lean_array_uset(v_bs_x27_592_, v_i_587_, v___x_593_);
v_i_587_ = v___x_595_;
v_bs_588_ = v___x_596_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__1_spec__2___boxed(lean_object* v_sz_598_, lean_object* v_i_599_, lean_object* v_bs_600_){
_start:
{
size_t v_sz_boxed_601_; size_t v_i_boxed_602_; lean_object* v_res_603_; 
v_sz_boxed_601_ = lean_unbox_usize(v_sz_598_);
lean_dec(v_sz_598_);
v_i_boxed_602_ = lean_unbox_usize(v_i_599_);
lean_dec(v_i_599_);
v_res_603_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__1_spec__2(v_sz_boxed_601_, v_i_boxed_602_, v_bs_600_);
return v_res_603_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__1(lean_object* v_a_604_){
_start:
{
size_t v_sz_605_; size_t v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; 
v_sz_605_ = lean_array_size(v_a_604_);
v___x_606_ = ((size_t)0ULL);
v___x_607_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__1_spec__2(v_sz_605_, v___x_606_, v_a_604_);
v___x_608_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_608_, 0, v___x_607_);
return v___x_608_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_instToJsonRequest_toJson(lean_object* v_x_614_){
_start:
{
lean_object* v_imports_615_; lean_object* v_searchPath_616_; lean_object* v_consts_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; 
v_imports_615_ = lean_ctor_get(v_x_614_, 0);
lean_inc_ref(v_imports_615_);
v_searchPath_616_ = lean_ctor_get(v_x_614_, 1);
lean_inc_ref(v_searchPath_616_);
v_consts_617_ = lean_ctor_get(v_x_614_, 2);
lean_inc_ref(v_consts_617_);
lean_dec_ref(v_x_614_);
v___x_618_ = ((lean_object*)(l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__0));
v___x_619_ = l_Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__0(v_imports_615_);
v___x_620_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_620_, 0, v___x_618_);
lean_ctor_set(v___x_620_, 1, v___x_619_);
v___x_621_ = lean_box(0);
v___x_622_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_622_, 0, v___x_620_);
lean_ctor_set(v___x_622_, 1, v___x_621_);
v___x_623_ = ((lean_object*)(l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__1));
v___x_624_ = l_Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__1(v_searchPath_616_);
v___x_625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_625_, 0, v___x_623_);
lean_ctor_set(v___x_625_, 1, v___x_624_);
v___x_626_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_626_, 0, v___x_625_);
lean_ctor_set(v___x_626_, 1, v___x_621_);
v___x_627_ = ((lean_object*)(l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__2));
v___x_628_ = l_Lean_Array_toJson___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__2(v_consts_617_);
v___x_629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_629_, 0, v___x_627_);
lean_ctor_set(v___x_629_, 1, v___x_628_);
v___x_630_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_630_, 0, v___x_629_);
lean_ctor_set(v___x_630_, 1, v___x_621_);
v___x_631_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_631_, 0, v___x_630_);
lean_ctor_set(v___x_631_, 1, v___x_621_);
v___x_632_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_632_, 0, v___x_626_);
lean_ctor_set(v___x_632_, 1, v___x_631_);
v___x_633_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_633_, 0, v___x_622_);
lean_ctor_set(v___x_633_, 1, v___x_632_);
v___x_634_ = ((lean_object*)(l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__3));
v___x_635_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_CollectAxioms_instToJsonRequest_toJson_spec__3(v___x_633_, v___x_634_);
v___x_636_ = l_Lean_Json_mkObj(v___x_635_);
lean_dec(v___x_635_);
return v___x_636_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4_spec__7(size_t v_sz_639_, size_t v_i_640_, lean_object* v_bs_641_){
_start:
{
uint8_t v___x_642_; 
v___x_642_ = lean_usize_dec_lt(v_i_640_, v_sz_639_);
if (v___x_642_ == 0)
{
lean_object* v___x_643_; 
v___x_643_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_643_, 0, v_bs_641_);
return v___x_643_;
}
else
{
lean_object* v_v_644_; lean_object* v___x_645_; 
v_v_644_ = lean_array_uget_borrowed(v_bs_641_, v_i_640_);
lean_inc(v_v_644_);
v___x_645_ = l_Lean_Name_fromJson_x3f(v_v_644_);
if (lean_obj_tag(v___x_645_) == 0)
{
lean_object* v_a_646_; lean_object* v___x_648_; uint8_t v_isShared_649_; uint8_t v_isSharedCheck_653_; 
lean_dec_ref(v_bs_641_);
v_a_646_ = lean_ctor_get(v___x_645_, 0);
v_isSharedCheck_653_ = !lean_is_exclusive(v___x_645_);
if (v_isSharedCheck_653_ == 0)
{
v___x_648_ = v___x_645_;
v_isShared_649_ = v_isSharedCheck_653_;
goto v_resetjp_647_;
}
else
{
lean_inc(v_a_646_);
lean_dec(v___x_645_);
v___x_648_ = lean_box(0);
v_isShared_649_ = v_isSharedCheck_653_;
goto v_resetjp_647_;
}
v_resetjp_647_:
{
lean_object* v___x_651_; 
if (v_isShared_649_ == 0)
{
v___x_651_ = v___x_648_;
goto v_reusejp_650_;
}
else
{
lean_object* v_reuseFailAlloc_652_; 
v_reuseFailAlloc_652_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_652_, 0, v_a_646_);
v___x_651_ = v_reuseFailAlloc_652_;
goto v_reusejp_650_;
}
v_reusejp_650_:
{
return v___x_651_;
}
}
}
else
{
lean_object* v_a_654_; lean_object* v___x_655_; lean_object* v_bs_x27_656_; size_t v___x_657_; size_t v___x_658_; lean_object* v___x_659_; 
v_a_654_ = lean_ctor_get(v___x_645_, 0);
lean_inc(v_a_654_);
lean_dec_ref_known(v___x_645_, 1);
v___x_655_ = lean_unsigned_to_nat(0u);
v_bs_x27_656_ = lean_array_uset(v_bs_641_, v_i_640_, v___x_655_);
v___x_657_ = ((size_t)1ULL);
v___x_658_ = lean_usize_add(v_i_640_, v___x_657_);
v___x_659_ = lean_array_uset(v_bs_x27_656_, v_i_640_, v_a_654_);
v_i_640_ = v___x_658_;
v_bs_641_ = v___x_659_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4_spec__7___boxed(lean_object* v_sz_661_, lean_object* v_i_662_, lean_object* v_bs_663_){
_start:
{
size_t v_sz_boxed_664_; size_t v_i_boxed_665_; lean_object* v_res_666_; 
v_sz_boxed_664_ = lean_unbox_usize(v_sz_661_);
lean_dec(v_sz_661_);
v_i_boxed_665_ = lean_unbox_usize(v_i_662_);
lean_dec(v_i_662_);
v_res_666_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4_spec__7(v_sz_boxed_664_, v_i_boxed_665_, v_bs_663_);
return v_res_666_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4(lean_object* v_x_669_){
_start:
{
if (lean_obj_tag(v_x_669_) == 4)
{
lean_object* v_elems_670_; size_t v_sz_671_; size_t v___x_672_; lean_object* v___x_673_; 
v_elems_670_ = lean_ctor_get(v_x_669_, 0);
lean_inc_ref(v_elems_670_);
lean_dec_ref_known(v_x_669_, 1);
v_sz_671_ = lean_array_size(v_elems_670_);
v___x_672_ = ((size_t)0ULL);
v___x_673_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4_spec__7(v_sz_671_, v___x_672_, v_elems_670_);
return v___x_673_;
}
else
{
lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; 
v___x_674_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__0));
v___x_675_ = lean_unsigned_to_nat(80u);
v___x_676_ = l_Lean_Json_pretty(v_x_669_, v___x_675_);
v___x_677_ = lean_string_append(v___x_674_, v___x_676_);
lean_dec_ref(v___x_676_);
v___x_678_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__1));
v___x_679_ = lean_string_append(v___x_677_, v___x_678_);
v___x_680_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_680_, 0, v___x_679_);
return v___x_680_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2(lean_object* v_j_681_, lean_object* v_k_682_){
_start:
{
lean_object* v___x_683_; lean_object* v___x_684_; 
v___x_683_ = l_Lean_Json_getObjValD(v_j_681_, v_k_682_);
v___x_684_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4(v___x_683_);
return v___x_684_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2___boxed(lean_object* v_j_685_, lean_object* v_k_686_){
_start:
{
lean_object* v_res_687_; 
v_res_687_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2(v_j_685_, v_k_686_);
lean_dec_ref(v_k_686_);
return v_res_687_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2_spec__4(size_t v_sz_688_, size_t v_i_689_, lean_object* v_bs_690_){
_start:
{
uint8_t v___x_691_; 
v___x_691_ = lean_usize_dec_lt(v_i_689_, v_sz_688_);
if (v___x_691_ == 0)
{
lean_object* v___x_692_; 
v___x_692_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_692_, 0, v_bs_690_);
return v___x_692_;
}
else
{
lean_object* v_v_693_; lean_object* v___x_694_; 
v_v_693_ = lean_array_uget_borrowed(v_bs_690_, v_i_689_);
lean_inc(v_v_693_);
v___x_694_ = l_Lean_Json_getStr_x3f(v_v_693_);
if (lean_obj_tag(v___x_694_) == 0)
{
lean_object* v_a_695_; lean_object* v___x_697_; uint8_t v_isShared_698_; uint8_t v_isSharedCheck_702_; 
lean_dec_ref(v_bs_690_);
v_a_695_ = lean_ctor_get(v___x_694_, 0);
v_isSharedCheck_702_ = !lean_is_exclusive(v___x_694_);
if (v_isSharedCheck_702_ == 0)
{
v___x_697_ = v___x_694_;
v_isShared_698_ = v_isSharedCheck_702_;
goto v_resetjp_696_;
}
else
{
lean_inc(v_a_695_);
lean_dec(v___x_694_);
v___x_697_ = lean_box(0);
v_isShared_698_ = v_isSharedCheck_702_;
goto v_resetjp_696_;
}
v_resetjp_696_:
{
lean_object* v___x_700_; 
if (v_isShared_698_ == 0)
{
v___x_700_ = v___x_697_;
goto v_reusejp_699_;
}
else
{
lean_object* v_reuseFailAlloc_701_; 
v_reuseFailAlloc_701_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_701_, 0, v_a_695_);
v___x_700_ = v_reuseFailAlloc_701_;
goto v_reusejp_699_;
}
v_reusejp_699_:
{
return v___x_700_;
}
}
}
else
{
lean_object* v_a_703_; lean_object* v___x_704_; lean_object* v_bs_x27_705_; size_t v___x_706_; size_t v___x_707_; lean_object* v___x_708_; 
v_a_703_ = lean_ctor_get(v___x_694_, 0);
lean_inc(v_a_703_);
lean_dec_ref_known(v___x_694_, 1);
v___x_704_ = lean_unsigned_to_nat(0u);
v_bs_x27_705_ = lean_array_uset(v_bs_690_, v_i_689_, v___x_704_);
v___x_706_ = ((size_t)1ULL);
v___x_707_ = lean_usize_add(v_i_689_, v___x_706_);
v___x_708_ = lean_array_uset(v_bs_x27_705_, v_i_689_, v_a_703_);
v_i_689_ = v___x_707_;
v_bs_690_ = v___x_708_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2_spec__4___boxed(lean_object* v_sz_710_, lean_object* v_i_711_, lean_object* v_bs_712_){
_start:
{
size_t v_sz_boxed_713_; size_t v_i_boxed_714_; lean_object* v_res_715_; 
v_sz_boxed_713_ = lean_unbox_usize(v_sz_710_);
lean_dec(v_sz_710_);
v_i_boxed_714_ = lean_unbox_usize(v_i_711_);
lean_dec(v_i_711_);
v_res_715_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2_spec__4(v_sz_boxed_713_, v_i_boxed_714_, v_bs_712_);
return v_res_715_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2(lean_object* v_x_716_){
_start:
{
if (lean_obj_tag(v_x_716_) == 4)
{
lean_object* v_elems_717_; size_t v_sz_718_; size_t v___x_719_; lean_object* v___x_720_; 
v_elems_717_ = lean_ctor_get(v_x_716_, 0);
lean_inc_ref(v_elems_717_);
lean_dec_ref_known(v_x_716_, 1);
v_sz_718_ = lean_array_size(v_elems_717_);
v___x_719_ = ((size_t)0ULL);
v___x_720_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2_spec__4(v_sz_718_, v___x_719_, v_elems_717_);
return v___x_720_;
}
else
{
lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; 
v___x_721_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__0));
v___x_722_ = lean_unsigned_to_nat(80u);
v___x_723_ = l_Lean_Json_pretty(v_x_716_, v___x_722_);
v___x_724_ = lean_string_append(v___x_721_, v___x_723_);
lean_dec_ref(v___x_723_);
v___x_725_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__1));
v___x_726_ = lean_string_append(v___x_724_, v___x_725_);
v___x_727_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_727_, 0, v___x_726_);
return v___x_727_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1(lean_object* v_j_728_, lean_object* v_k_729_){
_start:
{
lean_object* v___x_730_; lean_object* v___x_731_; 
v___x_730_ = l_Lean_Json_getObjValD(v_j_728_, v_k_729_);
v___x_731_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1_spec__2(v___x_730_);
return v___x_731_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1___boxed(lean_object* v_j_732_, lean_object* v_k_733_){
_start:
{
lean_object* v_res_734_; 
v_res_734_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1(v_j_732_, v_k_733_);
lean_dec_ref(v_k_733_);
return v_res_734_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0_spec__1(size_t v_sz_735_, size_t v_i_736_, lean_object* v_bs_737_){
_start:
{
uint8_t v___x_738_; 
v___x_738_ = lean_usize_dec_lt(v_i_736_, v_sz_735_);
if (v___x_738_ == 0)
{
lean_object* v___x_739_; 
v___x_739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_739_, 0, v_bs_737_);
return v___x_739_;
}
else
{
lean_object* v_v_740_; lean_object* v___x_741_; 
v_v_740_ = lean_array_uget_borrowed(v_bs_737_, v_i_736_);
lean_inc(v_v_740_);
v___x_741_ = l_Lean_instFromJsonImport_fromJson(v_v_740_);
if (lean_obj_tag(v___x_741_) == 0)
{
lean_object* v_a_742_; lean_object* v___x_744_; uint8_t v_isShared_745_; uint8_t v_isSharedCheck_749_; 
lean_dec_ref(v_bs_737_);
v_a_742_ = lean_ctor_get(v___x_741_, 0);
v_isSharedCheck_749_ = !lean_is_exclusive(v___x_741_);
if (v_isSharedCheck_749_ == 0)
{
v___x_744_ = v___x_741_;
v_isShared_745_ = v_isSharedCheck_749_;
goto v_resetjp_743_;
}
else
{
lean_inc(v_a_742_);
lean_dec(v___x_741_);
v___x_744_ = lean_box(0);
v_isShared_745_ = v_isSharedCheck_749_;
goto v_resetjp_743_;
}
v_resetjp_743_:
{
lean_object* v___x_747_; 
if (v_isShared_745_ == 0)
{
v___x_747_ = v___x_744_;
goto v_reusejp_746_;
}
else
{
lean_object* v_reuseFailAlloc_748_; 
v_reuseFailAlloc_748_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_748_, 0, v_a_742_);
v___x_747_ = v_reuseFailAlloc_748_;
goto v_reusejp_746_;
}
v_reusejp_746_:
{
return v___x_747_;
}
}
}
else
{
lean_object* v_a_750_; lean_object* v___x_751_; lean_object* v_bs_x27_752_; size_t v___x_753_; size_t v___x_754_; lean_object* v___x_755_; 
v_a_750_ = lean_ctor_get(v___x_741_, 0);
lean_inc(v_a_750_);
lean_dec_ref_known(v___x_741_, 1);
v___x_751_ = lean_unsigned_to_nat(0u);
v_bs_x27_752_ = lean_array_uset(v_bs_737_, v_i_736_, v___x_751_);
v___x_753_ = ((size_t)1ULL);
v___x_754_ = lean_usize_add(v_i_736_, v___x_753_);
v___x_755_ = lean_array_uset(v_bs_x27_752_, v_i_736_, v_a_750_);
v_i_736_ = v___x_754_;
v_bs_737_ = v___x_755_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0_spec__1___boxed(lean_object* v_sz_757_, lean_object* v_i_758_, lean_object* v_bs_759_){
_start:
{
size_t v_sz_boxed_760_; size_t v_i_boxed_761_; lean_object* v_res_762_; 
v_sz_boxed_760_ = lean_unbox_usize(v_sz_757_);
lean_dec(v_sz_757_);
v_i_boxed_761_ = lean_unbox_usize(v_i_758_);
lean_dec(v_i_758_);
v_res_762_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0_spec__1(v_sz_boxed_760_, v_i_boxed_761_, v_bs_759_);
return v_res_762_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0(lean_object* v_x_763_){
_start:
{
if (lean_obj_tag(v_x_763_) == 4)
{
lean_object* v_elems_764_; size_t v_sz_765_; size_t v___x_766_; lean_object* v___x_767_; 
v_elems_764_ = lean_ctor_get(v_x_763_, 0);
lean_inc_ref(v_elems_764_);
lean_dec_ref_known(v_x_763_, 1);
v_sz_765_ = lean_array_size(v_elems_764_);
v___x_766_ = ((size_t)0ULL);
v___x_767_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0_spec__1(v_sz_765_, v___x_766_, v_elems_764_);
return v___x_767_;
}
else
{
lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; 
v___x_768_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__0));
v___x_769_ = lean_unsigned_to_nat(80u);
v___x_770_ = l_Lean_Json_pretty(v_x_763_, v___x_769_);
v___x_771_ = lean_string_append(v___x_768_, v___x_770_);
lean_dec_ref(v___x_770_);
v___x_772_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__1));
v___x_773_ = lean_string_append(v___x_771_, v___x_772_);
v___x_774_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_774_, 0, v___x_773_);
return v___x_774_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0(lean_object* v_j_775_, lean_object* v_k_776_){
_start:
{
lean_object* v___x_777_; lean_object* v___x_778_; 
v___x_777_ = l_Lean_Json_getObjValD(v_j_775_, v_k_776_);
v___x_778_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0_spec__0(v___x_777_);
return v___x_778_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0___boxed(lean_object* v_j_779_, lean_object* v_k_780_){
_start:
{
lean_object* v_res_781_; 
v_res_781_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0(v_j_779_, v_k_780_);
lean_dec_ref(v_k_780_);
return v_res_781_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__4(void){
_start:
{
uint8_t v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; 
v___x_789_ = 1;
v___x_790_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__3));
v___x_791_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_790_, v___x_789_);
return v___x_791_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6(void){
_start:
{
lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; 
v___x_793_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__5));
v___x_794_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__4, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__4_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__4);
v___x_795_ = lean_string_append(v___x_794_, v___x_793_);
return v___x_795_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__8(void){
_start:
{
uint8_t v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; 
v___x_798_ = 1;
v___x_799_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__7));
v___x_800_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_799_, v___x_798_);
return v___x_800_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__9(void){
_start:
{
lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; 
v___x_801_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__8, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__8_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__8);
v___x_802_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6);
v___x_803_ = lean_string_append(v___x_802_, v___x_801_);
return v___x_803_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__11(void){
_start:
{
lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; 
v___x_805_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__10));
v___x_806_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__9, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__9_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__9);
v___x_807_ = lean_string_append(v___x_806_, v___x_805_);
return v___x_807_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__13(void){
_start:
{
uint8_t v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; 
v___x_810_ = 1;
v___x_811_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__12));
v___x_812_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_811_, v___x_810_);
return v___x_812_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__14(void){
_start:
{
lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; 
v___x_813_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__13, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__13_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__13);
v___x_814_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6);
v___x_815_ = lean_string_append(v___x_814_, v___x_813_);
return v___x_815_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__15(void){
_start:
{
lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; 
v___x_816_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__10));
v___x_817_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__14, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__14_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__14);
v___x_818_ = lean_string_append(v___x_817_, v___x_816_);
return v___x_818_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__17(void){
_start:
{
uint8_t v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; 
v___x_821_ = 1;
v___x_822_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__16));
v___x_823_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_822_, v___x_821_);
return v___x_823_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__18(void){
_start:
{
lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; 
v___x_824_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__17, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__17_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__17);
v___x_825_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__6);
v___x_826_ = lean_string_append(v___x_825_, v___x_824_);
return v___x_826_;
}
}
static lean_object* _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__19(void){
_start:
{
lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; 
v___x_827_ = ((lean_object*)(l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__10));
v___x_828_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__18, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__18_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__18);
v___x_829_ = lean_string_append(v___x_828_, v___x_827_);
return v___x_829_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_instFromJsonRequest_fromJson(lean_object* v_json_830_){
_start:
{
lean_object* v___x_831_; lean_object* v___x_832_; 
v___x_831_ = ((lean_object*)(l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__0));
lean_inc(v_json_830_);
v___x_832_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__0(v_json_830_, v___x_831_);
if (lean_obj_tag(v___x_832_) == 0)
{
lean_object* v_a_833_; lean_object* v___x_835_; uint8_t v_isShared_836_; uint8_t v_isSharedCheck_842_; 
lean_dec(v_json_830_);
v_a_833_ = lean_ctor_get(v___x_832_, 0);
v_isSharedCheck_842_ = !lean_is_exclusive(v___x_832_);
if (v_isSharedCheck_842_ == 0)
{
v___x_835_ = v___x_832_;
v_isShared_836_ = v_isSharedCheck_842_;
goto v_resetjp_834_;
}
else
{
lean_inc(v_a_833_);
lean_dec(v___x_832_);
v___x_835_ = lean_box(0);
v_isShared_836_ = v_isSharedCheck_842_;
goto v_resetjp_834_;
}
v_resetjp_834_:
{
lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_840_; 
v___x_837_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__11, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__11_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__11);
v___x_838_ = lean_string_append(v___x_837_, v_a_833_);
lean_dec(v_a_833_);
if (v_isShared_836_ == 0)
{
lean_ctor_set(v___x_835_, 0, v___x_838_);
v___x_840_ = v___x_835_;
goto v_reusejp_839_;
}
else
{
lean_object* v_reuseFailAlloc_841_; 
v_reuseFailAlloc_841_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_841_, 0, v___x_838_);
v___x_840_ = v_reuseFailAlloc_841_;
goto v_reusejp_839_;
}
v_reusejp_839_:
{
return v___x_840_;
}
}
}
else
{
lean_object* v_a_843_; lean_object* v___x_844_; lean_object* v___x_845_; 
v_a_843_ = lean_ctor_get(v___x_832_, 0);
lean_inc(v_a_843_);
lean_dec_ref_known(v___x_832_, 1);
v___x_844_ = ((lean_object*)(l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__1));
lean_inc(v_json_830_);
v___x_845_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__1(v_json_830_, v___x_844_);
if (lean_obj_tag(v___x_845_) == 0)
{
lean_object* v_a_846_; lean_object* v___x_848_; uint8_t v_isShared_849_; uint8_t v_isSharedCheck_855_; 
lean_dec(v_a_843_);
lean_dec(v_json_830_);
v_a_846_ = lean_ctor_get(v___x_845_, 0);
v_isSharedCheck_855_ = !lean_is_exclusive(v___x_845_);
if (v_isSharedCheck_855_ == 0)
{
v___x_848_ = v___x_845_;
v_isShared_849_ = v_isSharedCheck_855_;
goto v_resetjp_847_;
}
else
{
lean_inc(v_a_846_);
lean_dec(v___x_845_);
v___x_848_ = lean_box(0);
v_isShared_849_ = v_isSharedCheck_855_;
goto v_resetjp_847_;
}
v_resetjp_847_:
{
lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_853_; 
v___x_850_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__15, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__15_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__15);
v___x_851_ = lean_string_append(v___x_850_, v_a_846_);
lean_dec(v_a_846_);
if (v_isShared_849_ == 0)
{
lean_ctor_set(v___x_848_, 0, v___x_851_);
v___x_853_ = v___x_848_;
goto v_reusejp_852_;
}
else
{
lean_object* v_reuseFailAlloc_854_; 
v_reuseFailAlloc_854_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_854_, 0, v___x_851_);
v___x_853_ = v_reuseFailAlloc_854_;
goto v_reusejp_852_;
}
v_reusejp_852_:
{
return v___x_853_;
}
}
}
else
{
lean_object* v_a_856_; lean_object* v___x_857_; lean_object* v___x_858_; 
v_a_856_ = lean_ctor_get(v___x_845_, 0);
lean_inc(v_a_856_);
lean_dec_ref_known(v___x_845_, 1);
v___x_857_ = ((lean_object*)(l_Lean_CollectAxioms_instToJsonRequest_toJson___closed__2));
v___x_858_ = l_Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2(v_json_830_, v___x_857_);
if (lean_obj_tag(v___x_858_) == 0)
{
lean_object* v_a_859_; lean_object* v___x_861_; uint8_t v_isShared_862_; uint8_t v_isSharedCheck_868_; 
lean_dec(v_a_856_);
lean_dec(v_a_843_);
v_a_859_ = lean_ctor_get(v___x_858_, 0);
v_isSharedCheck_868_ = !lean_is_exclusive(v___x_858_);
if (v_isSharedCheck_868_ == 0)
{
v___x_861_ = v___x_858_;
v_isShared_862_ = v_isSharedCheck_868_;
goto v_resetjp_860_;
}
else
{
lean_inc(v_a_859_);
lean_dec(v___x_858_);
v___x_861_ = lean_box(0);
v_isShared_862_ = v_isSharedCheck_868_;
goto v_resetjp_860_;
}
v_resetjp_860_:
{
lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_866_; 
v___x_863_ = lean_obj_once(&l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__19, &l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__19_once, _init_l_Lean_CollectAxioms_instFromJsonRequest_fromJson___closed__19);
v___x_864_ = lean_string_append(v___x_863_, v_a_859_);
lean_dec(v_a_859_);
if (v_isShared_862_ == 0)
{
lean_ctor_set(v___x_861_, 0, v___x_864_);
v___x_866_ = v___x_861_;
goto v_reusejp_865_;
}
else
{
lean_object* v_reuseFailAlloc_867_; 
v_reuseFailAlloc_867_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_867_, 0, v___x_864_);
v___x_866_ = v_reuseFailAlloc_867_;
goto v_reusejp_865_;
}
v_reusejp_865_:
{
return v___x_866_;
}
}
}
else
{
lean_object* v_a_869_; lean_object* v___x_871_; uint8_t v_isShared_872_; uint8_t v_isSharedCheck_877_; 
v_a_869_ = lean_ctor_get(v___x_858_, 0);
v_isSharedCheck_877_ = !lean_is_exclusive(v___x_858_);
if (v_isSharedCheck_877_ == 0)
{
v___x_871_ = v___x_858_;
v_isShared_872_ = v_isSharedCheck_877_;
goto v_resetjp_870_;
}
else
{
lean_inc(v_a_869_);
lean_dec(v___x_858_);
v___x_871_ = lean_box(0);
v_isShared_872_ = v_isSharedCheck_877_;
goto v_resetjp_870_;
}
v_resetjp_870_:
{
lean_object* v___x_873_; lean_object* v___x_875_; 
v___x_873_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_873_, 0, v_a_843_);
lean_ctor_set(v___x_873_, 1, v_a_856_);
lean_ctor_set(v___x_873_, 2, v_a_869_);
if (v_isShared_872_ == 0)
{
lean_ctor_set(v___x_871_, 0, v___x_873_);
v___x_875_ = v___x_871_;
goto v_reusejp_874_;
}
else
{
lean_object* v_reuseFailAlloc_876_; 
v_reuseFailAlloc_876_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_876_, 0, v___x_873_);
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
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__1(size_t v_sz_880_, size_t v_i_881_, lean_object* v_bs_882_){
_start:
{
uint8_t v___x_883_; 
v___x_883_ = lean_usize_dec_lt(v_i_881_, v_sz_880_);
if (v___x_883_ == 0)
{
return v_bs_882_;
}
else
{
lean_object* v_v_884_; lean_object* v_axioms_885_; lean_object* v___x_886_; lean_object* v_bs_x27_887_; size_t v___x_888_; size_t v___x_889_; lean_object* v___x_890_; 
v_v_884_ = lean_array_uget_borrowed(v_bs_882_, v_i_881_);
v_axioms_885_ = lean_ctor_get(v_v_884_, 0);
lean_inc_ref(v_axioms_885_);
v___x_886_ = lean_unsigned_to_nat(0u);
v_bs_x27_887_ = lean_array_uset(v_bs_882_, v_i_881_, v___x_886_);
v___x_888_ = ((size_t)1ULL);
v___x_889_ = lean_usize_add(v_i_881_, v___x_888_);
v___x_890_ = lean_array_uset(v_bs_x27_887_, v_i_881_, v_axioms_885_);
v_i_881_ = v___x_889_;
v_bs_882_ = v___x_890_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__1___boxed(lean_object* v_sz_892_, lean_object* v_i_893_, lean_object* v_bs_894_){
_start:
{
size_t v_sz_boxed_895_; size_t v_i_boxed_896_; lean_object* v_res_897_; 
v_sz_boxed_895_ = lean_unbox_usize(v_sz_892_);
lean_dec(v_sz_892_);
v_i_boxed_896_ = lean_unbox_usize(v_i_893_);
lean_dec(v_i_893_);
v_res_897_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__1(v_sz_boxed_895_, v_i_boxed_896_, v_bs_894_);
return v_res_897_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__0(size_t v_sz_898_, size_t v_i_899_, lean_object* v_bs_900_, lean_object* v___y_901_, lean_object* v___y_902_){
_start:
{
uint8_t v___x_903_; 
v___x_903_ = lean_usize_dec_lt(v_i_899_, v_sz_898_);
if (v___x_903_ == 0)
{
lean_object* v___x_904_; 
v___x_904_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_904_, 0, v_bs_900_);
lean_ctor_set(v___x_904_, 1, v___y_902_);
return v___x_904_;
}
else
{
lean_object* v_v_905_; lean_object* v___x_906_; lean_object* v_fst_907_; lean_object* v_snd_908_; lean_object* v___x_909_; lean_object* v_bs_x27_910_; size_t v___x_911_; size_t v___x_912_; lean_object* v___x_913_; 
v_v_905_ = lean_array_uget_borrowed(v_bs_900_, v_i_899_);
lean_inc(v_v_905_);
v___x_906_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet(v_v_905_, v___y_901_, v___y_902_);
v_fst_907_ = lean_ctor_get(v___x_906_, 0);
lean_inc(v_fst_907_);
v_snd_908_ = lean_ctor_get(v___x_906_, 1);
lean_inc(v_snd_908_);
lean_dec_ref(v___x_906_);
v___x_909_ = lean_unsigned_to_nat(0u);
v_bs_x27_910_ = lean_array_uset(v_bs_900_, v_i_899_, v___x_909_);
v___x_911_ = ((size_t)1ULL);
v___x_912_ = lean_usize_add(v_i_899_, v___x_911_);
v___x_913_ = lean_array_uset(v_bs_x27_910_, v_i_899_, v_fst_907_);
v_i_899_ = v___x_912_;
v_bs_900_ = v___x_913_;
v___y_902_ = v_snd_908_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__0___boxed(lean_object* v_sz_915_, lean_object* v_i_916_, lean_object* v_bs_917_, lean_object* v___y_918_, lean_object* v___y_919_){
_start:
{
size_t v_sz_boxed_920_; size_t v_i_boxed_921_; lean_object* v_res_922_; 
v_sz_boxed_920_ = lean_unbox_usize(v_sz_915_);
lean_dec(v_sz_915_);
v_i_boxed_921_ = lean_unbox_usize(v_i_916_);
lean_dec(v_i_916_);
v_res_922_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__0(v_sz_boxed_920_, v_i_boxed_921_, v_bs_917_, v___y_918_, v___y_919_);
lean_dec_ref(v___y_918_);
return v_res_922_;
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_handleRequest(lean_object* v_req_927_, lean_object* v_importArts_928_){
_start:
{
lean_object* v_imports_930_; lean_object* v_searchPath_931_; lean_object* v_consts_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; uint32_t v___x_937_; lean_object* v___x_938_; uint8_t v___x_939_; uint8_t v___x_940_; lean_object* v___x_941_; 
v_imports_930_ = lean_ctor_get(v_req_927_, 0);
lean_inc_ref(v_imports_930_);
v_searchPath_931_ = lean_ctor_get(v_req_927_, 1);
lean_inc_ref(v_searchPath_931_);
v_consts_932_ = lean_ctor_get(v_req_927_, 2);
lean_inc_ref(v_consts_932_);
lean_dec_ref(v_req_927_);
v___x_933_ = l_Lean_searchPathRef;
v___x_934_ = lean_array_to_list(v_searchPath_931_);
v___x_935_ = lean_st_ref_swap(v___x_933_, v___x_934_);
lean_dec(v___x_935_);
v___x_936_ = l_Lean_Options_empty;
v___x_937_ = 0;
v___x_938_ = ((lean_object*)(l_Lean_CollectAxioms_handleRequest___closed__0));
v___x_939_ = 0;
v___x_940_ = 2;
v___x_941_ = l_Lean_importModules(v_imports_930_, v___x_936_, v___x_937_, v___x_938_, v___x_939_, v___x_939_, v___x_940_, v_importArts_928_);
if (lean_obj_tag(v___x_941_) == 0)
{
lean_object* v_a_942_; lean_object* v___x_944_; uint8_t v_isShared_945_; uint8_t v_isSharedCheck_957_; 
v_a_942_ = lean_ctor_get(v___x_941_, 0);
v_isSharedCheck_957_ = !lean_is_exclusive(v___x_941_);
if (v_isSharedCheck_957_ == 0)
{
v___x_944_ = v___x_941_;
v_isShared_945_ = v_isSharedCheck_957_;
goto v_resetjp_943_;
}
else
{
lean_inc(v_a_942_);
lean_dec(v___x_941_);
v___x_944_ = lean_box(0);
v_isShared_945_ = v_isSharedCheck_957_;
goto v_resetjp_943_;
}
v_resetjp_943_:
{
size_t v_sz_946_; size_t v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; size_t v_sz_952_; lean_object* v___x_953_; lean_object* v___x_955_; 
v_sz_946_ = lean_array_size(v_consts_932_);
v___x_947_ = ((size_t)0ULL);
v___x_948_ = lean_box_usize(v_sz_946_);
v___x_949_ = ((lean_object*)(l_Lean_CollectAxioms_handleRequest___boxed__const__1));
v___x_950_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__0___boxed), 5, 3);
lean_closure_set(v___x_950_, 0, v___x_948_);
lean_closure_set(v___x_950_, 1, v___x_949_);
lean_closure_set(v___x_950_, 2, v_consts_932_);
v___x_951_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_runM___redArg(v_a_942_, v___x_950_, v___x_939_);
v_sz_952_ = lean_array_size(v___x_951_);
v___x_953_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_CollectAxioms_handleRequest_spec__1(v_sz_952_, v___x_947_, v___x_951_);
if (v_isShared_945_ == 0)
{
lean_ctor_set(v___x_944_, 0, v___x_953_);
v___x_955_ = v___x_944_;
goto v_reusejp_954_;
}
else
{
lean_object* v_reuseFailAlloc_956_; 
v_reuseFailAlloc_956_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_956_, 0, v___x_953_);
v___x_955_ = v_reuseFailAlloc_956_;
goto v_reusejp_954_;
}
v_reusejp_954_:
{
return v___x_955_;
}
}
}
else
{
lean_object* v_a_958_; lean_object* v___x_960_; uint8_t v_isShared_961_; uint8_t v_isSharedCheck_965_; 
lean_dec_ref(v_consts_932_);
v_a_958_ = lean_ctor_get(v___x_941_, 0);
v_isSharedCheck_965_ = !lean_is_exclusive(v___x_941_);
if (v_isSharedCheck_965_ == 0)
{
v___x_960_ = v___x_941_;
v_isShared_961_ = v_isSharedCheck_965_;
goto v_resetjp_959_;
}
else
{
lean_inc(v_a_958_);
lean_dec(v___x_941_);
v___x_960_ = lean_box(0);
v_isShared_961_ = v_isSharedCheck_965_;
goto v_resetjp_959_;
}
v_resetjp_959_:
{
lean_object* v___x_963_; 
if (v_isShared_961_ == 0)
{
v___x_963_ = v___x_960_;
goto v_reusejp_962_;
}
else
{
lean_object* v_reuseFailAlloc_964_; 
v_reuseFailAlloc_964_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_964_, 0, v_a_958_);
v___x_963_ = v_reuseFailAlloc_964_;
goto v_reusejp_962_;
}
v_reusejp_962_:
{
return v___x_963_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_CollectAxioms_handleRequest___boxed(lean_object* v_req_966_, lean_object* v_importArts_967_, lean_object* v_a_968_){
_start:
{
lean_object* v_res_969_; 
v_res_969_ = l_Lean_CollectAxioms_handleRequest(v_req_966_, v_importArts_967_);
return v_res_969_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; 
v___x_976_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn___closed__1_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2_));
v___x_977_ = lean_st_mk_ref(v___x_976_);
v___x_978_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_978_, 0, v___x_977_);
return v___x_978_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2____boxed(lean_object* v_a_979_){
_start:
{
lean_object* v_res_980_; 
v_res_980_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_initFn_00___x40_Lean_Util_CollectAxioms_3650197059____hygCtx___hyg_2_();
return v_res_980_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___redArg(lean_object* v_e_981_){
_start:
{
if (lean_obj_tag(v_e_981_) == 0)
{
lean_object* v_a_983_; lean_object* v___x_985_; uint8_t v_isShared_986_; uint8_t v_isSharedCheck_991_; 
v_a_983_ = lean_ctor_get(v_e_981_, 0);
v_isSharedCheck_991_ = !lean_is_exclusive(v_e_981_);
if (v_isSharedCheck_991_ == 0)
{
v___x_985_ = v_e_981_;
v_isShared_986_ = v_isSharedCheck_991_;
goto v_resetjp_984_;
}
else
{
lean_inc(v_a_983_);
lean_dec(v_e_981_);
v___x_985_ = lean_box(0);
v_isShared_986_ = v_isSharedCheck_991_;
goto v_resetjp_984_;
}
v_resetjp_984_:
{
lean_object* v___x_987_; lean_object* v___x_989_; 
v___x_987_ = lean_mk_io_user_error(v_a_983_);
if (v_isShared_986_ == 0)
{
lean_ctor_set_tag(v___x_985_, 1);
lean_ctor_set(v___x_985_, 0, v___x_987_);
v___x_989_ = v___x_985_;
goto v_reusejp_988_;
}
else
{
lean_object* v_reuseFailAlloc_990_; 
v_reuseFailAlloc_990_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_990_, 0, v___x_987_);
v___x_989_ = v_reuseFailAlloc_990_;
goto v_reusejp_988_;
}
v_reusejp_988_:
{
return v___x_989_;
}
}
}
else
{
lean_object* v_a_992_; lean_object* v___x_994_; uint8_t v_isShared_995_; uint8_t v_isSharedCheck_999_; 
v_a_992_ = lean_ctor_get(v_e_981_, 0);
v_isSharedCheck_999_ = !lean_is_exclusive(v_e_981_);
if (v_isSharedCheck_999_ == 0)
{
v___x_994_ = v_e_981_;
v_isShared_995_ = v_isSharedCheck_999_;
goto v_resetjp_993_;
}
else
{
lean_inc(v_a_992_);
lean_dec(v_e_981_);
v___x_994_ = lean_box(0);
v_isShared_995_ = v_isSharedCheck_999_;
goto v_resetjp_993_;
}
v_resetjp_993_:
{
lean_object* v___x_997_; 
if (v_isShared_995_ == 0)
{
lean_ctor_set_tag(v___x_994_, 0);
v___x_997_ = v___x_994_;
goto v_reusejp_996_;
}
else
{
lean_object* v_reuseFailAlloc_998_; 
v_reuseFailAlloc_998_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_998_, 0, v_a_992_);
v___x_997_ = v_reuseFailAlloc_998_;
goto v_reusejp_996_;
}
v_reusejp_996_:
{
return v___x_997_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___redArg___boxed(lean_object* v_e_1000_, lean_object* v_a_1001_){
_start:
{
lean_object* v_res_1002_; 
v_res_1002_ = l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___redArg(v_e_1000_);
return v_res_1002_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2(lean_object* v_00_u03b1_1003_, lean_object* v_e_1004_){
_start:
{
lean_object* v___x_1006_; 
v___x_1006_ = l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___redArg(v_e_1004_);
return v___x_1006_;
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___boxed(lean_object* v_00_u03b1_1007_, lean_object* v_e_1008_, lean_object* v_a_1009_){
_start:
{
lean_object* v_res_1010_; 
v_res_1010_ = l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2(v_00_u03b1_1007_, v_e_1008_);
return v_res_1010_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0___redArg(lean_object* v_t_1011_, lean_object* v_k_1012_, lean_object* v_fallback_1013_){
_start:
{
if (lean_obj_tag(v_t_1011_) == 0)
{
lean_object* v_k_1014_; lean_object* v_v_1015_; lean_object* v_l_1016_; lean_object* v_r_1017_; uint8_t v___x_1018_; 
v_k_1014_ = lean_ctor_get(v_t_1011_, 1);
v_v_1015_ = lean_ctor_get(v_t_1011_, 2);
v_l_1016_ = lean_ctor_get(v_t_1011_, 3);
v_r_1017_ = lean_ctor_get(v_t_1011_, 4);
v___x_1018_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1012_, v_k_1014_);
switch(v___x_1018_)
{
case 0:
{
v_t_1011_ = v_l_1016_;
goto _start;
}
case 1:
{
lean_inc(v_v_1015_);
return v_v_1015_;
}
default: 
{
v_t_1011_ = v_r_1017_;
goto _start;
}
}
}
else
{
lean_inc(v_fallback_1013_);
return v_fallback_1013_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0___redArg___boxed(lean_object* v_t_1021_, lean_object* v_k_1022_, lean_object* v_fallback_1023_){
_start:
{
lean_object* v_res_1024_; 
v_res_1024_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0___redArg(v_t_1021_, v_k_1022_, v_fallback_1023_);
lean_dec(v_fallback_1023_);
lean_dec(v_k_1022_);
lean_dec(v_t_1021_);
return v_res_1024_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__1(lean_object* v_cached_1025_, lean_object* v_as_1026_, size_t v_i_1027_, size_t v_stop_1028_, lean_object* v_b_1029_){
_start:
{
uint8_t v___x_1030_; 
v___x_1030_ = lean_usize_dec_eq(v_i_1027_, v_stop_1028_);
if (v___x_1030_ == 0)
{
lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; size_t v___x_1035_; size_t v___x_1036_; 
v___x_1031_ = lean_array_uget_borrowed(v_as_1026_, v_i_1027_);
v___x_1032_ = ((lean_object*)(l_Lean_instInhabitedCollectedAxioms_default___closed__0));
v___x_1033_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0___redArg(v_cached_1025_, v___x_1031_, v___x_1032_);
v___x_1034_ = l_Array_append___redArg(v_b_1029_, v___x_1033_);
lean_dec(v___x_1033_);
v___x_1035_ = ((size_t)1ULL);
v___x_1036_ = lean_usize_add(v_i_1027_, v___x_1035_);
v_i_1027_ = v___x_1036_;
v_b_1029_ = v___x_1034_;
goto _start;
}
else
{
return v_b_1029_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__1___boxed(lean_object* v_cached_1038_, lean_object* v_as_1039_, lean_object* v_i_1040_, lean_object* v_stop_1041_, lean_object* v_b_1042_){
_start:
{
size_t v_i_boxed_1043_; size_t v_stop_boxed_1044_; lean_object* v_res_1045_; 
v_i_boxed_1043_ = lean_unbox_usize(v_i_1040_);
lean_dec(v_i_1040_);
v_stop_boxed_1044_ = lean_unbox_usize(v_stop_1041_);
lean_dec(v_stop_1041_);
v_res_1045_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__1(v_cached_1038_, v_as_1039_, v_i_boxed_1043_, v_stop_boxed_1044_, v_b_1042_);
lean_dec_ref(v_as_1039_);
lean_dec(v_cached_1038_);
return v_res_1045_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__3(lean_object* v_as_1046_, size_t v_sz_1047_, size_t v_i_1048_, lean_object* v_b_1049_){
_start:
{
uint8_t v___x_1051_; 
v___x_1051_ = lean_usize_dec_lt(v_i_1048_, v_sz_1047_);
if (v___x_1051_ == 0)
{
lean_object* v___x_1052_; 
v___x_1052_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1052_, 0, v_b_1049_);
return v___x_1052_;
}
else
{
lean_object* v_snd_1053_; lean_object* v_fst_1054_; lean_object* v___x_1056_; uint8_t v_isShared_1057_; uint8_t v_isSharedCheck_1087_; 
v_snd_1053_ = lean_ctor_get(v_b_1049_, 1);
v_fst_1054_ = lean_ctor_get(v_b_1049_, 0);
v_isSharedCheck_1087_ = !lean_is_exclusive(v_b_1049_);
if (v_isSharedCheck_1087_ == 0)
{
v___x_1056_ = v_b_1049_;
v_isShared_1057_ = v_isSharedCheck_1087_;
goto v_resetjp_1055_;
}
else
{
lean_inc(v_snd_1053_);
lean_inc(v_fst_1054_);
lean_dec(v_b_1049_);
v___x_1056_ = lean_box(0);
v_isShared_1057_ = v_isSharedCheck_1087_;
goto v_resetjp_1055_;
}
v_resetjp_1055_:
{
lean_object* v_array_1058_; lean_object* v_start_1059_; lean_object* v_stop_1060_; uint8_t v___x_1061_; 
v_array_1058_ = lean_ctor_get(v_snd_1053_, 0);
v_start_1059_ = lean_ctor_get(v_snd_1053_, 1);
v_stop_1060_ = lean_ctor_get(v_snd_1053_, 2);
v___x_1061_ = lean_nat_dec_lt(v_start_1059_, v_stop_1060_);
if (v___x_1061_ == 0)
{
lean_object* v___x_1063_; 
if (v_isShared_1057_ == 0)
{
v___x_1063_ = v___x_1056_;
goto v_reusejp_1062_;
}
else
{
lean_object* v_reuseFailAlloc_1065_; 
v_reuseFailAlloc_1065_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1065_, 0, v_fst_1054_);
lean_ctor_set(v_reuseFailAlloc_1065_, 1, v_snd_1053_);
v___x_1063_ = v_reuseFailAlloc_1065_;
goto v_reusejp_1062_;
}
v_reusejp_1062_:
{
lean_object* v___x_1064_; 
v___x_1064_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1064_, 0, v___x_1063_);
return v___x_1064_;
}
}
else
{
lean_object* v___x_1067_; uint8_t v_isShared_1068_; uint8_t v_isSharedCheck_1083_; 
lean_inc(v_stop_1060_);
lean_inc(v_start_1059_);
lean_inc_ref(v_array_1058_);
v_isSharedCheck_1083_ = !lean_is_exclusive(v_snd_1053_);
if (v_isSharedCheck_1083_ == 0)
{
lean_object* v_unused_1084_; lean_object* v_unused_1085_; lean_object* v_unused_1086_; 
v_unused_1084_ = lean_ctor_get(v_snd_1053_, 2);
lean_dec(v_unused_1084_);
v_unused_1085_ = lean_ctor_get(v_snd_1053_, 1);
lean_dec(v_unused_1085_);
v_unused_1086_ = lean_ctor_get(v_snd_1053_, 0);
lean_dec(v_unused_1086_);
v___x_1067_ = v_snd_1053_;
v_isShared_1068_ = v_isSharedCheck_1083_;
goto v_resetjp_1066_;
}
else
{
lean_dec(v_snd_1053_);
v___x_1067_ = lean_box(0);
v_isShared_1068_ = v_isSharedCheck_1083_;
goto v_resetjp_1066_;
}
v_resetjp_1066_:
{
lean_object* v_a_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1074_; 
v_a_1069_ = lean_array_uget_borrowed(v_as_1046_, v_i_1048_);
v___x_1070_ = lean_array_fget(v_array_1058_, v_start_1059_);
v___x_1071_ = lean_unsigned_to_nat(1u);
v___x_1072_ = lean_nat_add(v_start_1059_, v___x_1071_);
lean_dec(v_start_1059_);
if (v_isShared_1068_ == 0)
{
lean_ctor_set(v___x_1067_, 1, v___x_1072_);
v___x_1074_ = v___x_1067_;
goto v_reusejp_1073_;
}
else
{
lean_object* v_reuseFailAlloc_1082_; 
v_reuseFailAlloc_1082_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1082_, 0, v_array_1058_);
lean_ctor_set(v_reuseFailAlloc_1082_, 1, v___x_1072_);
lean_ctor_set(v_reuseFailAlloc_1082_, 2, v_stop_1060_);
v___x_1074_ = v_reuseFailAlloc_1082_;
goto v_reusejp_1073_;
}
v_reusejp_1073_:
{
lean_object* v___x_1075_; lean_object* v___x_1077_; 
lean_inc(v_a_1069_);
v___x_1075_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_a_1069_, v___x_1070_, v_fst_1054_);
if (v_isShared_1057_ == 0)
{
lean_ctor_set(v___x_1056_, 1, v___x_1074_);
lean_ctor_set(v___x_1056_, 0, v___x_1075_);
v___x_1077_ = v___x_1056_;
goto v_reusejp_1076_;
}
else
{
lean_object* v_reuseFailAlloc_1081_; 
v_reuseFailAlloc_1081_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1081_, 0, v___x_1075_);
lean_ctor_set(v_reuseFailAlloc_1081_, 1, v___x_1074_);
v___x_1077_ = v_reuseFailAlloc_1081_;
goto v_reusejp_1076_;
}
v_reusejp_1076_:
{
size_t v___x_1078_; size_t v___x_1079_; 
v___x_1078_ = ((size_t)1ULL);
v___x_1079_ = lean_usize_add(v_i_1048_, v___x_1078_);
v_i_1048_ = v___x_1079_;
v_b_1049_ = v___x_1077_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__3___boxed(lean_object* v_as_1088_, lean_object* v_sz_1089_, lean_object* v_i_1090_, lean_object* v_b_1091_, lean_object* v___y_1092_){
_start:
{
size_t v_sz_boxed_1093_; size_t v_i_boxed_1094_; lean_object* v_res_1095_; 
v_sz_boxed_1093_ = lean_unbox_usize(v_sz_1089_);
lean_dec(v_sz_1089_);
v_i_boxed_1094_ = lean_unbox_usize(v_i_1090_);
lean_dec(v_i_1090_);
v_res_1095_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__3(v_as_1088_, v_sz_boxed_1093_, v_i_boxed_1094_, v_b_1091_);
lean_dec_ref(v_as_1088_);
return v_res_1095_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6___redArg(lean_object* v_xs_1096_, lean_object* v_ys_1097_, lean_object* v_x_1098_){
_start:
{
lean_object* v_zero_1099_; uint8_t v_isZero_1100_; 
v_zero_1099_ = lean_unsigned_to_nat(0u);
v_isZero_1100_ = lean_nat_dec_eq(v_x_1098_, v_zero_1099_);
if (v_isZero_1100_ == 1)
{
lean_dec(v_x_1098_);
return v_isZero_1100_;
}
else
{
lean_object* v_one_1101_; lean_object* v_n_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; uint8_t v___x_1105_; 
v_one_1101_ = lean_unsigned_to_nat(1u);
v_n_1102_ = lean_nat_sub(v_x_1098_, v_one_1101_);
lean_dec(v_x_1098_);
v___x_1103_ = lean_array_fget_borrowed(v_xs_1096_, v_n_1102_);
v___x_1104_ = lean_array_fget_borrowed(v_ys_1097_, v_n_1102_);
v___x_1105_ = l_Lean_instBEqImport_beq(v___x_1103_, v___x_1104_);
if (v___x_1105_ == 0)
{
lean_dec(v_n_1102_);
return v___x_1105_;
}
else
{
v_x_1098_ = v_n_1102_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6___redArg___boxed(lean_object* v_xs_1107_, lean_object* v_ys_1108_, lean_object* v_x_1109_){
_start:
{
uint8_t v_res_1110_; lean_object* v_r_1111_; 
v_res_1110_ = l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6___redArg(v_xs_1107_, v_ys_1108_, v_x_1109_);
lean_dec_ref(v_ys_1108_);
lean_dec_ref(v_xs_1107_);
v_r_1111_ = lean_box(v_res_1110_);
return v_r_1111_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__5(lean_object* v___y_1112_, lean_object* v_as_1113_, size_t v_i_1114_, size_t v_stop_1115_, lean_object* v_b_1116_){
_start:
{
lean_object* v___y_1118_; uint8_t v___x_1122_; 
v___x_1122_ = lean_usize_dec_eq(v_i_1114_, v_stop_1115_);
if (v___x_1122_ == 0)
{
lean_object* v___x_1123_; uint8_t v___x_1124_; 
v___x_1123_ = lean_array_uget_borrowed(v_as_1113_, v_i_1114_);
v___x_1124_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v___x_1123_, v___y_1112_);
if (v___x_1124_ == 0)
{
lean_object* v___x_1125_; 
lean_inc(v___x_1123_);
v___x_1125_ = lean_array_push(v_b_1116_, v___x_1123_);
v___y_1118_ = v___x_1125_;
goto v___jp_1117_;
}
else
{
v___y_1118_ = v_b_1116_;
goto v___jp_1117_;
}
}
else
{
return v_b_1116_;
}
v___jp_1117_:
{
size_t v___x_1119_; size_t v___x_1120_; 
v___x_1119_ = ((size_t)1ULL);
v___x_1120_ = lean_usize_add(v_i_1114_, v___x_1119_);
v_i_1114_ = v___x_1120_;
v_b_1116_ = v___y_1118_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__5___boxed(lean_object* v___y_1126_, lean_object* v_as_1127_, lean_object* v_i_1128_, lean_object* v_stop_1129_, lean_object* v_b_1130_){
_start:
{
size_t v_i_boxed_1131_; size_t v_stop_boxed_1132_; lean_object* v_res_1133_; 
v_i_boxed_1131_ = lean_unbox_usize(v_i_1128_);
lean_dec(v_i_1128_);
v_stop_boxed_1132_ = lean_unbox_usize(v_stop_1129_);
lean_dec(v_stop_1129_);
v_res_1133_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__5(v___y_1126_, v_as_1127_, v_i_boxed_1131_, v_stop_boxed_1132_, v_b_1130_);
lean_dec_ref(v_as_1127_);
lean_dec(v___y_1126_);
return v_res_1133_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4_spec__4(size_t v_sz_1134_, size_t v_i_1135_, lean_object* v_bs_1136_){
_start:
{
uint8_t v___x_1137_; 
v___x_1137_ = lean_usize_dec_lt(v_i_1135_, v_sz_1134_);
if (v___x_1137_ == 0)
{
lean_object* v___x_1138_; 
v___x_1138_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1138_, 0, v_bs_1136_);
return v___x_1138_;
}
else
{
lean_object* v_v_1139_; lean_object* v___x_1140_; 
v_v_1139_ = lean_array_uget_borrowed(v_bs_1136_, v_i_1135_);
lean_inc(v_v_1139_);
v___x_1140_ = l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4(v_v_1139_);
if (lean_obj_tag(v___x_1140_) == 0)
{
lean_object* v_a_1141_; lean_object* v___x_1143_; uint8_t v_isShared_1144_; uint8_t v_isSharedCheck_1148_; 
lean_dec_ref(v_bs_1136_);
v_a_1141_ = lean_ctor_get(v___x_1140_, 0);
v_isSharedCheck_1148_ = !lean_is_exclusive(v___x_1140_);
if (v_isSharedCheck_1148_ == 0)
{
v___x_1143_ = v___x_1140_;
v_isShared_1144_ = v_isSharedCheck_1148_;
goto v_resetjp_1142_;
}
else
{
lean_inc(v_a_1141_);
lean_dec(v___x_1140_);
v___x_1143_ = lean_box(0);
v_isShared_1144_ = v_isSharedCheck_1148_;
goto v_resetjp_1142_;
}
v_resetjp_1142_:
{
lean_object* v___x_1146_; 
if (v_isShared_1144_ == 0)
{
v___x_1146_ = v___x_1143_;
goto v_reusejp_1145_;
}
else
{
lean_object* v_reuseFailAlloc_1147_; 
v_reuseFailAlloc_1147_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1147_, 0, v_a_1141_);
v___x_1146_ = v_reuseFailAlloc_1147_;
goto v_reusejp_1145_;
}
v_reusejp_1145_:
{
return v___x_1146_;
}
}
}
else
{
lean_object* v_a_1149_; lean_object* v___x_1150_; lean_object* v_bs_x27_1151_; size_t v___x_1152_; size_t v___x_1153_; lean_object* v___x_1154_; 
v_a_1149_ = lean_ctor_get(v___x_1140_, 0);
lean_inc(v_a_1149_);
lean_dec_ref_known(v___x_1140_, 1);
v___x_1150_ = lean_unsigned_to_nat(0u);
v_bs_x27_1151_ = lean_array_uset(v_bs_1136_, v_i_1135_, v___x_1150_);
v___x_1152_ = ((size_t)1ULL);
v___x_1153_ = lean_usize_add(v_i_1135_, v___x_1152_);
v___x_1154_ = lean_array_uset(v_bs_x27_1151_, v_i_1135_, v_a_1149_);
v_i_1135_ = v___x_1153_;
v_bs_1136_ = v___x_1154_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4_spec__4___boxed(lean_object* v_sz_1156_, lean_object* v_i_1157_, lean_object* v_bs_1158_){
_start:
{
size_t v_sz_boxed_1159_; size_t v_i_boxed_1160_; lean_object* v_res_1161_; 
v_sz_boxed_1159_ = lean_unbox_usize(v_sz_1156_);
lean_dec(v_sz_1156_);
v_i_boxed_1160_ = lean_unbox_usize(v_i_1157_);
lean_dec(v_i_1157_);
v_res_1161_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4_spec__4(v_sz_boxed_1159_, v_i_boxed_1160_, v_bs_1158_);
return v_res_1161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4(lean_object* v_x_1162_){
_start:
{
if (lean_obj_tag(v_x_1162_) == 4)
{
lean_object* v_elems_1163_; size_t v_sz_1164_; size_t v___x_1165_; lean_object* v___x_1166_; 
v_elems_1163_ = lean_ctor_get(v_x_1162_, 0);
lean_inc_ref(v_elems_1163_);
lean_dec_ref_known(v_x_1162_, 1);
v_sz_1164_ = lean_array_size(v_elems_1163_);
v___x_1165_ = ((size_t)0ULL);
v___x_1166_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4_spec__4(v_sz_1164_, v___x_1165_, v_elems_1163_);
return v___x_1166_;
}
else
{
lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; 
v___x_1167_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__0));
v___x_1168_ = lean_unsigned_to_nat(80u);
v___x_1169_ = l_Lean_Json_pretty(v_x_1162_, v___x_1168_);
v___x_1170_ = lean_string_append(v___x_1167_, v___x_1169_);
lean_dec_ref(v___x_1169_);
v___x_1171_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_CollectAxioms_instFromJsonRequest_fromJson_spec__2_spec__4___closed__1));
v___x_1172_ = lean_string_append(v___x_1170_, v___x_1171_);
v___x_1173_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1173_, 0, v___x_1172_);
return v___x_1173_;
}
}
}
static lean_object* _init_l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__7(void){
_start:
{
lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; 
v___x_1184_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__4));
v___x_1185_ = lean_unsigned_to_nat(4u);
v___x_1186_ = lean_mk_empty_array_with_capacity(v___x_1185_);
v___x_1187_ = lean_array_push(v___x_1186_, v___x_1184_);
return v___x_1187_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported(lean_object* v_env_1196_, lean_object* v_fileName_1197_, uint8_t v_inServer_1198_, lean_object* v_consts_1199_){
_start:
{
lean_object* v_cached_1202_; lean_object* v___y_1213_; lean_object* v___y_1214_; lean_object* v___x_1218_; lean_object* v_imports_1219_; lean_object* v___x_1220_; lean_object* v___y_1222_; lean_object* v___y_1223_; lean_object* v___y_1224_; lean_object* v___y_1225_; lean_object* v___y_1226_; lean_object* v___x_1271_; lean_object* v___y_1273_; uint8_t v___y_1274_; lean_object* v___y_1275_; uint8_t v___y_1352_; lean_object* v___y_1353_; lean_object* v_fst_1364_; lean_object* v_snd_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; uint8_t v___x_1368_; 
v___x_1218_ = l_Lean_Environment_header(v_env_1196_);
v_imports_1219_ = lean_ctor_get(v___x_1218_, 1);
lean_inc_ref(v_imports_1219_);
lean_dec_ref(v___x_1218_);
v___x_1220_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolvedRef;
v___x_1271_ = lean_st_ref_get(v___x_1220_);
v_fst_1364_ = lean_ctor_get(v___x_1271_, 0);
lean_inc(v_fst_1364_);
v_snd_1365_ = lean_ctor_get(v___x_1271_, 1);
lean_inc(v_snd_1365_);
lean_dec(v___x_1271_);
v___x_1366_ = lean_array_get_size(v_fst_1364_);
v___x_1367_ = lean_array_get_size(v_imports_1219_);
v___x_1368_ = lean_nat_dec_eq(v___x_1366_, v___x_1367_);
if (v___x_1368_ == 0)
{
lean_dec(v_snd_1365_);
lean_dec(v_fst_1364_);
goto v___jp_1361_;
}
else
{
uint8_t v___x_1369_; 
v___x_1369_ = l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6___redArg(v_fst_1364_, v_imports_1219_, v___x_1366_);
lean_dec(v_fst_1364_);
if (v___x_1369_ == 0)
{
lean_dec(v_snd_1365_);
goto v___jp_1361_;
}
else
{
v___y_1352_ = v___x_1368_;
v___y_1353_ = v_snd_1365_;
goto v___jp_1351_;
}
}
v___jp_1201_:
{
lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; uint8_t v___x_1206_; 
v___x_1203_ = lean_unsigned_to_nat(0u);
v___x_1204_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__0));
v___x_1205_ = lean_array_get_size(v_consts_1199_);
v___x_1206_ = lean_nat_dec_lt(v___x_1203_, v___x_1205_);
if (v___x_1206_ == 0)
{
lean_object* v___x_1207_; 
lean_dec(v_cached_1202_);
v___x_1207_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1207_, 0, v___x_1204_);
return v___x_1207_;
}
else
{
size_t v___x_1208_; size_t v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; 
v___x_1208_ = ((size_t)0ULL);
v___x_1209_ = lean_usize_of_nat(v___x_1205_);
v___x_1210_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__1(v_cached_1202_, v_consts_1199_, v___x_1208_, v___x_1209_, v___x_1204_);
lean_dec(v_cached_1202_);
v___x_1211_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1211_, 0, v___x_1210_);
return v___x_1211_;
}
}
v___jp_1212_:
{
lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; 
lean_inc_ref(v___y_1213_);
v___x_1215_ = lean_string_append(v___y_1213_, v___y_1214_);
v___x_1216_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_1216_, 0, v___x_1215_);
v___x_1217_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1217_, 0, v___x_1216_);
return v___x_1217_;
}
v___jp_1221_:
{
lean_object* v___x_1227_; 
v___x_1227_ = l_IO_ofExcept___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__2___redArg(v___y_1226_);
if (lean_obj_tag(v___x_1227_) == 0)
{
lean_object* v_a_1228_; lean_object* v___x_1230_; uint8_t v_isShared_1231_; uint8_t v_isSharedCheck_1262_; 
v_a_1228_ = lean_ctor_get(v___x_1227_, 0);
v_isSharedCheck_1262_ = !lean_is_exclusive(v___x_1227_);
if (v_isSharedCheck_1262_ == 0)
{
v___x_1230_ = v___x_1227_;
v_isShared_1231_ = v_isSharedCheck_1262_;
goto v_resetjp_1229_;
}
else
{
lean_inc(v_a_1228_);
lean_dec(v___x_1227_);
v___x_1230_ = lean_box(0);
v_isShared_1231_ = v_isSharedCheck_1262_;
goto v_resetjp_1229_;
}
v_resetjp_1229_:
{
lean_object* v___x_1232_; uint8_t v___x_1233_; 
v___x_1232_ = lean_array_get_size(v_a_1228_);
v___x_1233_ = lean_nat_dec_eq(v___x_1232_, v___y_1224_);
lean_dec(v___y_1224_);
if (v___x_1233_ == 0)
{
lean_object* v___x_1234_; lean_object* v___x_1236_; 
lean_dec(v_a_1228_);
lean_dec(v___y_1225_);
lean_dec_ref(v___y_1223_);
lean_dec(v___y_1222_);
lean_dec_ref(v_imports_1219_);
v___x_1234_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__2));
if (v_isShared_1231_ == 0)
{
lean_ctor_set_tag(v___x_1230_, 1);
lean_ctor_set(v___x_1230_, 0, v___x_1234_);
v___x_1236_ = v___x_1230_;
goto v_reusejp_1235_;
}
else
{
lean_object* v_reuseFailAlloc_1237_; 
v_reuseFailAlloc_1237_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1237_, 0, v___x_1234_);
v___x_1236_ = v_reuseFailAlloc_1237_;
goto v_reusejp_1235_;
}
v_reusejp_1235_:
{
return v___x_1236_;
}
}
else
{
lean_object* v___x_1238_; lean_object* v___x_1239_; size_t v_sz_1240_; size_t v___x_1241_; lean_object* v___x_1242_; 
lean_del_object(v___x_1230_);
v___x_1238_ = l_Array_toSubarray___redArg(v_a_1228_, v___y_1222_, v___x_1232_);
v___x_1239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1239_, 0, v___y_1225_);
lean_ctor_set(v___x_1239_, 1, v___x_1238_);
v_sz_1240_ = lean_array_size(v___y_1223_);
v___x_1241_ = ((size_t)0ULL);
v___x_1242_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__3(v___y_1223_, v_sz_1240_, v___x_1241_, v___x_1239_);
lean_dec_ref(v___y_1223_);
if (lean_obj_tag(v___x_1242_) == 0)
{
lean_object* v_a_1243_; lean_object* v_fst_1244_; lean_object* v___x_1246_; uint8_t v_isShared_1247_; uint8_t v_isSharedCheck_1252_; 
v_a_1243_ = lean_ctor_get(v___x_1242_, 0);
lean_inc(v_a_1243_);
lean_dec_ref_known(v___x_1242_, 1);
v_fst_1244_ = lean_ctor_get(v_a_1243_, 0);
v_isSharedCheck_1252_ = !lean_is_exclusive(v_a_1243_);
if (v_isSharedCheck_1252_ == 0)
{
lean_object* v_unused_1253_; 
v_unused_1253_ = lean_ctor_get(v_a_1243_, 1);
lean_dec(v_unused_1253_);
v___x_1246_ = v_a_1243_;
v_isShared_1247_ = v_isSharedCheck_1252_;
goto v_resetjp_1245_;
}
else
{
lean_inc(v_fst_1244_);
lean_dec(v_a_1243_);
v___x_1246_ = lean_box(0);
v_isShared_1247_ = v_isSharedCheck_1252_;
goto v_resetjp_1245_;
}
v_resetjp_1245_:
{
lean_object* v___x_1249_; 
lean_inc(v_fst_1244_);
if (v_isShared_1247_ == 0)
{
lean_ctor_set(v___x_1246_, 1, v_fst_1244_);
lean_ctor_set(v___x_1246_, 0, v_imports_1219_);
v___x_1249_ = v___x_1246_;
goto v_reusejp_1248_;
}
else
{
lean_object* v_reuseFailAlloc_1251_; 
v_reuseFailAlloc_1251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1251_, 0, v_imports_1219_);
lean_ctor_set(v_reuseFailAlloc_1251_, 1, v_fst_1244_);
v___x_1249_ = v_reuseFailAlloc_1251_;
goto v_reusejp_1248_;
}
v_reusejp_1248_:
{
lean_object* v___x_1250_; 
v___x_1250_ = lean_st_ref_swap(v___x_1220_, v___x_1249_);
lean_dec(v___x_1250_);
v_cached_1202_ = v_fst_1244_;
goto v___jp_1201_;
}
}
}
else
{
lean_object* v_a_1254_; lean_object* v___x_1256_; uint8_t v_isShared_1257_; uint8_t v_isSharedCheck_1261_; 
lean_dec_ref(v_imports_1219_);
v_a_1254_ = lean_ctor_get(v___x_1242_, 0);
v_isSharedCheck_1261_ = !lean_is_exclusive(v___x_1242_);
if (v_isSharedCheck_1261_ == 0)
{
v___x_1256_ = v___x_1242_;
v_isShared_1257_ = v_isSharedCheck_1261_;
goto v_resetjp_1255_;
}
else
{
lean_inc(v_a_1254_);
lean_dec(v___x_1242_);
v___x_1256_ = lean_box(0);
v_isShared_1257_ = v_isSharedCheck_1261_;
goto v_resetjp_1255_;
}
v_resetjp_1255_:
{
lean_object* v___x_1259_; 
if (v_isShared_1257_ == 0)
{
v___x_1259_ = v___x_1256_;
goto v_reusejp_1258_;
}
else
{
lean_object* v_reuseFailAlloc_1260_; 
v_reuseFailAlloc_1260_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1260_, 0, v_a_1254_);
v___x_1259_ = v_reuseFailAlloc_1260_;
goto v_reusejp_1258_;
}
v_reusejp_1258_:
{
return v___x_1259_;
}
}
}
}
}
}
else
{
lean_object* v_a_1263_; lean_object* v___x_1265_; uint8_t v_isShared_1266_; uint8_t v_isSharedCheck_1270_; 
lean_dec(v___y_1225_);
lean_dec(v___y_1224_);
lean_dec_ref(v___y_1223_);
lean_dec(v___y_1222_);
lean_dec_ref(v_imports_1219_);
v_a_1263_ = lean_ctor_get(v___x_1227_, 0);
v_isSharedCheck_1270_ = !lean_is_exclusive(v___x_1227_);
if (v_isSharedCheck_1270_ == 0)
{
v___x_1265_ = v___x_1227_;
v_isShared_1266_ = v_isSharedCheck_1270_;
goto v_resetjp_1264_;
}
else
{
lean_inc(v_a_1263_);
lean_dec(v___x_1227_);
v___x_1265_ = lean_box(0);
v_isShared_1266_ = v_isSharedCheck_1270_;
goto v_resetjp_1264_;
}
v_resetjp_1264_:
{
lean_object* v___x_1268_; 
if (v_isShared_1266_ == 0)
{
v___x_1268_ = v___x_1265_;
goto v_reusejp_1267_;
}
else
{
lean_object* v_reuseFailAlloc_1269_; 
v_reuseFailAlloc_1269_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1269_, 0, v_a_1263_);
v___x_1268_ = v_reuseFailAlloc_1269_;
goto v_reusejp_1267_;
}
v_reusejp_1267_:
{
return v___x_1268_;
}
}
}
}
v___jp_1272_:
{
lean_object* v___x_1276_; lean_object* v___x_1277_; uint8_t v___x_1278_; 
v___x_1276_ = lean_array_get_size(v___y_1275_);
v___x_1277_ = lean_unsigned_to_nat(0u);
v___x_1278_ = lean_nat_dec_eq(v___x_1276_, v___x_1277_);
if (v___x_1278_ == 0)
{
lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; 
v___x_1279_ = l_Lean_searchPathRef;
v___x_1280_ = lean_st_ref_get(v___x_1279_);
v___x_1281_ = lean_array_mk(v___x_1280_);
lean_inc_ref(v___y_1275_);
lean_inc_ref(v_imports_1219_);
v___x_1282_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1282_, 0, v_imports_1219_);
lean_ctor_set(v___x_1282_, 1, v___x_1281_);
lean_ctor_set(v___x_1282_, 2, v___y_1275_);
v___x_1283_ = l_Lean_determineLakePath();
if (lean_obj_tag(v___x_1283_) == 0)
{
lean_object* v_a_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; 
v_a_1284_ = lean_ctor_get(v___x_1283_, 0);
lean_inc(v_a_1284_);
lean_dec_ref_known(v___x_1283_, 1);
v___x_1285_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__3));
v___x_1286_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__5));
v___x_1287_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__6));
v___x_1288_ = lean_obj_once(&l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__7, &l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__7_once, _init_l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__7);
v___x_1289_ = lean_array_push(v___x_1288_, v_fileName_1197_);
v___x_1290_ = lean_array_push(v___x_1289_, v___x_1286_);
v___x_1291_ = lean_array_push(v___x_1290_, v___x_1287_);
v___x_1292_ = lean_box(0);
v___x_1293_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__8));
v___x_1294_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_1294_, 0, v___x_1285_);
lean_ctor_set(v___x_1294_, 1, v_a_1284_);
lean_ctor_set(v___x_1294_, 2, v___x_1291_);
lean_ctor_set(v___x_1294_, 3, v___x_1292_);
lean_ctor_set(v___x_1294_, 4, v___x_1293_);
lean_ctor_set_uint8(v___x_1294_, sizeof(void*)*5, v___y_1274_);
lean_ctor_set_uint8(v___x_1294_, sizeof(void*)*5 + 1, v___x_1278_);
v___x_1295_ = l_Lean_CollectAxioms_instToJsonRequest_toJson(v___x_1282_);
v___x_1296_ = l_Lean_Json_compress(v___x_1295_);
v___x_1297_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__9));
v___x_1298_ = lean_string_append(v___x_1296_, v___x_1297_);
v___x_1299_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1299_, 0, v___x_1298_);
v___x_1300_ = l_IO_Process_output(v___x_1294_, v___x_1299_);
if (lean_obj_tag(v___x_1300_) == 0)
{
lean_object* v_a_1301_; lean_object* v___x_1303_; uint8_t v_isShared_1304_; uint8_t v_isSharedCheck_1334_; 
v_a_1301_ = lean_ctor_get(v___x_1300_, 0);
v_isSharedCheck_1334_ = !lean_is_exclusive(v___x_1300_);
if (v_isSharedCheck_1334_ == 0)
{
v___x_1303_ = v___x_1300_;
v_isShared_1304_ = v_isSharedCheck_1334_;
goto v_resetjp_1302_;
}
else
{
lean_inc(v_a_1301_);
lean_dec(v___x_1300_);
v___x_1303_ = lean_box(0);
v_isShared_1304_ = v_isSharedCheck_1334_;
goto v_resetjp_1302_;
}
v_resetjp_1302_:
{
uint32_t v_exitCode_1305_; lean_object* v_stdout_1306_; lean_object* v_stderr_1307_; uint32_t v___x_1308_; uint8_t v___x_1309_; 
v_exitCode_1305_ = lean_ctor_get_uint32(v_a_1301_, sizeof(void*)*2);
v_stdout_1306_ = lean_ctor_get(v_a_1301_, 0);
lean_inc_ref(v_stdout_1306_);
v_stderr_1307_ = lean_ctor_get(v_a_1301_, 1);
lean_inc_ref(v_stderr_1307_);
lean_dec(v_a_1301_);
v___x_1308_ = 0;
v___x_1309_ = lean_uint32_dec_eq(v_exitCode_1305_, v___x_1308_);
if (v___x_1309_ == 0)
{
uint32_t v___x_1310_; uint8_t v___x_1311_; 
lean_dec_ref(v_stdout_1306_);
lean_dec_ref(v___y_1275_);
lean_dec(v___y_1273_);
lean_dec_ref(v_imports_1219_);
v___x_1310_ = 3;
v___x_1311_ = lean_uint32_dec_eq(v_exitCode_1305_, v___x_1310_);
if (v___x_1311_ == 0)
{
lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1318_; 
v___x_1312_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__10));
v___x_1313_ = lean_string_append(v___x_1312_, v_stderr_1307_);
lean_dec_ref(v_stderr_1307_);
v___x_1314_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__11));
v___x_1315_ = lean_string_append(v___x_1313_, v___x_1314_);
v___x_1316_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_1316_, 0, v___x_1315_);
if (v_isShared_1304_ == 0)
{
lean_ctor_set_tag(v___x_1303_, 1);
lean_ctor_set(v___x_1303_, 0, v___x_1316_);
v___x_1318_ = v___x_1303_;
goto v_reusejp_1317_;
}
else
{
lean_object* v_reuseFailAlloc_1319_; 
v_reuseFailAlloc_1319_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1319_, 0, v___x_1316_);
v___x_1318_ = v_reuseFailAlloc_1319_;
goto v_reusejp_1317_;
}
v_reusejp_1317_:
{
return v___x_1318_;
}
}
else
{
lean_object* v___x_1320_; 
lean_dec_ref(v_stderr_1307_);
lean_del_object(v___x_1303_);
v___x_1320_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__12));
if (v_inServer_1198_ == 0)
{
lean_object* v___x_1321_; 
v___x_1321_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__13));
v___y_1213_ = v___x_1320_;
v___y_1214_ = v___x_1321_;
goto v___jp_1212_;
}
else
{
lean_object* v___x_1322_; 
v___x_1322_ = ((lean_object*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___closed__14));
v___y_1213_ = v___x_1320_;
v___y_1214_ = v___x_1322_;
goto v___jp_1212_;
}
}
}
else
{
lean_object* v___x_1323_; 
lean_dec_ref(v_stderr_1307_);
lean_del_object(v___x_1303_);
v___x_1323_ = l_Lean_Json_parse(v_stdout_1306_);
if (lean_obj_tag(v___x_1323_) == 0)
{
lean_object* v_a_1324_; lean_object* v___x_1326_; uint8_t v_isShared_1327_; uint8_t v_isSharedCheck_1331_; 
v_a_1324_ = lean_ctor_get(v___x_1323_, 0);
v_isSharedCheck_1331_ = !lean_is_exclusive(v___x_1323_);
if (v_isSharedCheck_1331_ == 0)
{
v___x_1326_ = v___x_1323_;
v_isShared_1327_ = v_isSharedCheck_1331_;
goto v_resetjp_1325_;
}
else
{
lean_inc(v_a_1324_);
lean_dec(v___x_1323_);
v___x_1326_ = lean_box(0);
v_isShared_1327_ = v_isSharedCheck_1331_;
goto v_resetjp_1325_;
}
v_resetjp_1325_:
{
lean_object* v___x_1329_; 
if (v_isShared_1327_ == 0)
{
v___x_1329_ = v___x_1326_;
goto v_reusejp_1328_;
}
else
{
lean_object* v_reuseFailAlloc_1330_; 
v_reuseFailAlloc_1330_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1330_, 0, v_a_1324_);
v___x_1329_ = v_reuseFailAlloc_1330_;
goto v_reusejp_1328_;
}
v_reusejp_1328_:
{
v___y_1222_ = v___x_1277_;
v___y_1223_ = v___y_1275_;
v___y_1224_ = v___x_1276_;
v___y_1225_ = v___y_1273_;
v___y_1226_ = v___x_1329_;
goto v___jp_1221_;
}
}
}
else
{
lean_object* v_a_1332_; lean_object* v___x_1333_; 
v_a_1332_ = lean_ctor_get(v___x_1323_, 0);
lean_inc(v_a_1332_);
lean_dec_ref_known(v___x_1323_, 1);
v___x_1333_ = l_Lean_Array_fromJson_x3f___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__4(v_a_1332_);
v___y_1222_ = v___x_1277_;
v___y_1223_ = v___y_1275_;
v___y_1224_ = v___x_1276_;
v___y_1225_ = v___y_1273_;
v___y_1226_ = v___x_1333_;
goto v___jp_1221_;
}
}
}
}
else
{
lean_object* v_a_1335_; lean_object* v___x_1337_; uint8_t v_isShared_1338_; uint8_t v_isSharedCheck_1342_; 
lean_dec_ref(v___y_1275_);
lean_dec(v___y_1273_);
lean_dec_ref(v_imports_1219_);
v_a_1335_ = lean_ctor_get(v___x_1300_, 0);
v_isSharedCheck_1342_ = !lean_is_exclusive(v___x_1300_);
if (v_isSharedCheck_1342_ == 0)
{
v___x_1337_ = v___x_1300_;
v_isShared_1338_ = v_isSharedCheck_1342_;
goto v_resetjp_1336_;
}
else
{
lean_inc(v_a_1335_);
lean_dec(v___x_1300_);
v___x_1337_ = lean_box(0);
v_isShared_1338_ = v_isSharedCheck_1342_;
goto v_resetjp_1336_;
}
v_resetjp_1336_:
{
lean_object* v___x_1340_; 
if (v_isShared_1338_ == 0)
{
v___x_1340_ = v___x_1337_;
goto v_reusejp_1339_;
}
else
{
lean_object* v_reuseFailAlloc_1341_; 
v_reuseFailAlloc_1341_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1341_, 0, v_a_1335_);
v___x_1340_ = v_reuseFailAlloc_1341_;
goto v_reusejp_1339_;
}
v_reusejp_1339_:
{
return v___x_1340_;
}
}
}
}
else
{
lean_object* v_a_1343_; lean_object* v___x_1345_; uint8_t v_isShared_1346_; uint8_t v_isSharedCheck_1350_; 
lean_dec_ref_known(v___x_1282_, 3);
lean_dec_ref(v___y_1275_);
lean_dec(v___y_1273_);
lean_dec_ref(v_imports_1219_);
lean_dec_ref(v_fileName_1197_);
v_a_1343_ = lean_ctor_get(v___x_1283_, 0);
v_isSharedCheck_1350_ = !lean_is_exclusive(v___x_1283_);
if (v_isSharedCheck_1350_ == 0)
{
v___x_1345_ = v___x_1283_;
v_isShared_1346_ = v_isSharedCheck_1350_;
goto v_resetjp_1344_;
}
else
{
lean_inc(v_a_1343_);
lean_dec(v___x_1283_);
v___x_1345_ = lean_box(0);
v_isShared_1346_ = v_isSharedCheck_1350_;
goto v_resetjp_1344_;
}
v_resetjp_1344_:
{
lean_object* v___x_1348_; 
if (v_isShared_1346_ == 0)
{
v___x_1348_ = v___x_1345_;
goto v_reusejp_1347_;
}
else
{
lean_object* v_reuseFailAlloc_1349_; 
v_reuseFailAlloc_1349_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1349_, 0, v_a_1343_);
v___x_1348_ = v_reuseFailAlloc_1349_;
goto v_reusejp_1347_;
}
v_reusejp_1347_:
{
return v___x_1348_;
}
}
}
}
else
{
lean_dec_ref(v___y_1275_);
lean_dec_ref(v_imports_1219_);
lean_dec_ref(v_fileName_1197_);
v_cached_1202_ = v___y_1273_;
goto v___jp_1201_;
}
}
v___jp_1351_:
{
lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; uint8_t v___x_1357_; 
v___x_1354_ = lean_unsigned_to_nat(0u);
v___x_1355_ = lean_array_get_size(v_consts_1199_);
v___x_1356_ = ((lean_object*)(l_Lean_instInhabitedCollectedAxioms_default___closed__0));
v___x_1357_ = lean_nat_dec_lt(v___x_1354_, v___x_1355_);
if (v___x_1357_ == 0)
{
v___y_1273_ = v___y_1353_;
v___y_1274_ = v___y_1352_;
v___y_1275_ = v___x_1356_;
goto v___jp_1272_;
}
else
{
size_t v___x_1358_; size_t v___x_1359_; lean_object* v___x_1360_; 
v___x_1358_ = ((size_t)0ULL);
v___x_1359_ = lean_usize_of_nat(v___x_1355_);
v___x_1360_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__5(v___y_1353_, v_consts_1199_, v___x_1358_, v___x_1359_, v___x_1356_);
v___y_1273_ = v___y_1353_;
v___y_1274_ = v___y_1352_;
v___y_1275_ = v___x_1360_;
goto v___jp_1272_;
}
}
v___jp_1361_:
{
uint8_t v___x_1362_; lean_object* v___x_1363_; 
v___x_1362_ = 1;
v___x_1363_ = lean_box(1);
v___y_1352_ = v___x_1362_;
v___y_1353_ = v___x_1363_;
goto v___jp_1351_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___boxed(lean_object* v_env_1370_, lean_object* v_fileName_1371_, lean_object* v_inServer_1372_, lean_object* v_consts_1373_, lean_object* v_a_1374_){
_start:
{
uint8_t v_inServer_boxed_1375_; lean_object* v_res_1376_; 
v_inServer_boxed_1375_ = lean_unbox(v_inServer_1372_);
v_res_1376_ = l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported(v_env_1370_, v_fileName_1371_, v_inServer_boxed_1375_, v_consts_1373_);
lean_dec_ref(v_consts_1373_);
lean_dec_ref(v_env_1370_);
return v_res_1376_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0(lean_object* v_00_u03b4_1377_, lean_object* v_t_1378_, lean_object* v_k_1379_, lean_object* v_fallback_1380_){
_start:
{
lean_object* v___x_1381_; 
v___x_1381_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0___redArg(v_t_1378_, v_k_1379_, v_fallback_1380_);
return v___x_1381_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0___boxed(lean_object* v_00_u03b4_1382_, lean_object* v_t_1383_, lean_object* v_k_1384_, lean_object* v_fallback_1385_){
_start:
{
lean_object* v_res_1386_; 
v_res_1386_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__0(v_00_u03b4_1382_, v_t_1383_, v_k_1384_, v_fallback_1385_);
lean_dec(v_fallback_1385_);
lean_dec(v_k_1384_);
lean_dec(v_t_1383_);
return v_res_1386_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6(lean_object* v_xs_1387_, lean_object* v_ys_1388_, lean_object* v_hsz_1389_, lean_object* v_x_1390_, lean_object* v_x_1391_){
_start:
{
uint8_t v___x_1392_; 
v___x_1392_ = l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6___redArg(v_xs_1387_, v_ys_1388_, v_x_1390_);
return v___x_1392_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6___boxed(lean_object* v_xs_1393_, lean_object* v_ys_1394_, lean_object* v_hsz_1395_, lean_object* v_x_1396_, lean_object* v_x_1397_){
_start:
{
uint8_t v_res_1398_; lean_object* v_r_1399_; 
v_res_1398_ = l_Array_isEqvAux___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported_spec__6(v_xs_1393_, v_ys_1394_, v_hsz_1395_, v_x_1396_, v_x_1397_);
lean_dec_ref(v_ys_1394_);
lean_dec_ref(v_xs_1393_);
v_r_1399_ = lean_box(v_res_1398_);
return v_r_1399_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__0(lean_object* v_e_1401_){
_start:
{
lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; 
v___x_1403_ = ((lean_object*)(l_Lean_collectAxioms___redArg___lam__0___closed__0));
v___x_1404_ = lean_io_error_to_string(v_e_1401_);
v___x_1405_ = lean_string_append(v___x_1403_, v___x_1404_);
lean_dec_ref(v___x_1404_);
v___x_1406_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_1406_, 0, v___x_1405_);
v___x_1407_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1407_, 0, v___x_1406_);
return v___x_1407_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__0___boxed(lean_object* v_e_1408_, lean_object* v___y_1409_){
_start:
{
lean_object* v_res_1410_; 
v_res_1410_ = l_Lean_collectAxioms___redArg___lam__0(v_e_1408_);
return v_res_1410_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__1(lean_object* v_l_1411_, lean_object* v_k_1412_, lean_object* v_x_1413_){
_start:
{
lean_object* v___x_1414_; 
v___x_1414_ = lean_array_push(v_l_1411_, v_k_1412_);
return v___x_1414_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__2(lean_object* v_toPure_1416_, lean_object* v___f_1417_, lean_object* v___f_1418_, lean_object* v_axioms_1419_, lean_object* v___f_1420_, lean_object* v_resolved_1421_){
_start:
{
lean_object* v___y_1423_; lean_object* v___y_1424_; lean_object* v___y_1425_; lean_object* v___y_1426_; lean_object* v___y_1427_; lean_object* v___y_1431_; lean_object* v___y_1432_; lean_object* v___y_1433_; lean_object* v___y_1434_; lean_object* v___y_1435_; lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v___y_1440_; lean_object* v___y_1441_; lean_object* v___y_1452_; lean_object* v___y_1455_; lean_object* v___x_1471_; lean_object* v___f_1472_; lean_object* v___f_1473_; lean_object* v___f_1474_; lean_object* v___f_1475_; lean_object* v___f_1476_; lean_object* v___f_1477_; lean_object* v___f_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; uint8_t v___x_1482_; 
v___x_1437_ = l_Lean_NameSet_empty;
v___x_1438_ = lean_unsigned_to_nat(0u);
v___x_1471_ = lean_array_get_size(v_axioms_1419_);
v___f_1472_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__0));
v___f_1473_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__1));
v___f_1474_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__2));
v___f_1475_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__3));
v___f_1476_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__4));
v___f_1477_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__5));
v___f_1478_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__6));
v___x_1479_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1479_, 0, v___f_1472_);
lean_ctor_set(v___x_1479_, 1, v___f_1473_);
v___x_1480_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1480_, 0, v___x_1479_);
lean_ctor_set(v___x_1480_, 1, v___f_1474_);
lean_ctor_set(v___x_1480_, 2, v___f_1475_);
lean_ctor_set(v___x_1480_, 3, v___f_1476_);
lean_ctor_set(v___x_1480_, 4, v___f_1477_);
v___x_1481_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1481_, 0, v___x_1480_);
lean_ctor_set(v___x_1481_, 1, v___f_1478_);
v___x_1482_ = lean_nat_dec_lt(v___x_1438_, v___x_1471_);
if (v___x_1482_ == 0)
{
lean_dec_ref_known(v___x_1481_, 2);
lean_dec_ref(v___f_1420_);
lean_dec_ref(v_axioms_1419_);
v___y_1455_ = v___x_1437_;
goto v___jp_1454_;
}
else
{
size_t v___x_1483_; size_t v___x_1484_; lean_object* v___x_1485_; 
v___x_1483_ = ((size_t)0ULL);
v___x_1484_ = lean_usize_of_nat(v___x_1471_);
v___x_1485_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1481_, v___f_1420_, v_axioms_1419_, v___x_1483_, v___x_1484_, v___x_1437_);
v___y_1455_ = v___x_1485_;
goto v___jp_1454_;
}
v___jp_1422_:
{
lean_object* v___x_1428_; lean_object* v___x_1429_; 
lean_inc_ref(v___y_1424_);
v___x_1428_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___y_1424_, v___y_1425_, v___y_1423_, v___y_1426_, v___y_1427_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1427_);
lean_dec(v___y_1425_);
v___x_1429_ = lean_apply_2(v_toPure_1416_, lean_box(0), v___x_1428_);
return v___x_1429_;
}
v___jp_1430_:
{
uint8_t v___x_1436_; 
v___x_1436_ = lean_nat_dec_le(v___y_1435_, v___y_1431_);
if (v___x_1436_ == 0)
{
lean_dec(v___y_1431_);
lean_inc(v___y_1435_);
v___y_1423_ = v___y_1433_;
v___y_1424_ = v___y_1432_;
v___y_1425_ = v___y_1434_;
v___y_1426_ = v___y_1435_;
v___y_1427_ = v___y_1435_;
goto v___jp_1422_;
}
else
{
v___y_1423_ = v___y_1433_;
v___y_1424_ = v___y_1432_;
v___y_1425_ = v___y_1434_;
v___y_1426_ = v___y_1435_;
v___y_1427_ = v___y_1431_;
goto v___jp_1422_;
}
}
v___jp_1439_:
{
lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; uint8_t v___x_1445_; 
v___x_1442_ = lean_mk_empty_array_with_capacity(v___y_1441_);
lean_dec(v___y_1441_);
v___x_1443_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_1417_, v___x_1442_, v___y_1440_);
v___x_1444_ = lean_array_get_size(v___x_1443_);
v___x_1445_ = lean_nat_dec_eq(v___x_1444_, v___x_1438_);
if (v___x_1445_ == 0)
{
lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; uint8_t v___x_1449_; 
v___x_1446_ = ((lean_object*)(l_Lean_collectAxioms___redArg___lam__2___closed__0));
v___x_1447_ = lean_unsigned_to_nat(1u);
v___x_1448_ = lean_nat_sub(v___x_1444_, v___x_1447_);
v___x_1449_ = lean_nat_dec_le(v___x_1438_, v___x_1448_);
if (v___x_1449_ == 0)
{
lean_inc(v___x_1448_);
v___y_1431_ = v___x_1448_;
v___y_1432_ = v___x_1446_;
v___y_1433_ = v___x_1443_;
v___y_1434_ = v___x_1444_;
v___y_1435_ = v___x_1448_;
goto v___jp_1430_;
}
else
{
v___y_1431_ = v___x_1448_;
v___y_1432_ = v___x_1446_;
v___y_1433_ = v___x_1443_;
v___y_1434_ = v___x_1444_;
v___y_1435_ = v___x_1438_;
goto v___jp_1430_;
}
}
else
{
lean_object* v___x_1450_; 
v___x_1450_ = lean_apply_2(v_toPure_1416_, lean_box(0), v___x_1443_);
return v___x_1450_;
}
}
v___jp_1451_:
{
if (lean_obj_tag(v___y_1452_) == 0)
{
lean_object* v_size_1453_; 
v_size_1453_ = lean_ctor_get(v___y_1452_, 0);
lean_inc(v_size_1453_);
v___y_1440_ = v___y_1452_;
v___y_1441_ = v_size_1453_;
goto v___jp_1439_;
}
else
{
v___y_1440_ = v___y_1452_;
v___y_1441_ = v___x_1438_;
goto v___jp_1439_;
}
}
v___jp_1454_:
{
lean_object* v___x_1456_; lean_object* v___f_1457_; lean_object* v___f_1458_; lean_object* v___f_1459_; lean_object* v___f_1460_; lean_object* v___f_1461_; lean_object* v___f_1462_; lean_object* v___f_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; uint8_t v___x_1467_; 
v___x_1456_ = lean_array_get_size(v_resolved_1421_);
v___f_1457_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__0));
v___f_1458_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__1));
v___f_1459_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__2));
v___f_1460_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__3));
v___f_1461_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__4));
v___f_1462_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__5));
v___f_1463_ = ((lean_object*)(l_panic___at___00__private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet_spec__0___closed__6));
v___x_1464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1464_, 0, v___f_1457_);
lean_ctor_set(v___x_1464_, 1, v___f_1458_);
v___x_1465_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1465_, 0, v___x_1464_);
lean_ctor_set(v___x_1465_, 1, v___f_1459_);
lean_ctor_set(v___x_1465_, 2, v___f_1460_);
lean_ctor_set(v___x_1465_, 3, v___f_1461_);
lean_ctor_set(v___x_1465_, 4, v___f_1462_);
v___x_1466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1466_, 0, v___x_1465_);
lean_ctor_set(v___x_1466_, 1, v___f_1463_);
v___x_1467_ = lean_nat_dec_lt(v___x_1438_, v___x_1456_);
if (v___x_1467_ == 0)
{
lean_dec_ref_known(v___x_1466_, 2);
lean_dec_ref(v_resolved_1421_);
lean_dec_ref(v___f_1418_);
v___y_1452_ = v___y_1455_;
goto v___jp_1451_;
}
else
{
size_t v___x_1468_; size_t v___x_1469_; lean_object* v___x_1470_; 
v___x_1468_ = ((size_t)0ULL);
v___x_1469_ = lean_usize_of_nat(v___x_1456_);
v___x_1470_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1466_, v___f_1418_, v_resolved_1421_, v___x_1468_, v___x_1469_, v___y_1455_);
v___y_1452_ = v___x_1470_;
goto v___jp_1451_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__3(lean_object* v___x_1486_, lean_object* v_env_1487_, lean_object* v_fileName_1488_, lean_object* v_unresolved_1489_, lean_object* v___f_1490_, lean_object* v_inst_1491_, lean_object* v_toBind_1492_, lean_object* v___f_1493_, lean_object* v_____do__lift_1494_){
_start:
{
lean_object* v___x_1495_; lean_object* v_inServer_1496_; lean_object* v___x_1497_; lean_object* v_this_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; 
v___x_1495_ = l_Lean_Elab_inServer;
v_inServer_1496_ = l_Lean_Option_get___redArg(v___x_1486_, v_____do__lift_1494_, v___x_1495_);
v___x_1497_ = lean_alloc_closure((void*)(l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_resolveImported___boxed), 5, 4);
lean_closure_set(v___x_1497_, 0, v_env_1487_);
lean_closure_set(v___x_1497_, 1, v_fileName_1488_);
lean_closure_set(v___x_1497_, 2, v_inServer_1496_);
lean_closure_set(v___x_1497_, 3, v_unresolved_1489_);
v_this_1498_ = lean_alloc_closure((void*)(l_instMonadExceptOfEIO___aux__3___boxed), 5, 4);
lean_closure_set(v_this_1498_, 0, lean_box(0));
lean_closure_set(v_this_1498_, 1, lean_box(0));
lean_closure_set(v_this_1498_, 2, v___x_1497_);
lean_closure_set(v_this_1498_, 3, v___f_1490_);
v___x_1499_ = lean_apply_2(v_inst_1491_, lean_box(0), v_this_1498_);
v___x_1500_ = lean_apply_4(v_toBind_1492_, lean_box(0), lean_box(0), v___x_1499_, v___f_1493_);
return v___x_1500_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__3___boxed(lean_object* v___x_1501_, lean_object* v_env_1502_, lean_object* v_fileName_1503_, lean_object* v_unresolved_1504_, lean_object* v___f_1505_, lean_object* v_inst_1506_, lean_object* v_toBind_1507_, lean_object* v___f_1508_, lean_object* v_____do__lift_1509_){
_start:
{
lean_object* v_res_1510_; 
v_res_1510_ = l_Lean_collectAxioms___redArg___lam__3(v___x_1501_, v_env_1502_, v_fileName_1503_, v_unresolved_1504_, v___f_1505_, v_inst_1506_, v_toBind_1507_, v___f_1508_, v_____do__lift_1509_);
lean_dec_ref(v_____do__lift_1509_);
return v_res_1510_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__4(lean_object* v_inst_1511_, lean_object* v___x_1512_, lean_object* v_env_1513_, lean_object* v_unresolved_1514_, lean_object* v___f_1515_, lean_object* v_inst_1516_, lean_object* v_toBind_1517_, lean_object* v___f_1518_, lean_object* v_fileName_1519_){
_start:
{
lean_object* v_getOptions_1520_; lean_object* v___f_1521_; lean_object* v___x_1522_; 
v_getOptions_1520_ = lean_ctor_get(v_inst_1511_, 0);
lean_inc(v_getOptions_1520_);
lean_dec_ref(v_inst_1511_);
lean_inc(v_toBind_1517_);
v___f_1521_ = lean_alloc_closure((void*)(l_Lean_collectAxioms___redArg___lam__3___boxed), 9, 8);
lean_closure_set(v___f_1521_, 0, v___x_1512_);
lean_closure_set(v___f_1521_, 1, v_env_1513_);
lean_closure_set(v___f_1521_, 2, v_fileName_1519_);
lean_closure_set(v___f_1521_, 3, v_unresolved_1514_);
lean_closure_set(v___f_1521_, 4, v___f_1515_);
lean_closure_set(v___f_1521_, 5, v_inst_1516_);
lean_closure_set(v___f_1521_, 6, v_toBind_1517_);
lean_closure_set(v___f_1521_, 7, v___f_1518_);
v___x_1522_ = lean_apply_4(v_toBind_1517_, lean_box(0), lean_box(0), v_getOptions_1520_, v___f_1521_);
return v___x_1522_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__5(lean_object* v_inst_1523_, lean_object* v_inst_1524_, lean_object* v___x_1525_, lean_object* v_unresolved_1526_, lean_object* v___f_1527_, lean_object* v_inst_1528_, lean_object* v_toBind_1529_, lean_object* v___f_1530_, lean_object* v_env_1531_){
_start:
{
lean_object* v_getFileName_1532_; lean_object* v___f_1533_; lean_object* v___x_1534_; 
v_getFileName_1532_ = lean_ctor_get(v_inst_1523_, 2);
lean_inc(v_getFileName_1532_);
lean_dec_ref(v_inst_1523_);
lean_inc(v_toBind_1529_);
v___f_1533_ = lean_alloc_closure((void*)(l_Lean_collectAxioms___redArg___lam__4), 9, 8);
lean_closure_set(v___f_1533_, 0, v_inst_1524_);
lean_closure_set(v___f_1533_, 1, v___x_1525_);
lean_closure_set(v___f_1533_, 2, v_env_1531_);
lean_closure_set(v___f_1533_, 3, v_unresolved_1526_);
lean_closure_set(v___f_1533_, 4, v___f_1527_);
lean_closure_set(v___f_1533_, 5, v_inst_1528_);
lean_closure_set(v___f_1533_, 6, v_toBind_1529_);
lean_closure_set(v___f_1533_, 7, v___f_1530_);
v___x_1534_ = lean_apply_4(v_toBind_1529_, lean_box(0), lean_box(0), v_getFileName_1532_, v___f_1533_);
return v___x_1534_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg___lam__6(lean_object* v_inst_1535_, lean_object* v_toPure_1536_, lean_object* v___f_1537_, lean_object* v___f_1538_, lean_object* v___f_1539_, lean_object* v_inst_1540_, lean_object* v_inst_1541_, lean_object* v___x_1542_, lean_object* v___f_1543_, lean_object* v_inst_1544_, lean_object* v_toBind_1545_, lean_object* v_____x_1546_){
_start:
{
lean_object* v_axioms_1547_; lean_object* v_unresolved_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; uint8_t v___x_1551_; 
v_axioms_1547_ = lean_ctor_get(v_____x_1546_, 0);
lean_inc_ref(v_axioms_1547_);
v_unresolved_1548_ = lean_ctor_get(v_____x_1546_, 1);
lean_inc_ref(v_unresolved_1548_);
lean_dec_ref(v_____x_1546_);
v___x_1549_ = lean_array_get_size(v_unresolved_1548_);
v___x_1550_ = lean_unsigned_to_nat(0u);
v___x_1551_ = lean_nat_dec_eq(v___x_1549_, v___x_1550_);
if (v___x_1551_ == 0)
{
lean_object* v_getEnv_1552_; lean_object* v___f_1553_; lean_object* v___f_1554_; lean_object* v___x_1555_; 
v_getEnv_1552_ = lean_ctor_get(v_inst_1535_, 0);
lean_inc(v_getEnv_1552_);
lean_dec_ref(v_inst_1535_);
v___f_1553_ = lean_alloc_closure((void*)(l_Lean_collectAxioms___redArg___lam__2), 6, 5);
lean_closure_set(v___f_1553_, 0, v_toPure_1536_);
lean_closure_set(v___f_1553_, 1, v___f_1537_);
lean_closure_set(v___f_1553_, 2, v___f_1538_);
lean_closure_set(v___f_1553_, 3, v_axioms_1547_);
lean_closure_set(v___f_1553_, 4, v___f_1539_);
lean_inc(v_toBind_1545_);
v___f_1554_ = lean_alloc_closure((void*)(l_Lean_collectAxioms___redArg___lam__5), 9, 8);
lean_closure_set(v___f_1554_, 0, v_inst_1540_);
lean_closure_set(v___f_1554_, 1, v_inst_1541_);
lean_closure_set(v___f_1554_, 2, v___x_1542_);
lean_closure_set(v___f_1554_, 3, v_unresolved_1548_);
lean_closure_set(v___f_1554_, 4, v___f_1543_);
lean_closure_set(v___f_1554_, 5, v_inst_1544_);
lean_closure_set(v___f_1554_, 6, v_toBind_1545_);
lean_closure_set(v___f_1554_, 7, v___f_1553_);
v___x_1555_ = lean_apply_4(v_toBind_1545_, lean_box(0), lean_box(0), v_getEnv_1552_, v___f_1554_);
return v___x_1555_;
}
else
{
lean_object* v___x_1556_; 
lean_dec_ref(v_unresolved_1548_);
lean_dec(v_toBind_1545_);
lean_dec(v_inst_1544_);
lean_dec_ref(v___f_1543_);
lean_dec_ref(v___x_1542_);
lean_dec_ref(v_inst_1541_);
lean_dec_ref(v_inst_1540_);
lean_dec_ref(v___f_1539_);
lean_dec_ref(v___f_1538_);
lean_dec_ref(v___f_1537_);
lean_dec_ref(v_inst_1535_);
v___x_1556_ = lean_apply_2(v_toPure_1536_, lean_box(0), v_axioms_1547_);
return v___x_1556_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms___redArg(lean_object* v_inst_1560_, lean_object* v_inst_1561_, lean_object* v_inst_1562_, lean_object* v_inst_1563_, lean_object* v_inst_1564_, lean_object* v_constName_1565_){
_start:
{
lean_object* v___x_1566_; lean_object* v_toApplicative_1567_; lean_object* v_toBind_1568_; lean_object* v_toPure_1569_; lean_object* v___f_1570_; lean_object* v___f_1571_; lean_object* v___f_1572_; uint8_t v___x_1573_; lean_object* v___x_1574_; lean_object* v___f_1575_; lean_object* v___x_1576_; 
v___x_1566_ = l_Lean_KVMap_instValueBool;
v_toApplicative_1567_ = lean_ctor_get(v_inst_1560_, 0);
v_toBind_1568_ = lean_ctor_get(v_inst_1560_, 1);
lean_inc_n(v_toBind_1568_, 2);
v_toPure_1569_ = lean_ctor_get(v_toApplicative_1567_, 1);
lean_inc(v_toPure_1569_);
v___f_1570_ = ((lean_object*)(l_Lean_collectAxioms___redArg___closed__0));
v___f_1571_ = ((lean_object*)(l_Lean_collectAxioms___redArg___closed__1));
v___f_1572_ = ((lean_object*)(l_Lean_collectAxioms___redArg___closed__2));
v___x_1573_ = 0;
lean_inc_ref(v_inst_1561_);
v___x_1574_ = l_Lean_collectAxiomsCore___redArg(v_inst_1560_, v_inst_1561_, v_constName_1565_, v___x_1573_);
v___f_1575_ = lean_alloc_closure((void*)(l_Lean_collectAxioms___redArg___lam__6), 12, 11);
lean_closure_set(v___f_1575_, 0, v_inst_1561_);
lean_closure_set(v___f_1575_, 1, v_toPure_1569_);
lean_closure_set(v___f_1575_, 2, v___f_1572_);
lean_closure_set(v___f_1575_, 3, v___f_1571_);
lean_closure_set(v___f_1575_, 4, v___f_1571_);
lean_closure_set(v___f_1575_, 5, v_inst_1562_);
lean_closure_set(v___f_1575_, 6, v_inst_1563_);
lean_closure_set(v___f_1575_, 7, v___x_1566_);
lean_closure_set(v___f_1575_, 8, v___f_1570_);
lean_closure_set(v___f_1575_, 9, v_inst_1564_);
lean_closure_set(v___f_1575_, 10, v_toBind_1568_);
v___x_1576_ = lean_apply_4(v_toBind_1568_, lean_box(0), lean_box(0), v___x_1574_, v___f_1575_);
return v___x_1576_;
}
}
LEAN_EXPORT lean_object* l_Lean_collectAxioms(lean_object* v_m_1577_, lean_object* v_inst_1578_, lean_object* v_inst_1579_, lean_object* v_inst_1580_, lean_object* v_inst_1581_, lean_object* v_inst_1582_, lean_object* v_constName_1583_){
_start:
{
lean_object* v___x_1584_; 
v___x_1584_ = l_Lean_collectAxioms___redArg(v_inst_1578_, v_inst_1579_, v_inst_1580_, v_inst_1581_, v_inst_1582_, v_constName_1583_);
return v___x_1584_;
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
