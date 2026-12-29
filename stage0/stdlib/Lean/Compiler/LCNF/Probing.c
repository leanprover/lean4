// Lean compiler output
// Module: Lean.Compiler.LCNF.Probing
// Imports: public import Lean.Compiler.LCNF.PhaseExt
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
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_toString___redArg(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_addTrace___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Decl_size(uint8_t, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t l_Lean_Name_lt(lean_object*, lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* l_Nat_nextPowerOfTwo(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
extern lean_object* l_Lean_Core_instMonadTraceCoreM;
lean_object* l_StateRefT_x27_lift___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instMonadTraceOfMonadLift___redArg(lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadLift___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Core_instMonadQuotationCoreM;
lean_object* l_StateRefT_x27_instMonadFunctor___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadFunctor___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
lean_object* l_Nat_add___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_Probe_map___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Probe_map___redArg___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1;
static const lean_closure_object l_Lean_Compiler_LCNF_Probe_map___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Probe_map___redArg___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_map___redArg___closed__2_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Probe_map___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Probe_map___redArg___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_map___redArg___closed__3_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Probe_map___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Probe_map___redArg___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_map___redArg___closed__4_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Probe_map___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Probe_map___redArg___closed__5 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_map___redArg___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_map___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_map___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_map___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filter___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filter___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Compiler_LCNF_Probe_filter___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_Probe_filter___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_filter___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_Probe_sorted___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sorted___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sorted___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sorted___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sorted(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sorted___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___lam__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__0_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__1_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__2_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__3_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__4_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__5 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__5_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__6 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__6_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__0_value),((lean_object*)&l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__1_value)}};
static const lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__7 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__7_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__7_value),((lean_object*)&l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__2_value),((lean_object*)&l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__3_value),((lean_object*)&l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__4_value),((lean_object*)&l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__5_value)}};
static const lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__8 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__8_value),((lean_object*)&l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__6_value)}};
static const lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__9 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__9_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__10 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__10_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUnique___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUnique___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUnique___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUnique___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_Probe_countUnique___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_Probe_countUnique___redArg___lam__1, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Probe_countUnique___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_countUnique___redArg___closed__0_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Probe_countUnique___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_Probe_countUnique___redArg___lam__2, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__9_value),((lean_object*)&l_Lean_Compiler_LCNF_Probe_countUnique___redArg___closed__0_value)} };
static const lean_object* l_Lean_Compiler_LCNF_Probe_countUnique___redArg___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_countUnique___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUnique___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUnique___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUnique(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUnique___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUniqueSorted(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUniqueSorted___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go_spec__0(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__1(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Compiler_LCNF_Probe_getLetValues___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_Probe_getLetValues___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_getLetValues___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_getLetValues(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_getLetValues___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go_spec__0(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__1(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Compiler_LCNF_Probe_getJps___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_Probe_getJps___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_getJps___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_getJps(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_getJps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__1(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByLet(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFun_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFun_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByFun(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByFun___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJp_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJp_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByJp(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByJp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFunDecl_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFunDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByFunDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByFunDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByCases_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByCases_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByCases(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByCases___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJmp_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJmp_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByJmp(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByJmp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByReturn_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByReturn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByReturn(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByReturn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByUnreach_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByUnreach_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByUnreach(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByUnreach___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_declNames___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_declNames___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_Probe_declNames___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_Probe_declNames___redArg___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Probe_declNames___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_declNames___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_declNames___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_declNames___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_declNames(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_declNames___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toString___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toString___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toString___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toString___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toString(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toString___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_count___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_count___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_count(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_count___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_Probe_sum___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Nat_add___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Probe_sum___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_sum___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sum___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sum___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sum(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sum___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_tail___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_tail___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_tail(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_tail___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_head___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_head___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_head(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_head___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Compiler"};
static const lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__0_value;
static const lean_string_object l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__2_value;
static const lean_string_object l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "#"};
static const lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadLift___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__0_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_lift___boxed, .m_arity = 6, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__1_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__2;
static lean_once_cell_t l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__3;
static const lean_closure_object l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadFunctor___redArg___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__4_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_instMonadFunctor___aux__1___boxed, .m_arity = 7, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__5 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__5_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__6;
static lean_once_cell_t l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__7;
static const lean_closure_object l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instAddMessageContextCompilerM___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__8 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__8_value;
static const lean_string_object l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "probe"};
static const lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__9 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__9_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__9_value),LEAN_SCALAR_PTR_LITERAL(210, 226, 36, 16, 11, 213, 189, 181)}};
static const lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__10 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__10_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toPass(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toPass___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__0_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(253, 55, 142, 128, 91, 63, 88, 28)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__0_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__0_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__9_value),LEAN_SCALAR_PTR_LITERAL(60, 150, 55, 23, 179, 120, 143, 48)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__0_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__0_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__1_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__1_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__1_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__2_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__1_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__2_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__2_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__3_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__3_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__3_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__4_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__2_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__3_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__4_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__4_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__5_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__4_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(72, 245, 227, 28, 172, 102, 215, 20)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__5_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__5_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__6_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LCNF"};
static const lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__6_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__6_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__7_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__5_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__6_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(225, 25, 15, 1, 146, 18, 87, 58)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__7_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__7_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__8_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Probing"};
static const lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__8_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__8_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__9_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__7_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__8_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(171, 176, 148, 85, 84, 103, 135, 80)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__9_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__9_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__10_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__9_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(22, 95, 52, 82, 201, 93, 155, 160)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__10_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__10_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__11_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__10_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__3_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(191, 135, 77, 48, 10, 193, 107, 167)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__11_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__11_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__12_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__11_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(81, 243, 178, 155, 207, 21, 86, 75)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__12_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__12_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__13_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__12_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__6_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(84, 32, 97, 236, 167, 177, 209, 200)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__13_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__13_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__14_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Probe"};
static const lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__14_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__14_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__15_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__13_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__14_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(221, 220, 56, 107, 178, 130, 195, 235)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__15_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__15_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__16_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__16_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__16_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__17_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__15_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__16_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(212, 198, 238, 95, 73, 174, 204, 216)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__17_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__17_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__18_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__18_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__18_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__19_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__17_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__18_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(253, 160, 124, 63, 130, 135, 193, 8)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__19_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__19_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__20_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__19_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__3_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(8, 79, 181, 134, 106, 79, 240, 31)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__20_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__20_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__21_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__20_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 80, 58, 113, 74, 134, 55, 21)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__21_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__21_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__22_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__21_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__6_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(163, 102, 91, 152, 148, 12, 32, 152)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__22_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__22_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__23_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__22_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__8_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(193, 195, 87, 22, 184, 160, 76, 111)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__23_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__23_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__24_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__24_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__25_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__25_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__25_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__26_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__26_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__27_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__27_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__27_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__28_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__28_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__29_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__29_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2____boxed(lean_object*);
static lean_object* _init_l_Lean_Compiler_LCNF_Probe_map___redArg___closed__0(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = l_instMonadEIO___redArg();
return v___x_1_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1(void){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_map___redArg___closed__0, &l_Lean_Compiler_LCNF_Probe_map___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_Probe_map___redArg___closed__0);
v___x_3_ = l_StateRefT_x27_instMonad___redArg(v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_map___redArg(lean_object* v_f_8_, lean_object* v_data_9_, lean_object* v_a_10_, lean_object* v_a_11_, lean_object* v_a_12_, lean_object* v_a_13_){
_start:
{
lean_object* v___x_15_; lean_object* v_toApplicative_16_; lean_object* v_toFunctor_17_; lean_object* v_toSeq_18_; lean_object* v_toSeqLeft_19_; lean_object* v_toSeqRight_20_; lean_object* v___f_21_; lean_object* v___f_22_; lean_object* v___f_23_; lean_object* v___f_24_; lean_object* v___x_25_; lean_object* v___f_26_; lean_object* v___f_27_; lean_object* v___f_28_; lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v_toApplicative_32_; lean_object* v___x_34_; uint8_t v_isShared_35_; uint8_t v_isSharedCheck_63_; 
v___x_15_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1, &l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1);
v_toApplicative_16_ = lean_ctor_get(v___x_15_, 0);
v_toFunctor_17_ = lean_ctor_get(v_toApplicative_16_, 0);
v_toSeq_18_ = lean_ctor_get(v_toApplicative_16_, 2);
v_toSeqLeft_19_ = lean_ctor_get(v_toApplicative_16_, 3);
v_toSeqRight_20_ = lean_ctor_get(v_toApplicative_16_, 4);
v___f_21_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__2));
v___f_22_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_17_, 2);
v___f_23_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_23_, 0, v_toFunctor_17_);
v___f_24_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_24_, 0, v_toFunctor_17_);
v___x_25_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_25_, 0, v___f_23_);
lean_ctor_set(v___x_25_, 1, v___f_24_);
lean_inc(v_toSeqRight_20_);
v___f_26_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_26_, 0, v_toSeqRight_20_);
lean_inc(v_toSeqLeft_19_);
v___f_27_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_27_, 0, v_toSeqLeft_19_);
lean_inc(v_toSeq_18_);
v___f_28_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_28_, 0, v_toSeq_18_);
v___x_29_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_29_, 0, v___x_25_);
lean_ctor_set(v___x_29_, 1, v___f_21_);
lean_ctor_set(v___x_29_, 2, v___f_28_);
lean_ctor_set(v___x_29_, 3, v___f_27_);
lean_ctor_set(v___x_29_, 4, v___f_26_);
v___x_30_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_30_, 0, v___x_29_);
lean_ctor_set(v___x_30_, 1, v___f_22_);
v___x_31_ = l_StateRefT_x27_instMonad___redArg(v___x_30_);
v_toApplicative_32_ = lean_ctor_get(v___x_31_, 0);
v_isSharedCheck_63_ = !lean_is_exclusive(v___x_31_);
if (v_isSharedCheck_63_ == 0)
{
lean_object* v_unused_64_; 
v_unused_64_ = lean_ctor_get(v___x_31_, 1);
lean_dec(v_unused_64_);
v___x_34_ = v___x_31_;
v_isShared_35_ = v_isSharedCheck_63_;
goto v_resetjp_33_;
}
else
{
lean_inc(v_toApplicative_32_);
lean_dec(v___x_31_);
v___x_34_ = lean_box(0);
v_isShared_35_ = v_isSharedCheck_63_;
goto v_resetjp_33_;
}
v_resetjp_33_:
{
lean_object* v_toFunctor_36_; lean_object* v_toSeq_37_; lean_object* v_toSeqLeft_38_; lean_object* v_toSeqRight_39_; lean_object* v___x_41_; uint8_t v_isShared_42_; uint8_t v_isSharedCheck_61_; 
v_toFunctor_36_ = lean_ctor_get(v_toApplicative_32_, 0);
v_toSeq_37_ = lean_ctor_get(v_toApplicative_32_, 2);
v_toSeqLeft_38_ = lean_ctor_get(v_toApplicative_32_, 3);
v_toSeqRight_39_ = lean_ctor_get(v_toApplicative_32_, 4);
v_isSharedCheck_61_ = !lean_is_exclusive(v_toApplicative_32_);
if (v_isSharedCheck_61_ == 0)
{
lean_object* v_unused_62_; 
v_unused_62_ = lean_ctor_get(v_toApplicative_32_, 1);
lean_dec(v_unused_62_);
v___x_41_ = v_toApplicative_32_;
v_isShared_42_ = v_isSharedCheck_61_;
goto v_resetjp_40_;
}
else
{
lean_inc(v_toSeqRight_39_);
lean_inc(v_toSeqLeft_38_);
lean_inc(v_toSeq_37_);
lean_inc(v_toFunctor_36_);
lean_dec(v_toApplicative_32_);
v___x_41_ = lean_box(0);
v_isShared_42_ = v_isSharedCheck_61_;
goto v_resetjp_40_;
}
v_resetjp_40_:
{
lean_object* v___f_43_; lean_object* v___f_44_; lean_object* v___f_45_; lean_object* v___f_46_; lean_object* v___x_47_; lean_object* v___f_48_; lean_object* v___f_49_; lean_object* v___f_50_; lean_object* v___x_52_; 
v___f_43_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__4));
v___f_44_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__5));
lean_inc_ref(v_toFunctor_36_);
v___f_45_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_45_, 0, v_toFunctor_36_);
v___f_46_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_46_, 0, v_toFunctor_36_);
v___x_47_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_47_, 0, v___f_45_);
lean_ctor_set(v___x_47_, 1, v___f_46_);
v___f_48_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_48_, 0, v_toSeqRight_39_);
v___f_49_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_49_, 0, v_toSeqLeft_38_);
v___f_50_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_50_, 0, v_toSeq_37_);
if (v_isShared_42_ == 0)
{
lean_ctor_set(v___x_41_, 4, v___f_48_);
lean_ctor_set(v___x_41_, 3, v___f_49_);
lean_ctor_set(v___x_41_, 2, v___f_50_);
lean_ctor_set(v___x_41_, 1, v___f_43_);
lean_ctor_set(v___x_41_, 0, v___x_47_);
v___x_52_ = v___x_41_;
goto v_reusejp_51_;
}
else
{
lean_object* v_reuseFailAlloc_60_; 
v_reuseFailAlloc_60_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_60_, 0, v___x_47_);
lean_ctor_set(v_reuseFailAlloc_60_, 1, v___f_43_);
lean_ctor_set(v_reuseFailAlloc_60_, 2, v___f_50_);
lean_ctor_set(v_reuseFailAlloc_60_, 3, v___f_49_);
lean_ctor_set(v_reuseFailAlloc_60_, 4, v___f_48_);
v___x_52_ = v_reuseFailAlloc_60_;
goto v_reusejp_51_;
}
v_reusejp_51_:
{
lean_object* v___x_54_; 
if (v_isShared_35_ == 0)
{
lean_ctor_set(v___x_34_, 1, v___f_44_);
lean_ctor_set(v___x_34_, 0, v___x_52_);
v___x_54_ = v___x_34_;
goto v_reusejp_53_;
}
else
{
lean_object* v_reuseFailAlloc_59_; 
v_reuseFailAlloc_59_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_59_, 0, v___x_52_);
lean_ctor_set(v_reuseFailAlloc_59_, 1, v___f_44_);
v___x_54_ = v_reuseFailAlloc_59_;
goto v_reusejp_53_;
}
v_reusejp_53_:
{
size_t v_sz_55_; size_t v___x_56_; lean_object* v___x_7__overap_57_; lean_object* v___x_58_; 
v_sz_55_ = lean_array_size(v_data_9_);
v___x_56_ = ((size_t)0ULL);
v___x_7__overap_57_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_54_, v_f_8_, v_sz_55_, v___x_56_, v_data_9_);
lean_inc(v_a_13_);
lean_inc_ref(v_a_12_);
lean_inc(v_a_11_);
lean_inc_ref(v_a_10_);
v___x_58_ = lean_apply_5(v___x_7__overap_57_, v_a_10_, v_a_11_, v_a_12_, v_a_13_, lean_box(0));
return v___x_58_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_map___redArg___boxed(lean_object* v_f_65_, lean_object* v_data_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_){
_start:
{
lean_object* v_res_72_; 
v_res_72_ = l_Lean_Compiler_LCNF_Probe_map___redArg(v_f_65_, v_data_66_, v_a_67_, v_a_68_, v_a_69_, v_a_70_);
lean_dec(v_a_70_);
lean_dec_ref(v_a_69_);
lean_dec(v_a_68_);
lean_dec_ref(v_a_67_);
return v_res_72_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_map(lean_object* v_00_u03b1_73_, lean_object* v_00_u03b2_74_, lean_object* v_f_75_, lean_object* v_data_76_, lean_object* v_a_77_, lean_object* v_a_78_, lean_object* v_a_79_, lean_object* v_a_80_){
_start:
{
lean_object* v___x_82_; lean_object* v_toApplicative_83_; lean_object* v_toFunctor_84_; lean_object* v_toSeq_85_; lean_object* v_toSeqLeft_86_; lean_object* v_toSeqRight_87_; lean_object* v___f_88_; lean_object* v___f_89_; lean_object* v___f_90_; lean_object* v___f_91_; lean_object* v___x_92_; lean_object* v___f_93_; lean_object* v___f_94_; lean_object* v___f_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v_toApplicative_99_; lean_object* v___x_101_; uint8_t v_isShared_102_; uint8_t v_isSharedCheck_130_; 
v___x_82_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1, &l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1);
v_toApplicative_83_ = lean_ctor_get(v___x_82_, 0);
v_toFunctor_84_ = lean_ctor_get(v_toApplicative_83_, 0);
v_toSeq_85_ = lean_ctor_get(v_toApplicative_83_, 2);
v_toSeqLeft_86_ = lean_ctor_get(v_toApplicative_83_, 3);
v_toSeqRight_87_ = lean_ctor_get(v_toApplicative_83_, 4);
v___f_88_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__2));
v___f_89_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_84_, 2);
v___f_90_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_90_, 0, v_toFunctor_84_);
v___f_91_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_91_, 0, v_toFunctor_84_);
v___x_92_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_92_, 0, v___f_90_);
lean_ctor_set(v___x_92_, 1, v___f_91_);
lean_inc(v_toSeqRight_87_);
v___f_93_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_93_, 0, v_toSeqRight_87_);
lean_inc(v_toSeqLeft_86_);
v___f_94_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_94_, 0, v_toSeqLeft_86_);
lean_inc(v_toSeq_85_);
v___f_95_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_95_, 0, v_toSeq_85_);
v___x_96_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_96_, 0, v___x_92_);
lean_ctor_set(v___x_96_, 1, v___f_88_);
lean_ctor_set(v___x_96_, 2, v___f_95_);
lean_ctor_set(v___x_96_, 3, v___f_94_);
lean_ctor_set(v___x_96_, 4, v___f_93_);
v___x_97_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_97_, 0, v___x_96_);
lean_ctor_set(v___x_97_, 1, v___f_89_);
v___x_98_ = l_StateRefT_x27_instMonad___redArg(v___x_97_);
v_toApplicative_99_ = lean_ctor_get(v___x_98_, 0);
v_isSharedCheck_130_ = !lean_is_exclusive(v___x_98_);
if (v_isSharedCheck_130_ == 0)
{
lean_object* v_unused_131_; 
v_unused_131_ = lean_ctor_get(v___x_98_, 1);
lean_dec(v_unused_131_);
v___x_101_ = v___x_98_;
v_isShared_102_ = v_isSharedCheck_130_;
goto v_resetjp_100_;
}
else
{
lean_inc(v_toApplicative_99_);
lean_dec(v___x_98_);
v___x_101_ = lean_box(0);
v_isShared_102_ = v_isSharedCheck_130_;
goto v_resetjp_100_;
}
v_resetjp_100_:
{
lean_object* v_toFunctor_103_; lean_object* v_toSeq_104_; lean_object* v_toSeqLeft_105_; lean_object* v_toSeqRight_106_; lean_object* v___x_108_; uint8_t v_isShared_109_; uint8_t v_isSharedCheck_128_; 
v_toFunctor_103_ = lean_ctor_get(v_toApplicative_99_, 0);
v_toSeq_104_ = lean_ctor_get(v_toApplicative_99_, 2);
v_toSeqLeft_105_ = lean_ctor_get(v_toApplicative_99_, 3);
v_toSeqRight_106_ = lean_ctor_get(v_toApplicative_99_, 4);
v_isSharedCheck_128_ = !lean_is_exclusive(v_toApplicative_99_);
if (v_isSharedCheck_128_ == 0)
{
lean_object* v_unused_129_; 
v_unused_129_ = lean_ctor_get(v_toApplicative_99_, 1);
lean_dec(v_unused_129_);
v___x_108_ = v_toApplicative_99_;
v_isShared_109_ = v_isSharedCheck_128_;
goto v_resetjp_107_;
}
else
{
lean_inc(v_toSeqRight_106_);
lean_inc(v_toSeqLeft_105_);
lean_inc(v_toSeq_104_);
lean_inc(v_toFunctor_103_);
lean_dec(v_toApplicative_99_);
v___x_108_ = lean_box(0);
v_isShared_109_ = v_isSharedCheck_128_;
goto v_resetjp_107_;
}
v_resetjp_107_:
{
lean_object* v___f_110_; lean_object* v___f_111_; lean_object* v___f_112_; lean_object* v___f_113_; lean_object* v___x_114_; lean_object* v___f_115_; lean_object* v___f_116_; lean_object* v___f_117_; lean_object* v___x_119_; 
v___f_110_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__4));
v___f_111_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__5));
lean_inc_ref(v_toFunctor_103_);
v___f_112_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_112_, 0, v_toFunctor_103_);
v___f_113_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_113_, 0, v_toFunctor_103_);
v___x_114_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_114_, 0, v___f_112_);
lean_ctor_set(v___x_114_, 1, v___f_113_);
v___f_115_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_115_, 0, v_toSeqRight_106_);
v___f_116_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_116_, 0, v_toSeqLeft_105_);
v___f_117_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_117_, 0, v_toSeq_104_);
if (v_isShared_109_ == 0)
{
lean_ctor_set(v___x_108_, 4, v___f_115_);
lean_ctor_set(v___x_108_, 3, v___f_116_);
lean_ctor_set(v___x_108_, 2, v___f_117_);
lean_ctor_set(v___x_108_, 1, v___f_110_);
lean_ctor_set(v___x_108_, 0, v___x_114_);
v___x_119_ = v___x_108_;
goto v_reusejp_118_;
}
else
{
lean_object* v_reuseFailAlloc_127_; 
v_reuseFailAlloc_127_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_127_, 0, v___x_114_);
lean_ctor_set(v_reuseFailAlloc_127_, 1, v___f_110_);
lean_ctor_set(v_reuseFailAlloc_127_, 2, v___f_117_);
lean_ctor_set(v_reuseFailAlloc_127_, 3, v___f_116_);
lean_ctor_set(v_reuseFailAlloc_127_, 4, v___f_115_);
v___x_119_ = v_reuseFailAlloc_127_;
goto v_reusejp_118_;
}
v_reusejp_118_:
{
lean_object* v___x_121_; 
if (v_isShared_102_ == 0)
{
lean_ctor_set(v___x_101_, 1, v___f_111_);
lean_ctor_set(v___x_101_, 0, v___x_119_);
v___x_121_ = v___x_101_;
goto v_reusejp_120_;
}
else
{
lean_object* v_reuseFailAlloc_126_; 
v_reuseFailAlloc_126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_126_, 0, v___x_119_);
lean_ctor_set(v_reuseFailAlloc_126_, 1, v___f_111_);
v___x_121_ = v_reuseFailAlloc_126_;
goto v_reusejp_120_;
}
v_reusejp_120_:
{
size_t v_sz_122_; size_t v___x_123_; lean_object* v___x_57__overap_124_; lean_object* v___x_125_; 
v_sz_122_ = lean_array_size(v_data_76_);
v___x_123_ = ((size_t)0ULL);
v___x_57__overap_124_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_121_, v_f_75_, v_sz_122_, v___x_123_, v_data_76_);
lean_inc(v_a_80_);
lean_inc_ref(v_a_79_);
lean_inc(v_a_78_);
lean_inc_ref(v_a_77_);
v___x_125_ = lean_apply_5(v___x_57__overap_124_, v_a_77_, v_a_78_, v_a_79_, v_a_80_, lean_box(0));
return v___x_125_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_map___boxed(lean_object* v_00_u03b1_132_, lean_object* v_00_u03b2_133_, lean_object* v_f_134_, lean_object* v_data_135_, lean_object* v_a_136_, lean_object* v_a_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_){
_start:
{
lean_object* v_res_141_; 
v_res_141_ = l_Lean_Compiler_LCNF_Probe_map(v_00_u03b1_132_, v_00_u03b2_133_, v_f_134_, v_data_135_, v_a_136_, v_a_137_, v_a_138_, v_a_139_);
lean_dec(v_a_139_);
lean_dec_ref(v_a_138_);
lean_dec(v_a_137_);
lean_dec_ref(v_a_136_);
return v_res_141_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filter___redArg___lam__0(lean_object* v_f_142_, lean_object* v_acc_143_, lean_object* v_a_144_, lean_object* v___y_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_){
_start:
{
lean_object* v___x_150_; 
lean_inc(v___y_148_);
lean_inc_ref(v___y_147_);
lean_inc(v___y_146_);
lean_inc_ref(v___y_145_);
lean_inc(v_a_144_);
v___x_150_ = lean_apply_6(v_f_142_, v_a_144_, v___y_145_, v___y_146_, v___y_147_, v___y_148_, lean_box(0));
if (lean_ptr_tag(v___x_150_) == 0)
{
lean_object* v_a_151_; lean_object* v___x_153_; uint8_t v_isShared_154_; uint8_t v_isSharedCheck_163_; 
v_a_151_ = lean_ctor_get(v___x_150_, 0);
v_isSharedCheck_163_ = !lean_is_exclusive(v___x_150_);
if (v_isSharedCheck_163_ == 0)
{
v___x_153_ = v___x_150_;
v_isShared_154_ = v_isSharedCheck_163_;
goto v_resetjp_152_;
}
else
{
lean_inc(v_a_151_);
lean_dec(v___x_150_);
v___x_153_ = lean_box(0);
v_isShared_154_ = v_isSharedCheck_163_;
goto v_resetjp_152_;
}
v_resetjp_152_:
{
uint8_t v___x_155_; 
v___x_155_ = lean_unbox(v_a_151_);
lean_dec(v_a_151_);
if (v___x_155_ == 0)
{
lean_object* v___x_157_; 
lean_dec(v_a_144_);
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 0, v_acc_143_);
v___x_157_ = v___x_153_;
goto v_reusejp_156_;
}
else
{
lean_object* v_reuseFailAlloc_158_; 
v_reuseFailAlloc_158_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_158_, 0, v_acc_143_);
v___x_157_ = v_reuseFailAlloc_158_;
goto v_reusejp_156_;
}
v_reusejp_156_:
{
return v___x_157_;
}
}
else
{
lean_object* v___x_159_; lean_object* v___x_161_; 
v___x_159_ = lean_array_push(v_acc_143_, v_a_144_);
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 0, v___x_159_);
v___x_161_ = v___x_153_;
goto v_reusejp_160_;
}
else
{
lean_object* v_reuseFailAlloc_162_; 
v_reuseFailAlloc_162_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_162_, 0, v___x_159_);
v___x_161_ = v_reuseFailAlloc_162_;
goto v_reusejp_160_;
}
v_reusejp_160_:
{
return v___x_161_;
}
}
}
}
else
{
lean_object* v_a_164_; lean_object* v___x_166_; uint8_t v_isShared_167_; uint8_t v_isSharedCheck_171_; 
lean_dec(v_a_144_);
lean_dec_ref(v_acc_143_);
v_a_164_ = lean_ctor_get(v___x_150_, 0);
v_isSharedCheck_171_ = !lean_is_exclusive(v___x_150_);
if (v_isSharedCheck_171_ == 0)
{
v___x_166_ = v___x_150_;
v_isShared_167_ = v_isSharedCheck_171_;
goto v_resetjp_165_;
}
else
{
lean_inc(v_a_164_);
lean_dec(v___x_150_);
v___x_166_ = lean_box(0);
v_isShared_167_ = v_isSharedCheck_171_;
goto v_resetjp_165_;
}
v_resetjp_165_:
{
lean_object* v___x_169_; 
if (v_isShared_167_ == 0)
{
v___x_169_ = v___x_166_;
goto v_reusejp_168_;
}
else
{
lean_object* v_reuseFailAlloc_170_; 
v_reuseFailAlloc_170_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_170_, 0, v_a_164_);
v___x_169_ = v_reuseFailAlloc_170_;
goto v_reusejp_168_;
}
v_reusejp_168_:
{
return v___x_169_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filter___redArg___lam__0___boxed(lean_object* v_f_172_, lean_object* v_acc_173_, lean_object* v_a_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_){
_start:
{
lean_object* v_res_180_; 
v_res_180_ = l_Lean_Compiler_LCNF_Probe_filter___redArg___lam__0(v_f_172_, v_acc_173_, v_a_174_, v___y_175_, v___y_176_, v___y_177_, v___y_178_);
lean_dec(v___y_178_);
lean_dec_ref(v___y_177_);
lean_dec(v___y_176_);
lean_dec_ref(v___y_175_);
return v_res_180_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filter___redArg(lean_object* v_f_183_, lean_object* v_data_184_, lean_object* v_a_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_){
_start:
{
lean_object* v___x_190_; lean_object* v_toApplicative_191_; lean_object* v_toFunctor_192_; lean_object* v_toSeq_193_; lean_object* v_toSeqLeft_194_; lean_object* v_toSeqRight_195_; lean_object* v___f_196_; lean_object* v___f_197_; lean_object* v___f_198_; lean_object* v___f_199_; lean_object* v___x_200_; lean_object* v___f_201_; lean_object* v___f_202_; lean_object* v___f_203_; lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v_toApplicative_207_; lean_object* v___x_209_; uint8_t v_isShared_210_; uint8_t v_isSharedCheck_244_; 
v___x_190_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1, &l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1);
v_toApplicative_191_ = lean_ctor_get(v___x_190_, 0);
v_toFunctor_192_ = lean_ctor_get(v_toApplicative_191_, 0);
v_toSeq_193_ = lean_ctor_get(v_toApplicative_191_, 2);
v_toSeqLeft_194_ = lean_ctor_get(v_toApplicative_191_, 3);
v_toSeqRight_195_ = lean_ctor_get(v_toApplicative_191_, 4);
v___f_196_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__2));
v___f_197_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_192_, 2);
v___f_198_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_198_, 0, v_toFunctor_192_);
v___f_199_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_199_, 0, v_toFunctor_192_);
v___x_200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_200_, 0, v___f_198_);
lean_ctor_set(v___x_200_, 1, v___f_199_);
lean_inc(v_toSeqRight_195_);
v___f_201_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_201_, 0, v_toSeqRight_195_);
lean_inc(v_toSeqLeft_194_);
v___f_202_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_202_, 0, v_toSeqLeft_194_);
lean_inc(v_toSeq_193_);
v___f_203_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_203_, 0, v_toSeq_193_);
v___x_204_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_204_, 0, v___x_200_);
lean_ctor_set(v___x_204_, 1, v___f_196_);
lean_ctor_set(v___x_204_, 2, v___f_203_);
lean_ctor_set(v___x_204_, 3, v___f_202_);
lean_ctor_set(v___x_204_, 4, v___f_201_);
v___x_205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_205_, 0, v___x_204_);
lean_ctor_set(v___x_205_, 1, v___f_197_);
v___x_206_ = l_StateRefT_x27_instMonad___redArg(v___x_205_);
v_toApplicative_207_ = lean_ctor_get(v___x_206_, 0);
v_isSharedCheck_244_ = !lean_is_exclusive(v___x_206_);
if (v_isSharedCheck_244_ == 0)
{
lean_object* v_unused_245_; 
v_unused_245_ = lean_ctor_get(v___x_206_, 1);
lean_dec(v_unused_245_);
v___x_209_ = v___x_206_;
v_isShared_210_ = v_isSharedCheck_244_;
goto v_resetjp_208_;
}
else
{
lean_inc(v_toApplicative_207_);
lean_dec(v___x_206_);
v___x_209_ = lean_box(0);
v_isShared_210_ = v_isSharedCheck_244_;
goto v_resetjp_208_;
}
v_resetjp_208_:
{
lean_object* v_toFunctor_211_; lean_object* v_toSeq_212_; lean_object* v_toSeqLeft_213_; lean_object* v_toSeqRight_214_; lean_object* v___x_216_; uint8_t v_isShared_217_; uint8_t v_isSharedCheck_242_; 
v_toFunctor_211_ = lean_ctor_get(v_toApplicative_207_, 0);
v_toSeq_212_ = lean_ctor_get(v_toApplicative_207_, 2);
v_toSeqLeft_213_ = lean_ctor_get(v_toApplicative_207_, 3);
v_toSeqRight_214_ = lean_ctor_get(v_toApplicative_207_, 4);
v_isSharedCheck_242_ = !lean_is_exclusive(v_toApplicative_207_);
if (v_isSharedCheck_242_ == 0)
{
lean_object* v_unused_243_; 
v_unused_243_ = lean_ctor_get(v_toApplicative_207_, 1);
lean_dec(v_unused_243_);
v___x_216_ = v_toApplicative_207_;
v_isShared_217_ = v_isSharedCheck_242_;
goto v_resetjp_215_;
}
else
{
lean_inc(v_toSeqRight_214_);
lean_inc(v_toSeqLeft_213_);
lean_inc(v_toSeq_212_);
lean_inc(v_toFunctor_211_);
lean_dec(v_toApplicative_207_);
v___x_216_ = lean_box(0);
v_isShared_217_ = v_isSharedCheck_242_;
goto v_resetjp_215_;
}
v_resetjp_215_:
{
lean_object* v___f_218_; lean_object* v___f_219_; lean_object* v___f_220_; lean_object* v___f_221_; lean_object* v___x_222_; lean_object* v___f_223_; lean_object* v___f_224_; lean_object* v___f_225_; lean_object* v___x_227_; 
v___f_218_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__4));
v___f_219_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__5));
lean_inc_ref(v_toFunctor_211_);
v___f_220_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_220_, 0, v_toFunctor_211_);
v___f_221_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_221_, 0, v_toFunctor_211_);
v___x_222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_222_, 0, v___f_220_);
lean_ctor_set(v___x_222_, 1, v___f_221_);
v___f_223_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_223_, 0, v_toSeqRight_214_);
v___f_224_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_224_, 0, v_toSeqLeft_213_);
v___f_225_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_225_, 0, v_toSeq_212_);
if (v_isShared_217_ == 0)
{
lean_ctor_set(v___x_216_, 4, v___f_223_);
lean_ctor_set(v___x_216_, 3, v___f_224_);
lean_ctor_set(v___x_216_, 2, v___f_225_);
lean_ctor_set(v___x_216_, 1, v___f_218_);
lean_ctor_set(v___x_216_, 0, v___x_222_);
v___x_227_ = v___x_216_;
goto v_reusejp_226_;
}
else
{
lean_object* v_reuseFailAlloc_241_; 
v_reuseFailAlloc_241_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_241_, 0, v___x_222_);
lean_ctor_set(v_reuseFailAlloc_241_, 1, v___f_218_);
lean_ctor_set(v_reuseFailAlloc_241_, 2, v___f_225_);
lean_ctor_set(v_reuseFailAlloc_241_, 3, v___f_224_);
lean_ctor_set(v_reuseFailAlloc_241_, 4, v___f_223_);
v___x_227_ = v_reuseFailAlloc_241_;
goto v_reusejp_226_;
}
v_reusejp_226_:
{
lean_object* v___x_229_; 
if (v_isShared_210_ == 0)
{
lean_ctor_set(v___x_209_, 1, v___f_219_);
lean_ctor_set(v___x_209_, 0, v___x_227_);
v___x_229_ = v___x_209_;
goto v_reusejp_228_;
}
else
{
lean_object* v_reuseFailAlloc_240_; 
v_reuseFailAlloc_240_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_240_, 0, v___x_227_);
lean_ctor_set(v_reuseFailAlloc_240_, 1, v___f_219_);
v___x_229_ = v_reuseFailAlloc_240_;
goto v_reusejp_228_;
}
v_reusejp_228_:
{
lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; uint8_t v___x_233_; 
v___x_230_ = lean_unsigned_to_nat(0u);
v___x_231_ = lean_array_get_size(v_data_184_);
v___x_232_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_filter___redArg___closed__0));
v___x_233_ = lean_nat_dec_lt(v___x_230_, v___x_231_);
if (v___x_233_ == 0)
{
lean_object* v___x_234_; 
lean_dec_ref(v___x_229_);
lean_dec_ref(v_data_184_);
lean_dec_ref(v_f_183_);
v___x_234_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_234_, 0, v___x_232_);
return v___x_234_;
}
else
{
lean_object* v___f_235_; size_t v___x_236_; size_t v___x_237_; lean_object* v___x_230__overap_238_; lean_object* v___x_239_; 
v___f_235_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Probe_filter___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_235_, 0, v_f_183_);
v___x_236_ = ((size_t)0ULL);
v___x_237_ = lean_usize_of_nat(v___x_231_);
v___x_230__overap_238_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_229_, v___f_235_, v_data_184_, v___x_236_, v___x_237_, v___x_232_);
lean_inc(v_a_188_);
lean_inc_ref(v_a_187_);
lean_inc(v_a_186_);
lean_inc_ref(v_a_185_);
v___x_239_ = lean_apply_5(v___x_230__overap_238_, v_a_185_, v_a_186_, v_a_187_, v_a_188_, lean_box(0));
return v___x_239_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filter___redArg___boxed(lean_object* v_f_246_, lean_object* v_data_247_, lean_object* v_a_248_, lean_object* v_a_249_, lean_object* v_a_250_, lean_object* v_a_251_, lean_object* v_a_252_){
_start:
{
lean_object* v_res_253_; 
v_res_253_ = l_Lean_Compiler_LCNF_Probe_filter___redArg(v_f_246_, v_data_247_, v_a_248_, v_a_249_, v_a_250_, v_a_251_);
lean_dec(v_a_251_);
lean_dec_ref(v_a_250_);
lean_dec(v_a_249_);
lean_dec_ref(v_a_248_);
return v_res_253_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filter(lean_object* v_00_u03b1_254_, lean_object* v_f_255_, lean_object* v_data_256_, lean_object* v_a_257_, lean_object* v_a_258_, lean_object* v_a_259_, lean_object* v_a_260_){
_start:
{
lean_object* v___x_262_; lean_object* v_toApplicative_263_; lean_object* v_toFunctor_264_; lean_object* v_toSeq_265_; lean_object* v_toSeqLeft_266_; lean_object* v_toSeqRight_267_; lean_object* v___f_268_; lean_object* v___f_269_; lean_object* v___f_270_; lean_object* v___f_271_; lean_object* v___x_272_; lean_object* v___f_273_; lean_object* v___f_274_; lean_object* v___f_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v_toApplicative_279_; lean_object* v___x_281_; uint8_t v_isShared_282_; uint8_t v_isSharedCheck_316_; 
v___x_262_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1, &l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1);
v_toApplicative_263_ = lean_ctor_get(v___x_262_, 0);
v_toFunctor_264_ = lean_ctor_get(v_toApplicative_263_, 0);
v_toSeq_265_ = lean_ctor_get(v_toApplicative_263_, 2);
v_toSeqLeft_266_ = lean_ctor_get(v_toApplicative_263_, 3);
v_toSeqRight_267_ = lean_ctor_get(v_toApplicative_263_, 4);
v___f_268_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__2));
v___f_269_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_264_, 2);
v___f_270_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_270_, 0, v_toFunctor_264_);
v___f_271_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_271_, 0, v_toFunctor_264_);
v___x_272_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_272_, 0, v___f_270_);
lean_ctor_set(v___x_272_, 1, v___f_271_);
lean_inc(v_toSeqRight_267_);
v___f_273_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_273_, 0, v_toSeqRight_267_);
lean_inc(v_toSeqLeft_266_);
v___f_274_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_274_, 0, v_toSeqLeft_266_);
lean_inc(v_toSeq_265_);
v___f_275_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_275_, 0, v_toSeq_265_);
v___x_276_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_276_, 0, v___x_272_);
lean_ctor_set(v___x_276_, 1, v___f_268_);
lean_ctor_set(v___x_276_, 2, v___f_275_);
lean_ctor_set(v___x_276_, 3, v___f_274_);
lean_ctor_set(v___x_276_, 4, v___f_273_);
v___x_277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_277_, 0, v___x_276_);
lean_ctor_set(v___x_277_, 1, v___f_269_);
v___x_278_ = l_StateRefT_x27_instMonad___redArg(v___x_277_);
v_toApplicative_279_ = lean_ctor_get(v___x_278_, 0);
v_isSharedCheck_316_ = !lean_is_exclusive(v___x_278_);
if (v_isSharedCheck_316_ == 0)
{
lean_object* v_unused_317_; 
v_unused_317_ = lean_ctor_get(v___x_278_, 1);
lean_dec(v_unused_317_);
v___x_281_ = v___x_278_;
v_isShared_282_ = v_isSharedCheck_316_;
goto v_resetjp_280_;
}
else
{
lean_inc(v_toApplicative_279_);
lean_dec(v___x_278_);
v___x_281_ = lean_box(0);
v_isShared_282_ = v_isSharedCheck_316_;
goto v_resetjp_280_;
}
v_resetjp_280_:
{
lean_object* v_toFunctor_283_; lean_object* v_toSeq_284_; lean_object* v_toSeqLeft_285_; lean_object* v_toSeqRight_286_; lean_object* v___x_288_; uint8_t v_isShared_289_; uint8_t v_isSharedCheck_314_; 
v_toFunctor_283_ = lean_ctor_get(v_toApplicative_279_, 0);
v_toSeq_284_ = lean_ctor_get(v_toApplicative_279_, 2);
v_toSeqLeft_285_ = lean_ctor_get(v_toApplicative_279_, 3);
v_toSeqRight_286_ = lean_ctor_get(v_toApplicative_279_, 4);
v_isSharedCheck_314_ = !lean_is_exclusive(v_toApplicative_279_);
if (v_isSharedCheck_314_ == 0)
{
lean_object* v_unused_315_; 
v_unused_315_ = lean_ctor_get(v_toApplicative_279_, 1);
lean_dec(v_unused_315_);
v___x_288_ = v_toApplicative_279_;
v_isShared_289_ = v_isSharedCheck_314_;
goto v_resetjp_287_;
}
else
{
lean_inc(v_toSeqRight_286_);
lean_inc(v_toSeqLeft_285_);
lean_inc(v_toSeq_284_);
lean_inc(v_toFunctor_283_);
lean_dec(v_toApplicative_279_);
v___x_288_ = lean_box(0);
v_isShared_289_ = v_isSharedCheck_314_;
goto v_resetjp_287_;
}
v_resetjp_287_:
{
lean_object* v___f_290_; lean_object* v___f_291_; lean_object* v___f_292_; lean_object* v___f_293_; lean_object* v___x_294_; lean_object* v___f_295_; lean_object* v___f_296_; lean_object* v___f_297_; lean_object* v___x_299_; 
v___f_290_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__4));
v___f_291_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__5));
lean_inc_ref(v_toFunctor_283_);
v___f_292_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_292_, 0, v_toFunctor_283_);
v___f_293_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_293_, 0, v_toFunctor_283_);
v___x_294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_294_, 0, v___f_292_);
lean_ctor_set(v___x_294_, 1, v___f_293_);
v___f_295_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_295_, 0, v_toSeqRight_286_);
v___f_296_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_296_, 0, v_toSeqLeft_285_);
v___f_297_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_297_, 0, v_toSeq_284_);
if (v_isShared_289_ == 0)
{
lean_ctor_set(v___x_288_, 4, v___f_295_);
lean_ctor_set(v___x_288_, 3, v___f_296_);
lean_ctor_set(v___x_288_, 2, v___f_297_);
lean_ctor_set(v___x_288_, 1, v___f_290_);
lean_ctor_set(v___x_288_, 0, v___x_294_);
v___x_299_ = v___x_288_;
goto v_reusejp_298_;
}
else
{
lean_object* v_reuseFailAlloc_313_; 
v_reuseFailAlloc_313_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_313_, 0, v___x_294_);
lean_ctor_set(v_reuseFailAlloc_313_, 1, v___f_290_);
lean_ctor_set(v_reuseFailAlloc_313_, 2, v___f_297_);
lean_ctor_set(v_reuseFailAlloc_313_, 3, v___f_296_);
lean_ctor_set(v_reuseFailAlloc_313_, 4, v___f_295_);
v___x_299_ = v_reuseFailAlloc_313_;
goto v_reusejp_298_;
}
v_reusejp_298_:
{
lean_object* v___x_301_; 
if (v_isShared_282_ == 0)
{
lean_ctor_set(v___x_281_, 1, v___f_291_);
lean_ctor_set(v___x_281_, 0, v___x_299_);
v___x_301_ = v___x_281_;
goto v_reusejp_300_;
}
else
{
lean_object* v_reuseFailAlloc_312_; 
v_reuseFailAlloc_312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_312_, 0, v___x_299_);
lean_ctor_set(v_reuseFailAlloc_312_, 1, v___f_291_);
v___x_301_ = v_reuseFailAlloc_312_;
goto v_reusejp_300_;
}
v_reusejp_300_:
{
lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; uint8_t v___x_305_; 
v___x_302_ = lean_unsigned_to_nat(0u);
v___x_303_ = lean_array_get_size(v_data_256_);
v___x_304_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_filter___redArg___closed__0));
v___x_305_ = lean_nat_dec_lt(v___x_302_, v___x_303_);
if (v___x_305_ == 0)
{
lean_object* v___x_306_; 
lean_dec_ref(v___x_301_);
lean_dec_ref(v_data_256_);
lean_dec_ref(v_f_255_);
v___x_306_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_306_, 0, v___x_304_);
return v___x_306_;
}
else
{
lean_object* v___f_307_; size_t v___x_308_; size_t v___x_309_; lean_object* v___x_316__overap_310_; lean_object* v___x_311_; 
v___f_307_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Probe_filter___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_307_, 0, v_f_255_);
v___x_308_ = ((size_t)0ULL);
v___x_309_ = lean_usize_of_nat(v___x_303_);
v___x_316__overap_310_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_301_, v___f_307_, v_data_256_, v___x_308_, v___x_309_, v___x_304_);
lean_inc(v_a_260_);
lean_inc_ref(v_a_259_);
lean_inc(v_a_258_);
lean_inc_ref(v_a_257_);
v___x_311_ = lean_apply_5(v___x_316__overap_310_, v_a_257_, v_a_258_, v_a_259_, v_a_260_, lean_box(0));
return v___x_311_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filter___boxed(lean_object* v_00_u03b1_318_, lean_object* v_f_319_, lean_object* v_data_320_, lean_object* v_a_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_, lean_object* v_a_325_){
_start:
{
lean_object* v_res_326_; 
v_res_326_ = l_Lean_Compiler_LCNF_Probe_filter(v_00_u03b1_318_, v_f_319_, v_data_320_, v_a_321_, v_a_322_, v_a_323_, v_a_324_);
lean_dec(v_a_324_);
lean_dec_ref(v_a_323_);
lean_dec(v_a_322_);
lean_dec_ref(v_a_321_);
return v_res_326_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_Probe_sorted___redArg___lam__0(lean_object* v_inst_327_, lean_object* v_x1_328_, lean_object* v_x2_329_){
_start:
{
lean_object* v___x_330_; uint8_t v___x_331_; 
v___x_330_ = lean_apply_2(v_inst_327_, v_x1_328_, v_x2_329_);
v___x_331_ = lean_unbox(v___x_330_);
return v___x_331_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sorted___redArg___lam__0___boxed(lean_object* v_inst_332_, lean_object* v_x1_333_, lean_object* v_x2_334_){
_start:
{
uint8_t v_res_335_; lean_object* v_r_336_; 
v_res_335_ = l_Lean_Compiler_LCNF_Probe_sorted___redArg___lam__0(v_inst_332_, v_x1_333_, v_x2_334_);
v_r_336_ = lean_box(v_res_335_);
return v_r_336_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sorted___redArg(lean_object* v_inst_337_, lean_object* v_data_338_){
_start:
{
lean_object* v___x_340_; lean_object* v___x_341_; uint8_t v___x_342_; 
v___x_340_ = lean_array_get_size(v_data_338_);
v___x_341_ = lean_unsigned_to_nat(0u);
v___x_342_ = lean_nat_dec_eq(v___x_340_, v___x_341_);
if (v___x_342_ == 0)
{
lean_object* v___f_343_; lean_object* v___y_345_; lean_object* v___y_346_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___y_359_; uint8_t v___x_361_; 
v___f_343_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Probe_sorted___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_343_, 0, v_inst_337_);
v___x_356_ = lean_unsigned_to_nat(1u);
v___x_357_ = lean_nat_sub(v___x_340_, v___x_356_);
v___x_361_ = lean_nat_dec_le(v___x_341_, v___x_357_);
if (v___x_361_ == 0)
{
lean_inc(v___x_357_);
v___y_359_ = v___x_357_;
goto v___jp_358_;
}
else
{
v___y_359_ = v___x_341_;
goto v___jp_358_;
}
v___jp_344_:
{
size_t v___x_347_; lean_object* v___x_348_; uint8_t v___x_349_; 
v___x_347_ = lean_usize_of_nat(v___x_340_);
v___x_348_ = lean_usize_to_nat(v___x_347_);
v___x_349_ = lean_nat_dec_eq(v___x_348_, v___x_340_);
lean_dec(v___x_348_);
if (v___x_349_ == 0)
{
lean_object* v___x_350_; lean_object* v___x_351_; 
v___x_350_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_343_, v___x_340_, v_data_338_, v___y_345_, v___y_346_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_346_);
v___x_351_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_351_, 0, v___x_350_);
return v___x_351_;
}
else
{
size_t v_lo_352_; size_t v_hi_353_; lean_object* v___x_354_; lean_object* v___x_355_; 
v_lo_352_ = lean_usize_of_nat(v___y_345_);
lean_dec(v___y_345_);
v_hi_353_ = lean_usize_of_nat(v___y_346_);
lean_dec(v___y_346_);
v___x_354_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_box(0), v___f_343_, v___x_340_, v_data_338_, v_lo_352_, v_hi_353_, v_lo_352_, v_lo_352_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
v___x_355_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_355_, 0, v___x_354_);
return v___x_355_;
}
}
v___jp_358_:
{
uint8_t v___x_360_; 
v___x_360_ = lean_nat_dec_le(v___y_359_, v___x_357_);
if (v___x_360_ == 0)
{
lean_dec(v___x_357_);
lean_inc(v___y_359_);
v___y_345_ = v___y_359_;
v___y_346_ = v___y_359_;
goto v___jp_344_;
}
else
{
v___y_345_ = v___y_359_;
v___y_346_ = v___x_357_;
goto v___jp_344_;
}
}
}
else
{
lean_object* v___x_362_; 
lean_dec_ref(v_inst_337_);
v___x_362_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_362_, 0, v_data_338_);
return v___x_362_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sorted___redArg___boxed(lean_object* v_inst_363_, lean_object* v_data_364_, lean_object* v_a_365_){
_start:
{
lean_object* v_res_366_; 
v_res_366_ = l_Lean_Compiler_LCNF_Probe_sorted___redArg(v_inst_363_, v_data_364_);
return v_res_366_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sorted(lean_object* v_00_u03b1_367_, lean_object* v_inst_368_, lean_object* v_inst_369_, lean_object* v_inst_370_, lean_object* v_data_371_, lean_object* v_a_372_, lean_object* v_a_373_, lean_object* v_a_374_, lean_object* v_a_375_){
_start:
{
lean_object* v___x_377_; lean_object* v___x_378_; uint8_t v___x_379_; 
v___x_377_ = lean_array_get_size(v_data_371_);
v___x_378_ = lean_unsigned_to_nat(0u);
v___x_379_ = lean_nat_dec_eq(v___x_377_, v___x_378_);
if (v___x_379_ == 0)
{
lean_object* v___f_380_; lean_object* v___y_382_; lean_object* v___y_383_; lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___y_396_; uint8_t v___x_398_; 
v___f_380_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Probe_sorted___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_380_, 0, v_inst_370_);
v___x_393_ = lean_unsigned_to_nat(1u);
v___x_394_ = lean_nat_sub(v___x_377_, v___x_393_);
v___x_398_ = lean_nat_dec_le(v___x_378_, v___x_394_);
if (v___x_398_ == 0)
{
lean_inc(v___x_394_);
v___y_396_ = v___x_394_;
goto v___jp_395_;
}
else
{
v___y_396_ = v___x_378_;
goto v___jp_395_;
}
v___jp_381_:
{
size_t v___x_384_; lean_object* v___x_385_; uint8_t v___x_386_; 
v___x_384_ = lean_usize_of_nat(v___x_377_);
v___x_385_ = lean_usize_to_nat(v___x_384_);
v___x_386_ = lean_nat_dec_eq(v___x_385_, v___x_377_);
lean_dec(v___x_385_);
if (v___x_386_ == 0)
{
lean_object* v___x_387_; lean_object* v___x_388_; 
v___x_387_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_380_, v___x_377_, v_data_371_, v___y_382_, v___y_383_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_383_);
v___x_388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_388_, 0, v___x_387_);
return v___x_388_;
}
else
{
size_t v_lo_389_; size_t v_hi_390_; lean_object* v___x_391_; lean_object* v___x_392_; 
v_lo_389_ = lean_usize_of_nat(v___y_382_);
lean_dec(v___y_382_);
v_hi_390_ = lean_usize_of_nat(v___y_383_);
lean_dec(v___y_383_);
v___x_391_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_box(0), v___f_380_, v___x_377_, v_data_371_, v_lo_389_, v_hi_390_, v_lo_389_, v_lo_389_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
v___x_392_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_392_, 0, v___x_391_);
return v___x_392_;
}
}
v___jp_395_:
{
uint8_t v___x_397_; 
v___x_397_ = lean_nat_dec_le(v___y_396_, v___x_394_);
if (v___x_397_ == 0)
{
lean_dec(v___x_394_);
lean_inc(v___y_396_);
v___y_382_ = v___y_396_;
v___y_383_ = v___y_396_;
goto v___jp_381_;
}
else
{
v___y_382_ = v___y_396_;
v___y_383_ = v___x_394_;
goto v___jp_381_;
}
}
}
else
{
lean_object* v___x_399_; 
lean_dec_ref(v_inst_370_);
v___x_399_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_399_, 0, v_data_371_);
return v___x_399_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sorted___boxed(lean_object* v_00_u03b1_400_, lean_object* v_inst_401_, lean_object* v_inst_402_, lean_object* v_inst_403_, lean_object* v_data_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_, lean_object* v_a_408_, lean_object* v_a_409_){
_start:
{
lean_object* v_res_410_; 
v_res_410_ = l_Lean_Compiler_LCNF_Probe_sorted(v_00_u03b1_400_, v_inst_401_, v_inst_402_, v_inst_403_, v_data_404_, v_a_405_, v_a_406_, v_a_407_, v_a_408_);
lean_dec(v_a_408_);
lean_dec_ref(v_a_407_);
lean_dec(v_a_406_);
lean_dec_ref(v_a_405_);
lean_dec(v_inst_401_);
return v_res_410_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___lam__0(uint8_t v_pu_411_, lean_object* v_x_412_){
_start:
{
lean_object* v___x_413_; lean_object* v___x_414_; 
v___x_413_ = l_Lean_Compiler_LCNF_Decl_size(v_pu_411_, v_x_412_);
v___x_414_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_414_, 0, v___x_413_);
lean_ctor_set(v___x_414_, 1, v_x_412_);
return v___x_414_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___lam__0___boxed(lean_object* v_pu_415_, lean_object* v_x_416_){
_start:
{
uint8_t v_pu_boxed_417_; lean_object* v_res_418_; 
v_pu_boxed_417_ = lean_unbox(v_pu_415_);
v_res_418_ = l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___lam__0(v_pu_boxed_417_, v_x_416_);
return v_res_418_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___lam__1(lean_object* v_x_419_, lean_object* v_x_420_){
_start:
{
lean_object* v_fst_421_; lean_object* v_snd_422_; lean_object* v_fst_423_; lean_object* v_snd_424_; uint8_t v___x_425_; 
v_fst_421_ = lean_ctor_get(v_x_419_, 0);
v_snd_422_ = lean_ctor_get(v_x_419_, 1);
v_fst_423_ = lean_ctor_get(v_x_420_, 0);
v_snd_424_ = lean_ctor_get(v_x_420_, 1);
v___x_425_ = lean_nat_dec_eq(v_fst_421_, v_fst_423_);
if (v___x_425_ == 0)
{
uint8_t v___x_426_; 
v___x_426_ = lean_nat_dec_lt(v_fst_421_, v_fst_423_);
return v___x_426_;
}
else
{
lean_object* v_toSignature_427_; lean_object* v_toSignature_428_; lean_object* v_name_429_; lean_object* v_name_430_; uint8_t v___x_431_; 
v_toSignature_427_ = lean_ctor_get(v_snd_422_, 0);
v_toSignature_428_ = lean_ctor_get(v_snd_424_, 0);
v_name_429_ = lean_ctor_get(v_toSignature_427_, 0);
v_name_430_ = lean_ctor_get(v_toSignature_428_, 0);
v___x_431_ = l_Lean_Name_lt(v_name_429_, v_name_430_);
return v___x_431_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___lam__1___boxed(lean_object* v_x_432_, lean_object* v_x_433_){
_start:
{
uint8_t v_res_434_; lean_object* v_r_435_; 
v_res_434_ = l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___lam__1(v_x_432_, v_x_433_);
lean_dec_ref(v_x_433_);
lean_dec_ref(v_x_432_);
v_r_435_ = lean_box(v_res_434_);
return v_r_435_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg(uint8_t v_pu_456_, lean_object* v_decls_457_){
_start:
{
lean_object* v___x_459_; lean_object* v___f_460_; lean_object* v___x_461_; size_t v_sz_462_; size_t v___x_463_; lean_object* v_decls_464_; lean_object* v___x_465_; lean_object* v___x_466_; uint8_t v___x_467_; 
v___x_459_ = lean_box(v_pu_456_);
v___f_460_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_460_, 0, v___x_459_);
v___x_461_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__9));
v_sz_462_ = lean_array_size(v_decls_457_);
v___x_463_ = ((size_t)0ULL);
v_decls_464_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_461_, v___f_460_, v_sz_462_, v___x_463_, v_decls_457_);
v___x_465_ = lean_array_get_size(v_decls_464_);
v___x_466_ = lean_unsigned_to_nat(0u);
v___x_467_ = lean_nat_dec_eq(v___x_465_, v___x_466_);
if (v___x_467_ == 0)
{
lean_object* v___f_468_; lean_object* v___y_470_; lean_object* v___y_471_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___y_484_; uint8_t v___x_486_; 
v___f_468_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__10));
v___x_481_ = lean_unsigned_to_nat(1u);
v___x_482_ = lean_nat_sub(v___x_465_, v___x_481_);
v___x_486_ = lean_nat_dec_le(v___x_466_, v___x_482_);
if (v___x_486_ == 0)
{
lean_inc(v___x_482_);
v___y_484_ = v___x_482_;
goto v___jp_483_;
}
else
{
v___y_484_ = v___x_466_;
goto v___jp_483_;
}
v___jp_469_:
{
size_t v___x_472_; lean_object* v___x_473_; uint8_t v___x_474_; 
v___x_472_ = lean_usize_of_nat(v___x_465_);
v___x_473_ = lean_usize_to_nat(v___x_472_);
v___x_474_ = lean_nat_dec_eq(v___x_473_, v___x_465_);
lean_dec(v___x_473_);
if (v___x_474_ == 0)
{
lean_object* v___x_475_; lean_object* v___x_476_; 
v___x_475_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_468_, v___x_465_, v_decls_464_, v___y_470_, v___y_471_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_471_);
v___x_476_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_476_, 0, v___x_475_);
return v___x_476_;
}
else
{
size_t v_lo_477_; size_t v_hi_478_; lean_object* v___x_479_; lean_object* v___x_480_; 
v_lo_477_ = lean_usize_of_nat(v___y_470_);
lean_dec(v___y_470_);
v_hi_478_ = lean_usize_of_nat(v___y_471_);
lean_dec(v___y_471_);
v___x_479_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_box(0), v___f_468_, v___x_465_, v_decls_464_, v_lo_477_, v_hi_478_, v_lo_477_, v_lo_477_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
v___x_480_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_480_, 0, v___x_479_);
return v___x_480_;
}
}
v___jp_483_:
{
uint8_t v___x_485_; 
v___x_485_ = lean_nat_dec_le(v___y_484_, v___x_482_);
if (v___x_485_ == 0)
{
lean_dec(v___x_482_);
lean_inc(v___y_484_);
v___y_470_ = v___y_484_;
v___y_471_ = v___y_484_;
goto v___jp_469_;
}
else
{
v___y_470_ = v___y_484_;
v___y_471_ = v___x_482_;
goto v___jp_469_;
}
}
}
else
{
lean_object* v___x_487_; 
v___x_487_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_487_, 0, v_decls_464_);
return v___x_487_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___boxed(lean_object* v_pu_488_, lean_object* v_decls_489_, lean_object* v_a_490_){
_start:
{
uint8_t v_pu_boxed_491_; lean_object* v_res_492_; 
v_pu_boxed_491_ = lean_unbox(v_pu_488_);
v_res_492_ = l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg(v_pu_boxed_491_, v_decls_489_);
return v_res_492_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize(uint8_t v_pu_493_, lean_object* v_decls_494_, lean_object* v_a_495_, lean_object* v_a_496_, lean_object* v_a_497_, lean_object* v_a_498_){
_start:
{
lean_object* v___x_500_; lean_object* v___f_501_; lean_object* v___x_502_; size_t v_sz_503_; size_t v___x_504_; lean_object* v_decls_505_; lean_object* v___x_506_; lean_object* v___x_507_; uint8_t v___x_508_; 
v___x_500_ = lean_box(v_pu_493_);
v___f_501_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_501_, 0, v___x_500_);
v___x_502_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__9));
v_sz_503_ = lean_array_size(v_decls_494_);
v___x_504_ = ((size_t)0ULL);
v_decls_505_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_502_, v___f_501_, v_sz_503_, v___x_504_, v_decls_494_);
v___x_506_ = lean_array_get_size(v_decls_505_);
v___x_507_ = lean_unsigned_to_nat(0u);
v___x_508_ = lean_nat_dec_eq(v___x_506_, v___x_507_);
if (v___x_508_ == 0)
{
lean_object* v___f_509_; lean_object* v___y_511_; lean_object* v___y_512_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___y_525_; uint8_t v___x_527_; 
v___f_509_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__10));
v___x_522_ = lean_unsigned_to_nat(1u);
v___x_523_ = lean_nat_sub(v___x_506_, v___x_522_);
v___x_527_ = lean_nat_dec_le(v___x_507_, v___x_523_);
if (v___x_527_ == 0)
{
lean_inc(v___x_523_);
v___y_525_ = v___x_523_;
goto v___jp_524_;
}
else
{
v___y_525_ = v___x_507_;
goto v___jp_524_;
}
v___jp_510_:
{
size_t v___x_513_; lean_object* v___x_514_; uint8_t v___x_515_; 
v___x_513_ = lean_usize_of_nat(v___x_506_);
v___x_514_ = lean_usize_to_nat(v___x_513_);
v___x_515_ = lean_nat_dec_eq(v___x_514_, v___x_506_);
lean_dec(v___x_514_);
if (v___x_515_ == 0)
{
lean_object* v___x_516_; lean_object* v___x_517_; 
v___x_516_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_509_, v___x_506_, v_decls_505_, v___y_511_, v___y_512_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_512_);
v___x_517_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_517_, 0, v___x_516_);
return v___x_517_;
}
else
{
size_t v_lo_518_; size_t v_hi_519_; lean_object* v___x_520_; lean_object* v___x_521_; 
v_lo_518_ = lean_usize_of_nat(v___y_511_);
lean_dec(v___y_511_);
v_hi_519_ = lean_usize_of_nat(v___y_512_);
lean_dec(v___y_512_);
v___x_520_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_box(0), v___f_509_, v___x_506_, v_decls_505_, v_lo_518_, v_hi_519_, v_lo_518_, v_lo_518_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
v___x_521_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_521_, 0, v___x_520_);
return v___x_521_;
}
}
v___jp_524_:
{
uint8_t v___x_526_; 
v___x_526_ = lean_nat_dec_le(v___y_525_, v___x_523_);
if (v___x_526_ == 0)
{
lean_dec(v___x_523_);
lean_inc(v___y_525_);
v___y_511_ = v___y_525_;
v___y_512_ = v___y_525_;
goto v___jp_510_;
}
else
{
v___y_511_ = v___y_525_;
v___y_512_ = v___x_523_;
goto v___jp_510_;
}
}
}
else
{
lean_object* v___x_528_; 
v___x_528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_528_, 0, v_decls_505_);
return v___x_528_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___boxed(lean_object* v_pu_529_, lean_object* v_decls_530_, lean_object* v_a_531_, lean_object* v_a_532_, lean_object* v_a_533_, lean_object* v_a_534_, lean_object* v_a_535_){
_start:
{
uint8_t v_pu_boxed_536_; lean_object* v_res_537_; 
v_pu_boxed_536_ = lean_unbox(v_pu_529_);
v_res_537_ = l_Lean_Compiler_LCNF_Probe_sortedBySize(v_pu_boxed_536_, v_decls_530_, v_a_531_, v_a_532_, v_a_533_, v_a_534_);
lean_dec(v_a_534_);
lean_dec_ref(v_a_533_);
lean_dec(v_a_532_);
lean_dec_ref(v_a_531_);
return v_res_537_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUnique___redArg___lam__0(lean_object* v_inst_538_, lean_object* v_inst_539_, lean_object* v_a_540_, lean_object* v_x_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_, lean_object* v___y_546_){
_start:
{
lean_object* v___x_548_; 
lean_inc(v_a_540_);
lean_inc_ref(v_inst_539_);
lean_inc_ref(v_inst_538_);
v___x_548_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v_inst_538_, v_inst_539_, v___y_542_, v_a_540_);
if (lean_obj_tag(v___x_548_) == 1)
{
lean_object* v_val_549_; lean_object* v___x_551_; uint8_t v_isShared_552_; uint8_t v_isSharedCheck_560_; 
v_val_549_ = lean_ctor_get(v___x_548_, 0);
v_isSharedCheck_560_ = !lean_is_exclusive(v___x_548_);
if (v_isSharedCheck_560_ == 0)
{
v___x_551_ = v___x_548_;
v_isShared_552_ = v_isSharedCheck_560_;
goto v_resetjp_550_;
}
else
{
lean_inc(v_val_549_);
lean_dec(v___x_548_);
v___x_551_ = lean_box(0);
v_isShared_552_ = v_isSharedCheck_560_;
goto v_resetjp_550_;
}
v_resetjp_550_:
{
lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_557_; 
v___x_553_ = lean_unsigned_to_nat(1u);
v___x_554_ = lean_nat_add(v_val_549_, v___x_553_);
lean_dec(v_val_549_);
v___x_555_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v_inst_538_, v_inst_539_, v___y_542_, v_a_540_, v___x_554_);
if (v_isShared_552_ == 0)
{
lean_ctor_set(v___x_551_, 0, v___x_555_);
v___x_557_ = v___x_551_;
goto v_reusejp_556_;
}
else
{
lean_object* v_reuseFailAlloc_559_; 
v_reuseFailAlloc_559_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_559_, 0, v___x_555_);
v___x_557_ = v_reuseFailAlloc_559_;
goto v_reusejp_556_;
}
v_reusejp_556_:
{
lean_object* v___x_558_; 
v___x_558_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_558_, 0, v___x_557_);
return v___x_558_;
}
}
}
else
{
lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; 
lean_dec(v___x_548_);
v___x_561_ = lean_unsigned_to_nat(1u);
v___x_562_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v_inst_538_, v_inst_539_, v___y_542_, v_a_540_, v___x_561_);
v___x_563_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_563_, 0, v___x_562_);
v___x_564_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_564_, 0, v___x_563_);
return v___x_564_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUnique___redArg___lam__0___boxed(lean_object* v_inst_565_, lean_object* v_inst_566_, lean_object* v_a_567_, lean_object* v_x_568_, lean_object* v___y_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_){
_start:
{
lean_object* v_res_575_; 
v_res_575_ = l_Lean_Compiler_LCNF_Probe_countUnique___redArg___lam__0(v_inst_565_, v_inst_566_, v_a_567_, v_x_568_, v___y_569_, v___y_570_, v___y_571_, v___y_572_, v___y_573_);
lean_dec(v___y_573_);
lean_dec_ref(v___y_572_);
lean_dec(v___y_571_);
lean_dec_ref(v___y_570_);
return v_res_575_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUnique___redArg___lam__1(lean_object* v_x1_576_, lean_object* v_x2_577_, lean_object* v_x3_578_){
_start:
{
lean_object* v___x_579_; lean_object* v___x_580_; 
v___x_579_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_579_, 0, v_x2_577_);
lean_ctor_set(v___x_579_, 1, v_x3_578_);
v___x_580_ = lean_array_push(v_x1_576_, v___x_579_);
return v___x_580_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUnique___redArg___lam__2(lean_object* v___x_581_, lean_object* v___f_582_, lean_object* v_acc_583_, lean_object* v_l_584_){
_start:
{
lean_object* v___x_585_; 
v___x_585_ = l_Std_DHashMap_Internal_AssocList_foldlM___redArg(v___x_581_, v___f_582_, v_acc_583_, v_l_584_);
return v___x_585_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUnique___redArg(lean_object* v_inst_590_, lean_object* v_inst_591_, lean_object* v_data_592_, lean_object* v_a_593_, lean_object* v_a_594_, lean_object* v_a_595_, lean_object* v_a_596_){
_start:
{
lean_object* v___x_598_; lean_object* v_toApplicative_599_; lean_object* v_toFunctor_600_; lean_object* v_toSeq_601_; lean_object* v_toSeqLeft_602_; lean_object* v_toSeqRight_603_; lean_object* v___f_604_; lean_object* v___f_605_; lean_object* v___f_606_; lean_object* v___f_607_; lean_object* v___x_608_; lean_object* v___f_609_; lean_object* v___f_610_; lean_object* v___f_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v_toApplicative_615_; lean_object* v___x_617_; uint8_t v_isShared_618_; uint8_t v_isSharedCheck_685_; 
v___x_598_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1, &l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1);
v_toApplicative_599_ = lean_ctor_get(v___x_598_, 0);
v_toFunctor_600_ = lean_ctor_get(v_toApplicative_599_, 0);
v_toSeq_601_ = lean_ctor_get(v_toApplicative_599_, 2);
v_toSeqLeft_602_ = lean_ctor_get(v_toApplicative_599_, 3);
v_toSeqRight_603_ = lean_ctor_get(v_toApplicative_599_, 4);
v___f_604_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__2));
v___f_605_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_600_, 2);
v___f_606_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_606_, 0, v_toFunctor_600_);
v___f_607_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_607_, 0, v_toFunctor_600_);
v___x_608_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_608_, 0, v___f_606_);
lean_ctor_set(v___x_608_, 1, v___f_607_);
lean_inc(v_toSeqRight_603_);
v___f_609_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_609_, 0, v_toSeqRight_603_);
lean_inc(v_toSeqLeft_602_);
v___f_610_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_610_, 0, v_toSeqLeft_602_);
lean_inc(v_toSeq_601_);
v___f_611_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_611_, 0, v_toSeq_601_);
v___x_612_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_612_, 0, v___x_608_);
lean_ctor_set(v___x_612_, 1, v___f_604_);
lean_ctor_set(v___x_612_, 2, v___f_611_);
lean_ctor_set(v___x_612_, 3, v___f_610_);
lean_ctor_set(v___x_612_, 4, v___f_609_);
v___x_613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_613_, 0, v___x_612_);
lean_ctor_set(v___x_613_, 1, v___f_605_);
v___x_614_ = l_StateRefT_x27_instMonad___redArg(v___x_613_);
v_toApplicative_615_ = lean_ctor_get(v___x_614_, 0);
v_isSharedCheck_685_ = !lean_is_exclusive(v___x_614_);
if (v_isSharedCheck_685_ == 0)
{
lean_object* v_unused_686_; 
v_unused_686_ = lean_ctor_get(v___x_614_, 1);
lean_dec(v_unused_686_);
v___x_617_ = v___x_614_;
v_isShared_618_ = v_isSharedCheck_685_;
goto v_resetjp_616_;
}
else
{
lean_inc(v_toApplicative_615_);
lean_dec(v___x_614_);
v___x_617_ = lean_box(0);
v_isShared_618_ = v_isSharedCheck_685_;
goto v_resetjp_616_;
}
v_resetjp_616_:
{
lean_object* v_toFunctor_619_; lean_object* v_toSeq_620_; lean_object* v_toSeqLeft_621_; lean_object* v_toSeqRight_622_; lean_object* v___x_624_; uint8_t v_isShared_625_; uint8_t v_isSharedCheck_683_; 
v_toFunctor_619_ = lean_ctor_get(v_toApplicative_615_, 0);
v_toSeq_620_ = lean_ctor_get(v_toApplicative_615_, 2);
v_toSeqLeft_621_ = lean_ctor_get(v_toApplicative_615_, 3);
v_toSeqRight_622_ = lean_ctor_get(v_toApplicative_615_, 4);
v_isSharedCheck_683_ = !lean_is_exclusive(v_toApplicative_615_);
if (v_isSharedCheck_683_ == 0)
{
lean_object* v_unused_684_; 
v_unused_684_ = lean_ctor_get(v_toApplicative_615_, 1);
lean_dec(v_unused_684_);
v___x_624_ = v_toApplicative_615_;
v_isShared_625_ = v_isSharedCheck_683_;
goto v_resetjp_623_;
}
else
{
lean_inc(v_toSeqRight_622_);
lean_inc(v_toSeqLeft_621_);
lean_inc(v_toSeq_620_);
lean_inc(v_toFunctor_619_);
lean_dec(v_toApplicative_615_);
v___x_624_ = lean_box(0);
v_isShared_625_ = v_isSharedCheck_683_;
goto v_resetjp_623_;
}
v_resetjp_623_:
{
lean_object* v___f_626_; lean_object* v___f_627_; lean_object* v___f_628_; lean_object* v___f_629_; lean_object* v___f_630_; lean_object* v___x_631_; lean_object* v___f_632_; lean_object* v___f_633_; lean_object* v___f_634_; lean_object* v___x_636_; 
v___f_626_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Probe_countUnique___redArg___lam__0___boxed), 10, 2);
lean_closure_set(v___f_626_, 0, v_inst_590_);
lean_closure_set(v___f_626_, 1, v_inst_591_);
v___f_627_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__4));
v___f_628_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__5));
lean_inc_ref(v_toFunctor_619_);
v___f_629_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_629_, 0, v_toFunctor_619_);
v___f_630_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_630_, 0, v_toFunctor_619_);
v___x_631_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_631_, 0, v___f_629_);
lean_ctor_set(v___x_631_, 1, v___f_630_);
v___f_632_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_632_, 0, v_toSeqRight_622_);
v___f_633_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_633_, 0, v_toSeqLeft_621_);
v___f_634_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_634_, 0, v_toSeq_620_);
if (v_isShared_625_ == 0)
{
lean_ctor_set(v___x_624_, 4, v___f_632_);
lean_ctor_set(v___x_624_, 3, v___f_633_);
lean_ctor_set(v___x_624_, 2, v___f_634_);
lean_ctor_set(v___x_624_, 1, v___f_627_);
lean_ctor_set(v___x_624_, 0, v___x_631_);
v___x_636_ = v___x_624_;
goto v_reusejp_635_;
}
else
{
lean_object* v_reuseFailAlloc_682_; 
v_reuseFailAlloc_682_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_682_, 0, v___x_631_);
lean_ctor_set(v_reuseFailAlloc_682_, 1, v___f_627_);
lean_ctor_set(v_reuseFailAlloc_682_, 2, v___f_634_);
lean_ctor_set(v_reuseFailAlloc_682_, 3, v___f_633_);
lean_ctor_set(v_reuseFailAlloc_682_, 4, v___f_632_);
v___x_636_ = v_reuseFailAlloc_682_;
goto v_reusejp_635_;
}
v_reusejp_635_:
{
lean_object* v___x_638_; 
if (v_isShared_618_ == 0)
{
lean_ctor_set(v___x_617_, 1, v___f_628_);
lean_ctor_set(v___x_617_, 0, v___x_636_);
v___x_638_ = v___x_617_;
goto v_reusejp_637_;
}
else
{
lean_object* v_reuseFailAlloc_681_; 
v_reuseFailAlloc_681_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_681_, 0, v___x_636_);
lean_ctor_set(v_reuseFailAlloc_681_, 1, v___f_628_);
v___x_638_ = v_reuseFailAlloc_681_;
goto v_reusejp_637_;
}
v_reusejp_637_:
{
lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v_map_648_; size_t v_sz_649_; size_t v___x_650_; lean_object* v___x_473__overap_651_; lean_object* v___x_652_; 
v___x_639_ = lean_array_get_size(v_data_592_);
v___x_640_ = lean_unsigned_to_nat(0u);
v___x_641_ = lean_unsigned_to_nat(4u);
v___x_642_ = lean_nat_mul(v___x_639_, v___x_641_);
v___x_643_ = lean_unsigned_to_nat(3u);
v___x_644_ = lean_nat_div(v___x_642_, v___x_643_);
lean_dec(v___x_642_);
v___x_645_ = l_Nat_nextPowerOfTwo(v___x_644_);
lean_dec(v___x_644_);
v___x_646_ = lean_box(0);
v___x_647_ = lean_mk_array(v___x_645_, v___x_646_);
v_map_648_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_map_648_, 0, v___x_640_);
lean_ctor_set(v_map_648_, 1, v___x_647_);
v_sz_649_ = lean_array_size(v_data_592_);
v___x_650_ = ((size_t)0ULL);
v___x_473__overap_651_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_638_, v_data_592_, v___f_626_, v_sz_649_, v___x_650_, v_map_648_);
lean_inc(v_a_596_);
lean_inc_ref(v_a_595_);
lean_inc(v_a_594_);
lean_inc_ref(v_a_593_);
v___x_652_ = lean_apply_5(v___x_473__overap_651_, v_a_593_, v_a_594_, v_a_595_, v_a_596_, lean_box(0));
if (lean_ptr_tag(v___x_652_) == 0)
{
lean_object* v_a_653_; lean_object* v___x_655_; uint8_t v_isShared_656_; uint8_t v_isSharedCheck_672_; 
v_a_653_ = lean_ctor_get(v___x_652_, 0);
v_isSharedCheck_672_ = !lean_is_exclusive(v___x_652_);
if (v_isSharedCheck_672_ == 0)
{
v___x_655_ = v___x_652_;
v_isShared_656_ = v_isSharedCheck_672_;
goto v_resetjp_654_;
}
else
{
lean_inc(v_a_653_);
lean_dec(v___x_652_);
v___x_655_ = lean_box(0);
v_isShared_656_ = v_isSharedCheck_672_;
goto v_resetjp_654_;
}
v_resetjp_654_:
{
lean_object* v_size_657_; lean_object* v_buckets_658_; lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; uint8_t v___x_662_; 
v_size_657_ = lean_ctor_get(v_a_653_, 0);
lean_inc(v_size_657_);
v_buckets_658_ = lean_ctor_get(v_a_653_, 1);
lean_inc_ref(v_buckets_658_);
lean_dec(v_a_653_);
v___x_659_ = lean_mk_empty_array_with_capacity(v_size_657_);
lean_dec(v_size_657_);
v___x_660_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__9));
v___x_661_ = lean_array_get_size(v_buckets_658_);
v___x_662_ = lean_nat_dec_lt(v___x_640_, v___x_661_);
if (v___x_662_ == 0)
{
lean_object* v___x_664_; 
lean_dec_ref(v_buckets_658_);
if (v_isShared_656_ == 0)
{
lean_ctor_set(v___x_655_, 0, v___x_659_);
v___x_664_ = v___x_655_;
goto v_reusejp_663_;
}
else
{
lean_object* v_reuseFailAlloc_665_; 
v_reuseFailAlloc_665_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_665_, 0, v___x_659_);
v___x_664_ = v_reuseFailAlloc_665_;
goto v_reusejp_663_;
}
v_reusejp_663_:
{
return v___x_664_;
}
}
else
{
lean_object* v___f_666_; size_t v___x_667_; lean_object* v___x_668_; lean_object* v___x_670_; 
v___f_666_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_countUnique___redArg___closed__1));
v___x_667_ = lean_usize_of_nat(v___x_661_);
v___x_668_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_660_, v___f_666_, v_buckets_658_, v___x_650_, v___x_667_, v___x_659_);
if (v_isShared_656_ == 0)
{
lean_ctor_set(v___x_655_, 0, v___x_668_);
v___x_670_ = v___x_655_;
goto v_reusejp_669_;
}
else
{
lean_object* v_reuseFailAlloc_671_; 
v_reuseFailAlloc_671_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_671_, 0, v___x_668_);
v___x_670_ = v_reuseFailAlloc_671_;
goto v_reusejp_669_;
}
v_reusejp_669_:
{
return v___x_670_;
}
}
}
}
else
{
lean_object* v_a_673_; lean_object* v___x_675_; uint8_t v_isShared_676_; uint8_t v_isSharedCheck_680_; 
v_a_673_ = lean_ctor_get(v___x_652_, 0);
v_isSharedCheck_680_ = !lean_is_exclusive(v___x_652_);
if (v_isSharedCheck_680_ == 0)
{
v___x_675_ = v___x_652_;
v_isShared_676_ = v_isSharedCheck_680_;
goto v_resetjp_674_;
}
else
{
lean_inc(v_a_673_);
lean_dec(v___x_652_);
v___x_675_ = lean_box(0);
v_isShared_676_ = v_isSharedCheck_680_;
goto v_resetjp_674_;
}
v_resetjp_674_:
{
lean_object* v___x_678_; 
if (v_isShared_676_ == 0)
{
v___x_678_ = v___x_675_;
goto v_reusejp_677_;
}
else
{
lean_object* v_reuseFailAlloc_679_; 
v_reuseFailAlloc_679_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_679_, 0, v_a_673_);
v___x_678_ = v_reuseFailAlloc_679_;
goto v_reusejp_677_;
}
v_reusejp_677_:
{
return v___x_678_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUnique___redArg___boxed(lean_object* v_inst_687_, lean_object* v_inst_688_, lean_object* v_data_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_, lean_object* v_a_693_, lean_object* v_a_694_){
_start:
{
lean_object* v_res_695_; 
v_res_695_ = l_Lean_Compiler_LCNF_Probe_countUnique___redArg(v_inst_687_, v_inst_688_, v_data_689_, v_a_690_, v_a_691_, v_a_692_, v_a_693_);
lean_dec(v_a_693_);
lean_dec_ref(v_a_692_);
lean_dec(v_a_691_);
lean_dec_ref(v_a_690_);
return v_res_695_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUnique(lean_object* v_00_u03b1_696_, lean_object* v_inst_697_, lean_object* v_inst_698_, lean_object* v_inst_699_, lean_object* v_data_700_, lean_object* v_a_701_, lean_object* v_a_702_, lean_object* v_a_703_, lean_object* v_a_704_){
_start:
{
lean_object* v___x_706_; 
v___x_706_ = l_Lean_Compiler_LCNF_Probe_countUnique___redArg(v_inst_698_, v_inst_699_, v_data_700_, v_a_701_, v_a_702_, v_a_703_, v_a_704_);
return v___x_706_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUnique___boxed(lean_object* v_00_u03b1_707_, lean_object* v_inst_708_, lean_object* v_inst_709_, lean_object* v_inst_710_, lean_object* v_data_711_, lean_object* v_a_712_, lean_object* v_a_713_, lean_object* v_a_714_, lean_object* v_a_715_, lean_object* v_a_716_){
_start:
{
lean_object* v_res_717_; 
v_res_717_ = l_Lean_Compiler_LCNF_Probe_countUnique(v_00_u03b1_707_, v_inst_708_, v_inst_709_, v_inst_710_, v_data_711_, v_a_712_, v_a_713_, v_a_714_, v_a_715_);
lean_dec(v_a_715_);
lean_dec_ref(v_a_714_);
lean_dec(v_a_713_);
lean_dec_ref(v_a_712_);
lean_dec_ref(v_inst_708_);
return v_res_717_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg___lam__0(lean_object* v_l_718_, lean_object* v_r_719_){
_start:
{
lean_object* v_snd_720_; lean_object* v_snd_721_; uint8_t v___x_722_; 
v_snd_720_ = lean_ctor_get(v_l_718_, 1);
v_snd_721_ = lean_ctor_get(v_r_719_, 1);
v___x_722_ = lean_nat_dec_lt(v_snd_720_, v_snd_721_);
return v___x_722_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg___lam__0___boxed(lean_object* v_l_723_, lean_object* v_r_724_){
_start:
{
uint8_t v_res_725_; lean_object* v_r_726_; 
v_res_725_ = l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg___lam__0(v_l_723_, v_r_724_);
lean_dec_ref(v_r_724_);
lean_dec_ref(v_l_723_);
v_r_726_ = lean_box(v_res_725_);
return v_r_726_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg(lean_object* v_inst_728_, lean_object* v_inst_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_, lean_object* v_a_733_, lean_object* v_a_734_){
_start:
{
lean_object* v___f_736_; lean_object* v___x_737_; 
v___f_736_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg___closed__0));
v___x_737_ = l_Lean_Compiler_LCNF_Probe_countUnique___redArg(v_inst_728_, v_inst_729_, v_a_730_, v_a_731_, v_a_732_, v_a_733_, v_a_734_);
if (lean_ptr_tag(v___x_737_) == 0)
{
lean_object* v_a_738_; lean_object* v___x_739_; lean_object* v___y_741_; lean_object* v___y_742_; lean_object* v___x_752_; uint8_t v___x_753_; 
v_a_738_ = lean_ctor_get(v___x_737_, 0);
v___x_739_ = lean_array_get_size(v_a_738_);
v___x_752_ = lean_unsigned_to_nat(0u);
v___x_753_ = lean_nat_dec_eq(v___x_739_, v___x_752_);
if (v___x_753_ == 0)
{
lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___y_757_; uint8_t v___x_759_; 
lean_inc(v_a_738_);
lean_dec_ref_known(v___x_737_, 1);
v___x_754_ = lean_unsigned_to_nat(1u);
v___x_755_ = lean_nat_sub(v___x_739_, v___x_754_);
v___x_759_ = lean_nat_dec_le(v___x_752_, v___x_755_);
if (v___x_759_ == 0)
{
lean_inc(v___x_755_);
v___y_757_ = v___x_755_;
goto v___jp_756_;
}
else
{
v___y_757_ = v___x_752_;
goto v___jp_756_;
}
v___jp_756_:
{
uint8_t v___x_758_; 
v___x_758_ = lean_nat_dec_le(v___y_757_, v___x_755_);
if (v___x_758_ == 0)
{
lean_dec(v___x_755_);
lean_inc(v___y_757_);
v___y_741_ = v___y_757_;
v___y_742_ = v___y_757_;
goto v___jp_740_;
}
else
{
v___y_741_ = v___y_757_;
v___y_742_ = v___x_755_;
goto v___jp_740_;
}
}
}
else
{
return v___x_737_;
}
v___jp_740_:
{
size_t v___x_743_; lean_object* v___x_744_; uint8_t v___x_745_; 
v___x_743_ = lean_usize_of_nat(v___x_739_);
v___x_744_ = lean_usize_to_nat(v___x_743_);
v___x_745_ = lean_nat_dec_eq(v___x_744_, v___x_739_);
lean_dec(v___x_744_);
if (v___x_745_ == 0)
{
lean_object* v___x_746_; lean_object* v___x_747_; 
v___x_746_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_736_, v___x_739_, v_a_738_, v___y_741_, v___y_742_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_742_);
v___x_747_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_747_, 0, v___x_746_);
return v___x_747_;
}
else
{
size_t v_lo_748_; size_t v_hi_749_; lean_object* v___x_750_; lean_object* v___x_751_; 
v_lo_748_ = lean_usize_of_nat(v___y_741_);
lean_dec(v___y_741_);
v_hi_749_ = lean_usize_of_nat(v___y_742_);
lean_dec(v___y_742_);
v___x_750_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_box(0), v___f_736_, v___x_739_, v_a_738_, v_lo_748_, v_hi_749_, v_lo_748_, v_lo_748_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
v___x_751_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_751_, 0, v___x_750_);
return v___x_751_;
}
}
}
else
{
return v___x_737_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg___boxed(lean_object* v_inst_760_, lean_object* v_inst_761_, lean_object* v_a_762_, lean_object* v_a_763_, lean_object* v_a_764_, lean_object* v_a_765_, lean_object* v_a_766_, lean_object* v_a_767_){
_start:
{
lean_object* v_res_768_; 
v_res_768_ = l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg(v_inst_760_, v_inst_761_, v_a_762_, v_a_763_, v_a_764_, v_a_765_, v_a_766_);
lean_dec(v_a_766_);
lean_dec_ref(v_a_765_);
lean_dec(v_a_764_);
lean_dec_ref(v_a_763_);
return v_res_768_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUniqueSorted(lean_object* v_00_u03b1_769_, lean_object* v_inst_770_, lean_object* v_inst_771_, lean_object* v_inst_772_, lean_object* v_inst_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_, lean_object* v_a_777_, lean_object* v_a_778_){
_start:
{
lean_object* v___f_780_; lean_object* v___x_781_; 
v___f_780_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg___closed__0));
v___x_781_ = l_Lean_Compiler_LCNF_Probe_countUnique___redArg(v_inst_771_, v_inst_772_, v_a_774_, v_a_775_, v_a_776_, v_a_777_, v_a_778_);
if (lean_ptr_tag(v___x_781_) == 0)
{
lean_object* v_a_782_; lean_object* v___x_783_; lean_object* v___y_785_; lean_object* v___y_786_; lean_object* v___x_796_; uint8_t v___x_797_; 
v_a_782_ = lean_ctor_get(v___x_781_, 0);
v___x_783_ = lean_array_get_size(v_a_782_);
v___x_796_ = lean_unsigned_to_nat(0u);
v___x_797_ = lean_nat_dec_eq(v___x_783_, v___x_796_);
if (v___x_797_ == 0)
{
lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___y_801_; uint8_t v___x_803_; 
lean_inc(v_a_782_);
lean_dec_ref_known(v___x_781_, 1);
v___x_798_ = lean_unsigned_to_nat(1u);
v___x_799_ = lean_nat_sub(v___x_783_, v___x_798_);
v___x_803_ = lean_nat_dec_le(v___x_796_, v___x_799_);
if (v___x_803_ == 0)
{
lean_inc(v___x_799_);
v___y_801_ = v___x_799_;
goto v___jp_800_;
}
else
{
v___y_801_ = v___x_796_;
goto v___jp_800_;
}
v___jp_800_:
{
uint8_t v___x_802_; 
v___x_802_ = lean_nat_dec_le(v___y_801_, v___x_799_);
if (v___x_802_ == 0)
{
lean_dec(v___x_799_);
lean_inc(v___y_801_);
v___y_785_ = v___y_801_;
v___y_786_ = v___y_801_;
goto v___jp_784_;
}
else
{
v___y_785_ = v___y_801_;
v___y_786_ = v___x_799_;
goto v___jp_784_;
}
}
}
else
{
return v___x_781_;
}
v___jp_784_:
{
size_t v___x_787_; lean_object* v___x_788_; uint8_t v___x_789_; 
v___x_787_ = lean_usize_of_nat(v___x_783_);
v___x_788_ = lean_usize_to_nat(v___x_787_);
v___x_789_ = lean_nat_dec_eq(v___x_788_, v___x_783_);
lean_dec(v___x_788_);
if (v___x_789_ == 0)
{
lean_object* v___x_790_; lean_object* v___x_791_; 
v___x_790_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_780_, v___x_783_, v_a_782_, v___y_785_, v___y_786_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_786_);
v___x_791_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_791_, 0, v___x_790_);
return v___x_791_;
}
else
{
size_t v_lo_792_; size_t v_hi_793_; lean_object* v___x_794_; lean_object* v___x_795_; 
v_lo_792_ = lean_usize_of_nat(v___y_785_);
lean_dec(v___y_785_);
v_hi_793_ = lean_usize_of_nat(v___y_786_);
lean_dec(v___y_786_);
v___x_794_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_box(0), v___f_780_, v___x_783_, v_a_782_, v_lo_792_, v_hi_793_, v_lo_792_, v_lo_792_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
v___x_795_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_795_, 0, v___x_794_);
return v___x_795_;
}
}
}
else
{
return v___x_781_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUniqueSorted___boxed(lean_object* v_00_u03b1_804_, lean_object* v_inst_805_, lean_object* v_inst_806_, lean_object* v_inst_807_, lean_object* v_inst_808_, lean_object* v_a_809_, lean_object* v_a_810_, lean_object* v_a_811_, lean_object* v_a_812_, lean_object* v_a_813_, lean_object* v_a_814_){
_start:
{
lean_object* v_res_815_; 
v_res_815_ = l_Lean_Compiler_LCNF_Probe_countUniqueSorted(v_00_u03b1_804_, v_inst_805_, v_inst_806_, v_inst_807_, v_inst_808_, v_a_809_, v_a_810_, v_a_811_, v_a_812_, v_a_813_);
lean_dec(v_a_813_);
lean_dec_ref(v_a_812_);
lean_dec(v_a_811_);
lean_dec_ref(v_a_810_);
lean_dec(v_inst_808_);
lean_dec_ref(v_inst_805_);
return v_res_815_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go(uint8_t v_pu_816_, lean_object* v_c_817_, lean_object* v_a_818_, lean_object* v_a_819_, lean_object* v_a_820_, lean_object* v_a_821_, lean_object* v_a_822_){
_start:
{
switch(lean_ptr_tag(v_c_817_))
{
case 0:
{
lean_object* v_decl_824_; lean_object* v_k_825_; lean_object* v___x_826_; lean_object* v_value_827_; lean_object* v___x_828_; lean_object* v___x_829_; 
v_decl_824_ = lean_ctor_get(v_c_817_, 0);
lean_inc_ref(v_decl_824_);
v_k_825_ = lean_ctor_get(v_c_817_, 1);
lean_inc_ref(v_k_825_);
lean_dec_ref_known(v_c_817_, 2);
v___x_826_ = lean_st_ref_take(v_a_818_);
v_value_827_ = lean_ctor_get(v_decl_824_, 3);
lean_inc(v_value_827_);
lean_dec_ref(v_decl_824_);
v___x_828_ = lean_array_push(v___x_826_, v_value_827_);
v___x_829_ = lean_st_ref_put(v_a_818_, v___x_828_);
v_c_817_ = v_k_825_;
goto _start;
}
case 1:
{
lean_object* v_decl_831_; lean_object* v_k_832_; lean_object* v_value_833_; lean_object* v___x_834_; 
v_decl_831_ = lean_ctor_get(v_c_817_, 0);
lean_inc_ref(v_decl_831_);
v_k_832_ = lean_ctor_get(v_c_817_, 1);
lean_inc_ref(v_k_832_);
lean_dec_ref_known(v_c_817_, 2);
v_value_833_ = lean_ctor_get(v_decl_831_, 4);
lean_inc_ref(v_value_833_);
lean_dec_ref(v_decl_831_);
v___x_834_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go(v_pu_816_, v_value_833_, v_a_818_, v_a_819_, v_a_820_, v_a_821_, v_a_822_);
if (lean_ptr_tag(v___x_834_) == 0)
{
lean_dec_ref_known(v___x_834_, 1);
v_c_817_ = v_k_832_;
goto _start;
}
else
{
lean_dec_ref(v_k_832_);
return v___x_834_;
}
}
case 2:
{
lean_object* v_decl_836_; lean_object* v_k_837_; lean_object* v_value_838_; lean_object* v___x_839_; 
v_decl_836_ = lean_ctor_get(v_c_817_, 0);
lean_inc_ref(v_decl_836_);
v_k_837_ = lean_ctor_get(v_c_817_, 1);
lean_inc_ref(v_k_837_);
lean_dec_ref_known(v_c_817_, 2);
v_value_838_ = lean_ctor_get(v_decl_836_, 4);
lean_inc_ref(v_value_838_);
lean_dec_ref(v_decl_836_);
v___x_839_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go(v_pu_816_, v_value_838_, v_a_818_, v_a_819_, v_a_820_, v_a_821_, v_a_822_);
if (lean_ptr_tag(v___x_839_) == 0)
{
lean_dec_ref_known(v___x_839_, 1);
v_c_817_ = v_k_837_;
goto _start;
}
else
{
lean_dec_ref(v_k_837_);
return v___x_839_;
}
}
case 4:
{
lean_object* v_cases_841_; lean_object* v___x_843_; uint8_t v_isShared_844_; uint8_t v_isSharedCheck_856_; 
v_cases_841_ = lean_ctor_get(v_c_817_, 0);
v_isSharedCheck_856_ = !lean_is_exclusive(v_c_817_);
if (v_isSharedCheck_856_ == 0)
{
v___x_843_ = v_c_817_;
v_isShared_844_ = v_isSharedCheck_856_;
goto v_resetjp_842_;
}
else
{
lean_inc(v_cases_841_);
lean_dec(v_c_817_);
v___x_843_ = lean_box(0);
v_isShared_844_ = v_isSharedCheck_856_;
goto v_resetjp_842_;
}
v_resetjp_842_:
{
lean_object* v_alts_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; uint8_t v___x_849_; 
v_alts_845_ = lean_ctor_get(v_cases_841_, 3);
lean_inc_ref(v_alts_845_);
lean_dec_ref(v_cases_841_);
v___x_846_ = lean_unsigned_to_nat(0u);
v___x_847_ = lean_array_get_size(v_alts_845_);
v___x_848_ = lean_box(0);
v___x_849_ = lean_nat_dec_lt(v___x_846_, v___x_847_);
if (v___x_849_ == 0)
{
lean_object* v___x_851_; 
lean_dec_ref(v_alts_845_);
if (v_isShared_844_ == 0)
{
lean_ctor_set_tag(v___x_843_, 0);
lean_ctor_set(v___x_843_, 0, v___x_848_);
v___x_851_ = v___x_843_;
goto v_reusejp_850_;
}
else
{
lean_object* v_reuseFailAlloc_852_; 
v_reuseFailAlloc_852_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_852_, 0, v___x_848_);
v___x_851_ = v_reuseFailAlloc_852_;
goto v_reusejp_850_;
}
v_reusejp_850_:
{
return v___x_851_;
}
}
else
{
size_t v___x_853_; size_t v___x_854_; lean_object* v___x_855_; 
lean_del_object(v___x_843_);
v___x_853_ = ((size_t)0ULL);
v___x_854_ = lean_usize_of_nat(v___x_847_);
v___x_855_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go_spec__0(v_pu_816_, v_alts_845_, v___x_853_, v___x_854_, v___x_848_, v_a_818_, v_a_819_, v_a_820_, v_a_821_, v_a_822_);
lean_dec_ref(v_alts_845_);
return v___x_855_;
}
}
}
case 7:
{
lean_object* v_k_857_; 
v_k_857_ = lean_ctor_get(v_c_817_, 3);
lean_inc_ref(v_k_857_);
lean_dec_ref_known(v_c_817_, 4);
v_c_817_ = v_k_857_;
goto _start;
}
case 8:
{
lean_object* v_k_859_; 
v_k_859_ = lean_ctor_get(v_c_817_, 3);
lean_inc_ref(v_k_859_);
lean_dec_ref_known(v_c_817_, 4);
v_c_817_ = v_k_859_;
goto _start;
}
case 9:
{
lean_object* v_k_861_; 
v_k_861_ = lean_ctor_get(v_c_817_, 5);
lean_inc_ref(v_k_861_);
lean_dec_ref_known(v_c_817_, 6);
v_c_817_ = v_k_861_;
goto _start;
}
case 10:
{
lean_object* v_k_863_; 
v_k_863_ = lean_ctor_get(v_c_817_, 2);
lean_inc_ref(v_k_863_);
lean_dec_ref_known(v_c_817_, 3);
v_c_817_ = v_k_863_;
goto _start;
}
case 11:
{
lean_object* v_k_865_; 
v_k_865_ = lean_ctor_get(v_c_817_, 2);
lean_inc_ref(v_k_865_);
lean_dec_ref_known(v_c_817_, 3);
v_c_817_ = v_k_865_;
goto _start;
}
case 12:
{
lean_object* v_k_867_; 
v_k_867_ = lean_ctor_get(v_c_817_, 3);
lean_inc_ref(v_k_867_);
lean_dec_ref_known(v_c_817_, 4);
v_c_817_ = v_k_867_;
goto _start;
}
case 13:
{
lean_object* v_k_869_; 
v_k_869_ = lean_ctor_get(v_c_817_, 1);
lean_inc_ref(v_k_869_);
lean_dec_ref_known(v_c_817_, 2);
v_c_817_ = v_k_869_;
goto _start;
}
default: 
{
lean_object* v___x_871_; lean_object* v___x_872_; 
lean_dec_ref(v_c_817_);
v___x_871_ = lean_box(0);
v___x_872_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_872_, 0, v___x_871_);
return v___x_872_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go_spec__0(uint8_t v_pu_873_, lean_object* v_as_874_, size_t v_i_875_, size_t v_stop_876_, lean_object* v_b_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_, lean_object* v___y_882_){
_start:
{
lean_object* v___y_885_; uint8_t v___x_891_; 
v___x_891_ = lean_usize_dec_eq(v_i_875_, v_stop_876_);
if (v___x_891_ == 0)
{
lean_object* v___x_892_; 
v___x_892_ = lean_array_uget_borrowed(v_as_874_, v_i_875_);
switch(lean_obj_tag(v___x_892_))
{
case 0:
{
lean_object* v_code_893_; 
v_code_893_ = lean_ctor_get(v___x_892_, 2);
lean_inc_ref(v_code_893_);
v___y_885_ = v_code_893_;
goto v___jp_884_;
}
case 1:
{
lean_object* v_code_894_; 
v_code_894_ = lean_ctor_get(v___x_892_, 1);
lean_inc_ref(v_code_894_);
v___y_885_ = v_code_894_;
goto v___jp_884_;
}
case 2:
{
lean_object* v_code_895_; 
v_code_895_ = lean_ctor_get(v___x_892_, 0);
lean_inc_ref(v_code_895_);
v___y_885_ = v_code_895_;
goto v___jp_884_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_896_; 
v___x_896_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_896_, 0, v_b_877_);
return v___x_896_;
}
v___jp_884_:
{
lean_object* v___x_886_; 
v___x_886_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go(v_pu_873_, v___y_885_, v___y_878_, v___y_879_, v___y_880_, v___y_881_, v___y_882_);
if (lean_ptr_tag(v___x_886_) == 0)
{
lean_object* v_a_887_; size_t v___x_888_; size_t v___x_889_; 
v_a_887_ = lean_ctor_get(v___x_886_, 0);
lean_inc(v_a_887_);
lean_dec_ref_known(v___x_886_, 1);
v___x_888_ = ((size_t)1ULL);
v___x_889_ = lean_usize_add(v_i_875_, v___x_888_);
v_i_875_ = v___x_889_;
v_b_877_ = v_a_887_;
goto _start;
}
else
{
return v___x_886_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go_spec__0___boxed(lean_object* v_pu_897_, lean_object* v_as_898_, lean_object* v_i_899_, lean_object* v_stop_900_, lean_object* v_b_901_, lean_object* v___y_902_, lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_, lean_object* v___y_906_, lean_object* v___y_907_){
_start:
{
uint8_t v_pu_boxed_908_; size_t v_i_boxed_909_; size_t v_stop_boxed_910_; lean_object* v_res_911_; 
v_pu_boxed_908_ = lean_unbox(v_pu_897_);
v_i_boxed_909_ = lean_unbox_usize(v_i_899_);
lean_dec(v_i_899_);
v_stop_boxed_910_ = lean_unbox_usize(v_stop_900_);
lean_dec(v_stop_900_);
v_res_911_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go_spec__0(v_pu_boxed_908_, v_as_898_, v_i_boxed_909_, v_stop_boxed_910_, v_b_901_, v___y_902_, v___y_903_, v___y_904_, v___y_905_, v___y_906_);
lean_dec(v___y_906_);
lean_dec_ref(v___y_905_);
lean_dec(v___y_904_);
lean_dec_ref(v___y_903_);
lean_dec(v___y_902_);
lean_dec_ref(v_as_898_);
return v_res_911_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go___boxed(lean_object* v_pu_912_, lean_object* v_c_913_, lean_object* v_a_914_, lean_object* v_a_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_, lean_object* v_a_919_){
_start:
{
uint8_t v_pu_boxed_920_; lean_object* v_res_921_; 
v_pu_boxed_920_ = lean_unbox(v_pu_912_);
v_res_921_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go(v_pu_boxed_920_, v_c_913_, v_a_914_, v_a_915_, v_a_916_, v_a_917_, v_a_918_);
lean_dec(v_a_918_);
lean_dec_ref(v_a_917_);
lean_dec(v_a_916_);
lean_dec_ref(v_a_915_);
lean_dec(v_a_914_);
return v_res_921_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0___redArg(lean_object* v_f_922_, lean_object* v_v_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_){
_start:
{
if (lean_ptr_tag(v_v_923_) == 0)
{
lean_object* v_code_930_; lean_object* v___x_931_; 
v_code_930_ = lean_ctor_get(v_v_923_, 0);
lean_inc_ref(v_code_930_);
lean_dec_ref_known(v_v_923_, 1);
lean_inc(v___y_928_);
lean_inc_ref(v___y_927_);
lean_inc(v___y_926_);
lean_inc_ref(v___y_925_);
lean_inc(v___y_924_);
v___x_931_ = lean_apply_7(v_f_922_, v_code_930_, v___y_924_, v___y_925_, v___y_926_, v___y_927_, v___y_928_, lean_box(0));
return v___x_931_;
}
else
{
lean_object* v___x_933_; uint8_t v_isShared_934_; uint8_t v_isSharedCheck_939_; 
lean_dec_ref(v_f_922_);
v_isSharedCheck_939_ = !lean_is_exclusive(v_v_923_);
if (v_isSharedCheck_939_ == 0)
{
lean_object* v_unused_940_; 
v_unused_940_ = lean_ctor_get(v_v_923_, 0);
lean_dec(v_unused_940_);
v___x_933_ = v_v_923_;
v_isShared_934_ = v_isSharedCheck_939_;
goto v_resetjp_932_;
}
else
{
lean_dec(v_v_923_);
v___x_933_ = lean_box(0);
v_isShared_934_ = v_isSharedCheck_939_;
goto v_resetjp_932_;
}
v_resetjp_932_:
{
lean_object* v___x_935_; lean_object* v___x_937_; 
v___x_935_ = lean_box(0);
if (v_isShared_934_ == 0)
{
lean_ctor_set_tag(v___x_933_, 0);
lean_ctor_set(v___x_933_, 0, v___x_935_);
v___x_937_ = v___x_933_;
goto v_reusejp_936_;
}
else
{
lean_object* v_reuseFailAlloc_938_; 
v_reuseFailAlloc_938_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_938_, 0, v___x_935_);
v___x_937_ = v_reuseFailAlloc_938_;
goto v_reusejp_936_;
}
v_reusejp_936_:
{
return v___x_937_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0___redArg___boxed(lean_object* v_f_941_, lean_object* v_v_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_){
_start:
{
lean_object* v_res_949_; 
v_res_949_ = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0___redArg(v_f_941_, v_v_942_, v___y_943_, v___y_944_, v___y_945_, v___y_946_, v___y_947_);
lean_dec(v___y_947_);
lean_dec_ref(v___y_946_);
lean_dec(v___y_945_);
lean_dec_ref(v___y_944_);
lean_dec(v___y_943_);
return v_res_949_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0(uint8_t v_pu_950_, lean_object* v_f_951_, lean_object* v_v_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_, lean_object* v___y_957_){
_start:
{
lean_object* v___x_959_; 
v___x_959_ = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0___redArg(v_f_951_, v_v_952_, v___y_953_, v___y_954_, v___y_955_, v___y_956_, v___y_957_);
return v___x_959_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0___boxed(lean_object* v_pu_960_, lean_object* v_f_961_, lean_object* v_v_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_){
_start:
{
uint8_t v_pu_boxed_969_; lean_object* v_res_970_; 
v_pu_boxed_969_ = lean_unbox(v_pu_960_);
v_res_970_ = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0(v_pu_boxed_969_, v_f_961_, v_v_962_, v___y_963_, v___y_964_, v___y_965_, v___y_966_, v___y_967_);
lean_dec(v___y_967_);
lean_dec_ref(v___y_966_);
lean_dec(v___y_965_);
lean_dec_ref(v___y_964_);
lean_dec(v___y_963_);
return v_res_970_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__1(uint8_t v_pu_971_, lean_object* v_as_972_, size_t v_i_973_, size_t v_stop_974_, lean_object* v_b_975_, lean_object* v___y_976_, lean_object* v___y_977_, lean_object* v___y_978_, lean_object* v___y_979_, lean_object* v___y_980_){
_start:
{
uint8_t v___x_982_; 
v___x_982_ = lean_usize_dec_eq(v_i_973_, v_stop_974_);
if (v___x_982_ == 0)
{
lean_object* v___x_983_; lean_object* v_value_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; 
v___x_983_ = lean_array_uget_borrowed(v_as_972_, v_i_973_);
v_value_984_ = lean_ctor_get(v___x_983_, 1);
v___x_985_ = lean_box(v_pu_971_);
v___x_986_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go___boxed), 8, 1);
lean_closure_set(v___x_986_, 0, v___x_985_);
lean_inc_ref(v_value_984_);
v___x_987_ = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0___redArg(v___x_986_, v_value_984_, v___y_976_, v___y_977_, v___y_978_, v___y_979_, v___y_980_);
if (lean_ptr_tag(v___x_987_) == 0)
{
lean_object* v_a_988_; size_t v___x_989_; size_t v___x_990_; 
v_a_988_ = lean_ctor_get(v___x_987_, 0);
lean_inc(v_a_988_);
lean_dec_ref_known(v___x_987_, 1);
v___x_989_ = ((size_t)1ULL);
v___x_990_ = lean_usize_add(v_i_973_, v___x_989_);
v_i_973_ = v___x_990_;
v_b_975_ = v_a_988_;
goto _start;
}
else
{
return v___x_987_;
}
}
else
{
lean_object* v___x_992_; 
v___x_992_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_992_, 0, v_b_975_);
return v___x_992_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__1___boxed(lean_object* v_pu_993_, lean_object* v_as_994_, lean_object* v_i_995_, lean_object* v_stop_996_, lean_object* v_b_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_){
_start:
{
uint8_t v_pu_boxed_1004_; size_t v_i_boxed_1005_; size_t v_stop_boxed_1006_; lean_object* v_res_1007_; 
v_pu_boxed_1004_ = lean_unbox(v_pu_993_);
v_i_boxed_1005_ = lean_unbox_usize(v_i_995_);
lean_dec(v_i_995_);
v_stop_boxed_1006_ = lean_unbox_usize(v_stop_996_);
lean_dec(v_stop_996_);
v_res_1007_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__1(v_pu_boxed_1004_, v_as_994_, v_i_boxed_1005_, v_stop_boxed_1006_, v_b_997_, v___y_998_, v___y_999_, v___y_1000_, v___y_1001_, v___y_1002_);
lean_dec(v___y_1002_);
lean_dec_ref(v___y_1001_);
lean_dec(v___y_1000_);
lean_dec_ref(v___y_999_);
lean_dec(v___y_998_);
lean_dec_ref(v_as_994_);
return v_res_1007_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start(uint8_t v_pu_1008_, lean_object* v_decls_1009_, lean_object* v_a_1010_, lean_object* v_a_1011_, lean_object* v_a_1012_, lean_object* v_a_1013_, lean_object* v_a_1014_){
_start:
{
lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; uint8_t v___x_1019_; 
v___x_1016_ = lean_unsigned_to_nat(0u);
v___x_1017_ = lean_array_get_size(v_decls_1009_);
v___x_1018_ = lean_box(0);
v___x_1019_ = lean_nat_dec_lt(v___x_1016_, v___x_1017_);
if (v___x_1019_ == 0)
{
lean_object* v___x_1020_; 
v___x_1020_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1020_, 0, v___x_1018_);
return v___x_1020_;
}
else
{
size_t v___x_1021_; size_t v___x_1022_; lean_object* v___x_1023_; 
v___x_1021_ = ((size_t)0ULL);
v___x_1022_ = lean_usize_of_nat(v___x_1017_);
v___x_1023_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__1(v_pu_1008_, v_decls_1009_, v___x_1021_, v___x_1022_, v___x_1018_, v_a_1010_, v_a_1011_, v_a_1012_, v_a_1013_, v_a_1014_);
return v___x_1023_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start___boxed(lean_object* v_pu_1024_, lean_object* v_decls_1025_, lean_object* v_a_1026_, lean_object* v_a_1027_, lean_object* v_a_1028_, lean_object* v_a_1029_, lean_object* v_a_1030_, lean_object* v_a_1031_){
_start:
{
uint8_t v_pu_boxed_1032_; lean_object* v_res_1033_; 
v_pu_boxed_1032_ = lean_unbox(v_pu_1024_);
v_res_1033_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start(v_pu_boxed_1032_, v_decls_1025_, v_a_1026_, v_a_1027_, v_a_1028_, v_a_1029_, v_a_1030_);
lean_dec(v_a_1030_);
lean_dec_ref(v_a_1029_);
lean_dec(v_a_1028_);
lean_dec_ref(v_a_1027_);
lean_dec(v_a_1026_);
lean_dec_ref(v_decls_1025_);
return v_res_1033_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_getLetValues(uint8_t v_pu_1036_, lean_object* v_decls_1037_, lean_object* v_a_1038_, lean_object* v_a_1039_, lean_object* v_a_1040_, lean_object* v_a_1041_){
_start:
{
lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; 
v___x_1043_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_getLetValues___closed__0));
v___x_1044_ = lean_st_mk_ref(v___x_1043_);
v___x_1045_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start(v_pu_1036_, v_decls_1037_, v___x_1044_, v_a_1038_, v_a_1039_, v_a_1040_, v_a_1041_);
if (lean_ptr_tag(v___x_1045_) == 0)
{
lean_object* v___x_1047_; uint8_t v_isShared_1048_; uint8_t v_isSharedCheck_1053_; 
v_isSharedCheck_1053_ = !lean_is_exclusive(v___x_1045_);
if (v_isSharedCheck_1053_ == 0)
{
lean_object* v_unused_1054_; 
v_unused_1054_ = lean_ctor_get(v___x_1045_, 0);
lean_dec(v_unused_1054_);
v___x_1047_ = v___x_1045_;
v_isShared_1048_ = v_isSharedCheck_1053_;
goto v_resetjp_1046_;
}
else
{
lean_dec(v___x_1045_);
v___x_1047_ = lean_box(0);
v_isShared_1048_ = v_isSharedCheck_1053_;
goto v_resetjp_1046_;
}
v_resetjp_1046_:
{
lean_object* v___x_1049_; lean_object* v___x_1051_; 
v___x_1049_ = lean_st_ref_get(v___x_1044_);
lean_dec(v___x_1044_);
if (v_isShared_1048_ == 0)
{
lean_ctor_set(v___x_1047_, 0, v___x_1049_);
v___x_1051_ = v___x_1047_;
goto v_reusejp_1050_;
}
else
{
lean_object* v_reuseFailAlloc_1052_; 
v_reuseFailAlloc_1052_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1052_, 0, v___x_1049_);
v___x_1051_ = v_reuseFailAlloc_1052_;
goto v_reusejp_1050_;
}
v_reusejp_1050_:
{
return v___x_1051_;
}
}
}
else
{
lean_object* v_a_1055_; lean_object* v___x_1057_; uint8_t v_isShared_1058_; uint8_t v_isSharedCheck_1062_; 
lean_dec(v___x_1044_);
v_a_1055_ = lean_ctor_get(v___x_1045_, 0);
v_isSharedCheck_1062_ = !lean_is_exclusive(v___x_1045_);
if (v_isSharedCheck_1062_ == 0)
{
v___x_1057_ = v___x_1045_;
v_isShared_1058_ = v_isSharedCheck_1062_;
goto v_resetjp_1056_;
}
else
{
lean_inc(v_a_1055_);
lean_dec(v___x_1045_);
v___x_1057_ = lean_box(0);
v_isShared_1058_ = v_isSharedCheck_1062_;
goto v_resetjp_1056_;
}
v_resetjp_1056_:
{
lean_object* v___x_1060_; 
if (v_isShared_1058_ == 0)
{
v___x_1060_ = v___x_1057_;
goto v_reusejp_1059_;
}
else
{
lean_object* v_reuseFailAlloc_1061_; 
v_reuseFailAlloc_1061_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1061_, 0, v_a_1055_);
v___x_1060_ = v_reuseFailAlloc_1061_;
goto v_reusejp_1059_;
}
v_reusejp_1059_:
{
return v___x_1060_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_getLetValues___boxed(lean_object* v_pu_1063_, lean_object* v_decls_1064_, lean_object* v_a_1065_, lean_object* v_a_1066_, lean_object* v_a_1067_, lean_object* v_a_1068_, lean_object* v_a_1069_){
_start:
{
uint8_t v_pu_boxed_1070_; lean_object* v_res_1071_; 
v_pu_boxed_1070_ = lean_unbox(v_pu_1063_);
v_res_1071_ = l_Lean_Compiler_LCNF_Probe_getLetValues(v_pu_boxed_1070_, v_decls_1064_, v_a_1065_, v_a_1066_, v_a_1067_, v_a_1068_);
lean_dec(v_a_1068_);
lean_dec_ref(v_a_1067_);
lean_dec(v_a_1066_);
lean_dec_ref(v_a_1065_);
lean_dec_ref(v_decls_1064_);
return v_res_1071_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go(uint8_t v_pu_1072_, lean_object* v_code_1073_, lean_object* v_a_1074_, lean_object* v_a_1075_, lean_object* v_a_1076_, lean_object* v_a_1077_, lean_object* v_a_1078_){
_start:
{
switch(lean_ptr_tag(v_code_1073_))
{
case 0:
{
lean_object* v_k_1080_; 
v_k_1080_ = lean_ctor_get(v_code_1073_, 1);
lean_inc_ref(v_k_1080_);
lean_dec_ref_known(v_code_1073_, 2);
v_code_1073_ = v_k_1080_;
goto _start;
}
case 1:
{
lean_object* v_decl_1082_; lean_object* v_k_1083_; lean_object* v_value_1084_; lean_object* v___x_1085_; 
v_decl_1082_ = lean_ctor_get(v_code_1073_, 0);
lean_inc_ref(v_decl_1082_);
v_k_1083_ = lean_ctor_get(v_code_1073_, 1);
lean_inc_ref(v_k_1083_);
lean_dec_ref_known(v_code_1073_, 2);
v_value_1084_ = lean_ctor_get(v_decl_1082_, 4);
lean_inc_ref(v_value_1084_);
lean_dec_ref(v_decl_1082_);
v___x_1085_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go(v_pu_1072_, v_value_1084_, v_a_1074_, v_a_1075_, v_a_1076_, v_a_1077_, v_a_1078_);
if (lean_ptr_tag(v___x_1085_) == 0)
{
lean_dec_ref_known(v___x_1085_, 1);
v_code_1073_ = v_k_1083_;
goto _start;
}
else
{
lean_dec_ref(v_k_1083_);
return v___x_1085_;
}
}
case 2:
{
lean_object* v_decl_1087_; lean_object* v_k_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v_value_1092_; lean_object* v___x_1093_; 
v_decl_1087_ = lean_ctor_get(v_code_1073_, 0);
lean_inc_ref_n(v_decl_1087_, 2);
v_k_1088_ = lean_ctor_get(v_code_1073_, 1);
lean_inc_ref(v_k_1088_);
lean_dec_ref_known(v_code_1073_, 2);
v___x_1089_ = lean_st_ref_take(v_a_1074_);
v___x_1090_ = lean_array_push(v___x_1089_, v_decl_1087_);
v___x_1091_ = lean_st_ref_put(v_a_1074_, v___x_1090_);
v_value_1092_ = lean_ctor_get(v_decl_1087_, 4);
lean_inc_ref(v_value_1092_);
lean_dec_ref(v_decl_1087_);
v___x_1093_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go(v_pu_1072_, v_value_1092_, v_a_1074_, v_a_1075_, v_a_1076_, v_a_1077_, v_a_1078_);
if (lean_ptr_tag(v___x_1093_) == 0)
{
lean_dec_ref_known(v___x_1093_, 1);
v_code_1073_ = v_k_1088_;
goto _start;
}
else
{
lean_dec_ref(v_k_1088_);
return v___x_1093_;
}
}
case 4:
{
lean_object* v_cases_1095_; lean_object* v___x_1097_; uint8_t v_isShared_1098_; uint8_t v_isSharedCheck_1110_; 
v_cases_1095_ = lean_ctor_get(v_code_1073_, 0);
v_isSharedCheck_1110_ = !lean_is_exclusive(v_code_1073_);
if (v_isSharedCheck_1110_ == 0)
{
v___x_1097_ = v_code_1073_;
v_isShared_1098_ = v_isSharedCheck_1110_;
goto v_resetjp_1096_;
}
else
{
lean_inc(v_cases_1095_);
lean_dec(v_code_1073_);
v___x_1097_ = lean_box(0);
v_isShared_1098_ = v_isSharedCheck_1110_;
goto v_resetjp_1096_;
}
v_resetjp_1096_:
{
lean_object* v_alts_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; uint8_t v___x_1103_; 
v_alts_1099_ = lean_ctor_get(v_cases_1095_, 3);
lean_inc_ref(v_alts_1099_);
lean_dec_ref(v_cases_1095_);
v___x_1100_ = lean_unsigned_to_nat(0u);
v___x_1101_ = lean_array_get_size(v_alts_1099_);
v___x_1102_ = lean_box(0);
v___x_1103_ = lean_nat_dec_lt(v___x_1100_, v___x_1101_);
if (v___x_1103_ == 0)
{
lean_object* v___x_1105_; 
lean_dec_ref(v_alts_1099_);
if (v_isShared_1098_ == 0)
{
lean_ctor_set_tag(v___x_1097_, 0);
lean_ctor_set(v___x_1097_, 0, v___x_1102_);
v___x_1105_ = v___x_1097_;
goto v_reusejp_1104_;
}
else
{
lean_object* v_reuseFailAlloc_1106_; 
v_reuseFailAlloc_1106_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1106_, 0, v___x_1102_);
v___x_1105_ = v_reuseFailAlloc_1106_;
goto v_reusejp_1104_;
}
v_reusejp_1104_:
{
return v___x_1105_;
}
}
else
{
size_t v___x_1107_; size_t v___x_1108_; lean_object* v___x_1109_; 
lean_del_object(v___x_1097_);
v___x_1107_ = ((size_t)0ULL);
v___x_1108_ = lean_usize_of_nat(v___x_1101_);
v___x_1109_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go_spec__0(v_pu_1072_, v_alts_1099_, v___x_1107_, v___x_1108_, v___x_1102_, v_a_1074_, v_a_1075_, v_a_1076_, v_a_1077_, v_a_1078_);
lean_dec_ref(v_alts_1099_);
return v___x_1109_;
}
}
}
case 7:
{
lean_object* v_k_1111_; 
v_k_1111_ = lean_ctor_get(v_code_1073_, 3);
lean_inc_ref(v_k_1111_);
lean_dec_ref_known(v_code_1073_, 4);
v_code_1073_ = v_k_1111_;
goto _start;
}
case 8:
{
lean_object* v_k_1113_; 
v_k_1113_ = lean_ctor_get(v_code_1073_, 3);
lean_inc_ref(v_k_1113_);
lean_dec_ref_known(v_code_1073_, 4);
v_code_1073_ = v_k_1113_;
goto _start;
}
case 9:
{
lean_object* v_k_1115_; 
v_k_1115_ = lean_ctor_get(v_code_1073_, 5);
lean_inc_ref(v_k_1115_);
lean_dec_ref_known(v_code_1073_, 6);
v_code_1073_ = v_k_1115_;
goto _start;
}
case 10:
{
lean_object* v_k_1117_; 
v_k_1117_ = lean_ctor_get(v_code_1073_, 2);
lean_inc_ref(v_k_1117_);
lean_dec_ref_known(v_code_1073_, 3);
v_code_1073_ = v_k_1117_;
goto _start;
}
case 11:
{
lean_object* v_k_1119_; 
v_k_1119_ = lean_ctor_get(v_code_1073_, 2);
lean_inc_ref(v_k_1119_);
lean_dec_ref_known(v_code_1073_, 3);
v_code_1073_ = v_k_1119_;
goto _start;
}
case 12:
{
lean_object* v_k_1121_; 
v_k_1121_ = lean_ctor_get(v_code_1073_, 3);
lean_inc_ref(v_k_1121_);
lean_dec_ref_known(v_code_1073_, 4);
v_code_1073_ = v_k_1121_;
goto _start;
}
case 13:
{
lean_object* v_k_1123_; 
v_k_1123_ = lean_ctor_get(v_code_1073_, 1);
lean_inc_ref(v_k_1123_);
lean_dec_ref_known(v_code_1073_, 2);
v_code_1073_ = v_k_1123_;
goto _start;
}
default: 
{
lean_object* v___x_1125_; lean_object* v___x_1126_; 
lean_dec_ref(v_code_1073_);
v___x_1125_ = lean_box(0);
v___x_1126_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1126_, 0, v___x_1125_);
return v___x_1126_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go_spec__0(uint8_t v_pu_1127_, lean_object* v_as_1128_, size_t v_i_1129_, size_t v_stop_1130_, lean_object* v_b_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_){
_start:
{
lean_object* v___y_1139_; uint8_t v___x_1145_; 
v___x_1145_ = lean_usize_dec_eq(v_i_1129_, v_stop_1130_);
if (v___x_1145_ == 0)
{
lean_object* v___x_1146_; 
v___x_1146_ = lean_array_uget_borrowed(v_as_1128_, v_i_1129_);
switch(lean_obj_tag(v___x_1146_))
{
case 0:
{
lean_object* v_code_1147_; 
v_code_1147_ = lean_ctor_get(v___x_1146_, 2);
lean_inc_ref(v_code_1147_);
v___y_1139_ = v_code_1147_;
goto v___jp_1138_;
}
case 1:
{
lean_object* v_code_1148_; 
v_code_1148_ = lean_ctor_get(v___x_1146_, 1);
lean_inc_ref(v_code_1148_);
v___y_1139_ = v_code_1148_;
goto v___jp_1138_;
}
case 2:
{
lean_object* v_code_1149_; 
v_code_1149_ = lean_ctor_get(v___x_1146_, 0);
lean_inc_ref(v_code_1149_);
v___y_1139_ = v_code_1149_;
goto v___jp_1138_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_1150_; 
v___x_1150_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1150_, 0, v_b_1131_);
return v___x_1150_;
}
v___jp_1138_:
{
lean_object* v___x_1140_; 
v___x_1140_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go(v_pu_1127_, v___y_1139_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_);
if (lean_ptr_tag(v___x_1140_) == 0)
{
lean_object* v_a_1141_; size_t v___x_1142_; size_t v___x_1143_; 
v_a_1141_ = lean_ctor_get(v___x_1140_, 0);
lean_inc(v_a_1141_);
lean_dec_ref_known(v___x_1140_, 1);
v___x_1142_ = ((size_t)1ULL);
v___x_1143_ = lean_usize_add(v_i_1129_, v___x_1142_);
v_i_1129_ = v___x_1143_;
v_b_1131_ = v_a_1141_;
goto _start;
}
else
{
return v___x_1140_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go_spec__0___boxed(lean_object* v_pu_1151_, lean_object* v_as_1152_, lean_object* v_i_1153_, lean_object* v_stop_1154_, lean_object* v_b_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_){
_start:
{
uint8_t v_pu_boxed_1162_; size_t v_i_boxed_1163_; size_t v_stop_boxed_1164_; lean_object* v_res_1165_; 
v_pu_boxed_1162_ = lean_unbox(v_pu_1151_);
v_i_boxed_1163_ = lean_unbox_usize(v_i_1153_);
lean_dec(v_i_1153_);
v_stop_boxed_1164_ = lean_unbox_usize(v_stop_1154_);
lean_dec(v_stop_1154_);
v_res_1165_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go_spec__0(v_pu_boxed_1162_, v_as_1152_, v_i_boxed_1163_, v_stop_boxed_1164_, v_b_1155_, v___y_1156_, v___y_1157_, v___y_1158_, v___y_1159_, v___y_1160_);
lean_dec(v___y_1160_);
lean_dec_ref(v___y_1159_);
lean_dec(v___y_1158_);
lean_dec_ref(v___y_1157_);
lean_dec(v___y_1156_);
lean_dec_ref(v_as_1152_);
return v_res_1165_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go___boxed(lean_object* v_pu_1166_, lean_object* v_code_1167_, lean_object* v_a_1168_, lean_object* v_a_1169_, lean_object* v_a_1170_, lean_object* v_a_1171_, lean_object* v_a_1172_, lean_object* v_a_1173_){
_start:
{
uint8_t v_pu_boxed_1174_; lean_object* v_res_1175_; 
v_pu_boxed_1174_ = lean_unbox(v_pu_1166_);
v_res_1175_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go(v_pu_boxed_1174_, v_code_1167_, v_a_1168_, v_a_1169_, v_a_1170_, v_a_1171_, v_a_1172_);
lean_dec(v_a_1172_);
lean_dec_ref(v_a_1171_);
lean_dec(v_a_1170_);
lean_dec_ref(v_a_1169_);
lean_dec(v_a_1168_);
return v_res_1175_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0___redArg(lean_object* v_f_1176_, lean_object* v_v_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_){
_start:
{
if (lean_ptr_tag(v_v_1177_) == 0)
{
lean_object* v_code_1184_; lean_object* v___x_1185_; 
v_code_1184_ = lean_ctor_get(v_v_1177_, 0);
lean_inc_ref(v_code_1184_);
lean_dec_ref_known(v_v_1177_, 1);
lean_inc(v___y_1182_);
lean_inc_ref(v___y_1181_);
lean_inc(v___y_1180_);
lean_inc_ref(v___y_1179_);
lean_inc(v___y_1178_);
v___x_1185_ = lean_apply_7(v_f_1176_, v_code_1184_, v___y_1178_, v___y_1179_, v___y_1180_, v___y_1181_, v___y_1182_, lean_box(0));
return v___x_1185_;
}
else
{
lean_object* v___x_1187_; uint8_t v_isShared_1188_; uint8_t v_isSharedCheck_1193_; 
lean_dec_ref(v_f_1176_);
v_isSharedCheck_1193_ = !lean_is_exclusive(v_v_1177_);
if (v_isSharedCheck_1193_ == 0)
{
lean_object* v_unused_1194_; 
v_unused_1194_ = lean_ctor_get(v_v_1177_, 0);
lean_dec(v_unused_1194_);
v___x_1187_ = v_v_1177_;
v_isShared_1188_ = v_isSharedCheck_1193_;
goto v_resetjp_1186_;
}
else
{
lean_dec(v_v_1177_);
v___x_1187_ = lean_box(0);
v_isShared_1188_ = v_isSharedCheck_1193_;
goto v_resetjp_1186_;
}
v_resetjp_1186_:
{
lean_object* v___x_1189_; lean_object* v___x_1191_; 
v___x_1189_ = lean_box(0);
if (v_isShared_1188_ == 0)
{
lean_ctor_set_tag(v___x_1187_, 0);
lean_ctor_set(v___x_1187_, 0, v___x_1189_);
v___x_1191_ = v___x_1187_;
goto v_reusejp_1190_;
}
else
{
lean_object* v_reuseFailAlloc_1192_; 
v_reuseFailAlloc_1192_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1192_, 0, v___x_1189_);
v___x_1191_ = v_reuseFailAlloc_1192_;
goto v_reusejp_1190_;
}
v_reusejp_1190_:
{
return v___x_1191_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0___redArg___boxed(lean_object* v_f_1195_, lean_object* v_v_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_){
_start:
{
lean_object* v_res_1203_; 
v_res_1203_ = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0___redArg(v_f_1195_, v_v_1196_, v___y_1197_, v___y_1198_, v___y_1199_, v___y_1200_, v___y_1201_);
lean_dec(v___y_1201_);
lean_dec_ref(v___y_1200_);
lean_dec(v___y_1199_);
lean_dec_ref(v___y_1198_);
lean_dec(v___y_1197_);
return v_res_1203_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0(uint8_t v_pu_1204_, lean_object* v_f_1205_, lean_object* v_v_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_){
_start:
{
lean_object* v___x_1213_; 
v___x_1213_ = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0___redArg(v_f_1205_, v_v_1206_, v___y_1207_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_);
return v___x_1213_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0___boxed(lean_object* v_pu_1214_, lean_object* v_f_1215_, lean_object* v_v_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_){
_start:
{
uint8_t v_pu_boxed_1223_; lean_object* v_res_1224_; 
v_pu_boxed_1223_ = lean_unbox(v_pu_1214_);
v_res_1224_ = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0(v_pu_boxed_1223_, v_f_1215_, v_v_1216_, v___y_1217_, v___y_1218_, v___y_1219_, v___y_1220_, v___y_1221_);
lean_dec(v___y_1221_);
lean_dec_ref(v___y_1220_);
lean_dec(v___y_1219_);
lean_dec_ref(v___y_1218_);
lean_dec(v___y_1217_);
return v_res_1224_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__1(uint8_t v_pu_1225_, lean_object* v_as_1226_, size_t v_i_1227_, size_t v_stop_1228_, lean_object* v_b_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_){
_start:
{
uint8_t v___x_1236_; 
v___x_1236_ = lean_usize_dec_eq(v_i_1227_, v_stop_1228_);
if (v___x_1236_ == 0)
{
lean_object* v___x_1237_; lean_object* v_value_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; 
v___x_1237_ = lean_array_uget_borrowed(v_as_1226_, v_i_1227_);
v_value_1238_ = lean_ctor_get(v___x_1237_, 1);
v___x_1239_ = lean_box(v_pu_1225_);
v___x_1240_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go___boxed), 8, 1);
lean_closure_set(v___x_1240_, 0, v___x_1239_);
lean_inc_ref(v_value_1238_);
v___x_1241_ = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0___redArg(v___x_1240_, v_value_1238_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_);
if (lean_ptr_tag(v___x_1241_) == 0)
{
lean_object* v_a_1242_; size_t v___x_1243_; size_t v___x_1244_; 
v_a_1242_ = lean_ctor_get(v___x_1241_, 0);
lean_inc(v_a_1242_);
lean_dec_ref_known(v___x_1241_, 1);
v___x_1243_ = ((size_t)1ULL);
v___x_1244_ = lean_usize_add(v_i_1227_, v___x_1243_);
v_i_1227_ = v___x_1244_;
v_b_1229_ = v_a_1242_;
goto _start;
}
else
{
return v___x_1241_;
}
}
else
{
lean_object* v___x_1246_; 
v___x_1246_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1246_, 0, v_b_1229_);
return v___x_1246_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__1___boxed(lean_object* v_pu_1247_, lean_object* v_as_1248_, lean_object* v_i_1249_, lean_object* v_stop_1250_, lean_object* v_b_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_, lean_object* v___y_1256_, lean_object* v___y_1257_){
_start:
{
uint8_t v_pu_boxed_1258_; size_t v_i_boxed_1259_; size_t v_stop_boxed_1260_; lean_object* v_res_1261_; 
v_pu_boxed_1258_ = lean_unbox(v_pu_1247_);
v_i_boxed_1259_ = lean_unbox_usize(v_i_1249_);
lean_dec(v_i_1249_);
v_stop_boxed_1260_ = lean_unbox_usize(v_stop_1250_);
lean_dec(v_stop_1250_);
v_res_1261_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__1(v_pu_boxed_1258_, v_as_1248_, v_i_boxed_1259_, v_stop_boxed_1260_, v_b_1251_, v___y_1252_, v___y_1253_, v___y_1254_, v___y_1255_, v___y_1256_);
lean_dec(v___y_1256_);
lean_dec_ref(v___y_1255_);
lean_dec(v___y_1254_);
lean_dec_ref(v___y_1253_);
lean_dec(v___y_1252_);
lean_dec_ref(v_as_1248_);
return v_res_1261_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start(uint8_t v_pu_1262_, lean_object* v_decls_1263_, lean_object* v_a_1264_, lean_object* v_a_1265_, lean_object* v_a_1266_, lean_object* v_a_1267_, lean_object* v_a_1268_){
_start:
{
lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; uint8_t v___x_1273_; 
v___x_1270_ = lean_unsigned_to_nat(0u);
v___x_1271_ = lean_array_get_size(v_decls_1263_);
v___x_1272_ = lean_box(0);
v___x_1273_ = lean_nat_dec_lt(v___x_1270_, v___x_1271_);
if (v___x_1273_ == 0)
{
lean_object* v___x_1274_; 
v___x_1274_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1274_, 0, v___x_1272_);
return v___x_1274_;
}
else
{
size_t v___x_1275_; size_t v___x_1276_; lean_object* v___x_1277_; 
v___x_1275_ = ((size_t)0ULL);
v___x_1276_ = lean_usize_of_nat(v___x_1271_);
v___x_1277_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__1(v_pu_1262_, v_decls_1263_, v___x_1275_, v___x_1276_, v___x_1272_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_);
return v___x_1277_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start___boxed(lean_object* v_pu_1278_, lean_object* v_decls_1279_, lean_object* v_a_1280_, lean_object* v_a_1281_, lean_object* v_a_1282_, lean_object* v_a_1283_, lean_object* v_a_1284_, lean_object* v_a_1285_){
_start:
{
uint8_t v_pu_boxed_1286_; lean_object* v_res_1287_; 
v_pu_boxed_1286_ = lean_unbox(v_pu_1278_);
v_res_1287_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start(v_pu_boxed_1286_, v_decls_1279_, v_a_1280_, v_a_1281_, v_a_1282_, v_a_1283_, v_a_1284_);
lean_dec(v_a_1284_);
lean_dec_ref(v_a_1283_);
lean_dec(v_a_1282_);
lean_dec_ref(v_a_1281_);
lean_dec(v_a_1280_);
lean_dec_ref(v_decls_1279_);
return v_res_1287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_getJps(uint8_t v_pu_1290_, lean_object* v_decls_1291_, lean_object* v_a_1292_, lean_object* v_a_1293_, lean_object* v_a_1294_, lean_object* v_a_1295_){
_start:
{
lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; 
v___x_1297_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_getJps___closed__0));
v___x_1298_ = lean_st_mk_ref(v___x_1297_);
v___x_1299_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start(v_pu_1290_, v_decls_1291_, v___x_1298_, v_a_1292_, v_a_1293_, v_a_1294_, v_a_1295_);
if (lean_ptr_tag(v___x_1299_) == 0)
{
lean_object* v___x_1301_; uint8_t v_isShared_1302_; uint8_t v_isSharedCheck_1307_; 
v_isSharedCheck_1307_ = !lean_is_exclusive(v___x_1299_);
if (v_isSharedCheck_1307_ == 0)
{
lean_object* v_unused_1308_; 
v_unused_1308_ = lean_ctor_get(v___x_1299_, 0);
lean_dec(v_unused_1308_);
v___x_1301_ = v___x_1299_;
v_isShared_1302_ = v_isSharedCheck_1307_;
goto v_resetjp_1300_;
}
else
{
lean_dec(v___x_1299_);
v___x_1301_ = lean_box(0);
v_isShared_1302_ = v_isSharedCheck_1307_;
goto v_resetjp_1300_;
}
v_resetjp_1300_:
{
lean_object* v___x_1303_; lean_object* v___x_1305_; 
v___x_1303_ = lean_st_ref_get(v___x_1298_);
lean_dec(v___x_1298_);
if (v_isShared_1302_ == 0)
{
lean_ctor_set(v___x_1301_, 0, v___x_1303_);
v___x_1305_ = v___x_1301_;
goto v_reusejp_1304_;
}
else
{
lean_object* v_reuseFailAlloc_1306_; 
v_reuseFailAlloc_1306_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1306_, 0, v___x_1303_);
v___x_1305_ = v_reuseFailAlloc_1306_;
goto v_reusejp_1304_;
}
v_reusejp_1304_:
{
return v___x_1305_;
}
}
}
else
{
lean_object* v_a_1309_; lean_object* v___x_1311_; uint8_t v_isShared_1312_; uint8_t v_isSharedCheck_1316_; 
lean_dec(v___x_1298_);
v_a_1309_ = lean_ctor_get(v___x_1299_, 0);
v_isSharedCheck_1316_ = !lean_is_exclusive(v___x_1299_);
if (v_isSharedCheck_1316_ == 0)
{
v___x_1311_ = v___x_1299_;
v_isShared_1312_ = v_isSharedCheck_1316_;
goto v_resetjp_1310_;
}
else
{
lean_inc(v_a_1309_);
lean_dec(v___x_1299_);
v___x_1311_ = lean_box(0);
v_isShared_1312_ = v_isSharedCheck_1316_;
goto v_resetjp_1310_;
}
v_resetjp_1310_:
{
lean_object* v___x_1314_; 
if (v_isShared_1312_ == 0)
{
v___x_1314_ = v___x_1311_;
goto v_reusejp_1313_;
}
else
{
lean_object* v_reuseFailAlloc_1315_; 
v_reuseFailAlloc_1315_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1315_, 0, v_a_1309_);
v___x_1314_ = v_reuseFailAlloc_1315_;
goto v_reusejp_1313_;
}
v_reusejp_1313_:
{
return v___x_1314_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_getJps___boxed(lean_object* v_pu_1317_, lean_object* v_decls_1318_, lean_object* v_a_1319_, lean_object* v_a_1320_, lean_object* v_a_1321_, lean_object* v_a_1322_, lean_object* v_a_1323_){
_start:
{
uint8_t v_pu_boxed_1324_; lean_object* v_res_1325_; 
v_pu_boxed_1324_ = lean_unbox(v_pu_1317_);
v_res_1325_ = l_Lean_Compiler_LCNF_Probe_getJps(v_pu_boxed_1324_, v_decls_1318_, v_a_1319_, v_a_1320_, v_a_1321_, v_a_1322_);
lean_dec(v_a_1322_);
lean_dec_ref(v_a_1321_);
lean_dec(v_a_1320_);
lean_dec_ref(v_a_1319_);
lean_dec_ref(v_decls_1318_);
return v_res_1325_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go(uint8_t v_pu_1326_, lean_object* v_f_1327_, lean_object* v_a_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_, lean_object* v_a_1331_, lean_object* v_a_1332_){
_start:
{
switch(lean_ptr_tag(v_a_1328_))
{
case 0:
{
lean_object* v_decl_1334_; lean_object* v_k_1335_; lean_object* v___x_1336_; 
v_decl_1334_ = lean_ctor_get(v_a_1328_, 0);
lean_inc_ref(v_decl_1334_);
v_k_1335_ = lean_ctor_get(v_a_1328_, 1);
lean_inc_ref(v_k_1335_);
lean_dec_ref_known(v_a_1328_, 2);
lean_inc_ref(v_f_1327_);
lean_inc(v_a_1332_);
lean_inc_ref(v_a_1331_);
lean_inc(v_a_1330_);
lean_inc_ref(v_a_1329_);
v___x_1336_ = lean_apply_6(v_f_1327_, v_decl_1334_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_, lean_box(0));
if (lean_ptr_tag(v___x_1336_) == 0)
{
lean_object* v_a_1337_; uint8_t v___x_1338_; 
v_a_1337_ = lean_ctor_get(v___x_1336_, 0);
lean_inc(v_a_1337_);
v___x_1338_ = lean_unbox(v_a_1337_);
lean_dec(v_a_1337_);
if (v___x_1338_ == 0)
{
lean_dec_ref_known(v___x_1336_, 1);
v_a_1328_ = v_k_1335_;
goto _start;
}
else
{
lean_dec_ref(v_k_1335_);
lean_dec_ref(v_f_1327_);
return v___x_1336_;
}
}
else
{
lean_dec_ref(v_k_1335_);
lean_dec_ref(v_f_1327_);
return v___x_1336_;
}
}
case 1:
{
lean_object* v_decl_1340_; lean_object* v_k_1341_; lean_object* v_value_1342_; lean_object* v___x_1343_; 
v_decl_1340_ = lean_ctor_get(v_a_1328_, 0);
lean_inc_ref(v_decl_1340_);
v_k_1341_ = lean_ctor_get(v_a_1328_, 1);
lean_inc_ref(v_k_1341_);
lean_dec_ref_known(v_a_1328_, 2);
v_value_1342_ = lean_ctor_get(v_decl_1340_, 4);
lean_inc_ref(v_value_1342_);
lean_dec_ref(v_decl_1340_);
lean_inc_ref(v_f_1327_);
v___x_1343_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go(v_pu_1326_, v_f_1327_, v_value_1342_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_);
if (lean_ptr_tag(v___x_1343_) == 0)
{
lean_object* v_a_1344_; uint8_t v___x_1345_; 
v_a_1344_ = lean_ctor_get(v___x_1343_, 0);
v___x_1345_ = lean_unbox(v_a_1344_);
if (v___x_1345_ == 0)
{
lean_dec_ref_known(v___x_1343_, 1);
v_a_1328_ = v_k_1341_;
goto _start;
}
else
{
lean_dec_ref(v_k_1341_);
lean_dec_ref(v_f_1327_);
return v___x_1343_;
}
}
else
{
lean_dec_ref(v_k_1341_);
lean_dec_ref(v_f_1327_);
return v___x_1343_;
}
}
case 2:
{
lean_object* v_decl_1347_; lean_object* v_k_1348_; lean_object* v_value_1349_; lean_object* v___x_1350_; 
v_decl_1347_ = lean_ctor_get(v_a_1328_, 0);
lean_inc_ref(v_decl_1347_);
v_k_1348_ = lean_ctor_get(v_a_1328_, 1);
lean_inc_ref(v_k_1348_);
lean_dec_ref_known(v_a_1328_, 2);
v_value_1349_ = lean_ctor_get(v_decl_1347_, 4);
lean_inc_ref(v_value_1349_);
lean_dec_ref(v_decl_1347_);
lean_inc_ref(v_f_1327_);
v___x_1350_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go(v_pu_1326_, v_f_1327_, v_value_1349_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_);
if (lean_ptr_tag(v___x_1350_) == 0)
{
lean_object* v_a_1351_; uint8_t v___x_1352_; 
v_a_1351_ = lean_ctor_get(v___x_1350_, 0);
v___x_1352_ = lean_unbox(v_a_1351_);
if (v___x_1352_ == 0)
{
lean_dec_ref_known(v___x_1350_, 1);
v_a_1328_ = v_k_1348_;
goto _start;
}
else
{
lean_dec_ref(v_k_1348_);
lean_dec_ref(v_f_1327_);
return v___x_1350_;
}
}
else
{
lean_dec_ref(v_k_1348_);
lean_dec_ref(v_f_1327_);
return v___x_1350_;
}
}
case 4:
{
lean_object* v_cases_1354_; lean_object* v___x_1356_; uint8_t v_isShared_1357_; uint8_t v_isSharedCheck_1373_; 
v_cases_1354_ = lean_ctor_get(v_a_1328_, 0);
v_isSharedCheck_1373_ = !lean_is_exclusive(v_a_1328_);
if (v_isSharedCheck_1373_ == 0)
{
v___x_1356_ = v_a_1328_;
v_isShared_1357_ = v_isSharedCheck_1373_;
goto v_resetjp_1355_;
}
else
{
lean_inc(v_cases_1354_);
lean_dec(v_a_1328_);
v___x_1356_ = lean_box(0);
v_isShared_1357_ = v_isSharedCheck_1373_;
goto v_resetjp_1355_;
}
v_resetjp_1355_:
{
lean_object* v_alts_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; uint8_t v___x_1361_; 
v_alts_1358_ = lean_ctor_get(v_cases_1354_, 3);
lean_inc_ref(v_alts_1358_);
lean_dec_ref(v_cases_1354_);
v___x_1359_ = lean_unsigned_to_nat(0u);
v___x_1360_ = lean_array_get_size(v_alts_1358_);
v___x_1361_ = lean_nat_dec_lt(v___x_1359_, v___x_1360_);
if (v___x_1361_ == 0)
{
lean_object* v___x_1362_; lean_object* v___x_1364_; 
lean_dec_ref(v_alts_1358_);
lean_dec_ref(v_f_1327_);
v___x_1362_ = lean_box(v___x_1361_);
if (v_isShared_1357_ == 0)
{
lean_ctor_set_tag(v___x_1356_, 0);
lean_ctor_set(v___x_1356_, 0, v___x_1362_);
v___x_1364_ = v___x_1356_;
goto v_reusejp_1363_;
}
else
{
lean_object* v_reuseFailAlloc_1365_; 
v_reuseFailAlloc_1365_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1365_, 0, v___x_1362_);
v___x_1364_ = v_reuseFailAlloc_1365_;
goto v_reusejp_1363_;
}
v_reusejp_1363_:
{
return v___x_1364_;
}
}
else
{
if (v___x_1361_ == 0)
{
lean_object* v___x_1366_; lean_object* v___x_1368_; 
lean_dec_ref(v_alts_1358_);
lean_dec_ref(v_f_1327_);
v___x_1366_ = lean_box(v___x_1361_);
if (v_isShared_1357_ == 0)
{
lean_ctor_set_tag(v___x_1356_, 0);
lean_ctor_set(v___x_1356_, 0, v___x_1366_);
v___x_1368_ = v___x_1356_;
goto v_reusejp_1367_;
}
else
{
lean_object* v_reuseFailAlloc_1369_; 
v_reuseFailAlloc_1369_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1369_, 0, v___x_1366_);
v___x_1368_ = v_reuseFailAlloc_1369_;
goto v_reusejp_1367_;
}
v_reusejp_1367_:
{
return v___x_1368_;
}
}
else
{
size_t v___x_1370_; size_t v___x_1371_; lean_object* v___x_1372_; 
lean_del_object(v___x_1356_);
v___x_1370_ = ((size_t)0ULL);
v___x_1371_ = lean_usize_of_nat(v___x_1360_);
v___x_1372_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go_spec__0(v_pu_1326_, v_f_1327_, v_alts_1358_, v___x_1370_, v___x_1371_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_);
lean_dec_ref(v_alts_1358_);
return v___x_1372_;
}
}
}
}
case 7:
{
lean_object* v_k_1374_; 
v_k_1374_ = lean_ctor_get(v_a_1328_, 3);
lean_inc_ref(v_k_1374_);
lean_dec_ref_known(v_a_1328_, 4);
v_a_1328_ = v_k_1374_;
goto _start;
}
case 8:
{
lean_object* v_k_1376_; 
v_k_1376_ = lean_ctor_get(v_a_1328_, 3);
lean_inc_ref(v_k_1376_);
lean_dec_ref_known(v_a_1328_, 4);
v_a_1328_ = v_k_1376_;
goto _start;
}
case 9:
{
lean_object* v_k_1378_; 
v_k_1378_ = lean_ctor_get(v_a_1328_, 5);
lean_inc_ref(v_k_1378_);
lean_dec_ref_known(v_a_1328_, 6);
v_a_1328_ = v_k_1378_;
goto _start;
}
case 10:
{
lean_object* v_k_1380_; 
v_k_1380_ = lean_ctor_get(v_a_1328_, 2);
lean_inc_ref(v_k_1380_);
lean_dec_ref_known(v_a_1328_, 3);
v_a_1328_ = v_k_1380_;
goto _start;
}
case 11:
{
lean_object* v_k_1382_; 
v_k_1382_ = lean_ctor_get(v_a_1328_, 2);
lean_inc_ref(v_k_1382_);
lean_dec_ref_known(v_a_1328_, 3);
v_a_1328_ = v_k_1382_;
goto _start;
}
case 12:
{
lean_object* v_k_1384_; 
v_k_1384_ = lean_ctor_get(v_a_1328_, 3);
lean_inc_ref(v_k_1384_);
lean_dec_ref_known(v_a_1328_, 4);
v_a_1328_ = v_k_1384_;
goto _start;
}
case 13:
{
lean_object* v_k_1386_; 
v_k_1386_ = lean_ctor_get(v_a_1328_, 1);
lean_inc_ref(v_k_1386_);
lean_dec_ref_known(v_a_1328_, 2);
v_a_1328_ = v_k_1386_;
goto _start;
}
default: 
{
uint8_t v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; 
lean_dec_ref(v_a_1328_);
lean_dec_ref(v_f_1327_);
v___x_1388_ = 0;
v___x_1389_ = lean_box(v___x_1388_);
v___x_1390_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1390_, 0, v___x_1389_);
return v___x_1390_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go_spec__0(uint8_t v_pu_1391_, lean_object* v_f_1392_, lean_object* v_as_1393_, size_t v_i_1394_, size_t v_stop_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_){
_start:
{
uint8_t v___x_1401_; 
v___x_1401_ = lean_usize_dec_eq(v_i_1394_, v_stop_1395_);
if (v___x_1401_ == 0)
{
uint8_t v___x_1402_; lean_object* v___y_1404_; lean_object* v___x_1419_; 
v___x_1402_ = 1;
v___x_1419_ = lean_array_uget_borrowed(v_as_1393_, v_i_1394_);
switch(lean_obj_tag(v___x_1419_))
{
case 0:
{
lean_object* v_code_1420_; 
v_code_1420_ = lean_ctor_get(v___x_1419_, 2);
lean_inc_ref(v_code_1420_);
v___y_1404_ = v_code_1420_;
goto v___jp_1403_;
}
case 1:
{
lean_object* v_code_1421_; 
v_code_1421_ = lean_ctor_get(v___x_1419_, 1);
lean_inc_ref(v_code_1421_);
v___y_1404_ = v_code_1421_;
goto v___jp_1403_;
}
case 2:
{
lean_object* v_code_1422_; 
v_code_1422_ = lean_ctor_get(v___x_1419_, 0);
lean_inc_ref(v_code_1422_);
v___y_1404_ = v_code_1422_;
goto v___jp_1403_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1403_:
{
lean_object* v___x_1405_; 
lean_inc_ref(v_f_1392_);
v___x_1405_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go(v_pu_1391_, v_f_1392_, v___y_1404_, v___y_1396_, v___y_1397_, v___y_1398_, v___y_1399_);
if (lean_ptr_tag(v___x_1405_) == 0)
{
lean_object* v_a_1406_; lean_object* v___x_1408_; uint8_t v_isShared_1409_; uint8_t v_isSharedCheck_1418_; 
v_a_1406_ = lean_ctor_get(v___x_1405_, 0);
v_isSharedCheck_1418_ = !lean_is_exclusive(v___x_1405_);
if (v_isSharedCheck_1418_ == 0)
{
v___x_1408_ = v___x_1405_;
v_isShared_1409_ = v_isSharedCheck_1418_;
goto v_resetjp_1407_;
}
else
{
lean_inc(v_a_1406_);
lean_dec(v___x_1405_);
v___x_1408_ = lean_box(0);
v_isShared_1409_ = v_isSharedCheck_1418_;
goto v_resetjp_1407_;
}
v_resetjp_1407_:
{
uint8_t v___x_1410_; 
v___x_1410_ = lean_unbox(v_a_1406_);
lean_dec(v_a_1406_);
if (v___x_1410_ == 0)
{
size_t v___x_1411_; size_t v___x_1412_; 
lean_del_object(v___x_1408_);
v___x_1411_ = ((size_t)1ULL);
v___x_1412_ = lean_usize_add(v_i_1394_, v___x_1411_);
v_i_1394_ = v___x_1412_;
goto _start;
}
else
{
lean_object* v___x_1414_; lean_object* v___x_1416_; 
lean_dec_ref(v_f_1392_);
v___x_1414_ = lean_box(v___x_1402_);
if (v_isShared_1409_ == 0)
{
lean_ctor_set(v___x_1408_, 0, v___x_1414_);
v___x_1416_ = v___x_1408_;
goto v_reusejp_1415_;
}
else
{
lean_object* v_reuseFailAlloc_1417_; 
v_reuseFailAlloc_1417_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1417_, 0, v___x_1414_);
v___x_1416_ = v_reuseFailAlloc_1417_;
goto v_reusejp_1415_;
}
v_reusejp_1415_:
{
return v___x_1416_;
}
}
}
}
else
{
lean_dec_ref(v_f_1392_);
return v___x_1405_;
}
}
}
else
{
uint8_t v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; 
lean_dec_ref(v_f_1392_);
v___x_1423_ = 0;
v___x_1424_ = lean_box(v___x_1423_);
v___x_1425_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1425_, 0, v___x_1424_);
return v___x_1425_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go_spec__0___boxed(lean_object* v_pu_1426_, lean_object* v_f_1427_, lean_object* v_as_1428_, lean_object* v_i_1429_, lean_object* v_stop_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_){
_start:
{
uint8_t v_pu_boxed_1436_; size_t v_i_boxed_1437_; size_t v_stop_boxed_1438_; lean_object* v_res_1439_; 
v_pu_boxed_1436_ = lean_unbox(v_pu_1426_);
v_i_boxed_1437_ = lean_unbox_usize(v_i_1429_);
lean_dec(v_i_1429_);
v_stop_boxed_1438_ = lean_unbox_usize(v_stop_1430_);
lean_dec(v_stop_1430_);
v_res_1439_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go_spec__0(v_pu_boxed_1436_, v_f_1427_, v_as_1428_, v_i_boxed_1437_, v_stop_boxed_1438_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_);
lean_dec(v___y_1434_);
lean_dec_ref(v___y_1433_);
lean_dec(v___y_1432_);
lean_dec_ref(v___y_1431_);
lean_dec_ref(v_as_1428_);
return v_res_1439_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go___boxed(lean_object* v_pu_1440_, lean_object* v_f_1441_, lean_object* v_a_1442_, lean_object* v_a_1443_, lean_object* v_a_1444_, lean_object* v_a_1445_, lean_object* v_a_1446_, lean_object* v_a_1447_){
_start:
{
uint8_t v_pu_boxed_1448_; lean_object* v_res_1449_; 
v_pu_boxed_1448_ = lean_unbox(v_pu_1440_);
v_res_1449_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go(v_pu_boxed_1448_, v_f_1441_, v_a_1442_, v_a_1443_, v_a_1444_, v_a_1445_, v_a_1446_);
lean_dec(v_a_1446_);
lean_dec_ref(v_a_1445_);
lean_dec(v_a_1444_);
lean_dec_ref(v_a_1443_);
return v_res_1449_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(lean_object* v_v_1450_, lean_object* v_f_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_, lean_object* v___y_1455_){
_start:
{
if (lean_ptr_tag(v_v_1450_) == 0)
{
lean_object* v_code_1457_; lean_object* v___x_1458_; 
v_code_1457_ = lean_ctor_get(v_v_1450_, 0);
lean_inc_ref(v_code_1457_);
lean_dec_ref_known(v_v_1450_, 1);
lean_inc(v___y_1455_);
lean_inc_ref(v___y_1454_);
lean_inc(v___y_1453_);
lean_inc_ref(v___y_1452_);
v___x_1458_ = lean_apply_6(v_f_1451_, v_code_1457_, v___y_1452_, v___y_1453_, v___y_1454_, v___y_1455_, lean_box(0));
return v___x_1458_;
}
else
{
lean_object* v___x_1460_; uint8_t v_isShared_1461_; uint8_t v_isSharedCheck_1467_; 
lean_dec_ref(v_f_1451_);
v_isSharedCheck_1467_ = !lean_is_exclusive(v_v_1450_);
if (v_isSharedCheck_1467_ == 0)
{
lean_object* v_unused_1468_; 
v_unused_1468_ = lean_ctor_get(v_v_1450_, 0);
lean_dec(v_unused_1468_);
v___x_1460_ = v_v_1450_;
v_isShared_1461_ = v_isSharedCheck_1467_;
goto v_resetjp_1459_;
}
else
{
lean_dec(v_v_1450_);
v___x_1460_ = lean_box(0);
v_isShared_1461_ = v_isSharedCheck_1467_;
goto v_resetjp_1459_;
}
v_resetjp_1459_:
{
uint8_t v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1465_; 
v___x_1462_ = 0;
v___x_1463_ = lean_box(v___x_1462_);
if (v_isShared_1461_ == 0)
{
lean_ctor_set_tag(v___x_1460_, 0);
lean_ctor_set(v___x_1460_, 0, v___x_1463_);
v___x_1465_ = v___x_1460_;
goto v_reusejp_1464_;
}
else
{
lean_object* v_reuseFailAlloc_1466_; 
v_reuseFailAlloc_1466_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1466_, 0, v___x_1463_);
v___x_1465_ = v_reuseFailAlloc_1466_;
goto v_reusejp_1464_;
}
v_reusejp_1464_:
{
return v___x_1465_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg___boxed(lean_object* v_v_1469_, lean_object* v_f_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_){
_start:
{
lean_object* v_res_1476_; 
v_res_1476_ = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_v_1469_, v_f_1470_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_);
lean_dec(v___y_1474_);
lean_dec_ref(v___y_1473_);
lean_dec(v___y_1472_);
lean_dec_ref(v___y_1471_);
return v_res_1476_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0(uint8_t v_pu_1477_, lean_object* v_v_1478_, lean_object* v_f_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_){
_start:
{
lean_object* v___x_1485_; 
v___x_1485_ = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_v_1478_, v_f_1479_, v___y_1480_, v___y_1481_, v___y_1482_, v___y_1483_);
return v___x_1485_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___boxed(lean_object* v_pu_1486_, lean_object* v_v_1487_, lean_object* v_f_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_){
_start:
{
uint8_t v_pu_boxed_1494_; lean_object* v_res_1495_; 
v_pu_boxed_1494_ = lean_unbox(v_pu_1486_);
v_res_1495_ = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0(v_pu_boxed_1494_, v_v_1487_, v_f_1488_, v___y_1489_, v___y_1490_, v___y_1491_, v___y_1492_);
lean_dec(v___y_1492_);
lean_dec_ref(v___y_1491_);
lean_dec(v___y_1490_);
lean_dec_ref(v___y_1489_);
return v_res_1495_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__1(uint8_t v_pu_1496_, lean_object* v_f_1497_, lean_object* v_as_1498_, size_t v_i_1499_, size_t v_stop_1500_, lean_object* v_b_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_){
_start:
{
lean_object* v_a_1508_; uint8_t v___x_1512_; 
v___x_1512_ = lean_usize_dec_eq(v_i_1499_, v_stop_1500_);
if (v___x_1512_ == 0)
{
lean_object* v___x_1513_; lean_object* v_value_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; 
v___x_1513_ = lean_array_uget_borrowed(v_as_1498_, v_i_1499_);
v_value_1514_ = lean_ctor_get(v___x_1513_, 1);
v___x_1515_ = lean_box(v_pu_1496_);
lean_inc_ref(v_f_1497_);
v___x_1516_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go___boxed), 8, 2);
lean_closure_set(v___x_1516_, 0, v___x_1515_);
lean_closure_set(v___x_1516_, 1, v_f_1497_);
lean_inc_ref(v_value_1514_);
v___x_1517_ = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_value_1514_, v___x_1516_, v___y_1502_, v___y_1503_, v___y_1504_, v___y_1505_);
if (lean_ptr_tag(v___x_1517_) == 0)
{
lean_object* v_a_1518_; uint8_t v___x_1519_; 
v_a_1518_ = lean_ctor_get(v___x_1517_, 0);
lean_inc(v_a_1518_);
lean_dec_ref_known(v___x_1517_, 1);
v___x_1519_ = lean_unbox(v_a_1518_);
lean_dec(v_a_1518_);
if (v___x_1519_ == 0)
{
v_a_1508_ = v_b_1501_;
goto v___jp_1507_;
}
else
{
lean_object* v___x_1520_; 
lean_inc(v___x_1513_);
v___x_1520_ = lean_array_push(v_b_1501_, v___x_1513_);
v_a_1508_ = v___x_1520_;
goto v___jp_1507_;
}
}
else
{
lean_object* v_a_1521_; lean_object* v___x_1523_; uint8_t v_isShared_1524_; uint8_t v_isSharedCheck_1528_; 
lean_dec_ref(v_b_1501_);
lean_dec_ref(v_f_1497_);
v_a_1521_ = lean_ctor_get(v___x_1517_, 0);
v_isSharedCheck_1528_ = !lean_is_exclusive(v___x_1517_);
if (v_isSharedCheck_1528_ == 0)
{
v___x_1523_ = v___x_1517_;
v_isShared_1524_ = v_isSharedCheck_1528_;
goto v_resetjp_1522_;
}
else
{
lean_inc(v_a_1521_);
lean_dec(v___x_1517_);
v___x_1523_ = lean_box(0);
v_isShared_1524_ = v_isSharedCheck_1528_;
goto v_resetjp_1522_;
}
v_resetjp_1522_:
{
lean_object* v___x_1526_; 
if (v_isShared_1524_ == 0)
{
v___x_1526_ = v___x_1523_;
goto v_reusejp_1525_;
}
else
{
lean_object* v_reuseFailAlloc_1527_; 
v_reuseFailAlloc_1527_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1527_, 0, v_a_1521_);
v___x_1526_ = v_reuseFailAlloc_1527_;
goto v_reusejp_1525_;
}
v_reusejp_1525_:
{
return v___x_1526_;
}
}
}
}
else
{
lean_object* v___x_1529_; 
lean_dec_ref(v_f_1497_);
v___x_1529_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1529_, 0, v_b_1501_);
return v___x_1529_;
}
v___jp_1507_:
{
size_t v___x_1509_; size_t v___x_1510_; 
v___x_1509_ = ((size_t)1ULL);
v___x_1510_ = lean_usize_add(v_i_1499_, v___x_1509_);
v_i_1499_ = v___x_1510_;
v_b_1501_ = v_a_1508_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__1___boxed(lean_object* v_pu_1530_, lean_object* v_f_1531_, lean_object* v_as_1532_, lean_object* v_i_1533_, lean_object* v_stop_1534_, lean_object* v_b_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_){
_start:
{
uint8_t v_pu_boxed_1541_; size_t v_i_boxed_1542_; size_t v_stop_boxed_1543_; lean_object* v_res_1544_; 
v_pu_boxed_1541_ = lean_unbox(v_pu_1530_);
v_i_boxed_1542_ = lean_unbox_usize(v_i_1533_);
lean_dec(v_i_1533_);
v_stop_boxed_1543_ = lean_unbox_usize(v_stop_1534_);
lean_dec(v_stop_1534_);
v_res_1544_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__1(v_pu_boxed_1541_, v_f_1531_, v_as_1532_, v_i_boxed_1542_, v_stop_boxed_1543_, v_b_1535_, v___y_1536_, v___y_1537_, v___y_1538_, v___y_1539_);
lean_dec(v___y_1539_);
lean_dec_ref(v___y_1538_);
lean_dec(v___y_1537_);
lean_dec_ref(v___y_1536_);
lean_dec_ref(v_as_1532_);
return v_res_1544_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByLet(uint8_t v_pu_1547_, lean_object* v_f_1548_, lean_object* v_a_1549_, lean_object* v_a_1550_, lean_object* v_a_1551_, lean_object* v_a_1552_, lean_object* v_a_1553_){
_start:
{
lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; uint8_t v___x_1558_; 
v___x_1555_ = lean_unsigned_to_nat(0u);
v___x_1556_ = lean_array_get_size(v_a_1549_);
v___x_1557_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0));
v___x_1558_ = lean_nat_dec_lt(v___x_1555_, v___x_1556_);
if (v___x_1558_ == 0)
{
lean_object* v___x_1559_; 
lean_dec_ref(v_f_1548_);
v___x_1559_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1559_, 0, v___x_1557_);
return v___x_1559_;
}
else
{
size_t v___x_1560_; size_t v___x_1561_; lean_object* v___x_1562_; 
v___x_1560_ = ((size_t)0ULL);
v___x_1561_ = lean_usize_of_nat(v___x_1556_);
v___x_1562_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__1(v_pu_1547_, v_f_1548_, v_a_1549_, v___x_1560_, v___x_1561_, v___x_1557_, v_a_1550_, v_a_1551_, v_a_1552_, v_a_1553_);
return v___x_1562_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByLet___boxed(lean_object* v_pu_1563_, lean_object* v_f_1564_, lean_object* v_a_1565_, lean_object* v_a_1566_, lean_object* v_a_1567_, lean_object* v_a_1568_, lean_object* v_a_1569_, lean_object* v_a_1570_){
_start:
{
uint8_t v_pu_boxed_1571_; lean_object* v_res_1572_; 
v_pu_boxed_1571_ = lean_unbox(v_pu_1563_);
v_res_1572_ = l_Lean_Compiler_LCNF_Probe_filterByLet(v_pu_boxed_1571_, v_f_1564_, v_a_1565_, v_a_1566_, v_a_1567_, v_a_1568_, v_a_1569_);
lean_dec(v_a_1569_);
lean_dec_ref(v_a_1568_);
lean_dec(v_a_1567_);
lean_dec_ref(v_a_1566_);
lean_dec_ref(v_a_1565_);
return v_res_1572_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go(uint8_t v_pu_1573_, lean_object* v_f_1574_, lean_object* v_a_1575_, lean_object* v_a_1576_, lean_object* v_a_1577_, lean_object* v_a_1578_, lean_object* v_a_1579_){
_start:
{
switch(lean_ptr_tag(v_a_1575_))
{
case 0:
{
lean_object* v_k_1581_; 
v_k_1581_ = lean_ctor_get(v_a_1575_, 1);
lean_inc_ref(v_k_1581_);
lean_dec_ref_known(v_a_1575_, 2);
v_a_1575_ = v_k_1581_;
goto _start;
}
case 1:
{
lean_object* v_decl_1583_; lean_object* v_k_1584_; lean_object* v___x_1585_; 
v_decl_1583_ = lean_ctor_get(v_a_1575_, 0);
lean_inc_ref_n(v_decl_1583_, 2);
v_k_1584_ = lean_ctor_get(v_a_1575_, 1);
lean_inc_ref(v_k_1584_);
lean_dec_ref_known(v_a_1575_, 2);
lean_inc_ref(v_f_1574_);
lean_inc(v_a_1579_);
lean_inc_ref(v_a_1578_);
lean_inc(v_a_1577_);
lean_inc_ref(v_a_1576_);
v___x_1585_ = lean_apply_6(v_f_1574_, v_decl_1583_, v_a_1576_, v_a_1577_, v_a_1578_, v_a_1579_, lean_box(0));
if (lean_ptr_tag(v___x_1585_) == 0)
{
lean_object* v_a_1586_; uint8_t v___x_1587_; 
v_a_1586_ = lean_ctor_get(v___x_1585_, 0);
lean_inc(v_a_1586_);
v___x_1587_ = lean_unbox(v_a_1586_);
lean_dec(v_a_1586_);
if (v___x_1587_ == 0)
{
lean_object* v_value_1588_; lean_object* v___x_1589_; 
lean_dec_ref_known(v___x_1585_, 1);
v_value_1588_ = lean_ctor_get(v_decl_1583_, 4);
lean_inc_ref(v_value_1588_);
lean_dec_ref(v_decl_1583_);
lean_inc_ref(v_f_1574_);
v___x_1589_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go(v_pu_1573_, v_f_1574_, v_value_1588_, v_a_1576_, v_a_1577_, v_a_1578_, v_a_1579_);
if (lean_ptr_tag(v___x_1589_) == 0)
{
lean_object* v_a_1590_; uint8_t v___x_1591_; 
v_a_1590_ = lean_ctor_get(v___x_1589_, 0);
v___x_1591_ = lean_unbox(v_a_1590_);
if (v___x_1591_ == 0)
{
lean_dec_ref_known(v___x_1589_, 1);
v_a_1575_ = v_k_1584_;
goto _start;
}
else
{
lean_dec_ref(v_k_1584_);
lean_dec_ref(v_f_1574_);
return v___x_1589_;
}
}
else
{
lean_dec_ref(v_k_1584_);
lean_dec_ref(v_f_1574_);
return v___x_1589_;
}
}
else
{
lean_dec_ref(v_k_1584_);
lean_dec_ref(v_decl_1583_);
lean_dec_ref(v_f_1574_);
return v___x_1585_;
}
}
else
{
lean_dec_ref(v_k_1584_);
lean_dec_ref(v_decl_1583_);
lean_dec_ref(v_f_1574_);
return v___x_1585_;
}
}
case 2:
{
lean_object* v_k_1593_; 
v_k_1593_ = lean_ctor_get(v_a_1575_, 1);
lean_inc_ref(v_k_1593_);
lean_dec_ref_known(v_a_1575_, 2);
v_a_1575_ = v_k_1593_;
goto _start;
}
case 4:
{
lean_object* v_cases_1595_; lean_object* v___x_1597_; uint8_t v_isShared_1598_; uint8_t v_isSharedCheck_1614_; 
v_cases_1595_ = lean_ctor_get(v_a_1575_, 0);
v_isSharedCheck_1614_ = !lean_is_exclusive(v_a_1575_);
if (v_isSharedCheck_1614_ == 0)
{
v___x_1597_ = v_a_1575_;
v_isShared_1598_ = v_isSharedCheck_1614_;
goto v_resetjp_1596_;
}
else
{
lean_inc(v_cases_1595_);
lean_dec(v_a_1575_);
v___x_1597_ = lean_box(0);
v_isShared_1598_ = v_isSharedCheck_1614_;
goto v_resetjp_1596_;
}
v_resetjp_1596_:
{
lean_object* v_alts_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; uint8_t v___x_1602_; 
v_alts_1599_ = lean_ctor_get(v_cases_1595_, 3);
lean_inc_ref(v_alts_1599_);
lean_dec_ref(v_cases_1595_);
v___x_1600_ = lean_unsigned_to_nat(0u);
v___x_1601_ = lean_array_get_size(v_alts_1599_);
v___x_1602_ = lean_nat_dec_lt(v___x_1600_, v___x_1601_);
if (v___x_1602_ == 0)
{
lean_object* v___x_1603_; lean_object* v___x_1605_; 
lean_dec_ref(v_alts_1599_);
lean_dec_ref(v_f_1574_);
v___x_1603_ = lean_box(v___x_1602_);
if (v_isShared_1598_ == 0)
{
lean_ctor_set_tag(v___x_1597_, 0);
lean_ctor_set(v___x_1597_, 0, v___x_1603_);
v___x_1605_ = v___x_1597_;
goto v_reusejp_1604_;
}
else
{
lean_object* v_reuseFailAlloc_1606_; 
v_reuseFailAlloc_1606_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1606_, 0, v___x_1603_);
v___x_1605_ = v_reuseFailAlloc_1606_;
goto v_reusejp_1604_;
}
v_reusejp_1604_:
{
return v___x_1605_;
}
}
else
{
if (v___x_1602_ == 0)
{
lean_object* v___x_1607_; lean_object* v___x_1609_; 
lean_dec_ref(v_alts_1599_);
lean_dec_ref(v_f_1574_);
v___x_1607_ = lean_box(v___x_1602_);
if (v_isShared_1598_ == 0)
{
lean_ctor_set_tag(v___x_1597_, 0);
lean_ctor_set(v___x_1597_, 0, v___x_1607_);
v___x_1609_ = v___x_1597_;
goto v_reusejp_1608_;
}
else
{
lean_object* v_reuseFailAlloc_1610_; 
v_reuseFailAlloc_1610_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1610_, 0, v___x_1607_);
v___x_1609_ = v_reuseFailAlloc_1610_;
goto v_reusejp_1608_;
}
v_reusejp_1608_:
{
return v___x_1609_;
}
}
else
{
size_t v___x_1611_; size_t v___x_1612_; lean_object* v___x_1613_; 
lean_del_object(v___x_1597_);
v___x_1611_ = ((size_t)0ULL);
v___x_1612_ = lean_usize_of_nat(v___x_1601_);
v___x_1613_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go_spec__0(v_pu_1573_, v_f_1574_, v_alts_1599_, v___x_1611_, v___x_1612_, v_a_1576_, v_a_1577_, v_a_1578_, v_a_1579_);
lean_dec_ref(v_alts_1599_);
return v___x_1613_;
}
}
}
}
case 7:
{
lean_object* v_k_1615_; 
v_k_1615_ = lean_ctor_get(v_a_1575_, 3);
lean_inc_ref(v_k_1615_);
lean_dec_ref_known(v_a_1575_, 4);
v_a_1575_ = v_k_1615_;
goto _start;
}
case 8:
{
lean_object* v_k_1617_; 
v_k_1617_ = lean_ctor_get(v_a_1575_, 3);
lean_inc_ref(v_k_1617_);
lean_dec_ref_known(v_a_1575_, 4);
v_a_1575_ = v_k_1617_;
goto _start;
}
case 9:
{
lean_object* v_k_1619_; 
v_k_1619_ = lean_ctor_get(v_a_1575_, 5);
lean_inc_ref(v_k_1619_);
lean_dec_ref_known(v_a_1575_, 6);
v_a_1575_ = v_k_1619_;
goto _start;
}
case 10:
{
lean_object* v_k_1621_; 
v_k_1621_ = lean_ctor_get(v_a_1575_, 2);
lean_inc_ref(v_k_1621_);
lean_dec_ref_known(v_a_1575_, 3);
v_a_1575_ = v_k_1621_;
goto _start;
}
case 11:
{
lean_object* v_k_1623_; 
v_k_1623_ = lean_ctor_get(v_a_1575_, 2);
lean_inc_ref(v_k_1623_);
lean_dec_ref_known(v_a_1575_, 3);
v_a_1575_ = v_k_1623_;
goto _start;
}
case 12:
{
lean_object* v_k_1625_; 
v_k_1625_ = lean_ctor_get(v_a_1575_, 3);
lean_inc_ref(v_k_1625_);
lean_dec_ref_known(v_a_1575_, 4);
v_a_1575_ = v_k_1625_;
goto _start;
}
case 13:
{
lean_object* v_k_1627_; 
v_k_1627_ = lean_ctor_get(v_a_1575_, 1);
lean_inc_ref(v_k_1627_);
lean_dec_ref_known(v_a_1575_, 2);
v_a_1575_ = v_k_1627_;
goto _start;
}
default: 
{
uint8_t v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; 
lean_dec_ref(v_a_1575_);
lean_dec_ref(v_f_1574_);
v___x_1629_ = 0;
v___x_1630_ = lean_box(v___x_1629_);
v___x_1631_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1631_, 0, v___x_1630_);
return v___x_1631_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go_spec__0(uint8_t v_pu_1632_, lean_object* v_f_1633_, lean_object* v_as_1634_, size_t v_i_1635_, size_t v_stop_1636_, lean_object* v___y_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_){
_start:
{
uint8_t v___x_1642_; 
v___x_1642_ = lean_usize_dec_eq(v_i_1635_, v_stop_1636_);
if (v___x_1642_ == 0)
{
uint8_t v___x_1643_; lean_object* v___y_1645_; lean_object* v___x_1660_; 
v___x_1643_ = 1;
v___x_1660_ = lean_array_uget_borrowed(v_as_1634_, v_i_1635_);
switch(lean_obj_tag(v___x_1660_))
{
case 0:
{
lean_object* v_code_1661_; 
v_code_1661_ = lean_ctor_get(v___x_1660_, 2);
lean_inc_ref(v_code_1661_);
v___y_1645_ = v_code_1661_;
goto v___jp_1644_;
}
case 1:
{
lean_object* v_code_1662_; 
v_code_1662_ = lean_ctor_get(v___x_1660_, 1);
lean_inc_ref(v_code_1662_);
v___y_1645_ = v_code_1662_;
goto v___jp_1644_;
}
case 2:
{
lean_object* v_code_1663_; 
v_code_1663_ = lean_ctor_get(v___x_1660_, 0);
lean_inc_ref(v_code_1663_);
v___y_1645_ = v_code_1663_;
goto v___jp_1644_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1644_:
{
lean_object* v___x_1646_; 
lean_inc_ref(v_f_1633_);
v___x_1646_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go(v_pu_1632_, v_f_1633_, v___y_1645_, v___y_1637_, v___y_1638_, v___y_1639_, v___y_1640_);
if (lean_ptr_tag(v___x_1646_) == 0)
{
lean_object* v_a_1647_; lean_object* v___x_1649_; uint8_t v_isShared_1650_; uint8_t v_isSharedCheck_1659_; 
v_a_1647_ = lean_ctor_get(v___x_1646_, 0);
v_isSharedCheck_1659_ = !lean_is_exclusive(v___x_1646_);
if (v_isSharedCheck_1659_ == 0)
{
v___x_1649_ = v___x_1646_;
v_isShared_1650_ = v_isSharedCheck_1659_;
goto v_resetjp_1648_;
}
else
{
lean_inc(v_a_1647_);
lean_dec(v___x_1646_);
v___x_1649_ = lean_box(0);
v_isShared_1650_ = v_isSharedCheck_1659_;
goto v_resetjp_1648_;
}
v_resetjp_1648_:
{
uint8_t v___x_1651_; 
v___x_1651_ = lean_unbox(v_a_1647_);
lean_dec(v_a_1647_);
if (v___x_1651_ == 0)
{
size_t v___x_1652_; size_t v___x_1653_; 
lean_del_object(v___x_1649_);
v___x_1652_ = ((size_t)1ULL);
v___x_1653_ = lean_usize_add(v_i_1635_, v___x_1652_);
v_i_1635_ = v___x_1653_;
goto _start;
}
else
{
lean_object* v___x_1655_; lean_object* v___x_1657_; 
lean_dec_ref(v_f_1633_);
v___x_1655_ = lean_box(v___x_1643_);
if (v_isShared_1650_ == 0)
{
lean_ctor_set(v___x_1649_, 0, v___x_1655_);
v___x_1657_ = v___x_1649_;
goto v_reusejp_1656_;
}
else
{
lean_object* v_reuseFailAlloc_1658_; 
v_reuseFailAlloc_1658_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1658_, 0, v___x_1655_);
v___x_1657_ = v_reuseFailAlloc_1658_;
goto v_reusejp_1656_;
}
v_reusejp_1656_:
{
return v___x_1657_;
}
}
}
}
else
{
lean_dec_ref(v_f_1633_);
return v___x_1646_;
}
}
}
else
{
uint8_t v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; 
lean_dec_ref(v_f_1633_);
v___x_1664_ = 0;
v___x_1665_ = lean_box(v___x_1664_);
v___x_1666_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1666_, 0, v___x_1665_);
return v___x_1666_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go_spec__0___boxed(lean_object* v_pu_1667_, lean_object* v_f_1668_, lean_object* v_as_1669_, lean_object* v_i_1670_, lean_object* v_stop_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_){
_start:
{
uint8_t v_pu_boxed_1677_; size_t v_i_boxed_1678_; size_t v_stop_boxed_1679_; lean_object* v_res_1680_; 
v_pu_boxed_1677_ = lean_unbox(v_pu_1667_);
v_i_boxed_1678_ = lean_unbox_usize(v_i_1670_);
lean_dec(v_i_1670_);
v_stop_boxed_1679_ = lean_unbox_usize(v_stop_1671_);
lean_dec(v_stop_1671_);
v_res_1680_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go_spec__0(v_pu_boxed_1677_, v_f_1668_, v_as_1669_, v_i_boxed_1678_, v_stop_boxed_1679_, v___y_1672_, v___y_1673_, v___y_1674_, v___y_1675_);
lean_dec(v___y_1675_);
lean_dec_ref(v___y_1674_);
lean_dec(v___y_1673_);
lean_dec_ref(v___y_1672_);
lean_dec_ref(v_as_1669_);
return v_res_1680_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go___boxed(lean_object* v_pu_1681_, lean_object* v_f_1682_, lean_object* v_a_1683_, lean_object* v_a_1684_, lean_object* v_a_1685_, lean_object* v_a_1686_, lean_object* v_a_1687_, lean_object* v_a_1688_){
_start:
{
uint8_t v_pu_boxed_1689_; lean_object* v_res_1690_; 
v_pu_boxed_1689_ = lean_unbox(v_pu_1681_);
v_res_1690_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go(v_pu_boxed_1689_, v_f_1682_, v_a_1683_, v_a_1684_, v_a_1685_, v_a_1686_, v_a_1687_);
lean_dec(v_a_1687_);
lean_dec_ref(v_a_1686_);
lean_dec(v_a_1685_);
lean_dec_ref(v_a_1684_);
return v_res_1690_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFun_spec__0(uint8_t v_pu_1691_, lean_object* v_f_1692_, lean_object* v_as_1693_, size_t v_i_1694_, size_t v_stop_1695_, lean_object* v_b_1696_, lean_object* v___y_1697_, lean_object* v___y_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_){
_start:
{
lean_object* v_a_1703_; uint8_t v___x_1707_; 
v___x_1707_ = lean_usize_dec_eq(v_i_1694_, v_stop_1695_);
if (v___x_1707_ == 0)
{
lean_object* v___x_1708_; lean_object* v_value_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; 
v___x_1708_ = lean_array_uget_borrowed(v_as_1693_, v_i_1694_);
v_value_1709_ = lean_ctor_get(v___x_1708_, 1);
v___x_1710_ = lean_box(v_pu_1691_);
lean_inc_ref(v_f_1692_);
v___x_1711_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go___boxed), 8, 2);
lean_closure_set(v___x_1711_, 0, v___x_1710_);
lean_closure_set(v___x_1711_, 1, v_f_1692_);
lean_inc_ref(v_value_1709_);
v___x_1712_ = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_value_1709_, v___x_1711_, v___y_1697_, v___y_1698_, v___y_1699_, v___y_1700_);
if (lean_ptr_tag(v___x_1712_) == 0)
{
lean_object* v_a_1713_; uint8_t v___x_1714_; 
v_a_1713_ = lean_ctor_get(v___x_1712_, 0);
lean_inc(v_a_1713_);
lean_dec_ref_known(v___x_1712_, 1);
v___x_1714_ = lean_unbox(v_a_1713_);
lean_dec(v_a_1713_);
if (v___x_1714_ == 0)
{
v_a_1703_ = v_b_1696_;
goto v___jp_1702_;
}
else
{
lean_object* v___x_1715_; 
lean_inc(v___x_1708_);
v___x_1715_ = lean_array_push(v_b_1696_, v___x_1708_);
v_a_1703_ = v___x_1715_;
goto v___jp_1702_;
}
}
else
{
lean_object* v_a_1716_; lean_object* v___x_1718_; uint8_t v_isShared_1719_; uint8_t v_isSharedCheck_1723_; 
lean_dec_ref(v_b_1696_);
lean_dec_ref(v_f_1692_);
v_a_1716_ = lean_ctor_get(v___x_1712_, 0);
v_isSharedCheck_1723_ = !lean_is_exclusive(v___x_1712_);
if (v_isSharedCheck_1723_ == 0)
{
v___x_1718_ = v___x_1712_;
v_isShared_1719_ = v_isSharedCheck_1723_;
goto v_resetjp_1717_;
}
else
{
lean_inc(v_a_1716_);
lean_dec(v___x_1712_);
v___x_1718_ = lean_box(0);
v_isShared_1719_ = v_isSharedCheck_1723_;
goto v_resetjp_1717_;
}
v_resetjp_1717_:
{
lean_object* v___x_1721_; 
if (v_isShared_1719_ == 0)
{
v___x_1721_ = v___x_1718_;
goto v_reusejp_1720_;
}
else
{
lean_object* v_reuseFailAlloc_1722_; 
v_reuseFailAlloc_1722_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1722_, 0, v_a_1716_);
v___x_1721_ = v_reuseFailAlloc_1722_;
goto v_reusejp_1720_;
}
v_reusejp_1720_:
{
return v___x_1721_;
}
}
}
}
else
{
lean_object* v___x_1724_; 
lean_dec_ref(v_f_1692_);
v___x_1724_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1724_, 0, v_b_1696_);
return v___x_1724_;
}
v___jp_1702_:
{
size_t v___x_1704_; size_t v___x_1705_; 
v___x_1704_ = ((size_t)1ULL);
v___x_1705_ = lean_usize_add(v_i_1694_, v___x_1704_);
v_i_1694_ = v___x_1705_;
v_b_1696_ = v_a_1703_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFun_spec__0___boxed(lean_object* v_pu_1725_, lean_object* v_f_1726_, lean_object* v_as_1727_, lean_object* v_i_1728_, lean_object* v_stop_1729_, lean_object* v_b_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_){
_start:
{
uint8_t v_pu_boxed_1736_; size_t v_i_boxed_1737_; size_t v_stop_boxed_1738_; lean_object* v_res_1739_; 
v_pu_boxed_1736_ = lean_unbox(v_pu_1725_);
v_i_boxed_1737_ = lean_unbox_usize(v_i_1728_);
lean_dec(v_i_1728_);
v_stop_boxed_1738_ = lean_unbox_usize(v_stop_1729_);
lean_dec(v_stop_1729_);
v_res_1739_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFun_spec__0(v_pu_boxed_1736_, v_f_1726_, v_as_1727_, v_i_boxed_1737_, v_stop_boxed_1738_, v_b_1730_, v___y_1731_, v___y_1732_, v___y_1733_, v___y_1734_);
lean_dec(v___y_1734_);
lean_dec_ref(v___y_1733_);
lean_dec(v___y_1732_);
lean_dec_ref(v___y_1731_);
lean_dec_ref(v_as_1727_);
return v_res_1739_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByFun(uint8_t v_pu_1740_, lean_object* v_f_1741_, lean_object* v_a_1742_, lean_object* v_a_1743_, lean_object* v_a_1744_, lean_object* v_a_1745_, lean_object* v_a_1746_){
_start:
{
lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; uint8_t v___x_1751_; 
v___x_1748_ = lean_unsigned_to_nat(0u);
v___x_1749_ = lean_array_get_size(v_a_1742_);
v___x_1750_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0));
v___x_1751_ = lean_nat_dec_lt(v___x_1748_, v___x_1749_);
if (v___x_1751_ == 0)
{
lean_object* v___x_1752_; 
lean_dec_ref(v_f_1741_);
v___x_1752_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1752_, 0, v___x_1750_);
return v___x_1752_;
}
else
{
size_t v___x_1753_; size_t v___x_1754_; lean_object* v___x_1755_; 
v___x_1753_ = ((size_t)0ULL);
v___x_1754_ = lean_usize_of_nat(v___x_1749_);
v___x_1755_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFun_spec__0(v_pu_1740_, v_f_1741_, v_a_1742_, v___x_1753_, v___x_1754_, v___x_1750_, v_a_1743_, v_a_1744_, v_a_1745_, v_a_1746_);
return v___x_1755_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByFun___boxed(lean_object* v_pu_1756_, lean_object* v_f_1757_, lean_object* v_a_1758_, lean_object* v_a_1759_, lean_object* v_a_1760_, lean_object* v_a_1761_, lean_object* v_a_1762_, lean_object* v_a_1763_){
_start:
{
uint8_t v_pu_boxed_1764_; lean_object* v_res_1765_; 
v_pu_boxed_1764_ = lean_unbox(v_pu_1756_);
v_res_1765_ = l_Lean_Compiler_LCNF_Probe_filterByFun(v_pu_boxed_1764_, v_f_1757_, v_a_1758_, v_a_1759_, v_a_1760_, v_a_1761_, v_a_1762_);
lean_dec(v_a_1762_);
lean_dec_ref(v_a_1761_);
lean_dec(v_a_1760_);
lean_dec_ref(v_a_1759_);
lean_dec_ref(v_a_1758_);
return v_res_1765_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go(uint8_t v_pu_1766_, lean_object* v_f_1767_, lean_object* v_a_1768_, lean_object* v_a_1769_, lean_object* v_a_1770_, lean_object* v_a_1771_, lean_object* v_a_1772_){
_start:
{
switch(lean_ptr_tag(v_a_1768_))
{
case 0:
{
lean_object* v_k_1774_; 
v_k_1774_ = lean_ctor_get(v_a_1768_, 1);
lean_inc_ref(v_k_1774_);
lean_dec_ref_known(v_a_1768_, 2);
v_a_1768_ = v_k_1774_;
goto _start;
}
case 1:
{
lean_object* v_decl_1776_; lean_object* v_k_1777_; lean_object* v_value_1778_; lean_object* v___x_1779_; 
v_decl_1776_ = lean_ctor_get(v_a_1768_, 0);
lean_inc_ref(v_decl_1776_);
v_k_1777_ = lean_ctor_get(v_a_1768_, 1);
lean_inc_ref(v_k_1777_);
lean_dec_ref_known(v_a_1768_, 2);
v_value_1778_ = lean_ctor_get(v_decl_1776_, 4);
lean_inc_ref(v_value_1778_);
lean_dec_ref(v_decl_1776_);
lean_inc_ref(v_f_1767_);
v___x_1779_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go(v_pu_1766_, v_f_1767_, v_value_1778_, v_a_1769_, v_a_1770_, v_a_1771_, v_a_1772_);
if (lean_ptr_tag(v___x_1779_) == 0)
{
lean_object* v_a_1780_; uint8_t v___x_1781_; 
v_a_1780_ = lean_ctor_get(v___x_1779_, 0);
v___x_1781_ = lean_unbox(v_a_1780_);
if (v___x_1781_ == 0)
{
lean_dec_ref_known(v___x_1779_, 1);
v_a_1768_ = v_k_1777_;
goto _start;
}
else
{
lean_dec_ref(v_k_1777_);
lean_dec_ref(v_f_1767_);
return v___x_1779_;
}
}
else
{
lean_dec_ref(v_k_1777_);
lean_dec_ref(v_f_1767_);
return v___x_1779_;
}
}
case 2:
{
lean_object* v_decl_1783_; lean_object* v_k_1784_; lean_object* v___x_1785_; 
v_decl_1783_ = lean_ctor_get(v_a_1768_, 0);
lean_inc_ref_n(v_decl_1783_, 2);
v_k_1784_ = lean_ctor_get(v_a_1768_, 1);
lean_inc_ref(v_k_1784_);
lean_dec_ref_known(v_a_1768_, 2);
lean_inc_ref(v_f_1767_);
lean_inc(v_a_1772_);
lean_inc_ref(v_a_1771_);
lean_inc(v_a_1770_);
lean_inc_ref(v_a_1769_);
v___x_1785_ = lean_apply_6(v_f_1767_, v_decl_1783_, v_a_1769_, v_a_1770_, v_a_1771_, v_a_1772_, lean_box(0));
if (lean_ptr_tag(v___x_1785_) == 0)
{
lean_object* v_a_1786_; uint8_t v___x_1787_; 
v_a_1786_ = lean_ctor_get(v___x_1785_, 0);
lean_inc(v_a_1786_);
v___x_1787_ = lean_unbox(v_a_1786_);
lean_dec(v_a_1786_);
if (v___x_1787_ == 0)
{
lean_object* v_value_1788_; lean_object* v___x_1789_; 
lean_dec_ref_known(v___x_1785_, 1);
v_value_1788_ = lean_ctor_get(v_decl_1783_, 4);
lean_inc_ref(v_value_1788_);
lean_dec_ref(v_decl_1783_);
lean_inc_ref(v_f_1767_);
v___x_1789_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go(v_pu_1766_, v_f_1767_, v_value_1788_, v_a_1769_, v_a_1770_, v_a_1771_, v_a_1772_);
if (lean_ptr_tag(v___x_1789_) == 0)
{
lean_object* v_a_1790_; uint8_t v___x_1791_; 
v_a_1790_ = lean_ctor_get(v___x_1789_, 0);
v___x_1791_ = lean_unbox(v_a_1790_);
if (v___x_1791_ == 0)
{
lean_dec_ref_known(v___x_1789_, 1);
v_a_1768_ = v_k_1784_;
goto _start;
}
else
{
lean_dec_ref(v_k_1784_);
lean_dec_ref(v_f_1767_);
return v___x_1789_;
}
}
else
{
lean_dec_ref(v_k_1784_);
lean_dec_ref(v_f_1767_);
return v___x_1789_;
}
}
else
{
lean_dec_ref(v_k_1784_);
lean_dec_ref(v_decl_1783_);
lean_dec_ref(v_f_1767_);
return v___x_1785_;
}
}
else
{
lean_dec_ref(v_k_1784_);
lean_dec_ref(v_decl_1783_);
lean_dec_ref(v_f_1767_);
return v___x_1785_;
}
}
case 4:
{
lean_object* v_cases_1793_; lean_object* v___x_1795_; uint8_t v_isShared_1796_; uint8_t v_isSharedCheck_1812_; 
v_cases_1793_ = lean_ctor_get(v_a_1768_, 0);
v_isSharedCheck_1812_ = !lean_is_exclusive(v_a_1768_);
if (v_isSharedCheck_1812_ == 0)
{
v___x_1795_ = v_a_1768_;
v_isShared_1796_ = v_isSharedCheck_1812_;
goto v_resetjp_1794_;
}
else
{
lean_inc(v_cases_1793_);
lean_dec(v_a_1768_);
v___x_1795_ = lean_box(0);
v_isShared_1796_ = v_isSharedCheck_1812_;
goto v_resetjp_1794_;
}
v_resetjp_1794_:
{
lean_object* v_alts_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; uint8_t v___x_1800_; 
v_alts_1797_ = lean_ctor_get(v_cases_1793_, 3);
lean_inc_ref(v_alts_1797_);
lean_dec_ref(v_cases_1793_);
v___x_1798_ = lean_unsigned_to_nat(0u);
v___x_1799_ = lean_array_get_size(v_alts_1797_);
v___x_1800_ = lean_nat_dec_lt(v___x_1798_, v___x_1799_);
if (v___x_1800_ == 0)
{
lean_object* v___x_1801_; lean_object* v___x_1803_; 
lean_dec_ref(v_alts_1797_);
lean_dec_ref(v_f_1767_);
v___x_1801_ = lean_box(v___x_1800_);
if (v_isShared_1796_ == 0)
{
lean_ctor_set_tag(v___x_1795_, 0);
lean_ctor_set(v___x_1795_, 0, v___x_1801_);
v___x_1803_ = v___x_1795_;
goto v_reusejp_1802_;
}
else
{
lean_object* v_reuseFailAlloc_1804_; 
v_reuseFailAlloc_1804_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1804_, 0, v___x_1801_);
v___x_1803_ = v_reuseFailAlloc_1804_;
goto v_reusejp_1802_;
}
v_reusejp_1802_:
{
return v___x_1803_;
}
}
else
{
if (v___x_1800_ == 0)
{
lean_object* v___x_1805_; lean_object* v___x_1807_; 
lean_dec_ref(v_alts_1797_);
lean_dec_ref(v_f_1767_);
v___x_1805_ = lean_box(v___x_1800_);
if (v_isShared_1796_ == 0)
{
lean_ctor_set_tag(v___x_1795_, 0);
lean_ctor_set(v___x_1795_, 0, v___x_1805_);
v___x_1807_ = v___x_1795_;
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
else
{
size_t v___x_1809_; size_t v___x_1810_; lean_object* v___x_1811_; 
lean_del_object(v___x_1795_);
v___x_1809_ = ((size_t)0ULL);
v___x_1810_ = lean_usize_of_nat(v___x_1799_);
v___x_1811_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go_spec__0(v_pu_1766_, v_f_1767_, v_alts_1797_, v___x_1809_, v___x_1810_, v_a_1769_, v_a_1770_, v_a_1771_, v_a_1772_);
lean_dec_ref(v_alts_1797_);
return v___x_1811_;
}
}
}
}
case 7:
{
lean_object* v_k_1813_; 
v_k_1813_ = lean_ctor_get(v_a_1768_, 3);
lean_inc_ref(v_k_1813_);
lean_dec_ref_known(v_a_1768_, 4);
v_a_1768_ = v_k_1813_;
goto _start;
}
case 8:
{
lean_object* v_k_1815_; 
v_k_1815_ = lean_ctor_get(v_a_1768_, 3);
lean_inc_ref(v_k_1815_);
lean_dec_ref_known(v_a_1768_, 4);
v_a_1768_ = v_k_1815_;
goto _start;
}
case 9:
{
lean_object* v_k_1817_; 
v_k_1817_ = lean_ctor_get(v_a_1768_, 5);
lean_inc_ref(v_k_1817_);
lean_dec_ref_known(v_a_1768_, 6);
v_a_1768_ = v_k_1817_;
goto _start;
}
case 10:
{
lean_object* v_k_1819_; 
v_k_1819_ = lean_ctor_get(v_a_1768_, 2);
lean_inc_ref(v_k_1819_);
lean_dec_ref_known(v_a_1768_, 3);
v_a_1768_ = v_k_1819_;
goto _start;
}
case 11:
{
lean_object* v_k_1821_; 
v_k_1821_ = lean_ctor_get(v_a_1768_, 2);
lean_inc_ref(v_k_1821_);
lean_dec_ref_known(v_a_1768_, 3);
v_a_1768_ = v_k_1821_;
goto _start;
}
case 12:
{
lean_object* v_k_1823_; 
v_k_1823_ = lean_ctor_get(v_a_1768_, 3);
lean_inc_ref(v_k_1823_);
lean_dec_ref_known(v_a_1768_, 4);
v_a_1768_ = v_k_1823_;
goto _start;
}
case 13:
{
lean_object* v_k_1825_; 
v_k_1825_ = lean_ctor_get(v_a_1768_, 1);
lean_inc_ref(v_k_1825_);
lean_dec_ref_known(v_a_1768_, 2);
v_a_1768_ = v_k_1825_;
goto _start;
}
default: 
{
uint8_t v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; 
lean_dec_ref(v_a_1768_);
lean_dec_ref(v_f_1767_);
v___x_1827_ = 0;
v___x_1828_ = lean_box(v___x_1827_);
v___x_1829_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1829_, 0, v___x_1828_);
return v___x_1829_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go_spec__0(uint8_t v_pu_1830_, lean_object* v_f_1831_, lean_object* v_as_1832_, size_t v_i_1833_, size_t v_stop_1834_, lean_object* v___y_1835_, lean_object* v___y_1836_, lean_object* v___y_1837_, lean_object* v___y_1838_){
_start:
{
uint8_t v___x_1840_; 
v___x_1840_ = lean_usize_dec_eq(v_i_1833_, v_stop_1834_);
if (v___x_1840_ == 0)
{
uint8_t v___x_1841_; lean_object* v___y_1843_; lean_object* v___x_1858_; 
v___x_1841_ = 1;
v___x_1858_ = lean_array_uget_borrowed(v_as_1832_, v_i_1833_);
switch(lean_obj_tag(v___x_1858_))
{
case 0:
{
lean_object* v_code_1859_; 
v_code_1859_ = lean_ctor_get(v___x_1858_, 2);
lean_inc_ref(v_code_1859_);
v___y_1843_ = v_code_1859_;
goto v___jp_1842_;
}
case 1:
{
lean_object* v_code_1860_; 
v_code_1860_ = lean_ctor_get(v___x_1858_, 1);
lean_inc_ref(v_code_1860_);
v___y_1843_ = v_code_1860_;
goto v___jp_1842_;
}
case 2:
{
lean_object* v_code_1861_; 
v_code_1861_ = lean_ctor_get(v___x_1858_, 0);
lean_inc_ref(v_code_1861_);
v___y_1843_ = v_code_1861_;
goto v___jp_1842_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1842_:
{
lean_object* v___x_1844_; 
lean_inc_ref(v_f_1831_);
v___x_1844_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go(v_pu_1830_, v_f_1831_, v___y_1843_, v___y_1835_, v___y_1836_, v___y_1837_, v___y_1838_);
if (lean_ptr_tag(v___x_1844_) == 0)
{
lean_object* v_a_1845_; lean_object* v___x_1847_; uint8_t v_isShared_1848_; uint8_t v_isSharedCheck_1857_; 
v_a_1845_ = lean_ctor_get(v___x_1844_, 0);
v_isSharedCheck_1857_ = !lean_is_exclusive(v___x_1844_);
if (v_isSharedCheck_1857_ == 0)
{
v___x_1847_ = v___x_1844_;
v_isShared_1848_ = v_isSharedCheck_1857_;
goto v_resetjp_1846_;
}
else
{
lean_inc(v_a_1845_);
lean_dec(v___x_1844_);
v___x_1847_ = lean_box(0);
v_isShared_1848_ = v_isSharedCheck_1857_;
goto v_resetjp_1846_;
}
v_resetjp_1846_:
{
uint8_t v___x_1849_; 
v___x_1849_ = lean_unbox(v_a_1845_);
lean_dec(v_a_1845_);
if (v___x_1849_ == 0)
{
size_t v___x_1850_; size_t v___x_1851_; 
lean_del_object(v___x_1847_);
v___x_1850_ = ((size_t)1ULL);
v___x_1851_ = lean_usize_add(v_i_1833_, v___x_1850_);
v_i_1833_ = v___x_1851_;
goto _start;
}
else
{
lean_object* v___x_1853_; lean_object* v___x_1855_; 
lean_dec_ref(v_f_1831_);
v___x_1853_ = lean_box(v___x_1841_);
if (v_isShared_1848_ == 0)
{
lean_ctor_set(v___x_1847_, 0, v___x_1853_);
v___x_1855_ = v___x_1847_;
goto v_reusejp_1854_;
}
else
{
lean_object* v_reuseFailAlloc_1856_; 
v_reuseFailAlloc_1856_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1856_, 0, v___x_1853_);
v___x_1855_ = v_reuseFailAlloc_1856_;
goto v_reusejp_1854_;
}
v_reusejp_1854_:
{
return v___x_1855_;
}
}
}
}
else
{
lean_dec_ref(v_f_1831_);
return v___x_1844_;
}
}
}
else
{
uint8_t v___x_1862_; lean_object* v___x_1863_; lean_object* v___x_1864_; 
lean_dec_ref(v_f_1831_);
v___x_1862_ = 0;
v___x_1863_ = lean_box(v___x_1862_);
v___x_1864_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1864_, 0, v___x_1863_);
return v___x_1864_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go_spec__0___boxed(lean_object* v_pu_1865_, lean_object* v_f_1866_, lean_object* v_as_1867_, lean_object* v_i_1868_, lean_object* v_stop_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_, lean_object* v___y_1874_){
_start:
{
uint8_t v_pu_boxed_1875_; size_t v_i_boxed_1876_; size_t v_stop_boxed_1877_; lean_object* v_res_1878_; 
v_pu_boxed_1875_ = lean_unbox(v_pu_1865_);
v_i_boxed_1876_ = lean_unbox_usize(v_i_1868_);
lean_dec(v_i_1868_);
v_stop_boxed_1877_ = lean_unbox_usize(v_stop_1869_);
lean_dec(v_stop_1869_);
v_res_1878_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go_spec__0(v_pu_boxed_1875_, v_f_1866_, v_as_1867_, v_i_boxed_1876_, v_stop_boxed_1877_, v___y_1870_, v___y_1871_, v___y_1872_, v___y_1873_);
lean_dec(v___y_1873_);
lean_dec_ref(v___y_1872_);
lean_dec(v___y_1871_);
lean_dec_ref(v___y_1870_);
lean_dec_ref(v_as_1867_);
return v_res_1878_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go___boxed(lean_object* v_pu_1879_, lean_object* v_f_1880_, lean_object* v_a_1881_, lean_object* v_a_1882_, lean_object* v_a_1883_, lean_object* v_a_1884_, lean_object* v_a_1885_, lean_object* v_a_1886_){
_start:
{
uint8_t v_pu_boxed_1887_; lean_object* v_res_1888_; 
v_pu_boxed_1887_ = lean_unbox(v_pu_1879_);
v_res_1888_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go(v_pu_boxed_1887_, v_f_1880_, v_a_1881_, v_a_1882_, v_a_1883_, v_a_1884_, v_a_1885_);
lean_dec(v_a_1885_);
lean_dec_ref(v_a_1884_);
lean_dec(v_a_1883_);
lean_dec_ref(v_a_1882_);
return v_res_1888_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJp_spec__0(uint8_t v_pu_1889_, lean_object* v_f_1890_, lean_object* v_as_1891_, size_t v_i_1892_, size_t v_stop_1893_, lean_object* v_b_1894_, lean_object* v___y_1895_, lean_object* v___y_1896_, lean_object* v___y_1897_, lean_object* v___y_1898_){
_start:
{
lean_object* v_a_1901_; uint8_t v___x_1905_; 
v___x_1905_ = lean_usize_dec_eq(v_i_1892_, v_stop_1893_);
if (v___x_1905_ == 0)
{
lean_object* v___x_1906_; lean_object* v_value_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; 
v___x_1906_ = lean_array_uget_borrowed(v_as_1891_, v_i_1892_);
v_value_1907_ = lean_ctor_get(v___x_1906_, 1);
v___x_1908_ = lean_box(v_pu_1889_);
lean_inc_ref(v_f_1890_);
v___x_1909_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go___boxed), 8, 2);
lean_closure_set(v___x_1909_, 0, v___x_1908_);
lean_closure_set(v___x_1909_, 1, v_f_1890_);
lean_inc_ref(v_value_1907_);
v___x_1910_ = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_value_1907_, v___x_1909_, v___y_1895_, v___y_1896_, v___y_1897_, v___y_1898_);
if (lean_ptr_tag(v___x_1910_) == 0)
{
lean_object* v_a_1911_; uint8_t v___x_1912_; 
v_a_1911_ = lean_ctor_get(v___x_1910_, 0);
lean_inc(v_a_1911_);
lean_dec_ref_known(v___x_1910_, 1);
v___x_1912_ = lean_unbox(v_a_1911_);
lean_dec(v_a_1911_);
if (v___x_1912_ == 0)
{
v_a_1901_ = v_b_1894_;
goto v___jp_1900_;
}
else
{
lean_object* v___x_1913_; 
lean_inc(v___x_1906_);
v___x_1913_ = lean_array_push(v_b_1894_, v___x_1906_);
v_a_1901_ = v___x_1913_;
goto v___jp_1900_;
}
}
else
{
lean_object* v_a_1914_; lean_object* v___x_1916_; uint8_t v_isShared_1917_; uint8_t v_isSharedCheck_1921_; 
lean_dec_ref(v_b_1894_);
lean_dec_ref(v_f_1890_);
v_a_1914_ = lean_ctor_get(v___x_1910_, 0);
v_isSharedCheck_1921_ = !lean_is_exclusive(v___x_1910_);
if (v_isSharedCheck_1921_ == 0)
{
v___x_1916_ = v___x_1910_;
v_isShared_1917_ = v_isSharedCheck_1921_;
goto v_resetjp_1915_;
}
else
{
lean_inc(v_a_1914_);
lean_dec(v___x_1910_);
v___x_1916_ = lean_box(0);
v_isShared_1917_ = v_isSharedCheck_1921_;
goto v_resetjp_1915_;
}
v_resetjp_1915_:
{
lean_object* v___x_1919_; 
if (v_isShared_1917_ == 0)
{
v___x_1919_ = v___x_1916_;
goto v_reusejp_1918_;
}
else
{
lean_object* v_reuseFailAlloc_1920_; 
v_reuseFailAlloc_1920_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1920_, 0, v_a_1914_);
v___x_1919_ = v_reuseFailAlloc_1920_;
goto v_reusejp_1918_;
}
v_reusejp_1918_:
{
return v___x_1919_;
}
}
}
}
else
{
lean_object* v___x_1922_; 
lean_dec_ref(v_f_1890_);
v___x_1922_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1922_, 0, v_b_1894_);
return v___x_1922_;
}
v___jp_1900_:
{
size_t v___x_1902_; size_t v___x_1903_; 
v___x_1902_ = ((size_t)1ULL);
v___x_1903_ = lean_usize_add(v_i_1892_, v___x_1902_);
v_i_1892_ = v___x_1903_;
v_b_1894_ = v_a_1901_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJp_spec__0___boxed(lean_object* v_pu_1923_, lean_object* v_f_1924_, lean_object* v_as_1925_, lean_object* v_i_1926_, lean_object* v_stop_1927_, lean_object* v_b_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_, lean_object* v___y_1932_, lean_object* v___y_1933_){
_start:
{
uint8_t v_pu_boxed_1934_; size_t v_i_boxed_1935_; size_t v_stop_boxed_1936_; lean_object* v_res_1937_; 
v_pu_boxed_1934_ = lean_unbox(v_pu_1923_);
v_i_boxed_1935_ = lean_unbox_usize(v_i_1926_);
lean_dec(v_i_1926_);
v_stop_boxed_1936_ = lean_unbox_usize(v_stop_1927_);
lean_dec(v_stop_1927_);
v_res_1937_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJp_spec__0(v_pu_boxed_1934_, v_f_1924_, v_as_1925_, v_i_boxed_1935_, v_stop_boxed_1936_, v_b_1928_, v___y_1929_, v___y_1930_, v___y_1931_, v___y_1932_);
lean_dec(v___y_1932_);
lean_dec_ref(v___y_1931_);
lean_dec(v___y_1930_);
lean_dec_ref(v___y_1929_);
lean_dec_ref(v_as_1925_);
return v_res_1937_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByJp(uint8_t v_pu_1938_, lean_object* v_f_1939_, lean_object* v_a_1940_, lean_object* v_a_1941_, lean_object* v_a_1942_, lean_object* v_a_1943_, lean_object* v_a_1944_){
_start:
{
lean_object* v___x_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; uint8_t v___x_1949_; 
v___x_1946_ = lean_unsigned_to_nat(0u);
v___x_1947_ = lean_array_get_size(v_a_1940_);
v___x_1948_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0));
v___x_1949_ = lean_nat_dec_lt(v___x_1946_, v___x_1947_);
if (v___x_1949_ == 0)
{
lean_object* v___x_1950_; 
lean_dec_ref(v_f_1939_);
v___x_1950_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1950_, 0, v___x_1948_);
return v___x_1950_;
}
else
{
size_t v___x_1951_; size_t v___x_1952_; lean_object* v___x_1953_; 
v___x_1951_ = ((size_t)0ULL);
v___x_1952_ = lean_usize_of_nat(v___x_1947_);
v___x_1953_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJp_spec__0(v_pu_1938_, v_f_1939_, v_a_1940_, v___x_1951_, v___x_1952_, v___x_1948_, v_a_1941_, v_a_1942_, v_a_1943_, v_a_1944_);
return v___x_1953_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByJp___boxed(lean_object* v_pu_1954_, lean_object* v_f_1955_, lean_object* v_a_1956_, lean_object* v_a_1957_, lean_object* v_a_1958_, lean_object* v_a_1959_, lean_object* v_a_1960_, lean_object* v_a_1961_){
_start:
{
uint8_t v_pu_boxed_1962_; lean_object* v_res_1963_; 
v_pu_boxed_1962_ = lean_unbox(v_pu_1954_);
v_res_1963_ = l_Lean_Compiler_LCNF_Probe_filterByJp(v_pu_boxed_1962_, v_f_1955_, v_a_1956_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_);
lean_dec(v_a_1960_);
lean_dec_ref(v_a_1959_);
lean_dec(v_a_1958_);
lean_dec_ref(v_a_1957_);
lean_dec_ref(v_a_1956_);
return v_res_1963_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go(uint8_t v_pu_1964_, lean_object* v_f_1965_, lean_object* v_a_1966_, lean_object* v_a_1967_, lean_object* v_a_1968_, lean_object* v_a_1969_, lean_object* v_a_1970_){
_start:
{
switch(lean_ptr_tag(v_a_1966_))
{
case 0:
{
lean_object* v_k_1972_; 
v_k_1972_ = lean_ctor_get(v_a_1966_, 1);
lean_inc_ref(v_k_1972_);
lean_dec_ref_known(v_a_1966_, 2);
v_a_1966_ = v_k_1972_;
goto _start;
}
case 1:
{
lean_object* v_decl_1974_; lean_object* v_k_1975_; lean_object* v___x_1976_; 
v_decl_1974_ = lean_ctor_get(v_a_1966_, 0);
lean_inc_ref_n(v_decl_1974_, 2);
v_k_1975_ = lean_ctor_get(v_a_1966_, 1);
lean_inc_ref(v_k_1975_);
lean_dec_ref_known(v_a_1966_, 2);
lean_inc_ref(v_f_1965_);
lean_inc(v_a_1970_);
lean_inc_ref(v_a_1969_);
lean_inc(v_a_1968_);
lean_inc_ref(v_a_1967_);
v___x_1976_ = lean_apply_6(v_f_1965_, v_decl_1974_, v_a_1967_, v_a_1968_, v_a_1969_, v_a_1970_, lean_box(0));
if (lean_ptr_tag(v___x_1976_) == 0)
{
lean_object* v_a_1977_; uint8_t v___x_1978_; 
v_a_1977_ = lean_ctor_get(v___x_1976_, 0);
lean_inc(v_a_1977_);
v___x_1978_ = lean_unbox(v_a_1977_);
lean_dec(v_a_1977_);
if (v___x_1978_ == 0)
{
lean_object* v_value_1979_; lean_object* v___x_1980_; 
lean_dec_ref_known(v___x_1976_, 1);
v_value_1979_ = lean_ctor_get(v_decl_1974_, 4);
lean_inc_ref(v_value_1979_);
lean_dec_ref(v_decl_1974_);
lean_inc_ref(v_f_1965_);
v___x_1980_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go(v_pu_1964_, v_f_1965_, v_value_1979_, v_a_1967_, v_a_1968_, v_a_1969_, v_a_1970_);
if (lean_ptr_tag(v___x_1980_) == 0)
{
lean_object* v_a_1981_; uint8_t v___x_1982_; 
v_a_1981_ = lean_ctor_get(v___x_1980_, 0);
v___x_1982_ = lean_unbox(v_a_1981_);
if (v___x_1982_ == 0)
{
lean_dec_ref_known(v___x_1980_, 1);
v_a_1966_ = v_k_1975_;
goto _start;
}
else
{
lean_dec_ref(v_k_1975_);
lean_dec_ref(v_f_1965_);
return v___x_1980_;
}
}
else
{
lean_dec_ref(v_k_1975_);
lean_dec_ref(v_f_1965_);
return v___x_1980_;
}
}
else
{
lean_dec_ref(v_k_1975_);
lean_dec_ref(v_decl_1974_);
lean_dec_ref(v_f_1965_);
return v___x_1976_;
}
}
else
{
lean_dec_ref(v_k_1975_);
lean_dec_ref(v_decl_1974_);
lean_dec_ref(v_f_1965_);
return v___x_1976_;
}
}
case 2:
{
lean_object* v_decl_1984_; lean_object* v_k_1985_; lean_object* v___x_1986_; 
v_decl_1984_ = lean_ctor_get(v_a_1966_, 0);
lean_inc_ref_n(v_decl_1984_, 2);
v_k_1985_ = lean_ctor_get(v_a_1966_, 1);
lean_inc_ref(v_k_1985_);
lean_dec_ref_known(v_a_1966_, 2);
lean_inc_ref(v_f_1965_);
lean_inc(v_a_1970_);
lean_inc_ref(v_a_1969_);
lean_inc(v_a_1968_);
lean_inc_ref(v_a_1967_);
v___x_1986_ = lean_apply_6(v_f_1965_, v_decl_1984_, v_a_1967_, v_a_1968_, v_a_1969_, v_a_1970_, lean_box(0));
if (lean_ptr_tag(v___x_1986_) == 0)
{
lean_object* v_a_1987_; uint8_t v___x_1988_; 
v_a_1987_ = lean_ctor_get(v___x_1986_, 0);
lean_inc(v_a_1987_);
v___x_1988_ = lean_unbox(v_a_1987_);
lean_dec(v_a_1987_);
if (v___x_1988_ == 0)
{
lean_object* v_value_1989_; lean_object* v___x_1990_; 
lean_dec_ref_known(v___x_1986_, 1);
v_value_1989_ = lean_ctor_get(v_decl_1984_, 4);
lean_inc_ref(v_value_1989_);
lean_dec_ref(v_decl_1984_);
lean_inc_ref(v_f_1965_);
v___x_1990_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go(v_pu_1964_, v_f_1965_, v_value_1989_, v_a_1967_, v_a_1968_, v_a_1969_, v_a_1970_);
if (lean_ptr_tag(v___x_1990_) == 0)
{
lean_object* v_a_1991_; uint8_t v___x_1992_; 
v_a_1991_ = lean_ctor_get(v___x_1990_, 0);
v___x_1992_ = lean_unbox(v_a_1991_);
if (v___x_1992_ == 0)
{
lean_dec_ref_known(v___x_1990_, 1);
v_a_1966_ = v_k_1985_;
goto _start;
}
else
{
lean_dec_ref(v_k_1985_);
lean_dec_ref(v_f_1965_);
return v___x_1990_;
}
}
else
{
lean_dec_ref(v_k_1985_);
lean_dec_ref(v_f_1965_);
return v___x_1990_;
}
}
else
{
lean_dec_ref(v_k_1985_);
lean_dec_ref(v_decl_1984_);
lean_dec_ref(v_f_1965_);
return v___x_1986_;
}
}
else
{
lean_dec_ref(v_k_1985_);
lean_dec_ref(v_decl_1984_);
lean_dec_ref(v_f_1965_);
return v___x_1986_;
}
}
case 4:
{
lean_object* v_cases_1994_; lean_object* v___x_1996_; uint8_t v_isShared_1997_; uint8_t v_isSharedCheck_2013_; 
v_cases_1994_ = lean_ctor_get(v_a_1966_, 0);
v_isSharedCheck_2013_ = !lean_is_exclusive(v_a_1966_);
if (v_isSharedCheck_2013_ == 0)
{
v___x_1996_ = v_a_1966_;
v_isShared_1997_ = v_isSharedCheck_2013_;
goto v_resetjp_1995_;
}
else
{
lean_inc(v_cases_1994_);
lean_dec(v_a_1966_);
v___x_1996_ = lean_box(0);
v_isShared_1997_ = v_isSharedCheck_2013_;
goto v_resetjp_1995_;
}
v_resetjp_1995_:
{
lean_object* v_alts_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; uint8_t v___x_2001_; 
v_alts_1998_ = lean_ctor_get(v_cases_1994_, 3);
lean_inc_ref(v_alts_1998_);
lean_dec_ref(v_cases_1994_);
v___x_1999_ = lean_unsigned_to_nat(0u);
v___x_2000_ = lean_array_get_size(v_alts_1998_);
v___x_2001_ = lean_nat_dec_lt(v___x_1999_, v___x_2000_);
if (v___x_2001_ == 0)
{
lean_object* v___x_2002_; lean_object* v___x_2004_; 
lean_dec_ref(v_alts_1998_);
lean_dec_ref(v_f_1965_);
v___x_2002_ = lean_box(v___x_2001_);
if (v_isShared_1997_ == 0)
{
lean_ctor_set_tag(v___x_1996_, 0);
lean_ctor_set(v___x_1996_, 0, v___x_2002_);
v___x_2004_ = v___x_1996_;
goto v_reusejp_2003_;
}
else
{
lean_object* v_reuseFailAlloc_2005_; 
v_reuseFailAlloc_2005_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2005_, 0, v___x_2002_);
v___x_2004_ = v_reuseFailAlloc_2005_;
goto v_reusejp_2003_;
}
v_reusejp_2003_:
{
return v___x_2004_;
}
}
else
{
if (v___x_2001_ == 0)
{
lean_object* v___x_2006_; lean_object* v___x_2008_; 
lean_dec_ref(v_alts_1998_);
lean_dec_ref(v_f_1965_);
v___x_2006_ = lean_box(v___x_2001_);
if (v_isShared_1997_ == 0)
{
lean_ctor_set_tag(v___x_1996_, 0);
lean_ctor_set(v___x_1996_, 0, v___x_2006_);
v___x_2008_ = v___x_1996_;
goto v_reusejp_2007_;
}
else
{
lean_object* v_reuseFailAlloc_2009_; 
v_reuseFailAlloc_2009_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2009_, 0, v___x_2006_);
v___x_2008_ = v_reuseFailAlloc_2009_;
goto v_reusejp_2007_;
}
v_reusejp_2007_:
{
return v___x_2008_;
}
}
else
{
size_t v___x_2010_; size_t v___x_2011_; lean_object* v___x_2012_; 
lean_del_object(v___x_1996_);
v___x_2010_ = ((size_t)0ULL);
v___x_2011_ = lean_usize_of_nat(v___x_2000_);
v___x_2012_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go_spec__0(v_pu_1964_, v_f_1965_, v_alts_1998_, v___x_2010_, v___x_2011_, v_a_1967_, v_a_1968_, v_a_1969_, v_a_1970_);
lean_dec_ref(v_alts_1998_);
return v___x_2012_;
}
}
}
}
case 7:
{
lean_object* v_k_2014_; 
v_k_2014_ = lean_ctor_get(v_a_1966_, 3);
lean_inc_ref(v_k_2014_);
lean_dec_ref_known(v_a_1966_, 4);
v_a_1966_ = v_k_2014_;
goto _start;
}
case 8:
{
lean_object* v_k_2016_; 
v_k_2016_ = lean_ctor_get(v_a_1966_, 3);
lean_inc_ref(v_k_2016_);
lean_dec_ref_known(v_a_1966_, 4);
v_a_1966_ = v_k_2016_;
goto _start;
}
case 9:
{
lean_object* v_k_2018_; 
v_k_2018_ = lean_ctor_get(v_a_1966_, 5);
lean_inc_ref(v_k_2018_);
lean_dec_ref_known(v_a_1966_, 6);
v_a_1966_ = v_k_2018_;
goto _start;
}
case 10:
{
lean_object* v_k_2020_; 
v_k_2020_ = lean_ctor_get(v_a_1966_, 2);
lean_inc_ref(v_k_2020_);
lean_dec_ref_known(v_a_1966_, 3);
v_a_1966_ = v_k_2020_;
goto _start;
}
case 11:
{
lean_object* v_k_2022_; 
v_k_2022_ = lean_ctor_get(v_a_1966_, 2);
lean_inc_ref(v_k_2022_);
lean_dec_ref_known(v_a_1966_, 3);
v_a_1966_ = v_k_2022_;
goto _start;
}
case 12:
{
lean_object* v_k_2024_; 
v_k_2024_ = lean_ctor_get(v_a_1966_, 3);
lean_inc_ref(v_k_2024_);
lean_dec_ref_known(v_a_1966_, 4);
v_a_1966_ = v_k_2024_;
goto _start;
}
case 13:
{
lean_object* v_k_2026_; 
v_k_2026_ = lean_ctor_get(v_a_1966_, 1);
lean_inc_ref(v_k_2026_);
lean_dec_ref_known(v_a_1966_, 2);
v_a_1966_ = v_k_2026_;
goto _start;
}
default: 
{
uint8_t v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; 
lean_dec_ref(v_a_1966_);
lean_dec_ref(v_f_1965_);
v___x_2028_ = 0;
v___x_2029_ = lean_box(v___x_2028_);
v___x_2030_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2030_, 0, v___x_2029_);
return v___x_2030_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go_spec__0(uint8_t v_pu_2031_, lean_object* v_f_2032_, lean_object* v_as_2033_, size_t v_i_2034_, size_t v_stop_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_, lean_object* v___y_2039_){
_start:
{
uint8_t v___x_2041_; 
v___x_2041_ = lean_usize_dec_eq(v_i_2034_, v_stop_2035_);
if (v___x_2041_ == 0)
{
uint8_t v___x_2042_; lean_object* v___y_2044_; lean_object* v___x_2059_; 
v___x_2042_ = 1;
v___x_2059_ = lean_array_uget_borrowed(v_as_2033_, v_i_2034_);
switch(lean_obj_tag(v___x_2059_))
{
case 0:
{
lean_object* v_code_2060_; 
v_code_2060_ = lean_ctor_get(v___x_2059_, 2);
lean_inc_ref(v_code_2060_);
v___y_2044_ = v_code_2060_;
goto v___jp_2043_;
}
case 1:
{
lean_object* v_code_2061_; 
v_code_2061_ = lean_ctor_get(v___x_2059_, 1);
lean_inc_ref(v_code_2061_);
v___y_2044_ = v_code_2061_;
goto v___jp_2043_;
}
case 2:
{
lean_object* v_code_2062_; 
v_code_2062_ = lean_ctor_get(v___x_2059_, 0);
lean_inc_ref(v_code_2062_);
v___y_2044_ = v_code_2062_;
goto v___jp_2043_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2043_:
{
lean_object* v___x_2045_; 
lean_inc_ref(v_f_2032_);
v___x_2045_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go(v_pu_2031_, v_f_2032_, v___y_2044_, v___y_2036_, v___y_2037_, v___y_2038_, v___y_2039_);
if (lean_ptr_tag(v___x_2045_) == 0)
{
lean_object* v_a_2046_; lean_object* v___x_2048_; uint8_t v_isShared_2049_; uint8_t v_isSharedCheck_2058_; 
v_a_2046_ = lean_ctor_get(v___x_2045_, 0);
v_isSharedCheck_2058_ = !lean_is_exclusive(v___x_2045_);
if (v_isSharedCheck_2058_ == 0)
{
v___x_2048_ = v___x_2045_;
v_isShared_2049_ = v_isSharedCheck_2058_;
goto v_resetjp_2047_;
}
else
{
lean_inc(v_a_2046_);
lean_dec(v___x_2045_);
v___x_2048_ = lean_box(0);
v_isShared_2049_ = v_isSharedCheck_2058_;
goto v_resetjp_2047_;
}
v_resetjp_2047_:
{
uint8_t v___x_2050_; 
v___x_2050_ = lean_unbox(v_a_2046_);
lean_dec(v_a_2046_);
if (v___x_2050_ == 0)
{
size_t v___x_2051_; size_t v___x_2052_; 
lean_del_object(v___x_2048_);
v___x_2051_ = ((size_t)1ULL);
v___x_2052_ = lean_usize_add(v_i_2034_, v___x_2051_);
v_i_2034_ = v___x_2052_;
goto _start;
}
else
{
lean_object* v___x_2054_; lean_object* v___x_2056_; 
lean_dec_ref(v_f_2032_);
v___x_2054_ = lean_box(v___x_2042_);
if (v_isShared_2049_ == 0)
{
lean_ctor_set(v___x_2048_, 0, v___x_2054_);
v___x_2056_ = v___x_2048_;
goto v_reusejp_2055_;
}
else
{
lean_object* v_reuseFailAlloc_2057_; 
v_reuseFailAlloc_2057_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2057_, 0, v___x_2054_);
v___x_2056_ = v_reuseFailAlloc_2057_;
goto v_reusejp_2055_;
}
v_reusejp_2055_:
{
return v___x_2056_;
}
}
}
}
else
{
lean_dec_ref(v_f_2032_);
return v___x_2045_;
}
}
}
else
{
uint8_t v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; 
lean_dec_ref(v_f_2032_);
v___x_2063_ = 0;
v___x_2064_ = lean_box(v___x_2063_);
v___x_2065_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2065_, 0, v___x_2064_);
return v___x_2065_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go_spec__0___boxed(lean_object* v_pu_2066_, lean_object* v_f_2067_, lean_object* v_as_2068_, lean_object* v_i_2069_, lean_object* v_stop_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_){
_start:
{
uint8_t v_pu_boxed_2076_; size_t v_i_boxed_2077_; size_t v_stop_boxed_2078_; lean_object* v_res_2079_; 
v_pu_boxed_2076_ = lean_unbox(v_pu_2066_);
v_i_boxed_2077_ = lean_unbox_usize(v_i_2069_);
lean_dec(v_i_2069_);
v_stop_boxed_2078_ = lean_unbox_usize(v_stop_2070_);
lean_dec(v_stop_2070_);
v_res_2079_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go_spec__0(v_pu_boxed_2076_, v_f_2067_, v_as_2068_, v_i_boxed_2077_, v_stop_boxed_2078_, v___y_2071_, v___y_2072_, v___y_2073_, v___y_2074_);
lean_dec(v___y_2074_);
lean_dec_ref(v___y_2073_);
lean_dec(v___y_2072_);
lean_dec_ref(v___y_2071_);
lean_dec_ref(v_as_2068_);
return v_res_2079_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go___boxed(lean_object* v_pu_2080_, lean_object* v_f_2081_, lean_object* v_a_2082_, lean_object* v_a_2083_, lean_object* v_a_2084_, lean_object* v_a_2085_, lean_object* v_a_2086_, lean_object* v_a_2087_){
_start:
{
uint8_t v_pu_boxed_2088_; lean_object* v_res_2089_; 
v_pu_boxed_2088_ = lean_unbox(v_pu_2080_);
v_res_2089_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go(v_pu_boxed_2088_, v_f_2081_, v_a_2082_, v_a_2083_, v_a_2084_, v_a_2085_, v_a_2086_);
lean_dec(v_a_2086_);
lean_dec_ref(v_a_2085_);
lean_dec(v_a_2084_);
lean_dec_ref(v_a_2083_);
return v_res_2089_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFunDecl_spec__0(uint8_t v_pu_2090_, lean_object* v_f_2091_, lean_object* v_as_2092_, size_t v_i_2093_, size_t v_stop_2094_, lean_object* v_b_2095_, lean_object* v___y_2096_, lean_object* v___y_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_){
_start:
{
lean_object* v_a_2102_; uint8_t v___x_2106_; 
v___x_2106_ = lean_usize_dec_eq(v_i_2093_, v_stop_2094_);
if (v___x_2106_ == 0)
{
lean_object* v___x_2107_; lean_object* v_value_2108_; lean_object* v___x_2109_; lean_object* v___x_2110_; lean_object* v___x_2111_; 
v___x_2107_ = lean_array_uget_borrowed(v_as_2092_, v_i_2093_);
v_value_2108_ = lean_ctor_get(v___x_2107_, 1);
v___x_2109_ = lean_box(v_pu_2090_);
lean_inc_ref(v_f_2091_);
v___x_2110_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go___boxed), 8, 2);
lean_closure_set(v___x_2110_, 0, v___x_2109_);
lean_closure_set(v___x_2110_, 1, v_f_2091_);
lean_inc_ref(v_value_2108_);
v___x_2111_ = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_value_2108_, v___x_2110_, v___y_2096_, v___y_2097_, v___y_2098_, v___y_2099_);
if (lean_ptr_tag(v___x_2111_) == 0)
{
lean_object* v_a_2112_; uint8_t v___x_2113_; 
v_a_2112_ = lean_ctor_get(v___x_2111_, 0);
lean_inc(v_a_2112_);
lean_dec_ref_known(v___x_2111_, 1);
v___x_2113_ = lean_unbox(v_a_2112_);
lean_dec(v_a_2112_);
if (v___x_2113_ == 0)
{
v_a_2102_ = v_b_2095_;
goto v___jp_2101_;
}
else
{
lean_object* v___x_2114_; 
lean_inc(v___x_2107_);
v___x_2114_ = lean_array_push(v_b_2095_, v___x_2107_);
v_a_2102_ = v___x_2114_;
goto v___jp_2101_;
}
}
else
{
lean_object* v_a_2115_; lean_object* v___x_2117_; uint8_t v_isShared_2118_; uint8_t v_isSharedCheck_2122_; 
lean_dec_ref(v_b_2095_);
lean_dec_ref(v_f_2091_);
v_a_2115_ = lean_ctor_get(v___x_2111_, 0);
v_isSharedCheck_2122_ = !lean_is_exclusive(v___x_2111_);
if (v_isSharedCheck_2122_ == 0)
{
v___x_2117_ = v___x_2111_;
v_isShared_2118_ = v_isSharedCheck_2122_;
goto v_resetjp_2116_;
}
else
{
lean_inc(v_a_2115_);
lean_dec(v___x_2111_);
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
else
{
lean_object* v___x_2123_; 
lean_dec_ref(v_f_2091_);
v___x_2123_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2123_, 0, v_b_2095_);
return v___x_2123_;
}
v___jp_2101_:
{
size_t v___x_2103_; size_t v___x_2104_; 
v___x_2103_ = ((size_t)1ULL);
v___x_2104_ = lean_usize_add(v_i_2093_, v___x_2103_);
v_i_2093_ = v___x_2104_;
v_b_2095_ = v_a_2102_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFunDecl_spec__0___boxed(lean_object* v_pu_2124_, lean_object* v_f_2125_, lean_object* v_as_2126_, lean_object* v_i_2127_, lean_object* v_stop_2128_, lean_object* v_b_2129_, lean_object* v___y_2130_, lean_object* v___y_2131_, lean_object* v___y_2132_, lean_object* v___y_2133_, lean_object* v___y_2134_){
_start:
{
uint8_t v_pu_boxed_2135_; size_t v_i_boxed_2136_; size_t v_stop_boxed_2137_; lean_object* v_res_2138_; 
v_pu_boxed_2135_ = lean_unbox(v_pu_2124_);
v_i_boxed_2136_ = lean_unbox_usize(v_i_2127_);
lean_dec(v_i_2127_);
v_stop_boxed_2137_ = lean_unbox_usize(v_stop_2128_);
lean_dec(v_stop_2128_);
v_res_2138_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFunDecl_spec__0(v_pu_boxed_2135_, v_f_2125_, v_as_2126_, v_i_boxed_2136_, v_stop_boxed_2137_, v_b_2129_, v___y_2130_, v___y_2131_, v___y_2132_, v___y_2133_);
lean_dec(v___y_2133_);
lean_dec_ref(v___y_2132_);
lean_dec(v___y_2131_);
lean_dec_ref(v___y_2130_);
lean_dec_ref(v_as_2126_);
return v_res_2138_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByFunDecl(uint8_t v_pu_2139_, lean_object* v_f_2140_, lean_object* v_a_2141_, lean_object* v_a_2142_, lean_object* v_a_2143_, lean_object* v_a_2144_, lean_object* v_a_2145_){
_start:
{
lean_object* v___x_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; uint8_t v___x_2150_; 
v___x_2147_ = lean_unsigned_to_nat(0u);
v___x_2148_ = lean_array_get_size(v_a_2141_);
v___x_2149_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0));
v___x_2150_ = lean_nat_dec_lt(v___x_2147_, v___x_2148_);
if (v___x_2150_ == 0)
{
lean_object* v___x_2151_; 
lean_dec_ref(v_f_2140_);
v___x_2151_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2151_, 0, v___x_2149_);
return v___x_2151_;
}
else
{
size_t v___x_2152_; size_t v___x_2153_; lean_object* v___x_2154_; 
v___x_2152_ = ((size_t)0ULL);
v___x_2153_ = lean_usize_of_nat(v___x_2148_);
v___x_2154_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFunDecl_spec__0(v_pu_2139_, v_f_2140_, v_a_2141_, v___x_2152_, v___x_2153_, v___x_2149_, v_a_2142_, v_a_2143_, v_a_2144_, v_a_2145_);
return v___x_2154_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByFunDecl___boxed(lean_object* v_pu_2155_, lean_object* v_f_2156_, lean_object* v_a_2157_, lean_object* v_a_2158_, lean_object* v_a_2159_, lean_object* v_a_2160_, lean_object* v_a_2161_, lean_object* v_a_2162_){
_start:
{
uint8_t v_pu_boxed_2163_; lean_object* v_res_2164_; 
v_pu_boxed_2163_ = lean_unbox(v_pu_2155_);
v_res_2164_ = l_Lean_Compiler_LCNF_Probe_filterByFunDecl(v_pu_boxed_2163_, v_f_2156_, v_a_2157_, v_a_2158_, v_a_2159_, v_a_2160_, v_a_2161_);
lean_dec(v_a_2161_);
lean_dec_ref(v_a_2160_);
lean_dec(v_a_2159_);
lean_dec_ref(v_a_2158_);
lean_dec_ref(v_a_2157_);
return v_res_2164_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go(uint8_t v_pu_2165_, lean_object* v_f_2166_, lean_object* v_a_2167_, lean_object* v_a_2168_, lean_object* v_a_2169_, lean_object* v_a_2170_, lean_object* v_a_2171_){
_start:
{
switch(lean_ptr_tag(v_a_2167_))
{
case 0:
{
lean_object* v_k_2173_; 
v_k_2173_ = lean_ctor_get(v_a_2167_, 1);
lean_inc_ref(v_k_2173_);
lean_dec_ref_known(v_a_2167_, 2);
v_a_2167_ = v_k_2173_;
goto _start;
}
case 1:
{
lean_object* v_decl_2175_; lean_object* v_k_2176_; lean_object* v_value_2177_; lean_object* v___x_2178_; 
v_decl_2175_ = lean_ctor_get(v_a_2167_, 0);
lean_inc_ref(v_decl_2175_);
v_k_2176_ = lean_ctor_get(v_a_2167_, 1);
lean_inc_ref(v_k_2176_);
lean_dec_ref_known(v_a_2167_, 2);
v_value_2177_ = lean_ctor_get(v_decl_2175_, 4);
lean_inc_ref(v_value_2177_);
lean_dec_ref(v_decl_2175_);
lean_inc_ref(v_f_2166_);
v___x_2178_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go(v_pu_2165_, v_f_2166_, v_value_2177_, v_a_2168_, v_a_2169_, v_a_2170_, v_a_2171_);
if (lean_ptr_tag(v___x_2178_) == 0)
{
lean_object* v_a_2179_; uint8_t v___x_2180_; 
v_a_2179_ = lean_ctor_get(v___x_2178_, 0);
v___x_2180_ = lean_unbox(v_a_2179_);
if (v___x_2180_ == 0)
{
lean_dec_ref_known(v___x_2178_, 1);
v_a_2167_ = v_k_2176_;
goto _start;
}
else
{
lean_dec_ref(v_k_2176_);
lean_dec_ref(v_f_2166_);
return v___x_2178_;
}
}
else
{
lean_dec_ref(v_k_2176_);
lean_dec_ref(v_f_2166_);
return v___x_2178_;
}
}
case 2:
{
lean_object* v_decl_2182_; lean_object* v_k_2183_; lean_object* v_value_2184_; lean_object* v___x_2185_; 
v_decl_2182_ = lean_ctor_get(v_a_2167_, 0);
lean_inc_ref(v_decl_2182_);
v_k_2183_ = lean_ctor_get(v_a_2167_, 1);
lean_inc_ref(v_k_2183_);
lean_dec_ref_known(v_a_2167_, 2);
v_value_2184_ = lean_ctor_get(v_decl_2182_, 4);
lean_inc_ref(v_value_2184_);
lean_dec_ref(v_decl_2182_);
lean_inc_ref(v_f_2166_);
v___x_2185_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go(v_pu_2165_, v_f_2166_, v_value_2184_, v_a_2168_, v_a_2169_, v_a_2170_, v_a_2171_);
if (lean_ptr_tag(v___x_2185_) == 0)
{
lean_object* v_a_2186_; uint8_t v___x_2187_; 
v_a_2186_ = lean_ctor_get(v___x_2185_, 0);
v___x_2187_ = lean_unbox(v_a_2186_);
if (v___x_2187_ == 0)
{
lean_dec_ref_known(v___x_2185_, 1);
v_a_2167_ = v_k_2183_;
goto _start;
}
else
{
lean_dec_ref(v_k_2183_);
lean_dec_ref(v_f_2166_);
return v___x_2185_;
}
}
else
{
lean_dec_ref(v_k_2183_);
lean_dec_ref(v_f_2166_);
return v___x_2185_;
}
}
case 4:
{
lean_object* v_cases_2189_; lean_object* v___x_2190_; 
v_cases_2189_ = lean_ctor_get(v_a_2167_, 0);
lean_inc_ref_n(v_cases_2189_, 2);
lean_dec_ref_known(v_a_2167_, 1);
lean_inc_ref(v_f_2166_);
lean_inc(v_a_2171_);
lean_inc_ref(v_a_2170_);
lean_inc(v_a_2169_);
lean_inc_ref(v_a_2168_);
v___x_2190_ = lean_apply_6(v_f_2166_, v_cases_2189_, v_a_2168_, v_a_2169_, v_a_2170_, v_a_2171_, lean_box(0));
if (lean_ptr_tag(v___x_2190_) == 0)
{
lean_object* v_a_2191_; uint8_t v___x_2192_; 
v_a_2191_ = lean_ctor_get(v___x_2190_, 0);
lean_inc(v_a_2191_);
v___x_2192_ = lean_unbox(v_a_2191_);
lean_dec(v_a_2191_);
if (v___x_2192_ == 0)
{
lean_object* v___x_2194_; uint8_t v_isShared_2195_; uint8_t v_isSharedCheck_2211_; 
v_isSharedCheck_2211_ = !lean_is_exclusive(v___x_2190_);
if (v_isSharedCheck_2211_ == 0)
{
lean_object* v_unused_2212_; 
v_unused_2212_ = lean_ctor_get(v___x_2190_, 0);
lean_dec(v_unused_2212_);
v___x_2194_ = v___x_2190_;
v_isShared_2195_ = v_isSharedCheck_2211_;
goto v_resetjp_2193_;
}
else
{
lean_dec(v___x_2190_);
v___x_2194_ = lean_box(0);
v_isShared_2195_ = v_isSharedCheck_2211_;
goto v_resetjp_2193_;
}
v_resetjp_2193_:
{
lean_object* v_alts_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; uint8_t v___x_2199_; 
v_alts_2196_ = lean_ctor_get(v_cases_2189_, 3);
lean_inc_ref(v_alts_2196_);
lean_dec_ref(v_cases_2189_);
v___x_2197_ = lean_unsigned_to_nat(0u);
v___x_2198_ = lean_array_get_size(v_alts_2196_);
v___x_2199_ = lean_nat_dec_lt(v___x_2197_, v___x_2198_);
if (v___x_2199_ == 0)
{
lean_object* v___x_2200_; lean_object* v___x_2202_; 
lean_dec_ref(v_alts_2196_);
lean_dec_ref(v_f_2166_);
v___x_2200_ = lean_box(v___x_2199_);
if (v_isShared_2195_ == 0)
{
lean_ctor_set(v___x_2194_, 0, v___x_2200_);
v___x_2202_ = v___x_2194_;
goto v_reusejp_2201_;
}
else
{
lean_object* v_reuseFailAlloc_2203_; 
v_reuseFailAlloc_2203_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2203_, 0, v___x_2200_);
v___x_2202_ = v_reuseFailAlloc_2203_;
goto v_reusejp_2201_;
}
v_reusejp_2201_:
{
return v___x_2202_;
}
}
else
{
if (v___x_2199_ == 0)
{
lean_object* v___x_2204_; lean_object* v___x_2206_; 
lean_dec_ref(v_alts_2196_);
lean_dec_ref(v_f_2166_);
v___x_2204_ = lean_box(v___x_2199_);
if (v_isShared_2195_ == 0)
{
lean_ctor_set(v___x_2194_, 0, v___x_2204_);
v___x_2206_ = v___x_2194_;
goto v_reusejp_2205_;
}
else
{
lean_object* v_reuseFailAlloc_2207_; 
v_reuseFailAlloc_2207_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2207_, 0, v___x_2204_);
v___x_2206_ = v_reuseFailAlloc_2207_;
goto v_reusejp_2205_;
}
v_reusejp_2205_:
{
return v___x_2206_;
}
}
else
{
size_t v___x_2208_; size_t v___x_2209_; lean_object* v___x_2210_; 
lean_del_object(v___x_2194_);
v___x_2208_ = ((size_t)0ULL);
v___x_2209_ = lean_usize_of_nat(v___x_2198_);
v___x_2210_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go_spec__0(v_pu_2165_, v_f_2166_, v_alts_2196_, v___x_2208_, v___x_2209_, v_a_2168_, v_a_2169_, v_a_2170_, v_a_2171_);
lean_dec_ref(v_alts_2196_);
return v___x_2210_;
}
}
}
}
else
{
lean_dec_ref(v_cases_2189_);
lean_dec_ref(v_f_2166_);
return v___x_2190_;
}
}
else
{
lean_dec_ref(v_cases_2189_);
lean_dec_ref(v_f_2166_);
return v___x_2190_;
}
}
case 7:
{
lean_object* v_k_2213_; 
v_k_2213_ = lean_ctor_get(v_a_2167_, 3);
lean_inc_ref(v_k_2213_);
lean_dec_ref_known(v_a_2167_, 4);
v_a_2167_ = v_k_2213_;
goto _start;
}
case 8:
{
lean_object* v_k_2215_; 
v_k_2215_ = lean_ctor_get(v_a_2167_, 3);
lean_inc_ref(v_k_2215_);
lean_dec_ref_known(v_a_2167_, 4);
v_a_2167_ = v_k_2215_;
goto _start;
}
case 9:
{
lean_object* v_k_2217_; 
v_k_2217_ = lean_ctor_get(v_a_2167_, 5);
lean_inc_ref(v_k_2217_);
lean_dec_ref_known(v_a_2167_, 6);
v_a_2167_ = v_k_2217_;
goto _start;
}
case 10:
{
lean_object* v_k_2219_; 
v_k_2219_ = lean_ctor_get(v_a_2167_, 2);
lean_inc_ref(v_k_2219_);
lean_dec_ref_known(v_a_2167_, 3);
v_a_2167_ = v_k_2219_;
goto _start;
}
case 11:
{
lean_object* v_k_2221_; 
v_k_2221_ = lean_ctor_get(v_a_2167_, 2);
lean_inc_ref(v_k_2221_);
lean_dec_ref_known(v_a_2167_, 3);
v_a_2167_ = v_k_2221_;
goto _start;
}
case 12:
{
lean_object* v_k_2223_; 
v_k_2223_ = lean_ctor_get(v_a_2167_, 3);
lean_inc_ref(v_k_2223_);
lean_dec_ref_known(v_a_2167_, 4);
v_a_2167_ = v_k_2223_;
goto _start;
}
case 13:
{
lean_object* v_k_2225_; 
v_k_2225_ = lean_ctor_get(v_a_2167_, 1);
lean_inc_ref(v_k_2225_);
lean_dec_ref_known(v_a_2167_, 2);
v_a_2167_ = v_k_2225_;
goto _start;
}
default: 
{
uint8_t v___x_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; 
lean_dec_ref(v_a_2167_);
lean_dec_ref(v_f_2166_);
v___x_2227_ = 0;
v___x_2228_ = lean_box(v___x_2227_);
v___x_2229_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2229_, 0, v___x_2228_);
return v___x_2229_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go_spec__0(uint8_t v_pu_2230_, lean_object* v_f_2231_, lean_object* v_as_2232_, size_t v_i_2233_, size_t v_stop_2234_, lean_object* v___y_2235_, lean_object* v___y_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_){
_start:
{
uint8_t v___x_2240_; 
v___x_2240_ = lean_usize_dec_eq(v_i_2233_, v_stop_2234_);
if (v___x_2240_ == 0)
{
uint8_t v___x_2241_; lean_object* v___y_2243_; lean_object* v___x_2258_; 
v___x_2241_ = 1;
v___x_2258_ = lean_array_uget_borrowed(v_as_2232_, v_i_2233_);
switch(lean_obj_tag(v___x_2258_))
{
case 0:
{
lean_object* v_code_2259_; 
v_code_2259_ = lean_ctor_get(v___x_2258_, 2);
lean_inc_ref(v_code_2259_);
v___y_2243_ = v_code_2259_;
goto v___jp_2242_;
}
case 1:
{
lean_object* v_code_2260_; 
v_code_2260_ = lean_ctor_get(v___x_2258_, 1);
lean_inc_ref(v_code_2260_);
v___y_2243_ = v_code_2260_;
goto v___jp_2242_;
}
case 2:
{
lean_object* v_code_2261_; 
v_code_2261_ = lean_ctor_get(v___x_2258_, 0);
lean_inc_ref(v_code_2261_);
v___y_2243_ = v_code_2261_;
goto v___jp_2242_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2242_:
{
lean_object* v___x_2244_; 
lean_inc_ref(v_f_2231_);
v___x_2244_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go(v_pu_2230_, v_f_2231_, v___y_2243_, v___y_2235_, v___y_2236_, v___y_2237_, v___y_2238_);
if (lean_ptr_tag(v___x_2244_) == 0)
{
lean_object* v_a_2245_; lean_object* v___x_2247_; uint8_t v_isShared_2248_; uint8_t v_isSharedCheck_2257_; 
v_a_2245_ = lean_ctor_get(v___x_2244_, 0);
v_isSharedCheck_2257_ = !lean_is_exclusive(v___x_2244_);
if (v_isSharedCheck_2257_ == 0)
{
v___x_2247_ = v___x_2244_;
v_isShared_2248_ = v_isSharedCheck_2257_;
goto v_resetjp_2246_;
}
else
{
lean_inc(v_a_2245_);
lean_dec(v___x_2244_);
v___x_2247_ = lean_box(0);
v_isShared_2248_ = v_isSharedCheck_2257_;
goto v_resetjp_2246_;
}
v_resetjp_2246_:
{
uint8_t v___x_2249_; 
v___x_2249_ = lean_unbox(v_a_2245_);
lean_dec(v_a_2245_);
if (v___x_2249_ == 0)
{
size_t v___x_2250_; size_t v___x_2251_; 
lean_del_object(v___x_2247_);
v___x_2250_ = ((size_t)1ULL);
v___x_2251_ = lean_usize_add(v_i_2233_, v___x_2250_);
v_i_2233_ = v___x_2251_;
goto _start;
}
else
{
lean_object* v___x_2253_; lean_object* v___x_2255_; 
lean_dec_ref(v_f_2231_);
v___x_2253_ = lean_box(v___x_2241_);
if (v_isShared_2248_ == 0)
{
lean_ctor_set(v___x_2247_, 0, v___x_2253_);
v___x_2255_ = v___x_2247_;
goto v_reusejp_2254_;
}
else
{
lean_object* v_reuseFailAlloc_2256_; 
v_reuseFailAlloc_2256_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2256_, 0, v___x_2253_);
v___x_2255_ = v_reuseFailAlloc_2256_;
goto v_reusejp_2254_;
}
v_reusejp_2254_:
{
return v___x_2255_;
}
}
}
}
else
{
lean_dec_ref(v_f_2231_);
return v___x_2244_;
}
}
}
else
{
uint8_t v___x_2262_; lean_object* v___x_2263_; lean_object* v___x_2264_; 
lean_dec_ref(v_f_2231_);
v___x_2262_ = 0;
v___x_2263_ = lean_box(v___x_2262_);
v___x_2264_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2264_, 0, v___x_2263_);
return v___x_2264_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go_spec__0___boxed(lean_object* v_pu_2265_, lean_object* v_f_2266_, lean_object* v_as_2267_, lean_object* v_i_2268_, lean_object* v_stop_2269_, lean_object* v___y_2270_, lean_object* v___y_2271_, lean_object* v___y_2272_, lean_object* v___y_2273_, lean_object* v___y_2274_){
_start:
{
uint8_t v_pu_boxed_2275_; size_t v_i_boxed_2276_; size_t v_stop_boxed_2277_; lean_object* v_res_2278_; 
v_pu_boxed_2275_ = lean_unbox(v_pu_2265_);
v_i_boxed_2276_ = lean_unbox_usize(v_i_2268_);
lean_dec(v_i_2268_);
v_stop_boxed_2277_ = lean_unbox_usize(v_stop_2269_);
lean_dec(v_stop_2269_);
v_res_2278_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go_spec__0(v_pu_boxed_2275_, v_f_2266_, v_as_2267_, v_i_boxed_2276_, v_stop_boxed_2277_, v___y_2270_, v___y_2271_, v___y_2272_, v___y_2273_);
lean_dec(v___y_2273_);
lean_dec_ref(v___y_2272_);
lean_dec(v___y_2271_);
lean_dec_ref(v___y_2270_);
lean_dec_ref(v_as_2267_);
return v_res_2278_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go___boxed(lean_object* v_pu_2279_, lean_object* v_f_2280_, lean_object* v_a_2281_, lean_object* v_a_2282_, lean_object* v_a_2283_, lean_object* v_a_2284_, lean_object* v_a_2285_, lean_object* v_a_2286_){
_start:
{
uint8_t v_pu_boxed_2287_; lean_object* v_res_2288_; 
v_pu_boxed_2287_ = lean_unbox(v_pu_2279_);
v_res_2288_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go(v_pu_boxed_2287_, v_f_2280_, v_a_2281_, v_a_2282_, v_a_2283_, v_a_2284_, v_a_2285_);
lean_dec(v_a_2285_);
lean_dec_ref(v_a_2284_);
lean_dec(v_a_2283_);
lean_dec_ref(v_a_2282_);
return v_res_2288_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByCases_spec__0(uint8_t v_pu_2289_, lean_object* v_f_2290_, lean_object* v_as_2291_, size_t v_i_2292_, size_t v_stop_2293_, lean_object* v_b_2294_, lean_object* v___y_2295_, lean_object* v___y_2296_, lean_object* v___y_2297_, lean_object* v___y_2298_){
_start:
{
lean_object* v_a_2301_; uint8_t v___x_2305_; 
v___x_2305_ = lean_usize_dec_eq(v_i_2292_, v_stop_2293_);
if (v___x_2305_ == 0)
{
lean_object* v___x_2306_; lean_object* v_value_2307_; lean_object* v___x_2308_; lean_object* v___x_2309_; lean_object* v___x_2310_; 
v___x_2306_ = lean_array_uget_borrowed(v_as_2291_, v_i_2292_);
v_value_2307_ = lean_ctor_get(v___x_2306_, 1);
v___x_2308_ = lean_box(v_pu_2289_);
lean_inc_ref(v_f_2290_);
v___x_2309_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go___boxed), 8, 2);
lean_closure_set(v___x_2309_, 0, v___x_2308_);
lean_closure_set(v___x_2309_, 1, v_f_2290_);
lean_inc_ref(v_value_2307_);
v___x_2310_ = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_value_2307_, v___x_2309_, v___y_2295_, v___y_2296_, v___y_2297_, v___y_2298_);
if (lean_ptr_tag(v___x_2310_) == 0)
{
lean_object* v_a_2311_; uint8_t v___x_2312_; 
v_a_2311_ = lean_ctor_get(v___x_2310_, 0);
lean_inc(v_a_2311_);
lean_dec_ref_known(v___x_2310_, 1);
v___x_2312_ = lean_unbox(v_a_2311_);
lean_dec(v_a_2311_);
if (v___x_2312_ == 0)
{
v_a_2301_ = v_b_2294_;
goto v___jp_2300_;
}
else
{
lean_object* v___x_2313_; 
lean_inc(v___x_2306_);
v___x_2313_ = lean_array_push(v_b_2294_, v___x_2306_);
v_a_2301_ = v___x_2313_;
goto v___jp_2300_;
}
}
else
{
lean_object* v_a_2314_; lean_object* v___x_2316_; uint8_t v_isShared_2317_; uint8_t v_isSharedCheck_2321_; 
lean_dec_ref(v_b_2294_);
lean_dec_ref(v_f_2290_);
v_a_2314_ = lean_ctor_get(v___x_2310_, 0);
v_isSharedCheck_2321_ = !lean_is_exclusive(v___x_2310_);
if (v_isSharedCheck_2321_ == 0)
{
v___x_2316_ = v___x_2310_;
v_isShared_2317_ = v_isSharedCheck_2321_;
goto v_resetjp_2315_;
}
else
{
lean_inc(v_a_2314_);
lean_dec(v___x_2310_);
v___x_2316_ = lean_box(0);
v_isShared_2317_ = v_isSharedCheck_2321_;
goto v_resetjp_2315_;
}
v_resetjp_2315_:
{
lean_object* v___x_2319_; 
if (v_isShared_2317_ == 0)
{
v___x_2319_ = v___x_2316_;
goto v_reusejp_2318_;
}
else
{
lean_object* v_reuseFailAlloc_2320_; 
v_reuseFailAlloc_2320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2320_, 0, v_a_2314_);
v___x_2319_ = v_reuseFailAlloc_2320_;
goto v_reusejp_2318_;
}
v_reusejp_2318_:
{
return v___x_2319_;
}
}
}
}
else
{
lean_object* v___x_2322_; 
lean_dec_ref(v_f_2290_);
v___x_2322_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2322_, 0, v_b_2294_);
return v___x_2322_;
}
v___jp_2300_:
{
size_t v___x_2302_; size_t v___x_2303_; 
v___x_2302_ = ((size_t)1ULL);
v___x_2303_ = lean_usize_add(v_i_2292_, v___x_2302_);
v_i_2292_ = v___x_2303_;
v_b_2294_ = v_a_2301_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByCases_spec__0___boxed(lean_object* v_pu_2323_, lean_object* v_f_2324_, lean_object* v_as_2325_, lean_object* v_i_2326_, lean_object* v_stop_2327_, lean_object* v_b_2328_, lean_object* v___y_2329_, lean_object* v___y_2330_, lean_object* v___y_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_){
_start:
{
uint8_t v_pu_boxed_2334_; size_t v_i_boxed_2335_; size_t v_stop_boxed_2336_; lean_object* v_res_2337_; 
v_pu_boxed_2334_ = lean_unbox(v_pu_2323_);
v_i_boxed_2335_ = lean_unbox_usize(v_i_2326_);
lean_dec(v_i_2326_);
v_stop_boxed_2336_ = lean_unbox_usize(v_stop_2327_);
lean_dec(v_stop_2327_);
v_res_2337_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByCases_spec__0(v_pu_boxed_2334_, v_f_2324_, v_as_2325_, v_i_boxed_2335_, v_stop_boxed_2336_, v_b_2328_, v___y_2329_, v___y_2330_, v___y_2331_, v___y_2332_);
lean_dec(v___y_2332_);
lean_dec_ref(v___y_2331_);
lean_dec(v___y_2330_);
lean_dec_ref(v___y_2329_);
lean_dec_ref(v_as_2325_);
return v_res_2337_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByCases(uint8_t v_pu_2338_, lean_object* v_f_2339_, lean_object* v_a_2340_, lean_object* v_a_2341_, lean_object* v_a_2342_, lean_object* v_a_2343_, lean_object* v_a_2344_){
_start:
{
lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; uint8_t v___x_2349_; 
v___x_2346_ = lean_unsigned_to_nat(0u);
v___x_2347_ = lean_array_get_size(v_a_2340_);
v___x_2348_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0));
v___x_2349_ = lean_nat_dec_lt(v___x_2346_, v___x_2347_);
if (v___x_2349_ == 0)
{
lean_object* v___x_2350_; 
lean_dec_ref(v_f_2339_);
v___x_2350_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2350_, 0, v___x_2348_);
return v___x_2350_;
}
else
{
size_t v___x_2351_; size_t v___x_2352_; lean_object* v___x_2353_; 
v___x_2351_ = ((size_t)0ULL);
v___x_2352_ = lean_usize_of_nat(v___x_2347_);
v___x_2353_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByCases_spec__0(v_pu_2338_, v_f_2339_, v_a_2340_, v___x_2351_, v___x_2352_, v___x_2348_, v_a_2341_, v_a_2342_, v_a_2343_, v_a_2344_);
return v___x_2353_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByCases___boxed(lean_object* v_pu_2354_, lean_object* v_f_2355_, lean_object* v_a_2356_, lean_object* v_a_2357_, lean_object* v_a_2358_, lean_object* v_a_2359_, lean_object* v_a_2360_, lean_object* v_a_2361_){
_start:
{
uint8_t v_pu_boxed_2362_; lean_object* v_res_2363_; 
v_pu_boxed_2362_ = lean_unbox(v_pu_2354_);
v_res_2363_ = l_Lean_Compiler_LCNF_Probe_filterByCases(v_pu_boxed_2362_, v_f_2355_, v_a_2356_, v_a_2357_, v_a_2358_, v_a_2359_, v_a_2360_);
lean_dec(v_a_2360_);
lean_dec_ref(v_a_2359_);
lean_dec(v_a_2358_);
lean_dec_ref(v_a_2357_);
lean_dec_ref(v_a_2356_);
return v_res_2363_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go(uint8_t v_pu_2364_, lean_object* v_f_2365_, lean_object* v_a_2366_, lean_object* v_a_2367_, lean_object* v_a_2368_, lean_object* v_a_2369_, lean_object* v_a_2370_){
_start:
{
switch(lean_ptr_tag(v_a_2366_))
{
case 0:
{
lean_object* v_k_2372_; 
v_k_2372_ = lean_ctor_get(v_a_2366_, 1);
lean_inc_ref(v_k_2372_);
lean_dec_ref_known(v_a_2366_, 2);
v_a_2366_ = v_k_2372_;
goto _start;
}
case 1:
{
lean_object* v_decl_2374_; lean_object* v_k_2375_; lean_object* v_value_2376_; lean_object* v___x_2377_; 
v_decl_2374_ = lean_ctor_get(v_a_2366_, 0);
lean_inc_ref(v_decl_2374_);
v_k_2375_ = lean_ctor_get(v_a_2366_, 1);
lean_inc_ref(v_k_2375_);
lean_dec_ref_known(v_a_2366_, 2);
v_value_2376_ = lean_ctor_get(v_decl_2374_, 4);
lean_inc_ref(v_value_2376_);
lean_dec_ref(v_decl_2374_);
lean_inc_ref(v_f_2365_);
v___x_2377_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go(v_pu_2364_, v_f_2365_, v_value_2376_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
if (lean_ptr_tag(v___x_2377_) == 0)
{
lean_object* v_a_2378_; uint8_t v___x_2379_; 
v_a_2378_ = lean_ctor_get(v___x_2377_, 0);
v___x_2379_ = lean_unbox(v_a_2378_);
if (v___x_2379_ == 0)
{
lean_dec_ref_known(v___x_2377_, 1);
v_a_2366_ = v_k_2375_;
goto _start;
}
else
{
lean_dec_ref(v_k_2375_);
lean_dec_ref(v_f_2365_);
return v___x_2377_;
}
}
else
{
lean_dec_ref(v_k_2375_);
lean_dec_ref(v_f_2365_);
return v___x_2377_;
}
}
case 2:
{
lean_object* v_decl_2381_; lean_object* v_k_2382_; lean_object* v_value_2383_; lean_object* v___x_2384_; 
v_decl_2381_ = lean_ctor_get(v_a_2366_, 0);
lean_inc_ref(v_decl_2381_);
v_k_2382_ = lean_ctor_get(v_a_2366_, 1);
lean_inc_ref(v_k_2382_);
lean_dec_ref_known(v_a_2366_, 2);
v_value_2383_ = lean_ctor_get(v_decl_2381_, 4);
lean_inc_ref(v_value_2383_);
lean_dec_ref(v_decl_2381_);
lean_inc_ref(v_f_2365_);
v___x_2384_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go(v_pu_2364_, v_f_2365_, v_value_2383_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
if (lean_ptr_tag(v___x_2384_) == 0)
{
lean_object* v_a_2385_; uint8_t v___x_2386_; 
v_a_2385_ = lean_ctor_get(v___x_2384_, 0);
v___x_2386_ = lean_unbox(v_a_2385_);
if (v___x_2386_ == 0)
{
lean_dec_ref_known(v___x_2384_, 1);
v_a_2366_ = v_k_2382_;
goto _start;
}
else
{
lean_dec_ref(v_k_2382_);
lean_dec_ref(v_f_2365_);
return v___x_2384_;
}
}
else
{
lean_dec_ref(v_k_2382_);
lean_dec_ref(v_f_2365_);
return v___x_2384_;
}
}
case 3:
{
lean_object* v_fvarId_2388_; lean_object* v_args_2389_; lean_object* v___x_2390_; 
v_fvarId_2388_ = lean_ctor_get(v_a_2366_, 0);
lean_inc(v_fvarId_2388_);
v_args_2389_ = lean_ctor_get(v_a_2366_, 1);
lean_inc_ref(v_args_2389_);
lean_dec_ref_known(v_a_2366_, 2);
lean_inc(v_a_2370_);
lean_inc_ref(v_a_2369_);
lean_inc(v_a_2368_);
lean_inc_ref(v_a_2367_);
v___x_2390_ = lean_apply_7(v_f_2365_, v_fvarId_2388_, v_args_2389_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_, lean_box(0));
return v___x_2390_;
}
case 4:
{
lean_object* v_cases_2391_; lean_object* v___x_2393_; uint8_t v_isShared_2394_; uint8_t v_isSharedCheck_2410_; 
v_cases_2391_ = lean_ctor_get(v_a_2366_, 0);
v_isSharedCheck_2410_ = !lean_is_exclusive(v_a_2366_);
if (v_isSharedCheck_2410_ == 0)
{
v___x_2393_ = v_a_2366_;
v_isShared_2394_ = v_isSharedCheck_2410_;
goto v_resetjp_2392_;
}
else
{
lean_inc(v_cases_2391_);
lean_dec(v_a_2366_);
v___x_2393_ = lean_box(0);
v_isShared_2394_ = v_isSharedCheck_2410_;
goto v_resetjp_2392_;
}
v_resetjp_2392_:
{
lean_object* v_alts_2395_; lean_object* v___x_2396_; lean_object* v___x_2397_; uint8_t v___x_2398_; 
v_alts_2395_ = lean_ctor_get(v_cases_2391_, 3);
lean_inc_ref(v_alts_2395_);
lean_dec_ref(v_cases_2391_);
v___x_2396_ = lean_unsigned_to_nat(0u);
v___x_2397_ = lean_array_get_size(v_alts_2395_);
v___x_2398_ = lean_nat_dec_lt(v___x_2396_, v___x_2397_);
if (v___x_2398_ == 0)
{
lean_object* v___x_2399_; lean_object* v___x_2401_; 
lean_dec_ref(v_alts_2395_);
lean_dec_ref(v_f_2365_);
v___x_2399_ = lean_box(v___x_2398_);
if (v_isShared_2394_ == 0)
{
lean_ctor_set_tag(v___x_2393_, 0);
lean_ctor_set(v___x_2393_, 0, v___x_2399_);
v___x_2401_ = v___x_2393_;
goto v_reusejp_2400_;
}
else
{
lean_object* v_reuseFailAlloc_2402_; 
v_reuseFailAlloc_2402_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2402_, 0, v___x_2399_);
v___x_2401_ = v_reuseFailAlloc_2402_;
goto v_reusejp_2400_;
}
v_reusejp_2400_:
{
return v___x_2401_;
}
}
else
{
if (v___x_2398_ == 0)
{
lean_object* v___x_2403_; lean_object* v___x_2405_; 
lean_dec_ref(v_alts_2395_);
lean_dec_ref(v_f_2365_);
v___x_2403_ = lean_box(v___x_2398_);
if (v_isShared_2394_ == 0)
{
lean_ctor_set_tag(v___x_2393_, 0);
lean_ctor_set(v___x_2393_, 0, v___x_2403_);
v___x_2405_ = v___x_2393_;
goto v_reusejp_2404_;
}
else
{
lean_object* v_reuseFailAlloc_2406_; 
v_reuseFailAlloc_2406_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2406_, 0, v___x_2403_);
v___x_2405_ = v_reuseFailAlloc_2406_;
goto v_reusejp_2404_;
}
v_reusejp_2404_:
{
return v___x_2405_;
}
}
else
{
size_t v___x_2407_; size_t v___x_2408_; lean_object* v___x_2409_; 
lean_del_object(v___x_2393_);
v___x_2407_ = ((size_t)0ULL);
v___x_2408_ = lean_usize_of_nat(v___x_2397_);
v___x_2409_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go_spec__0(v_pu_2364_, v_f_2365_, v_alts_2395_, v___x_2407_, v___x_2408_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_);
lean_dec_ref(v_alts_2395_);
return v___x_2409_;
}
}
}
}
case 7:
{
lean_object* v_k_2411_; 
v_k_2411_ = lean_ctor_get(v_a_2366_, 3);
lean_inc_ref(v_k_2411_);
lean_dec_ref_known(v_a_2366_, 4);
v_a_2366_ = v_k_2411_;
goto _start;
}
case 8:
{
lean_object* v_k_2413_; 
v_k_2413_ = lean_ctor_get(v_a_2366_, 3);
lean_inc_ref(v_k_2413_);
lean_dec_ref_known(v_a_2366_, 4);
v_a_2366_ = v_k_2413_;
goto _start;
}
case 9:
{
lean_object* v_k_2415_; 
v_k_2415_ = lean_ctor_get(v_a_2366_, 5);
lean_inc_ref(v_k_2415_);
lean_dec_ref_known(v_a_2366_, 6);
v_a_2366_ = v_k_2415_;
goto _start;
}
case 10:
{
lean_object* v_k_2417_; 
v_k_2417_ = lean_ctor_get(v_a_2366_, 2);
lean_inc_ref(v_k_2417_);
lean_dec_ref_known(v_a_2366_, 3);
v_a_2366_ = v_k_2417_;
goto _start;
}
case 11:
{
lean_object* v_k_2419_; 
v_k_2419_ = lean_ctor_get(v_a_2366_, 2);
lean_inc_ref(v_k_2419_);
lean_dec_ref_known(v_a_2366_, 3);
v_a_2366_ = v_k_2419_;
goto _start;
}
case 12:
{
lean_object* v_k_2421_; 
v_k_2421_ = lean_ctor_get(v_a_2366_, 3);
lean_inc_ref(v_k_2421_);
lean_dec_ref_known(v_a_2366_, 4);
v_a_2366_ = v_k_2421_;
goto _start;
}
case 13:
{
lean_object* v_k_2423_; 
v_k_2423_ = lean_ctor_get(v_a_2366_, 1);
lean_inc_ref(v_k_2423_);
lean_dec_ref_known(v_a_2366_, 2);
v_a_2366_ = v_k_2423_;
goto _start;
}
default: 
{
uint8_t v___x_2425_; lean_object* v___x_2426_; lean_object* v___x_2427_; 
lean_dec_ref(v_a_2366_);
lean_dec_ref(v_f_2365_);
v___x_2425_ = 0;
v___x_2426_ = lean_box(v___x_2425_);
v___x_2427_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2427_, 0, v___x_2426_);
return v___x_2427_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go_spec__0(uint8_t v_pu_2428_, lean_object* v_f_2429_, lean_object* v_as_2430_, size_t v_i_2431_, size_t v_stop_2432_, lean_object* v___y_2433_, lean_object* v___y_2434_, lean_object* v___y_2435_, lean_object* v___y_2436_){
_start:
{
uint8_t v___x_2438_; 
v___x_2438_ = lean_usize_dec_eq(v_i_2431_, v_stop_2432_);
if (v___x_2438_ == 0)
{
uint8_t v___x_2439_; lean_object* v___y_2441_; lean_object* v___x_2456_; 
v___x_2439_ = 1;
v___x_2456_ = lean_array_uget_borrowed(v_as_2430_, v_i_2431_);
switch(lean_obj_tag(v___x_2456_))
{
case 0:
{
lean_object* v_code_2457_; 
v_code_2457_ = lean_ctor_get(v___x_2456_, 2);
lean_inc_ref(v_code_2457_);
v___y_2441_ = v_code_2457_;
goto v___jp_2440_;
}
case 1:
{
lean_object* v_code_2458_; 
v_code_2458_ = lean_ctor_get(v___x_2456_, 1);
lean_inc_ref(v_code_2458_);
v___y_2441_ = v_code_2458_;
goto v___jp_2440_;
}
case 2:
{
lean_object* v_code_2459_; 
v_code_2459_ = lean_ctor_get(v___x_2456_, 0);
lean_inc_ref(v_code_2459_);
v___y_2441_ = v_code_2459_;
goto v___jp_2440_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2440_:
{
lean_object* v___x_2442_; 
lean_inc_ref(v_f_2429_);
v___x_2442_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go(v_pu_2428_, v_f_2429_, v___y_2441_, v___y_2433_, v___y_2434_, v___y_2435_, v___y_2436_);
if (lean_ptr_tag(v___x_2442_) == 0)
{
lean_object* v_a_2443_; lean_object* v___x_2445_; uint8_t v_isShared_2446_; uint8_t v_isSharedCheck_2455_; 
v_a_2443_ = lean_ctor_get(v___x_2442_, 0);
v_isSharedCheck_2455_ = !lean_is_exclusive(v___x_2442_);
if (v_isSharedCheck_2455_ == 0)
{
v___x_2445_ = v___x_2442_;
v_isShared_2446_ = v_isSharedCheck_2455_;
goto v_resetjp_2444_;
}
else
{
lean_inc(v_a_2443_);
lean_dec(v___x_2442_);
v___x_2445_ = lean_box(0);
v_isShared_2446_ = v_isSharedCheck_2455_;
goto v_resetjp_2444_;
}
v_resetjp_2444_:
{
uint8_t v___x_2447_; 
v___x_2447_ = lean_unbox(v_a_2443_);
lean_dec(v_a_2443_);
if (v___x_2447_ == 0)
{
size_t v___x_2448_; size_t v___x_2449_; 
lean_del_object(v___x_2445_);
v___x_2448_ = ((size_t)1ULL);
v___x_2449_ = lean_usize_add(v_i_2431_, v___x_2448_);
v_i_2431_ = v___x_2449_;
goto _start;
}
else
{
lean_object* v___x_2451_; lean_object* v___x_2453_; 
lean_dec_ref(v_f_2429_);
v___x_2451_ = lean_box(v___x_2439_);
if (v_isShared_2446_ == 0)
{
lean_ctor_set(v___x_2445_, 0, v___x_2451_);
v___x_2453_ = v___x_2445_;
goto v_reusejp_2452_;
}
else
{
lean_object* v_reuseFailAlloc_2454_; 
v_reuseFailAlloc_2454_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2454_, 0, v___x_2451_);
v___x_2453_ = v_reuseFailAlloc_2454_;
goto v_reusejp_2452_;
}
v_reusejp_2452_:
{
return v___x_2453_;
}
}
}
}
else
{
lean_dec_ref(v_f_2429_);
return v___x_2442_;
}
}
}
else
{
uint8_t v___x_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; 
lean_dec_ref(v_f_2429_);
v___x_2460_ = 0;
v___x_2461_ = lean_box(v___x_2460_);
v___x_2462_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2462_, 0, v___x_2461_);
return v___x_2462_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go_spec__0___boxed(lean_object* v_pu_2463_, lean_object* v_f_2464_, lean_object* v_as_2465_, lean_object* v_i_2466_, lean_object* v_stop_2467_, lean_object* v___y_2468_, lean_object* v___y_2469_, lean_object* v___y_2470_, lean_object* v___y_2471_, lean_object* v___y_2472_){
_start:
{
uint8_t v_pu_boxed_2473_; size_t v_i_boxed_2474_; size_t v_stop_boxed_2475_; lean_object* v_res_2476_; 
v_pu_boxed_2473_ = lean_unbox(v_pu_2463_);
v_i_boxed_2474_ = lean_unbox_usize(v_i_2466_);
lean_dec(v_i_2466_);
v_stop_boxed_2475_ = lean_unbox_usize(v_stop_2467_);
lean_dec(v_stop_2467_);
v_res_2476_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go_spec__0(v_pu_boxed_2473_, v_f_2464_, v_as_2465_, v_i_boxed_2474_, v_stop_boxed_2475_, v___y_2468_, v___y_2469_, v___y_2470_, v___y_2471_);
lean_dec(v___y_2471_);
lean_dec_ref(v___y_2470_);
lean_dec(v___y_2469_);
lean_dec_ref(v___y_2468_);
lean_dec_ref(v_as_2465_);
return v_res_2476_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go___boxed(lean_object* v_pu_2477_, lean_object* v_f_2478_, lean_object* v_a_2479_, lean_object* v_a_2480_, lean_object* v_a_2481_, lean_object* v_a_2482_, lean_object* v_a_2483_, lean_object* v_a_2484_){
_start:
{
uint8_t v_pu_boxed_2485_; lean_object* v_res_2486_; 
v_pu_boxed_2485_ = lean_unbox(v_pu_2477_);
v_res_2486_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go(v_pu_boxed_2485_, v_f_2478_, v_a_2479_, v_a_2480_, v_a_2481_, v_a_2482_, v_a_2483_);
lean_dec(v_a_2483_);
lean_dec_ref(v_a_2482_);
lean_dec(v_a_2481_);
lean_dec_ref(v_a_2480_);
return v_res_2486_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJmp_spec__0(uint8_t v_pu_2487_, lean_object* v_f_2488_, lean_object* v_as_2489_, size_t v_i_2490_, size_t v_stop_2491_, lean_object* v_b_2492_, lean_object* v___y_2493_, lean_object* v___y_2494_, lean_object* v___y_2495_, lean_object* v___y_2496_){
_start:
{
lean_object* v_a_2499_; uint8_t v___x_2503_; 
v___x_2503_ = lean_usize_dec_eq(v_i_2490_, v_stop_2491_);
if (v___x_2503_ == 0)
{
lean_object* v___x_2504_; lean_object* v_value_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; 
v___x_2504_ = lean_array_uget_borrowed(v_as_2489_, v_i_2490_);
v_value_2505_ = lean_ctor_get(v___x_2504_, 1);
v___x_2506_ = lean_box(v_pu_2487_);
lean_inc_ref(v_f_2488_);
v___x_2507_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go___boxed), 8, 2);
lean_closure_set(v___x_2507_, 0, v___x_2506_);
lean_closure_set(v___x_2507_, 1, v_f_2488_);
lean_inc_ref(v_value_2505_);
v___x_2508_ = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_value_2505_, v___x_2507_, v___y_2493_, v___y_2494_, v___y_2495_, v___y_2496_);
if (lean_ptr_tag(v___x_2508_) == 0)
{
lean_object* v_a_2509_; uint8_t v___x_2510_; 
v_a_2509_ = lean_ctor_get(v___x_2508_, 0);
lean_inc(v_a_2509_);
lean_dec_ref_known(v___x_2508_, 1);
v___x_2510_ = lean_unbox(v_a_2509_);
lean_dec(v_a_2509_);
if (v___x_2510_ == 0)
{
v_a_2499_ = v_b_2492_;
goto v___jp_2498_;
}
else
{
lean_object* v___x_2511_; 
lean_inc(v___x_2504_);
v___x_2511_ = lean_array_push(v_b_2492_, v___x_2504_);
v_a_2499_ = v___x_2511_;
goto v___jp_2498_;
}
}
else
{
lean_object* v_a_2512_; lean_object* v___x_2514_; uint8_t v_isShared_2515_; uint8_t v_isSharedCheck_2519_; 
lean_dec_ref(v_b_2492_);
lean_dec_ref(v_f_2488_);
v_a_2512_ = lean_ctor_get(v___x_2508_, 0);
v_isSharedCheck_2519_ = !lean_is_exclusive(v___x_2508_);
if (v_isSharedCheck_2519_ == 0)
{
v___x_2514_ = v___x_2508_;
v_isShared_2515_ = v_isSharedCheck_2519_;
goto v_resetjp_2513_;
}
else
{
lean_inc(v_a_2512_);
lean_dec(v___x_2508_);
v___x_2514_ = lean_box(0);
v_isShared_2515_ = v_isSharedCheck_2519_;
goto v_resetjp_2513_;
}
v_resetjp_2513_:
{
lean_object* v___x_2517_; 
if (v_isShared_2515_ == 0)
{
v___x_2517_ = v___x_2514_;
goto v_reusejp_2516_;
}
else
{
lean_object* v_reuseFailAlloc_2518_; 
v_reuseFailAlloc_2518_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2518_, 0, v_a_2512_);
v___x_2517_ = v_reuseFailAlloc_2518_;
goto v_reusejp_2516_;
}
v_reusejp_2516_:
{
return v___x_2517_;
}
}
}
}
else
{
lean_object* v___x_2520_; 
lean_dec_ref(v_f_2488_);
v___x_2520_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2520_, 0, v_b_2492_);
return v___x_2520_;
}
v___jp_2498_:
{
size_t v___x_2500_; size_t v___x_2501_; 
v___x_2500_ = ((size_t)1ULL);
v___x_2501_ = lean_usize_add(v_i_2490_, v___x_2500_);
v_i_2490_ = v___x_2501_;
v_b_2492_ = v_a_2499_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJmp_spec__0___boxed(lean_object* v_pu_2521_, lean_object* v_f_2522_, lean_object* v_as_2523_, lean_object* v_i_2524_, lean_object* v_stop_2525_, lean_object* v_b_2526_, lean_object* v___y_2527_, lean_object* v___y_2528_, lean_object* v___y_2529_, lean_object* v___y_2530_, lean_object* v___y_2531_){
_start:
{
uint8_t v_pu_boxed_2532_; size_t v_i_boxed_2533_; size_t v_stop_boxed_2534_; lean_object* v_res_2535_; 
v_pu_boxed_2532_ = lean_unbox(v_pu_2521_);
v_i_boxed_2533_ = lean_unbox_usize(v_i_2524_);
lean_dec(v_i_2524_);
v_stop_boxed_2534_ = lean_unbox_usize(v_stop_2525_);
lean_dec(v_stop_2525_);
v_res_2535_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJmp_spec__0(v_pu_boxed_2532_, v_f_2522_, v_as_2523_, v_i_boxed_2533_, v_stop_boxed_2534_, v_b_2526_, v___y_2527_, v___y_2528_, v___y_2529_, v___y_2530_);
lean_dec(v___y_2530_);
lean_dec_ref(v___y_2529_);
lean_dec(v___y_2528_);
lean_dec_ref(v___y_2527_);
lean_dec_ref(v_as_2523_);
return v_res_2535_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByJmp(uint8_t v_pu_2536_, lean_object* v_f_2537_, lean_object* v_a_2538_, lean_object* v_a_2539_, lean_object* v_a_2540_, lean_object* v_a_2541_, lean_object* v_a_2542_){
_start:
{
lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; uint8_t v___x_2547_; 
v___x_2544_ = lean_unsigned_to_nat(0u);
v___x_2545_ = lean_array_get_size(v_a_2538_);
v___x_2546_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0));
v___x_2547_ = lean_nat_dec_lt(v___x_2544_, v___x_2545_);
if (v___x_2547_ == 0)
{
lean_object* v___x_2548_; 
lean_dec_ref(v_f_2537_);
v___x_2548_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2548_, 0, v___x_2546_);
return v___x_2548_;
}
else
{
size_t v___x_2549_; size_t v___x_2550_; lean_object* v___x_2551_; 
v___x_2549_ = ((size_t)0ULL);
v___x_2550_ = lean_usize_of_nat(v___x_2545_);
v___x_2551_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJmp_spec__0(v_pu_2536_, v_f_2537_, v_a_2538_, v___x_2549_, v___x_2550_, v___x_2546_, v_a_2539_, v_a_2540_, v_a_2541_, v_a_2542_);
return v___x_2551_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByJmp___boxed(lean_object* v_pu_2552_, lean_object* v_f_2553_, lean_object* v_a_2554_, lean_object* v_a_2555_, lean_object* v_a_2556_, lean_object* v_a_2557_, lean_object* v_a_2558_, lean_object* v_a_2559_){
_start:
{
uint8_t v_pu_boxed_2560_; lean_object* v_res_2561_; 
v_pu_boxed_2560_ = lean_unbox(v_pu_2552_);
v_res_2561_ = l_Lean_Compiler_LCNF_Probe_filterByJmp(v_pu_boxed_2560_, v_f_2553_, v_a_2554_, v_a_2555_, v_a_2556_, v_a_2557_, v_a_2558_);
lean_dec(v_a_2558_);
lean_dec_ref(v_a_2557_);
lean_dec(v_a_2556_);
lean_dec_ref(v_a_2555_);
lean_dec_ref(v_a_2554_);
return v_res_2561_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go(uint8_t v_pu_2562_, lean_object* v_f_2563_, lean_object* v_a_2564_, lean_object* v_a_2565_, lean_object* v_a_2566_, lean_object* v_a_2567_, lean_object* v_a_2568_){
_start:
{
switch(lean_ptr_tag(v_a_2564_))
{
case 0:
{
lean_object* v_k_2570_; 
v_k_2570_ = lean_ctor_get(v_a_2564_, 1);
lean_inc_ref(v_k_2570_);
lean_dec_ref_known(v_a_2564_, 2);
v_a_2564_ = v_k_2570_;
goto _start;
}
case 1:
{
lean_object* v_decl_2572_; lean_object* v_k_2573_; lean_object* v_value_2574_; lean_object* v___x_2575_; 
v_decl_2572_ = lean_ctor_get(v_a_2564_, 0);
lean_inc_ref(v_decl_2572_);
v_k_2573_ = lean_ctor_get(v_a_2564_, 1);
lean_inc_ref(v_k_2573_);
lean_dec_ref_known(v_a_2564_, 2);
v_value_2574_ = lean_ctor_get(v_decl_2572_, 4);
lean_inc_ref(v_value_2574_);
lean_dec_ref(v_decl_2572_);
lean_inc_ref(v_f_2563_);
v___x_2575_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go(v_pu_2562_, v_f_2563_, v_value_2574_, v_a_2565_, v_a_2566_, v_a_2567_, v_a_2568_);
if (lean_ptr_tag(v___x_2575_) == 0)
{
lean_object* v_a_2576_; uint8_t v___x_2577_; 
v_a_2576_ = lean_ctor_get(v___x_2575_, 0);
v___x_2577_ = lean_unbox(v_a_2576_);
if (v___x_2577_ == 0)
{
lean_dec_ref_known(v___x_2575_, 1);
v_a_2564_ = v_k_2573_;
goto _start;
}
else
{
lean_dec_ref(v_k_2573_);
lean_dec_ref(v_f_2563_);
return v___x_2575_;
}
}
else
{
lean_dec_ref(v_k_2573_);
lean_dec_ref(v_f_2563_);
return v___x_2575_;
}
}
case 2:
{
lean_object* v_decl_2579_; lean_object* v_k_2580_; lean_object* v_value_2581_; lean_object* v___x_2582_; 
v_decl_2579_ = lean_ctor_get(v_a_2564_, 0);
lean_inc_ref(v_decl_2579_);
v_k_2580_ = lean_ctor_get(v_a_2564_, 1);
lean_inc_ref(v_k_2580_);
lean_dec_ref_known(v_a_2564_, 2);
v_value_2581_ = lean_ctor_get(v_decl_2579_, 4);
lean_inc_ref(v_value_2581_);
lean_dec_ref(v_decl_2579_);
lean_inc_ref(v_f_2563_);
v___x_2582_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go(v_pu_2562_, v_f_2563_, v_value_2581_, v_a_2565_, v_a_2566_, v_a_2567_, v_a_2568_);
if (lean_ptr_tag(v___x_2582_) == 0)
{
lean_object* v_a_2583_; uint8_t v___x_2584_; 
v_a_2583_ = lean_ctor_get(v___x_2582_, 0);
v___x_2584_ = lean_unbox(v_a_2583_);
if (v___x_2584_ == 0)
{
lean_dec_ref_known(v___x_2582_, 1);
v_a_2564_ = v_k_2580_;
goto _start;
}
else
{
lean_dec_ref(v_k_2580_);
lean_dec_ref(v_f_2563_);
return v___x_2582_;
}
}
else
{
lean_dec_ref(v_k_2580_);
lean_dec_ref(v_f_2563_);
return v___x_2582_;
}
}
case 4:
{
lean_object* v_cases_2586_; lean_object* v___x_2588_; uint8_t v_isShared_2589_; uint8_t v_isSharedCheck_2605_; 
v_cases_2586_ = lean_ctor_get(v_a_2564_, 0);
v_isSharedCheck_2605_ = !lean_is_exclusive(v_a_2564_);
if (v_isSharedCheck_2605_ == 0)
{
v___x_2588_ = v_a_2564_;
v_isShared_2589_ = v_isSharedCheck_2605_;
goto v_resetjp_2587_;
}
else
{
lean_inc(v_cases_2586_);
lean_dec(v_a_2564_);
v___x_2588_ = lean_box(0);
v_isShared_2589_ = v_isSharedCheck_2605_;
goto v_resetjp_2587_;
}
v_resetjp_2587_:
{
lean_object* v_alts_2590_; lean_object* v___x_2591_; lean_object* v___x_2592_; uint8_t v___x_2593_; 
v_alts_2590_ = lean_ctor_get(v_cases_2586_, 3);
lean_inc_ref(v_alts_2590_);
lean_dec_ref(v_cases_2586_);
v___x_2591_ = lean_unsigned_to_nat(0u);
v___x_2592_ = lean_array_get_size(v_alts_2590_);
v___x_2593_ = lean_nat_dec_lt(v___x_2591_, v___x_2592_);
if (v___x_2593_ == 0)
{
lean_object* v___x_2594_; lean_object* v___x_2596_; 
lean_dec_ref(v_alts_2590_);
lean_dec_ref(v_f_2563_);
v___x_2594_ = lean_box(v___x_2593_);
if (v_isShared_2589_ == 0)
{
lean_ctor_set_tag(v___x_2588_, 0);
lean_ctor_set(v___x_2588_, 0, v___x_2594_);
v___x_2596_ = v___x_2588_;
goto v_reusejp_2595_;
}
else
{
lean_object* v_reuseFailAlloc_2597_; 
v_reuseFailAlloc_2597_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2597_, 0, v___x_2594_);
v___x_2596_ = v_reuseFailAlloc_2597_;
goto v_reusejp_2595_;
}
v_reusejp_2595_:
{
return v___x_2596_;
}
}
else
{
if (v___x_2593_ == 0)
{
lean_object* v___x_2598_; lean_object* v___x_2600_; 
lean_dec_ref(v_alts_2590_);
lean_dec_ref(v_f_2563_);
v___x_2598_ = lean_box(v___x_2593_);
if (v_isShared_2589_ == 0)
{
lean_ctor_set_tag(v___x_2588_, 0);
lean_ctor_set(v___x_2588_, 0, v___x_2598_);
v___x_2600_ = v___x_2588_;
goto v_reusejp_2599_;
}
else
{
lean_object* v_reuseFailAlloc_2601_; 
v_reuseFailAlloc_2601_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2601_, 0, v___x_2598_);
v___x_2600_ = v_reuseFailAlloc_2601_;
goto v_reusejp_2599_;
}
v_reusejp_2599_:
{
return v___x_2600_;
}
}
else
{
size_t v___x_2602_; size_t v___x_2603_; lean_object* v___x_2604_; 
lean_del_object(v___x_2588_);
v___x_2602_ = ((size_t)0ULL);
v___x_2603_ = lean_usize_of_nat(v___x_2592_);
v___x_2604_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go_spec__0(v_pu_2562_, v_f_2563_, v_alts_2590_, v___x_2602_, v___x_2603_, v_a_2565_, v_a_2566_, v_a_2567_, v_a_2568_);
lean_dec_ref(v_alts_2590_);
return v___x_2604_;
}
}
}
}
case 5:
{
lean_object* v_fvarId_2606_; lean_object* v___x_2607_; 
v_fvarId_2606_ = lean_ctor_get(v_a_2564_, 0);
lean_inc(v_fvarId_2606_);
lean_dec_ref_known(v_a_2564_, 1);
lean_inc(v_a_2568_);
lean_inc_ref(v_a_2567_);
lean_inc(v_a_2566_);
lean_inc_ref(v_a_2565_);
v___x_2607_ = lean_apply_6(v_f_2563_, v_fvarId_2606_, v_a_2565_, v_a_2566_, v_a_2567_, v_a_2568_, lean_box(0));
return v___x_2607_;
}
case 7:
{
lean_object* v_k_2608_; 
v_k_2608_ = lean_ctor_get(v_a_2564_, 3);
lean_inc_ref(v_k_2608_);
lean_dec_ref_known(v_a_2564_, 4);
v_a_2564_ = v_k_2608_;
goto _start;
}
case 8:
{
lean_object* v_k_2610_; 
v_k_2610_ = lean_ctor_get(v_a_2564_, 3);
lean_inc_ref(v_k_2610_);
lean_dec_ref_known(v_a_2564_, 4);
v_a_2564_ = v_k_2610_;
goto _start;
}
case 9:
{
lean_object* v_k_2612_; 
v_k_2612_ = lean_ctor_get(v_a_2564_, 5);
lean_inc_ref(v_k_2612_);
lean_dec_ref_known(v_a_2564_, 6);
v_a_2564_ = v_k_2612_;
goto _start;
}
case 10:
{
lean_object* v_k_2614_; 
v_k_2614_ = lean_ctor_get(v_a_2564_, 2);
lean_inc_ref(v_k_2614_);
lean_dec_ref_known(v_a_2564_, 3);
v_a_2564_ = v_k_2614_;
goto _start;
}
case 11:
{
lean_object* v_k_2616_; 
v_k_2616_ = lean_ctor_get(v_a_2564_, 2);
lean_inc_ref(v_k_2616_);
lean_dec_ref_known(v_a_2564_, 3);
v_a_2564_ = v_k_2616_;
goto _start;
}
case 12:
{
lean_object* v_k_2618_; 
v_k_2618_ = lean_ctor_get(v_a_2564_, 3);
lean_inc_ref(v_k_2618_);
lean_dec_ref_known(v_a_2564_, 4);
v_a_2564_ = v_k_2618_;
goto _start;
}
case 13:
{
lean_object* v_k_2620_; 
v_k_2620_ = lean_ctor_get(v_a_2564_, 1);
lean_inc_ref(v_k_2620_);
lean_dec_ref_known(v_a_2564_, 2);
v_a_2564_ = v_k_2620_;
goto _start;
}
default: 
{
uint8_t v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; 
lean_dec_ref(v_a_2564_);
lean_dec_ref(v_f_2563_);
v___x_2622_ = 0;
v___x_2623_ = lean_box(v___x_2622_);
v___x_2624_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2624_, 0, v___x_2623_);
return v___x_2624_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go_spec__0(uint8_t v_pu_2625_, lean_object* v_f_2626_, lean_object* v_as_2627_, size_t v_i_2628_, size_t v_stop_2629_, lean_object* v___y_2630_, lean_object* v___y_2631_, lean_object* v___y_2632_, lean_object* v___y_2633_){
_start:
{
uint8_t v___x_2635_; 
v___x_2635_ = lean_usize_dec_eq(v_i_2628_, v_stop_2629_);
if (v___x_2635_ == 0)
{
uint8_t v___x_2636_; lean_object* v___y_2638_; lean_object* v___x_2653_; 
v___x_2636_ = 1;
v___x_2653_ = lean_array_uget_borrowed(v_as_2627_, v_i_2628_);
switch(lean_obj_tag(v___x_2653_))
{
case 0:
{
lean_object* v_code_2654_; 
v_code_2654_ = lean_ctor_get(v___x_2653_, 2);
lean_inc_ref(v_code_2654_);
v___y_2638_ = v_code_2654_;
goto v___jp_2637_;
}
case 1:
{
lean_object* v_code_2655_; 
v_code_2655_ = lean_ctor_get(v___x_2653_, 1);
lean_inc_ref(v_code_2655_);
v___y_2638_ = v_code_2655_;
goto v___jp_2637_;
}
case 2:
{
lean_object* v_code_2656_; 
v_code_2656_ = lean_ctor_get(v___x_2653_, 0);
lean_inc_ref(v_code_2656_);
v___y_2638_ = v_code_2656_;
goto v___jp_2637_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2637_:
{
lean_object* v___x_2639_; 
lean_inc_ref(v_f_2626_);
v___x_2639_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go(v_pu_2625_, v_f_2626_, v___y_2638_, v___y_2630_, v___y_2631_, v___y_2632_, v___y_2633_);
if (lean_ptr_tag(v___x_2639_) == 0)
{
lean_object* v_a_2640_; lean_object* v___x_2642_; uint8_t v_isShared_2643_; uint8_t v_isSharedCheck_2652_; 
v_a_2640_ = lean_ctor_get(v___x_2639_, 0);
v_isSharedCheck_2652_ = !lean_is_exclusive(v___x_2639_);
if (v_isSharedCheck_2652_ == 0)
{
v___x_2642_ = v___x_2639_;
v_isShared_2643_ = v_isSharedCheck_2652_;
goto v_resetjp_2641_;
}
else
{
lean_inc(v_a_2640_);
lean_dec(v___x_2639_);
v___x_2642_ = lean_box(0);
v_isShared_2643_ = v_isSharedCheck_2652_;
goto v_resetjp_2641_;
}
v_resetjp_2641_:
{
uint8_t v___x_2644_; 
v___x_2644_ = lean_unbox(v_a_2640_);
lean_dec(v_a_2640_);
if (v___x_2644_ == 0)
{
size_t v___x_2645_; size_t v___x_2646_; 
lean_del_object(v___x_2642_);
v___x_2645_ = ((size_t)1ULL);
v___x_2646_ = lean_usize_add(v_i_2628_, v___x_2645_);
v_i_2628_ = v___x_2646_;
goto _start;
}
else
{
lean_object* v___x_2648_; lean_object* v___x_2650_; 
lean_dec_ref(v_f_2626_);
v___x_2648_ = lean_box(v___x_2636_);
if (v_isShared_2643_ == 0)
{
lean_ctor_set(v___x_2642_, 0, v___x_2648_);
v___x_2650_ = v___x_2642_;
goto v_reusejp_2649_;
}
else
{
lean_object* v_reuseFailAlloc_2651_; 
v_reuseFailAlloc_2651_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2651_, 0, v___x_2648_);
v___x_2650_ = v_reuseFailAlloc_2651_;
goto v_reusejp_2649_;
}
v_reusejp_2649_:
{
return v___x_2650_;
}
}
}
}
else
{
lean_dec_ref(v_f_2626_);
return v___x_2639_;
}
}
}
else
{
uint8_t v___x_2657_; lean_object* v___x_2658_; lean_object* v___x_2659_; 
lean_dec_ref(v_f_2626_);
v___x_2657_ = 0;
v___x_2658_ = lean_box(v___x_2657_);
v___x_2659_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2659_, 0, v___x_2658_);
return v___x_2659_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go_spec__0___boxed(lean_object* v_pu_2660_, lean_object* v_f_2661_, lean_object* v_as_2662_, lean_object* v_i_2663_, lean_object* v_stop_2664_, lean_object* v___y_2665_, lean_object* v___y_2666_, lean_object* v___y_2667_, lean_object* v___y_2668_, lean_object* v___y_2669_){
_start:
{
uint8_t v_pu_boxed_2670_; size_t v_i_boxed_2671_; size_t v_stop_boxed_2672_; lean_object* v_res_2673_; 
v_pu_boxed_2670_ = lean_unbox(v_pu_2660_);
v_i_boxed_2671_ = lean_unbox_usize(v_i_2663_);
lean_dec(v_i_2663_);
v_stop_boxed_2672_ = lean_unbox_usize(v_stop_2664_);
lean_dec(v_stop_2664_);
v_res_2673_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go_spec__0(v_pu_boxed_2670_, v_f_2661_, v_as_2662_, v_i_boxed_2671_, v_stop_boxed_2672_, v___y_2665_, v___y_2666_, v___y_2667_, v___y_2668_);
lean_dec(v___y_2668_);
lean_dec_ref(v___y_2667_);
lean_dec(v___y_2666_);
lean_dec_ref(v___y_2665_);
lean_dec_ref(v_as_2662_);
return v_res_2673_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go___boxed(lean_object* v_pu_2674_, lean_object* v_f_2675_, lean_object* v_a_2676_, lean_object* v_a_2677_, lean_object* v_a_2678_, lean_object* v_a_2679_, lean_object* v_a_2680_, lean_object* v_a_2681_){
_start:
{
uint8_t v_pu_boxed_2682_; lean_object* v_res_2683_; 
v_pu_boxed_2682_ = lean_unbox(v_pu_2674_);
v_res_2683_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go(v_pu_boxed_2682_, v_f_2675_, v_a_2676_, v_a_2677_, v_a_2678_, v_a_2679_, v_a_2680_);
lean_dec(v_a_2680_);
lean_dec_ref(v_a_2679_);
lean_dec(v_a_2678_);
lean_dec_ref(v_a_2677_);
return v_res_2683_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByReturn_spec__0(uint8_t v_pu_2684_, lean_object* v_f_2685_, lean_object* v_as_2686_, size_t v_i_2687_, size_t v_stop_2688_, lean_object* v_b_2689_, lean_object* v___y_2690_, lean_object* v___y_2691_, lean_object* v___y_2692_, lean_object* v___y_2693_){
_start:
{
lean_object* v_a_2696_; uint8_t v___x_2700_; 
v___x_2700_ = lean_usize_dec_eq(v_i_2687_, v_stop_2688_);
if (v___x_2700_ == 0)
{
lean_object* v___x_2701_; lean_object* v_value_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; lean_object* v___x_2705_; 
v___x_2701_ = lean_array_uget_borrowed(v_as_2686_, v_i_2687_);
v_value_2702_ = lean_ctor_get(v___x_2701_, 1);
v___x_2703_ = lean_box(v_pu_2684_);
lean_inc_ref(v_f_2685_);
v___x_2704_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go___boxed), 8, 2);
lean_closure_set(v___x_2704_, 0, v___x_2703_);
lean_closure_set(v___x_2704_, 1, v_f_2685_);
lean_inc_ref(v_value_2702_);
v___x_2705_ = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_value_2702_, v___x_2704_, v___y_2690_, v___y_2691_, v___y_2692_, v___y_2693_);
if (lean_ptr_tag(v___x_2705_) == 0)
{
lean_object* v_a_2706_; uint8_t v___x_2707_; 
v_a_2706_ = lean_ctor_get(v___x_2705_, 0);
lean_inc(v_a_2706_);
lean_dec_ref_known(v___x_2705_, 1);
v___x_2707_ = lean_unbox(v_a_2706_);
lean_dec(v_a_2706_);
if (v___x_2707_ == 0)
{
v_a_2696_ = v_b_2689_;
goto v___jp_2695_;
}
else
{
lean_object* v___x_2708_; 
lean_inc(v___x_2701_);
v___x_2708_ = lean_array_push(v_b_2689_, v___x_2701_);
v_a_2696_ = v___x_2708_;
goto v___jp_2695_;
}
}
else
{
lean_object* v_a_2709_; lean_object* v___x_2711_; uint8_t v_isShared_2712_; uint8_t v_isSharedCheck_2716_; 
lean_dec_ref(v_b_2689_);
lean_dec_ref(v_f_2685_);
v_a_2709_ = lean_ctor_get(v___x_2705_, 0);
v_isSharedCheck_2716_ = !lean_is_exclusive(v___x_2705_);
if (v_isSharedCheck_2716_ == 0)
{
v___x_2711_ = v___x_2705_;
v_isShared_2712_ = v_isSharedCheck_2716_;
goto v_resetjp_2710_;
}
else
{
lean_inc(v_a_2709_);
lean_dec(v___x_2705_);
v___x_2711_ = lean_box(0);
v_isShared_2712_ = v_isSharedCheck_2716_;
goto v_resetjp_2710_;
}
v_resetjp_2710_:
{
lean_object* v___x_2714_; 
if (v_isShared_2712_ == 0)
{
v___x_2714_ = v___x_2711_;
goto v_reusejp_2713_;
}
else
{
lean_object* v_reuseFailAlloc_2715_; 
v_reuseFailAlloc_2715_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2715_, 0, v_a_2709_);
v___x_2714_ = v_reuseFailAlloc_2715_;
goto v_reusejp_2713_;
}
v_reusejp_2713_:
{
return v___x_2714_;
}
}
}
}
else
{
lean_object* v___x_2717_; 
lean_dec_ref(v_f_2685_);
v___x_2717_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2717_, 0, v_b_2689_);
return v___x_2717_;
}
v___jp_2695_:
{
size_t v___x_2697_; size_t v___x_2698_; 
v___x_2697_ = ((size_t)1ULL);
v___x_2698_ = lean_usize_add(v_i_2687_, v___x_2697_);
v_i_2687_ = v___x_2698_;
v_b_2689_ = v_a_2696_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByReturn_spec__0___boxed(lean_object* v_pu_2718_, lean_object* v_f_2719_, lean_object* v_as_2720_, lean_object* v_i_2721_, lean_object* v_stop_2722_, lean_object* v_b_2723_, lean_object* v___y_2724_, lean_object* v___y_2725_, lean_object* v___y_2726_, lean_object* v___y_2727_, lean_object* v___y_2728_){
_start:
{
uint8_t v_pu_boxed_2729_; size_t v_i_boxed_2730_; size_t v_stop_boxed_2731_; lean_object* v_res_2732_; 
v_pu_boxed_2729_ = lean_unbox(v_pu_2718_);
v_i_boxed_2730_ = lean_unbox_usize(v_i_2721_);
lean_dec(v_i_2721_);
v_stop_boxed_2731_ = lean_unbox_usize(v_stop_2722_);
lean_dec(v_stop_2722_);
v_res_2732_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByReturn_spec__0(v_pu_boxed_2729_, v_f_2719_, v_as_2720_, v_i_boxed_2730_, v_stop_boxed_2731_, v_b_2723_, v___y_2724_, v___y_2725_, v___y_2726_, v___y_2727_);
lean_dec(v___y_2727_);
lean_dec_ref(v___y_2726_);
lean_dec(v___y_2725_);
lean_dec_ref(v___y_2724_);
lean_dec_ref(v_as_2720_);
return v_res_2732_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByReturn(uint8_t v_pu_2733_, lean_object* v_f_2734_, lean_object* v_a_2735_, lean_object* v_a_2736_, lean_object* v_a_2737_, lean_object* v_a_2738_, lean_object* v_a_2739_){
_start:
{
lean_object* v___x_2741_; lean_object* v___x_2742_; lean_object* v___x_2743_; uint8_t v___x_2744_; 
v___x_2741_ = lean_unsigned_to_nat(0u);
v___x_2742_ = lean_array_get_size(v_a_2735_);
v___x_2743_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0));
v___x_2744_ = lean_nat_dec_lt(v___x_2741_, v___x_2742_);
if (v___x_2744_ == 0)
{
lean_object* v___x_2745_; 
lean_dec_ref(v_f_2734_);
v___x_2745_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2745_, 0, v___x_2743_);
return v___x_2745_;
}
else
{
size_t v___x_2746_; size_t v___x_2747_; lean_object* v___x_2748_; 
v___x_2746_ = ((size_t)0ULL);
v___x_2747_ = lean_usize_of_nat(v___x_2742_);
v___x_2748_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByReturn_spec__0(v_pu_2733_, v_f_2734_, v_a_2735_, v___x_2746_, v___x_2747_, v___x_2743_, v_a_2736_, v_a_2737_, v_a_2738_, v_a_2739_);
return v___x_2748_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByReturn___boxed(lean_object* v_pu_2749_, lean_object* v_f_2750_, lean_object* v_a_2751_, lean_object* v_a_2752_, lean_object* v_a_2753_, lean_object* v_a_2754_, lean_object* v_a_2755_, lean_object* v_a_2756_){
_start:
{
uint8_t v_pu_boxed_2757_; lean_object* v_res_2758_; 
v_pu_boxed_2757_ = lean_unbox(v_pu_2749_);
v_res_2758_ = l_Lean_Compiler_LCNF_Probe_filterByReturn(v_pu_boxed_2757_, v_f_2750_, v_a_2751_, v_a_2752_, v_a_2753_, v_a_2754_, v_a_2755_);
lean_dec(v_a_2755_);
lean_dec_ref(v_a_2754_);
lean_dec(v_a_2753_);
lean_dec_ref(v_a_2752_);
lean_dec_ref(v_a_2751_);
return v_res_2758_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go(uint8_t v_pu_2759_, lean_object* v_f_2760_, lean_object* v_a_2761_, lean_object* v_a_2762_, lean_object* v_a_2763_, lean_object* v_a_2764_, lean_object* v_a_2765_){
_start:
{
switch(lean_ptr_tag(v_a_2761_))
{
case 0:
{
lean_object* v_k_2767_; 
v_k_2767_ = lean_ctor_get(v_a_2761_, 1);
lean_inc_ref(v_k_2767_);
lean_dec_ref_known(v_a_2761_, 2);
v_a_2761_ = v_k_2767_;
goto _start;
}
case 1:
{
lean_object* v_decl_2769_; lean_object* v_k_2770_; lean_object* v_value_2771_; lean_object* v___x_2772_; 
v_decl_2769_ = lean_ctor_get(v_a_2761_, 0);
lean_inc_ref(v_decl_2769_);
v_k_2770_ = lean_ctor_get(v_a_2761_, 1);
lean_inc_ref(v_k_2770_);
lean_dec_ref_known(v_a_2761_, 2);
v_value_2771_ = lean_ctor_get(v_decl_2769_, 4);
lean_inc_ref(v_value_2771_);
lean_dec_ref(v_decl_2769_);
lean_inc_ref(v_f_2760_);
v___x_2772_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go(v_pu_2759_, v_f_2760_, v_value_2771_, v_a_2762_, v_a_2763_, v_a_2764_, v_a_2765_);
if (lean_ptr_tag(v___x_2772_) == 0)
{
lean_object* v_a_2773_; uint8_t v___x_2774_; 
v_a_2773_ = lean_ctor_get(v___x_2772_, 0);
v___x_2774_ = lean_unbox(v_a_2773_);
if (v___x_2774_ == 0)
{
lean_dec_ref_known(v___x_2772_, 1);
v_a_2761_ = v_k_2770_;
goto _start;
}
else
{
lean_dec_ref(v_k_2770_);
lean_dec_ref(v_f_2760_);
return v___x_2772_;
}
}
else
{
lean_dec_ref(v_k_2770_);
lean_dec_ref(v_f_2760_);
return v___x_2772_;
}
}
case 2:
{
lean_object* v_decl_2776_; lean_object* v_k_2777_; lean_object* v_value_2778_; lean_object* v___x_2779_; 
v_decl_2776_ = lean_ctor_get(v_a_2761_, 0);
lean_inc_ref(v_decl_2776_);
v_k_2777_ = lean_ctor_get(v_a_2761_, 1);
lean_inc_ref(v_k_2777_);
lean_dec_ref_known(v_a_2761_, 2);
v_value_2778_ = lean_ctor_get(v_decl_2776_, 4);
lean_inc_ref(v_value_2778_);
lean_dec_ref(v_decl_2776_);
lean_inc_ref(v_f_2760_);
v___x_2779_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go(v_pu_2759_, v_f_2760_, v_value_2778_, v_a_2762_, v_a_2763_, v_a_2764_, v_a_2765_);
if (lean_ptr_tag(v___x_2779_) == 0)
{
lean_object* v_a_2780_; uint8_t v___x_2781_; 
v_a_2780_ = lean_ctor_get(v___x_2779_, 0);
v___x_2781_ = lean_unbox(v_a_2780_);
if (v___x_2781_ == 0)
{
lean_dec_ref_known(v___x_2779_, 1);
v_a_2761_ = v_k_2777_;
goto _start;
}
else
{
lean_dec_ref(v_k_2777_);
lean_dec_ref(v_f_2760_);
return v___x_2779_;
}
}
else
{
lean_dec_ref(v_k_2777_);
lean_dec_ref(v_f_2760_);
return v___x_2779_;
}
}
case 4:
{
lean_object* v_cases_2783_; lean_object* v___x_2785_; uint8_t v_isShared_2786_; uint8_t v_isSharedCheck_2802_; 
v_cases_2783_ = lean_ctor_get(v_a_2761_, 0);
v_isSharedCheck_2802_ = !lean_is_exclusive(v_a_2761_);
if (v_isSharedCheck_2802_ == 0)
{
v___x_2785_ = v_a_2761_;
v_isShared_2786_ = v_isSharedCheck_2802_;
goto v_resetjp_2784_;
}
else
{
lean_inc(v_cases_2783_);
lean_dec(v_a_2761_);
v___x_2785_ = lean_box(0);
v_isShared_2786_ = v_isSharedCheck_2802_;
goto v_resetjp_2784_;
}
v_resetjp_2784_:
{
lean_object* v_alts_2787_; lean_object* v___x_2788_; lean_object* v___x_2789_; uint8_t v___x_2790_; 
v_alts_2787_ = lean_ctor_get(v_cases_2783_, 3);
lean_inc_ref(v_alts_2787_);
lean_dec_ref(v_cases_2783_);
v___x_2788_ = lean_unsigned_to_nat(0u);
v___x_2789_ = lean_array_get_size(v_alts_2787_);
v___x_2790_ = lean_nat_dec_lt(v___x_2788_, v___x_2789_);
if (v___x_2790_ == 0)
{
lean_object* v___x_2791_; lean_object* v___x_2793_; 
lean_dec_ref(v_alts_2787_);
lean_dec_ref(v_f_2760_);
v___x_2791_ = lean_box(v___x_2790_);
if (v_isShared_2786_ == 0)
{
lean_ctor_set_tag(v___x_2785_, 0);
lean_ctor_set(v___x_2785_, 0, v___x_2791_);
v___x_2793_ = v___x_2785_;
goto v_reusejp_2792_;
}
else
{
lean_object* v_reuseFailAlloc_2794_; 
v_reuseFailAlloc_2794_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2794_, 0, v___x_2791_);
v___x_2793_ = v_reuseFailAlloc_2794_;
goto v_reusejp_2792_;
}
v_reusejp_2792_:
{
return v___x_2793_;
}
}
else
{
if (v___x_2790_ == 0)
{
lean_object* v___x_2795_; lean_object* v___x_2797_; 
lean_dec_ref(v_alts_2787_);
lean_dec_ref(v_f_2760_);
v___x_2795_ = lean_box(v___x_2790_);
if (v_isShared_2786_ == 0)
{
lean_ctor_set_tag(v___x_2785_, 0);
lean_ctor_set(v___x_2785_, 0, v___x_2795_);
v___x_2797_ = v___x_2785_;
goto v_reusejp_2796_;
}
else
{
lean_object* v_reuseFailAlloc_2798_; 
v_reuseFailAlloc_2798_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2798_, 0, v___x_2795_);
v___x_2797_ = v_reuseFailAlloc_2798_;
goto v_reusejp_2796_;
}
v_reusejp_2796_:
{
return v___x_2797_;
}
}
else
{
size_t v___x_2799_; size_t v___x_2800_; lean_object* v___x_2801_; 
lean_del_object(v___x_2785_);
v___x_2799_ = ((size_t)0ULL);
v___x_2800_ = lean_usize_of_nat(v___x_2789_);
v___x_2801_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go_spec__0(v_pu_2759_, v_f_2760_, v_alts_2787_, v___x_2799_, v___x_2800_, v_a_2762_, v_a_2763_, v_a_2764_, v_a_2765_);
lean_dec_ref(v_alts_2787_);
return v___x_2801_;
}
}
}
}
case 6:
{
lean_object* v_type_2803_; lean_object* v___x_2804_; 
v_type_2803_ = lean_ctor_get(v_a_2761_, 0);
lean_inc_ref(v_type_2803_);
lean_dec_ref_known(v_a_2761_, 1);
lean_inc(v_a_2765_);
lean_inc_ref(v_a_2764_);
lean_inc(v_a_2763_);
lean_inc_ref(v_a_2762_);
v___x_2804_ = lean_apply_6(v_f_2760_, v_type_2803_, v_a_2762_, v_a_2763_, v_a_2764_, v_a_2765_, lean_box(0));
return v___x_2804_;
}
case 7:
{
lean_object* v_k_2805_; 
v_k_2805_ = lean_ctor_get(v_a_2761_, 3);
lean_inc_ref(v_k_2805_);
lean_dec_ref_known(v_a_2761_, 4);
v_a_2761_ = v_k_2805_;
goto _start;
}
case 8:
{
lean_object* v_k_2807_; 
v_k_2807_ = lean_ctor_get(v_a_2761_, 3);
lean_inc_ref(v_k_2807_);
lean_dec_ref_known(v_a_2761_, 4);
v_a_2761_ = v_k_2807_;
goto _start;
}
case 9:
{
lean_object* v_k_2809_; 
v_k_2809_ = lean_ctor_get(v_a_2761_, 5);
lean_inc_ref(v_k_2809_);
lean_dec_ref_known(v_a_2761_, 6);
v_a_2761_ = v_k_2809_;
goto _start;
}
case 10:
{
lean_object* v_k_2811_; 
v_k_2811_ = lean_ctor_get(v_a_2761_, 2);
lean_inc_ref(v_k_2811_);
lean_dec_ref_known(v_a_2761_, 3);
v_a_2761_ = v_k_2811_;
goto _start;
}
case 11:
{
lean_object* v_k_2813_; 
v_k_2813_ = lean_ctor_get(v_a_2761_, 2);
lean_inc_ref(v_k_2813_);
lean_dec_ref_known(v_a_2761_, 3);
v_a_2761_ = v_k_2813_;
goto _start;
}
case 12:
{
lean_object* v_k_2815_; 
v_k_2815_ = lean_ctor_get(v_a_2761_, 3);
lean_inc_ref(v_k_2815_);
lean_dec_ref_known(v_a_2761_, 4);
v_a_2761_ = v_k_2815_;
goto _start;
}
case 13:
{
lean_object* v_k_2817_; 
v_k_2817_ = lean_ctor_get(v_a_2761_, 1);
lean_inc_ref(v_k_2817_);
lean_dec_ref_known(v_a_2761_, 2);
v_a_2761_ = v_k_2817_;
goto _start;
}
default: 
{
uint8_t v___x_2819_; lean_object* v___x_2820_; lean_object* v___x_2821_; 
lean_dec_ref(v_a_2761_);
lean_dec_ref(v_f_2760_);
v___x_2819_ = 0;
v___x_2820_ = lean_box(v___x_2819_);
v___x_2821_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2821_, 0, v___x_2820_);
return v___x_2821_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go_spec__0(uint8_t v_pu_2822_, lean_object* v_f_2823_, lean_object* v_as_2824_, size_t v_i_2825_, size_t v_stop_2826_, lean_object* v___y_2827_, lean_object* v___y_2828_, lean_object* v___y_2829_, lean_object* v___y_2830_){
_start:
{
uint8_t v___x_2832_; 
v___x_2832_ = lean_usize_dec_eq(v_i_2825_, v_stop_2826_);
if (v___x_2832_ == 0)
{
uint8_t v___x_2833_; lean_object* v___y_2835_; lean_object* v___x_2850_; 
v___x_2833_ = 1;
v___x_2850_ = lean_array_uget_borrowed(v_as_2824_, v_i_2825_);
switch(lean_obj_tag(v___x_2850_))
{
case 0:
{
lean_object* v_code_2851_; 
v_code_2851_ = lean_ctor_get(v___x_2850_, 2);
lean_inc_ref(v_code_2851_);
v___y_2835_ = v_code_2851_;
goto v___jp_2834_;
}
case 1:
{
lean_object* v_code_2852_; 
v_code_2852_ = lean_ctor_get(v___x_2850_, 1);
lean_inc_ref(v_code_2852_);
v___y_2835_ = v_code_2852_;
goto v___jp_2834_;
}
case 2:
{
lean_object* v_code_2853_; 
v_code_2853_ = lean_ctor_get(v___x_2850_, 0);
lean_inc_ref(v_code_2853_);
v___y_2835_ = v_code_2853_;
goto v___jp_2834_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2834_:
{
lean_object* v___x_2836_; 
lean_inc_ref(v_f_2823_);
v___x_2836_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go(v_pu_2822_, v_f_2823_, v___y_2835_, v___y_2827_, v___y_2828_, v___y_2829_, v___y_2830_);
if (lean_ptr_tag(v___x_2836_) == 0)
{
lean_object* v_a_2837_; lean_object* v___x_2839_; uint8_t v_isShared_2840_; uint8_t v_isSharedCheck_2849_; 
v_a_2837_ = lean_ctor_get(v___x_2836_, 0);
v_isSharedCheck_2849_ = !lean_is_exclusive(v___x_2836_);
if (v_isSharedCheck_2849_ == 0)
{
v___x_2839_ = v___x_2836_;
v_isShared_2840_ = v_isSharedCheck_2849_;
goto v_resetjp_2838_;
}
else
{
lean_inc(v_a_2837_);
lean_dec(v___x_2836_);
v___x_2839_ = lean_box(0);
v_isShared_2840_ = v_isSharedCheck_2849_;
goto v_resetjp_2838_;
}
v_resetjp_2838_:
{
uint8_t v___x_2841_; 
v___x_2841_ = lean_unbox(v_a_2837_);
lean_dec(v_a_2837_);
if (v___x_2841_ == 0)
{
size_t v___x_2842_; size_t v___x_2843_; 
lean_del_object(v___x_2839_);
v___x_2842_ = ((size_t)1ULL);
v___x_2843_ = lean_usize_add(v_i_2825_, v___x_2842_);
v_i_2825_ = v___x_2843_;
goto _start;
}
else
{
lean_object* v___x_2845_; lean_object* v___x_2847_; 
lean_dec_ref(v_f_2823_);
v___x_2845_ = lean_box(v___x_2833_);
if (v_isShared_2840_ == 0)
{
lean_ctor_set(v___x_2839_, 0, v___x_2845_);
v___x_2847_ = v___x_2839_;
goto v_reusejp_2846_;
}
else
{
lean_object* v_reuseFailAlloc_2848_; 
v_reuseFailAlloc_2848_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2848_, 0, v___x_2845_);
v___x_2847_ = v_reuseFailAlloc_2848_;
goto v_reusejp_2846_;
}
v_reusejp_2846_:
{
return v___x_2847_;
}
}
}
}
else
{
lean_dec_ref(v_f_2823_);
return v___x_2836_;
}
}
}
else
{
uint8_t v___x_2854_; lean_object* v___x_2855_; lean_object* v___x_2856_; 
lean_dec_ref(v_f_2823_);
v___x_2854_ = 0;
v___x_2855_ = lean_box(v___x_2854_);
v___x_2856_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2856_, 0, v___x_2855_);
return v___x_2856_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go_spec__0___boxed(lean_object* v_pu_2857_, lean_object* v_f_2858_, lean_object* v_as_2859_, lean_object* v_i_2860_, lean_object* v_stop_2861_, lean_object* v___y_2862_, lean_object* v___y_2863_, lean_object* v___y_2864_, lean_object* v___y_2865_, lean_object* v___y_2866_){
_start:
{
uint8_t v_pu_boxed_2867_; size_t v_i_boxed_2868_; size_t v_stop_boxed_2869_; lean_object* v_res_2870_; 
v_pu_boxed_2867_ = lean_unbox(v_pu_2857_);
v_i_boxed_2868_ = lean_unbox_usize(v_i_2860_);
lean_dec(v_i_2860_);
v_stop_boxed_2869_ = lean_unbox_usize(v_stop_2861_);
lean_dec(v_stop_2861_);
v_res_2870_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go_spec__0(v_pu_boxed_2867_, v_f_2858_, v_as_2859_, v_i_boxed_2868_, v_stop_boxed_2869_, v___y_2862_, v___y_2863_, v___y_2864_, v___y_2865_);
lean_dec(v___y_2865_);
lean_dec_ref(v___y_2864_);
lean_dec(v___y_2863_);
lean_dec_ref(v___y_2862_);
lean_dec_ref(v_as_2859_);
return v_res_2870_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go___boxed(lean_object* v_pu_2871_, lean_object* v_f_2872_, lean_object* v_a_2873_, lean_object* v_a_2874_, lean_object* v_a_2875_, lean_object* v_a_2876_, lean_object* v_a_2877_, lean_object* v_a_2878_){
_start:
{
uint8_t v_pu_boxed_2879_; lean_object* v_res_2880_; 
v_pu_boxed_2879_ = lean_unbox(v_pu_2871_);
v_res_2880_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go(v_pu_boxed_2879_, v_f_2872_, v_a_2873_, v_a_2874_, v_a_2875_, v_a_2876_, v_a_2877_);
lean_dec(v_a_2877_);
lean_dec_ref(v_a_2876_);
lean_dec(v_a_2875_);
lean_dec_ref(v_a_2874_);
return v_res_2880_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByUnreach_spec__0(uint8_t v_pu_2881_, lean_object* v_f_2882_, lean_object* v_as_2883_, size_t v_i_2884_, size_t v_stop_2885_, lean_object* v_b_2886_, lean_object* v___y_2887_, lean_object* v___y_2888_, lean_object* v___y_2889_, lean_object* v___y_2890_){
_start:
{
lean_object* v_a_2893_; uint8_t v___x_2897_; 
v___x_2897_ = lean_usize_dec_eq(v_i_2884_, v_stop_2885_);
if (v___x_2897_ == 0)
{
lean_object* v___x_2898_; lean_object* v_value_2899_; lean_object* v___x_2900_; lean_object* v___x_2901_; lean_object* v___x_2902_; 
v___x_2898_ = lean_array_uget_borrowed(v_as_2883_, v_i_2884_);
v_value_2899_ = lean_ctor_get(v___x_2898_, 1);
v___x_2900_ = lean_box(v_pu_2881_);
lean_inc_ref(v_f_2882_);
v___x_2901_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go___boxed), 8, 2);
lean_closure_set(v___x_2901_, 0, v___x_2900_);
lean_closure_set(v___x_2901_, 1, v_f_2882_);
lean_inc_ref(v_value_2899_);
v___x_2902_ = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_value_2899_, v___x_2901_, v___y_2887_, v___y_2888_, v___y_2889_, v___y_2890_);
if (lean_ptr_tag(v___x_2902_) == 0)
{
lean_object* v_a_2903_; uint8_t v___x_2904_; 
v_a_2903_ = lean_ctor_get(v___x_2902_, 0);
lean_inc(v_a_2903_);
lean_dec_ref_known(v___x_2902_, 1);
v___x_2904_ = lean_unbox(v_a_2903_);
lean_dec(v_a_2903_);
if (v___x_2904_ == 0)
{
v_a_2893_ = v_b_2886_;
goto v___jp_2892_;
}
else
{
lean_object* v___x_2905_; 
lean_inc(v___x_2898_);
v___x_2905_ = lean_array_push(v_b_2886_, v___x_2898_);
v_a_2893_ = v___x_2905_;
goto v___jp_2892_;
}
}
else
{
lean_object* v_a_2906_; lean_object* v___x_2908_; uint8_t v_isShared_2909_; uint8_t v_isSharedCheck_2913_; 
lean_dec_ref(v_b_2886_);
lean_dec_ref(v_f_2882_);
v_a_2906_ = lean_ctor_get(v___x_2902_, 0);
v_isSharedCheck_2913_ = !lean_is_exclusive(v___x_2902_);
if (v_isSharedCheck_2913_ == 0)
{
v___x_2908_ = v___x_2902_;
v_isShared_2909_ = v_isSharedCheck_2913_;
goto v_resetjp_2907_;
}
else
{
lean_inc(v_a_2906_);
lean_dec(v___x_2902_);
v___x_2908_ = lean_box(0);
v_isShared_2909_ = v_isSharedCheck_2913_;
goto v_resetjp_2907_;
}
v_resetjp_2907_:
{
lean_object* v___x_2911_; 
if (v_isShared_2909_ == 0)
{
v___x_2911_ = v___x_2908_;
goto v_reusejp_2910_;
}
else
{
lean_object* v_reuseFailAlloc_2912_; 
v_reuseFailAlloc_2912_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2912_, 0, v_a_2906_);
v___x_2911_ = v_reuseFailAlloc_2912_;
goto v_reusejp_2910_;
}
v_reusejp_2910_:
{
return v___x_2911_;
}
}
}
}
else
{
lean_object* v___x_2914_; 
lean_dec_ref(v_f_2882_);
v___x_2914_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2914_, 0, v_b_2886_);
return v___x_2914_;
}
v___jp_2892_:
{
size_t v___x_2894_; size_t v___x_2895_; 
v___x_2894_ = ((size_t)1ULL);
v___x_2895_ = lean_usize_add(v_i_2884_, v___x_2894_);
v_i_2884_ = v___x_2895_;
v_b_2886_ = v_a_2893_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByUnreach_spec__0___boxed(lean_object* v_pu_2915_, lean_object* v_f_2916_, lean_object* v_as_2917_, lean_object* v_i_2918_, lean_object* v_stop_2919_, lean_object* v_b_2920_, lean_object* v___y_2921_, lean_object* v___y_2922_, lean_object* v___y_2923_, lean_object* v___y_2924_, lean_object* v___y_2925_){
_start:
{
uint8_t v_pu_boxed_2926_; size_t v_i_boxed_2927_; size_t v_stop_boxed_2928_; lean_object* v_res_2929_; 
v_pu_boxed_2926_ = lean_unbox(v_pu_2915_);
v_i_boxed_2927_ = lean_unbox_usize(v_i_2918_);
lean_dec(v_i_2918_);
v_stop_boxed_2928_ = lean_unbox_usize(v_stop_2919_);
lean_dec(v_stop_2919_);
v_res_2929_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByUnreach_spec__0(v_pu_boxed_2926_, v_f_2916_, v_as_2917_, v_i_boxed_2927_, v_stop_boxed_2928_, v_b_2920_, v___y_2921_, v___y_2922_, v___y_2923_, v___y_2924_);
lean_dec(v___y_2924_);
lean_dec_ref(v___y_2923_);
lean_dec(v___y_2922_);
lean_dec_ref(v___y_2921_);
lean_dec_ref(v_as_2917_);
return v_res_2929_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByUnreach(uint8_t v_pu_2930_, lean_object* v_f_2931_, lean_object* v_a_2932_, lean_object* v_a_2933_, lean_object* v_a_2934_, lean_object* v_a_2935_, lean_object* v_a_2936_){
_start:
{
lean_object* v___x_2938_; lean_object* v___x_2939_; lean_object* v___x_2940_; uint8_t v___x_2941_; 
v___x_2938_ = lean_unsigned_to_nat(0u);
v___x_2939_ = lean_array_get_size(v_a_2932_);
v___x_2940_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0));
v___x_2941_ = lean_nat_dec_lt(v___x_2938_, v___x_2939_);
if (v___x_2941_ == 0)
{
lean_object* v___x_2942_; 
lean_dec_ref(v_f_2931_);
v___x_2942_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2942_, 0, v___x_2940_);
return v___x_2942_;
}
else
{
size_t v___x_2943_; size_t v___x_2944_; lean_object* v___x_2945_; 
v___x_2943_ = ((size_t)0ULL);
v___x_2944_ = lean_usize_of_nat(v___x_2939_);
v___x_2945_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByUnreach_spec__0(v_pu_2930_, v_f_2931_, v_a_2932_, v___x_2943_, v___x_2944_, v___x_2940_, v_a_2933_, v_a_2934_, v_a_2935_, v_a_2936_);
return v___x_2945_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByUnreach___boxed(lean_object* v_pu_2946_, lean_object* v_f_2947_, lean_object* v_a_2948_, lean_object* v_a_2949_, lean_object* v_a_2950_, lean_object* v_a_2951_, lean_object* v_a_2952_, lean_object* v_a_2953_){
_start:
{
uint8_t v_pu_boxed_2954_; lean_object* v_res_2955_; 
v_pu_boxed_2954_ = lean_unbox(v_pu_2946_);
v_res_2955_ = l_Lean_Compiler_LCNF_Probe_filterByUnreach(v_pu_boxed_2954_, v_f_2947_, v_a_2948_, v_a_2949_, v_a_2950_, v_a_2951_, v_a_2952_);
lean_dec(v_a_2952_);
lean_dec_ref(v_a_2951_);
lean_dec(v_a_2950_);
lean_dec_ref(v_a_2949_);
lean_dec_ref(v_a_2948_);
return v_res_2955_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_declNames___redArg___lam__0(lean_object* v_decl_2956_, lean_object* v___y_2957_, lean_object* v___y_2958_, lean_object* v___y_2959_, lean_object* v___y_2960_){
_start:
{
lean_object* v_toSignature_2962_; lean_object* v_name_2963_; lean_object* v___x_2964_; 
v_toSignature_2962_ = lean_ctor_get(v_decl_2956_, 0);
v_name_2963_ = lean_ctor_get(v_toSignature_2962_, 0);
lean_inc(v_name_2963_);
v___x_2964_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2964_, 0, v_name_2963_);
return v___x_2964_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_declNames___redArg___lam__0___boxed(lean_object* v_decl_2965_, lean_object* v___y_2966_, lean_object* v___y_2967_, lean_object* v___y_2968_, lean_object* v___y_2969_, lean_object* v___y_2970_){
_start:
{
lean_object* v_res_2971_; 
v_res_2971_ = l_Lean_Compiler_LCNF_Probe_declNames___redArg___lam__0(v_decl_2965_, v___y_2966_, v___y_2967_, v___y_2968_, v___y_2969_);
lean_dec(v___y_2969_);
lean_dec_ref(v___y_2968_);
lean_dec(v___y_2967_);
lean_dec_ref(v___y_2966_);
lean_dec_ref(v_decl_2965_);
return v_res_2971_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_declNames___redArg(lean_object* v_a_2973_, lean_object* v_a_2974_, lean_object* v_a_2975_, lean_object* v_a_2976_, lean_object* v_a_2977_){
_start:
{
lean_object* v___x_2979_; lean_object* v_toApplicative_2980_; lean_object* v_toFunctor_2981_; lean_object* v_toSeq_2982_; lean_object* v_toSeqLeft_2983_; lean_object* v_toSeqRight_2984_; lean_object* v___f_2985_; lean_object* v___f_2986_; lean_object* v___f_2987_; lean_object* v___f_2988_; lean_object* v___x_2989_; lean_object* v___f_2990_; lean_object* v___f_2991_; lean_object* v___f_2992_; lean_object* v___x_2993_; lean_object* v___x_2994_; lean_object* v___x_2995_; lean_object* v_toApplicative_2996_; lean_object* v___x_2998_; uint8_t v_isShared_2999_; uint8_t v_isSharedCheck_3028_; 
v___x_2979_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1, &l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1);
v_toApplicative_2980_ = lean_ctor_get(v___x_2979_, 0);
v_toFunctor_2981_ = lean_ctor_get(v_toApplicative_2980_, 0);
v_toSeq_2982_ = lean_ctor_get(v_toApplicative_2980_, 2);
v_toSeqLeft_2983_ = lean_ctor_get(v_toApplicative_2980_, 3);
v_toSeqRight_2984_ = lean_ctor_get(v_toApplicative_2980_, 4);
v___f_2985_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__2));
v___f_2986_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_2981_, 2);
v___f_2987_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2987_, 0, v_toFunctor_2981_);
v___f_2988_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2988_, 0, v_toFunctor_2981_);
v___x_2989_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2989_, 0, v___f_2987_);
lean_ctor_set(v___x_2989_, 1, v___f_2988_);
lean_inc(v_toSeqRight_2984_);
v___f_2990_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2990_, 0, v_toSeqRight_2984_);
lean_inc(v_toSeqLeft_2983_);
v___f_2991_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2991_, 0, v_toSeqLeft_2983_);
lean_inc(v_toSeq_2982_);
v___f_2992_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2992_, 0, v_toSeq_2982_);
v___x_2993_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2993_, 0, v___x_2989_);
lean_ctor_set(v___x_2993_, 1, v___f_2985_);
lean_ctor_set(v___x_2993_, 2, v___f_2992_);
lean_ctor_set(v___x_2993_, 3, v___f_2991_);
lean_ctor_set(v___x_2993_, 4, v___f_2990_);
v___x_2994_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2994_, 0, v___x_2993_);
lean_ctor_set(v___x_2994_, 1, v___f_2986_);
v___x_2995_ = l_StateRefT_x27_instMonad___redArg(v___x_2994_);
v_toApplicative_2996_ = lean_ctor_get(v___x_2995_, 0);
v_isSharedCheck_3028_ = !lean_is_exclusive(v___x_2995_);
if (v_isSharedCheck_3028_ == 0)
{
lean_object* v_unused_3029_; 
v_unused_3029_ = lean_ctor_get(v___x_2995_, 1);
lean_dec(v_unused_3029_);
v___x_2998_ = v___x_2995_;
v_isShared_2999_ = v_isSharedCheck_3028_;
goto v_resetjp_2997_;
}
else
{
lean_inc(v_toApplicative_2996_);
lean_dec(v___x_2995_);
v___x_2998_ = lean_box(0);
v_isShared_2999_ = v_isSharedCheck_3028_;
goto v_resetjp_2997_;
}
v_resetjp_2997_:
{
lean_object* v_toFunctor_3000_; lean_object* v_toSeq_3001_; lean_object* v_toSeqLeft_3002_; lean_object* v_toSeqRight_3003_; lean_object* v___x_3005_; uint8_t v_isShared_3006_; uint8_t v_isSharedCheck_3026_; 
v_toFunctor_3000_ = lean_ctor_get(v_toApplicative_2996_, 0);
v_toSeq_3001_ = lean_ctor_get(v_toApplicative_2996_, 2);
v_toSeqLeft_3002_ = lean_ctor_get(v_toApplicative_2996_, 3);
v_toSeqRight_3003_ = lean_ctor_get(v_toApplicative_2996_, 4);
v_isSharedCheck_3026_ = !lean_is_exclusive(v_toApplicative_2996_);
if (v_isSharedCheck_3026_ == 0)
{
lean_object* v_unused_3027_; 
v_unused_3027_ = lean_ctor_get(v_toApplicative_2996_, 1);
lean_dec(v_unused_3027_);
v___x_3005_ = v_toApplicative_2996_;
v_isShared_3006_ = v_isSharedCheck_3026_;
goto v_resetjp_3004_;
}
else
{
lean_inc(v_toSeqRight_3003_);
lean_inc(v_toSeqLeft_3002_);
lean_inc(v_toSeq_3001_);
lean_inc(v_toFunctor_3000_);
lean_dec(v_toApplicative_2996_);
v___x_3005_ = lean_box(0);
v_isShared_3006_ = v_isSharedCheck_3026_;
goto v_resetjp_3004_;
}
v_resetjp_3004_:
{
lean_object* v___f_3007_; lean_object* v___f_3008_; lean_object* v___f_3009_; lean_object* v___f_3010_; lean_object* v___f_3011_; lean_object* v___x_3012_; lean_object* v___f_3013_; lean_object* v___f_3014_; lean_object* v___f_3015_; lean_object* v___x_3017_; 
v___f_3007_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_declNames___redArg___closed__0));
v___f_3008_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__4));
v___f_3009_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__5));
lean_inc_ref(v_toFunctor_3000_);
v___f_3010_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3010_, 0, v_toFunctor_3000_);
v___f_3011_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3011_, 0, v_toFunctor_3000_);
v___x_3012_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3012_, 0, v___f_3010_);
lean_ctor_set(v___x_3012_, 1, v___f_3011_);
v___f_3013_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3013_, 0, v_toSeqRight_3003_);
v___f_3014_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3014_, 0, v_toSeqLeft_3002_);
v___f_3015_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3015_, 0, v_toSeq_3001_);
if (v_isShared_3006_ == 0)
{
lean_ctor_set(v___x_3005_, 4, v___f_3013_);
lean_ctor_set(v___x_3005_, 3, v___f_3014_);
lean_ctor_set(v___x_3005_, 2, v___f_3015_);
lean_ctor_set(v___x_3005_, 1, v___f_3008_);
lean_ctor_set(v___x_3005_, 0, v___x_3012_);
v___x_3017_ = v___x_3005_;
goto v_reusejp_3016_;
}
else
{
lean_object* v_reuseFailAlloc_3025_; 
v_reuseFailAlloc_3025_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3025_, 0, v___x_3012_);
lean_ctor_set(v_reuseFailAlloc_3025_, 1, v___f_3008_);
lean_ctor_set(v_reuseFailAlloc_3025_, 2, v___f_3015_);
lean_ctor_set(v_reuseFailAlloc_3025_, 3, v___f_3014_);
lean_ctor_set(v_reuseFailAlloc_3025_, 4, v___f_3013_);
v___x_3017_ = v_reuseFailAlloc_3025_;
goto v_reusejp_3016_;
}
v_reusejp_3016_:
{
lean_object* v___x_3019_; 
if (v_isShared_2999_ == 0)
{
lean_ctor_set(v___x_2998_, 1, v___f_3009_);
lean_ctor_set(v___x_2998_, 0, v___x_3017_);
v___x_3019_ = v___x_2998_;
goto v_reusejp_3018_;
}
else
{
lean_object* v_reuseFailAlloc_3024_; 
v_reuseFailAlloc_3024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3024_, 0, v___x_3017_);
lean_ctor_set(v_reuseFailAlloc_3024_, 1, v___f_3009_);
v___x_3019_ = v_reuseFailAlloc_3024_;
goto v_reusejp_3018_;
}
v_reusejp_3018_:
{
size_t v_sz_3020_; size_t v___x_3021_; lean_object* v___x_55__overap_3022_; lean_object* v___x_3023_; 
v_sz_3020_ = lean_array_size(v_a_2973_);
v___x_3021_ = ((size_t)0ULL);
v___x_55__overap_3022_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_3019_, v___f_3007_, v_sz_3020_, v___x_3021_, v_a_2973_);
lean_inc(v_a_2977_);
lean_inc_ref(v_a_2976_);
lean_inc(v_a_2975_);
lean_inc_ref(v_a_2974_);
v___x_3023_ = lean_apply_5(v___x_55__overap_3022_, v_a_2974_, v_a_2975_, v_a_2976_, v_a_2977_, lean_box(0));
return v___x_3023_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_declNames___redArg___boxed(lean_object* v_a_3030_, lean_object* v_a_3031_, lean_object* v_a_3032_, lean_object* v_a_3033_, lean_object* v_a_3034_, lean_object* v_a_3035_){
_start:
{
lean_object* v_res_3036_; 
v_res_3036_ = l_Lean_Compiler_LCNF_Probe_declNames___redArg(v_a_3030_, v_a_3031_, v_a_3032_, v_a_3033_, v_a_3034_);
lean_dec(v_a_3034_);
lean_dec_ref(v_a_3033_);
lean_dec(v_a_3032_);
lean_dec_ref(v_a_3031_);
return v_res_3036_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_declNames(uint8_t v_pu_3037_, lean_object* v_a_3038_, lean_object* v_a_3039_, lean_object* v_a_3040_, lean_object* v_a_3041_, lean_object* v_a_3042_){
_start:
{
lean_object* v___x_3044_; lean_object* v_toApplicative_3045_; lean_object* v_toFunctor_3046_; lean_object* v_toSeq_3047_; lean_object* v_toSeqLeft_3048_; lean_object* v_toSeqRight_3049_; lean_object* v___f_3050_; lean_object* v___f_3051_; lean_object* v___f_3052_; lean_object* v___f_3053_; lean_object* v___x_3054_; lean_object* v___f_3055_; lean_object* v___f_3056_; lean_object* v___f_3057_; lean_object* v___x_3058_; lean_object* v___x_3059_; lean_object* v___x_3060_; lean_object* v_toApplicative_3061_; lean_object* v___x_3063_; uint8_t v_isShared_3064_; uint8_t v_isSharedCheck_3093_; 
v___x_3044_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1, &l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1);
v_toApplicative_3045_ = lean_ctor_get(v___x_3044_, 0);
v_toFunctor_3046_ = lean_ctor_get(v_toApplicative_3045_, 0);
v_toSeq_3047_ = lean_ctor_get(v_toApplicative_3045_, 2);
v_toSeqLeft_3048_ = lean_ctor_get(v_toApplicative_3045_, 3);
v_toSeqRight_3049_ = lean_ctor_get(v_toApplicative_3045_, 4);
v___f_3050_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__2));
v___f_3051_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_3046_, 2);
v___f_3052_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3052_, 0, v_toFunctor_3046_);
v___f_3053_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3053_, 0, v_toFunctor_3046_);
v___x_3054_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3054_, 0, v___f_3052_);
lean_ctor_set(v___x_3054_, 1, v___f_3053_);
lean_inc(v_toSeqRight_3049_);
v___f_3055_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3055_, 0, v_toSeqRight_3049_);
lean_inc(v_toSeqLeft_3048_);
v___f_3056_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3056_, 0, v_toSeqLeft_3048_);
lean_inc(v_toSeq_3047_);
v___f_3057_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3057_, 0, v_toSeq_3047_);
v___x_3058_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3058_, 0, v___x_3054_);
lean_ctor_set(v___x_3058_, 1, v___f_3050_);
lean_ctor_set(v___x_3058_, 2, v___f_3057_);
lean_ctor_set(v___x_3058_, 3, v___f_3056_);
lean_ctor_set(v___x_3058_, 4, v___f_3055_);
v___x_3059_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3059_, 0, v___x_3058_);
lean_ctor_set(v___x_3059_, 1, v___f_3051_);
v___x_3060_ = l_StateRefT_x27_instMonad___redArg(v___x_3059_);
v_toApplicative_3061_ = lean_ctor_get(v___x_3060_, 0);
v_isSharedCheck_3093_ = !lean_is_exclusive(v___x_3060_);
if (v_isSharedCheck_3093_ == 0)
{
lean_object* v_unused_3094_; 
v_unused_3094_ = lean_ctor_get(v___x_3060_, 1);
lean_dec(v_unused_3094_);
v___x_3063_ = v___x_3060_;
v_isShared_3064_ = v_isSharedCheck_3093_;
goto v_resetjp_3062_;
}
else
{
lean_inc(v_toApplicative_3061_);
lean_dec(v___x_3060_);
v___x_3063_ = lean_box(0);
v_isShared_3064_ = v_isSharedCheck_3093_;
goto v_resetjp_3062_;
}
v_resetjp_3062_:
{
lean_object* v_toFunctor_3065_; lean_object* v_toSeq_3066_; lean_object* v_toSeqLeft_3067_; lean_object* v_toSeqRight_3068_; lean_object* v___x_3070_; uint8_t v_isShared_3071_; uint8_t v_isSharedCheck_3091_; 
v_toFunctor_3065_ = lean_ctor_get(v_toApplicative_3061_, 0);
v_toSeq_3066_ = lean_ctor_get(v_toApplicative_3061_, 2);
v_toSeqLeft_3067_ = lean_ctor_get(v_toApplicative_3061_, 3);
v_toSeqRight_3068_ = lean_ctor_get(v_toApplicative_3061_, 4);
v_isSharedCheck_3091_ = !lean_is_exclusive(v_toApplicative_3061_);
if (v_isSharedCheck_3091_ == 0)
{
lean_object* v_unused_3092_; 
v_unused_3092_ = lean_ctor_get(v_toApplicative_3061_, 1);
lean_dec(v_unused_3092_);
v___x_3070_ = v_toApplicative_3061_;
v_isShared_3071_ = v_isSharedCheck_3091_;
goto v_resetjp_3069_;
}
else
{
lean_inc(v_toSeqRight_3068_);
lean_inc(v_toSeqLeft_3067_);
lean_inc(v_toSeq_3066_);
lean_inc(v_toFunctor_3065_);
lean_dec(v_toApplicative_3061_);
v___x_3070_ = lean_box(0);
v_isShared_3071_ = v_isSharedCheck_3091_;
goto v_resetjp_3069_;
}
v_resetjp_3069_:
{
lean_object* v___f_3072_; lean_object* v___f_3073_; lean_object* v___f_3074_; lean_object* v___f_3075_; lean_object* v___f_3076_; lean_object* v___x_3077_; lean_object* v___f_3078_; lean_object* v___f_3079_; lean_object* v___f_3080_; lean_object* v___x_3082_; 
v___f_3072_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_declNames___redArg___closed__0));
v___f_3073_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__4));
v___f_3074_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__5));
lean_inc_ref(v_toFunctor_3065_);
v___f_3075_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3075_, 0, v_toFunctor_3065_);
v___f_3076_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3076_, 0, v_toFunctor_3065_);
v___x_3077_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3077_, 0, v___f_3075_);
lean_ctor_set(v___x_3077_, 1, v___f_3076_);
v___f_3078_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3078_, 0, v_toSeqRight_3068_);
v___f_3079_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3079_, 0, v_toSeqLeft_3067_);
v___f_3080_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3080_, 0, v_toSeq_3066_);
if (v_isShared_3071_ == 0)
{
lean_ctor_set(v___x_3070_, 4, v___f_3078_);
lean_ctor_set(v___x_3070_, 3, v___f_3079_);
lean_ctor_set(v___x_3070_, 2, v___f_3080_);
lean_ctor_set(v___x_3070_, 1, v___f_3073_);
lean_ctor_set(v___x_3070_, 0, v___x_3077_);
v___x_3082_ = v___x_3070_;
goto v_reusejp_3081_;
}
else
{
lean_object* v_reuseFailAlloc_3090_; 
v_reuseFailAlloc_3090_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3090_, 0, v___x_3077_);
lean_ctor_set(v_reuseFailAlloc_3090_, 1, v___f_3073_);
lean_ctor_set(v_reuseFailAlloc_3090_, 2, v___f_3080_);
lean_ctor_set(v_reuseFailAlloc_3090_, 3, v___f_3079_);
lean_ctor_set(v_reuseFailAlloc_3090_, 4, v___f_3078_);
v___x_3082_ = v_reuseFailAlloc_3090_;
goto v_reusejp_3081_;
}
v_reusejp_3081_:
{
lean_object* v___x_3084_; 
if (v_isShared_3064_ == 0)
{
lean_ctor_set(v___x_3063_, 1, v___f_3074_);
lean_ctor_set(v___x_3063_, 0, v___x_3082_);
v___x_3084_ = v___x_3063_;
goto v_reusejp_3083_;
}
else
{
lean_object* v_reuseFailAlloc_3089_; 
v_reuseFailAlloc_3089_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3089_, 0, v___x_3082_);
lean_ctor_set(v_reuseFailAlloc_3089_, 1, v___f_3074_);
v___x_3084_ = v_reuseFailAlloc_3089_;
goto v_reusejp_3083_;
}
v_reusejp_3083_:
{
size_t v_sz_3085_; size_t v___x_3086_; lean_object* v___x_113__overap_3087_; lean_object* v___x_3088_; 
v_sz_3085_ = lean_array_size(v_a_3038_);
v___x_3086_ = ((size_t)0ULL);
v___x_113__overap_3087_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_3084_, v___f_3072_, v_sz_3085_, v___x_3086_, v_a_3038_);
lean_inc(v_a_3042_);
lean_inc_ref(v_a_3041_);
lean_inc(v_a_3040_);
lean_inc_ref(v_a_3039_);
v___x_3088_ = lean_apply_5(v___x_113__overap_3087_, v_a_3039_, v_a_3040_, v_a_3041_, v_a_3042_, lean_box(0));
return v___x_3088_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_declNames___boxed(lean_object* v_pu_3095_, lean_object* v_a_3096_, lean_object* v_a_3097_, lean_object* v_a_3098_, lean_object* v_a_3099_, lean_object* v_a_3100_, lean_object* v_a_3101_){
_start:
{
uint8_t v_pu_boxed_3102_; lean_object* v_res_3103_; 
v_pu_boxed_3102_ = lean_unbox(v_pu_3095_);
v_res_3103_ = l_Lean_Compiler_LCNF_Probe_declNames(v_pu_boxed_3102_, v_a_3096_, v_a_3097_, v_a_3098_, v_a_3099_, v_a_3100_);
lean_dec(v_a_3100_);
lean_dec_ref(v_a_3099_);
lean_dec(v_a_3098_);
lean_dec_ref(v_a_3097_);
return v_res_3103_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toString___redArg___lam__0(lean_object* v_inst_3104_, lean_object* v_x_3105_, lean_object* v___y_3106_, lean_object* v___y_3107_, lean_object* v___y_3108_, lean_object* v___y_3109_){
_start:
{
lean_object* v___x_3111_; lean_object* v___x_3112_; 
v___x_3111_ = lean_apply_1(v_inst_3104_, v_x_3105_);
v___x_3112_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3112_, 0, v___x_3111_);
return v___x_3112_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toString___redArg___lam__0___boxed(lean_object* v_inst_3113_, lean_object* v_x_3114_, lean_object* v___y_3115_, lean_object* v___y_3116_, lean_object* v___y_3117_, lean_object* v___y_3118_, lean_object* v___y_3119_){
_start:
{
lean_object* v_res_3120_; 
v_res_3120_ = l_Lean_Compiler_LCNF_Probe_toString___redArg___lam__0(v_inst_3113_, v_x_3114_, v___y_3115_, v___y_3116_, v___y_3117_, v___y_3118_);
lean_dec(v___y_3118_);
lean_dec_ref(v___y_3117_);
lean_dec(v___y_3116_);
lean_dec_ref(v___y_3115_);
return v_res_3120_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toString___redArg(lean_object* v_inst_3121_, lean_object* v_a_3122_, lean_object* v_a_3123_, lean_object* v_a_3124_, lean_object* v_a_3125_, lean_object* v_a_3126_){
_start:
{
lean_object* v___x_3128_; lean_object* v_toApplicative_3129_; lean_object* v_toFunctor_3130_; lean_object* v_toSeq_3131_; lean_object* v_toSeqLeft_3132_; lean_object* v_toSeqRight_3133_; lean_object* v___f_3134_; lean_object* v___f_3135_; lean_object* v___f_3136_; lean_object* v___f_3137_; lean_object* v___x_3138_; lean_object* v___f_3139_; lean_object* v___f_3140_; lean_object* v___f_3141_; lean_object* v___x_3142_; lean_object* v___x_3143_; lean_object* v___x_3144_; lean_object* v_toApplicative_3145_; lean_object* v___x_3147_; uint8_t v_isShared_3148_; uint8_t v_isSharedCheck_3177_; 
v___x_3128_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1, &l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1);
v_toApplicative_3129_ = lean_ctor_get(v___x_3128_, 0);
v_toFunctor_3130_ = lean_ctor_get(v_toApplicative_3129_, 0);
v_toSeq_3131_ = lean_ctor_get(v_toApplicative_3129_, 2);
v_toSeqLeft_3132_ = lean_ctor_get(v_toApplicative_3129_, 3);
v_toSeqRight_3133_ = lean_ctor_get(v_toApplicative_3129_, 4);
v___f_3134_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__2));
v___f_3135_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_3130_, 2);
v___f_3136_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3136_, 0, v_toFunctor_3130_);
v___f_3137_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3137_, 0, v_toFunctor_3130_);
v___x_3138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3138_, 0, v___f_3136_);
lean_ctor_set(v___x_3138_, 1, v___f_3137_);
lean_inc(v_toSeqRight_3133_);
v___f_3139_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3139_, 0, v_toSeqRight_3133_);
lean_inc(v_toSeqLeft_3132_);
v___f_3140_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3140_, 0, v_toSeqLeft_3132_);
lean_inc(v_toSeq_3131_);
v___f_3141_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3141_, 0, v_toSeq_3131_);
v___x_3142_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3142_, 0, v___x_3138_);
lean_ctor_set(v___x_3142_, 1, v___f_3134_);
lean_ctor_set(v___x_3142_, 2, v___f_3141_);
lean_ctor_set(v___x_3142_, 3, v___f_3140_);
lean_ctor_set(v___x_3142_, 4, v___f_3139_);
v___x_3143_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3143_, 0, v___x_3142_);
lean_ctor_set(v___x_3143_, 1, v___f_3135_);
v___x_3144_ = l_StateRefT_x27_instMonad___redArg(v___x_3143_);
v_toApplicative_3145_ = lean_ctor_get(v___x_3144_, 0);
v_isSharedCheck_3177_ = !lean_is_exclusive(v___x_3144_);
if (v_isSharedCheck_3177_ == 0)
{
lean_object* v_unused_3178_; 
v_unused_3178_ = lean_ctor_get(v___x_3144_, 1);
lean_dec(v_unused_3178_);
v___x_3147_ = v___x_3144_;
v_isShared_3148_ = v_isSharedCheck_3177_;
goto v_resetjp_3146_;
}
else
{
lean_inc(v_toApplicative_3145_);
lean_dec(v___x_3144_);
v___x_3147_ = lean_box(0);
v_isShared_3148_ = v_isSharedCheck_3177_;
goto v_resetjp_3146_;
}
v_resetjp_3146_:
{
lean_object* v_toFunctor_3149_; lean_object* v_toSeq_3150_; lean_object* v_toSeqLeft_3151_; lean_object* v_toSeqRight_3152_; lean_object* v___x_3154_; uint8_t v_isShared_3155_; uint8_t v_isSharedCheck_3175_; 
v_toFunctor_3149_ = lean_ctor_get(v_toApplicative_3145_, 0);
v_toSeq_3150_ = lean_ctor_get(v_toApplicative_3145_, 2);
v_toSeqLeft_3151_ = lean_ctor_get(v_toApplicative_3145_, 3);
v_toSeqRight_3152_ = lean_ctor_get(v_toApplicative_3145_, 4);
v_isSharedCheck_3175_ = !lean_is_exclusive(v_toApplicative_3145_);
if (v_isSharedCheck_3175_ == 0)
{
lean_object* v_unused_3176_; 
v_unused_3176_ = lean_ctor_get(v_toApplicative_3145_, 1);
lean_dec(v_unused_3176_);
v___x_3154_ = v_toApplicative_3145_;
v_isShared_3155_ = v_isSharedCheck_3175_;
goto v_resetjp_3153_;
}
else
{
lean_inc(v_toSeqRight_3152_);
lean_inc(v_toSeqLeft_3151_);
lean_inc(v_toSeq_3150_);
lean_inc(v_toFunctor_3149_);
lean_dec(v_toApplicative_3145_);
v___x_3154_ = lean_box(0);
v_isShared_3155_ = v_isSharedCheck_3175_;
goto v_resetjp_3153_;
}
v_resetjp_3153_:
{
lean_object* v___f_3156_; lean_object* v___f_3157_; lean_object* v___f_3158_; lean_object* v___f_3159_; lean_object* v___f_3160_; lean_object* v___x_3161_; lean_object* v___f_3162_; lean_object* v___f_3163_; lean_object* v___f_3164_; lean_object* v___x_3166_; 
v___f_3156_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Probe_toString___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_3156_, 0, v_inst_3121_);
v___f_3157_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__4));
v___f_3158_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__5));
lean_inc_ref(v_toFunctor_3149_);
v___f_3159_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3159_, 0, v_toFunctor_3149_);
v___f_3160_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3160_, 0, v_toFunctor_3149_);
v___x_3161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3161_, 0, v___f_3159_);
lean_ctor_set(v___x_3161_, 1, v___f_3160_);
v___f_3162_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3162_, 0, v_toSeqRight_3152_);
v___f_3163_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3163_, 0, v_toSeqLeft_3151_);
v___f_3164_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3164_, 0, v_toSeq_3150_);
if (v_isShared_3155_ == 0)
{
lean_ctor_set(v___x_3154_, 4, v___f_3162_);
lean_ctor_set(v___x_3154_, 3, v___f_3163_);
lean_ctor_set(v___x_3154_, 2, v___f_3164_);
lean_ctor_set(v___x_3154_, 1, v___f_3157_);
lean_ctor_set(v___x_3154_, 0, v___x_3161_);
v___x_3166_ = v___x_3154_;
goto v_reusejp_3165_;
}
else
{
lean_object* v_reuseFailAlloc_3174_; 
v_reuseFailAlloc_3174_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3174_, 0, v___x_3161_);
lean_ctor_set(v_reuseFailAlloc_3174_, 1, v___f_3157_);
lean_ctor_set(v_reuseFailAlloc_3174_, 2, v___f_3164_);
lean_ctor_set(v_reuseFailAlloc_3174_, 3, v___f_3163_);
lean_ctor_set(v_reuseFailAlloc_3174_, 4, v___f_3162_);
v___x_3166_ = v_reuseFailAlloc_3174_;
goto v_reusejp_3165_;
}
v_reusejp_3165_:
{
lean_object* v___x_3168_; 
if (v_isShared_3148_ == 0)
{
lean_ctor_set(v___x_3147_, 1, v___f_3158_);
lean_ctor_set(v___x_3147_, 0, v___x_3166_);
v___x_3168_ = v___x_3147_;
goto v_reusejp_3167_;
}
else
{
lean_object* v_reuseFailAlloc_3173_; 
v_reuseFailAlloc_3173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3173_, 0, v___x_3166_);
lean_ctor_set(v_reuseFailAlloc_3173_, 1, v___f_3158_);
v___x_3168_ = v_reuseFailAlloc_3173_;
goto v_reusejp_3167_;
}
v_reusejp_3167_:
{
size_t v_sz_3169_; size_t v___x_3170_; lean_object* v___x_57__overap_3171_; lean_object* v___x_3172_; 
v_sz_3169_ = lean_array_size(v_a_3122_);
v___x_3170_ = ((size_t)0ULL);
v___x_57__overap_3171_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_3168_, v___f_3156_, v_sz_3169_, v___x_3170_, v_a_3122_);
lean_inc(v_a_3126_);
lean_inc_ref(v_a_3125_);
lean_inc(v_a_3124_);
lean_inc_ref(v_a_3123_);
v___x_3172_ = lean_apply_5(v___x_57__overap_3171_, v_a_3123_, v_a_3124_, v_a_3125_, v_a_3126_, lean_box(0));
return v___x_3172_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toString___redArg___boxed(lean_object* v_inst_3179_, lean_object* v_a_3180_, lean_object* v_a_3181_, lean_object* v_a_3182_, lean_object* v_a_3183_, lean_object* v_a_3184_, lean_object* v_a_3185_){
_start:
{
lean_object* v_res_3186_; 
v_res_3186_ = l_Lean_Compiler_LCNF_Probe_toString___redArg(v_inst_3179_, v_a_3180_, v_a_3181_, v_a_3182_, v_a_3183_, v_a_3184_);
lean_dec(v_a_3184_);
lean_dec_ref(v_a_3183_);
lean_dec(v_a_3182_);
lean_dec_ref(v_a_3181_);
return v_res_3186_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toString(lean_object* v_00_u03b1_3187_, lean_object* v_inst_3188_, lean_object* v_a_3189_, lean_object* v_a_3190_, lean_object* v_a_3191_, lean_object* v_a_3192_, lean_object* v_a_3193_){
_start:
{
lean_object* v___x_3195_; lean_object* v_toApplicative_3196_; lean_object* v_toFunctor_3197_; lean_object* v_toSeq_3198_; lean_object* v_toSeqLeft_3199_; lean_object* v_toSeqRight_3200_; lean_object* v___f_3201_; lean_object* v___f_3202_; lean_object* v___f_3203_; lean_object* v___f_3204_; lean_object* v___x_3205_; lean_object* v___f_3206_; lean_object* v___f_3207_; lean_object* v___f_3208_; lean_object* v___x_3209_; lean_object* v___x_3210_; lean_object* v___x_3211_; lean_object* v_toApplicative_3212_; lean_object* v___x_3214_; uint8_t v_isShared_3215_; uint8_t v_isSharedCheck_3244_; 
v___x_3195_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1, &l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1);
v_toApplicative_3196_ = lean_ctor_get(v___x_3195_, 0);
v_toFunctor_3197_ = lean_ctor_get(v_toApplicative_3196_, 0);
v_toSeq_3198_ = lean_ctor_get(v_toApplicative_3196_, 2);
v_toSeqLeft_3199_ = lean_ctor_get(v_toApplicative_3196_, 3);
v_toSeqRight_3200_ = lean_ctor_get(v_toApplicative_3196_, 4);
v___f_3201_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__2));
v___f_3202_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_3197_, 2);
v___f_3203_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3203_, 0, v_toFunctor_3197_);
v___f_3204_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3204_, 0, v_toFunctor_3197_);
v___x_3205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3205_, 0, v___f_3203_);
lean_ctor_set(v___x_3205_, 1, v___f_3204_);
lean_inc(v_toSeqRight_3200_);
v___f_3206_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3206_, 0, v_toSeqRight_3200_);
lean_inc(v_toSeqLeft_3199_);
v___f_3207_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3207_, 0, v_toSeqLeft_3199_);
lean_inc(v_toSeq_3198_);
v___f_3208_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3208_, 0, v_toSeq_3198_);
v___x_3209_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3209_, 0, v___x_3205_);
lean_ctor_set(v___x_3209_, 1, v___f_3201_);
lean_ctor_set(v___x_3209_, 2, v___f_3208_);
lean_ctor_set(v___x_3209_, 3, v___f_3207_);
lean_ctor_set(v___x_3209_, 4, v___f_3206_);
v___x_3210_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3210_, 0, v___x_3209_);
lean_ctor_set(v___x_3210_, 1, v___f_3202_);
v___x_3211_ = l_StateRefT_x27_instMonad___redArg(v___x_3210_);
v_toApplicative_3212_ = lean_ctor_get(v___x_3211_, 0);
v_isSharedCheck_3244_ = !lean_is_exclusive(v___x_3211_);
if (v_isSharedCheck_3244_ == 0)
{
lean_object* v_unused_3245_; 
v_unused_3245_ = lean_ctor_get(v___x_3211_, 1);
lean_dec(v_unused_3245_);
v___x_3214_ = v___x_3211_;
v_isShared_3215_ = v_isSharedCheck_3244_;
goto v_resetjp_3213_;
}
else
{
lean_inc(v_toApplicative_3212_);
lean_dec(v___x_3211_);
v___x_3214_ = lean_box(0);
v_isShared_3215_ = v_isSharedCheck_3244_;
goto v_resetjp_3213_;
}
v_resetjp_3213_:
{
lean_object* v_toFunctor_3216_; lean_object* v_toSeq_3217_; lean_object* v_toSeqLeft_3218_; lean_object* v_toSeqRight_3219_; lean_object* v___x_3221_; uint8_t v_isShared_3222_; uint8_t v_isSharedCheck_3242_; 
v_toFunctor_3216_ = lean_ctor_get(v_toApplicative_3212_, 0);
v_toSeq_3217_ = lean_ctor_get(v_toApplicative_3212_, 2);
v_toSeqLeft_3218_ = lean_ctor_get(v_toApplicative_3212_, 3);
v_toSeqRight_3219_ = lean_ctor_get(v_toApplicative_3212_, 4);
v_isSharedCheck_3242_ = !lean_is_exclusive(v_toApplicative_3212_);
if (v_isSharedCheck_3242_ == 0)
{
lean_object* v_unused_3243_; 
v_unused_3243_ = lean_ctor_get(v_toApplicative_3212_, 1);
lean_dec(v_unused_3243_);
v___x_3221_ = v_toApplicative_3212_;
v_isShared_3222_ = v_isSharedCheck_3242_;
goto v_resetjp_3220_;
}
else
{
lean_inc(v_toSeqRight_3219_);
lean_inc(v_toSeqLeft_3218_);
lean_inc(v_toSeq_3217_);
lean_inc(v_toFunctor_3216_);
lean_dec(v_toApplicative_3212_);
v___x_3221_ = lean_box(0);
v_isShared_3222_ = v_isSharedCheck_3242_;
goto v_resetjp_3220_;
}
v_resetjp_3220_:
{
lean_object* v___f_3223_; lean_object* v___f_3224_; lean_object* v___f_3225_; lean_object* v___f_3226_; lean_object* v___f_3227_; lean_object* v___x_3228_; lean_object* v___f_3229_; lean_object* v___f_3230_; lean_object* v___f_3231_; lean_object* v___x_3233_; 
v___f_3223_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Probe_toString___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_3223_, 0, v_inst_3188_);
v___f_3224_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__4));
v___f_3225_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__5));
lean_inc_ref(v_toFunctor_3216_);
v___f_3226_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3226_, 0, v_toFunctor_3216_);
v___f_3227_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3227_, 0, v_toFunctor_3216_);
v___x_3228_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3228_, 0, v___f_3226_);
lean_ctor_set(v___x_3228_, 1, v___f_3227_);
v___f_3229_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3229_, 0, v_toSeqRight_3219_);
v___f_3230_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3230_, 0, v_toSeqLeft_3218_);
v___f_3231_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3231_, 0, v_toSeq_3217_);
if (v_isShared_3222_ == 0)
{
lean_ctor_set(v___x_3221_, 4, v___f_3229_);
lean_ctor_set(v___x_3221_, 3, v___f_3230_);
lean_ctor_set(v___x_3221_, 2, v___f_3231_);
lean_ctor_set(v___x_3221_, 1, v___f_3224_);
lean_ctor_set(v___x_3221_, 0, v___x_3228_);
v___x_3233_ = v___x_3221_;
goto v_reusejp_3232_;
}
else
{
lean_object* v_reuseFailAlloc_3241_; 
v_reuseFailAlloc_3241_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3241_, 0, v___x_3228_);
lean_ctor_set(v_reuseFailAlloc_3241_, 1, v___f_3224_);
lean_ctor_set(v_reuseFailAlloc_3241_, 2, v___f_3231_);
lean_ctor_set(v_reuseFailAlloc_3241_, 3, v___f_3230_);
lean_ctor_set(v_reuseFailAlloc_3241_, 4, v___f_3229_);
v___x_3233_ = v_reuseFailAlloc_3241_;
goto v_reusejp_3232_;
}
v_reusejp_3232_:
{
lean_object* v___x_3235_; 
if (v_isShared_3215_ == 0)
{
lean_ctor_set(v___x_3214_, 1, v___f_3225_);
lean_ctor_set(v___x_3214_, 0, v___x_3233_);
v___x_3235_ = v___x_3214_;
goto v_reusejp_3234_;
}
else
{
lean_object* v_reuseFailAlloc_3240_; 
v_reuseFailAlloc_3240_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3240_, 0, v___x_3233_);
lean_ctor_set(v_reuseFailAlloc_3240_, 1, v___f_3225_);
v___x_3235_ = v_reuseFailAlloc_3240_;
goto v_reusejp_3234_;
}
v_reusejp_3234_:
{
size_t v_sz_3236_; size_t v___x_3237_; lean_object* v___x_118__overap_3238_; lean_object* v___x_3239_; 
v_sz_3236_ = lean_array_size(v_a_3189_);
v___x_3237_ = ((size_t)0ULL);
v___x_118__overap_3238_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_3235_, v___f_3223_, v_sz_3236_, v___x_3237_, v_a_3189_);
lean_inc(v_a_3193_);
lean_inc_ref(v_a_3192_);
lean_inc(v_a_3191_);
lean_inc_ref(v_a_3190_);
v___x_3239_ = lean_apply_5(v___x_118__overap_3238_, v_a_3190_, v_a_3191_, v_a_3192_, v_a_3193_, lean_box(0));
return v___x_3239_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toString___boxed(lean_object* v_00_u03b1_3246_, lean_object* v_inst_3247_, lean_object* v_a_3248_, lean_object* v_a_3249_, lean_object* v_a_3250_, lean_object* v_a_3251_, lean_object* v_a_3252_, lean_object* v_a_3253_){
_start:
{
lean_object* v_res_3254_; 
v_res_3254_ = l_Lean_Compiler_LCNF_Probe_toString(v_00_u03b1_3246_, v_inst_3247_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_3251_, v_a_3252_);
lean_dec(v_a_3252_);
lean_dec_ref(v_a_3251_);
lean_dec(v_a_3250_);
lean_dec_ref(v_a_3249_);
return v_res_3254_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_count___redArg(lean_object* v_data_3255_){
_start:
{
lean_object* v___x_3257_; lean_object* v___x_3258_; lean_object* v___x_3259_; lean_object* v___x_3260_; lean_object* v___x_3261_; 
v___x_3257_ = lean_array_get_size(v_data_3255_);
v___x_3258_ = lean_unsigned_to_nat(1u);
v___x_3259_ = lean_mk_empty_array_with_capacity(v___x_3258_);
v___x_3260_ = lean_array_push(v___x_3259_, v___x_3257_);
v___x_3261_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3261_, 0, v___x_3260_);
return v___x_3261_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_count___redArg___boxed(lean_object* v_data_3262_, lean_object* v_a_3263_){
_start:
{
lean_object* v_res_3264_; 
v_res_3264_ = l_Lean_Compiler_LCNF_Probe_count___redArg(v_data_3262_);
lean_dec_ref(v_data_3262_);
return v_res_3264_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_count(lean_object* v_00_u03b1_3265_, lean_object* v_data_3266_, lean_object* v_a_3267_, lean_object* v_a_3268_, lean_object* v_a_3269_, lean_object* v_a_3270_){
_start:
{
lean_object* v___x_3272_; lean_object* v___x_3273_; lean_object* v___x_3274_; lean_object* v___x_3275_; lean_object* v___x_3276_; 
v___x_3272_ = lean_array_get_size(v_data_3266_);
v___x_3273_ = lean_unsigned_to_nat(1u);
v___x_3274_ = lean_mk_empty_array_with_capacity(v___x_3273_);
v___x_3275_ = lean_array_push(v___x_3274_, v___x_3272_);
v___x_3276_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3276_, 0, v___x_3275_);
return v___x_3276_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_count___boxed(lean_object* v_00_u03b1_3277_, lean_object* v_data_3278_, lean_object* v_a_3279_, lean_object* v_a_3280_, lean_object* v_a_3281_, lean_object* v_a_3282_, lean_object* v_a_3283_){
_start:
{
lean_object* v_res_3284_; 
v_res_3284_ = l_Lean_Compiler_LCNF_Probe_count(v_00_u03b1_3277_, v_data_3278_, v_a_3279_, v_a_3280_, v_a_3281_, v_a_3282_);
lean_dec(v_a_3282_);
lean_dec_ref(v_a_3281_);
lean_dec(v_a_3280_);
lean_dec_ref(v_a_3279_);
lean_dec_ref(v_data_3278_);
return v_res_3284_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sum___redArg(lean_object* v_data_3286_){
_start:
{
lean_object* v___y_3289_; lean_object* v___x_3294_; lean_object* v___x_3295_; lean_object* v___x_3296_; uint8_t v___x_3297_; 
v___x_3294_ = lean_unsigned_to_nat(0u);
v___x_3295_ = lean_array_get_size(v_data_3286_);
v___x_3296_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__9));
v___x_3297_ = lean_nat_dec_lt(v___x_3294_, v___x_3295_);
if (v___x_3297_ == 0)
{
lean_dec_ref(v_data_3286_);
v___y_3289_ = v___x_3294_;
goto v___jp_3288_;
}
else
{
lean_object* v___f_3298_; size_t v___x_3299_; size_t v___x_3300_; lean_object* v___x_3301_; 
v___f_3298_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_sum___redArg___closed__0));
v___x_3299_ = ((size_t)0ULL);
v___x_3300_ = lean_usize_of_nat(v___x_3295_);
v___x_3301_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_3296_, v___f_3298_, v_data_3286_, v___x_3299_, v___x_3300_, v___x_3294_);
v___y_3289_ = v___x_3301_;
goto v___jp_3288_;
}
v___jp_3288_:
{
lean_object* v___x_3290_; lean_object* v___x_3291_; lean_object* v___x_3292_; lean_object* v___x_3293_; 
v___x_3290_ = lean_unsigned_to_nat(1u);
v___x_3291_ = lean_mk_empty_array_with_capacity(v___x_3290_);
v___x_3292_ = lean_array_push(v___x_3291_, v___y_3289_);
v___x_3293_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3293_, 0, v___x_3292_);
return v___x_3293_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sum___redArg___boxed(lean_object* v_data_3302_, lean_object* v_a_3303_){
_start:
{
lean_object* v_res_3304_; 
v_res_3304_ = l_Lean_Compiler_LCNF_Probe_sum___redArg(v_data_3302_);
return v_res_3304_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sum(lean_object* v_data_3305_, lean_object* v_a_3306_, lean_object* v_a_3307_, lean_object* v_a_3308_, lean_object* v_a_3309_){
_start:
{
lean_object* v___y_3312_; lean_object* v___x_3317_; lean_object* v___x_3318_; lean_object* v___x_3319_; uint8_t v___x_3320_; 
v___x_3317_ = lean_unsigned_to_nat(0u);
v___x_3318_ = lean_array_get_size(v_data_3305_);
v___x_3319_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__9));
v___x_3320_ = lean_nat_dec_lt(v___x_3317_, v___x_3318_);
if (v___x_3320_ == 0)
{
lean_dec_ref(v_data_3305_);
v___y_3312_ = v___x_3317_;
goto v___jp_3311_;
}
else
{
lean_object* v___f_3321_; size_t v___x_3322_; size_t v___x_3323_; lean_object* v___x_3324_; 
v___f_3321_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_sum___redArg___closed__0));
v___x_3322_ = ((size_t)0ULL);
v___x_3323_ = lean_usize_of_nat(v___x_3318_);
v___x_3324_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_3319_, v___f_3321_, v_data_3305_, v___x_3322_, v___x_3323_, v___x_3317_);
v___y_3312_ = v___x_3324_;
goto v___jp_3311_;
}
v___jp_3311_:
{
lean_object* v___x_3313_; lean_object* v___x_3314_; lean_object* v___x_3315_; lean_object* v___x_3316_; 
v___x_3313_ = lean_unsigned_to_nat(1u);
v___x_3314_ = lean_mk_empty_array_with_capacity(v___x_3313_);
v___x_3315_ = lean_array_push(v___x_3314_, v___y_3312_);
v___x_3316_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3316_, 0, v___x_3315_);
return v___x_3316_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sum___boxed(lean_object* v_data_3325_, lean_object* v_a_3326_, lean_object* v_a_3327_, lean_object* v_a_3328_, lean_object* v_a_3329_, lean_object* v_a_3330_){
_start:
{
lean_object* v_res_3331_; 
v_res_3331_ = l_Lean_Compiler_LCNF_Probe_sum(v_data_3325_, v_a_3326_, v_a_3327_, v_a_3328_, v_a_3329_);
lean_dec(v_a_3329_);
lean_dec_ref(v_a_3328_);
lean_dec(v_a_3327_);
lean_dec_ref(v_a_3326_);
return v_res_3331_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_tail___redArg(lean_object* v_n_3332_, lean_object* v_data_3333_){
_start:
{
lean_object* v_lower_3336_; lean_object* v_upper_3337_; lean_object* v___x_3341_; lean_object* v___x_3342_; lean_object* v___x_3343_; uint8_t v___x_3344_; 
v___x_3341_ = lean_array_get_size(v_data_3333_);
v___x_3342_ = lean_nat_sub(v___x_3341_, v_n_3332_);
v___x_3343_ = lean_unsigned_to_nat(0u);
v___x_3344_ = lean_nat_dec_le(v___x_3342_, v___x_3343_);
if (v___x_3344_ == 0)
{
v_lower_3336_ = v___x_3342_;
v_upper_3337_ = v___x_3341_;
goto v___jp_3335_;
}
else
{
lean_dec(v___x_3342_);
v_lower_3336_ = v___x_3343_;
v_upper_3337_ = v___x_3341_;
goto v___jp_3335_;
}
v___jp_3335_:
{
lean_object* v___x_3338_; lean_object* v___x_3339_; lean_object* v___x_3340_; 
v___x_3338_ = l_Array_toSubarray___redArg(v_data_3333_, v_lower_3336_, v_upper_3337_);
v___x_3339_ = l_Subarray_copy___redArg(v___x_3338_);
v___x_3340_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3340_, 0, v___x_3339_);
return v___x_3340_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_tail___redArg___boxed(lean_object* v_n_3345_, lean_object* v_data_3346_, lean_object* v_a_3347_){
_start:
{
lean_object* v_res_3348_; 
v_res_3348_ = l_Lean_Compiler_LCNF_Probe_tail___redArg(v_n_3345_, v_data_3346_);
lean_dec(v_n_3345_);
return v_res_3348_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_tail(lean_object* v_00_u03b1_3349_, lean_object* v_n_3350_, lean_object* v_data_3351_, lean_object* v_a_3352_, lean_object* v_a_3353_, lean_object* v_a_3354_, lean_object* v_a_3355_){
_start:
{
lean_object* v_lower_3358_; lean_object* v_upper_3359_; lean_object* v___x_3363_; lean_object* v___x_3364_; lean_object* v___x_3365_; uint8_t v___x_3366_; 
v___x_3363_ = lean_array_get_size(v_data_3351_);
v___x_3364_ = lean_nat_sub(v___x_3363_, v_n_3350_);
v___x_3365_ = lean_unsigned_to_nat(0u);
v___x_3366_ = lean_nat_dec_le(v___x_3364_, v___x_3365_);
if (v___x_3366_ == 0)
{
v_lower_3358_ = v___x_3364_;
v_upper_3359_ = v___x_3363_;
goto v___jp_3357_;
}
else
{
lean_dec(v___x_3364_);
v_lower_3358_ = v___x_3365_;
v_upper_3359_ = v___x_3363_;
goto v___jp_3357_;
}
v___jp_3357_:
{
lean_object* v___x_3360_; lean_object* v___x_3361_; lean_object* v___x_3362_; 
v___x_3360_ = l_Array_toSubarray___redArg(v_data_3351_, v_lower_3358_, v_upper_3359_);
v___x_3361_ = l_Subarray_copy___redArg(v___x_3360_);
v___x_3362_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3362_, 0, v___x_3361_);
return v___x_3362_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_tail___boxed(lean_object* v_00_u03b1_3367_, lean_object* v_n_3368_, lean_object* v_data_3369_, lean_object* v_a_3370_, lean_object* v_a_3371_, lean_object* v_a_3372_, lean_object* v_a_3373_, lean_object* v_a_3374_){
_start:
{
lean_object* v_res_3375_; 
v_res_3375_ = l_Lean_Compiler_LCNF_Probe_tail(v_00_u03b1_3367_, v_n_3368_, v_data_3369_, v_a_3370_, v_a_3371_, v_a_3372_, v_a_3373_);
lean_dec(v_a_3373_);
lean_dec_ref(v_a_3372_);
lean_dec(v_a_3371_);
lean_dec_ref(v_a_3370_);
lean_dec(v_n_3368_);
return v_res_3375_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_head___redArg(lean_object* v_n_3376_, lean_object* v_data_3377_){
_start:
{
lean_object* v___x_3379_; lean_object* v___x_3380_; lean_object* v___x_3381_; lean_object* v___x_3382_; 
v___x_3379_ = lean_unsigned_to_nat(0u);
v___x_3380_ = l_Array_toSubarray___redArg(v_data_3377_, v___x_3379_, v_n_3376_);
v___x_3381_ = l_Subarray_copy___redArg(v___x_3380_);
v___x_3382_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3382_, 0, v___x_3381_);
return v___x_3382_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_head___redArg___boxed(lean_object* v_n_3383_, lean_object* v_data_3384_, lean_object* v_a_3385_){
_start:
{
lean_object* v_res_3386_; 
v_res_3386_ = l_Lean_Compiler_LCNF_Probe_head___redArg(v_n_3383_, v_data_3384_);
return v_res_3386_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_head(lean_object* v_00_u03b1_3387_, lean_object* v_n_3388_, lean_object* v_data_3389_, lean_object* v_a_3390_, lean_object* v_a_3391_, lean_object* v_a_3392_, lean_object* v_a_3393_){
_start:
{
lean_object* v___x_3395_; lean_object* v___x_3396_; lean_object* v___x_3397_; lean_object* v___x_3398_; 
v___x_3395_ = lean_unsigned_to_nat(0u);
v___x_3396_ = l_Array_toSubarray___redArg(v_data_3389_, v___x_3395_, v_n_3388_);
v___x_3397_ = l_Subarray_copy___redArg(v___x_3396_);
v___x_3398_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3398_, 0, v___x_3397_);
return v___x_3398_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_head___boxed(lean_object* v_00_u03b1_3399_, lean_object* v_n_3400_, lean_object* v_data_3401_, lean_object* v_a_3402_, lean_object* v_a_3403_, lean_object* v_a_3404_, lean_object* v_a_3405_, lean_object* v_a_3406_){
_start:
{
lean_object* v_res_3407_; 
v_res_3407_ = l_Lean_Compiler_LCNF_Probe_head(v_00_u03b1_3399_, v_n_3400_, v_data_3401_, v_a_3402_, v_a_3403_, v_a_3404_, v_a_3405_);
lean_dec(v_a_3405_);
lean_dec_ref(v_a_3404_);
lean_dec(v_a_3403_);
lean_dec_ref(v_a_3402_);
return v_res_3407_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0(lean_object* v_probe_3413_, lean_object* v___x_3414_, lean_object* v_inst_3415_, lean_object* v___x_3416_, lean_object* v___x_3417_, lean_object* v_toMonadRef_3418_, lean_object* v___f_3419_, lean_object* v_decls_3420_, lean_object* v___y_3421_, lean_object* v___y_3422_, lean_object* v___y_3423_, lean_object* v___y_3424_){
_start:
{
lean_object* v___x_3426_; 
lean_inc(v___y_3424_);
lean_inc_ref(v___y_3423_);
lean_inc(v___y_3422_);
lean_inc_ref(v___y_3421_);
lean_inc_ref(v_decls_3420_);
v___x_3426_ = lean_apply_6(v_probe_3413_, v_decls_3420_, v___y_3421_, v___y_3422_, v___y_3423_, v___y_3424_, lean_box(0));
if (lean_ptr_tag(v___x_3426_) == 0)
{
lean_object* v_toCold_3427_; lean_object* v_options_3428_; uint8_t v_hasTrace_3429_; 
v_toCold_3427_ = lean_ctor_get(v___y_3423_, 0);
v_options_3428_ = lean_ctor_get(v_toCold_3427_, 2);
v_hasTrace_3429_ = lean_ctor_get_uint8(v_options_3428_, sizeof(void*)*1);
if (v_hasTrace_3429_ == 0)
{
lean_object* v___x_3431_; uint8_t v_isShared_3432_; uint8_t v_isSharedCheck_3436_; 
lean_dec_ref(v___f_3419_);
lean_dec_ref(v_toMonadRef_3418_);
lean_dec_ref(v___x_3417_);
lean_dec_ref(v___x_3416_);
lean_dec_ref(v_inst_3415_);
lean_dec_ref(v___x_3414_);
v_isSharedCheck_3436_ = !lean_is_exclusive(v___x_3426_);
if (v_isSharedCheck_3436_ == 0)
{
lean_object* v_unused_3437_; 
v_unused_3437_ = lean_ctor_get(v___x_3426_, 0);
lean_dec(v_unused_3437_);
v___x_3431_ = v___x_3426_;
v_isShared_3432_ = v_isSharedCheck_3436_;
goto v_resetjp_3430_;
}
else
{
lean_dec(v___x_3426_);
v___x_3431_ = lean_box(0);
v_isShared_3432_ = v_isSharedCheck_3436_;
goto v_resetjp_3430_;
}
v_resetjp_3430_:
{
lean_object* v___x_3434_; 
if (v_isShared_3432_ == 0)
{
lean_ctor_set(v___x_3431_, 0, v_decls_3420_);
v___x_3434_ = v___x_3431_;
goto v_reusejp_3433_;
}
else
{
lean_object* v_reuseFailAlloc_3435_; 
v_reuseFailAlloc_3435_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3435_, 0, v_decls_3420_);
v___x_3434_ = v_reuseFailAlloc_3435_;
goto v_reusejp_3433_;
}
v_reusejp_3433_:
{
return v___x_3434_;
}
}
}
else
{
lean_object* v_a_3438_; lean_object* v___x_3440_; uint8_t v_isShared_3441_; uint8_t v_isSharedCheck_3475_; 
v_a_3438_ = lean_ctor_get(v___x_3426_, 0);
v_isSharedCheck_3475_ = !lean_is_exclusive(v___x_3426_);
if (v_isSharedCheck_3475_ == 0)
{
v___x_3440_ = v___x_3426_;
v_isShared_3441_ = v_isSharedCheck_3475_;
goto v_resetjp_3439_;
}
else
{
lean_inc(v_a_3438_);
lean_dec(v___x_3426_);
v___x_3440_ = lean_box(0);
v_isShared_3441_ = v_isSharedCheck_3475_;
goto v_resetjp_3439_;
}
v_resetjp_3439_:
{
lean_object* v_inheritedTraceOptions_3442_; lean_object* v___x_3443_; lean_object* v___x_3444_; lean_object* v___x_3445_; lean_object* v___x_3446_; uint8_t v___x_3447_; 
v_inheritedTraceOptions_3442_ = lean_ctor_get(v_toCold_3427_, 11);
v___x_3443_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__0));
v___x_3444_ = l_Lean_Name_mkStr2(v___x_3443_, v___x_3414_);
v___x_3445_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__2));
lean_inc(v___x_3444_);
v___x_3446_ = l_Lean_Name_append(v___x_3445_, v___x_3444_);
v___x_3447_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3442_, v_options_3428_, v___x_3446_);
lean_dec(v___x_3446_);
if (v___x_3447_ == 0)
{
lean_object* v___x_3449_; 
lean_dec(v___x_3444_);
lean_dec(v_a_3438_);
lean_dec_ref(v___f_3419_);
lean_dec_ref(v_toMonadRef_3418_);
lean_dec_ref(v___x_3417_);
lean_dec_ref(v___x_3416_);
lean_dec_ref(v_inst_3415_);
if (v_isShared_3441_ == 0)
{
lean_ctor_set(v___x_3440_, 0, v_decls_3420_);
v___x_3449_ = v___x_3440_;
goto v_reusejp_3448_;
}
else
{
lean_object* v_reuseFailAlloc_3450_; 
v_reuseFailAlloc_3450_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3450_, 0, v_decls_3420_);
v___x_3449_ = v_reuseFailAlloc_3450_;
goto v_reusejp_3448_;
}
v_reusejp_3448_:
{
return v___x_3449_;
}
}
else
{
lean_object* v___x_3451_; lean_object* v___x_3452_; lean_object* v___x_3453_; lean_object* v___x_3454_; lean_object* v___x_3455_; lean_object* v___x_3456_; lean_object* v___x_782__overap_3457_; lean_object* v___x_3458_; 
lean_del_object(v___x_3440_);
v___x_3451_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__3));
v___x_3452_ = lean_array_to_list(v_a_3438_);
v___x_3453_ = l_List_toString___redArg(v_inst_3415_, v___x_3452_);
v___x_3454_ = lean_string_append(v___x_3451_, v___x_3453_);
lean_dec_ref(v___x_3453_);
v___x_3455_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3455_, 0, v___x_3454_);
v___x_3456_ = l_Lean_MessageData_ofFormat(v___x_3455_);
v___x_782__overap_3457_ = l_Lean_addTrace___redArg(v___x_3416_, v___x_3417_, v_toMonadRef_3418_, v___f_3419_, v___x_3444_, v___x_3456_);
lean_inc(v___y_3424_);
lean_inc_ref(v___y_3423_);
lean_inc(v___y_3422_);
lean_inc_ref(v___y_3421_);
v___x_3458_ = lean_apply_5(v___x_782__overap_3457_, v___y_3421_, v___y_3422_, v___y_3423_, v___y_3424_, lean_box(0));
if (lean_obj_tag(v___x_3458_) == 0)
{
lean_object* v___x_3460_; uint8_t v_isShared_3461_; uint8_t v_isSharedCheck_3465_; 
v_isSharedCheck_3465_ = !lean_is_exclusive(v___x_3458_);
if (v_isSharedCheck_3465_ == 0)
{
lean_object* v_unused_3466_; 
v_unused_3466_ = lean_ctor_get(v___x_3458_, 0);
lean_dec(v_unused_3466_);
v___x_3460_ = v___x_3458_;
v_isShared_3461_ = v_isSharedCheck_3465_;
goto v_resetjp_3459_;
}
else
{
lean_dec(v___x_3458_);
v___x_3460_ = lean_box(0);
v_isShared_3461_ = v_isSharedCheck_3465_;
goto v_resetjp_3459_;
}
v_resetjp_3459_:
{
lean_object* v___x_3463_; 
if (v_isShared_3461_ == 0)
{
lean_ctor_set(v___x_3460_, 0, v_decls_3420_);
v___x_3463_ = v___x_3460_;
goto v_reusejp_3462_;
}
else
{
lean_object* v_reuseFailAlloc_3464_; 
v_reuseFailAlloc_3464_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3464_, 0, v_decls_3420_);
v___x_3463_ = v_reuseFailAlloc_3464_;
goto v_reusejp_3462_;
}
v_reusejp_3462_:
{
return v___x_3463_;
}
}
}
else
{
lean_object* v_a_3467_; lean_object* v___x_3469_; uint8_t v_isShared_3470_; uint8_t v_isSharedCheck_3474_; 
lean_dec_ref(v_decls_3420_);
v_a_3467_ = lean_ctor_get(v___x_3458_, 0);
v_isSharedCheck_3474_ = !lean_is_exclusive(v___x_3458_);
if (v_isSharedCheck_3474_ == 0)
{
v___x_3469_ = v___x_3458_;
v_isShared_3470_ = v_isSharedCheck_3474_;
goto v_resetjp_3468_;
}
else
{
lean_inc(v_a_3467_);
lean_dec(v___x_3458_);
v___x_3469_ = lean_box(0);
v_isShared_3470_ = v_isSharedCheck_3474_;
goto v_resetjp_3468_;
}
v_resetjp_3468_:
{
lean_object* v___x_3472_; 
if (v_isShared_3470_ == 0)
{
v___x_3472_ = v___x_3469_;
goto v_reusejp_3471_;
}
else
{
lean_object* v_reuseFailAlloc_3473_; 
v_reuseFailAlloc_3473_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3473_, 0, v_a_3467_);
v___x_3472_ = v_reuseFailAlloc_3473_;
goto v_reusejp_3471_;
}
v_reusejp_3471_:
{
return v___x_3472_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3476_; lean_object* v___x_3478_; uint8_t v_isShared_3479_; uint8_t v_isSharedCheck_3483_; 
lean_dec_ref(v_decls_3420_);
lean_dec_ref(v___f_3419_);
lean_dec_ref(v_toMonadRef_3418_);
lean_dec_ref(v___x_3417_);
lean_dec_ref(v___x_3416_);
lean_dec_ref(v_inst_3415_);
lean_dec_ref(v___x_3414_);
v_a_3476_ = lean_ctor_get(v___x_3426_, 0);
v_isSharedCheck_3483_ = !lean_is_exclusive(v___x_3426_);
if (v_isSharedCheck_3483_ == 0)
{
v___x_3478_ = v___x_3426_;
v_isShared_3479_ = v_isSharedCheck_3483_;
goto v_resetjp_3477_;
}
else
{
lean_inc(v_a_3476_);
lean_dec(v___x_3426_);
v___x_3478_ = lean_box(0);
v_isShared_3479_ = v_isSharedCheck_3483_;
goto v_resetjp_3477_;
}
v_resetjp_3477_:
{
lean_object* v___x_3481_; 
if (v_isShared_3479_ == 0)
{
v___x_3481_ = v___x_3478_;
goto v_reusejp_3480_;
}
else
{
lean_object* v_reuseFailAlloc_3482_; 
v_reuseFailAlloc_3482_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3482_, 0, v_a_3476_);
v___x_3481_ = v_reuseFailAlloc_3482_;
goto v_reusejp_3480_;
}
v_reusejp_3480_:
{
return v___x_3481_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___boxed(lean_object* v_probe_3484_, lean_object* v___x_3485_, lean_object* v_inst_3486_, lean_object* v___x_3487_, lean_object* v___x_3488_, lean_object* v_toMonadRef_3489_, lean_object* v___f_3490_, lean_object* v_decls_3491_, lean_object* v___y_3492_, lean_object* v___y_3493_, lean_object* v___y_3494_, lean_object* v___y_3495_, lean_object* v___y_3496_){
_start:
{
lean_object* v_res_3497_; 
v_res_3497_ = l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0(v_probe_3484_, v___x_3485_, v_inst_3486_, v___x_3487_, v___x_3488_, v_toMonadRef_3489_, v___f_3490_, v_decls_3491_, v___y_3492_, v___y_3493_, v___y_3494_, v___y_3495_);
lean_dec(v___y_3495_);
lean_dec_ref(v___y_3494_);
lean_dec(v___y_3493_);
lean_dec_ref(v___y_3492_);
return v_res_3497_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__2(void){
_start:
{
lean_object* v___x_3500_; lean_object* v___x_3501_; lean_object* v___x_3502_; 
v___x_3500_ = l_Lean_Core_instMonadTraceCoreM;
v___x_3501_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__1));
v___x_3502_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___x_3501_, v___x_3500_);
return v___x_3502_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__3(void){
_start:
{
lean_object* v___x_3503_; lean_object* v___f_3504_; lean_object* v___x_3505_; 
v___x_3503_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__2, &l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__2_once, _init_l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__2);
v___f_3504_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__0));
v___x_3505_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___f_3504_, v___x_3503_);
return v___x_3505_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__6(void){
_start:
{
lean_object* v___x_3508_; lean_object* v___x_3509_; lean_object* v___x_3510_; lean_object* v___x_3511_; 
v___x_3508_ = l_Lean_Core_instMonadQuotationCoreM;
v___x_3509_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__1));
v___x_3510_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__5));
v___x_3511_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_3510_, v___x_3509_, v___x_3508_);
return v___x_3511_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__7(void){
_start:
{
lean_object* v___x_3512_; lean_object* v___f_3513_; lean_object* v___f_3514_; lean_object* v___x_3515_; 
v___x_3512_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__6, &l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__6_once, _init_l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__6);
v___f_3513_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__0));
v___f_3514_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__4));
v___x_3515_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_3514_, v___f_3513_, v___x_3512_);
return v___x_3515_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg(lean_object* v_inst_3520_, uint8_t v_phase_3521_, lean_object* v_probe_3522_){
_start:
{
lean_object* v___x_3523_; lean_object* v_toApplicative_3524_; lean_object* v_toFunctor_3525_; lean_object* v_toSeq_3526_; lean_object* v_toSeqLeft_3527_; lean_object* v_toSeqRight_3528_; lean_object* v___f_3529_; lean_object* v___f_3530_; lean_object* v___f_3531_; lean_object* v___f_3532_; lean_object* v___x_3533_; lean_object* v___f_3534_; lean_object* v___f_3535_; lean_object* v___f_3536_; lean_object* v___x_3537_; lean_object* v___x_3538_; lean_object* v___x_3539_; lean_object* v_toApplicative_3540_; lean_object* v___x_3542_; uint8_t v_isShared_3543_; uint8_t v_isSharedCheck_3577_; 
v___x_3523_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1, &l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1);
v_toApplicative_3524_ = lean_ctor_get(v___x_3523_, 0);
v_toFunctor_3525_ = lean_ctor_get(v_toApplicative_3524_, 0);
v_toSeq_3526_ = lean_ctor_get(v_toApplicative_3524_, 2);
v_toSeqLeft_3527_ = lean_ctor_get(v_toApplicative_3524_, 3);
v_toSeqRight_3528_ = lean_ctor_get(v_toApplicative_3524_, 4);
v___f_3529_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__2));
v___f_3530_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_3525_, 2);
v___f_3531_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3531_, 0, v_toFunctor_3525_);
v___f_3532_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3532_, 0, v_toFunctor_3525_);
v___x_3533_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3533_, 0, v___f_3531_);
lean_ctor_set(v___x_3533_, 1, v___f_3532_);
lean_inc(v_toSeqRight_3528_);
v___f_3534_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3534_, 0, v_toSeqRight_3528_);
lean_inc(v_toSeqLeft_3527_);
v___f_3535_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3535_, 0, v_toSeqLeft_3527_);
lean_inc(v_toSeq_3526_);
v___f_3536_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3536_, 0, v_toSeq_3526_);
v___x_3537_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3537_, 0, v___x_3533_);
lean_ctor_set(v___x_3537_, 1, v___f_3529_);
lean_ctor_set(v___x_3537_, 2, v___f_3536_);
lean_ctor_set(v___x_3537_, 3, v___f_3535_);
lean_ctor_set(v___x_3537_, 4, v___f_3534_);
v___x_3538_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3538_, 0, v___x_3537_);
lean_ctor_set(v___x_3538_, 1, v___f_3530_);
v___x_3539_ = l_StateRefT_x27_instMonad___redArg(v___x_3538_);
v_toApplicative_3540_ = lean_ctor_get(v___x_3539_, 0);
v_isSharedCheck_3577_ = !lean_is_exclusive(v___x_3539_);
if (v_isSharedCheck_3577_ == 0)
{
lean_object* v_unused_3578_; 
v_unused_3578_ = lean_ctor_get(v___x_3539_, 1);
lean_dec(v_unused_3578_);
v___x_3542_ = v___x_3539_;
v_isShared_3543_ = v_isSharedCheck_3577_;
goto v_resetjp_3541_;
}
else
{
lean_inc(v_toApplicative_3540_);
lean_dec(v___x_3539_);
v___x_3542_ = lean_box(0);
v_isShared_3543_ = v_isSharedCheck_3577_;
goto v_resetjp_3541_;
}
v_resetjp_3541_:
{
lean_object* v_toFunctor_3544_; lean_object* v_toSeq_3545_; lean_object* v_toSeqLeft_3546_; lean_object* v_toSeqRight_3547_; lean_object* v___x_3549_; uint8_t v_isShared_3550_; uint8_t v_isSharedCheck_3575_; 
v_toFunctor_3544_ = lean_ctor_get(v_toApplicative_3540_, 0);
v_toSeq_3545_ = lean_ctor_get(v_toApplicative_3540_, 2);
v_toSeqLeft_3546_ = lean_ctor_get(v_toApplicative_3540_, 3);
v_toSeqRight_3547_ = lean_ctor_get(v_toApplicative_3540_, 4);
v_isSharedCheck_3575_ = !lean_is_exclusive(v_toApplicative_3540_);
if (v_isSharedCheck_3575_ == 0)
{
lean_object* v_unused_3576_; 
v_unused_3576_ = lean_ctor_get(v_toApplicative_3540_, 1);
lean_dec(v_unused_3576_);
v___x_3549_ = v_toApplicative_3540_;
v_isShared_3550_ = v_isSharedCheck_3575_;
goto v_resetjp_3548_;
}
else
{
lean_inc(v_toSeqRight_3547_);
lean_inc(v_toSeqLeft_3546_);
lean_inc(v_toSeq_3545_);
lean_inc(v_toFunctor_3544_);
lean_dec(v_toApplicative_3540_);
v___x_3549_ = lean_box(0);
v_isShared_3550_ = v_isSharedCheck_3575_;
goto v_resetjp_3548_;
}
v_resetjp_3548_:
{
lean_object* v___f_3551_; lean_object* v___f_3552_; lean_object* v___f_3553_; lean_object* v___f_3554_; lean_object* v___x_3555_; lean_object* v___f_3556_; lean_object* v___f_3557_; lean_object* v___f_3558_; lean_object* v___x_3560_; 
v___f_3551_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__4));
v___f_3552_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__5));
lean_inc_ref(v_toFunctor_3544_);
v___f_3553_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3553_, 0, v_toFunctor_3544_);
v___f_3554_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3554_, 0, v_toFunctor_3544_);
v___x_3555_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3555_, 0, v___f_3553_);
lean_ctor_set(v___x_3555_, 1, v___f_3554_);
v___f_3556_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3556_, 0, v_toSeqRight_3547_);
v___f_3557_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3557_, 0, v_toSeqLeft_3546_);
v___f_3558_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3558_, 0, v_toSeq_3545_);
if (v_isShared_3550_ == 0)
{
lean_ctor_set(v___x_3549_, 4, v___f_3556_);
lean_ctor_set(v___x_3549_, 3, v___f_3557_);
lean_ctor_set(v___x_3549_, 2, v___f_3558_);
lean_ctor_set(v___x_3549_, 1, v___f_3551_);
lean_ctor_set(v___x_3549_, 0, v___x_3555_);
v___x_3560_ = v___x_3549_;
goto v_reusejp_3559_;
}
else
{
lean_object* v_reuseFailAlloc_3574_; 
v_reuseFailAlloc_3574_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3574_, 0, v___x_3555_);
lean_ctor_set(v_reuseFailAlloc_3574_, 1, v___f_3551_);
lean_ctor_set(v_reuseFailAlloc_3574_, 2, v___f_3558_);
lean_ctor_set(v_reuseFailAlloc_3574_, 3, v___f_3557_);
lean_ctor_set(v_reuseFailAlloc_3574_, 4, v___f_3556_);
v___x_3560_ = v_reuseFailAlloc_3574_;
goto v_reusejp_3559_;
}
v_reusejp_3559_:
{
lean_object* v___x_3562_; 
if (v_isShared_3543_ == 0)
{
lean_ctor_set(v___x_3542_, 1, v___f_3552_);
lean_ctor_set(v___x_3542_, 0, v___x_3560_);
v___x_3562_ = v___x_3542_;
goto v_reusejp_3561_;
}
else
{
lean_object* v_reuseFailAlloc_3573_; 
v_reuseFailAlloc_3573_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3573_, 0, v___x_3560_);
lean_ctor_set(v_reuseFailAlloc_3573_, 1, v___f_3552_);
v___x_3562_ = v_reuseFailAlloc_3573_;
goto v_reusejp_3561_;
}
v_reusejp_3561_:
{
lean_object* v___x_3563_; lean_object* v___x_3564_; lean_object* v_toMonadRef_3565_; lean_object* v___f_3566_; lean_object* v___x_3567_; uint8_t v___x_3568_; lean_object* v___x_3569_; lean_object* v___f_3570_; lean_object* v___x_3571_; lean_object* v___x_3572_; 
v___x_3563_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__3, &l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__3_once, _init_l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__3);
v___x_3564_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__7, &l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__7_once, _init_l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__7);
v_toMonadRef_3565_ = lean_ctor_get(v___x_3564_, 0);
v___f_3566_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__8));
v___x_3567_ = lean_unsigned_to_nat(0u);
v___x_3568_ = 0;
v___x_3569_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__9));
lean_inc_ref(v_toMonadRef_3565_);
v___f_3570_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___boxed), 13, 7);
lean_closure_set(v___f_3570_, 0, v_probe_3522_);
lean_closure_set(v___f_3570_, 1, v___x_3569_);
lean_closure_set(v___f_3570_, 2, v_inst_3520_);
lean_closure_set(v___f_3570_, 3, v___x_3562_);
lean_closure_set(v___f_3570_, 4, v___x_3563_);
lean_closure_set(v___f_3570_, 5, v_toMonadRef_3565_);
lean_closure_set(v___f_3570_, 6, v___f_3566_);
v___x_3571_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__10));
v___x_3572_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_3572_, 0, v___x_3567_);
lean_ctor_set(v___x_3572_, 1, v___x_3571_);
lean_ctor_set(v___x_3572_, 2, v___f_3570_);
lean_ctor_set_uint8(v___x_3572_, sizeof(void*)*3, v_phase_3521_);
lean_ctor_set_uint8(v___x_3572_, sizeof(void*)*3 + 1, v_phase_3521_);
lean_ctor_set_uint8(v___x_3572_, sizeof(void*)*3 + 2, v___x_3568_);
return v___x_3572_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___boxed(lean_object* v_inst_3579_, lean_object* v_phase_3580_, lean_object* v_probe_3581_){
_start:
{
uint8_t v_phase_boxed_3582_; lean_object* v_res_3583_; 
v_phase_boxed_3582_ = lean_unbox(v_phase_3580_);
v_res_3583_ = l_Lean_Compiler_LCNF_Probe_toPass___redArg(v_inst_3579_, v_phase_boxed_3582_, v_probe_3581_);
return v_res_3583_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toPass(lean_object* v_00_u03b2_3584_, lean_object* v_inst_3585_, uint8_t v_phase_3586_, lean_object* v_probe_3587_){
_start:
{
lean_object* v___x_3588_; 
v___x_3588_ = l_Lean_Compiler_LCNF_Probe_toPass___redArg(v_inst_3585_, v_phase_3586_, v_probe_3587_);
return v___x_3588_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toPass___boxed(lean_object* v_00_u03b2_3589_, lean_object* v_inst_3590_, lean_object* v_phase_3591_, lean_object* v_probe_3592_){
_start:
{
uint8_t v_phase_boxed_3593_; lean_object* v_res_3594_; 
v_phase_boxed_3593_ = lean_unbox(v_phase_3591_);
v_res_3594_ = l_Lean_Compiler_LCNF_Probe_toPass(v_00_u03b2_3589_, v_inst_3590_, v_phase_boxed_3593_, v_probe_3592_);
return v_res_3594_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__24_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3653_; lean_object* v___x_3654_; lean_object* v___x_3655_; 
v___x_3653_ = lean_unsigned_to_nat(4008565020u);
v___x_3654_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__23_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_));
v___x_3655_ = l_Lean_Name_num___override(v___x_3654_, v___x_3653_);
return v___x_3655_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__26_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3657_; lean_object* v___x_3658_; lean_object* v___x_3659_; 
v___x_3657_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__25_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_));
v___x_3658_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__24_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__24_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__24_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_);
v___x_3659_ = l_Lean_Name_str___override(v___x_3658_, v___x_3657_);
return v___x_3659_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__28_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3661_; lean_object* v___x_3662_; lean_object* v___x_3663_; 
v___x_3661_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__27_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_));
v___x_3662_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__26_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__26_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__26_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_);
v___x_3663_ = l_Lean_Name_str___override(v___x_3662_, v___x_3661_);
return v___x_3663_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__29_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3664_; lean_object* v___x_3665_; lean_object* v___x_3666_; 
v___x_3664_ = lean_unsigned_to_nat(2u);
v___x_3665_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__28_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__28_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__28_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_);
v___x_3666_ = l_Lean_Name_num___override(v___x_3665_, v___x_3664_);
return v___x_3666_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3668_; uint8_t v___x_3669_; lean_object* v___x_3670_; lean_object* v___x_3671_; 
v___x_3668_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__0_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_));
v___x_3669_ = 1;
v___x_3670_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__29_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__29_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__29_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_);
v___x_3671_ = l_Lean_registerTraceClass(v___x_3668_, v___x_3669_, v___x_3670_);
return v___x_3671_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2____boxed(lean_object* v_a_3672_){
_start:
{
lean_object* v_res_3673_; 
v_res_3673_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_();
return v_res_3673_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_PhaseExt(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_Probing(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_PhaseExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_Probing(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_PhaseExt(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_Probing(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_PhaseExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Probing(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_Probing(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_Probing(builtin);
}
#ifdef __cplusplus
}
#endif
