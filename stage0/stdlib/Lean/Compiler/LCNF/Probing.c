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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
case 14:
{
lean_object* v_k_871_; 
v_k_871_ = lean_ctor_get(v_c_817_, 3);
lean_inc_ref(v_k_871_);
lean_dec_ref_known(v_c_817_, 4);
v_c_817_ = v_k_871_;
goto _start;
}
default: 
{
lean_object* v___x_873_; lean_object* v___x_874_; 
lean_dec_ref(v_c_817_);
v___x_873_ = lean_box(0);
v___x_874_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_874_, 0, v___x_873_);
return v___x_874_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go_spec__0(uint8_t v_pu_875_, lean_object* v_as_876_, size_t v_i_877_, size_t v_stop_878_, lean_object* v_b_879_, lean_object* v___y_880_, lean_object* v___y_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_){
_start:
{
lean_object* v___y_887_; uint8_t v___x_893_; 
v___x_893_ = lean_usize_dec_eq(v_i_877_, v_stop_878_);
if (v___x_893_ == 0)
{
lean_object* v___x_894_; 
v___x_894_ = lean_array_uget_borrowed(v_as_876_, v_i_877_);
switch(lean_obj_tag(v___x_894_))
{
case 0:
{
lean_object* v_code_895_; 
v_code_895_ = lean_ctor_get(v___x_894_, 2);
lean_inc_ref(v_code_895_);
v___y_887_ = v_code_895_;
goto v___jp_886_;
}
case 1:
{
lean_object* v_code_896_; 
v_code_896_ = lean_ctor_get(v___x_894_, 1);
lean_inc_ref(v_code_896_);
v___y_887_ = v_code_896_;
goto v___jp_886_;
}
case 2:
{
lean_object* v_code_897_; 
v_code_897_ = lean_ctor_get(v___x_894_, 0);
lean_inc_ref(v_code_897_);
v___y_887_ = v_code_897_;
goto v___jp_886_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_898_; 
v___x_898_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_898_, 0, v_b_879_);
return v___x_898_;
}
v___jp_886_:
{
lean_object* v___x_888_; 
v___x_888_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go(v_pu_875_, v___y_887_, v___y_880_, v___y_881_, v___y_882_, v___y_883_, v___y_884_);
if (lean_ptr_tag(v___x_888_) == 0)
{
lean_object* v_a_889_; size_t v___x_890_; size_t v___x_891_; 
v_a_889_ = lean_ctor_get(v___x_888_, 0);
lean_inc(v_a_889_);
lean_dec_ref_known(v___x_888_, 1);
v___x_890_ = ((size_t)1ULL);
v___x_891_ = lean_usize_add(v_i_877_, v___x_890_);
v_i_877_ = v___x_891_;
v_b_879_ = v_a_889_;
goto _start;
}
else
{
return v___x_888_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go_spec__0___boxed(lean_object* v_pu_899_, lean_object* v_as_900_, lean_object* v_i_901_, lean_object* v_stop_902_, lean_object* v_b_903_, lean_object* v___y_904_, lean_object* v___y_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_){
_start:
{
uint8_t v_pu_boxed_910_; size_t v_i_boxed_911_; size_t v_stop_boxed_912_; lean_object* v_res_913_; 
v_pu_boxed_910_ = lean_unbox(v_pu_899_);
v_i_boxed_911_ = lean_unbox_usize(v_i_901_);
lean_dec(v_i_901_);
v_stop_boxed_912_ = lean_unbox_usize(v_stop_902_);
lean_dec(v_stop_902_);
v_res_913_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go_spec__0(v_pu_boxed_910_, v_as_900_, v_i_boxed_911_, v_stop_boxed_912_, v_b_903_, v___y_904_, v___y_905_, v___y_906_, v___y_907_, v___y_908_);
lean_dec(v___y_908_);
lean_dec_ref(v___y_907_);
lean_dec(v___y_906_);
lean_dec_ref(v___y_905_);
lean_dec(v___y_904_);
lean_dec_ref(v_as_900_);
return v_res_913_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go___boxed(lean_object* v_pu_914_, lean_object* v_c_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_, lean_object* v_a_919_, lean_object* v_a_920_, lean_object* v_a_921_){
_start:
{
uint8_t v_pu_boxed_922_; lean_object* v_res_923_; 
v_pu_boxed_922_ = lean_unbox(v_pu_914_);
v_res_923_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go(v_pu_boxed_922_, v_c_915_, v_a_916_, v_a_917_, v_a_918_, v_a_919_, v_a_920_);
lean_dec(v_a_920_);
lean_dec_ref(v_a_919_);
lean_dec(v_a_918_);
lean_dec_ref(v_a_917_);
lean_dec(v_a_916_);
return v_res_923_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0___redArg(lean_object* v_f_924_, lean_object* v_v_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_){
_start:
{
if (lean_ptr_tag(v_v_925_) == 0)
{
lean_object* v_code_932_; lean_object* v___x_933_; 
v_code_932_ = lean_ctor_get(v_v_925_, 0);
lean_inc_ref(v_code_932_);
lean_dec_ref_known(v_v_925_, 1);
lean_inc(v___y_930_);
lean_inc_ref(v___y_929_);
lean_inc(v___y_928_);
lean_inc_ref(v___y_927_);
lean_inc(v___y_926_);
v___x_933_ = lean_apply_7(v_f_924_, v_code_932_, v___y_926_, v___y_927_, v___y_928_, v___y_929_, v___y_930_, lean_box(0));
return v___x_933_;
}
else
{
lean_object* v___x_935_; uint8_t v_isShared_936_; uint8_t v_isSharedCheck_941_; 
lean_dec_ref(v_f_924_);
v_isSharedCheck_941_ = !lean_is_exclusive(v_v_925_);
if (v_isSharedCheck_941_ == 0)
{
lean_object* v_unused_942_; 
v_unused_942_ = lean_ctor_get(v_v_925_, 0);
lean_dec(v_unused_942_);
v___x_935_ = v_v_925_;
v_isShared_936_ = v_isSharedCheck_941_;
goto v_resetjp_934_;
}
else
{
lean_dec(v_v_925_);
v___x_935_ = lean_box(0);
v_isShared_936_ = v_isSharedCheck_941_;
goto v_resetjp_934_;
}
v_resetjp_934_:
{
lean_object* v___x_937_; lean_object* v___x_939_; 
v___x_937_ = lean_box(0);
if (v_isShared_936_ == 0)
{
lean_ctor_set_tag(v___x_935_, 0);
lean_ctor_set(v___x_935_, 0, v___x_937_);
v___x_939_ = v___x_935_;
goto v_reusejp_938_;
}
else
{
lean_object* v_reuseFailAlloc_940_; 
v_reuseFailAlloc_940_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_940_, 0, v___x_937_);
v___x_939_ = v_reuseFailAlloc_940_;
goto v_reusejp_938_;
}
v_reusejp_938_:
{
return v___x_939_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0___redArg___boxed(lean_object* v_f_943_, lean_object* v_v_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_, lean_object* v___y_949_, lean_object* v___y_950_){
_start:
{
lean_object* v_res_951_; 
v_res_951_ = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0___redArg(v_f_943_, v_v_944_, v___y_945_, v___y_946_, v___y_947_, v___y_948_, v___y_949_);
lean_dec(v___y_949_);
lean_dec_ref(v___y_948_);
lean_dec(v___y_947_);
lean_dec_ref(v___y_946_);
lean_dec(v___y_945_);
return v_res_951_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0(uint8_t v_pu_952_, lean_object* v_f_953_, lean_object* v_v_954_, lean_object* v___y_955_, lean_object* v___y_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_){
_start:
{
lean_object* v___x_961_; 
v___x_961_ = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0___redArg(v_f_953_, v_v_954_, v___y_955_, v___y_956_, v___y_957_, v___y_958_, v___y_959_);
return v___x_961_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0___boxed(lean_object* v_pu_962_, lean_object* v_f_963_, lean_object* v_v_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_){
_start:
{
uint8_t v_pu_boxed_971_; lean_object* v_res_972_; 
v_pu_boxed_971_ = lean_unbox(v_pu_962_);
v_res_972_ = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0(v_pu_boxed_971_, v_f_963_, v_v_964_, v___y_965_, v___y_966_, v___y_967_, v___y_968_, v___y_969_);
lean_dec(v___y_969_);
lean_dec_ref(v___y_968_);
lean_dec(v___y_967_);
lean_dec_ref(v___y_966_);
lean_dec(v___y_965_);
return v_res_972_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__1(uint8_t v_pu_973_, lean_object* v_as_974_, size_t v_i_975_, size_t v_stop_976_, lean_object* v_b_977_, lean_object* v___y_978_, lean_object* v___y_979_, lean_object* v___y_980_, lean_object* v___y_981_, lean_object* v___y_982_){
_start:
{
uint8_t v___x_984_; 
v___x_984_ = lean_usize_dec_eq(v_i_975_, v_stop_976_);
if (v___x_984_ == 0)
{
lean_object* v___x_985_; lean_object* v_value_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; 
v___x_985_ = lean_array_uget_borrowed(v_as_974_, v_i_975_);
v_value_986_ = lean_ctor_get(v___x_985_, 1);
v___x_987_ = lean_box(v_pu_973_);
v___x_988_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go___boxed), 8, 1);
lean_closure_set(v___x_988_, 0, v___x_987_);
lean_inc_ref(v_value_986_);
v___x_989_ = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0___redArg(v___x_988_, v_value_986_, v___y_978_, v___y_979_, v___y_980_, v___y_981_, v___y_982_);
if (lean_ptr_tag(v___x_989_) == 0)
{
lean_object* v_a_990_; size_t v___x_991_; size_t v___x_992_; 
v_a_990_ = lean_ctor_get(v___x_989_, 0);
lean_inc(v_a_990_);
lean_dec_ref_known(v___x_989_, 1);
v___x_991_ = ((size_t)1ULL);
v___x_992_ = lean_usize_add(v_i_975_, v___x_991_);
v_i_975_ = v___x_992_;
v_b_977_ = v_a_990_;
goto _start;
}
else
{
return v___x_989_;
}
}
else
{
lean_object* v___x_994_; 
v___x_994_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_994_, 0, v_b_977_);
return v___x_994_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__1___boxed(lean_object* v_pu_995_, lean_object* v_as_996_, lean_object* v_i_997_, lean_object* v_stop_998_, lean_object* v_b_999_, lean_object* v___y_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_){
_start:
{
uint8_t v_pu_boxed_1006_; size_t v_i_boxed_1007_; size_t v_stop_boxed_1008_; lean_object* v_res_1009_; 
v_pu_boxed_1006_ = lean_unbox(v_pu_995_);
v_i_boxed_1007_ = lean_unbox_usize(v_i_997_);
lean_dec(v_i_997_);
v_stop_boxed_1008_ = lean_unbox_usize(v_stop_998_);
lean_dec(v_stop_998_);
v_res_1009_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__1(v_pu_boxed_1006_, v_as_996_, v_i_boxed_1007_, v_stop_boxed_1008_, v_b_999_, v___y_1000_, v___y_1001_, v___y_1002_, v___y_1003_, v___y_1004_);
lean_dec(v___y_1004_);
lean_dec_ref(v___y_1003_);
lean_dec(v___y_1002_);
lean_dec_ref(v___y_1001_);
lean_dec(v___y_1000_);
lean_dec_ref(v_as_996_);
return v_res_1009_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start(uint8_t v_pu_1010_, lean_object* v_decls_1011_, lean_object* v_a_1012_, lean_object* v_a_1013_, lean_object* v_a_1014_, lean_object* v_a_1015_, lean_object* v_a_1016_){
_start:
{
lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; uint8_t v___x_1021_; 
v___x_1018_ = lean_unsigned_to_nat(0u);
v___x_1019_ = lean_array_get_size(v_decls_1011_);
v___x_1020_ = lean_box(0);
v___x_1021_ = lean_nat_dec_lt(v___x_1018_, v___x_1019_);
if (v___x_1021_ == 0)
{
lean_object* v___x_1022_; 
v___x_1022_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1022_, 0, v___x_1020_);
return v___x_1022_;
}
else
{
size_t v___x_1023_; size_t v___x_1024_; lean_object* v___x_1025_; 
v___x_1023_ = ((size_t)0ULL);
v___x_1024_ = lean_usize_of_nat(v___x_1019_);
v___x_1025_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__1(v_pu_1010_, v_decls_1011_, v___x_1023_, v___x_1024_, v___x_1020_, v_a_1012_, v_a_1013_, v_a_1014_, v_a_1015_, v_a_1016_);
return v___x_1025_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start___boxed(lean_object* v_pu_1026_, lean_object* v_decls_1027_, lean_object* v_a_1028_, lean_object* v_a_1029_, lean_object* v_a_1030_, lean_object* v_a_1031_, lean_object* v_a_1032_, lean_object* v_a_1033_){
_start:
{
uint8_t v_pu_boxed_1034_; lean_object* v_res_1035_; 
v_pu_boxed_1034_ = lean_unbox(v_pu_1026_);
v_res_1035_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start(v_pu_boxed_1034_, v_decls_1027_, v_a_1028_, v_a_1029_, v_a_1030_, v_a_1031_, v_a_1032_);
lean_dec(v_a_1032_);
lean_dec_ref(v_a_1031_);
lean_dec(v_a_1030_);
lean_dec_ref(v_a_1029_);
lean_dec(v_a_1028_);
lean_dec_ref(v_decls_1027_);
return v_res_1035_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_getLetValues(uint8_t v_pu_1038_, lean_object* v_decls_1039_, lean_object* v_a_1040_, lean_object* v_a_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_){
_start:
{
lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; 
v___x_1045_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_getLetValues___closed__0));
v___x_1046_ = lean_st_mk_ref(v___x_1045_);
v___x_1047_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start(v_pu_1038_, v_decls_1039_, v___x_1046_, v_a_1040_, v_a_1041_, v_a_1042_, v_a_1043_);
if (lean_ptr_tag(v___x_1047_) == 0)
{
lean_object* v___x_1049_; uint8_t v_isShared_1050_; uint8_t v_isSharedCheck_1055_; 
v_isSharedCheck_1055_ = !lean_is_exclusive(v___x_1047_);
if (v_isSharedCheck_1055_ == 0)
{
lean_object* v_unused_1056_; 
v_unused_1056_ = lean_ctor_get(v___x_1047_, 0);
lean_dec(v_unused_1056_);
v___x_1049_ = v___x_1047_;
v_isShared_1050_ = v_isSharedCheck_1055_;
goto v_resetjp_1048_;
}
else
{
lean_dec(v___x_1047_);
v___x_1049_ = lean_box(0);
v_isShared_1050_ = v_isSharedCheck_1055_;
goto v_resetjp_1048_;
}
v_resetjp_1048_:
{
lean_object* v___x_1051_; lean_object* v___x_1053_; 
v___x_1051_ = lean_st_ref_get(v___x_1046_);
lean_dec(v___x_1046_);
if (v_isShared_1050_ == 0)
{
lean_ctor_set(v___x_1049_, 0, v___x_1051_);
v___x_1053_ = v___x_1049_;
goto v_reusejp_1052_;
}
else
{
lean_object* v_reuseFailAlloc_1054_; 
v_reuseFailAlloc_1054_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1054_, 0, v___x_1051_);
v___x_1053_ = v_reuseFailAlloc_1054_;
goto v_reusejp_1052_;
}
v_reusejp_1052_:
{
return v___x_1053_;
}
}
}
else
{
lean_object* v_a_1057_; lean_object* v___x_1059_; uint8_t v_isShared_1060_; uint8_t v_isSharedCheck_1064_; 
lean_dec(v___x_1046_);
v_a_1057_ = lean_ctor_get(v___x_1047_, 0);
v_isSharedCheck_1064_ = !lean_is_exclusive(v___x_1047_);
if (v_isSharedCheck_1064_ == 0)
{
v___x_1059_ = v___x_1047_;
v_isShared_1060_ = v_isSharedCheck_1064_;
goto v_resetjp_1058_;
}
else
{
lean_inc(v_a_1057_);
lean_dec(v___x_1047_);
v___x_1059_ = lean_box(0);
v_isShared_1060_ = v_isSharedCheck_1064_;
goto v_resetjp_1058_;
}
v_resetjp_1058_:
{
lean_object* v___x_1062_; 
if (v_isShared_1060_ == 0)
{
v___x_1062_ = v___x_1059_;
goto v_reusejp_1061_;
}
else
{
lean_object* v_reuseFailAlloc_1063_; 
v_reuseFailAlloc_1063_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1063_, 0, v_a_1057_);
v___x_1062_ = v_reuseFailAlloc_1063_;
goto v_reusejp_1061_;
}
v_reusejp_1061_:
{
return v___x_1062_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_getLetValues___boxed(lean_object* v_pu_1065_, lean_object* v_decls_1066_, lean_object* v_a_1067_, lean_object* v_a_1068_, lean_object* v_a_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_){
_start:
{
uint8_t v_pu_boxed_1072_; lean_object* v_res_1073_; 
v_pu_boxed_1072_ = lean_unbox(v_pu_1065_);
v_res_1073_ = l_Lean_Compiler_LCNF_Probe_getLetValues(v_pu_boxed_1072_, v_decls_1066_, v_a_1067_, v_a_1068_, v_a_1069_, v_a_1070_);
lean_dec(v_a_1070_);
lean_dec_ref(v_a_1069_);
lean_dec(v_a_1068_);
lean_dec_ref(v_a_1067_);
lean_dec_ref(v_decls_1066_);
return v_res_1073_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go(uint8_t v_pu_1074_, lean_object* v_code_1075_, lean_object* v_a_1076_, lean_object* v_a_1077_, lean_object* v_a_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_){
_start:
{
switch(lean_ptr_tag(v_code_1075_))
{
case 0:
{
lean_object* v_k_1082_; 
v_k_1082_ = lean_ctor_get(v_code_1075_, 1);
lean_inc_ref(v_k_1082_);
lean_dec_ref_known(v_code_1075_, 2);
v_code_1075_ = v_k_1082_;
goto _start;
}
case 1:
{
lean_object* v_decl_1084_; lean_object* v_k_1085_; lean_object* v_value_1086_; lean_object* v___x_1087_; 
v_decl_1084_ = lean_ctor_get(v_code_1075_, 0);
lean_inc_ref(v_decl_1084_);
v_k_1085_ = lean_ctor_get(v_code_1075_, 1);
lean_inc_ref(v_k_1085_);
lean_dec_ref_known(v_code_1075_, 2);
v_value_1086_ = lean_ctor_get(v_decl_1084_, 4);
lean_inc_ref(v_value_1086_);
lean_dec_ref(v_decl_1084_);
v___x_1087_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go(v_pu_1074_, v_value_1086_, v_a_1076_, v_a_1077_, v_a_1078_, v_a_1079_, v_a_1080_);
if (lean_ptr_tag(v___x_1087_) == 0)
{
lean_dec_ref_known(v___x_1087_, 1);
v_code_1075_ = v_k_1085_;
goto _start;
}
else
{
lean_dec_ref(v_k_1085_);
return v___x_1087_;
}
}
case 2:
{
lean_object* v_decl_1089_; lean_object* v_k_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v_value_1094_; lean_object* v___x_1095_; 
v_decl_1089_ = lean_ctor_get(v_code_1075_, 0);
lean_inc_ref_n(v_decl_1089_, 2);
v_k_1090_ = lean_ctor_get(v_code_1075_, 1);
lean_inc_ref(v_k_1090_);
lean_dec_ref_known(v_code_1075_, 2);
v___x_1091_ = lean_st_ref_take(v_a_1076_);
v___x_1092_ = lean_array_push(v___x_1091_, v_decl_1089_);
v___x_1093_ = lean_st_ref_put(v_a_1076_, v___x_1092_);
v_value_1094_ = lean_ctor_get(v_decl_1089_, 4);
lean_inc_ref(v_value_1094_);
lean_dec_ref(v_decl_1089_);
v___x_1095_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go(v_pu_1074_, v_value_1094_, v_a_1076_, v_a_1077_, v_a_1078_, v_a_1079_, v_a_1080_);
if (lean_ptr_tag(v___x_1095_) == 0)
{
lean_dec_ref_known(v___x_1095_, 1);
v_code_1075_ = v_k_1090_;
goto _start;
}
else
{
lean_dec_ref(v_k_1090_);
return v___x_1095_;
}
}
case 4:
{
lean_object* v_cases_1097_; lean_object* v___x_1099_; uint8_t v_isShared_1100_; uint8_t v_isSharedCheck_1112_; 
v_cases_1097_ = lean_ctor_get(v_code_1075_, 0);
v_isSharedCheck_1112_ = !lean_is_exclusive(v_code_1075_);
if (v_isSharedCheck_1112_ == 0)
{
v___x_1099_ = v_code_1075_;
v_isShared_1100_ = v_isSharedCheck_1112_;
goto v_resetjp_1098_;
}
else
{
lean_inc(v_cases_1097_);
lean_dec(v_code_1075_);
v___x_1099_ = lean_box(0);
v_isShared_1100_ = v_isSharedCheck_1112_;
goto v_resetjp_1098_;
}
v_resetjp_1098_:
{
lean_object* v_alts_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; uint8_t v___x_1105_; 
v_alts_1101_ = lean_ctor_get(v_cases_1097_, 3);
lean_inc_ref(v_alts_1101_);
lean_dec_ref(v_cases_1097_);
v___x_1102_ = lean_unsigned_to_nat(0u);
v___x_1103_ = lean_array_get_size(v_alts_1101_);
v___x_1104_ = lean_box(0);
v___x_1105_ = lean_nat_dec_lt(v___x_1102_, v___x_1103_);
if (v___x_1105_ == 0)
{
lean_object* v___x_1107_; 
lean_dec_ref(v_alts_1101_);
if (v_isShared_1100_ == 0)
{
lean_ctor_set_tag(v___x_1099_, 0);
lean_ctor_set(v___x_1099_, 0, v___x_1104_);
v___x_1107_ = v___x_1099_;
goto v_reusejp_1106_;
}
else
{
lean_object* v_reuseFailAlloc_1108_; 
v_reuseFailAlloc_1108_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1108_, 0, v___x_1104_);
v___x_1107_ = v_reuseFailAlloc_1108_;
goto v_reusejp_1106_;
}
v_reusejp_1106_:
{
return v___x_1107_;
}
}
else
{
size_t v___x_1109_; size_t v___x_1110_; lean_object* v___x_1111_; 
lean_del_object(v___x_1099_);
v___x_1109_ = ((size_t)0ULL);
v___x_1110_ = lean_usize_of_nat(v___x_1103_);
v___x_1111_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go_spec__0(v_pu_1074_, v_alts_1101_, v___x_1109_, v___x_1110_, v___x_1104_, v_a_1076_, v_a_1077_, v_a_1078_, v_a_1079_, v_a_1080_);
lean_dec_ref(v_alts_1101_);
return v___x_1111_;
}
}
}
case 7:
{
lean_object* v_k_1113_; 
v_k_1113_ = lean_ctor_get(v_code_1075_, 3);
lean_inc_ref(v_k_1113_);
lean_dec_ref_known(v_code_1075_, 4);
v_code_1075_ = v_k_1113_;
goto _start;
}
case 8:
{
lean_object* v_k_1115_; 
v_k_1115_ = lean_ctor_get(v_code_1075_, 3);
lean_inc_ref(v_k_1115_);
lean_dec_ref_known(v_code_1075_, 4);
v_code_1075_ = v_k_1115_;
goto _start;
}
case 9:
{
lean_object* v_k_1117_; 
v_k_1117_ = lean_ctor_get(v_code_1075_, 5);
lean_inc_ref(v_k_1117_);
lean_dec_ref_known(v_code_1075_, 6);
v_code_1075_ = v_k_1117_;
goto _start;
}
case 10:
{
lean_object* v_k_1119_; 
v_k_1119_ = lean_ctor_get(v_code_1075_, 2);
lean_inc_ref(v_k_1119_);
lean_dec_ref_known(v_code_1075_, 3);
v_code_1075_ = v_k_1119_;
goto _start;
}
case 11:
{
lean_object* v_k_1121_; 
v_k_1121_ = lean_ctor_get(v_code_1075_, 2);
lean_inc_ref(v_k_1121_);
lean_dec_ref_known(v_code_1075_, 3);
v_code_1075_ = v_k_1121_;
goto _start;
}
case 12:
{
lean_object* v_k_1123_; 
v_k_1123_ = lean_ctor_get(v_code_1075_, 3);
lean_inc_ref(v_k_1123_);
lean_dec_ref_known(v_code_1075_, 4);
v_code_1075_ = v_k_1123_;
goto _start;
}
case 13:
{
lean_object* v_k_1125_; 
v_k_1125_ = lean_ctor_get(v_code_1075_, 1);
lean_inc_ref(v_k_1125_);
lean_dec_ref_known(v_code_1075_, 2);
v_code_1075_ = v_k_1125_;
goto _start;
}
case 14:
{
lean_object* v_k_1127_; 
v_k_1127_ = lean_ctor_get(v_code_1075_, 3);
lean_inc_ref(v_k_1127_);
lean_dec_ref_known(v_code_1075_, 4);
v_code_1075_ = v_k_1127_;
goto _start;
}
default: 
{
lean_object* v___x_1129_; lean_object* v___x_1130_; 
lean_dec_ref(v_code_1075_);
v___x_1129_ = lean_box(0);
v___x_1130_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1130_, 0, v___x_1129_);
return v___x_1130_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go_spec__0(uint8_t v_pu_1131_, lean_object* v_as_1132_, size_t v_i_1133_, size_t v_stop_1134_, lean_object* v_b_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_){
_start:
{
lean_object* v___y_1143_; uint8_t v___x_1149_; 
v___x_1149_ = lean_usize_dec_eq(v_i_1133_, v_stop_1134_);
if (v___x_1149_ == 0)
{
lean_object* v___x_1150_; 
v___x_1150_ = lean_array_uget_borrowed(v_as_1132_, v_i_1133_);
switch(lean_obj_tag(v___x_1150_))
{
case 0:
{
lean_object* v_code_1151_; 
v_code_1151_ = lean_ctor_get(v___x_1150_, 2);
lean_inc_ref(v_code_1151_);
v___y_1143_ = v_code_1151_;
goto v___jp_1142_;
}
case 1:
{
lean_object* v_code_1152_; 
v_code_1152_ = lean_ctor_get(v___x_1150_, 1);
lean_inc_ref(v_code_1152_);
v___y_1143_ = v_code_1152_;
goto v___jp_1142_;
}
case 2:
{
lean_object* v_code_1153_; 
v_code_1153_ = lean_ctor_get(v___x_1150_, 0);
lean_inc_ref(v_code_1153_);
v___y_1143_ = v_code_1153_;
goto v___jp_1142_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_1154_; 
v___x_1154_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1154_, 0, v_b_1135_);
return v___x_1154_;
}
v___jp_1142_:
{
lean_object* v___x_1144_; 
v___x_1144_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go(v_pu_1131_, v___y_1143_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_, v___y_1140_);
if (lean_ptr_tag(v___x_1144_) == 0)
{
lean_object* v_a_1145_; size_t v___x_1146_; size_t v___x_1147_; 
v_a_1145_ = lean_ctor_get(v___x_1144_, 0);
lean_inc(v_a_1145_);
lean_dec_ref_known(v___x_1144_, 1);
v___x_1146_ = ((size_t)1ULL);
v___x_1147_ = lean_usize_add(v_i_1133_, v___x_1146_);
v_i_1133_ = v___x_1147_;
v_b_1135_ = v_a_1145_;
goto _start;
}
else
{
return v___x_1144_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go_spec__0___boxed(lean_object* v_pu_1155_, lean_object* v_as_1156_, lean_object* v_i_1157_, lean_object* v_stop_1158_, lean_object* v_b_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_){
_start:
{
uint8_t v_pu_boxed_1166_; size_t v_i_boxed_1167_; size_t v_stop_boxed_1168_; lean_object* v_res_1169_; 
v_pu_boxed_1166_ = lean_unbox(v_pu_1155_);
v_i_boxed_1167_ = lean_unbox_usize(v_i_1157_);
lean_dec(v_i_1157_);
v_stop_boxed_1168_ = lean_unbox_usize(v_stop_1158_);
lean_dec(v_stop_1158_);
v_res_1169_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go_spec__0(v_pu_boxed_1166_, v_as_1156_, v_i_boxed_1167_, v_stop_boxed_1168_, v_b_1159_, v___y_1160_, v___y_1161_, v___y_1162_, v___y_1163_, v___y_1164_);
lean_dec(v___y_1164_);
lean_dec_ref(v___y_1163_);
lean_dec(v___y_1162_);
lean_dec_ref(v___y_1161_);
lean_dec(v___y_1160_);
lean_dec_ref(v_as_1156_);
return v_res_1169_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go___boxed(lean_object* v_pu_1170_, lean_object* v_code_1171_, lean_object* v_a_1172_, lean_object* v_a_1173_, lean_object* v_a_1174_, lean_object* v_a_1175_, lean_object* v_a_1176_, lean_object* v_a_1177_){
_start:
{
uint8_t v_pu_boxed_1178_; lean_object* v_res_1179_; 
v_pu_boxed_1178_ = lean_unbox(v_pu_1170_);
v_res_1179_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go(v_pu_boxed_1178_, v_code_1171_, v_a_1172_, v_a_1173_, v_a_1174_, v_a_1175_, v_a_1176_);
lean_dec(v_a_1176_);
lean_dec_ref(v_a_1175_);
lean_dec(v_a_1174_);
lean_dec_ref(v_a_1173_);
lean_dec(v_a_1172_);
return v_res_1179_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0___redArg(lean_object* v_f_1180_, lean_object* v_v_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_){
_start:
{
if (lean_ptr_tag(v_v_1181_) == 0)
{
lean_object* v_code_1188_; lean_object* v___x_1189_; 
v_code_1188_ = lean_ctor_get(v_v_1181_, 0);
lean_inc_ref(v_code_1188_);
lean_dec_ref_known(v_v_1181_, 1);
lean_inc(v___y_1186_);
lean_inc_ref(v___y_1185_);
lean_inc(v___y_1184_);
lean_inc_ref(v___y_1183_);
lean_inc(v___y_1182_);
v___x_1189_ = lean_apply_7(v_f_1180_, v_code_1188_, v___y_1182_, v___y_1183_, v___y_1184_, v___y_1185_, v___y_1186_, lean_box(0));
return v___x_1189_;
}
else
{
lean_object* v___x_1191_; uint8_t v_isShared_1192_; uint8_t v_isSharedCheck_1197_; 
lean_dec_ref(v_f_1180_);
v_isSharedCheck_1197_ = !lean_is_exclusive(v_v_1181_);
if (v_isSharedCheck_1197_ == 0)
{
lean_object* v_unused_1198_; 
v_unused_1198_ = lean_ctor_get(v_v_1181_, 0);
lean_dec(v_unused_1198_);
v___x_1191_ = v_v_1181_;
v_isShared_1192_ = v_isSharedCheck_1197_;
goto v_resetjp_1190_;
}
else
{
lean_dec(v_v_1181_);
v___x_1191_ = lean_box(0);
v_isShared_1192_ = v_isSharedCheck_1197_;
goto v_resetjp_1190_;
}
v_resetjp_1190_:
{
lean_object* v___x_1193_; lean_object* v___x_1195_; 
v___x_1193_ = lean_box(0);
if (v_isShared_1192_ == 0)
{
lean_ctor_set_tag(v___x_1191_, 0);
lean_ctor_set(v___x_1191_, 0, v___x_1193_);
v___x_1195_ = v___x_1191_;
goto v_reusejp_1194_;
}
else
{
lean_object* v_reuseFailAlloc_1196_; 
v_reuseFailAlloc_1196_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1196_, 0, v___x_1193_);
v___x_1195_ = v_reuseFailAlloc_1196_;
goto v_reusejp_1194_;
}
v_reusejp_1194_:
{
return v___x_1195_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0___redArg___boxed(lean_object* v_f_1199_, lean_object* v_v_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_){
_start:
{
lean_object* v_res_1207_; 
v_res_1207_ = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0___redArg(v_f_1199_, v_v_1200_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_);
lean_dec(v___y_1205_);
lean_dec_ref(v___y_1204_);
lean_dec(v___y_1203_);
lean_dec_ref(v___y_1202_);
lean_dec(v___y_1201_);
return v_res_1207_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0(uint8_t v_pu_1208_, lean_object* v_f_1209_, lean_object* v_v_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_){
_start:
{
lean_object* v___x_1217_; 
v___x_1217_ = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0___redArg(v_f_1209_, v_v_1210_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_);
return v___x_1217_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0___boxed(lean_object* v_pu_1218_, lean_object* v_f_1219_, lean_object* v_v_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_){
_start:
{
uint8_t v_pu_boxed_1227_; lean_object* v_res_1228_; 
v_pu_boxed_1227_ = lean_unbox(v_pu_1218_);
v_res_1228_ = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0(v_pu_boxed_1227_, v_f_1219_, v_v_1220_, v___y_1221_, v___y_1222_, v___y_1223_, v___y_1224_, v___y_1225_);
lean_dec(v___y_1225_);
lean_dec_ref(v___y_1224_);
lean_dec(v___y_1223_);
lean_dec_ref(v___y_1222_);
lean_dec(v___y_1221_);
return v_res_1228_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__1(uint8_t v_pu_1229_, lean_object* v_as_1230_, size_t v_i_1231_, size_t v_stop_1232_, lean_object* v_b_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_){
_start:
{
uint8_t v___x_1240_; 
v___x_1240_ = lean_usize_dec_eq(v_i_1231_, v_stop_1232_);
if (v___x_1240_ == 0)
{
lean_object* v___x_1241_; lean_object* v_value_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; 
v___x_1241_ = lean_array_uget_borrowed(v_as_1230_, v_i_1231_);
v_value_1242_ = lean_ctor_get(v___x_1241_, 1);
v___x_1243_ = lean_box(v_pu_1229_);
v___x_1244_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go___boxed), 8, 1);
lean_closure_set(v___x_1244_, 0, v___x_1243_);
lean_inc_ref(v_value_1242_);
v___x_1245_ = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0___redArg(v___x_1244_, v_value_1242_, v___y_1234_, v___y_1235_, v___y_1236_, v___y_1237_, v___y_1238_);
if (lean_ptr_tag(v___x_1245_) == 0)
{
lean_object* v_a_1246_; size_t v___x_1247_; size_t v___x_1248_; 
v_a_1246_ = lean_ctor_get(v___x_1245_, 0);
lean_inc(v_a_1246_);
lean_dec_ref_known(v___x_1245_, 1);
v___x_1247_ = ((size_t)1ULL);
v___x_1248_ = lean_usize_add(v_i_1231_, v___x_1247_);
v_i_1231_ = v___x_1248_;
v_b_1233_ = v_a_1246_;
goto _start;
}
else
{
return v___x_1245_;
}
}
else
{
lean_object* v___x_1250_; 
v___x_1250_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1250_, 0, v_b_1233_);
return v___x_1250_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__1___boxed(lean_object* v_pu_1251_, lean_object* v_as_1252_, lean_object* v_i_1253_, lean_object* v_stop_1254_, lean_object* v_b_1255_, lean_object* v___y_1256_, lean_object* v___y_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_){
_start:
{
uint8_t v_pu_boxed_1262_; size_t v_i_boxed_1263_; size_t v_stop_boxed_1264_; lean_object* v_res_1265_; 
v_pu_boxed_1262_ = lean_unbox(v_pu_1251_);
v_i_boxed_1263_ = lean_unbox_usize(v_i_1253_);
lean_dec(v_i_1253_);
v_stop_boxed_1264_ = lean_unbox_usize(v_stop_1254_);
lean_dec(v_stop_1254_);
v_res_1265_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__1(v_pu_boxed_1262_, v_as_1252_, v_i_boxed_1263_, v_stop_boxed_1264_, v_b_1255_, v___y_1256_, v___y_1257_, v___y_1258_, v___y_1259_, v___y_1260_);
lean_dec(v___y_1260_);
lean_dec_ref(v___y_1259_);
lean_dec(v___y_1258_);
lean_dec_ref(v___y_1257_);
lean_dec(v___y_1256_);
lean_dec_ref(v_as_1252_);
return v_res_1265_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start(uint8_t v_pu_1266_, lean_object* v_decls_1267_, lean_object* v_a_1268_, lean_object* v_a_1269_, lean_object* v_a_1270_, lean_object* v_a_1271_, lean_object* v_a_1272_){
_start:
{
lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; uint8_t v___x_1277_; 
v___x_1274_ = lean_unsigned_to_nat(0u);
v___x_1275_ = lean_array_get_size(v_decls_1267_);
v___x_1276_ = lean_box(0);
v___x_1277_ = lean_nat_dec_lt(v___x_1274_, v___x_1275_);
if (v___x_1277_ == 0)
{
lean_object* v___x_1278_; 
v___x_1278_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1278_, 0, v___x_1276_);
return v___x_1278_;
}
else
{
size_t v___x_1279_; size_t v___x_1280_; lean_object* v___x_1281_; 
v___x_1279_ = ((size_t)0ULL);
v___x_1280_ = lean_usize_of_nat(v___x_1275_);
v___x_1281_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__1(v_pu_1266_, v_decls_1267_, v___x_1279_, v___x_1280_, v___x_1276_, v_a_1268_, v_a_1269_, v_a_1270_, v_a_1271_, v_a_1272_);
return v___x_1281_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start___boxed(lean_object* v_pu_1282_, lean_object* v_decls_1283_, lean_object* v_a_1284_, lean_object* v_a_1285_, lean_object* v_a_1286_, lean_object* v_a_1287_, lean_object* v_a_1288_, lean_object* v_a_1289_){
_start:
{
uint8_t v_pu_boxed_1290_; lean_object* v_res_1291_; 
v_pu_boxed_1290_ = lean_unbox(v_pu_1282_);
v_res_1291_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start(v_pu_boxed_1290_, v_decls_1283_, v_a_1284_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_);
lean_dec(v_a_1288_);
lean_dec_ref(v_a_1287_);
lean_dec(v_a_1286_);
lean_dec_ref(v_a_1285_);
lean_dec(v_a_1284_);
lean_dec_ref(v_decls_1283_);
return v_res_1291_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_getJps(uint8_t v_pu_1294_, lean_object* v_decls_1295_, lean_object* v_a_1296_, lean_object* v_a_1297_, lean_object* v_a_1298_, lean_object* v_a_1299_){
_start:
{
lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; 
v___x_1301_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_getJps___closed__0));
v___x_1302_ = lean_st_mk_ref(v___x_1301_);
v___x_1303_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start(v_pu_1294_, v_decls_1295_, v___x_1302_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_);
if (lean_ptr_tag(v___x_1303_) == 0)
{
lean_object* v___x_1305_; uint8_t v_isShared_1306_; uint8_t v_isSharedCheck_1311_; 
v_isSharedCheck_1311_ = !lean_is_exclusive(v___x_1303_);
if (v_isSharedCheck_1311_ == 0)
{
lean_object* v_unused_1312_; 
v_unused_1312_ = lean_ctor_get(v___x_1303_, 0);
lean_dec(v_unused_1312_);
v___x_1305_ = v___x_1303_;
v_isShared_1306_ = v_isSharedCheck_1311_;
goto v_resetjp_1304_;
}
else
{
lean_dec(v___x_1303_);
v___x_1305_ = lean_box(0);
v_isShared_1306_ = v_isSharedCheck_1311_;
goto v_resetjp_1304_;
}
v_resetjp_1304_:
{
lean_object* v___x_1307_; lean_object* v___x_1309_; 
v___x_1307_ = lean_st_ref_get(v___x_1302_);
lean_dec(v___x_1302_);
if (v_isShared_1306_ == 0)
{
lean_ctor_set(v___x_1305_, 0, v___x_1307_);
v___x_1309_ = v___x_1305_;
goto v_reusejp_1308_;
}
else
{
lean_object* v_reuseFailAlloc_1310_; 
v_reuseFailAlloc_1310_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1310_, 0, v___x_1307_);
v___x_1309_ = v_reuseFailAlloc_1310_;
goto v_reusejp_1308_;
}
v_reusejp_1308_:
{
return v___x_1309_;
}
}
}
else
{
lean_object* v_a_1313_; lean_object* v___x_1315_; uint8_t v_isShared_1316_; uint8_t v_isSharedCheck_1320_; 
lean_dec(v___x_1302_);
v_a_1313_ = lean_ctor_get(v___x_1303_, 0);
v_isSharedCheck_1320_ = !lean_is_exclusive(v___x_1303_);
if (v_isSharedCheck_1320_ == 0)
{
v___x_1315_ = v___x_1303_;
v_isShared_1316_ = v_isSharedCheck_1320_;
goto v_resetjp_1314_;
}
else
{
lean_inc(v_a_1313_);
lean_dec(v___x_1303_);
v___x_1315_ = lean_box(0);
v_isShared_1316_ = v_isSharedCheck_1320_;
goto v_resetjp_1314_;
}
v_resetjp_1314_:
{
lean_object* v___x_1318_; 
if (v_isShared_1316_ == 0)
{
v___x_1318_ = v___x_1315_;
goto v_reusejp_1317_;
}
else
{
lean_object* v_reuseFailAlloc_1319_; 
v_reuseFailAlloc_1319_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1319_, 0, v_a_1313_);
v___x_1318_ = v_reuseFailAlloc_1319_;
goto v_reusejp_1317_;
}
v_reusejp_1317_:
{
return v___x_1318_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_getJps___boxed(lean_object* v_pu_1321_, lean_object* v_decls_1322_, lean_object* v_a_1323_, lean_object* v_a_1324_, lean_object* v_a_1325_, lean_object* v_a_1326_, lean_object* v_a_1327_){
_start:
{
uint8_t v_pu_boxed_1328_; lean_object* v_res_1329_; 
v_pu_boxed_1328_ = lean_unbox(v_pu_1321_);
v_res_1329_ = l_Lean_Compiler_LCNF_Probe_getJps(v_pu_boxed_1328_, v_decls_1322_, v_a_1323_, v_a_1324_, v_a_1325_, v_a_1326_);
lean_dec(v_a_1326_);
lean_dec_ref(v_a_1325_);
lean_dec(v_a_1324_);
lean_dec_ref(v_a_1323_);
lean_dec_ref(v_decls_1322_);
return v_res_1329_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go(uint8_t v_pu_1330_, lean_object* v_f_1331_, lean_object* v_a_1332_, lean_object* v_a_1333_, lean_object* v_a_1334_, lean_object* v_a_1335_, lean_object* v_a_1336_){
_start:
{
switch(lean_ptr_tag(v_a_1332_))
{
case 0:
{
lean_object* v_decl_1338_; lean_object* v_k_1339_; lean_object* v___x_1340_; 
v_decl_1338_ = lean_ctor_get(v_a_1332_, 0);
lean_inc_ref(v_decl_1338_);
v_k_1339_ = lean_ctor_get(v_a_1332_, 1);
lean_inc_ref(v_k_1339_);
lean_dec_ref_known(v_a_1332_, 2);
lean_inc_ref(v_f_1331_);
lean_inc(v_a_1336_);
lean_inc_ref(v_a_1335_);
lean_inc(v_a_1334_);
lean_inc_ref(v_a_1333_);
v___x_1340_ = lean_apply_6(v_f_1331_, v_decl_1338_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, lean_box(0));
if (lean_ptr_tag(v___x_1340_) == 0)
{
lean_object* v_a_1341_; uint8_t v___x_1342_; 
v_a_1341_ = lean_ctor_get(v___x_1340_, 0);
lean_inc(v_a_1341_);
v___x_1342_ = lean_unbox(v_a_1341_);
lean_dec(v_a_1341_);
if (v___x_1342_ == 0)
{
lean_dec_ref_known(v___x_1340_, 1);
v_a_1332_ = v_k_1339_;
goto _start;
}
else
{
lean_dec_ref(v_k_1339_);
lean_dec_ref(v_f_1331_);
return v___x_1340_;
}
}
else
{
lean_dec_ref(v_k_1339_);
lean_dec_ref(v_f_1331_);
return v___x_1340_;
}
}
case 1:
{
lean_object* v_decl_1344_; lean_object* v_k_1345_; lean_object* v_value_1346_; lean_object* v___x_1347_; 
v_decl_1344_ = lean_ctor_get(v_a_1332_, 0);
lean_inc_ref(v_decl_1344_);
v_k_1345_ = lean_ctor_get(v_a_1332_, 1);
lean_inc_ref(v_k_1345_);
lean_dec_ref_known(v_a_1332_, 2);
v_value_1346_ = lean_ctor_get(v_decl_1344_, 4);
lean_inc_ref(v_value_1346_);
lean_dec_ref(v_decl_1344_);
lean_inc_ref(v_f_1331_);
v___x_1347_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go(v_pu_1330_, v_f_1331_, v_value_1346_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_);
if (lean_ptr_tag(v___x_1347_) == 0)
{
lean_object* v_a_1348_; uint8_t v___x_1349_; 
v_a_1348_ = lean_ctor_get(v___x_1347_, 0);
v___x_1349_ = lean_unbox(v_a_1348_);
if (v___x_1349_ == 0)
{
lean_dec_ref_known(v___x_1347_, 1);
v_a_1332_ = v_k_1345_;
goto _start;
}
else
{
lean_dec_ref(v_k_1345_);
lean_dec_ref(v_f_1331_);
return v___x_1347_;
}
}
else
{
lean_dec_ref(v_k_1345_);
lean_dec_ref(v_f_1331_);
return v___x_1347_;
}
}
case 2:
{
lean_object* v_decl_1351_; lean_object* v_k_1352_; lean_object* v_value_1353_; lean_object* v___x_1354_; 
v_decl_1351_ = lean_ctor_get(v_a_1332_, 0);
lean_inc_ref(v_decl_1351_);
v_k_1352_ = lean_ctor_get(v_a_1332_, 1);
lean_inc_ref(v_k_1352_);
lean_dec_ref_known(v_a_1332_, 2);
v_value_1353_ = lean_ctor_get(v_decl_1351_, 4);
lean_inc_ref(v_value_1353_);
lean_dec_ref(v_decl_1351_);
lean_inc_ref(v_f_1331_);
v___x_1354_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go(v_pu_1330_, v_f_1331_, v_value_1353_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_);
if (lean_ptr_tag(v___x_1354_) == 0)
{
lean_object* v_a_1355_; uint8_t v___x_1356_; 
v_a_1355_ = lean_ctor_get(v___x_1354_, 0);
v___x_1356_ = lean_unbox(v_a_1355_);
if (v___x_1356_ == 0)
{
lean_dec_ref_known(v___x_1354_, 1);
v_a_1332_ = v_k_1352_;
goto _start;
}
else
{
lean_dec_ref(v_k_1352_);
lean_dec_ref(v_f_1331_);
return v___x_1354_;
}
}
else
{
lean_dec_ref(v_k_1352_);
lean_dec_ref(v_f_1331_);
return v___x_1354_;
}
}
case 4:
{
lean_object* v_cases_1358_; lean_object* v___x_1360_; uint8_t v_isShared_1361_; uint8_t v_isSharedCheck_1377_; 
v_cases_1358_ = lean_ctor_get(v_a_1332_, 0);
v_isSharedCheck_1377_ = !lean_is_exclusive(v_a_1332_);
if (v_isSharedCheck_1377_ == 0)
{
v___x_1360_ = v_a_1332_;
v_isShared_1361_ = v_isSharedCheck_1377_;
goto v_resetjp_1359_;
}
else
{
lean_inc(v_cases_1358_);
lean_dec(v_a_1332_);
v___x_1360_ = lean_box(0);
v_isShared_1361_ = v_isSharedCheck_1377_;
goto v_resetjp_1359_;
}
v_resetjp_1359_:
{
lean_object* v_alts_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; uint8_t v___x_1365_; 
v_alts_1362_ = lean_ctor_get(v_cases_1358_, 3);
lean_inc_ref(v_alts_1362_);
lean_dec_ref(v_cases_1358_);
v___x_1363_ = lean_unsigned_to_nat(0u);
v___x_1364_ = lean_array_get_size(v_alts_1362_);
v___x_1365_ = lean_nat_dec_lt(v___x_1363_, v___x_1364_);
if (v___x_1365_ == 0)
{
lean_object* v___x_1366_; lean_object* v___x_1368_; 
lean_dec_ref(v_alts_1362_);
lean_dec_ref(v_f_1331_);
v___x_1366_ = lean_box(v___x_1365_);
if (v_isShared_1361_ == 0)
{
lean_ctor_set_tag(v___x_1360_, 0);
lean_ctor_set(v___x_1360_, 0, v___x_1366_);
v___x_1368_ = v___x_1360_;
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
if (v___x_1365_ == 0)
{
lean_object* v___x_1370_; lean_object* v___x_1372_; 
lean_dec_ref(v_alts_1362_);
lean_dec_ref(v_f_1331_);
v___x_1370_ = lean_box(v___x_1365_);
if (v_isShared_1361_ == 0)
{
lean_ctor_set_tag(v___x_1360_, 0);
lean_ctor_set(v___x_1360_, 0, v___x_1370_);
v___x_1372_ = v___x_1360_;
goto v_reusejp_1371_;
}
else
{
lean_object* v_reuseFailAlloc_1373_; 
v_reuseFailAlloc_1373_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1373_, 0, v___x_1370_);
v___x_1372_ = v_reuseFailAlloc_1373_;
goto v_reusejp_1371_;
}
v_reusejp_1371_:
{
return v___x_1372_;
}
}
else
{
size_t v___x_1374_; size_t v___x_1375_; lean_object* v___x_1376_; 
lean_del_object(v___x_1360_);
v___x_1374_ = ((size_t)0ULL);
v___x_1375_ = lean_usize_of_nat(v___x_1364_);
v___x_1376_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go_spec__0(v_pu_1330_, v_f_1331_, v_alts_1362_, v___x_1374_, v___x_1375_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_);
lean_dec_ref(v_alts_1362_);
return v___x_1376_;
}
}
}
}
case 7:
{
lean_object* v_k_1378_; 
v_k_1378_ = lean_ctor_get(v_a_1332_, 3);
lean_inc_ref(v_k_1378_);
lean_dec_ref_known(v_a_1332_, 4);
v_a_1332_ = v_k_1378_;
goto _start;
}
case 8:
{
lean_object* v_k_1380_; 
v_k_1380_ = lean_ctor_get(v_a_1332_, 3);
lean_inc_ref(v_k_1380_);
lean_dec_ref_known(v_a_1332_, 4);
v_a_1332_ = v_k_1380_;
goto _start;
}
case 9:
{
lean_object* v_k_1382_; 
v_k_1382_ = lean_ctor_get(v_a_1332_, 5);
lean_inc_ref(v_k_1382_);
lean_dec_ref_known(v_a_1332_, 6);
v_a_1332_ = v_k_1382_;
goto _start;
}
case 10:
{
lean_object* v_k_1384_; 
v_k_1384_ = lean_ctor_get(v_a_1332_, 2);
lean_inc_ref(v_k_1384_);
lean_dec_ref_known(v_a_1332_, 3);
v_a_1332_ = v_k_1384_;
goto _start;
}
case 11:
{
lean_object* v_k_1386_; 
v_k_1386_ = lean_ctor_get(v_a_1332_, 2);
lean_inc_ref(v_k_1386_);
lean_dec_ref_known(v_a_1332_, 3);
v_a_1332_ = v_k_1386_;
goto _start;
}
case 12:
{
lean_object* v_k_1388_; 
v_k_1388_ = lean_ctor_get(v_a_1332_, 3);
lean_inc_ref(v_k_1388_);
lean_dec_ref_known(v_a_1332_, 4);
v_a_1332_ = v_k_1388_;
goto _start;
}
case 13:
{
lean_object* v_k_1390_; 
v_k_1390_ = lean_ctor_get(v_a_1332_, 1);
lean_inc_ref(v_k_1390_);
lean_dec_ref_known(v_a_1332_, 2);
v_a_1332_ = v_k_1390_;
goto _start;
}
case 14:
{
lean_object* v_k_1392_; 
v_k_1392_ = lean_ctor_get(v_a_1332_, 3);
lean_inc_ref(v_k_1392_);
lean_dec_ref_known(v_a_1332_, 4);
v_a_1332_ = v_k_1392_;
goto _start;
}
default: 
{
uint8_t v___x_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; 
lean_dec_ref(v_a_1332_);
lean_dec_ref(v_f_1331_);
v___x_1394_ = 0;
v___x_1395_ = lean_box(v___x_1394_);
v___x_1396_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1396_, 0, v___x_1395_);
return v___x_1396_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go_spec__0(uint8_t v_pu_1397_, lean_object* v_f_1398_, lean_object* v_as_1399_, size_t v_i_1400_, size_t v_stop_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_){
_start:
{
uint8_t v___x_1407_; 
v___x_1407_ = lean_usize_dec_eq(v_i_1400_, v_stop_1401_);
if (v___x_1407_ == 0)
{
uint8_t v___x_1408_; lean_object* v___y_1410_; lean_object* v___x_1425_; 
v___x_1408_ = 1;
v___x_1425_ = lean_array_uget_borrowed(v_as_1399_, v_i_1400_);
switch(lean_obj_tag(v___x_1425_))
{
case 0:
{
lean_object* v_code_1426_; 
v_code_1426_ = lean_ctor_get(v___x_1425_, 2);
lean_inc_ref(v_code_1426_);
v___y_1410_ = v_code_1426_;
goto v___jp_1409_;
}
case 1:
{
lean_object* v_code_1427_; 
v_code_1427_ = lean_ctor_get(v___x_1425_, 1);
lean_inc_ref(v_code_1427_);
v___y_1410_ = v_code_1427_;
goto v___jp_1409_;
}
case 2:
{
lean_object* v_code_1428_; 
v_code_1428_ = lean_ctor_get(v___x_1425_, 0);
lean_inc_ref(v_code_1428_);
v___y_1410_ = v_code_1428_;
goto v___jp_1409_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1409_:
{
lean_object* v___x_1411_; 
lean_inc_ref(v_f_1398_);
v___x_1411_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go(v_pu_1397_, v_f_1398_, v___y_1410_, v___y_1402_, v___y_1403_, v___y_1404_, v___y_1405_);
if (lean_ptr_tag(v___x_1411_) == 0)
{
lean_object* v_a_1412_; lean_object* v___x_1414_; uint8_t v_isShared_1415_; uint8_t v_isSharedCheck_1424_; 
v_a_1412_ = lean_ctor_get(v___x_1411_, 0);
v_isSharedCheck_1424_ = !lean_is_exclusive(v___x_1411_);
if (v_isSharedCheck_1424_ == 0)
{
v___x_1414_ = v___x_1411_;
v_isShared_1415_ = v_isSharedCheck_1424_;
goto v_resetjp_1413_;
}
else
{
lean_inc(v_a_1412_);
lean_dec(v___x_1411_);
v___x_1414_ = lean_box(0);
v_isShared_1415_ = v_isSharedCheck_1424_;
goto v_resetjp_1413_;
}
v_resetjp_1413_:
{
uint8_t v___x_1416_; 
v___x_1416_ = lean_unbox(v_a_1412_);
lean_dec(v_a_1412_);
if (v___x_1416_ == 0)
{
size_t v___x_1417_; size_t v___x_1418_; 
lean_del_object(v___x_1414_);
v___x_1417_ = ((size_t)1ULL);
v___x_1418_ = lean_usize_add(v_i_1400_, v___x_1417_);
v_i_1400_ = v___x_1418_;
goto _start;
}
else
{
lean_object* v___x_1420_; lean_object* v___x_1422_; 
lean_dec_ref(v_f_1398_);
v___x_1420_ = lean_box(v___x_1408_);
if (v_isShared_1415_ == 0)
{
lean_ctor_set(v___x_1414_, 0, v___x_1420_);
v___x_1422_ = v___x_1414_;
goto v_reusejp_1421_;
}
else
{
lean_object* v_reuseFailAlloc_1423_; 
v_reuseFailAlloc_1423_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1423_, 0, v___x_1420_);
v___x_1422_ = v_reuseFailAlloc_1423_;
goto v_reusejp_1421_;
}
v_reusejp_1421_:
{
return v___x_1422_;
}
}
}
}
else
{
lean_dec_ref(v_f_1398_);
return v___x_1411_;
}
}
}
else
{
uint8_t v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; 
lean_dec_ref(v_f_1398_);
v___x_1429_ = 0;
v___x_1430_ = lean_box(v___x_1429_);
v___x_1431_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1431_, 0, v___x_1430_);
return v___x_1431_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go_spec__0___boxed(lean_object* v_pu_1432_, lean_object* v_f_1433_, lean_object* v_as_1434_, lean_object* v_i_1435_, lean_object* v_stop_1436_, lean_object* v___y_1437_, lean_object* v___y_1438_, lean_object* v___y_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_){
_start:
{
uint8_t v_pu_boxed_1442_; size_t v_i_boxed_1443_; size_t v_stop_boxed_1444_; lean_object* v_res_1445_; 
v_pu_boxed_1442_ = lean_unbox(v_pu_1432_);
v_i_boxed_1443_ = lean_unbox_usize(v_i_1435_);
lean_dec(v_i_1435_);
v_stop_boxed_1444_ = lean_unbox_usize(v_stop_1436_);
lean_dec(v_stop_1436_);
v_res_1445_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go_spec__0(v_pu_boxed_1442_, v_f_1433_, v_as_1434_, v_i_boxed_1443_, v_stop_boxed_1444_, v___y_1437_, v___y_1438_, v___y_1439_, v___y_1440_);
lean_dec(v___y_1440_);
lean_dec_ref(v___y_1439_);
lean_dec(v___y_1438_);
lean_dec_ref(v___y_1437_);
lean_dec_ref(v_as_1434_);
return v_res_1445_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go___boxed(lean_object* v_pu_1446_, lean_object* v_f_1447_, lean_object* v_a_1448_, lean_object* v_a_1449_, lean_object* v_a_1450_, lean_object* v_a_1451_, lean_object* v_a_1452_, lean_object* v_a_1453_){
_start:
{
uint8_t v_pu_boxed_1454_; lean_object* v_res_1455_; 
v_pu_boxed_1454_ = lean_unbox(v_pu_1446_);
v_res_1455_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go(v_pu_boxed_1454_, v_f_1447_, v_a_1448_, v_a_1449_, v_a_1450_, v_a_1451_, v_a_1452_);
lean_dec(v_a_1452_);
lean_dec_ref(v_a_1451_);
lean_dec(v_a_1450_);
lean_dec_ref(v_a_1449_);
return v_res_1455_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(lean_object* v_v_1456_, lean_object* v_f_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_){
_start:
{
if (lean_ptr_tag(v_v_1456_) == 0)
{
lean_object* v_code_1463_; lean_object* v___x_1464_; 
v_code_1463_ = lean_ctor_get(v_v_1456_, 0);
lean_inc_ref(v_code_1463_);
lean_dec_ref_known(v_v_1456_, 1);
lean_inc(v___y_1461_);
lean_inc_ref(v___y_1460_);
lean_inc(v___y_1459_);
lean_inc_ref(v___y_1458_);
v___x_1464_ = lean_apply_6(v_f_1457_, v_code_1463_, v___y_1458_, v___y_1459_, v___y_1460_, v___y_1461_, lean_box(0));
return v___x_1464_;
}
else
{
lean_object* v___x_1466_; uint8_t v_isShared_1467_; uint8_t v_isSharedCheck_1473_; 
lean_dec_ref(v_f_1457_);
v_isSharedCheck_1473_ = !lean_is_exclusive(v_v_1456_);
if (v_isSharedCheck_1473_ == 0)
{
lean_object* v_unused_1474_; 
v_unused_1474_ = lean_ctor_get(v_v_1456_, 0);
lean_dec(v_unused_1474_);
v___x_1466_ = v_v_1456_;
v_isShared_1467_ = v_isSharedCheck_1473_;
goto v_resetjp_1465_;
}
else
{
lean_dec(v_v_1456_);
v___x_1466_ = lean_box(0);
v_isShared_1467_ = v_isSharedCheck_1473_;
goto v_resetjp_1465_;
}
v_resetjp_1465_:
{
uint8_t v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1471_; 
v___x_1468_ = 0;
v___x_1469_ = lean_box(v___x_1468_);
if (v_isShared_1467_ == 0)
{
lean_ctor_set_tag(v___x_1466_, 0);
lean_ctor_set(v___x_1466_, 0, v___x_1469_);
v___x_1471_ = v___x_1466_;
goto v_reusejp_1470_;
}
else
{
lean_object* v_reuseFailAlloc_1472_; 
v_reuseFailAlloc_1472_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1472_, 0, v___x_1469_);
v___x_1471_ = v_reuseFailAlloc_1472_;
goto v_reusejp_1470_;
}
v_reusejp_1470_:
{
return v___x_1471_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg___boxed(lean_object* v_v_1475_, lean_object* v_f_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_){
_start:
{
lean_object* v_res_1482_; 
v_res_1482_ = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_v_1475_, v_f_1476_, v___y_1477_, v___y_1478_, v___y_1479_, v___y_1480_);
lean_dec(v___y_1480_);
lean_dec_ref(v___y_1479_);
lean_dec(v___y_1478_);
lean_dec_ref(v___y_1477_);
return v_res_1482_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0(uint8_t v_pu_1483_, lean_object* v_v_1484_, lean_object* v_f_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_, lean_object* v___y_1488_, lean_object* v___y_1489_){
_start:
{
lean_object* v___x_1491_; 
v___x_1491_ = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_v_1484_, v_f_1485_, v___y_1486_, v___y_1487_, v___y_1488_, v___y_1489_);
return v___x_1491_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___boxed(lean_object* v_pu_1492_, lean_object* v_v_1493_, lean_object* v_f_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_){
_start:
{
uint8_t v_pu_boxed_1500_; lean_object* v_res_1501_; 
v_pu_boxed_1500_ = lean_unbox(v_pu_1492_);
v_res_1501_ = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0(v_pu_boxed_1500_, v_v_1493_, v_f_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_);
lean_dec(v___y_1498_);
lean_dec_ref(v___y_1497_);
lean_dec(v___y_1496_);
lean_dec_ref(v___y_1495_);
return v_res_1501_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__1(uint8_t v_pu_1502_, lean_object* v_f_1503_, lean_object* v_as_1504_, size_t v_i_1505_, size_t v_stop_1506_, lean_object* v_b_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_){
_start:
{
lean_object* v_a_1514_; uint8_t v___x_1518_; 
v___x_1518_ = lean_usize_dec_eq(v_i_1505_, v_stop_1506_);
if (v___x_1518_ == 0)
{
lean_object* v___x_1519_; lean_object* v_value_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; 
v___x_1519_ = lean_array_uget_borrowed(v_as_1504_, v_i_1505_);
v_value_1520_ = lean_ctor_get(v___x_1519_, 1);
v___x_1521_ = lean_box(v_pu_1502_);
lean_inc_ref(v_f_1503_);
v___x_1522_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go___boxed), 8, 2);
lean_closure_set(v___x_1522_, 0, v___x_1521_);
lean_closure_set(v___x_1522_, 1, v_f_1503_);
lean_inc_ref(v_value_1520_);
v___x_1523_ = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_value_1520_, v___x_1522_, v___y_1508_, v___y_1509_, v___y_1510_, v___y_1511_);
if (lean_ptr_tag(v___x_1523_) == 0)
{
lean_object* v_a_1524_; uint8_t v___x_1525_; 
v_a_1524_ = lean_ctor_get(v___x_1523_, 0);
lean_inc(v_a_1524_);
lean_dec_ref_known(v___x_1523_, 1);
v___x_1525_ = lean_unbox(v_a_1524_);
lean_dec(v_a_1524_);
if (v___x_1525_ == 0)
{
v_a_1514_ = v_b_1507_;
goto v___jp_1513_;
}
else
{
lean_object* v___x_1526_; 
lean_inc(v___x_1519_);
v___x_1526_ = lean_array_push(v_b_1507_, v___x_1519_);
v_a_1514_ = v___x_1526_;
goto v___jp_1513_;
}
}
else
{
lean_object* v_a_1527_; lean_object* v___x_1529_; uint8_t v_isShared_1530_; uint8_t v_isSharedCheck_1534_; 
lean_dec_ref(v_b_1507_);
lean_dec_ref(v_f_1503_);
v_a_1527_ = lean_ctor_get(v___x_1523_, 0);
v_isSharedCheck_1534_ = !lean_is_exclusive(v___x_1523_);
if (v_isSharedCheck_1534_ == 0)
{
v___x_1529_ = v___x_1523_;
v_isShared_1530_ = v_isSharedCheck_1534_;
goto v_resetjp_1528_;
}
else
{
lean_inc(v_a_1527_);
lean_dec(v___x_1523_);
v___x_1529_ = lean_box(0);
v_isShared_1530_ = v_isSharedCheck_1534_;
goto v_resetjp_1528_;
}
v_resetjp_1528_:
{
lean_object* v___x_1532_; 
if (v_isShared_1530_ == 0)
{
v___x_1532_ = v___x_1529_;
goto v_reusejp_1531_;
}
else
{
lean_object* v_reuseFailAlloc_1533_; 
v_reuseFailAlloc_1533_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1533_, 0, v_a_1527_);
v___x_1532_ = v_reuseFailAlloc_1533_;
goto v_reusejp_1531_;
}
v_reusejp_1531_:
{
return v___x_1532_;
}
}
}
}
else
{
lean_object* v___x_1535_; 
lean_dec_ref(v_f_1503_);
v___x_1535_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1535_, 0, v_b_1507_);
return v___x_1535_;
}
v___jp_1513_:
{
size_t v___x_1515_; size_t v___x_1516_; 
v___x_1515_ = ((size_t)1ULL);
v___x_1516_ = lean_usize_add(v_i_1505_, v___x_1515_);
v_i_1505_ = v___x_1516_;
v_b_1507_ = v_a_1514_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__1___boxed(lean_object* v_pu_1536_, lean_object* v_f_1537_, lean_object* v_as_1538_, lean_object* v_i_1539_, lean_object* v_stop_1540_, lean_object* v_b_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_, lean_object* v___y_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_){
_start:
{
uint8_t v_pu_boxed_1547_; size_t v_i_boxed_1548_; size_t v_stop_boxed_1549_; lean_object* v_res_1550_; 
v_pu_boxed_1547_ = lean_unbox(v_pu_1536_);
v_i_boxed_1548_ = lean_unbox_usize(v_i_1539_);
lean_dec(v_i_1539_);
v_stop_boxed_1549_ = lean_unbox_usize(v_stop_1540_);
lean_dec(v_stop_1540_);
v_res_1550_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__1(v_pu_boxed_1547_, v_f_1537_, v_as_1538_, v_i_boxed_1548_, v_stop_boxed_1549_, v_b_1541_, v___y_1542_, v___y_1543_, v___y_1544_, v___y_1545_);
lean_dec(v___y_1545_);
lean_dec_ref(v___y_1544_);
lean_dec(v___y_1543_);
lean_dec_ref(v___y_1542_);
lean_dec_ref(v_as_1538_);
return v_res_1550_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByLet(uint8_t v_pu_1553_, lean_object* v_f_1554_, lean_object* v_a_1555_, lean_object* v_a_1556_, lean_object* v_a_1557_, lean_object* v_a_1558_, lean_object* v_a_1559_){
_start:
{
lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; uint8_t v___x_1564_; 
v___x_1561_ = lean_unsigned_to_nat(0u);
v___x_1562_ = lean_array_get_size(v_a_1555_);
v___x_1563_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0));
v___x_1564_ = lean_nat_dec_lt(v___x_1561_, v___x_1562_);
if (v___x_1564_ == 0)
{
lean_object* v___x_1565_; 
lean_dec_ref(v_f_1554_);
v___x_1565_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1565_, 0, v___x_1563_);
return v___x_1565_;
}
else
{
size_t v___x_1566_; size_t v___x_1567_; lean_object* v___x_1568_; 
v___x_1566_ = ((size_t)0ULL);
v___x_1567_ = lean_usize_of_nat(v___x_1562_);
v___x_1568_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__1(v_pu_1553_, v_f_1554_, v_a_1555_, v___x_1566_, v___x_1567_, v___x_1563_, v_a_1556_, v_a_1557_, v_a_1558_, v_a_1559_);
return v___x_1568_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByLet___boxed(lean_object* v_pu_1569_, lean_object* v_f_1570_, lean_object* v_a_1571_, lean_object* v_a_1572_, lean_object* v_a_1573_, lean_object* v_a_1574_, lean_object* v_a_1575_, lean_object* v_a_1576_){
_start:
{
uint8_t v_pu_boxed_1577_; lean_object* v_res_1578_; 
v_pu_boxed_1577_ = lean_unbox(v_pu_1569_);
v_res_1578_ = l_Lean_Compiler_LCNF_Probe_filterByLet(v_pu_boxed_1577_, v_f_1570_, v_a_1571_, v_a_1572_, v_a_1573_, v_a_1574_, v_a_1575_);
lean_dec(v_a_1575_);
lean_dec_ref(v_a_1574_);
lean_dec(v_a_1573_);
lean_dec_ref(v_a_1572_);
lean_dec_ref(v_a_1571_);
return v_res_1578_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go(uint8_t v_pu_1579_, lean_object* v_f_1580_, lean_object* v_a_1581_, lean_object* v_a_1582_, lean_object* v_a_1583_, lean_object* v_a_1584_, lean_object* v_a_1585_){
_start:
{
switch(lean_ptr_tag(v_a_1581_))
{
case 0:
{
lean_object* v_k_1587_; 
v_k_1587_ = lean_ctor_get(v_a_1581_, 1);
lean_inc_ref(v_k_1587_);
lean_dec_ref_known(v_a_1581_, 2);
v_a_1581_ = v_k_1587_;
goto _start;
}
case 1:
{
lean_object* v_decl_1589_; lean_object* v_k_1590_; lean_object* v___x_1591_; 
v_decl_1589_ = lean_ctor_get(v_a_1581_, 0);
lean_inc_ref_n(v_decl_1589_, 2);
v_k_1590_ = lean_ctor_get(v_a_1581_, 1);
lean_inc_ref(v_k_1590_);
lean_dec_ref_known(v_a_1581_, 2);
lean_inc_ref(v_f_1580_);
lean_inc(v_a_1585_);
lean_inc_ref(v_a_1584_);
lean_inc(v_a_1583_);
lean_inc_ref(v_a_1582_);
v___x_1591_ = lean_apply_6(v_f_1580_, v_decl_1589_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, lean_box(0));
if (lean_ptr_tag(v___x_1591_) == 0)
{
lean_object* v_a_1592_; uint8_t v___x_1593_; 
v_a_1592_ = lean_ctor_get(v___x_1591_, 0);
lean_inc(v_a_1592_);
v___x_1593_ = lean_unbox(v_a_1592_);
lean_dec(v_a_1592_);
if (v___x_1593_ == 0)
{
lean_object* v_value_1594_; lean_object* v___x_1595_; 
lean_dec_ref_known(v___x_1591_, 1);
v_value_1594_ = lean_ctor_get(v_decl_1589_, 4);
lean_inc_ref(v_value_1594_);
lean_dec_ref(v_decl_1589_);
lean_inc_ref(v_f_1580_);
v___x_1595_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go(v_pu_1579_, v_f_1580_, v_value_1594_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_);
if (lean_ptr_tag(v___x_1595_) == 0)
{
lean_object* v_a_1596_; uint8_t v___x_1597_; 
v_a_1596_ = lean_ctor_get(v___x_1595_, 0);
v___x_1597_ = lean_unbox(v_a_1596_);
if (v___x_1597_ == 0)
{
lean_dec_ref_known(v___x_1595_, 1);
v_a_1581_ = v_k_1590_;
goto _start;
}
else
{
lean_dec_ref(v_k_1590_);
lean_dec_ref(v_f_1580_);
return v___x_1595_;
}
}
else
{
lean_dec_ref(v_k_1590_);
lean_dec_ref(v_f_1580_);
return v___x_1595_;
}
}
else
{
lean_dec_ref(v_k_1590_);
lean_dec_ref(v_decl_1589_);
lean_dec_ref(v_f_1580_);
return v___x_1591_;
}
}
else
{
lean_dec_ref(v_k_1590_);
lean_dec_ref(v_decl_1589_);
lean_dec_ref(v_f_1580_);
return v___x_1591_;
}
}
case 2:
{
lean_object* v_k_1599_; 
v_k_1599_ = lean_ctor_get(v_a_1581_, 1);
lean_inc_ref(v_k_1599_);
lean_dec_ref_known(v_a_1581_, 2);
v_a_1581_ = v_k_1599_;
goto _start;
}
case 4:
{
lean_object* v_cases_1601_; lean_object* v___x_1603_; uint8_t v_isShared_1604_; uint8_t v_isSharedCheck_1620_; 
v_cases_1601_ = lean_ctor_get(v_a_1581_, 0);
v_isSharedCheck_1620_ = !lean_is_exclusive(v_a_1581_);
if (v_isSharedCheck_1620_ == 0)
{
v___x_1603_ = v_a_1581_;
v_isShared_1604_ = v_isSharedCheck_1620_;
goto v_resetjp_1602_;
}
else
{
lean_inc(v_cases_1601_);
lean_dec(v_a_1581_);
v___x_1603_ = lean_box(0);
v_isShared_1604_ = v_isSharedCheck_1620_;
goto v_resetjp_1602_;
}
v_resetjp_1602_:
{
lean_object* v_alts_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; uint8_t v___x_1608_; 
v_alts_1605_ = lean_ctor_get(v_cases_1601_, 3);
lean_inc_ref(v_alts_1605_);
lean_dec_ref(v_cases_1601_);
v___x_1606_ = lean_unsigned_to_nat(0u);
v___x_1607_ = lean_array_get_size(v_alts_1605_);
v___x_1608_ = lean_nat_dec_lt(v___x_1606_, v___x_1607_);
if (v___x_1608_ == 0)
{
lean_object* v___x_1609_; lean_object* v___x_1611_; 
lean_dec_ref(v_alts_1605_);
lean_dec_ref(v_f_1580_);
v___x_1609_ = lean_box(v___x_1608_);
if (v_isShared_1604_ == 0)
{
lean_ctor_set_tag(v___x_1603_, 0);
lean_ctor_set(v___x_1603_, 0, v___x_1609_);
v___x_1611_ = v___x_1603_;
goto v_reusejp_1610_;
}
else
{
lean_object* v_reuseFailAlloc_1612_; 
v_reuseFailAlloc_1612_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1612_, 0, v___x_1609_);
v___x_1611_ = v_reuseFailAlloc_1612_;
goto v_reusejp_1610_;
}
v_reusejp_1610_:
{
return v___x_1611_;
}
}
else
{
if (v___x_1608_ == 0)
{
lean_object* v___x_1613_; lean_object* v___x_1615_; 
lean_dec_ref(v_alts_1605_);
lean_dec_ref(v_f_1580_);
v___x_1613_ = lean_box(v___x_1608_);
if (v_isShared_1604_ == 0)
{
lean_ctor_set_tag(v___x_1603_, 0);
lean_ctor_set(v___x_1603_, 0, v___x_1613_);
v___x_1615_ = v___x_1603_;
goto v_reusejp_1614_;
}
else
{
lean_object* v_reuseFailAlloc_1616_; 
v_reuseFailAlloc_1616_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1616_, 0, v___x_1613_);
v___x_1615_ = v_reuseFailAlloc_1616_;
goto v_reusejp_1614_;
}
v_reusejp_1614_:
{
return v___x_1615_;
}
}
else
{
size_t v___x_1617_; size_t v___x_1618_; lean_object* v___x_1619_; 
lean_del_object(v___x_1603_);
v___x_1617_ = ((size_t)0ULL);
v___x_1618_ = lean_usize_of_nat(v___x_1607_);
v___x_1619_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go_spec__0(v_pu_1579_, v_f_1580_, v_alts_1605_, v___x_1617_, v___x_1618_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_);
lean_dec_ref(v_alts_1605_);
return v___x_1619_;
}
}
}
}
case 7:
{
lean_object* v_k_1621_; 
v_k_1621_ = lean_ctor_get(v_a_1581_, 3);
lean_inc_ref(v_k_1621_);
lean_dec_ref_known(v_a_1581_, 4);
v_a_1581_ = v_k_1621_;
goto _start;
}
case 8:
{
lean_object* v_k_1623_; 
v_k_1623_ = lean_ctor_get(v_a_1581_, 3);
lean_inc_ref(v_k_1623_);
lean_dec_ref_known(v_a_1581_, 4);
v_a_1581_ = v_k_1623_;
goto _start;
}
case 9:
{
lean_object* v_k_1625_; 
v_k_1625_ = lean_ctor_get(v_a_1581_, 5);
lean_inc_ref(v_k_1625_);
lean_dec_ref_known(v_a_1581_, 6);
v_a_1581_ = v_k_1625_;
goto _start;
}
case 10:
{
lean_object* v_k_1627_; 
v_k_1627_ = lean_ctor_get(v_a_1581_, 2);
lean_inc_ref(v_k_1627_);
lean_dec_ref_known(v_a_1581_, 3);
v_a_1581_ = v_k_1627_;
goto _start;
}
case 11:
{
lean_object* v_k_1629_; 
v_k_1629_ = lean_ctor_get(v_a_1581_, 2);
lean_inc_ref(v_k_1629_);
lean_dec_ref_known(v_a_1581_, 3);
v_a_1581_ = v_k_1629_;
goto _start;
}
case 12:
{
lean_object* v_k_1631_; 
v_k_1631_ = lean_ctor_get(v_a_1581_, 3);
lean_inc_ref(v_k_1631_);
lean_dec_ref_known(v_a_1581_, 4);
v_a_1581_ = v_k_1631_;
goto _start;
}
case 13:
{
lean_object* v_k_1633_; 
v_k_1633_ = lean_ctor_get(v_a_1581_, 1);
lean_inc_ref(v_k_1633_);
lean_dec_ref_known(v_a_1581_, 2);
v_a_1581_ = v_k_1633_;
goto _start;
}
case 14:
{
lean_object* v_k_1635_; 
v_k_1635_ = lean_ctor_get(v_a_1581_, 3);
lean_inc_ref(v_k_1635_);
lean_dec_ref_known(v_a_1581_, 4);
v_a_1581_ = v_k_1635_;
goto _start;
}
default: 
{
uint8_t v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; 
lean_dec_ref(v_a_1581_);
lean_dec_ref(v_f_1580_);
v___x_1637_ = 0;
v___x_1638_ = lean_box(v___x_1637_);
v___x_1639_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1639_, 0, v___x_1638_);
return v___x_1639_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go_spec__0(uint8_t v_pu_1640_, lean_object* v_f_1641_, lean_object* v_as_1642_, size_t v_i_1643_, size_t v_stop_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_){
_start:
{
uint8_t v___x_1650_; 
v___x_1650_ = lean_usize_dec_eq(v_i_1643_, v_stop_1644_);
if (v___x_1650_ == 0)
{
uint8_t v___x_1651_; lean_object* v___y_1653_; lean_object* v___x_1668_; 
v___x_1651_ = 1;
v___x_1668_ = lean_array_uget_borrowed(v_as_1642_, v_i_1643_);
switch(lean_obj_tag(v___x_1668_))
{
case 0:
{
lean_object* v_code_1669_; 
v_code_1669_ = lean_ctor_get(v___x_1668_, 2);
lean_inc_ref(v_code_1669_);
v___y_1653_ = v_code_1669_;
goto v___jp_1652_;
}
case 1:
{
lean_object* v_code_1670_; 
v_code_1670_ = lean_ctor_get(v___x_1668_, 1);
lean_inc_ref(v_code_1670_);
v___y_1653_ = v_code_1670_;
goto v___jp_1652_;
}
case 2:
{
lean_object* v_code_1671_; 
v_code_1671_ = lean_ctor_get(v___x_1668_, 0);
lean_inc_ref(v_code_1671_);
v___y_1653_ = v_code_1671_;
goto v___jp_1652_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1652_:
{
lean_object* v___x_1654_; 
lean_inc_ref(v_f_1641_);
v___x_1654_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go(v_pu_1640_, v_f_1641_, v___y_1653_, v___y_1645_, v___y_1646_, v___y_1647_, v___y_1648_);
if (lean_ptr_tag(v___x_1654_) == 0)
{
lean_object* v_a_1655_; lean_object* v___x_1657_; uint8_t v_isShared_1658_; uint8_t v_isSharedCheck_1667_; 
v_a_1655_ = lean_ctor_get(v___x_1654_, 0);
v_isSharedCheck_1667_ = !lean_is_exclusive(v___x_1654_);
if (v_isSharedCheck_1667_ == 0)
{
v___x_1657_ = v___x_1654_;
v_isShared_1658_ = v_isSharedCheck_1667_;
goto v_resetjp_1656_;
}
else
{
lean_inc(v_a_1655_);
lean_dec(v___x_1654_);
v___x_1657_ = lean_box(0);
v_isShared_1658_ = v_isSharedCheck_1667_;
goto v_resetjp_1656_;
}
v_resetjp_1656_:
{
uint8_t v___x_1659_; 
v___x_1659_ = lean_unbox(v_a_1655_);
lean_dec(v_a_1655_);
if (v___x_1659_ == 0)
{
size_t v___x_1660_; size_t v___x_1661_; 
lean_del_object(v___x_1657_);
v___x_1660_ = ((size_t)1ULL);
v___x_1661_ = lean_usize_add(v_i_1643_, v___x_1660_);
v_i_1643_ = v___x_1661_;
goto _start;
}
else
{
lean_object* v___x_1663_; lean_object* v___x_1665_; 
lean_dec_ref(v_f_1641_);
v___x_1663_ = lean_box(v___x_1651_);
if (v_isShared_1658_ == 0)
{
lean_ctor_set(v___x_1657_, 0, v___x_1663_);
v___x_1665_ = v___x_1657_;
goto v_reusejp_1664_;
}
else
{
lean_object* v_reuseFailAlloc_1666_; 
v_reuseFailAlloc_1666_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1666_, 0, v___x_1663_);
v___x_1665_ = v_reuseFailAlloc_1666_;
goto v_reusejp_1664_;
}
v_reusejp_1664_:
{
return v___x_1665_;
}
}
}
}
else
{
lean_dec_ref(v_f_1641_);
return v___x_1654_;
}
}
}
else
{
uint8_t v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; 
lean_dec_ref(v_f_1641_);
v___x_1672_ = 0;
v___x_1673_ = lean_box(v___x_1672_);
v___x_1674_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1674_, 0, v___x_1673_);
return v___x_1674_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go_spec__0___boxed(lean_object* v_pu_1675_, lean_object* v_f_1676_, lean_object* v_as_1677_, lean_object* v_i_1678_, lean_object* v_stop_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_){
_start:
{
uint8_t v_pu_boxed_1685_; size_t v_i_boxed_1686_; size_t v_stop_boxed_1687_; lean_object* v_res_1688_; 
v_pu_boxed_1685_ = lean_unbox(v_pu_1675_);
v_i_boxed_1686_ = lean_unbox_usize(v_i_1678_);
lean_dec(v_i_1678_);
v_stop_boxed_1687_ = lean_unbox_usize(v_stop_1679_);
lean_dec(v_stop_1679_);
v_res_1688_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go_spec__0(v_pu_boxed_1685_, v_f_1676_, v_as_1677_, v_i_boxed_1686_, v_stop_boxed_1687_, v___y_1680_, v___y_1681_, v___y_1682_, v___y_1683_);
lean_dec(v___y_1683_);
lean_dec_ref(v___y_1682_);
lean_dec(v___y_1681_);
lean_dec_ref(v___y_1680_);
lean_dec_ref(v_as_1677_);
return v_res_1688_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go___boxed(lean_object* v_pu_1689_, lean_object* v_f_1690_, lean_object* v_a_1691_, lean_object* v_a_1692_, lean_object* v_a_1693_, lean_object* v_a_1694_, lean_object* v_a_1695_, lean_object* v_a_1696_){
_start:
{
uint8_t v_pu_boxed_1697_; lean_object* v_res_1698_; 
v_pu_boxed_1697_ = lean_unbox(v_pu_1689_);
v_res_1698_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go(v_pu_boxed_1697_, v_f_1690_, v_a_1691_, v_a_1692_, v_a_1693_, v_a_1694_, v_a_1695_);
lean_dec(v_a_1695_);
lean_dec_ref(v_a_1694_);
lean_dec(v_a_1693_);
lean_dec_ref(v_a_1692_);
return v_res_1698_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFun_spec__0(uint8_t v_pu_1699_, lean_object* v_f_1700_, lean_object* v_as_1701_, size_t v_i_1702_, size_t v_stop_1703_, lean_object* v_b_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_, lean_object* v___y_1707_, lean_object* v___y_1708_){
_start:
{
lean_object* v_a_1711_; uint8_t v___x_1715_; 
v___x_1715_ = lean_usize_dec_eq(v_i_1702_, v_stop_1703_);
if (v___x_1715_ == 0)
{
lean_object* v___x_1716_; lean_object* v_value_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; 
v___x_1716_ = lean_array_uget_borrowed(v_as_1701_, v_i_1702_);
v_value_1717_ = lean_ctor_get(v___x_1716_, 1);
v___x_1718_ = lean_box(v_pu_1699_);
lean_inc_ref(v_f_1700_);
v___x_1719_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go___boxed), 8, 2);
lean_closure_set(v___x_1719_, 0, v___x_1718_);
lean_closure_set(v___x_1719_, 1, v_f_1700_);
lean_inc_ref(v_value_1717_);
v___x_1720_ = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_value_1717_, v___x_1719_, v___y_1705_, v___y_1706_, v___y_1707_, v___y_1708_);
if (lean_ptr_tag(v___x_1720_) == 0)
{
lean_object* v_a_1721_; uint8_t v___x_1722_; 
v_a_1721_ = lean_ctor_get(v___x_1720_, 0);
lean_inc(v_a_1721_);
lean_dec_ref_known(v___x_1720_, 1);
v___x_1722_ = lean_unbox(v_a_1721_);
lean_dec(v_a_1721_);
if (v___x_1722_ == 0)
{
v_a_1711_ = v_b_1704_;
goto v___jp_1710_;
}
else
{
lean_object* v___x_1723_; 
lean_inc(v___x_1716_);
v___x_1723_ = lean_array_push(v_b_1704_, v___x_1716_);
v_a_1711_ = v___x_1723_;
goto v___jp_1710_;
}
}
else
{
lean_object* v_a_1724_; lean_object* v___x_1726_; uint8_t v_isShared_1727_; uint8_t v_isSharedCheck_1731_; 
lean_dec_ref(v_b_1704_);
lean_dec_ref(v_f_1700_);
v_a_1724_ = lean_ctor_get(v___x_1720_, 0);
v_isSharedCheck_1731_ = !lean_is_exclusive(v___x_1720_);
if (v_isSharedCheck_1731_ == 0)
{
v___x_1726_ = v___x_1720_;
v_isShared_1727_ = v_isSharedCheck_1731_;
goto v_resetjp_1725_;
}
else
{
lean_inc(v_a_1724_);
lean_dec(v___x_1720_);
v___x_1726_ = lean_box(0);
v_isShared_1727_ = v_isSharedCheck_1731_;
goto v_resetjp_1725_;
}
v_resetjp_1725_:
{
lean_object* v___x_1729_; 
if (v_isShared_1727_ == 0)
{
v___x_1729_ = v___x_1726_;
goto v_reusejp_1728_;
}
else
{
lean_object* v_reuseFailAlloc_1730_; 
v_reuseFailAlloc_1730_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1730_, 0, v_a_1724_);
v___x_1729_ = v_reuseFailAlloc_1730_;
goto v_reusejp_1728_;
}
v_reusejp_1728_:
{
return v___x_1729_;
}
}
}
}
else
{
lean_object* v___x_1732_; 
lean_dec_ref(v_f_1700_);
v___x_1732_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1732_, 0, v_b_1704_);
return v___x_1732_;
}
v___jp_1710_:
{
size_t v___x_1712_; size_t v___x_1713_; 
v___x_1712_ = ((size_t)1ULL);
v___x_1713_ = lean_usize_add(v_i_1702_, v___x_1712_);
v_i_1702_ = v___x_1713_;
v_b_1704_ = v_a_1711_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFun_spec__0___boxed(lean_object* v_pu_1733_, lean_object* v_f_1734_, lean_object* v_as_1735_, lean_object* v_i_1736_, lean_object* v_stop_1737_, lean_object* v_b_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_){
_start:
{
uint8_t v_pu_boxed_1744_; size_t v_i_boxed_1745_; size_t v_stop_boxed_1746_; lean_object* v_res_1747_; 
v_pu_boxed_1744_ = lean_unbox(v_pu_1733_);
v_i_boxed_1745_ = lean_unbox_usize(v_i_1736_);
lean_dec(v_i_1736_);
v_stop_boxed_1746_ = lean_unbox_usize(v_stop_1737_);
lean_dec(v_stop_1737_);
v_res_1747_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFun_spec__0(v_pu_boxed_1744_, v_f_1734_, v_as_1735_, v_i_boxed_1745_, v_stop_boxed_1746_, v_b_1738_, v___y_1739_, v___y_1740_, v___y_1741_, v___y_1742_);
lean_dec(v___y_1742_);
lean_dec_ref(v___y_1741_);
lean_dec(v___y_1740_);
lean_dec_ref(v___y_1739_);
lean_dec_ref(v_as_1735_);
return v_res_1747_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByFun(uint8_t v_pu_1748_, lean_object* v_f_1749_, lean_object* v_a_1750_, lean_object* v_a_1751_, lean_object* v_a_1752_, lean_object* v_a_1753_, lean_object* v_a_1754_){
_start:
{
lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; uint8_t v___x_1759_; 
v___x_1756_ = lean_unsigned_to_nat(0u);
v___x_1757_ = lean_array_get_size(v_a_1750_);
v___x_1758_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0));
v___x_1759_ = lean_nat_dec_lt(v___x_1756_, v___x_1757_);
if (v___x_1759_ == 0)
{
lean_object* v___x_1760_; 
lean_dec_ref(v_f_1749_);
v___x_1760_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1760_, 0, v___x_1758_);
return v___x_1760_;
}
else
{
size_t v___x_1761_; size_t v___x_1762_; lean_object* v___x_1763_; 
v___x_1761_ = ((size_t)0ULL);
v___x_1762_ = lean_usize_of_nat(v___x_1757_);
v___x_1763_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFun_spec__0(v_pu_1748_, v_f_1749_, v_a_1750_, v___x_1761_, v___x_1762_, v___x_1758_, v_a_1751_, v_a_1752_, v_a_1753_, v_a_1754_);
return v___x_1763_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByFun___boxed(lean_object* v_pu_1764_, lean_object* v_f_1765_, lean_object* v_a_1766_, lean_object* v_a_1767_, lean_object* v_a_1768_, lean_object* v_a_1769_, lean_object* v_a_1770_, lean_object* v_a_1771_){
_start:
{
uint8_t v_pu_boxed_1772_; lean_object* v_res_1773_; 
v_pu_boxed_1772_ = lean_unbox(v_pu_1764_);
v_res_1773_ = l_Lean_Compiler_LCNF_Probe_filterByFun(v_pu_boxed_1772_, v_f_1765_, v_a_1766_, v_a_1767_, v_a_1768_, v_a_1769_, v_a_1770_);
lean_dec(v_a_1770_);
lean_dec_ref(v_a_1769_);
lean_dec(v_a_1768_);
lean_dec_ref(v_a_1767_);
lean_dec_ref(v_a_1766_);
return v_res_1773_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go(uint8_t v_pu_1774_, lean_object* v_f_1775_, lean_object* v_a_1776_, lean_object* v_a_1777_, lean_object* v_a_1778_, lean_object* v_a_1779_, lean_object* v_a_1780_){
_start:
{
switch(lean_ptr_tag(v_a_1776_))
{
case 0:
{
lean_object* v_k_1782_; 
v_k_1782_ = lean_ctor_get(v_a_1776_, 1);
lean_inc_ref(v_k_1782_);
lean_dec_ref_known(v_a_1776_, 2);
v_a_1776_ = v_k_1782_;
goto _start;
}
case 1:
{
lean_object* v_decl_1784_; lean_object* v_k_1785_; lean_object* v_value_1786_; lean_object* v___x_1787_; 
v_decl_1784_ = lean_ctor_get(v_a_1776_, 0);
lean_inc_ref(v_decl_1784_);
v_k_1785_ = lean_ctor_get(v_a_1776_, 1);
lean_inc_ref(v_k_1785_);
lean_dec_ref_known(v_a_1776_, 2);
v_value_1786_ = lean_ctor_get(v_decl_1784_, 4);
lean_inc_ref(v_value_1786_);
lean_dec_ref(v_decl_1784_);
lean_inc_ref(v_f_1775_);
v___x_1787_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go(v_pu_1774_, v_f_1775_, v_value_1786_, v_a_1777_, v_a_1778_, v_a_1779_, v_a_1780_);
if (lean_ptr_tag(v___x_1787_) == 0)
{
lean_object* v_a_1788_; uint8_t v___x_1789_; 
v_a_1788_ = lean_ctor_get(v___x_1787_, 0);
v___x_1789_ = lean_unbox(v_a_1788_);
if (v___x_1789_ == 0)
{
lean_dec_ref_known(v___x_1787_, 1);
v_a_1776_ = v_k_1785_;
goto _start;
}
else
{
lean_dec_ref(v_k_1785_);
lean_dec_ref(v_f_1775_);
return v___x_1787_;
}
}
else
{
lean_dec_ref(v_k_1785_);
lean_dec_ref(v_f_1775_);
return v___x_1787_;
}
}
case 2:
{
lean_object* v_decl_1791_; lean_object* v_k_1792_; lean_object* v___x_1793_; 
v_decl_1791_ = lean_ctor_get(v_a_1776_, 0);
lean_inc_ref_n(v_decl_1791_, 2);
v_k_1792_ = lean_ctor_get(v_a_1776_, 1);
lean_inc_ref(v_k_1792_);
lean_dec_ref_known(v_a_1776_, 2);
lean_inc_ref(v_f_1775_);
lean_inc(v_a_1780_);
lean_inc_ref(v_a_1779_);
lean_inc(v_a_1778_);
lean_inc_ref(v_a_1777_);
v___x_1793_ = lean_apply_6(v_f_1775_, v_decl_1791_, v_a_1777_, v_a_1778_, v_a_1779_, v_a_1780_, lean_box(0));
if (lean_ptr_tag(v___x_1793_) == 0)
{
lean_object* v_a_1794_; uint8_t v___x_1795_; 
v_a_1794_ = lean_ctor_get(v___x_1793_, 0);
lean_inc(v_a_1794_);
v___x_1795_ = lean_unbox(v_a_1794_);
lean_dec(v_a_1794_);
if (v___x_1795_ == 0)
{
lean_object* v_value_1796_; lean_object* v___x_1797_; 
lean_dec_ref_known(v___x_1793_, 1);
v_value_1796_ = lean_ctor_get(v_decl_1791_, 4);
lean_inc_ref(v_value_1796_);
lean_dec_ref(v_decl_1791_);
lean_inc_ref(v_f_1775_);
v___x_1797_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go(v_pu_1774_, v_f_1775_, v_value_1796_, v_a_1777_, v_a_1778_, v_a_1779_, v_a_1780_);
if (lean_ptr_tag(v___x_1797_) == 0)
{
lean_object* v_a_1798_; uint8_t v___x_1799_; 
v_a_1798_ = lean_ctor_get(v___x_1797_, 0);
v___x_1799_ = lean_unbox(v_a_1798_);
if (v___x_1799_ == 0)
{
lean_dec_ref_known(v___x_1797_, 1);
v_a_1776_ = v_k_1792_;
goto _start;
}
else
{
lean_dec_ref(v_k_1792_);
lean_dec_ref(v_f_1775_);
return v___x_1797_;
}
}
else
{
lean_dec_ref(v_k_1792_);
lean_dec_ref(v_f_1775_);
return v___x_1797_;
}
}
else
{
lean_dec_ref(v_k_1792_);
lean_dec_ref(v_decl_1791_);
lean_dec_ref(v_f_1775_);
return v___x_1793_;
}
}
else
{
lean_dec_ref(v_k_1792_);
lean_dec_ref(v_decl_1791_);
lean_dec_ref(v_f_1775_);
return v___x_1793_;
}
}
case 4:
{
lean_object* v_cases_1801_; lean_object* v___x_1803_; uint8_t v_isShared_1804_; uint8_t v_isSharedCheck_1820_; 
v_cases_1801_ = lean_ctor_get(v_a_1776_, 0);
v_isSharedCheck_1820_ = !lean_is_exclusive(v_a_1776_);
if (v_isSharedCheck_1820_ == 0)
{
v___x_1803_ = v_a_1776_;
v_isShared_1804_ = v_isSharedCheck_1820_;
goto v_resetjp_1802_;
}
else
{
lean_inc(v_cases_1801_);
lean_dec(v_a_1776_);
v___x_1803_ = lean_box(0);
v_isShared_1804_ = v_isSharedCheck_1820_;
goto v_resetjp_1802_;
}
v_resetjp_1802_:
{
lean_object* v_alts_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; uint8_t v___x_1808_; 
v_alts_1805_ = lean_ctor_get(v_cases_1801_, 3);
lean_inc_ref(v_alts_1805_);
lean_dec_ref(v_cases_1801_);
v___x_1806_ = lean_unsigned_to_nat(0u);
v___x_1807_ = lean_array_get_size(v_alts_1805_);
v___x_1808_ = lean_nat_dec_lt(v___x_1806_, v___x_1807_);
if (v___x_1808_ == 0)
{
lean_object* v___x_1809_; lean_object* v___x_1811_; 
lean_dec_ref(v_alts_1805_);
lean_dec_ref(v_f_1775_);
v___x_1809_ = lean_box(v___x_1808_);
if (v_isShared_1804_ == 0)
{
lean_ctor_set_tag(v___x_1803_, 0);
lean_ctor_set(v___x_1803_, 0, v___x_1809_);
v___x_1811_ = v___x_1803_;
goto v_reusejp_1810_;
}
else
{
lean_object* v_reuseFailAlloc_1812_; 
v_reuseFailAlloc_1812_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1812_, 0, v___x_1809_);
v___x_1811_ = v_reuseFailAlloc_1812_;
goto v_reusejp_1810_;
}
v_reusejp_1810_:
{
return v___x_1811_;
}
}
else
{
if (v___x_1808_ == 0)
{
lean_object* v___x_1813_; lean_object* v___x_1815_; 
lean_dec_ref(v_alts_1805_);
lean_dec_ref(v_f_1775_);
v___x_1813_ = lean_box(v___x_1808_);
if (v_isShared_1804_ == 0)
{
lean_ctor_set_tag(v___x_1803_, 0);
lean_ctor_set(v___x_1803_, 0, v___x_1813_);
v___x_1815_ = v___x_1803_;
goto v_reusejp_1814_;
}
else
{
lean_object* v_reuseFailAlloc_1816_; 
v_reuseFailAlloc_1816_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1816_, 0, v___x_1813_);
v___x_1815_ = v_reuseFailAlloc_1816_;
goto v_reusejp_1814_;
}
v_reusejp_1814_:
{
return v___x_1815_;
}
}
else
{
size_t v___x_1817_; size_t v___x_1818_; lean_object* v___x_1819_; 
lean_del_object(v___x_1803_);
v___x_1817_ = ((size_t)0ULL);
v___x_1818_ = lean_usize_of_nat(v___x_1807_);
v___x_1819_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go_spec__0(v_pu_1774_, v_f_1775_, v_alts_1805_, v___x_1817_, v___x_1818_, v_a_1777_, v_a_1778_, v_a_1779_, v_a_1780_);
lean_dec_ref(v_alts_1805_);
return v___x_1819_;
}
}
}
}
case 7:
{
lean_object* v_k_1821_; 
v_k_1821_ = lean_ctor_get(v_a_1776_, 3);
lean_inc_ref(v_k_1821_);
lean_dec_ref_known(v_a_1776_, 4);
v_a_1776_ = v_k_1821_;
goto _start;
}
case 8:
{
lean_object* v_k_1823_; 
v_k_1823_ = lean_ctor_get(v_a_1776_, 3);
lean_inc_ref(v_k_1823_);
lean_dec_ref_known(v_a_1776_, 4);
v_a_1776_ = v_k_1823_;
goto _start;
}
case 9:
{
lean_object* v_k_1825_; 
v_k_1825_ = lean_ctor_get(v_a_1776_, 5);
lean_inc_ref(v_k_1825_);
lean_dec_ref_known(v_a_1776_, 6);
v_a_1776_ = v_k_1825_;
goto _start;
}
case 10:
{
lean_object* v_k_1827_; 
v_k_1827_ = lean_ctor_get(v_a_1776_, 2);
lean_inc_ref(v_k_1827_);
lean_dec_ref_known(v_a_1776_, 3);
v_a_1776_ = v_k_1827_;
goto _start;
}
case 11:
{
lean_object* v_k_1829_; 
v_k_1829_ = lean_ctor_get(v_a_1776_, 2);
lean_inc_ref(v_k_1829_);
lean_dec_ref_known(v_a_1776_, 3);
v_a_1776_ = v_k_1829_;
goto _start;
}
case 12:
{
lean_object* v_k_1831_; 
v_k_1831_ = lean_ctor_get(v_a_1776_, 3);
lean_inc_ref(v_k_1831_);
lean_dec_ref_known(v_a_1776_, 4);
v_a_1776_ = v_k_1831_;
goto _start;
}
case 13:
{
lean_object* v_k_1833_; 
v_k_1833_ = lean_ctor_get(v_a_1776_, 1);
lean_inc_ref(v_k_1833_);
lean_dec_ref_known(v_a_1776_, 2);
v_a_1776_ = v_k_1833_;
goto _start;
}
case 14:
{
lean_object* v_k_1835_; 
v_k_1835_ = lean_ctor_get(v_a_1776_, 3);
lean_inc_ref(v_k_1835_);
lean_dec_ref_known(v_a_1776_, 4);
v_a_1776_ = v_k_1835_;
goto _start;
}
default: 
{
uint8_t v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; 
lean_dec_ref(v_a_1776_);
lean_dec_ref(v_f_1775_);
v___x_1837_ = 0;
v___x_1838_ = lean_box(v___x_1837_);
v___x_1839_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1839_, 0, v___x_1838_);
return v___x_1839_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go_spec__0(uint8_t v_pu_1840_, lean_object* v_f_1841_, lean_object* v_as_1842_, size_t v_i_1843_, size_t v_stop_1844_, lean_object* v___y_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_){
_start:
{
uint8_t v___x_1850_; 
v___x_1850_ = lean_usize_dec_eq(v_i_1843_, v_stop_1844_);
if (v___x_1850_ == 0)
{
uint8_t v___x_1851_; lean_object* v___y_1853_; lean_object* v___x_1868_; 
v___x_1851_ = 1;
v___x_1868_ = lean_array_uget_borrowed(v_as_1842_, v_i_1843_);
switch(lean_obj_tag(v___x_1868_))
{
case 0:
{
lean_object* v_code_1869_; 
v_code_1869_ = lean_ctor_get(v___x_1868_, 2);
lean_inc_ref(v_code_1869_);
v___y_1853_ = v_code_1869_;
goto v___jp_1852_;
}
case 1:
{
lean_object* v_code_1870_; 
v_code_1870_ = lean_ctor_get(v___x_1868_, 1);
lean_inc_ref(v_code_1870_);
v___y_1853_ = v_code_1870_;
goto v___jp_1852_;
}
case 2:
{
lean_object* v_code_1871_; 
v_code_1871_ = lean_ctor_get(v___x_1868_, 0);
lean_inc_ref(v_code_1871_);
v___y_1853_ = v_code_1871_;
goto v___jp_1852_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1852_:
{
lean_object* v___x_1854_; 
lean_inc_ref(v_f_1841_);
v___x_1854_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go(v_pu_1840_, v_f_1841_, v___y_1853_, v___y_1845_, v___y_1846_, v___y_1847_, v___y_1848_);
if (lean_ptr_tag(v___x_1854_) == 0)
{
lean_object* v_a_1855_; lean_object* v___x_1857_; uint8_t v_isShared_1858_; uint8_t v_isSharedCheck_1867_; 
v_a_1855_ = lean_ctor_get(v___x_1854_, 0);
v_isSharedCheck_1867_ = !lean_is_exclusive(v___x_1854_);
if (v_isSharedCheck_1867_ == 0)
{
v___x_1857_ = v___x_1854_;
v_isShared_1858_ = v_isSharedCheck_1867_;
goto v_resetjp_1856_;
}
else
{
lean_inc(v_a_1855_);
lean_dec(v___x_1854_);
v___x_1857_ = lean_box(0);
v_isShared_1858_ = v_isSharedCheck_1867_;
goto v_resetjp_1856_;
}
v_resetjp_1856_:
{
uint8_t v___x_1859_; 
v___x_1859_ = lean_unbox(v_a_1855_);
lean_dec(v_a_1855_);
if (v___x_1859_ == 0)
{
size_t v___x_1860_; size_t v___x_1861_; 
lean_del_object(v___x_1857_);
v___x_1860_ = ((size_t)1ULL);
v___x_1861_ = lean_usize_add(v_i_1843_, v___x_1860_);
v_i_1843_ = v___x_1861_;
goto _start;
}
else
{
lean_object* v___x_1863_; lean_object* v___x_1865_; 
lean_dec_ref(v_f_1841_);
v___x_1863_ = lean_box(v___x_1851_);
if (v_isShared_1858_ == 0)
{
lean_ctor_set(v___x_1857_, 0, v___x_1863_);
v___x_1865_ = v___x_1857_;
goto v_reusejp_1864_;
}
else
{
lean_object* v_reuseFailAlloc_1866_; 
v_reuseFailAlloc_1866_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1866_, 0, v___x_1863_);
v___x_1865_ = v_reuseFailAlloc_1866_;
goto v_reusejp_1864_;
}
v_reusejp_1864_:
{
return v___x_1865_;
}
}
}
}
else
{
lean_dec_ref(v_f_1841_);
return v___x_1854_;
}
}
}
else
{
uint8_t v___x_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; 
lean_dec_ref(v_f_1841_);
v___x_1872_ = 0;
v___x_1873_ = lean_box(v___x_1872_);
v___x_1874_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1874_, 0, v___x_1873_);
return v___x_1874_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go_spec__0___boxed(lean_object* v_pu_1875_, lean_object* v_f_1876_, lean_object* v_as_1877_, lean_object* v_i_1878_, lean_object* v_stop_1879_, lean_object* v___y_1880_, lean_object* v___y_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_){
_start:
{
uint8_t v_pu_boxed_1885_; size_t v_i_boxed_1886_; size_t v_stop_boxed_1887_; lean_object* v_res_1888_; 
v_pu_boxed_1885_ = lean_unbox(v_pu_1875_);
v_i_boxed_1886_ = lean_unbox_usize(v_i_1878_);
lean_dec(v_i_1878_);
v_stop_boxed_1887_ = lean_unbox_usize(v_stop_1879_);
lean_dec(v_stop_1879_);
v_res_1888_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go_spec__0(v_pu_boxed_1885_, v_f_1876_, v_as_1877_, v_i_boxed_1886_, v_stop_boxed_1887_, v___y_1880_, v___y_1881_, v___y_1882_, v___y_1883_);
lean_dec(v___y_1883_);
lean_dec_ref(v___y_1882_);
lean_dec(v___y_1881_);
lean_dec_ref(v___y_1880_);
lean_dec_ref(v_as_1877_);
return v_res_1888_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go___boxed(lean_object* v_pu_1889_, lean_object* v_f_1890_, lean_object* v_a_1891_, lean_object* v_a_1892_, lean_object* v_a_1893_, lean_object* v_a_1894_, lean_object* v_a_1895_, lean_object* v_a_1896_){
_start:
{
uint8_t v_pu_boxed_1897_; lean_object* v_res_1898_; 
v_pu_boxed_1897_ = lean_unbox(v_pu_1889_);
v_res_1898_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go(v_pu_boxed_1897_, v_f_1890_, v_a_1891_, v_a_1892_, v_a_1893_, v_a_1894_, v_a_1895_);
lean_dec(v_a_1895_);
lean_dec_ref(v_a_1894_);
lean_dec(v_a_1893_);
lean_dec_ref(v_a_1892_);
return v_res_1898_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJp_spec__0(uint8_t v_pu_1899_, lean_object* v_f_1900_, lean_object* v_as_1901_, size_t v_i_1902_, size_t v_stop_1903_, lean_object* v_b_1904_, lean_object* v___y_1905_, lean_object* v___y_1906_, lean_object* v___y_1907_, lean_object* v___y_1908_){
_start:
{
lean_object* v_a_1911_; uint8_t v___x_1915_; 
v___x_1915_ = lean_usize_dec_eq(v_i_1902_, v_stop_1903_);
if (v___x_1915_ == 0)
{
lean_object* v___x_1916_; lean_object* v_value_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; 
v___x_1916_ = lean_array_uget_borrowed(v_as_1901_, v_i_1902_);
v_value_1917_ = lean_ctor_get(v___x_1916_, 1);
v___x_1918_ = lean_box(v_pu_1899_);
lean_inc_ref(v_f_1900_);
v___x_1919_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go___boxed), 8, 2);
lean_closure_set(v___x_1919_, 0, v___x_1918_);
lean_closure_set(v___x_1919_, 1, v_f_1900_);
lean_inc_ref(v_value_1917_);
v___x_1920_ = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_value_1917_, v___x_1919_, v___y_1905_, v___y_1906_, v___y_1907_, v___y_1908_);
if (lean_ptr_tag(v___x_1920_) == 0)
{
lean_object* v_a_1921_; uint8_t v___x_1922_; 
v_a_1921_ = lean_ctor_get(v___x_1920_, 0);
lean_inc(v_a_1921_);
lean_dec_ref_known(v___x_1920_, 1);
v___x_1922_ = lean_unbox(v_a_1921_);
lean_dec(v_a_1921_);
if (v___x_1922_ == 0)
{
v_a_1911_ = v_b_1904_;
goto v___jp_1910_;
}
else
{
lean_object* v___x_1923_; 
lean_inc(v___x_1916_);
v___x_1923_ = lean_array_push(v_b_1904_, v___x_1916_);
v_a_1911_ = v___x_1923_;
goto v___jp_1910_;
}
}
else
{
lean_object* v_a_1924_; lean_object* v___x_1926_; uint8_t v_isShared_1927_; uint8_t v_isSharedCheck_1931_; 
lean_dec_ref(v_b_1904_);
lean_dec_ref(v_f_1900_);
v_a_1924_ = lean_ctor_get(v___x_1920_, 0);
v_isSharedCheck_1931_ = !lean_is_exclusive(v___x_1920_);
if (v_isSharedCheck_1931_ == 0)
{
v___x_1926_ = v___x_1920_;
v_isShared_1927_ = v_isSharedCheck_1931_;
goto v_resetjp_1925_;
}
else
{
lean_inc(v_a_1924_);
lean_dec(v___x_1920_);
v___x_1926_ = lean_box(0);
v_isShared_1927_ = v_isSharedCheck_1931_;
goto v_resetjp_1925_;
}
v_resetjp_1925_:
{
lean_object* v___x_1929_; 
if (v_isShared_1927_ == 0)
{
v___x_1929_ = v___x_1926_;
goto v_reusejp_1928_;
}
else
{
lean_object* v_reuseFailAlloc_1930_; 
v_reuseFailAlloc_1930_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1930_, 0, v_a_1924_);
v___x_1929_ = v_reuseFailAlloc_1930_;
goto v_reusejp_1928_;
}
v_reusejp_1928_:
{
return v___x_1929_;
}
}
}
}
else
{
lean_object* v___x_1932_; 
lean_dec_ref(v_f_1900_);
v___x_1932_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1932_, 0, v_b_1904_);
return v___x_1932_;
}
v___jp_1910_:
{
size_t v___x_1912_; size_t v___x_1913_; 
v___x_1912_ = ((size_t)1ULL);
v___x_1913_ = lean_usize_add(v_i_1902_, v___x_1912_);
v_i_1902_ = v___x_1913_;
v_b_1904_ = v_a_1911_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJp_spec__0___boxed(lean_object* v_pu_1933_, lean_object* v_f_1934_, lean_object* v_as_1935_, lean_object* v_i_1936_, lean_object* v_stop_1937_, lean_object* v_b_1938_, lean_object* v___y_1939_, lean_object* v___y_1940_, lean_object* v___y_1941_, lean_object* v___y_1942_, lean_object* v___y_1943_){
_start:
{
uint8_t v_pu_boxed_1944_; size_t v_i_boxed_1945_; size_t v_stop_boxed_1946_; lean_object* v_res_1947_; 
v_pu_boxed_1944_ = lean_unbox(v_pu_1933_);
v_i_boxed_1945_ = lean_unbox_usize(v_i_1936_);
lean_dec(v_i_1936_);
v_stop_boxed_1946_ = lean_unbox_usize(v_stop_1937_);
lean_dec(v_stop_1937_);
v_res_1947_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJp_spec__0(v_pu_boxed_1944_, v_f_1934_, v_as_1935_, v_i_boxed_1945_, v_stop_boxed_1946_, v_b_1938_, v___y_1939_, v___y_1940_, v___y_1941_, v___y_1942_);
lean_dec(v___y_1942_);
lean_dec_ref(v___y_1941_);
lean_dec(v___y_1940_);
lean_dec_ref(v___y_1939_);
lean_dec_ref(v_as_1935_);
return v_res_1947_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByJp(uint8_t v_pu_1948_, lean_object* v_f_1949_, lean_object* v_a_1950_, lean_object* v_a_1951_, lean_object* v_a_1952_, lean_object* v_a_1953_, lean_object* v_a_1954_){
_start:
{
lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v___x_1958_; uint8_t v___x_1959_; 
v___x_1956_ = lean_unsigned_to_nat(0u);
v___x_1957_ = lean_array_get_size(v_a_1950_);
v___x_1958_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0));
v___x_1959_ = lean_nat_dec_lt(v___x_1956_, v___x_1957_);
if (v___x_1959_ == 0)
{
lean_object* v___x_1960_; 
lean_dec_ref(v_f_1949_);
v___x_1960_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1960_, 0, v___x_1958_);
return v___x_1960_;
}
else
{
size_t v___x_1961_; size_t v___x_1962_; lean_object* v___x_1963_; 
v___x_1961_ = ((size_t)0ULL);
v___x_1962_ = lean_usize_of_nat(v___x_1957_);
v___x_1963_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJp_spec__0(v_pu_1948_, v_f_1949_, v_a_1950_, v___x_1961_, v___x_1962_, v___x_1958_, v_a_1951_, v_a_1952_, v_a_1953_, v_a_1954_);
return v___x_1963_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByJp___boxed(lean_object* v_pu_1964_, lean_object* v_f_1965_, lean_object* v_a_1966_, lean_object* v_a_1967_, lean_object* v_a_1968_, lean_object* v_a_1969_, lean_object* v_a_1970_, lean_object* v_a_1971_){
_start:
{
uint8_t v_pu_boxed_1972_; lean_object* v_res_1973_; 
v_pu_boxed_1972_ = lean_unbox(v_pu_1964_);
v_res_1973_ = l_Lean_Compiler_LCNF_Probe_filterByJp(v_pu_boxed_1972_, v_f_1965_, v_a_1966_, v_a_1967_, v_a_1968_, v_a_1969_, v_a_1970_);
lean_dec(v_a_1970_);
lean_dec_ref(v_a_1969_);
lean_dec(v_a_1968_);
lean_dec_ref(v_a_1967_);
lean_dec_ref(v_a_1966_);
return v_res_1973_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go(uint8_t v_pu_1974_, lean_object* v_f_1975_, lean_object* v_a_1976_, lean_object* v_a_1977_, lean_object* v_a_1978_, lean_object* v_a_1979_, lean_object* v_a_1980_){
_start:
{
switch(lean_ptr_tag(v_a_1976_))
{
case 0:
{
lean_object* v_k_1982_; 
v_k_1982_ = lean_ctor_get(v_a_1976_, 1);
lean_inc_ref(v_k_1982_);
lean_dec_ref_known(v_a_1976_, 2);
v_a_1976_ = v_k_1982_;
goto _start;
}
case 1:
{
lean_object* v_decl_1984_; lean_object* v_k_1985_; lean_object* v___x_1986_; 
v_decl_1984_ = lean_ctor_get(v_a_1976_, 0);
lean_inc_ref_n(v_decl_1984_, 2);
v_k_1985_ = lean_ctor_get(v_a_1976_, 1);
lean_inc_ref(v_k_1985_);
lean_dec_ref_known(v_a_1976_, 2);
lean_inc_ref(v_f_1975_);
lean_inc(v_a_1980_);
lean_inc_ref(v_a_1979_);
lean_inc(v_a_1978_);
lean_inc_ref(v_a_1977_);
v___x_1986_ = lean_apply_6(v_f_1975_, v_decl_1984_, v_a_1977_, v_a_1978_, v_a_1979_, v_a_1980_, lean_box(0));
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
lean_inc_ref(v_f_1975_);
v___x_1990_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go(v_pu_1974_, v_f_1975_, v_value_1989_, v_a_1977_, v_a_1978_, v_a_1979_, v_a_1980_);
if (lean_ptr_tag(v___x_1990_) == 0)
{
lean_object* v_a_1991_; uint8_t v___x_1992_; 
v_a_1991_ = lean_ctor_get(v___x_1990_, 0);
v___x_1992_ = lean_unbox(v_a_1991_);
if (v___x_1992_ == 0)
{
lean_dec_ref_known(v___x_1990_, 1);
v_a_1976_ = v_k_1985_;
goto _start;
}
else
{
lean_dec_ref(v_k_1985_);
lean_dec_ref(v_f_1975_);
return v___x_1990_;
}
}
else
{
lean_dec_ref(v_k_1985_);
lean_dec_ref(v_f_1975_);
return v___x_1990_;
}
}
else
{
lean_dec_ref(v_k_1985_);
lean_dec_ref(v_decl_1984_);
lean_dec_ref(v_f_1975_);
return v___x_1986_;
}
}
else
{
lean_dec_ref(v_k_1985_);
lean_dec_ref(v_decl_1984_);
lean_dec_ref(v_f_1975_);
return v___x_1986_;
}
}
case 2:
{
lean_object* v_decl_1994_; lean_object* v_k_1995_; lean_object* v___x_1996_; 
v_decl_1994_ = lean_ctor_get(v_a_1976_, 0);
lean_inc_ref_n(v_decl_1994_, 2);
v_k_1995_ = lean_ctor_get(v_a_1976_, 1);
lean_inc_ref(v_k_1995_);
lean_dec_ref_known(v_a_1976_, 2);
lean_inc_ref(v_f_1975_);
lean_inc(v_a_1980_);
lean_inc_ref(v_a_1979_);
lean_inc(v_a_1978_);
lean_inc_ref(v_a_1977_);
v___x_1996_ = lean_apply_6(v_f_1975_, v_decl_1994_, v_a_1977_, v_a_1978_, v_a_1979_, v_a_1980_, lean_box(0));
if (lean_ptr_tag(v___x_1996_) == 0)
{
lean_object* v_a_1997_; uint8_t v___x_1998_; 
v_a_1997_ = lean_ctor_get(v___x_1996_, 0);
lean_inc(v_a_1997_);
v___x_1998_ = lean_unbox(v_a_1997_);
lean_dec(v_a_1997_);
if (v___x_1998_ == 0)
{
lean_object* v_value_1999_; lean_object* v___x_2000_; 
lean_dec_ref_known(v___x_1996_, 1);
v_value_1999_ = lean_ctor_get(v_decl_1994_, 4);
lean_inc_ref(v_value_1999_);
lean_dec_ref(v_decl_1994_);
lean_inc_ref(v_f_1975_);
v___x_2000_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go(v_pu_1974_, v_f_1975_, v_value_1999_, v_a_1977_, v_a_1978_, v_a_1979_, v_a_1980_);
if (lean_ptr_tag(v___x_2000_) == 0)
{
lean_object* v_a_2001_; uint8_t v___x_2002_; 
v_a_2001_ = lean_ctor_get(v___x_2000_, 0);
v___x_2002_ = lean_unbox(v_a_2001_);
if (v___x_2002_ == 0)
{
lean_dec_ref_known(v___x_2000_, 1);
v_a_1976_ = v_k_1995_;
goto _start;
}
else
{
lean_dec_ref(v_k_1995_);
lean_dec_ref(v_f_1975_);
return v___x_2000_;
}
}
else
{
lean_dec_ref(v_k_1995_);
lean_dec_ref(v_f_1975_);
return v___x_2000_;
}
}
else
{
lean_dec_ref(v_k_1995_);
lean_dec_ref(v_decl_1994_);
lean_dec_ref(v_f_1975_);
return v___x_1996_;
}
}
else
{
lean_dec_ref(v_k_1995_);
lean_dec_ref(v_decl_1994_);
lean_dec_ref(v_f_1975_);
return v___x_1996_;
}
}
case 4:
{
lean_object* v_cases_2004_; lean_object* v___x_2006_; uint8_t v_isShared_2007_; uint8_t v_isSharedCheck_2023_; 
v_cases_2004_ = lean_ctor_get(v_a_1976_, 0);
v_isSharedCheck_2023_ = !lean_is_exclusive(v_a_1976_);
if (v_isSharedCheck_2023_ == 0)
{
v___x_2006_ = v_a_1976_;
v_isShared_2007_ = v_isSharedCheck_2023_;
goto v_resetjp_2005_;
}
else
{
lean_inc(v_cases_2004_);
lean_dec(v_a_1976_);
v___x_2006_ = lean_box(0);
v_isShared_2007_ = v_isSharedCheck_2023_;
goto v_resetjp_2005_;
}
v_resetjp_2005_:
{
lean_object* v_alts_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; uint8_t v___x_2011_; 
v_alts_2008_ = lean_ctor_get(v_cases_2004_, 3);
lean_inc_ref(v_alts_2008_);
lean_dec_ref(v_cases_2004_);
v___x_2009_ = lean_unsigned_to_nat(0u);
v___x_2010_ = lean_array_get_size(v_alts_2008_);
v___x_2011_ = lean_nat_dec_lt(v___x_2009_, v___x_2010_);
if (v___x_2011_ == 0)
{
lean_object* v___x_2012_; lean_object* v___x_2014_; 
lean_dec_ref(v_alts_2008_);
lean_dec_ref(v_f_1975_);
v___x_2012_ = lean_box(v___x_2011_);
if (v_isShared_2007_ == 0)
{
lean_ctor_set_tag(v___x_2006_, 0);
lean_ctor_set(v___x_2006_, 0, v___x_2012_);
v___x_2014_ = v___x_2006_;
goto v_reusejp_2013_;
}
else
{
lean_object* v_reuseFailAlloc_2015_; 
v_reuseFailAlloc_2015_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2015_, 0, v___x_2012_);
v___x_2014_ = v_reuseFailAlloc_2015_;
goto v_reusejp_2013_;
}
v_reusejp_2013_:
{
return v___x_2014_;
}
}
else
{
if (v___x_2011_ == 0)
{
lean_object* v___x_2016_; lean_object* v___x_2018_; 
lean_dec_ref(v_alts_2008_);
lean_dec_ref(v_f_1975_);
v___x_2016_ = lean_box(v___x_2011_);
if (v_isShared_2007_ == 0)
{
lean_ctor_set_tag(v___x_2006_, 0);
lean_ctor_set(v___x_2006_, 0, v___x_2016_);
v___x_2018_ = v___x_2006_;
goto v_reusejp_2017_;
}
else
{
lean_object* v_reuseFailAlloc_2019_; 
v_reuseFailAlloc_2019_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2019_, 0, v___x_2016_);
v___x_2018_ = v_reuseFailAlloc_2019_;
goto v_reusejp_2017_;
}
v_reusejp_2017_:
{
return v___x_2018_;
}
}
else
{
size_t v___x_2020_; size_t v___x_2021_; lean_object* v___x_2022_; 
lean_del_object(v___x_2006_);
v___x_2020_ = ((size_t)0ULL);
v___x_2021_ = lean_usize_of_nat(v___x_2010_);
v___x_2022_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go_spec__0(v_pu_1974_, v_f_1975_, v_alts_2008_, v___x_2020_, v___x_2021_, v_a_1977_, v_a_1978_, v_a_1979_, v_a_1980_);
lean_dec_ref(v_alts_2008_);
return v___x_2022_;
}
}
}
}
case 7:
{
lean_object* v_k_2024_; 
v_k_2024_ = lean_ctor_get(v_a_1976_, 3);
lean_inc_ref(v_k_2024_);
lean_dec_ref_known(v_a_1976_, 4);
v_a_1976_ = v_k_2024_;
goto _start;
}
case 8:
{
lean_object* v_k_2026_; 
v_k_2026_ = lean_ctor_get(v_a_1976_, 3);
lean_inc_ref(v_k_2026_);
lean_dec_ref_known(v_a_1976_, 4);
v_a_1976_ = v_k_2026_;
goto _start;
}
case 9:
{
lean_object* v_k_2028_; 
v_k_2028_ = lean_ctor_get(v_a_1976_, 5);
lean_inc_ref(v_k_2028_);
lean_dec_ref_known(v_a_1976_, 6);
v_a_1976_ = v_k_2028_;
goto _start;
}
case 10:
{
lean_object* v_k_2030_; 
v_k_2030_ = lean_ctor_get(v_a_1976_, 2);
lean_inc_ref(v_k_2030_);
lean_dec_ref_known(v_a_1976_, 3);
v_a_1976_ = v_k_2030_;
goto _start;
}
case 11:
{
lean_object* v_k_2032_; 
v_k_2032_ = lean_ctor_get(v_a_1976_, 2);
lean_inc_ref(v_k_2032_);
lean_dec_ref_known(v_a_1976_, 3);
v_a_1976_ = v_k_2032_;
goto _start;
}
case 12:
{
lean_object* v_k_2034_; 
v_k_2034_ = lean_ctor_get(v_a_1976_, 3);
lean_inc_ref(v_k_2034_);
lean_dec_ref_known(v_a_1976_, 4);
v_a_1976_ = v_k_2034_;
goto _start;
}
case 13:
{
lean_object* v_k_2036_; 
v_k_2036_ = lean_ctor_get(v_a_1976_, 1);
lean_inc_ref(v_k_2036_);
lean_dec_ref_known(v_a_1976_, 2);
v_a_1976_ = v_k_2036_;
goto _start;
}
case 14:
{
lean_object* v_k_2038_; 
v_k_2038_ = lean_ctor_get(v_a_1976_, 3);
lean_inc_ref(v_k_2038_);
lean_dec_ref_known(v_a_1976_, 4);
v_a_1976_ = v_k_2038_;
goto _start;
}
default: 
{
uint8_t v___x_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; 
lean_dec_ref(v_a_1976_);
lean_dec_ref(v_f_1975_);
v___x_2040_ = 0;
v___x_2041_ = lean_box(v___x_2040_);
v___x_2042_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2042_, 0, v___x_2041_);
return v___x_2042_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go_spec__0(uint8_t v_pu_2043_, lean_object* v_f_2044_, lean_object* v_as_2045_, size_t v_i_2046_, size_t v_stop_2047_, lean_object* v___y_2048_, lean_object* v___y_2049_, lean_object* v___y_2050_, lean_object* v___y_2051_){
_start:
{
uint8_t v___x_2053_; 
v___x_2053_ = lean_usize_dec_eq(v_i_2046_, v_stop_2047_);
if (v___x_2053_ == 0)
{
uint8_t v___x_2054_; lean_object* v___y_2056_; lean_object* v___x_2071_; 
v___x_2054_ = 1;
v___x_2071_ = lean_array_uget_borrowed(v_as_2045_, v_i_2046_);
switch(lean_obj_tag(v___x_2071_))
{
case 0:
{
lean_object* v_code_2072_; 
v_code_2072_ = lean_ctor_get(v___x_2071_, 2);
lean_inc_ref(v_code_2072_);
v___y_2056_ = v_code_2072_;
goto v___jp_2055_;
}
case 1:
{
lean_object* v_code_2073_; 
v_code_2073_ = lean_ctor_get(v___x_2071_, 1);
lean_inc_ref(v_code_2073_);
v___y_2056_ = v_code_2073_;
goto v___jp_2055_;
}
case 2:
{
lean_object* v_code_2074_; 
v_code_2074_ = lean_ctor_get(v___x_2071_, 0);
lean_inc_ref(v_code_2074_);
v___y_2056_ = v_code_2074_;
goto v___jp_2055_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2055_:
{
lean_object* v___x_2057_; 
lean_inc_ref(v_f_2044_);
v___x_2057_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go(v_pu_2043_, v_f_2044_, v___y_2056_, v___y_2048_, v___y_2049_, v___y_2050_, v___y_2051_);
if (lean_ptr_tag(v___x_2057_) == 0)
{
lean_object* v_a_2058_; lean_object* v___x_2060_; uint8_t v_isShared_2061_; uint8_t v_isSharedCheck_2070_; 
v_a_2058_ = lean_ctor_get(v___x_2057_, 0);
v_isSharedCheck_2070_ = !lean_is_exclusive(v___x_2057_);
if (v_isSharedCheck_2070_ == 0)
{
v___x_2060_ = v___x_2057_;
v_isShared_2061_ = v_isSharedCheck_2070_;
goto v_resetjp_2059_;
}
else
{
lean_inc(v_a_2058_);
lean_dec(v___x_2057_);
v___x_2060_ = lean_box(0);
v_isShared_2061_ = v_isSharedCheck_2070_;
goto v_resetjp_2059_;
}
v_resetjp_2059_:
{
uint8_t v___x_2062_; 
v___x_2062_ = lean_unbox(v_a_2058_);
lean_dec(v_a_2058_);
if (v___x_2062_ == 0)
{
size_t v___x_2063_; size_t v___x_2064_; 
lean_del_object(v___x_2060_);
v___x_2063_ = ((size_t)1ULL);
v___x_2064_ = lean_usize_add(v_i_2046_, v___x_2063_);
v_i_2046_ = v___x_2064_;
goto _start;
}
else
{
lean_object* v___x_2066_; lean_object* v___x_2068_; 
lean_dec_ref(v_f_2044_);
v___x_2066_ = lean_box(v___x_2054_);
if (v_isShared_2061_ == 0)
{
lean_ctor_set(v___x_2060_, 0, v___x_2066_);
v___x_2068_ = v___x_2060_;
goto v_reusejp_2067_;
}
else
{
lean_object* v_reuseFailAlloc_2069_; 
v_reuseFailAlloc_2069_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2069_, 0, v___x_2066_);
v___x_2068_ = v_reuseFailAlloc_2069_;
goto v_reusejp_2067_;
}
v_reusejp_2067_:
{
return v___x_2068_;
}
}
}
}
else
{
lean_dec_ref(v_f_2044_);
return v___x_2057_;
}
}
}
else
{
uint8_t v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; 
lean_dec_ref(v_f_2044_);
v___x_2075_ = 0;
v___x_2076_ = lean_box(v___x_2075_);
v___x_2077_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2077_, 0, v___x_2076_);
return v___x_2077_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go_spec__0___boxed(lean_object* v_pu_2078_, lean_object* v_f_2079_, lean_object* v_as_2080_, lean_object* v_i_2081_, lean_object* v_stop_2082_, lean_object* v___y_2083_, lean_object* v___y_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_){
_start:
{
uint8_t v_pu_boxed_2088_; size_t v_i_boxed_2089_; size_t v_stop_boxed_2090_; lean_object* v_res_2091_; 
v_pu_boxed_2088_ = lean_unbox(v_pu_2078_);
v_i_boxed_2089_ = lean_unbox_usize(v_i_2081_);
lean_dec(v_i_2081_);
v_stop_boxed_2090_ = lean_unbox_usize(v_stop_2082_);
lean_dec(v_stop_2082_);
v_res_2091_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go_spec__0(v_pu_boxed_2088_, v_f_2079_, v_as_2080_, v_i_boxed_2089_, v_stop_boxed_2090_, v___y_2083_, v___y_2084_, v___y_2085_, v___y_2086_);
lean_dec(v___y_2086_);
lean_dec_ref(v___y_2085_);
lean_dec(v___y_2084_);
lean_dec_ref(v___y_2083_);
lean_dec_ref(v_as_2080_);
return v_res_2091_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go___boxed(lean_object* v_pu_2092_, lean_object* v_f_2093_, lean_object* v_a_2094_, lean_object* v_a_2095_, lean_object* v_a_2096_, lean_object* v_a_2097_, lean_object* v_a_2098_, lean_object* v_a_2099_){
_start:
{
uint8_t v_pu_boxed_2100_; lean_object* v_res_2101_; 
v_pu_boxed_2100_ = lean_unbox(v_pu_2092_);
v_res_2101_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go(v_pu_boxed_2100_, v_f_2093_, v_a_2094_, v_a_2095_, v_a_2096_, v_a_2097_, v_a_2098_);
lean_dec(v_a_2098_);
lean_dec_ref(v_a_2097_);
lean_dec(v_a_2096_);
lean_dec_ref(v_a_2095_);
return v_res_2101_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFunDecl_spec__0(uint8_t v_pu_2102_, lean_object* v_f_2103_, lean_object* v_as_2104_, size_t v_i_2105_, size_t v_stop_2106_, lean_object* v_b_2107_, lean_object* v___y_2108_, lean_object* v___y_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_){
_start:
{
lean_object* v_a_2114_; uint8_t v___x_2118_; 
v___x_2118_ = lean_usize_dec_eq(v_i_2105_, v_stop_2106_);
if (v___x_2118_ == 0)
{
lean_object* v___x_2119_; lean_object* v_value_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; 
v___x_2119_ = lean_array_uget_borrowed(v_as_2104_, v_i_2105_);
v_value_2120_ = lean_ctor_get(v___x_2119_, 1);
v___x_2121_ = lean_box(v_pu_2102_);
lean_inc_ref(v_f_2103_);
v___x_2122_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go___boxed), 8, 2);
lean_closure_set(v___x_2122_, 0, v___x_2121_);
lean_closure_set(v___x_2122_, 1, v_f_2103_);
lean_inc_ref(v_value_2120_);
v___x_2123_ = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_value_2120_, v___x_2122_, v___y_2108_, v___y_2109_, v___y_2110_, v___y_2111_);
if (lean_ptr_tag(v___x_2123_) == 0)
{
lean_object* v_a_2124_; uint8_t v___x_2125_; 
v_a_2124_ = lean_ctor_get(v___x_2123_, 0);
lean_inc(v_a_2124_);
lean_dec_ref_known(v___x_2123_, 1);
v___x_2125_ = lean_unbox(v_a_2124_);
lean_dec(v_a_2124_);
if (v___x_2125_ == 0)
{
v_a_2114_ = v_b_2107_;
goto v___jp_2113_;
}
else
{
lean_object* v___x_2126_; 
lean_inc(v___x_2119_);
v___x_2126_ = lean_array_push(v_b_2107_, v___x_2119_);
v_a_2114_ = v___x_2126_;
goto v___jp_2113_;
}
}
else
{
lean_object* v_a_2127_; lean_object* v___x_2129_; uint8_t v_isShared_2130_; uint8_t v_isSharedCheck_2134_; 
lean_dec_ref(v_b_2107_);
lean_dec_ref(v_f_2103_);
v_a_2127_ = lean_ctor_get(v___x_2123_, 0);
v_isSharedCheck_2134_ = !lean_is_exclusive(v___x_2123_);
if (v_isSharedCheck_2134_ == 0)
{
v___x_2129_ = v___x_2123_;
v_isShared_2130_ = v_isSharedCheck_2134_;
goto v_resetjp_2128_;
}
else
{
lean_inc(v_a_2127_);
lean_dec(v___x_2123_);
v___x_2129_ = lean_box(0);
v_isShared_2130_ = v_isSharedCheck_2134_;
goto v_resetjp_2128_;
}
v_resetjp_2128_:
{
lean_object* v___x_2132_; 
if (v_isShared_2130_ == 0)
{
v___x_2132_ = v___x_2129_;
goto v_reusejp_2131_;
}
else
{
lean_object* v_reuseFailAlloc_2133_; 
v_reuseFailAlloc_2133_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2133_, 0, v_a_2127_);
v___x_2132_ = v_reuseFailAlloc_2133_;
goto v_reusejp_2131_;
}
v_reusejp_2131_:
{
return v___x_2132_;
}
}
}
}
else
{
lean_object* v___x_2135_; 
lean_dec_ref(v_f_2103_);
v___x_2135_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2135_, 0, v_b_2107_);
return v___x_2135_;
}
v___jp_2113_:
{
size_t v___x_2115_; size_t v___x_2116_; 
v___x_2115_ = ((size_t)1ULL);
v___x_2116_ = lean_usize_add(v_i_2105_, v___x_2115_);
v_i_2105_ = v___x_2116_;
v_b_2107_ = v_a_2114_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFunDecl_spec__0___boxed(lean_object* v_pu_2136_, lean_object* v_f_2137_, lean_object* v_as_2138_, lean_object* v_i_2139_, lean_object* v_stop_2140_, lean_object* v_b_2141_, lean_object* v___y_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_){
_start:
{
uint8_t v_pu_boxed_2147_; size_t v_i_boxed_2148_; size_t v_stop_boxed_2149_; lean_object* v_res_2150_; 
v_pu_boxed_2147_ = lean_unbox(v_pu_2136_);
v_i_boxed_2148_ = lean_unbox_usize(v_i_2139_);
lean_dec(v_i_2139_);
v_stop_boxed_2149_ = lean_unbox_usize(v_stop_2140_);
lean_dec(v_stop_2140_);
v_res_2150_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFunDecl_spec__0(v_pu_boxed_2147_, v_f_2137_, v_as_2138_, v_i_boxed_2148_, v_stop_boxed_2149_, v_b_2141_, v___y_2142_, v___y_2143_, v___y_2144_, v___y_2145_);
lean_dec(v___y_2145_);
lean_dec_ref(v___y_2144_);
lean_dec(v___y_2143_);
lean_dec_ref(v___y_2142_);
lean_dec_ref(v_as_2138_);
return v_res_2150_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByFunDecl(uint8_t v_pu_2151_, lean_object* v_f_2152_, lean_object* v_a_2153_, lean_object* v_a_2154_, lean_object* v_a_2155_, lean_object* v_a_2156_, lean_object* v_a_2157_){
_start:
{
lean_object* v___x_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; uint8_t v___x_2162_; 
v___x_2159_ = lean_unsigned_to_nat(0u);
v___x_2160_ = lean_array_get_size(v_a_2153_);
v___x_2161_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0));
v___x_2162_ = lean_nat_dec_lt(v___x_2159_, v___x_2160_);
if (v___x_2162_ == 0)
{
lean_object* v___x_2163_; 
lean_dec_ref(v_f_2152_);
v___x_2163_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2163_, 0, v___x_2161_);
return v___x_2163_;
}
else
{
size_t v___x_2164_; size_t v___x_2165_; lean_object* v___x_2166_; 
v___x_2164_ = ((size_t)0ULL);
v___x_2165_ = lean_usize_of_nat(v___x_2160_);
v___x_2166_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFunDecl_spec__0(v_pu_2151_, v_f_2152_, v_a_2153_, v___x_2164_, v___x_2165_, v___x_2161_, v_a_2154_, v_a_2155_, v_a_2156_, v_a_2157_);
return v___x_2166_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByFunDecl___boxed(lean_object* v_pu_2167_, lean_object* v_f_2168_, lean_object* v_a_2169_, lean_object* v_a_2170_, lean_object* v_a_2171_, lean_object* v_a_2172_, lean_object* v_a_2173_, lean_object* v_a_2174_){
_start:
{
uint8_t v_pu_boxed_2175_; lean_object* v_res_2176_; 
v_pu_boxed_2175_ = lean_unbox(v_pu_2167_);
v_res_2176_ = l_Lean_Compiler_LCNF_Probe_filterByFunDecl(v_pu_boxed_2175_, v_f_2168_, v_a_2169_, v_a_2170_, v_a_2171_, v_a_2172_, v_a_2173_);
lean_dec(v_a_2173_);
lean_dec_ref(v_a_2172_);
lean_dec(v_a_2171_);
lean_dec_ref(v_a_2170_);
lean_dec_ref(v_a_2169_);
return v_res_2176_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go(uint8_t v_pu_2177_, lean_object* v_f_2178_, lean_object* v_a_2179_, lean_object* v_a_2180_, lean_object* v_a_2181_, lean_object* v_a_2182_, lean_object* v_a_2183_){
_start:
{
switch(lean_ptr_tag(v_a_2179_))
{
case 0:
{
lean_object* v_k_2185_; 
v_k_2185_ = lean_ctor_get(v_a_2179_, 1);
lean_inc_ref(v_k_2185_);
lean_dec_ref_known(v_a_2179_, 2);
v_a_2179_ = v_k_2185_;
goto _start;
}
case 1:
{
lean_object* v_decl_2187_; lean_object* v_k_2188_; lean_object* v_value_2189_; lean_object* v___x_2190_; 
v_decl_2187_ = lean_ctor_get(v_a_2179_, 0);
lean_inc_ref(v_decl_2187_);
v_k_2188_ = lean_ctor_get(v_a_2179_, 1);
lean_inc_ref(v_k_2188_);
lean_dec_ref_known(v_a_2179_, 2);
v_value_2189_ = lean_ctor_get(v_decl_2187_, 4);
lean_inc_ref(v_value_2189_);
lean_dec_ref(v_decl_2187_);
lean_inc_ref(v_f_2178_);
v___x_2190_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go(v_pu_2177_, v_f_2178_, v_value_2189_, v_a_2180_, v_a_2181_, v_a_2182_, v_a_2183_);
if (lean_ptr_tag(v___x_2190_) == 0)
{
lean_object* v_a_2191_; uint8_t v___x_2192_; 
v_a_2191_ = lean_ctor_get(v___x_2190_, 0);
v___x_2192_ = lean_unbox(v_a_2191_);
if (v___x_2192_ == 0)
{
lean_dec_ref_known(v___x_2190_, 1);
v_a_2179_ = v_k_2188_;
goto _start;
}
else
{
lean_dec_ref(v_k_2188_);
lean_dec_ref(v_f_2178_);
return v___x_2190_;
}
}
else
{
lean_dec_ref(v_k_2188_);
lean_dec_ref(v_f_2178_);
return v___x_2190_;
}
}
case 2:
{
lean_object* v_decl_2194_; lean_object* v_k_2195_; lean_object* v_value_2196_; lean_object* v___x_2197_; 
v_decl_2194_ = lean_ctor_get(v_a_2179_, 0);
lean_inc_ref(v_decl_2194_);
v_k_2195_ = lean_ctor_get(v_a_2179_, 1);
lean_inc_ref(v_k_2195_);
lean_dec_ref_known(v_a_2179_, 2);
v_value_2196_ = lean_ctor_get(v_decl_2194_, 4);
lean_inc_ref(v_value_2196_);
lean_dec_ref(v_decl_2194_);
lean_inc_ref(v_f_2178_);
v___x_2197_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go(v_pu_2177_, v_f_2178_, v_value_2196_, v_a_2180_, v_a_2181_, v_a_2182_, v_a_2183_);
if (lean_ptr_tag(v___x_2197_) == 0)
{
lean_object* v_a_2198_; uint8_t v___x_2199_; 
v_a_2198_ = lean_ctor_get(v___x_2197_, 0);
v___x_2199_ = lean_unbox(v_a_2198_);
if (v___x_2199_ == 0)
{
lean_dec_ref_known(v___x_2197_, 1);
v_a_2179_ = v_k_2195_;
goto _start;
}
else
{
lean_dec_ref(v_k_2195_);
lean_dec_ref(v_f_2178_);
return v___x_2197_;
}
}
else
{
lean_dec_ref(v_k_2195_);
lean_dec_ref(v_f_2178_);
return v___x_2197_;
}
}
case 4:
{
lean_object* v_cases_2201_; lean_object* v___x_2202_; 
v_cases_2201_ = lean_ctor_get(v_a_2179_, 0);
lean_inc_ref_n(v_cases_2201_, 2);
lean_dec_ref_known(v_a_2179_, 1);
lean_inc_ref(v_f_2178_);
lean_inc(v_a_2183_);
lean_inc_ref(v_a_2182_);
lean_inc(v_a_2181_);
lean_inc_ref(v_a_2180_);
v___x_2202_ = lean_apply_6(v_f_2178_, v_cases_2201_, v_a_2180_, v_a_2181_, v_a_2182_, v_a_2183_, lean_box(0));
if (lean_ptr_tag(v___x_2202_) == 0)
{
lean_object* v_a_2203_; uint8_t v___x_2204_; 
v_a_2203_ = lean_ctor_get(v___x_2202_, 0);
lean_inc(v_a_2203_);
v___x_2204_ = lean_unbox(v_a_2203_);
lean_dec(v_a_2203_);
if (v___x_2204_ == 0)
{
lean_object* v___x_2206_; uint8_t v_isShared_2207_; uint8_t v_isSharedCheck_2223_; 
v_isSharedCheck_2223_ = !lean_is_exclusive(v___x_2202_);
if (v_isSharedCheck_2223_ == 0)
{
lean_object* v_unused_2224_; 
v_unused_2224_ = lean_ctor_get(v___x_2202_, 0);
lean_dec(v_unused_2224_);
v___x_2206_ = v___x_2202_;
v_isShared_2207_ = v_isSharedCheck_2223_;
goto v_resetjp_2205_;
}
else
{
lean_dec(v___x_2202_);
v___x_2206_ = lean_box(0);
v_isShared_2207_ = v_isSharedCheck_2223_;
goto v_resetjp_2205_;
}
v_resetjp_2205_:
{
lean_object* v_alts_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; uint8_t v___x_2211_; 
v_alts_2208_ = lean_ctor_get(v_cases_2201_, 3);
lean_inc_ref(v_alts_2208_);
lean_dec_ref(v_cases_2201_);
v___x_2209_ = lean_unsigned_to_nat(0u);
v___x_2210_ = lean_array_get_size(v_alts_2208_);
v___x_2211_ = lean_nat_dec_lt(v___x_2209_, v___x_2210_);
if (v___x_2211_ == 0)
{
lean_object* v___x_2212_; lean_object* v___x_2214_; 
lean_dec_ref(v_alts_2208_);
lean_dec_ref(v_f_2178_);
v___x_2212_ = lean_box(v___x_2211_);
if (v_isShared_2207_ == 0)
{
lean_ctor_set(v___x_2206_, 0, v___x_2212_);
v___x_2214_ = v___x_2206_;
goto v_reusejp_2213_;
}
else
{
lean_object* v_reuseFailAlloc_2215_; 
v_reuseFailAlloc_2215_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2215_, 0, v___x_2212_);
v___x_2214_ = v_reuseFailAlloc_2215_;
goto v_reusejp_2213_;
}
v_reusejp_2213_:
{
return v___x_2214_;
}
}
else
{
if (v___x_2211_ == 0)
{
lean_object* v___x_2216_; lean_object* v___x_2218_; 
lean_dec_ref(v_alts_2208_);
lean_dec_ref(v_f_2178_);
v___x_2216_ = lean_box(v___x_2211_);
if (v_isShared_2207_ == 0)
{
lean_ctor_set(v___x_2206_, 0, v___x_2216_);
v___x_2218_ = v___x_2206_;
goto v_reusejp_2217_;
}
else
{
lean_object* v_reuseFailAlloc_2219_; 
v_reuseFailAlloc_2219_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2219_, 0, v___x_2216_);
v___x_2218_ = v_reuseFailAlloc_2219_;
goto v_reusejp_2217_;
}
v_reusejp_2217_:
{
return v___x_2218_;
}
}
else
{
size_t v___x_2220_; size_t v___x_2221_; lean_object* v___x_2222_; 
lean_del_object(v___x_2206_);
v___x_2220_ = ((size_t)0ULL);
v___x_2221_ = lean_usize_of_nat(v___x_2210_);
v___x_2222_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go_spec__0(v_pu_2177_, v_f_2178_, v_alts_2208_, v___x_2220_, v___x_2221_, v_a_2180_, v_a_2181_, v_a_2182_, v_a_2183_);
lean_dec_ref(v_alts_2208_);
return v___x_2222_;
}
}
}
}
else
{
lean_dec_ref(v_cases_2201_);
lean_dec_ref(v_f_2178_);
return v___x_2202_;
}
}
else
{
lean_dec_ref(v_cases_2201_);
lean_dec_ref(v_f_2178_);
return v___x_2202_;
}
}
case 7:
{
lean_object* v_k_2225_; 
v_k_2225_ = lean_ctor_get(v_a_2179_, 3);
lean_inc_ref(v_k_2225_);
lean_dec_ref_known(v_a_2179_, 4);
v_a_2179_ = v_k_2225_;
goto _start;
}
case 8:
{
lean_object* v_k_2227_; 
v_k_2227_ = lean_ctor_get(v_a_2179_, 3);
lean_inc_ref(v_k_2227_);
lean_dec_ref_known(v_a_2179_, 4);
v_a_2179_ = v_k_2227_;
goto _start;
}
case 9:
{
lean_object* v_k_2229_; 
v_k_2229_ = lean_ctor_get(v_a_2179_, 5);
lean_inc_ref(v_k_2229_);
lean_dec_ref_known(v_a_2179_, 6);
v_a_2179_ = v_k_2229_;
goto _start;
}
case 10:
{
lean_object* v_k_2231_; 
v_k_2231_ = lean_ctor_get(v_a_2179_, 2);
lean_inc_ref(v_k_2231_);
lean_dec_ref_known(v_a_2179_, 3);
v_a_2179_ = v_k_2231_;
goto _start;
}
case 11:
{
lean_object* v_k_2233_; 
v_k_2233_ = lean_ctor_get(v_a_2179_, 2);
lean_inc_ref(v_k_2233_);
lean_dec_ref_known(v_a_2179_, 3);
v_a_2179_ = v_k_2233_;
goto _start;
}
case 12:
{
lean_object* v_k_2235_; 
v_k_2235_ = lean_ctor_get(v_a_2179_, 3);
lean_inc_ref(v_k_2235_);
lean_dec_ref_known(v_a_2179_, 4);
v_a_2179_ = v_k_2235_;
goto _start;
}
case 13:
{
lean_object* v_k_2237_; 
v_k_2237_ = lean_ctor_get(v_a_2179_, 1);
lean_inc_ref(v_k_2237_);
lean_dec_ref_known(v_a_2179_, 2);
v_a_2179_ = v_k_2237_;
goto _start;
}
case 14:
{
lean_object* v_k_2239_; 
v_k_2239_ = lean_ctor_get(v_a_2179_, 3);
lean_inc_ref(v_k_2239_);
lean_dec_ref_known(v_a_2179_, 4);
v_a_2179_ = v_k_2239_;
goto _start;
}
default: 
{
uint8_t v___x_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; 
lean_dec_ref(v_a_2179_);
lean_dec_ref(v_f_2178_);
v___x_2241_ = 0;
v___x_2242_ = lean_box(v___x_2241_);
v___x_2243_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2243_, 0, v___x_2242_);
return v___x_2243_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go_spec__0(uint8_t v_pu_2244_, lean_object* v_f_2245_, lean_object* v_as_2246_, size_t v_i_2247_, size_t v_stop_2248_, lean_object* v___y_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_){
_start:
{
uint8_t v___x_2254_; 
v___x_2254_ = lean_usize_dec_eq(v_i_2247_, v_stop_2248_);
if (v___x_2254_ == 0)
{
uint8_t v___x_2255_; lean_object* v___y_2257_; lean_object* v___x_2272_; 
v___x_2255_ = 1;
v___x_2272_ = lean_array_uget_borrowed(v_as_2246_, v_i_2247_);
switch(lean_obj_tag(v___x_2272_))
{
case 0:
{
lean_object* v_code_2273_; 
v_code_2273_ = lean_ctor_get(v___x_2272_, 2);
lean_inc_ref(v_code_2273_);
v___y_2257_ = v_code_2273_;
goto v___jp_2256_;
}
case 1:
{
lean_object* v_code_2274_; 
v_code_2274_ = lean_ctor_get(v___x_2272_, 1);
lean_inc_ref(v_code_2274_);
v___y_2257_ = v_code_2274_;
goto v___jp_2256_;
}
case 2:
{
lean_object* v_code_2275_; 
v_code_2275_ = lean_ctor_get(v___x_2272_, 0);
lean_inc_ref(v_code_2275_);
v___y_2257_ = v_code_2275_;
goto v___jp_2256_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2256_:
{
lean_object* v___x_2258_; 
lean_inc_ref(v_f_2245_);
v___x_2258_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go(v_pu_2244_, v_f_2245_, v___y_2257_, v___y_2249_, v___y_2250_, v___y_2251_, v___y_2252_);
if (lean_ptr_tag(v___x_2258_) == 0)
{
lean_object* v_a_2259_; lean_object* v___x_2261_; uint8_t v_isShared_2262_; uint8_t v_isSharedCheck_2271_; 
v_a_2259_ = lean_ctor_get(v___x_2258_, 0);
v_isSharedCheck_2271_ = !lean_is_exclusive(v___x_2258_);
if (v_isSharedCheck_2271_ == 0)
{
v___x_2261_ = v___x_2258_;
v_isShared_2262_ = v_isSharedCheck_2271_;
goto v_resetjp_2260_;
}
else
{
lean_inc(v_a_2259_);
lean_dec(v___x_2258_);
v___x_2261_ = lean_box(0);
v_isShared_2262_ = v_isSharedCheck_2271_;
goto v_resetjp_2260_;
}
v_resetjp_2260_:
{
uint8_t v___x_2263_; 
v___x_2263_ = lean_unbox(v_a_2259_);
lean_dec(v_a_2259_);
if (v___x_2263_ == 0)
{
size_t v___x_2264_; size_t v___x_2265_; 
lean_del_object(v___x_2261_);
v___x_2264_ = ((size_t)1ULL);
v___x_2265_ = lean_usize_add(v_i_2247_, v___x_2264_);
v_i_2247_ = v___x_2265_;
goto _start;
}
else
{
lean_object* v___x_2267_; lean_object* v___x_2269_; 
lean_dec_ref(v_f_2245_);
v___x_2267_ = lean_box(v___x_2255_);
if (v_isShared_2262_ == 0)
{
lean_ctor_set(v___x_2261_, 0, v___x_2267_);
v___x_2269_ = v___x_2261_;
goto v_reusejp_2268_;
}
else
{
lean_object* v_reuseFailAlloc_2270_; 
v_reuseFailAlloc_2270_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2270_, 0, v___x_2267_);
v___x_2269_ = v_reuseFailAlloc_2270_;
goto v_reusejp_2268_;
}
v_reusejp_2268_:
{
return v___x_2269_;
}
}
}
}
else
{
lean_dec_ref(v_f_2245_);
return v___x_2258_;
}
}
}
else
{
uint8_t v___x_2276_; lean_object* v___x_2277_; lean_object* v___x_2278_; 
lean_dec_ref(v_f_2245_);
v___x_2276_ = 0;
v___x_2277_ = lean_box(v___x_2276_);
v___x_2278_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2278_, 0, v___x_2277_);
return v___x_2278_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go_spec__0___boxed(lean_object* v_pu_2279_, lean_object* v_f_2280_, lean_object* v_as_2281_, lean_object* v_i_2282_, lean_object* v_stop_2283_, lean_object* v___y_2284_, lean_object* v___y_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_, lean_object* v___y_2288_){
_start:
{
uint8_t v_pu_boxed_2289_; size_t v_i_boxed_2290_; size_t v_stop_boxed_2291_; lean_object* v_res_2292_; 
v_pu_boxed_2289_ = lean_unbox(v_pu_2279_);
v_i_boxed_2290_ = lean_unbox_usize(v_i_2282_);
lean_dec(v_i_2282_);
v_stop_boxed_2291_ = lean_unbox_usize(v_stop_2283_);
lean_dec(v_stop_2283_);
v_res_2292_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go_spec__0(v_pu_boxed_2289_, v_f_2280_, v_as_2281_, v_i_boxed_2290_, v_stop_boxed_2291_, v___y_2284_, v___y_2285_, v___y_2286_, v___y_2287_);
lean_dec(v___y_2287_);
lean_dec_ref(v___y_2286_);
lean_dec(v___y_2285_);
lean_dec_ref(v___y_2284_);
lean_dec_ref(v_as_2281_);
return v_res_2292_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go___boxed(lean_object* v_pu_2293_, lean_object* v_f_2294_, lean_object* v_a_2295_, lean_object* v_a_2296_, lean_object* v_a_2297_, lean_object* v_a_2298_, lean_object* v_a_2299_, lean_object* v_a_2300_){
_start:
{
uint8_t v_pu_boxed_2301_; lean_object* v_res_2302_; 
v_pu_boxed_2301_ = lean_unbox(v_pu_2293_);
v_res_2302_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go(v_pu_boxed_2301_, v_f_2294_, v_a_2295_, v_a_2296_, v_a_2297_, v_a_2298_, v_a_2299_);
lean_dec(v_a_2299_);
lean_dec_ref(v_a_2298_);
lean_dec(v_a_2297_);
lean_dec_ref(v_a_2296_);
return v_res_2302_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByCases_spec__0(uint8_t v_pu_2303_, lean_object* v_f_2304_, lean_object* v_as_2305_, size_t v_i_2306_, size_t v_stop_2307_, lean_object* v_b_2308_, lean_object* v___y_2309_, lean_object* v___y_2310_, lean_object* v___y_2311_, lean_object* v___y_2312_){
_start:
{
lean_object* v_a_2315_; uint8_t v___x_2319_; 
v___x_2319_ = lean_usize_dec_eq(v_i_2306_, v_stop_2307_);
if (v___x_2319_ == 0)
{
lean_object* v___x_2320_; lean_object* v_value_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; lean_object* v___x_2324_; 
v___x_2320_ = lean_array_uget_borrowed(v_as_2305_, v_i_2306_);
v_value_2321_ = lean_ctor_get(v___x_2320_, 1);
v___x_2322_ = lean_box(v_pu_2303_);
lean_inc_ref(v_f_2304_);
v___x_2323_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go___boxed), 8, 2);
lean_closure_set(v___x_2323_, 0, v___x_2322_);
lean_closure_set(v___x_2323_, 1, v_f_2304_);
lean_inc_ref(v_value_2321_);
v___x_2324_ = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_value_2321_, v___x_2323_, v___y_2309_, v___y_2310_, v___y_2311_, v___y_2312_);
if (lean_ptr_tag(v___x_2324_) == 0)
{
lean_object* v_a_2325_; uint8_t v___x_2326_; 
v_a_2325_ = lean_ctor_get(v___x_2324_, 0);
lean_inc(v_a_2325_);
lean_dec_ref_known(v___x_2324_, 1);
v___x_2326_ = lean_unbox(v_a_2325_);
lean_dec(v_a_2325_);
if (v___x_2326_ == 0)
{
v_a_2315_ = v_b_2308_;
goto v___jp_2314_;
}
else
{
lean_object* v___x_2327_; 
lean_inc(v___x_2320_);
v___x_2327_ = lean_array_push(v_b_2308_, v___x_2320_);
v_a_2315_ = v___x_2327_;
goto v___jp_2314_;
}
}
else
{
lean_object* v_a_2328_; lean_object* v___x_2330_; uint8_t v_isShared_2331_; uint8_t v_isSharedCheck_2335_; 
lean_dec_ref(v_b_2308_);
lean_dec_ref(v_f_2304_);
v_a_2328_ = lean_ctor_get(v___x_2324_, 0);
v_isSharedCheck_2335_ = !lean_is_exclusive(v___x_2324_);
if (v_isSharedCheck_2335_ == 0)
{
v___x_2330_ = v___x_2324_;
v_isShared_2331_ = v_isSharedCheck_2335_;
goto v_resetjp_2329_;
}
else
{
lean_inc(v_a_2328_);
lean_dec(v___x_2324_);
v___x_2330_ = lean_box(0);
v_isShared_2331_ = v_isSharedCheck_2335_;
goto v_resetjp_2329_;
}
v_resetjp_2329_:
{
lean_object* v___x_2333_; 
if (v_isShared_2331_ == 0)
{
v___x_2333_ = v___x_2330_;
goto v_reusejp_2332_;
}
else
{
lean_object* v_reuseFailAlloc_2334_; 
v_reuseFailAlloc_2334_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2334_, 0, v_a_2328_);
v___x_2333_ = v_reuseFailAlloc_2334_;
goto v_reusejp_2332_;
}
v_reusejp_2332_:
{
return v___x_2333_;
}
}
}
}
else
{
lean_object* v___x_2336_; 
lean_dec_ref(v_f_2304_);
v___x_2336_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2336_, 0, v_b_2308_);
return v___x_2336_;
}
v___jp_2314_:
{
size_t v___x_2316_; size_t v___x_2317_; 
v___x_2316_ = ((size_t)1ULL);
v___x_2317_ = lean_usize_add(v_i_2306_, v___x_2316_);
v_i_2306_ = v___x_2317_;
v_b_2308_ = v_a_2315_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByCases_spec__0___boxed(lean_object* v_pu_2337_, lean_object* v_f_2338_, lean_object* v_as_2339_, lean_object* v_i_2340_, lean_object* v_stop_2341_, lean_object* v_b_2342_, lean_object* v___y_2343_, lean_object* v___y_2344_, lean_object* v___y_2345_, lean_object* v___y_2346_, lean_object* v___y_2347_){
_start:
{
uint8_t v_pu_boxed_2348_; size_t v_i_boxed_2349_; size_t v_stop_boxed_2350_; lean_object* v_res_2351_; 
v_pu_boxed_2348_ = lean_unbox(v_pu_2337_);
v_i_boxed_2349_ = lean_unbox_usize(v_i_2340_);
lean_dec(v_i_2340_);
v_stop_boxed_2350_ = lean_unbox_usize(v_stop_2341_);
lean_dec(v_stop_2341_);
v_res_2351_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByCases_spec__0(v_pu_boxed_2348_, v_f_2338_, v_as_2339_, v_i_boxed_2349_, v_stop_boxed_2350_, v_b_2342_, v___y_2343_, v___y_2344_, v___y_2345_, v___y_2346_);
lean_dec(v___y_2346_);
lean_dec_ref(v___y_2345_);
lean_dec(v___y_2344_);
lean_dec_ref(v___y_2343_);
lean_dec_ref(v_as_2339_);
return v_res_2351_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByCases(uint8_t v_pu_2352_, lean_object* v_f_2353_, lean_object* v_a_2354_, lean_object* v_a_2355_, lean_object* v_a_2356_, lean_object* v_a_2357_, lean_object* v_a_2358_){
_start:
{
lean_object* v___x_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; uint8_t v___x_2363_; 
v___x_2360_ = lean_unsigned_to_nat(0u);
v___x_2361_ = lean_array_get_size(v_a_2354_);
v___x_2362_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0));
v___x_2363_ = lean_nat_dec_lt(v___x_2360_, v___x_2361_);
if (v___x_2363_ == 0)
{
lean_object* v___x_2364_; 
lean_dec_ref(v_f_2353_);
v___x_2364_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2364_, 0, v___x_2362_);
return v___x_2364_;
}
else
{
size_t v___x_2365_; size_t v___x_2366_; lean_object* v___x_2367_; 
v___x_2365_ = ((size_t)0ULL);
v___x_2366_ = lean_usize_of_nat(v___x_2361_);
v___x_2367_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByCases_spec__0(v_pu_2352_, v_f_2353_, v_a_2354_, v___x_2365_, v___x_2366_, v___x_2362_, v_a_2355_, v_a_2356_, v_a_2357_, v_a_2358_);
return v___x_2367_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByCases___boxed(lean_object* v_pu_2368_, lean_object* v_f_2369_, lean_object* v_a_2370_, lean_object* v_a_2371_, lean_object* v_a_2372_, lean_object* v_a_2373_, lean_object* v_a_2374_, lean_object* v_a_2375_){
_start:
{
uint8_t v_pu_boxed_2376_; lean_object* v_res_2377_; 
v_pu_boxed_2376_ = lean_unbox(v_pu_2368_);
v_res_2377_ = l_Lean_Compiler_LCNF_Probe_filterByCases(v_pu_boxed_2376_, v_f_2369_, v_a_2370_, v_a_2371_, v_a_2372_, v_a_2373_, v_a_2374_);
lean_dec(v_a_2374_);
lean_dec_ref(v_a_2373_);
lean_dec(v_a_2372_);
lean_dec_ref(v_a_2371_);
lean_dec_ref(v_a_2370_);
return v_res_2377_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go(uint8_t v_pu_2378_, lean_object* v_f_2379_, lean_object* v_a_2380_, lean_object* v_a_2381_, lean_object* v_a_2382_, lean_object* v_a_2383_, lean_object* v_a_2384_){
_start:
{
switch(lean_ptr_tag(v_a_2380_))
{
case 0:
{
lean_object* v_k_2386_; 
v_k_2386_ = lean_ctor_get(v_a_2380_, 1);
lean_inc_ref(v_k_2386_);
lean_dec_ref_known(v_a_2380_, 2);
v_a_2380_ = v_k_2386_;
goto _start;
}
case 1:
{
lean_object* v_decl_2388_; lean_object* v_k_2389_; lean_object* v_value_2390_; lean_object* v___x_2391_; 
v_decl_2388_ = lean_ctor_get(v_a_2380_, 0);
lean_inc_ref(v_decl_2388_);
v_k_2389_ = lean_ctor_get(v_a_2380_, 1);
lean_inc_ref(v_k_2389_);
lean_dec_ref_known(v_a_2380_, 2);
v_value_2390_ = lean_ctor_get(v_decl_2388_, 4);
lean_inc_ref(v_value_2390_);
lean_dec_ref(v_decl_2388_);
lean_inc_ref(v_f_2379_);
v___x_2391_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go(v_pu_2378_, v_f_2379_, v_value_2390_, v_a_2381_, v_a_2382_, v_a_2383_, v_a_2384_);
if (lean_ptr_tag(v___x_2391_) == 0)
{
lean_object* v_a_2392_; uint8_t v___x_2393_; 
v_a_2392_ = lean_ctor_get(v___x_2391_, 0);
v___x_2393_ = lean_unbox(v_a_2392_);
if (v___x_2393_ == 0)
{
lean_dec_ref_known(v___x_2391_, 1);
v_a_2380_ = v_k_2389_;
goto _start;
}
else
{
lean_dec_ref(v_k_2389_);
lean_dec_ref(v_f_2379_);
return v___x_2391_;
}
}
else
{
lean_dec_ref(v_k_2389_);
lean_dec_ref(v_f_2379_);
return v___x_2391_;
}
}
case 2:
{
lean_object* v_decl_2395_; lean_object* v_k_2396_; lean_object* v_value_2397_; lean_object* v___x_2398_; 
v_decl_2395_ = lean_ctor_get(v_a_2380_, 0);
lean_inc_ref(v_decl_2395_);
v_k_2396_ = lean_ctor_get(v_a_2380_, 1);
lean_inc_ref(v_k_2396_);
lean_dec_ref_known(v_a_2380_, 2);
v_value_2397_ = lean_ctor_get(v_decl_2395_, 4);
lean_inc_ref(v_value_2397_);
lean_dec_ref(v_decl_2395_);
lean_inc_ref(v_f_2379_);
v___x_2398_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go(v_pu_2378_, v_f_2379_, v_value_2397_, v_a_2381_, v_a_2382_, v_a_2383_, v_a_2384_);
if (lean_ptr_tag(v___x_2398_) == 0)
{
lean_object* v_a_2399_; uint8_t v___x_2400_; 
v_a_2399_ = lean_ctor_get(v___x_2398_, 0);
v___x_2400_ = lean_unbox(v_a_2399_);
if (v___x_2400_ == 0)
{
lean_dec_ref_known(v___x_2398_, 1);
v_a_2380_ = v_k_2396_;
goto _start;
}
else
{
lean_dec_ref(v_k_2396_);
lean_dec_ref(v_f_2379_);
return v___x_2398_;
}
}
else
{
lean_dec_ref(v_k_2396_);
lean_dec_ref(v_f_2379_);
return v___x_2398_;
}
}
case 3:
{
lean_object* v_fvarId_2402_; lean_object* v_args_2403_; lean_object* v___x_2404_; 
v_fvarId_2402_ = lean_ctor_get(v_a_2380_, 0);
lean_inc(v_fvarId_2402_);
v_args_2403_ = lean_ctor_get(v_a_2380_, 1);
lean_inc_ref(v_args_2403_);
lean_dec_ref_known(v_a_2380_, 2);
lean_inc(v_a_2384_);
lean_inc_ref(v_a_2383_);
lean_inc(v_a_2382_);
lean_inc_ref(v_a_2381_);
v___x_2404_ = lean_apply_7(v_f_2379_, v_fvarId_2402_, v_args_2403_, v_a_2381_, v_a_2382_, v_a_2383_, v_a_2384_, lean_box(0));
return v___x_2404_;
}
case 4:
{
lean_object* v_cases_2405_; lean_object* v___x_2407_; uint8_t v_isShared_2408_; uint8_t v_isSharedCheck_2424_; 
v_cases_2405_ = lean_ctor_get(v_a_2380_, 0);
v_isSharedCheck_2424_ = !lean_is_exclusive(v_a_2380_);
if (v_isSharedCheck_2424_ == 0)
{
v___x_2407_ = v_a_2380_;
v_isShared_2408_ = v_isSharedCheck_2424_;
goto v_resetjp_2406_;
}
else
{
lean_inc(v_cases_2405_);
lean_dec(v_a_2380_);
v___x_2407_ = lean_box(0);
v_isShared_2408_ = v_isSharedCheck_2424_;
goto v_resetjp_2406_;
}
v_resetjp_2406_:
{
lean_object* v_alts_2409_; lean_object* v___x_2410_; lean_object* v___x_2411_; uint8_t v___x_2412_; 
v_alts_2409_ = lean_ctor_get(v_cases_2405_, 3);
lean_inc_ref(v_alts_2409_);
lean_dec_ref(v_cases_2405_);
v___x_2410_ = lean_unsigned_to_nat(0u);
v___x_2411_ = lean_array_get_size(v_alts_2409_);
v___x_2412_ = lean_nat_dec_lt(v___x_2410_, v___x_2411_);
if (v___x_2412_ == 0)
{
lean_object* v___x_2413_; lean_object* v___x_2415_; 
lean_dec_ref(v_alts_2409_);
lean_dec_ref(v_f_2379_);
v___x_2413_ = lean_box(v___x_2412_);
if (v_isShared_2408_ == 0)
{
lean_ctor_set_tag(v___x_2407_, 0);
lean_ctor_set(v___x_2407_, 0, v___x_2413_);
v___x_2415_ = v___x_2407_;
goto v_reusejp_2414_;
}
else
{
lean_object* v_reuseFailAlloc_2416_; 
v_reuseFailAlloc_2416_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2416_, 0, v___x_2413_);
v___x_2415_ = v_reuseFailAlloc_2416_;
goto v_reusejp_2414_;
}
v_reusejp_2414_:
{
return v___x_2415_;
}
}
else
{
if (v___x_2412_ == 0)
{
lean_object* v___x_2417_; lean_object* v___x_2419_; 
lean_dec_ref(v_alts_2409_);
lean_dec_ref(v_f_2379_);
v___x_2417_ = lean_box(v___x_2412_);
if (v_isShared_2408_ == 0)
{
lean_ctor_set_tag(v___x_2407_, 0);
lean_ctor_set(v___x_2407_, 0, v___x_2417_);
v___x_2419_ = v___x_2407_;
goto v_reusejp_2418_;
}
else
{
lean_object* v_reuseFailAlloc_2420_; 
v_reuseFailAlloc_2420_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2420_, 0, v___x_2417_);
v___x_2419_ = v_reuseFailAlloc_2420_;
goto v_reusejp_2418_;
}
v_reusejp_2418_:
{
return v___x_2419_;
}
}
else
{
size_t v___x_2421_; size_t v___x_2422_; lean_object* v___x_2423_; 
lean_del_object(v___x_2407_);
v___x_2421_ = ((size_t)0ULL);
v___x_2422_ = lean_usize_of_nat(v___x_2411_);
v___x_2423_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go_spec__0(v_pu_2378_, v_f_2379_, v_alts_2409_, v___x_2421_, v___x_2422_, v_a_2381_, v_a_2382_, v_a_2383_, v_a_2384_);
lean_dec_ref(v_alts_2409_);
return v___x_2423_;
}
}
}
}
case 7:
{
lean_object* v_k_2425_; 
v_k_2425_ = lean_ctor_get(v_a_2380_, 3);
lean_inc_ref(v_k_2425_);
lean_dec_ref_known(v_a_2380_, 4);
v_a_2380_ = v_k_2425_;
goto _start;
}
case 8:
{
lean_object* v_k_2427_; 
v_k_2427_ = lean_ctor_get(v_a_2380_, 3);
lean_inc_ref(v_k_2427_);
lean_dec_ref_known(v_a_2380_, 4);
v_a_2380_ = v_k_2427_;
goto _start;
}
case 9:
{
lean_object* v_k_2429_; 
v_k_2429_ = lean_ctor_get(v_a_2380_, 5);
lean_inc_ref(v_k_2429_);
lean_dec_ref_known(v_a_2380_, 6);
v_a_2380_ = v_k_2429_;
goto _start;
}
case 10:
{
lean_object* v_k_2431_; 
v_k_2431_ = lean_ctor_get(v_a_2380_, 2);
lean_inc_ref(v_k_2431_);
lean_dec_ref_known(v_a_2380_, 3);
v_a_2380_ = v_k_2431_;
goto _start;
}
case 11:
{
lean_object* v_k_2433_; 
v_k_2433_ = lean_ctor_get(v_a_2380_, 2);
lean_inc_ref(v_k_2433_);
lean_dec_ref_known(v_a_2380_, 3);
v_a_2380_ = v_k_2433_;
goto _start;
}
case 12:
{
lean_object* v_k_2435_; 
v_k_2435_ = lean_ctor_get(v_a_2380_, 3);
lean_inc_ref(v_k_2435_);
lean_dec_ref_known(v_a_2380_, 4);
v_a_2380_ = v_k_2435_;
goto _start;
}
case 13:
{
lean_object* v_k_2437_; 
v_k_2437_ = lean_ctor_get(v_a_2380_, 1);
lean_inc_ref(v_k_2437_);
lean_dec_ref_known(v_a_2380_, 2);
v_a_2380_ = v_k_2437_;
goto _start;
}
case 14:
{
lean_object* v_k_2439_; 
v_k_2439_ = lean_ctor_get(v_a_2380_, 3);
lean_inc_ref(v_k_2439_);
lean_dec_ref_known(v_a_2380_, 4);
v_a_2380_ = v_k_2439_;
goto _start;
}
default: 
{
uint8_t v___x_2441_; lean_object* v___x_2442_; lean_object* v___x_2443_; 
lean_dec_ref(v_a_2380_);
lean_dec_ref(v_f_2379_);
v___x_2441_ = 0;
v___x_2442_ = lean_box(v___x_2441_);
v___x_2443_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2443_, 0, v___x_2442_);
return v___x_2443_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go_spec__0(uint8_t v_pu_2444_, lean_object* v_f_2445_, lean_object* v_as_2446_, size_t v_i_2447_, size_t v_stop_2448_, lean_object* v___y_2449_, lean_object* v___y_2450_, lean_object* v___y_2451_, lean_object* v___y_2452_){
_start:
{
uint8_t v___x_2454_; 
v___x_2454_ = lean_usize_dec_eq(v_i_2447_, v_stop_2448_);
if (v___x_2454_ == 0)
{
uint8_t v___x_2455_; lean_object* v___y_2457_; lean_object* v___x_2472_; 
v___x_2455_ = 1;
v___x_2472_ = lean_array_uget_borrowed(v_as_2446_, v_i_2447_);
switch(lean_obj_tag(v___x_2472_))
{
case 0:
{
lean_object* v_code_2473_; 
v_code_2473_ = lean_ctor_get(v___x_2472_, 2);
lean_inc_ref(v_code_2473_);
v___y_2457_ = v_code_2473_;
goto v___jp_2456_;
}
case 1:
{
lean_object* v_code_2474_; 
v_code_2474_ = lean_ctor_get(v___x_2472_, 1);
lean_inc_ref(v_code_2474_);
v___y_2457_ = v_code_2474_;
goto v___jp_2456_;
}
case 2:
{
lean_object* v_code_2475_; 
v_code_2475_ = lean_ctor_get(v___x_2472_, 0);
lean_inc_ref(v_code_2475_);
v___y_2457_ = v_code_2475_;
goto v___jp_2456_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2456_:
{
lean_object* v___x_2458_; 
lean_inc_ref(v_f_2445_);
v___x_2458_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go(v_pu_2444_, v_f_2445_, v___y_2457_, v___y_2449_, v___y_2450_, v___y_2451_, v___y_2452_);
if (lean_ptr_tag(v___x_2458_) == 0)
{
lean_object* v_a_2459_; lean_object* v___x_2461_; uint8_t v_isShared_2462_; uint8_t v_isSharedCheck_2471_; 
v_a_2459_ = lean_ctor_get(v___x_2458_, 0);
v_isSharedCheck_2471_ = !lean_is_exclusive(v___x_2458_);
if (v_isSharedCheck_2471_ == 0)
{
v___x_2461_ = v___x_2458_;
v_isShared_2462_ = v_isSharedCheck_2471_;
goto v_resetjp_2460_;
}
else
{
lean_inc(v_a_2459_);
lean_dec(v___x_2458_);
v___x_2461_ = lean_box(0);
v_isShared_2462_ = v_isSharedCheck_2471_;
goto v_resetjp_2460_;
}
v_resetjp_2460_:
{
uint8_t v___x_2463_; 
v___x_2463_ = lean_unbox(v_a_2459_);
lean_dec(v_a_2459_);
if (v___x_2463_ == 0)
{
size_t v___x_2464_; size_t v___x_2465_; 
lean_del_object(v___x_2461_);
v___x_2464_ = ((size_t)1ULL);
v___x_2465_ = lean_usize_add(v_i_2447_, v___x_2464_);
v_i_2447_ = v___x_2465_;
goto _start;
}
else
{
lean_object* v___x_2467_; lean_object* v___x_2469_; 
lean_dec_ref(v_f_2445_);
v___x_2467_ = lean_box(v___x_2455_);
if (v_isShared_2462_ == 0)
{
lean_ctor_set(v___x_2461_, 0, v___x_2467_);
v___x_2469_ = v___x_2461_;
goto v_reusejp_2468_;
}
else
{
lean_object* v_reuseFailAlloc_2470_; 
v_reuseFailAlloc_2470_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2470_, 0, v___x_2467_);
v___x_2469_ = v_reuseFailAlloc_2470_;
goto v_reusejp_2468_;
}
v_reusejp_2468_:
{
return v___x_2469_;
}
}
}
}
else
{
lean_dec_ref(v_f_2445_);
return v___x_2458_;
}
}
}
else
{
uint8_t v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; 
lean_dec_ref(v_f_2445_);
v___x_2476_ = 0;
v___x_2477_ = lean_box(v___x_2476_);
v___x_2478_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2478_, 0, v___x_2477_);
return v___x_2478_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go_spec__0___boxed(lean_object* v_pu_2479_, lean_object* v_f_2480_, lean_object* v_as_2481_, lean_object* v_i_2482_, lean_object* v_stop_2483_, lean_object* v___y_2484_, lean_object* v___y_2485_, lean_object* v___y_2486_, lean_object* v___y_2487_, lean_object* v___y_2488_){
_start:
{
uint8_t v_pu_boxed_2489_; size_t v_i_boxed_2490_; size_t v_stop_boxed_2491_; lean_object* v_res_2492_; 
v_pu_boxed_2489_ = lean_unbox(v_pu_2479_);
v_i_boxed_2490_ = lean_unbox_usize(v_i_2482_);
lean_dec(v_i_2482_);
v_stop_boxed_2491_ = lean_unbox_usize(v_stop_2483_);
lean_dec(v_stop_2483_);
v_res_2492_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go_spec__0(v_pu_boxed_2489_, v_f_2480_, v_as_2481_, v_i_boxed_2490_, v_stop_boxed_2491_, v___y_2484_, v___y_2485_, v___y_2486_, v___y_2487_);
lean_dec(v___y_2487_);
lean_dec_ref(v___y_2486_);
lean_dec(v___y_2485_);
lean_dec_ref(v___y_2484_);
lean_dec_ref(v_as_2481_);
return v_res_2492_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go___boxed(lean_object* v_pu_2493_, lean_object* v_f_2494_, lean_object* v_a_2495_, lean_object* v_a_2496_, lean_object* v_a_2497_, lean_object* v_a_2498_, lean_object* v_a_2499_, lean_object* v_a_2500_){
_start:
{
uint8_t v_pu_boxed_2501_; lean_object* v_res_2502_; 
v_pu_boxed_2501_ = lean_unbox(v_pu_2493_);
v_res_2502_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go(v_pu_boxed_2501_, v_f_2494_, v_a_2495_, v_a_2496_, v_a_2497_, v_a_2498_, v_a_2499_);
lean_dec(v_a_2499_);
lean_dec_ref(v_a_2498_);
lean_dec(v_a_2497_);
lean_dec_ref(v_a_2496_);
return v_res_2502_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJmp_spec__0(uint8_t v_pu_2503_, lean_object* v_f_2504_, lean_object* v_as_2505_, size_t v_i_2506_, size_t v_stop_2507_, lean_object* v_b_2508_, lean_object* v___y_2509_, lean_object* v___y_2510_, lean_object* v___y_2511_, lean_object* v___y_2512_){
_start:
{
lean_object* v_a_2515_; uint8_t v___x_2519_; 
v___x_2519_ = lean_usize_dec_eq(v_i_2506_, v_stop_2507_);
if (v___x_2519_ == 0)
{
lean_object* v___x_2520_; lean_object* v_value_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; 
v___x_2520_ = lean_array_uget_borrowed(v_as_2505_, v_i_2506_);
v_value_2521_ = lean_ctor_get(v___x_2520_, 1);
v___x_2522_ = lean_box(v_pu_2503_);
lean_inc_ref(v_f_2504_);
v___x_2523_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go___boxed), 8, 2);
lean_closure_set(v___x_2523_, 0, v___x_2522_);
lean_closure_set(v___x_2523_, 1, v_f_2504_);
lean_inc_ref(v_value_2521_);
v___x_2524_ = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_value_2521_, v___x_2523_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_);
if (lean_ptr_tag(v___x_2524_) == 0)
{
lean_object* v_a_2525_; uint8_t v___x_2526_; 
v_a_2525_ = lean_ctor_get(v___x_2524_, 0);
lean_inc(v_a_2525_);
lean_dec_ref_known(v___x_2524_, 1);
v___x_2526_ = lean_unbox(v_a_2525_);
lean_dec(v_a_2525_);
if (v___x_2526_ == 0)
{
v_a_2515_ = v_b_2508_;
goto v___jp_2514_;
}
else
{
lean_object* v___x_2527_; 
lean_inc(v___x_2520_);
v___x_2527_ = lean_array_push(v_b_2508_, v___x_2520_);
v_a_2515_ = v___x_2527_;
goto v___jp_2514_;
}
}
else
{
lean_object* v_a_2528_; lean_object* v___x_2530_; uint8_t v_isShared_2531_; uint8_t v_isSharedCheck_2535_; 
lean_dec_ref(v_b_2508_);
lean_dec_ref(v_f_2504_);
v_a_2528_ = lean_ctor_get(v___x_2524_, 0);
v_isSharedCheck_2535_ = !lean_is_exclusive(v___x_2524_);
if (v_isSharedCheck_2535_ == 0)
{
v___x_2530_ = v___x_2524_;
v_isShared_2531_ = v_isSharedCheck_2535_;
goto v_resetjp_2529_;
}
else
{
lean_inc(v_a_2528_);
lean_dec(v___x_2524_);
v___x_2530_ = lean_box(0);
v_isShared_2531_ = v_isSharedCheck_2535_;
goto v_resetjp_2529_;
}
v_resetjp_2529_:
{
lean_object* v___x_2533_; 
if (v_isShared_2531_ == 0)
{
v___x_2533_ = v___x_2530_;
goto v_reusejp_2532_;
}
else
{
lean_object* v_reuseFailAlloc_2534_; 
v_reuseFailAlloc_2534_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2534_, 0, v_a_2528_);
v___x_2533_ = v_reuseFailAlloc_2534_;
goto v_reusejp_2532_;
}
v_reusejp_2532_:
{
return v___x_2533_;
}
}
}
}
else
{
lean_object* v___x_2536_; 
lean_dec_ref(v_f_2504_);
v___x_2536_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2536_, 0, v_b_2508_);
return v___x_2536_;
}
v___jp_2514_:
{
size_t v___x_2516_; size_t v___x_2517_; 
v___x_2516_ = ((size_t)1ULL);
v___x_2517_ = lean_usize_add(v_i_2506_, v___x_2516_);
v_i_2506_ = v___x_2517_;
v_b_2508_ = v_a_2515_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJmp_spec__0___boxed(lean_object* v_pu_2537_, lean_object* v_f_2538_, lean_object* v_as_2539_, lean_object* v_i_2540_, lean_object* v_stop_2541_, lean_object* v_b_2542_, lean_object* v___y_2543_, lean_object* v___y_2544_, lean_object* v___y_2545_, lean_object* v___y_2546_, lean_object* v___y_2547_){
_start:
{
uint8_t v_pu_boxed_2548_; size_t v_i_boxed_2549_; size_t v_stop_boxed_2550_; lean_object* v_res_2551_; 
v_pu_boxed_2548_ = lean_unbox(v_pu_2537_);
v_i_boxed_2549_ = lean_unbox_usize(v_i_2540_);
lean_dec(v_i_2540_);
v_stop_boxed_2550_ = lean_unbox_usize(v_stop_2541_);
lean_dec(v_stop_2541_);
v_res_2551_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJmp_spec__0(v_pu_boxed_2548_, v_f_2538_, v_as_2539_, v_i_boxed_2549_, v_stop_boxed_2550_, v_b_2542_, v___y_2543_, v___y_2544_, v___y_2545_, v___y_2546_);
lean_dec(v___y_2546_);
lean_dec_ref(v___y_2545_);
lean_dec(v___y_2544_);
lean_dec_ref(v___y_2543_);
lean_dec_ref(v_as_2539_);
return v_res_2551_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByJmp(uint8_t v_pu_2552_, lean_object* v_f_2553_, lean_object* v_a_2554_, lean_object* v_a_2555_, lean_object* v_a_2556_, lean_object* v_a_2557_, lean_object* v_a_2558_){
_start:
{
lean_object* v___x_2560_; lean_object* v___x_2561_; lean_object* v___x_2562_; uint8_t v___x_2563_; 
v___x_2560_ = lean_unsigned_to_nat(0u);
v___x_2561_ = lean_array_get_size(v_a_2554_);
v___x_2562_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0));
v___x_2563_ = lean_nat_dec_lt(v___x_2560_, v___x_2561_);
if (v___x_2563_ == 0)
{
lean_object* v___x_2564_; 
lean_dec_ref(v_f_2553_);
v___x_2564_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2564_, 0, v___x_2562_);
return v___x_2564_;
}
else
{
size_t v___x_2565_; size_t v___x_2566_; lean_object* v___x_2567_; 
v___x_2565_ = ((size_t)0ULL);
v___x_2566_ = lean_usize_of_nat(v___x_2561_);
v___x_2567_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJmp_spec__0(v_pu_2552_, v_f_2553_, v_a_2554_, v___x_2565_, v___x_2566_, v___x_2562_, v_a_2555_, v_a_2556_, v_a_2557_, v_a_2558_);
return v___x_2567_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByJmp___boxed(lean_object* v_pu_2568_, lean_object* v_f_2569_, lean_object* v_a_2570_, lean_object* v_a_2571_, lean_object* v_a_2572_, lean_object* v_a_2573_, lean_object* v_a_2574_, lean_object* v_a_2575_){
_start:
{
uint8_t v_pu_boxed_2576_; lean_object* v_res_2577_; 
v_pu_boxed_2576_ = lean_unbox(v_pu_2568_);
v_res_2577_ = l_Lean_Compiler_LCNF_Probe_filterByJmp(v_pu_boxed_2576_, v_f_2569_, v_a_2570_, v_a_2571_, v_a_2572_, v_a_2573_, v_a_2574_);
lean_dec(v_a_2574_);
lean_dec_ref(v_a_2573_);
lean_dec(v_a_2572_);
lean_dec_ref(v_a_2571_);
lean_dec_ref(v_a_2570_);
return v_res_2577_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go_spec__1(lean_object* v_f_2578_, lean_object* v_as_2579_, size_t v_i_2580_, size_t v_stop_2581_, lean_object* v___y_2582_, lean_object* v___y_2583_, lean_object* v___y_2584_, lean_object* v___y_2585_){
_start:
{
uint8_t v___x_2591_; 
v___x_2591_ = lean_usize_dec_eq(v_i_2580_, v_stop_2581_);
if (v___x_2591_ == 0)
{
lean_object* v___x_2592_; 
v___x_2592_ = lean_array_uget_borrowed(v_as_2579_, v_i_2580_);
if (lean_obj_tag(v___x_2592_) == 1)
{
lean_object* v_fvarId_2593_; uint8_t v___x_2594_; lean_object* v___x_2595_; 
v_fvarId_2593_ = lean_ctor_get(v___x_2592_, 0);
v___x_2594_ = 1;
lean_inc_ref(v_f_2578_);
lean_inc(v___y_2585_);
lean_inc_ref(v___y_2584_);
lean_inc(v___y_2583_);
lean_inc_ref(v___y_2582_);
lean_inc(v_fvarId_2593_);
v___x_2595_ = lean_apply_6(v_f_2578_, v_fvarId_2593_, v___y_2582_, v___y_2583_, v___y_2584_, v___y_2585_, lean_box(0));
if (lean_ptr_tag(v___x_2595_) == 0)
{
lean_object* v_a_2596_; lean_object* v___x_2598_; uint8_t v_isShared_2599_; uint8_t v_isSharedCheck_2605_; 
v_a_2596_ = lean_ctor_get(v___x_2595_, 0);
v_isSharedCheck_2605_ = !lean_is_exclusive(v___x_2595_);
if (v_isSharedCheck_2605_ == 0)
{
v___x_2598_ = v___x_2595_;
v_isShared_2599_ = v_isSharedCheck_2605_;
goto v_resetjp_2597_;
}
else
{
lean_inc(v_a_2596_);
lean_dec(v___x_2595_);
v___x_2598_ = lean_box(0);
v_isShared_2599_ = v_isSharedCheck_2605_;
goto v_resetjp_2597_;
}
v_resetjp_2597_:
{
uint8_t v___x_2600_; 
v___x_2600_ = lean_unbox(v_a_2596_);
lean_dec(v_a_2596_);
if (v___x_2600_ == 0)
{
lean_del_object(v___x_2598_);
goto v___jp_2587_;
}
else
{
lean_object* v___x_2601_; lean_object* v___x_2603_; 
lean_dec_ref(v_f_2578_);
v___x_2601_ = lean_box(v___x_2594_);
if (v_isShared_2599_ == 0)
{
lean_ctor_set(v___x_2598_, 0, v___x_2601_);
v___x_2603_ = v___x_2598_;
goto v_reusejp_2602_;
}
else
{
lean_object* v_reuseFailAlloc_2604_; 
v_reuseFailAlloc_2604_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2604_, 0, v___x_2601_);
v___x_2603_ = v_reuseFailAlloc_2604_;
goto v_reusejp_2602_;
}
v_reusejp_2602_:
{
return v___x_2603_;
}
}
}
}
else
{
lean_dec_ref(v_f_2578_);
return v___x_2595_;
}
}
else
{
goto v___jp_2587_;
}
}
else
{
uint8_t v___x_2606_; lean_object* v___x_2607_; lean_object* v___x_2608_; 
lean_dec_ref(v_f_2578_);
v___x_2606_ = 0;
v___x_2607_ = lean_box(v___x_2606_);
v___x_2608_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2608_, 0, v___x_2607_);
return v___x_2608_;
}
v___jp_2587_:
{
size_t v___x_2588_; size_t v___x_2589_; 
v___x_2588_ = ((size_t)1ULL);
v___x_2589_ = lean_usize_add(v_i_2580_, v___x_2588_);
v_i_2580_ = v___x_2589_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go_spec__1___boxed(lean_object* v_f_2609_, lean_object* v_as_2610_, lean_object* v_i_2611_, lean_object* v_stop_2612_, lean_object* v___y_2613_, lean_object* v___y_2614_, lean_object* v___y_2615_, lean_object* v___y_2616_, lean_object* v___y_2617_){
_start:
{
size_t v_i_boxed_2618_; size_t v_stop_boxed_2619_; lean_object* v_res_2620_; 
v_i_boxed_2618_ = lean_unbox_usize(v_i_2611_);
lean_dec(v_i_2611_);
v_stop_boxed_2619_ = lean_unbox_usize(v_stop_2612_);
lean_dec(v_stop_2612_);
v_res_2620_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go_spec__1(v_f_2609_, v_as_2610_, v_i_boxed_2618_, v_stop_boxed_2619_, v___y_2613_, v___y_2614_, v___y_2615_, v___y_2616_);
lean_dec(v___y_2616_);
lean_dec_ref(v___y_2615_);
lean_dec(v___y_2614_);
lean_dec_ref(v___y_2613_);
lean_dec_ref(v_as_2610_);
return v_res_2620_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go(uint8_t v_pu_2621_, lean_object* v_f_2622_, lean_object* v_a_2623_, lean_object* v_a_2624_, lean_object* v_a_2625_, lean_object* v_a_2626_, lean_object* v_a_2627_){
_start:
{
switch(lean_ptr_tag(v_a_2623_))
{
case 0:
{
lean_object* v_k_2629_; 
v_k_2629_ = lean_ctor_get(v_a_2623_, 1);
lean_inc_ref(v_k_2629_);
lean_dec_ref_known(v_a_2623_, 2);
v_a_2623_ = v_k_2629_;
goto _start;
}
case 1:
{
lean_object* v_decl_2631_; lean_object* v_k_2632_; lean_object* v_value_2633_; lean_object* v___x_2634_; 
v_decl_2631_ = lean_ctor_get(v_a_2623_, 0);
lean_inc_ref(v_decl_2631_);
v_k_2632_ = lean_ctor_get(v_a_2623_, 1);
lean_inc_ref(v_k_2632_);
lean_dec_ref_known(v_a_2623_, 2);
v_value_2633_ = lean_ctor_get(v_decl_2631_, 4);
lean_inc_ref(v_value_2633_);
lean_dec_ref(v_decl_2631_);
lean_inc_ref(v_f_2622_);
v___x_2634_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go(v_pu_2621_, v_f_2622_, v_value_2633_, v_a_2624_, v_a_2625_, v_a_2626_, v_a_2627_);
if (lean_ptr_tag(v___x_2634_) == 0)
{
lean_object* v_a_2635_; uint8_t v___x_2636_; 
v_a_2635_ = lean_ctor_get(v___x_2634_, 0);
v___x_2636_ = lean_unbox(v_a_2635_);
if (v___x_2636_ == 0)
{
lean_dec_ref_known(v___x_2634_, 1);
v_a_2623_ = v_k_2632_;
goto _start;
}
else
{
lean_dec_ref(v_k_2632_);
lean_dec_ref(v_f_2622_);
return v___x_2634_;
}
}
else
{
lean_dec_ref(v_k_2632_);
lean_dec_ref(v_f_2622_);
return v___x_2634_;
}
}
case 2:
{
lean_object* v_decl_2638_; lean_object* v_k_2639_; lean_object* v_value_2640_; lean_object* v___x_2641_; 
v_decl_2638_ = lean_ctor_get(v_a_2623_, 0);
lean_inc_ref(v_decl_2638_);
v_k_2639_ = lean_ctor_get(v_a_2623_, 1);
lean_inc_ref(v_k_2639_);
lean_dec_ref_known(v_a_2623_, 2);
v_value_2640_ = lean_ctor_get(v_decl_2638_, 4);
lean_inc_ref(v_value_2640_);
lean_dec_ref(v_decl_2638_);
lean_inc_ref(v_f_2622_);
v___x_2641_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go(v_pu_2621_, v_f_2622_, v_value_2640_, v_a_2624_, v_a_2625_, v_a_2626_, v_a_2627_);
if (lean_ptr_tag(v___x_2641_) == 0)
{
lean_object* v_a_2642_; uint8_t v___x_2643_; 
v_a_2642_ = lean_ctor_get(v___x_2641_, 0);
v___x_2643_ = lean_unbox(v_a_2642_);
if (v___x_2643_ == 0)
{
lean_dec_ref_known(v___x_2641_, 1);
v_a_2623_ = v_k_2639_;
goto _start;
}
else
{
lean_dec_ref(v_k_2639_);
lean_dec_ref(v_f_2622_);
return v___x_2641_;
}
}
else
{
lean_dec_ref(v_k_2639_);
lean_dec_ref(v_f_2622_);
return v___x_2641_;
}
}
case 4:
{
lean_object* v_cases_2645_; lean_object* v___x_2647_; uint8_t v_isShared_2648_; uint8_t v_isSharedCheck_2664_; 
v_cases_2645_ = lean_ctor_get(v_a_2623_, 0);
v_isSharedCheck_2664_ = !lean_is_exclusive(v_a_2623_);
if (v_isSharedCheck_2664_ == 0)
{
v___x_2647_ = v_a_2623_;
v_isShared_2648_ = v_isSharedCheck_2664_;
goto v_resetjp_2646_;
}
else
{
lean_inc(v_cases_2645_);
lean_dec(v_a_2623_);
v___x_2647_ = lean_box(0);
v_isShared_2648_ = v_isSharedCheck_2664_;
goto v_resetjp_2646_;
}
v_resetjp_2646_:
{
lean_object* v_alts_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; uint8_t v___x_2652_; 
v_alts_2649_ = lean_ctor_get(v_cases_2645_, 3);
lean_inc_ref(v_alts_2649_);
lean_dec_ref(v_cases_2645_);
v___x_2650_ = lean_unsigned_to_nat(0u);
v___x_2651_ = lean_array_get_size(v_alts_2649_);
v___x_2652_ = lean_nat_dec_lt(v___x_2650_, v___x_2651_);
if (v___x_2652_ == 0)
{
lean_object* v___x_2653_; lean_object* v___x_2655_; 
lean_dec_ref(v_alts_2649_);
lean_dec_ref(v_f_2622_);
v___x_2653_ = lean_box(v___x_2652_);
if (v_isShared_2648_ == 0)
{
lean_ctor_set_tag(v___x_2647_, 0);
lean_ctor_set(v___x_2647_, 0, v___x_2653_);
v___x_2655_ = v___x_2647_;
goto v_reusejp_2654_;
}
else
{
lean_object* v_reuseFailAlloc_2656_; 
v_reuseFailAlloc_2656_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2656_, 0, v___x_2653_);
v___x_2655_ = v_reuseFailAlloc_2656_;
goto v_reusejp_2654_;
}
v_reusejp_2654_:
{
return v___x_2655_;
}
}
else
{
if (v___x_2652_ == 0)
{
lean_object* v___x_2657_; lean_object* v___x_2659_; 
lean_dec_ref(v_alts_2649_);
lean_dec_ref(v_f_2622_);
v___x_2657_ = lean_box(v___x_2652_);
if (v_isShared_2648_ == 0)
{
lean_ctor_set_tag(v___x_2647_, 0);
lean_ctor_set(v___x_2647_, 0, v___x_2657_);
v___x_2659_ = v___x_2647_;
goto v_reusejp_2658_;
}
else
{
lean_object* v_reuseFailAlloc_2660_; 
v_reuseFailAlloc_2660_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2660_, 0, v___x_2657_);
v___x_2659_ = v_reuseFailAlloc_2660_;
goto v_reusejp_2658_;
}
v_reusejp_2658_:
{
return v___x_2659_;
}
}
else
{
size_t v___x_2661_; size_t v___x_2662_; lean_object* v___x_2663_; 
lean_del_object(v___x_2647_);
v___x_2661_ = ((size_t)0ULL);
v___x_2662_ = lean_usize_of_nat(v___x_2651_);
v___x_2663_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go_spec__0(v_pu_2621_, v_f_2622_, v_alts_2649_, v___x_2661_, v___x_2662_, v_a_2624_, v_a_2625_, v_a_2626_, v_a_2627_);
lean_dec_ref(v_alts_2649_);
return v___x_2663_;
}
}
}
}
case 5:
{
lean_object* v_fvarId_2665_; lean_object* v___x_2666_; 
v_fvarId_2665_ = lean_ctor_get(v_a_2623_, 0);
lean_inc(v_fvarId_2665_);
lean_dec_ref_known(v_a_2623_, 1);
lean_inc(v_a_2627_);
lean_inc_ref(v_a_2626_);
lean_inc(v_a_2625_);
lean_inc_ref(v_a_2624_);
v___x_2666_ = lean_apply_6(v_f_2622_, v_fvarId_2665_, v_a_2624_, v_a_2625_, v_a_2626_, v_a_2627_, lean_box(0));
return v___x_2666_;
}
case 7:
{
lean_object* v_k_2667_; 
v_k_2667_ = lean_ctor_get(v_a_2623_, 3);
lean_inc_ref(v_k_2667_);
lean_dec_ref_known(v_a_2623_, 4);
v_a_2623_ = v_k_2667_;
goto _start;
}
case 8:
{
lean_object* v_k_2669_; 
v_k_2669_ = lean_ctor_get(v_a_2623_, 3);
lean_inc_ref(v_k_2669_);
lean_dec_ref_known(v_a_2623_, 4);
v_a_2623_ = v_k_2669_;
goto _start;
}
case 9:
{
lean_object* v_k_2671_; 
v_k_2671_ = lean_ctor_get(v_a_2623_, 5);
lean_inc_ref(v_k_2671_);
lean_dec_ref_known(v_a_2623_, 6);
v_a_2623_ = v_k_2671_;
goto _start;
}
case 10:
{
lean_object* v_k_2673_; 
v_k_2673_ = lean_ctor_get(v_a_2623_, 2);
lean_inc_ref(v_k_2673_);
lean_dec_ref_known(v_a_2623_, 3);
v_a_2623_ = v_k_2673_;
goto _start;
}
case 11:
{
lean_object* v_k_2675_; 
v_k_2675_ = lean_ctor_get(v_a_2623_, 2);
lean_inc_ref(v_k_2675_);
lean_dec_ref_known(v_a_2623_, 3);
v_a_2623_ = v_k_2675_;
goto _start;
}
case 12:
{
lean_object* v_k_2677_; 
v_k_2677_ = lean_ctor_get(v_a_2623_, 3);
lean_inc_ref(v_k_2677_);
lean_dec_ref_known(v_a_2623_, 4);
v_a_2623_ = v_k_2677_;
goto _start;
}
case 13:
{
lean_object* v_k_2679_; 
v_k_2679_ = lean_ctor_get(v_a_2623_, 1);
lean_inc_ref(v_k_2679_);
lean_dec_ref_known(v_a_2623_, 2);
v_a_2623_ = v_k_2679_;
goto _start;
}
case 14:
{
lean_object* v_k_2681_; 
v_k_2681_ = lean_ctor_get(v_a_2623_, 3);
lean_inc_ref(v_k_2681_);
lean_dec_ref_known(v_a_2623_, 4);
v_a_2623_ = v_k_2681_;
goto _start;
}
case 15:
{
lean_object* v_args_2683_; lean_object* v___x_2685_; uint8_t v_isShared_2686_; uint8_t v_isSharedCheck_2701_; 
v_args_2683_ = lean_ctor_get(v_a_2623_, 0);
v_isSharedCheck_2701_ = !lean_is_exclusive(v_a_2623_);
if (v_isSharedCheck_2701_ == 0)
{
v___x_2685_ = v_a_2623_;
v_isShared_2686_ = v_isSharedCheck_2701_;
goto v_resetjp_2684_;
}
else
{
lean_inc(v_args_2683_);
lean_dec(v_a_2623_);
v___x_2685_ = lean_box(0);
v_isShared_2686_ = v_isSharedCheck_2701_;
goto v_resetjp_2684_;
}
v_resetjp_2684_:
{
lean_object* v___x_2687_; lean_object* v___x_2688_; uint8_t v___x_2689_; 
v___x_2687_ = lean_unsigned_to_nat(0u);
v___x_2688_ = lean_array_get_size(v_args_2683_);
v___x_2689_ = lean_nat_dec_lt(v___x_2687_, v___x_2688_);
if (v___x_2689_ == 0)
{
lean_object* v___x_2690_; lean_object* v___x_2692_; 
lean_dec_ref(v_args_2683_);
lean_dec_ref(v_f_2622_);
v___x_2690_ = lean_box(v___x_2689_);
if (v_isShared_2686_ == 0)
{
lean_ctor_set_tag(v___x_2685_, 0);
lean_ctor_set(v___x_2685_, 0, v___x_2690_);
v___x_2692_ = v___x_2685_;
goto v_reusejp_2691_;
}
else
{
lean_object* v_reuseFailAlloc_2693_; 
v_reuseFailAlloc_2693_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2693_, 0, v___x_2690_);
v___x_2692_ = v_reuseFailAlloc_2693_;
goto v_reusejp_2691_;
}
v_reusejp_2691_:
{
return v___x_2692_;
}
}
else
{
if (v___x_2689_ == 0)
{
lean_object* v___x_2694_; lean_object* v___x_2696_; 
lean_dec_ref(v_args_2683_);
lean_dec_ref(v_f_2622_);
v___x_2694_ = lean_box(v___x_2689_);
if (v_isShared_2686_ == 0)
{
lean_ctor_set_tag(v___x_2685_, 0);
lean_ctor_set(v___x_2685_, 0, v___x_2694_);
v___x_2696_ = v___x_2685_;
goto v_reusejp_2695_;
}
else
{
lean_object* v_reuseFailAlloc_2697_; 
v_reuseFailAlloc_2697_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2697_, 0, v___x_2694_);
v___x_2696_ = v_reuseFailAlloc_2697_;
goto v_reusejp_2695_;
}
v_reusejp_2695_:
{
return v___x_2696_;
}
}
else
{
size_t v___x_2698_; size_t v___x_2699_; lean_object* v___x_2700_; 
lean_del_object(v___x_2685_);
v___x_2698_ = ((size_t)0ULL);
v___x_2699_ = lean_usize_of_nat(v___x_2688_);
v___x_2700_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go_spec__1(v_f_2622_, v_args_2683_, v___x_2698_, v___x_2699_, v_a_2624_, v_a_2625_, v_a_2626_, v_a_2627_);
lean_dec_ref(v_args_2683_);
return v___x_2700_;
}
}
}
}
default: 
{
uint8_t v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; 
lean_dec_ref(v_a_2623_);
lean_dec_ref(v_f_2622_);
v___x_2702_ = 0;
v___x_2703_ = lean_box(v___x_2702_);
v___x_2704_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2704_, 0, v___x_2703_);
return v___x_2704_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go_spec__0(uint8_t v_pu_2705_, lean_object* v_f_2706_, lean_object* v_as_2707_, size_t v_i_2708_, size_t v_stop_2709_, lean_object* v___y_2710_, lean_object* v___y_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_){
_start:
{
uint8_t v___x_2715_; 
v___x_2715_ = lean_usize_dec_eq(v_i_2708_, v_stop_2709_);
if (v___x_2715_ == 0)
{
uint8_t v___x_2716_; lean_object* v___y_2718_; lean_object* v___x_2733_; 
v___x_2716_ = 1;
v___x_2733_ = lean_array_uget_borrowed(v_as_2707_, v_i_2708_);
switch(lean_obj_tag(v___x_2733_))
{
case 0:
{
lean_object* v_code_2734_; 
v_code_2734_ = lean_ctor_get(v___x_2733_, 2);
lean_inc_ref(v_code_2734_);
v___y_2718_ = v_code_2734_;
goto v___jp_2717_;
}
case 1:
{
lean_object* v_code_2735_; 
v_code_2735_ = lean_ctor_get(v___x_2733_, 1);
lean_inc_ref(v_code_2735_);
v___y_2718_ = v_code_2735_;
goto v___jp_2717_;
}
case 2:
{
lean_object* v_code_2736_; 
v_code_2736_ = lean_ctor_get(v___x_2733_, 0);
lean_inc_ref(v_code_2736_);
v___y_2718_ = v_code_2736_;
goto v___jp_2717_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2717_:
{
lean_object* v___x_2719_; 
lean_inc_ref(v_f_2706_);
v___x_2719_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go(v_pu_2705_, v_f_2706_, v___y_2718_, v___y_2710_, v___y_2711_, v___y_2712_, v___y_2713_);
if (lean_ptr_tag(v___x_2719_) == 0)
{
lean_object* v_a_2720_; lean_object* v___x_2722_; uint8_t v_isShared_2723_; uint8_t v_isSharedCheck_2732_; 
v_a_2720_ = lean_ctor_get(v___x_2719_, 0);
v_isSharedCheck_2732_ = !lean_is_exclusive(v___x_2719_);
if (v_isSharedCheck_2732_ == 0)
{
v___x_2722_ = v___x_2719_;
v_isShared_2723_ = v_isSharedCheck_2732_;
goto v_resetjp_2721_;
}
else
{
lean_inc(v_a_2720_);
lean_dec(v___x_2719_);
v___x_2722_ = lean_box(0);
v_isShared_2723_ = v_isSharedCheck_2732_;
goto v_resetjp_2721_;
}
v_resetjp_2721_:
{
uint8_t v___x_2724_; 
v___x_2724_ = lean_unbox(v_a_2720_);
lean_dec(v_a_2720_);
if (v___x_2724_ == 0)
{
size_t v___x_2725_; size_t v___x_2726_; 
lean_del_object(v___x_2722_);
v___x_2725_ = ((size_t)1ULL);
v___x_2726_ = lean_usize_add(v_i_2708_, v___x_2725_);
v_i_2708_ = v___x_2726_;
goto _start;
}
else
{
lean_object* v___x_2728_; lean_object* v___x_2730_; 
lean_dec_ref(v_f_2706_);
v___x_2728_ = lean_box(v___x_2716_);
if (v_isShared_2723_ == 0)
{
lean_ctor_set(v___x_2722_, 0, v___x_2728_);
v___x_2730_ = v___x_2722_;
goto v_reusejp_2729_;
}
else
{
lean_object* v_reuseFailAlloc_2731_; 
v_reuseFailAlloc_2731_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2731_, 0, v___x_2728_);
v___x_2730_ = v_reuseFailAlloc_2731_;
goto v_reusejp_2729_;
}
v_reusejp_2729_:
{
return v___x_2730_;
}
}
}
}
else
{
lean_dec_ref(v_f_2706_);
return v___x_2719_;
}
}
}
else
{
uint8_t v___x_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; 
lean_dec_ref(v_f_2706_);
v___x_2737_ = 0;
v___x_2738_ = lean_box(v___x_2737_);
v___x_2739_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2739_, 0, v___x_2738_);
return v___x_2739_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go_spec__0___boxed(lean_object* v_pu_2740_, lean_object* v_f_2741_, lean_object* v_as_2742_, lean_object* v_i_2743_, lean_object* v_stop_2744_, lean_object* v___y_2745_, lean_object* v___y_2746_, lean_object* v___y_2747_, lean_object* v___y_2748_, lean_object* v___y_2749_){
_start:
{
uint8_t v_pu_boxed_2750_; size_t v_i_boxed_2751_; size_t v_stop_boxed_2752_; lean_object* v_res_2753_; 
v_pu_boxed_2750_ = lean_unbox(v_pu_2740_);
v_i_boxed_2751_ = lean_unbox_usize(v_i_2743_);
lean_dec(v_i_2743_);
v_stop_boxed_2752_ = lean_unbox_usize(v_stop_2744_);
lean_dec(v_stop_2744_);
v_res_2753_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go_spec__0(v_pu_boxed_2750_, v_f_2741_, v_as_2742_, v_i_boxed_2751_, v_stop_boxed_2752_, v___y_2745_, v___y_2746_, v___y_2747_, v___y_2748_);
lean_dec(v___y_2748_);
lean_dec_ref(v___y_2747_);
lean_dec(v___y_2746_);
lean_dec_ref(v___y_2745_);
lean_dec_ref(v_as_2742_);
return v_res_2753_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go___boxed(lean_object* v_pu_2754_, lean_object* v_f_2755_, lean_object* v_a_2756_, lean_object* v_a_2757_, lean_object* v_a_2758_, lean_object* v_a_2759_, lean_object* v_a_2760_, lean_object* v_a_2761_){
_start:
{
uint8_t v_pu_boxed_2762_; lean_object* v_res_2763_; 
v_pu_boxed_2762_ = lean_unbox(v_pu_2754_);
v_res_2763_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go(v_pu_boxed_2762_, v_f_2755_, v_a_2756_, v_a_2757_, v_a_2758_, v_a_2759_, v_a_2760_);
lean_dec(v_a_2760_);
lean_dec_ref(v_a_2759_);
lean_dec(v_a_2758_);
lean_dec_ref(v_a_2757_);
return v_res_2763_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByReturn_spec__0(uint8_t v_pu_2764_, lean_object* v_f_2765_, lean_object* v_as_2766_, size_t v_i_2767_, size_t v_stop_2768_, lean_object* v_b_2769_, lean_object* v___y_2770_, lean_object* v___y_2771_, lean_object* v___y_2772_, lean_object* v___y_2773_){
_start:
{
lean_object* v_a_2776_; uint8_t v___x_2780_; 
v___x_2780_ = lean_usize_dec_eq(v_i_2767_, v_stop_2768_);
if (v___x_2780_ == 0)
{
lean_object* v___x_2781_; lean_object* v_value_2782_; lean_object* v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; 
v___x_2781_ = lean_array_uget_borrowed(v_as_2766_, v_i_2767_);
v_value_2782_ = lean_ctor_get(v___x_2781_, 1);
v___x_2783_ = lean_box(v_pu_2764_);
lean_inc_ref(v_f_2765_);
v___x_2784_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go___boxed), 8, 2);
lean_closure_set(v___x_2784_, 0, v___x_2783_);
lean_closure_set(v___x_2784_, 1, v_f_2765_);
lean_inc_ref(v_value_2782_);
v___x_2785_ = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_value_2782_, v___x_2784_, v___y_2770_, v___y_2771_, v___y_2772_, v___y_2773_);
if (lean_ptr_tag(v___x_2785_) == 0)
{
lean_object* v_a_2786_; uint8_t v___x_2787_; 
v_a_2786_ = lean_ctor_get(v___x_2785_, 0);
lean_inc(v_a_2786_);
lean_dec_ref_known(v___x_2785_, 1);
v___x_2787_ = lean_unbox(v_a_2786_);
lean_dec(v_a_2786_);
if (v___x_2787_ == 0)
{
v_a_2776_ = v_b_2769_;
goto v___jp_2775_;
}
else
{
lean_object* v___x_2788_; 
lean_inc(v___x_2781_);
v___x_2788_ = lean_array_push(v_b_2769_, v___x_2781_);
v_a_2776_ = v___x_2788_;
goto v___jp_2775_;
}
}
else
{
lean_object* v_a_2789_; lean_object* v___x_2791_; uint8_t v_isShared_2792_; uint8_t v_isSharedCheck_2796_; 
lean_dec_ref(v_b_2769_);
lean_dec_ref(v_f_2765_);
v_a_2789_ = lean_ctor_get(v___x_2785_, 0);
v_isSharedCheck_2796_ = !lean_is_exclusive(v___x_2785_);
if (v_isSharedCheck_2796_ == 0)
{
v___x_2791_ = v___x_2785_;
v_isShared_2792_ = v_isSharedCheck_2796_;
goto v_resetjp_2790_;
}
else
{
lean_inc(v_a_2789_);
lean_dec(v___x_2785_);
v___x_2791_ = lean_box(0);
v_isShared_2792_ = v_isSharedCheck_2796_;
goto v_resetjp_2790_;
}
v_resetjp_2790_:
{
lean_object* v___x_2794_; 
if (v_isShared_2792_ == 0)
{
v___x_2794_ = v___x_2791_;
goto v_reusejp_2793_;
}
else
{
lean_object* v_reuseFailAlloc_2795_; 
v_reuseFailAlloc_2795_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2795_, 0, v_a_2789_);
v___x_2794_ = v_reuseFailAlloc_2795_;
goto v_reusejp_2793_;
}
v_reusejp_2793_:
{
return v___x_2794_;
}
}
}
}
else
{
lean_object* v___x_2797_; 
lean_dec_ref(v_f_2765_);
v___x_2797_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2797_, 0, v_b_2769_);
return v___x_2797_;
}
v___jp_2775_:
{
size_t v___x_2777_; size_t v___x_2778_; 
v___x_2777_ = ((size_t)1ULL);
v___x_2778_ = lean_usize_add(v_i_2767_, v___x_2777_);
v_i_2767_ = v___x_2778_;
v_b_2769_ = v_a_2776_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByReturn_spec__0___boxed(lean_object* v_pu_2798_, lean_object* v_f_2799_, lean_object* v_as_2800_, lean_object* v_i_2801_, lean_object* v_stop_2802_, lean_object* v_b_2803_, lean_object* v___y_2804_, lean_object* v___y_2805_, lean_object* v___y_2806_, lean_object* v___y_2807_, lean_object* v___y_2808_){
_start:
{
uint8_t v_pu_boxed_2809_; size_t v_i_boxed_2810_; size_t v_stop_boxed_2811_; lean_object* v_res_2812_; 
v_pu_boxed_2809_ = lean_unbox(v_pu_2798_);
v_i_boxed_2810_ = lean_unbox_usize(v_i_2801_);
lean_dec(v_i_2801_);
v_stop_boxed_2811_ = lean_unbox_usize(v_stop_2802_);
lean_dec(v_stop_2802_);
v_res_2812_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByReturn_spec__0(v_pu_boxed_2809_, v_f_2799_, v_as_2800_, v_i_boxed_2810_, v_stop_boxed_2811_, v_b_2803_, v___y_2804_, v___y_2805_, v___y_2806_, v___y_2807_);
lean_dec(v___y_2807_);
lean_dec_ref(v___y_2806_);
lean_dec(v___y_2805_);
lean_dec_ref(v___y_2804_);
lean_dec_ref(v_as_2800_);
return v_res_2812_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByReturn(uint8_t v_pu_2813_, lean_object* v_f_2814_, lean_object* v_a_2815_, lean_object* v_a_2816_, lean_object* v_a_2817_, lean_object* v_a_2818_, lean_object* v_a_2819_){
_start:
{
lean_object* v___x_2821_; lean_object* v___x_2822_; lean_object* v___x_2823_; uint8_t v___x_2824_; 
v___x_2821_ = lean_unsigned_to_nat(0u);
v___x_2822_ = lean_array_get_size(v_a_2815_);
v___x_2823_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0));
v___x_2824_ = lean_nat_dec_lt(v___x_2821_, v___x_2822_);
if (v___x_2824_ == 0)
{
lean_object* v___x_2825_; 
lean_dec_ref(v_f_2814_);
v___x_2825_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2825_, 0, v___x_2823_);
return v___x_2825_;
}
else
{
size_t v___x_2826_; size_t v___x_2827_; lean_object* v___x_2828_; 
v___x_2826_ = ((size_t)0ULL);
v___x_2827_ = lean_usize_of_nat(v___x_2822_);
v___x_2828_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByReturn_spec__0(v_pu_2813_, v_f_2814_, v_a_2815_, v___x_2826_, v___x_2827_, v___x_2823_, v_a_2816_, v_a_2817_, v_a_2818_, v_a_2819_);
return v___x_2828_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByReturn___boxed(lean_object* v_pu_2829_, lean_object* v_f_2830_, lean_object* v_a_2831_, lean_object* v_a_2832_, lean_object* v_a_2833_, lean_object* v_a_2834_, lean_object* v_a_2835_, lean_object* v_a_2836_){
_start:
{
uint8_t v_pu_boxed_2837_; lean_object* v_res_2838_; 
v_pu_boxed_2837_ = lean_unbox(v_pu_2829_);
v_res_2838_ = l_Lean_Compiler_LCNF_Probe_filterByReturn(v_pu_boxed_2837_, v_f_2830_, v_a_2831_, v_a_2832_, v_a_2833_, v_a_2834_, v_a_2835_);
lean_dec(v_a_2835_);
lean_dec_ref(v_a_2834_);
lean_dec(v_a_2833_);
lean_dec_ref(v_a_2832_);
lean_dec_ref(v_a_2831_);
return v_res_2838_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go(uint8_t v_pu_2839_, lean_object* v_f_2840_, lean_object* v_a_2841_, lean_object* v_a_2842_, lean_object* v_a_2843_, lean_object* v_a_2844_, lean_object* v_a_2845_){
_start:
{
switch(lean_ptr_tag(v_a_2841_))
{
case 0:
{
lean_object* v_k_2847_; 
v_k_2847_ = lean_ctor_get(v_a_2841_, 1);
lean_inc_ref(v_k_2847_);
lean_dec_ref_known(v_a_2841_, 2);
v_a_2841_ = v_k_2847_;
goto _start;
}
case 1:
{
lean_object* v_decl_2849_; lean_object* v_k_2850_; lean_object* v_value_2851_; lean_object* v___x_2852_; 
v_decl_2849_ = lean_ctor_get(v_a_2841_, 0);
lean_inc_ref(v_decl_2849_);
v_k_2850_ = lean_ctor_get(v_a_2841_, 1);
lean_inc_ref(v_k_2850_);
lean_dec_ref_known(v_a_2841_, 2);
v_value_2851_ = lean_ctor_get(v_decl_2849_, 4);
lean_inc_ref(v_value_2851_);
lean_dec_ref(v_decl_2849_);
lean_inc_ref(v_f_2840_);
v___x_2852_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go(v_pu_2839_, v_f_2840_, v_value_2851_, v_a_2842_, v_a_2843_, v_a_2844_, v_a_2845_);
if (lean_ptr_tag(v___x_2852_) == 0)
{
lean_object* v_a_2853_; uint8_t v___x_2854_; 
v_a_2853_ = lean_ctor_get(v___x_2852_, 0);
v___x_2854_ = lean_unbox(v_a_2853_);
if (v___x_2854_ == 0)
{
lean_dec_ref_known(v___x_2852_, 1);
v_a_2841_ = v_k_2850_;
goto _start;
}
else
{
lean_dec_ref(v_k_2850_);
lean_dec_ref(v_f_2840_);
return v___x_2852_;
}
}
else
{
lean_dec_ref(v_k_2850_);
lean_dec_ref(v_f_2840_);
return v___x_2852_;
}
}
case 2:
{
lean_object* v_decl_2856_; lean_object* v_k_2857_; lean_object* v_value_2858_; lean_object* v___x_2859_; 
v_decl_2856_ = lean_ctor_get(v_a_2841_, 0);
lean_inc_ref(v_decl_2856_);
v_k_2857_ = lean_ctor_get(v_a_2841_, 1);
lean_inc_ref(v_k_2857_);
lean_dec_ref_known(v_a_2841_, 2);
v_value_2858_ = lean_ctor_get(v_decl_2856_, 4);
lean_inc_ref(v_value_2858_);
lean_dec_ref(v_decl_2856_);
lean_inc_ref(v_f_2840_);
v___x_2859_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go(v_pu_2839_, v_f_2840_, v_value_2858_, v_a_2842_, v_a_2843_, v_a_2844_, v_a_2845_);
if (lean_ptr_tag(v___x_2859_) == 0)
{
lean_object* v_a_2860_; uint8_t v___x_2861_; 
v_a_2860_ = lean_ctor_get(v___x_2859_, 0);
v___x_2861_ = lean_unbox(v_a_2860_);
if (v___x_2861_ == 0)
{
lean_dec_ref_known(v___x_2859_, 1);
v_a_2841_ = v_k_2857_;
goto _start;
}
else
{
lean_dec_ref(v_k_2857_);
lean_dec_ref(v_f_2840_);
return v___x_2859_;
}
}
else
{
lean_dec_ref(v_k_2857_);
lean_dec_ref(v_f_2840_);
return v___x_2859_;
}
}
case 4:
{
lean_object* v_cases_2863_; lean_object* v___x_2865_; uint8_t v_isShared_2866_; uint8_t v_isSharedCheck_2882_; 
v_cases_2863_ = lean_ctor_get(v_a_2841_, 0);
v_isSharedCheck_2882_ = !lean_is_exclusive(v_a_2841_);
if (v_isSharedCheck_2882_ == 0)
{
v___x_2865_ = v_a_2841_;
v_isShared_2866_ = v_isSharedCheck_2882_;
goto v_resetjp_2864_;
}
else
{
lean_inc(v_cases_2863_);
lean_dec(v_a_2841_);
v___x_2865_ = lean_box(0);
v_isShared_2866_ = v_isSharedCheck_2882_;
goto v_resetjp_2864_;
}
v_resetjp_2864_:
{
lean_object* v_alts_2867_; lean_object* v___x_2868_; lean_object* v___x_2869_; uint8_t v___x_2870_; 
v_alts_2867_ = lean_ctor_get(v_cases_2863_, 3);
lean_inc_ref(v_alts_2867_);
lean_dec_ref(v_cases_2863_);
v___x_2868_ = lean_unsigned_to_nat(0u);
v___x_2869_ = lean_array_get_size(v_alts_2867_);
v___x_2870_ = lean_nat_dec_lt(v___x_2868_, v___x_2869_);
if (v___x_2870_ == 0)
{
lean_object* v___x_2871_; lean_object* v___x_2873_; 
lean_dec_ref(v_alts_2867_);
lean_dec_ref(v_f_2840_);
v___x_2871_ = lean_box(v___x_2870_);
if (v_isShared_2866_ == 0)
{
lean_ctor_set_tag(v___x_2865_, 0);
lean_ctor_set(v___x_2865_, 0, v___x_2871_);
v___x_2873_ = v___x_2865_;
goto v_reusejp_2872_;
}
else
{
lean_object* v_reuseFailAlloc_2874_; 
v_reuseFailAlloc_2874_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2874_, 0, v___x_2871_);
v___x_2873_ = v_reuseFailAlloc_2874_;
goto v_reusejp_2872_;
}
v_reusejp_2872_:
{
return v___x_2873_;
}
}
else
{
if (v___x_2870_ == 0)
{
lean_object* v___x_2875_; lean_object* v___x_2877_; 
lean_dec_ref(v_alts_2867_);
lean_dec_ref(v_f_2840_);
v___x_2875_ = lean_box(v___x_2870_);
if (v_isShared_2866_ == 0)
{
lean_ctor_set_tag(v___x_2865_, 0);
lean_ctor_set(v___x_2865_, 0, v___x_2875_);
v___x_2877_ = v___x_2865_;
goto v_reusejp_2876_;
}
else
{
lean_object* v_reuseFailAlloc_2878_; 
v_reuseFailAlloc_2878_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2878_, 0, v___x_2875_);
v___x_2877_ = v_reuseFailAlloc_2878_;
goto v_reusejp_2876_;
}
v_reusejp_2876_:
{
return v___x_2877_;
}
}
else
{
size_t v___x_2879_; size_t v___x_2880_; lean_object* v___x_2881_; 
lean_del_object(v___x_2865_);
v___x_2879_ = ((size_t)0ULL);
v___x_2880_ = lean_usize_of_nat(v___x_2869_);
v___x_2881_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go_spec__0(v_pu_2839_, v_f_2840_, v_alts_2867_, v___x_2879_, v___x_2880_, v_a_2842_, v_a_2843_, v_a_2844_, v_a_2845_);
lean_dec_ref(v_alts_2867_);
return v___x_2881_;
}
}
}
}
case 6:
{
lean_object* v_type_2883_; lean_object* v___x_2884_; 
v_type_2883_ = lean_ctor_get(v_a_2841_, 0);
lean_inc_ref(v_type_2883_);
lean_dec_ref_known(v_a_2841_, 1);
lean_inc(v_a_2845_);
lean_inc_ref(v_a_2844_);
lean_inc(v_a_2843_);
lean_inc_ref(v_a_2842_);
v___x_2884_ = lean_apply_6(v_f_2840_, v_type_2883_, v_a_2842_, v_a_2843_, v_a_2844_, v_a_2845_, lean_box(0));
return v___x_2884_;
}
case 7:
{
lean_object* v_k_2885_; 
v_k_2885_ = lean_ctor_get(v_a_2841_, 3);
lean_inc_ref(v_k_2885_);
lean_dec_ref_known(v_a_2841_, 4);
v_a_2841_ = v_k_2885_;
goto _start;
}
case 8:
{
lean_object* v_k_2887_; 
v_k_2887_ = lean_ctor_get(v_a_2841_, 3);
lean_inc_ref(v_k_2887_);
lean_dec_ref_known(v_a_2841_, 4);
v_a_2841_ = v_k_2887_;
goto _start;
}
case 9:
{
lean_object* v_k_2889_; 
v_k_2889_ = lean_ctor_get(v_a_2841_, 5);
lean_inc_ref(v_k_2889_);
lean_dec_ref_known(v_a_2841_, 6);
v_a_2841_ = v_k_2889_;
goto _start;
}
case 10:
{
lean_object* v_k_2891_; 
v_k_2891_ = lean_ctor_get(v_a_2841_, 2);
lean_inc_ref(v_k_2891_);
lean_dec_ref_known(v_a_2841_, 3);
v_a_2841_ = v_k_2891_;
goto _start;
}
case 11:
{
lean_object* v_k_2893_; 
v_k_2893_ = lean_ctor_get(v_a_2841_, 2);
lean_inc_ref(v_k_2893_);
lean_dec_ref_known(v_a_2841_, 3);
v_a_2841_ = v_k_2893_;
goto _start;
}
case 12:
{
lean_object* v_k_2895_; 
v_k_2895_ = lean_ctor_get(v_a_2841_, 3);
lean_inc_ref(v_k_2895_);
lean_dec_ref_known(v_a_2841_, 4);
v_a_2841_ = v_k_2895_;
goto _start;
}
case 13:
{
lean_object* v_k_2897_; 
v_k_2897_ = lean_ctor_get(v_a_2841_, 1);
lean_inc_ref(v_k_2897_);
lean_dec_ref_known(v_a_2841_, 2);
v_a_2841_ = v_k_2897_;
goto _start;
}
case 14:
{
lean_object* v_k_2899_; 
v_k_2899_ = lean_ctor_get(v_a_2841_, 3);
lean_inc_ref(v_k_2899_);
lean_dec_ref_known(v_a_2841_, 4);
v_a_2841_ = v_k_2899_;
goto _start;
}
default: 
{
uint8_t v___x_2901_; lean_object* v___x_2902_; lean_object* v___x_2903_; 
lean_dec_ref(v_a_2841_);
lean_dec_ref(v_f_2840_);
v___x_2901_ = 0;
v___x_2902_ = lean_box(v___x_2901_);
v___x_2903_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2903_, 0, v___x_2902_);
return v___x_2903_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go_spec__0(uint8_t v_pu_2904_, lean_object* v_f_2905_, lean_object* v_as_2906_, size_t v_i_2907_, size_t v_stop_2908_, lean_object* v___y_2909_, lean_object* v___y_2910_, lean_object* v___y_2911_, lean_object* v___y_2912_){
_start:
{
uint8_t v___x_2914_; 
v___x_2914_ = lean_usize_dec_eq(v_i_2907_, v_stop_2908_);
if (v___x_2914_ == 0)
{
uint8_t v___x_2915_; lean_object* v___y_2917_; lean_object* v___x_2932_; 
v___x_2915_ = 1;
v___x_2932_ = lean_array_uget_borrowed(v_as_2906_, v_i_2907_);
switch(lean_obj_tag(v___x_2932_))
{
case 0:
{
lean_object* v_code_2933_; 
v_code_2933_ = lean_ctor_get(v___x_2932_, 2);
lean_inc_ref(v_code_2933_);
v___y_2917_ = v_code_2933_;
goto v___jp_2916_;
}
case 1:
{
lean_object* v_code_2934_; 
v_code_2934_ = lean_ctor_get(v___x_2932_, 1);
lean_inc_ref(v_code_2934_);
v___y_2917_ = v_code_2934_;
goto v___jp_2916_;
}
case 2:
{
lean_object* v_code_2935_; 
v_code_2935_ = lean_ctor_get(v___x_2932_, 0);
lean_inc_ref(v_code_2935_);
v___y_2917_ = v_code_2935_;
goto v___jp_2916_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2916_:
{
lean_object* v___x_2918_; 
lean_inc_ref(v_f_2905_);
v___x_2918_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go(v_pu_2904_, v_f_2905_, v___y_2917_, v___y_2909_, v___y_2910_, v___y_2911_, v___y_2912_);
if (lean_ptr_tag(v___x_2918_) == 0)
{
lean_object* v_a_2919_; lean_object* v___x_2921_; uint8_t v_isShared_2922_; uint8_t v_isSharedCheck_2931_; 
v_a_2919_ = lean_ctor_get(v___x_2918_, 0);
v_isSharedCheck_2931_ = !lean_is_exclusive(v___x_2918_);
if (v_isSharedCheck_2931_ == 0)
{
v___x_2921_ = v___x_2918_;
v_isShared_2922_ = v_isSharedCheck_2931_;
goto v_resetjp_2920_;
}
else
{
lean_inc(v_a_2919_);
lean_dec(v___x_2918_);
v___x_2921_ = lean_box(0);
v_isShared_2922_ = v_isSharedCheck_2931_;
goto v_resetjp_2920_;
}
v_resetjp_2920_:
{
uint8_t v___x_2923_; 
v___x_2923_ = lean_unbox(v_a_2919_);
lean_dec(v_a_2919_);
if (v___x_2923_ == 0)
{
size_t v___x_2924_; size_t v___x_2925_; 
lean_del_object(v___x_2921_);
v___x_2924_ = ((size_t)1ULL);
v___x_2925_ = lean_usize_add(v_i_2907_, v___x_2924_);
v_i_2907_ = v___x_2925_;
goto _start;
}
else
{
lean_object* v___x_2927_; lean_object* v___x_2929_; 
lean_dec_ref(v_f_2905_);
v___x_2927_ = lean_box(v___x_2915_);
if (v_isShared_2922_ == 0)
{
lean_ctor_set(v___x_2921_, 0, v___x_2927_);
v___x_2929_ = v___x_2921_;
goto v_reusejp_2928_;
}
else
{
lean_object* v_reuseFailAlloc_2930_; 
v_reuseFailAlloc_2930_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2930_, 0, v___x_2927_);
v___x_2929_ = v_reuseFailAlloc_2930_;
goto v_reusejp_2928_;
}
v_reusejp_2928_:
{
return v___x_2929_;
}
}
}
}
else
{
lean_dec_ref(v_f_2905_);
return v___x_2918_;
}
}
}
else
{
uint8_t v___x_2936_; lean_object* v___x_2937_; lean_object* v___x_2938_; 
lean_dec_ref(v_f_2905_);
v___x_2936_ = 0;
v___x_2937_ = lean_box(v___x_2936_);
v___x_2938_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2938_, 0, v___x_2937_);
return v___x_2938_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go_spec__0___boxed(lean_object* v_pu_2939_, lean_object* v_f_2940_, lean_object* v_as_2941_, lean_object* v_i_2942_, lean_object* v_stop_2943_, lean_object* v___y_2944_, lean_object* v___y_2945_, lean_object* v___y_2946_, lean_object* v___y_2947_, lean_object* v___y_2948_){
_start:
{
uint8_t v_pu_boxed_2949_; size_t v_i_boxed_2950_; size_t v_stop_boxed_2951_; lean_object* v_res_2952_; 
v_pu_boxed_2949_ = lean_unbox(v_pu_2939_);
v_i_boxed_2950_ = lean_unbox_usize(v_i_2942_);
lean_dec(v_i_2942_);
v_stop_boxed_2951_ = lean_unbox_usize(v_stop_2943_);
lean_dec(v_stop_2943_);
v_res_2952_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go_spec__0(v_pu_boxed_2949_, v_f_2940_, v_as_2941_, v_i_boxed_2950_, v_stop_boxed_2951_, v___y_2944_, v___y_2945_, v___y_2946_, v___y_2947_);
lean_dec(v___y_2947_);
lean_dec_ref(v___y_2946_);
lean_dec(v___y_2945_);
lean_dec_ref(v___y_2944_);
lean_dec_ref(v_as_2941_);
return v_res_2952_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go___boxed(lean_object* v_pu_2953_, lean_object* v_f_2954_, lean_object* v_a_2955_, lean_object* v_a_2956_, lean_object* v_a_2957_, lean_object* v_a_2958_, lean_object* v_a_2959_, lean_object* v_a_2960_){
_start:
{
uint8_t v_pu_boxed_2961_; lean_object* v_res_2962_; 
v_pu_boxed_2961_ = lean_unbox(v_pu_2953_);
v_res_2962_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go(v_pu_boxed_2961_, v_f_2954_, v_a_2955_, v_a_2956_, v_a_2957_, v_a_2958_, v_a_2959_);
lean_dec(v_a_2959_);
lean_dec_ref(v_a_2958_);
lean_dec(v_a_2957_);
lean_dec_ref(v_a_2956_);
return v_res_2962_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByUnreach_spec__0(uint8_t v_pu_2963_, lean_object* v_f_2964_, lean_object* v_as_2965_, size_t v_i_2966_, size_t v_stop_2967_, lean_object* v_b_2968_, lean_object* v___y_2969_, lean_object* v___y_2970_, lean_object* v___y_2971_, lean_object* v___y_2972_){
_start:
{
lean_object* v_a_2975_; uint8_t v___x_2979_; 
v___x_2979_ = lean_usize_dec_eq(v_i_2966_, v_stop_2967_);
if (v___x_2979_ == 0)
{
lean_object* v___x_2980_; lean_object* v_value_2981_; lean_object* v___x_2982_; lean_object* v___x_2983_; lean_object* v___x_2984_; 
v___x_2980_ = lean_array_uget_borrowed(v_as_2965_, v_i_2966_);
v_value_2981_ = lean_ctor_get(v___x_2980_, 1);
v___x_2982_ = lean_box(v_pu_2963_);
lean_inc_ref(v_f_2964_);
v___x_2983_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go___boxed), 8, 2);
lean_closure_set(v___x_2983_, 0, v___x_2982_);
lean_closure_set(v___x_2983_, 1, v_f_2964_);
lean_inc_ref(v_value_2981_);
v___x_2984_ = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_value_2981_, v___x_2983_, v___y_2969_, v___y_2970_, v___y_2971_, v___y_2972_);
if (lean_ptr_tag(v___x_2984_) == 0)
{
lean_object* v_a_2985_; uint8_t v___x_2986_; 
v_a_2985_ = lean_ctor_get(v___x_2984_, 0);
lean_inc(v_a_2985_);
lean_dec_ref_known(v___x_2984_, 1);
v___x_2986_ = lean_unbox(v_a_2985_);
lean_dec(v_a_2985_);
if (v___x_2986_ == 0)
{
v_a_2975_ = v_b_2968_;
goto v___jp_2974_;
}
else
{
lean_object* v___x_2987_; 
lean_inc(v___x_2980_);
v___x_2987_ = lean_array_push(v_b_2968_, v___x_2980_);
v_a_2975_ = v___x_2987_;
goto v___jp_2974_;
}
}
else
{
lean_object* v_a_2988_; lean_object* v___x_2990_; uint8_t v_isShared_2991_; uint8_t v_isSharedCheck_2995_; 
lean_dec_ref(v_b_2968_);
lean_dec_ref(v_f_2964_);
v_a_2988_ = lean_ctor_get(v___x_2984_, 0);
v_isSharedCheck_2995_ = !lean_is_exclusive(v___x_2984_);
if (v_isSharedCheck_2995_ == 0)
{
v___x_2990_ = v___x_2984_;
v_isShared_2991_ = v_isSharedCheck_2995_;
goto v_resetjp_2989_;
}
else
{
lean_inc(v_a_2988_);
lean_dec(v___x_2984_);
v___x_2990_ = lean_box(0);
v_isShared_2991_ = v_isSharedCheck_2995_;
goto v_resetjp_2989_;
}
v_resetjp_2989_:
{
lean_object* v___x_2993_; 
if (v_isShared_2991_ == 0)
{
v___x_2993_ = v___x_2990_;
goto v_reusejp_2992_;
}
else
{
lean_object* v_reuseFailAlloc_2994_; 
v_reuseFailAlloc_2994_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2994_, 0, v_a_2988_);
v___x_2993_ = v_reuseFailAlloc_2994_;
goto v_reusejp_2992_;
}
v_reusejp_2992_:
{
return v___x_2993_;
}
}
}
}
else
{
lean_object* v___x_2996_; 
lean_dec_ref(v_f_2964_);
v___x_2996_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2996_, 0, v_b_2968_);
return v___x_2996_;
}
v___jp_2974_:
{
size_t v___x_2976_; size_t v___x_2977_; 
v___x_2976_ = ((size_t)1ULL);
v___x_2977_ = lean_usize_add(v_i_2966_, v___x_2976_);
v_i_2966_ = v___x_2977_;
v_b_2968_ = v_a_2975_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByUnreach_spec__0___boxed(lean_object* v_pu_2997_, lean_object* v_f_2998_, lean_object* v_as_2999_, lean_object* v_i_3000_, lean_object* v_stop_3001_, lean_object* v_b_3002_, lean_object* v___y_3003_, lean_object* v___y_3004_, lean_object* v___y_3005_, lean_object* v___y_3006_, lean_object* v___y_3007_){
_start:
{
uint8_t v_pu_boxed_3008_; size_t v_i_boxed_3009_; size_t v_stop_boxed_3010_; lean_object* v_res_3011_; 
v_pu_boxed_3008_ = lean_unbox(v_pu_2997_);
v_i_boxed_3009_ = lean_unbox_usize(v_i_3000_);
lean_dec(v_i_3000_);
v_stop_boxed_3010_ = lean_unbox_usize(v_stop_3001_);
lean_dec(v_stop_3001_);
v_res_3011_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByUnreach_spec__0(v_pu_boxed_3008_, v_f_2998_, v_as_2999_, v_i_boxed_3009_, v_stop_boxed_3010_, v_b_3002_, v___y_3003_, v___y_3004_, v___y_3005_, v___y_3006_);
lean_dec(v___y_3006_);
lean_dec_ref(v___y_3005_);
lean_dec(v___y_3004_);
lean_dec_ref(v___y_3003_);
lean_dec_ref(v_as_2999_);
return v_res_3011_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByUnreach(uint8_t v_pu_3012_, lean_object* v_f_3013_, lean_object* v_a_3014_, lean_object* v_a_3015_, lean_object* v_a_3016_, lean_object* v_a_3017_, lean_object* v_a_3018_){
_start:
{
lean_object* v___x_3020_; lean_object* v___x_3021_; lean_object* v___x_3022_; uint8_t v___x_3023_; 
v___x_3020_ = lean_unsigned_to_nat(0u);
v___x_3021_ = lean_array_get_size(v_a_3014_);
v___x_3022_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0));
v___x_3023_ = lean_nat_dec_lt(v___x_3020_, v___x_3021_);
if (v___x_3023_ == 0)
{
lean_object* v___x_3024_; 
lean_dec_ref(v_f_3013_);
v___x_3024_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3024_, 0, v___x_3022_);
return v___x_3024_;
}
else
{
size_t v___x_3025_; size_t v___x_3026_; lean_object* v___x_3027_; 
v___x_3025_ = ((size_t)0ULL);
v___x_3026_ = lean_usize_of_nat(v___x_3021_);
v___x_3027_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByUnreach_spec__0(v_pu_3012_, v_f_3013_, v_a_3014_, v___x_3025_, v___x_3026_, v___x_3022_, v_a_3015_, v_a_3016_, v_a_3017_, v_a_3018_);
return v___x_3027_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByUnreach___boxed(lean_object* v_pu_3028_, lean_object* v_f_3029_, lean_object* v_a_3030_, lean_object* v_a_3031_, lean_object* v_a_3032_, lean_object* v_a_3033_, lean_object* v_a_3034_, lean_object* v_a_3035_){
_start:
{
uint8_t v_pu_boxed_3036_; lean_object* v_res_3037_; 
v_pu_boxed_3036_ = lean_unbox(v_pu_3028_);
v_res_3037_ = l_Lean_Compiler_LCNF_Probe_filterByUnreach(v_pu_boxed_3036_, v_f_3029_, v_a_3030_, v_a_3031_, v_a_3032_, v_a_3033_, v_a_3034_);
lean_dec(v_a_3034_);
lean_dec_ref(v_a_3033_);
lean_dec(v_a_3032_);
lean_dec_ref(v_a_3031_);
lean_dec_ref(v_a_3030_);
return v_res_3037_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_declNames___redArg___lam__0(lean_object* v_decl_3038_, lean_object* v___y_3039_, lean_object* v___y_3040_, lean_object* v___y_3041_, lean_object* v___y_3042_){
_start:
{
lean_object* v_toSignature_3044_; lean_object* v_name_3045_; lean_object* v___x_3046_; 
v_toSignature_3044_ = lean_ctor_get(v_decl_3038_, 0);
v_name_3045_ = lean_ctor_get(v_toSignature_3044_, 0);
lean_inc(v_name_3045_);
v___x_3046_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3046_, 0, v_name_3045_);
return v___x_3046_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_declNames___redArg___lam__0___boxed(lean_object* v_decl_3047_, lean_object* v___y_3048_, lean_object* v___y_3049_, lean_object* v___y_3050_, lean_object* v___y_3051_, lean_object* v___y_3052_){
_start:
{
lean_object* v_res_3053_; 
v_res_3053_ = l_Lean_Compiler_LCNF_Probe_declNames___redArg___lam__0(v_decl_3047_, v___y_3048_, v___y_3049_, v___y_3050_, v___y_3051_);
lean_dec(v___y_3051_);
lean_dec_ref(v___y_3050_);
lean_dec(v___y_3049_);
lean_dec_ref(v___y_3048_);
lean_dec_ref(v_decl_3047_);
return v_res_3053_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_declNames___redArg(lean_object* v_a_3055_, lean_object* v_a_3056_, lean_object* v_a_3057_, lean_object* v_a_3058_, lean_object* v_a_3059_){
_start:
{
lean_object* v___x_3061_; lean_object* v_toApplicative_3062_; lean_object* v_toFunctor_3063_; lean_object* v_toSeq_3064_; lean_object* v_toSeqLeft_3065_; lean_object* v_toSeqRight_3066_; lean_object* v___f_3067_; lean_object* v___f_3068_; lean_object* v___f_3069_; lean_object* v___f_3070_; lean_object* v___x_3071_; lean_object* v___f_3072_; lean_object* v___f_3073_; lean_object* v___f_3074_; lean_object* v___x_3075_; lean_object* v___x_3076_; lean_object* v___x_3077_; lean_object* v_toApplicative_3078_; lean_object* v___x_3080_; uint8_t v_isShared_3081_; uint8_t v_isSharedCheck_3110_; 
v___x_3061_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1, &l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1);
v_toApplicative_3062_ = lean_ctor_get(v___x_3061_, 0);
v_toFunctor_3063_ = lean_ctor_get(v_toApplicative_3062_, 0);
v_toSeq_3064_ = lean_ctor_get(v_toApplicative_3062_, 2);
v_toSeqLeft_3065_ = lean_ctor_get(v_toApplicative_3062_, 3);
v_toSeqRight_3066_ = lean_ctor_get(v_toApplicative_3062_, 4);
v___f_3067_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__2));
v___f_3068_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_3063_, 2);
v___f_3069_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3069_, 0, v_toFunctor_3063_);
v___f_3070_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3070_, 0, v_toFunctor_3063_);
v___x_3071_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3071_, 0, v___f_3069_);
lean_ctor_set(v___x_3071_, 1, v___f_3070_);
lean_inc(v_toSeqRight_3066_);
v___f_3072_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3072_, 0, v_toSeqRight_3066_);
lean_inc(v_toSeqLeft_3065_);
v___f_3073_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3073_, 0, v_toSeqLeft_3065_);
lean_inc(v_toSeq_3064_);
v___f_3074_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3074_, 0, v_toSeq_3064_);
v___x_3075_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3075_, 0, v___x_3071_);
lean_ctor_set(v___x_3075_, 1, v___f_3067_);
lean_ctor_set(v___x_3075_, 2, v___f_3074_);
lean_ctor_set(v___x_3075_, 3, v___f_3073_);
lean_ctor_set(v___x_3075_, 4, v___f_3072_);
v___x_3076_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3076_, 0, v___x_3075_);
lean_ctor_set(v___x_3076_, 1, v___f_3068_);
v___x_3077_ = l_StateRefT_x27_instMonad___redArg(v___x_3076_);
v_toApplicative_3078_ = lean_ctor_get(v___x_3077_, 0);
v_isSharedCheck_3110_ = !lean_is_exclusive(v___x_3077_);
if (v_isSharedCheck_3110_ == 0)
{
lean_object* v_unused_3111_; 
v_unused_3111_ = lean_ctor_get(v___x_3077_, 1);
lean_dec(v_unused_3111_);
v___x_3080_ = v___x_3077_;
v_isShared_3081_ = v_isSharedCheck_3110_;
goto v_resetjp_3079_;
}
else
{
lean_inc(v_toApplicative_3078_);
lean_dec(v___x_3077_);
v___x_3080_ = lean_box(0);
v_isShared_3081_ = v_isSharedCheck_3110_;
goto v_resetjp_3079_;
}
v_resetjp_3079_:
{
lean_object* v_toFunctor_3082_; lean_object* v_toSeq_3083_; lean_object* v_toSeqLeft_3084_; lean_object* v_toSeqRight_3085_; lean_object* v___x_3087_; uint8_t v_isShared_3088_; uint8_t v_isSharedCheck_3108_; 
v_toFunctor_3082_ = lean_ctor_get(v_toApplicative_3078_, 0);
v_toSeq_3083_ = lean_ctor_get(v_toApplicative_3078_, 2);
v_toSeqLeft_3084_ = lean_ctor_get(v_toApplicative_3078_, 3);
v_toSeqRight_3085_ = lean_ctor_get(v_toApplicative_3078_, 4);
v_isSharedCheck_3108_ = !lean_is_exclusive(v_toApplicative_3078_);
if (v_isSharedCheck_3108_ == 0)
{
lean_object* v_unused_3109_; 
v_unused_3109_ = lean_ctor_get(v_toApplicative_3078_, 1);
lean_dec(v_unused_3109_);
v___x_3087_ = v_toApplicative_3078_;
v_isShared_3088_ = v_isSharedCheck_3108_;
goto v_resetjp_3086_;
}
else
{
lean_inc(v_toSeqRight_3085_);
lean_inc(v_toSeqLeft_3084_);
lean_inc(v_toSeq_3083_);
lean_inc(v_toFunctor_3082_);
lean_dec(v_toApplicative_3078_);
v___x_3087_ = lean_box(0);
v_isShared_3088_ = v_isSharedCheck_3108_;
goto v_resetjp_3086_;
}
v_resetjp_3086_:
{
lean_object* v___f_3089_; lean_object* v___f_3090_; lean_object* v___f_3091_; lean_object* v___f_3092_; lean_object* v___f_3093_; lean_object* v___x_3094_; lean_object* v___f_3095_; lean_object* v___f_3096_; lean_object* v___f_3097_; lean_object* v___x_3099_; 
v___f_3089_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_declNames___redArg___closed__0));
v___f_3090_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__4));
v___f_3091_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__5));
lean_inc_ref(v_toFunctor_3082_);
v___f_3092_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3092_, 0, v_toFunctor_3082_);
v___f_3093_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3093_, 0, v_toFunctor_3082_);
v___x_3094_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3094_, 0, v___f_3092_);
lean_ctor_set(v___x_3094_, 1, v___f_3093_);
v___f_3095_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3095_, 0, v_toSeqRight_3085_);
v___f_3096_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3096_, 0, v_toSeqLeft_3084_);
v___f_3097_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3097_, 0, v_toSeq_3083_);
if (v_isShared_3088_ == 0)
{
lean_ctor_set(v___x_3087_, 4, v___f_3095_);
lean_ctor_set(v___x_3087_, 3, v___f_3096_);
lean_ctor_set(v___x_3087_, 2, v___f_3097_);
lean_ctor_set(v___x_3087_, 1, v___f_3090_);
lean_ctor_set(v___x_3087_, 0, v___x_3094_);
v___x_3099_ = v___x_3087_;
goto v_reusejp_3098_;
}
else
{
lean_object* v_reuseFailAlloc_3107_; 
v_reuseFailAlloc_3107_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3107_, 0, v___x_3094_);
lean_ctor_set(v_reuseFailAlloc_3107_, 1, v___f_3090_);
lean_ctor_set(v_reuseFailAlloc_3107_, 2, v___f_3097_);
lean_ctor_set(v_reuseFailAlloc_3107_, 3, v___f_3096_);
lean_ctor_set(v_reuseFailAlloc_3107_, 4, v___f_3095_);
v___x_3099_ = v_reuseFailAlloc_3107_;
goto v_reusejp_3098_;
}
v_reusejp_3098_:
{
lean_object* v___x_3101_; 
if (v_isShared_3081_ == 0)
{
lean_ctor_set(v___x_3080_, 1, v___f_3091_);
lean_ctor_set(v___x_3080_, 0, v___x_3099_);
v___x_3101_ = v___x_3080_;
goto v_reusejp_3100_;
}
else
{
lean_object* v_reuseFailAlloc_3106_; 
v_reuseFailAlloc_3106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3106_, 0, v___x_3099_);
lean_ctor_set(v_reuseFailAlloc_3106_, 1, v___f_3091_);
v___x_3101_ = v_reuseFailAlloc_3106_;
goto v_reusejp_3100_;
}
v_reusejp_3100_:
{
size_t v_sz_3102_; size_t v___x_3103_; lean_object* v___x_55__overap_3104_; lean_object* v___x_3105_; 
v_sz_3102_ = lean_array_size(v_a_3055_);
v___x_3103_ = ((size_t)0ULL);
v___x_55__overap_3104_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_3101_, v___f_3089_, v_sz_3102_, v___x_3103_, v_a_3055_);
lean_inc(v_a_3059_);
lean_inc_ref(v_a_3058_);
lean_inc(v_a_3057_);
lean_inc_ref(v_a_3056_);
v___x_3105_ = lean_apply_5(v___x_55__overap_3104_, v_a_3056_, v_a_3057_, v_a_3058_, v_a_3059_, lean_box(0));
return v___x_3105_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_declNames___redArg___boxed(lean_object* v_a_3112_, lean_object* v_a_3113_, lean_object* v_a_3114_, lean_object* v_a_3115_, lean_object* v_a_3116_, lean_object* v_a_3117_){
_start:
{
lean_object* v_res_3118_; 
v_res_3118_ = l_Lean_Compiler_LCNF_Probe_declNames___redArg(v_a_3112_, v_a_3113_, v_a_3114_, v_a_3115_, v_a_3116_);
lean_dec(v_a_3116_);
lean_dec_ref(v_a_3115_);
lean_dec(v_a_3114_);
lean_dec_ref(v_a_3113_);
return v_res_3118_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_declNames(uint8_t v_pu_3119_, lean_object* v_a_3120_, lean_object* v_a_3121_, lean_object* v_a_3122_, lean_object* v_a_3123_, lean_object* v_a_3124_){
_start:
{
lean_object* v___x_3126_; lean_object* v_toApplicative_3127_; lean_object* v_toFunctor_3128_; lean_object* v_toSeq_3129_; lean_object* v_toSeqLeft_3130_; lean_object* v_toSeqRight_3131_; lean_object* v___f_3132_; lean_object* v___f_3133_; lean_object* v___f_3134_; lean_object* v___f_3135_; lean_object* v___x_3136_; lean_object* v___f_3137_; lean_object* v___f_3138_; lean_object* v___f_3139_; lean_object* v___x_3140_; lean_object* v___x_3141_; lean_object* v___x_3142_; lean_object* v_toApplicative_3143_; lean_object* v___x_3145_; uint8_t v_isShared_3146_; uint8_t v_isSharedCheck_3175_; 
v___x_3126_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1, &l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1);
v_toApplicative_3127_ = lean_ctor_get(v___x_3126_, 0);
v_toFunctor_3128_ = lean_ctor_get(v_toApplicative_3127_, 0);
v_toSeq_3129_ = lean_ctor_get(v_toApplicative_3127_, 2);
v_toSeqLeft_3130_ = lean_ctor_get(v_toApplicative_3127_, 3);
v_toSeqRight_3131_ = lean_ctor_get(v_toApplicative_3127_, 4);
v___f_3132_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__2));
v___f_3133_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_3128_, 2);
v___f_3134_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3134_, 0, v_toFunctor_3128_);
v___f_3135_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3135_, 0, v_toFunctor_3128_);
v___x_3136_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3136_, 0, v___f_3134_);
lean_ctor_set(v___x_3136_, 1, v___f_3135_);
lean_inc(v_toSeqRight_3131_);
v___f_3137_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3137_, 0, v_toSeqRight_3131_);
lean_inc(v_toSeqLeft_3130_);
v___f_3138_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3138_, 0, v_toSeqLeft_3130_);
lean_inc(v_toSeq_3129_);
v___f_3139_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3139_, 0, v_toSeq_3129_);
v___x_3140_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3140_, 0, v___x_3136_);
lean_ctor_set(v___x_3140_, 1, v___f_3132_);
lean_ctor_set(v___x_3140_, 2, v___f_3139_);
lean_ctor_set(v___x_3140_, 3, v___f_3138_);
lean_ctor_set(v___x_3140_, 4, v___f_3137_);
v___x_3141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3141_, 0, v___x_3140_);
lean_ctor_set(v___x_3141_, 1, v___f_3133_);
v___x_3142_ = l_StateRefT_x27_instMonad___redArg(v___x_3141_);
v_toApplicative_3143_ = lean_ctor_get(v___x_3142_, 0);
v_isSharedCheck_3175_ = !lean_is_exclusive(v___x_3142_);
if (v_isSharedCheck_3175_ == 0)
{
lean_object* v_unused_3176_; 
v_unused_3176_ = lean_ctor_get(v___x_3142_, 1);
lean_dec(v_unused_3176_);
v___x_3145_ = v___x_3142_;
v_isShared_3146_ = v_isSharedCheck_3175_;
goto v_resetjp_3144_;
}
else
{
lean_inc(v_toApplicative_3143_);
lean_dec(v___x_3142_);
v___x_3145_ = lean_box(0);
v_isShared_3146_ = v_isSharedCheck_3175_;
goto v_resetjp_3144_;
}
v_resetjp_3144_:
{
lean_object* v_toFunctor_3147_; lean_object* v_toSeq_3148_; lean_object* v_toSeqLeft_3149_; lean_object* v_toSeqRight_3150_; lean_object* v___x_3152_; uint8_t v_isShared_3153_; uint8_t v_isSharedCheck_3173_; 
v_toFunctor_3147_ = lean_ctor_get(v_toApplicative_3143_, 0);
v_toSeq_3148_ = lean_ctor_get(v_toApplicative_3143_, 2);
v_toSeqLeft_3149_ = lean_ctor_get(v_toApplicative_3143_, 3);
v_toSeqRight_3150_ = lean_ctor_get(v_toApplicative_3143_, 4);
v_isSharedCheck_3173_ = !lean_is_exclusive(v_toApplicative_3143_);
if (v_isSharedCheck_3173_ == 0)
{
lean_object* v_unused_3174_; 
v_unused_3174_ = lean_ctor_get(v_toApplicative_3143_, 1);
lean_dec(v_unused_3174_);
v___x_3152_ = v_toApplicative_3143_;
v_isShared_3153_ = v_isSharedCheck_3173_;
goto v_resetjp_3151_;
}
else
{
lean_inc(v_toSeqRight_3150_);
lean_inc(v_toSeqLeft_3149_);
lean_inc(v_toSeq_3148_);
lean_inc(v_toFunctor_3147_);
lean_dec(v_toApplicative_3143_);
v___x_3152_ = lean_box(0);
v_isShared_3153_ = v_isSharedCheck_3173_;
goto v_resetjp_3151_;
}
v_resetjp_3151_:
{
lean_object* v___f_3154_; lean_object* v___f_3155_; lean_object* v___f_3156_; lean_object* v___f_3157_; lean_object* v___f_3158_; lean_object* v___x_3159_; lean_object* v___f_3160_; lean_object* v___f_3161_; lean_object* v___f_3162_; lean_object* v___x_3164_; 
v___f_3154_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_declNames___redArg___closed__0));
v___f_3155_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__4));
v___f_3156_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__5));
lean_inc_ref(v_toFunctor_3147_);
v___f_3157_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3157_, 0, v_toFunctor_3147_);
v___f_3158_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3158_, 0, v_toFunctor_3147_);
v___x_3159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3159_, 0, v___f_3157_);
lean_ctor_set(v___x_3159_, 1, v___f_3158_);
v___f_3160_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3160_, 0, v_toSeqRight_3150_);
v___f_3161_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3161_, 0, v_toSeqLeft_3149_);
v___f_3162_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3162_, 0, v_toSeq_3148_);
if (v_isShared_3153_ == 0)
{
lean_ctor_set(v___x_3152_, 4, v___f_3160_);
lean_ctor_set(v___x_3152_, 3, v___f_3161_);
lean_ctor_set(v___x_3152_, 2, v___f_3162_);
lean_ctor_set(v___x_3152_, 1, v___f_3155_);
lean_ctor_set(v___x_3152_, 0, v___x_3159_);
v___x_3164_ = v___x_3152_;
goto v_reusejp_3163_;
}
else
{
lean_object* v_reuseFailAlloc_3172_; 
v_reuseFailAlloc_3172_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3172_, 0, v___x_3159_);
lean_ctor_set(v_reuseFailAlloc_3172_, 1, v___f_3155_);
lean_ctor_set(v_reuseFailAlloc_3172_, 2, v___f_3162_);
lean_ctor_set(v_reuseFailAlloc_3172_, 3, v___f_3161_);
lean_ctor_set(v_reuseFailAlloc_3172_, 4, v___f_3160_);
v___x_3164_ = v_reuseFailAlloc_3172_;
goto v_reusejp_3163_;
}
v_reusejp_3163_:
{
lean_object* v___x_3166_; 
if (v_isShared_3146_ == 0)
{
lean_ctor_set(v___x_3145_, 1, v___f_3156_);
lean_ctor_set(v___x_3145_, 0, v___x_3164_);
v___x_3166_ = v___x_3145_;
goto v_reusejp_3165_;
}
else
{
lean_object* v_reuseFailAlloc_3171_; 
v_reuseFailAlloc_3171_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3171_, 0, v___x_3164_);
lean_ctor_set(v_reuseFailAlloc_3171_, 1, v___f_3156_);
v___x_3166_ = v_reuseFailAlloc_3171_;
goto v_reusejp_3165_;
}
v_reusejp_3165_:
{
size_t v_sz_3167_; size_t v___x_3168_; lean_object* v___x_113__overap_3169_; lean_object* v___x_3170_; 
v_sz_3167_ = lean_array_size(v_a_3120_);
v___x_3168_ = ((size_t)0ULL);
v___x_113__overap_3169_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_3166_, v___f_3154_, v_sz_3167_, v___x_3168_, v_a_3120_);
lean_inc(v_a_3124_);
lean_inc_ref(v_a_3123_);
lean_inc(v_a_3122_);
lean_inc_ref(v_a_3121_);
v___x_3170_ = lean_apply_5(v___x_113__overap_3169_, v_a_3121_, v_a_3122_, v_a_3123_, v_a_3124_, lean_box(0));
return v___x_3170_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_declNames___boxed(lean_object* v_pu_3177_, lean_object* v_a_3178_, lean_object* v_a_3179_, lean_object* v_a_3180_, lean_object* v_a_3181_, lean_object* v_a_3182_, lean_object* v_a_3183_){
_start:
{
uint8_t v_pu_boxed_3184_; lean_object* v_res_3185_; 
v_pu_boxed_3184_ = lean_unbox(v_pu_3177_);
v_res_3185_ = l_Lean_Compiler_LCNF_Probe_declNames(v_pu_boxed_3184_, v_a_3178_, v_a_3179_, v_a_3180_, v_a_3181_, v_a_3182_);
lean_dec(v_a_3182_);
lean_dec_ref(v_a_3181_);
lean_dec(v_a_3180_);
lean_dec_ref(v_a_3179_);
return v_res_3185_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toString___redArg___lam__0(lean_object* v_inst_3186_, lean_object* v_x_3187_, lean_object* v___y_3188_, lean_object* v___y_3189_, lean_object* v___y_3190_, lean_object* v___y_3191_){
_start:
{
lean_object* v___x_3193_; lean_object* v___x_3194_; 
v___x_3193_ = lean_apply_1(v_inst_3186_, v_x_3187_);
v___x_3194_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3194_, 0, v___x_3193_);
return v___x_3194_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toString___redArg___lam__0___boxed(lean_object* v_inst_3195_, lean_object* v_x_3196_, lean_object* v___y_3197_, lean_object* v___y_3198_, lean_object* v___y_3199_, lean_object* v___y_3200_, lean_object* v___y_3201_){
_start:
{
lean_object* v_res_3202_; 
v_res_3202_ = l_Lean_Compiler_LCNF_Probe_toString___redArg___lam__0(v_inst_3195_, v_x_3196_, v___y_3197_, v___y_3198_, v___y_3199_, v___y_3200_);
lean_dec(v___y_3200_);
lean_dec_ref(v___y_3199_);
lean_dec(v___y_3198_);
lean_dec_ref(v___y_3197_);
return v_res_3202_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toString___redArg(lean_object* v_inst_3203_, lean_object* v_a_3204_, lean_object* v_a_3205_, lean_object* v_a_3206_, lean_object* v_a_3207_, lean_object* v_a_3208_){
_start:
{
lean_object* v___x_3210_; lean_object* v_toApplicative_3211_; lean_object* v_toFunctor_3212_; lean_object* v_toSeq_3213_; lean_object* v_toSeqLeft_3214_; lean_object* v_toSeqRight_3215_; lean_object* v___f_3216_; lean_object* v___f_3217_; lean_object* v___f_3218_; lean_object* v___f_3219_; lean_object* v___x_3220_; lean_object* v___f_3221_; lean_object* v___f_3222_; lean_object* v___f_3223_; lean_object* v___x_3224_; lean_object* v___x_3225_; lean_object* v___x_3226_; lean_object* v_toApplicative_3227_; lean_object* v___x_3229_; uint8_t v_isShared_3230_; uint8_t v_isSharedCheck_3259_; 
v___x_3210_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1, &l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1);
v_toApplicative_3211_ = lean_ctor_get(v___x_3210_, 0);
v_toFunctor_3212_ = lean_ctor_get(v_toApplicative_3211_, 0);
v_toSeq_3213_ = lean_ctor_get(v_toApplicative_3211_, 2);
v_toSeqLeft_3214_ = lean_ctor_get(v_toApplicative_3211_, 3);
v_toSeqRight_3215_ = lean_ctor_get(v_toApplicative_3211_, 4);
v___f_3216_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__2));
v___f_3217_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_3212_, 2);
v___f_3218_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3218_, 0, v_toFunctor_3212_);
v___f_3219_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3219_, 0, v_toFunctor_3212_);
v___x_3220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3220_, 0, v___f_3218_);
lean_ctor_set(v___x_3220_, 1, v___f_3219_);
lean_inc(v_toSeqRight_3215_);
v___f_3221_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3221_, 0, v_toSeqRight_3215_);
lean_inc(v_toSeqLeft_3214_);
v___f_3222_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3222_, 0, v_toSeqLeft_3214_);
lean_inc(v_toSeq_3213_);
v___f_3223_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3223_, 0, v_toSeq_3213_);
v___x_3224_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3224_, 0, v___x_3220_);
lean_ctor_set(v___x_3224_, 1, v___f_3216_);
lean_ctor_set(v___x_3224_, 2, v___f_3223_);
lean_ctor_set(v___x_3224_, 3, v___f_3222_);
lean_ctor_set(v___x_3224_, 4, v___f_3221_);
v___x_3225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3225_, 0, v___x_3224_);
lean_ctor_set(v___x_3225_, 1, v___f_3217_);
v___x_3226_ = l_StateRefT_x27_instMonad___redArg(v___x_3225_);
v_toApplicative_3227_ = lean_ctor_get(v___x_3226_, 0);
v_isSharedCheck_3259_ = !lean_is_exclusive(v___x_3226_);
if (v_isSharedCheck_3259_ == 0)
{
lean_object* v_unused_3260_; 
v_unused_3260_ = lean_ctor_get(v___x_3226_, 1);
lean_dec(v_unused_3260_);
v___x_3229_ = v___x_3226_;
v_isShared_3230_ = v_isSharedCheck_3259_;
goto v_resetjp_3228_;
}
else
{
lean_inc(v_toApplicative_3227_);
lean_dec(v___x_3226_);
v___x_3229_ = lean_box(0);
v_isShared_3230_ = v_isSharedCheck_3259_;
goto v_resetjp_3228_;
}
v_resetjp_3228_:
{
lean_object* v_toFunctor_3231_; lean_object* v_toSeq_3232_; lean_object* v_toSeqLeft_3233_; lean_object* v_toSeqRight_3234_; lean_object* v___x_3236_; uint8_t v_isShared_3237_; uint8_t v_isSharedCheck_3257_; 
v_toFunctor_3231_ = lean_ctor_get(v_toApplicative_3227_, 0);
v_toSeq_3232_ = lean_ctor_get(v_toApplicative_3227_, 2);
v_toSeqLeft_3233_ = lean_ctor_get(v_toApplicative_3227_, 3);
v_toSeqRight_3234_ = lean_ctor_get(v_toApplicative_3227_, 4);
v_isSharedCheck_3257_ = !lean_is_exclusive(v_toApplicative_3227_);
if (v_isSharedCheck_3257_ == 0)
{
lean_object* v_unused_3258_; 
v_unused_3258_ = lean_ctor_get(v_toApplicative_3227_, 1);
lean_dec(v_unused_3258_);
v___x_3236_ = v_toApplicative_3227_;
v_isShared_3237_ = v_isSharedCheck_3257_;
goto v_resetjp_3235_;
}
else
{
lean_inc(v_toSeqRight_3234_);
lean_inc(v_toSeqLeft_3233_);
lean_inc(v_toSeq_3232_);
lean_inc(v_toFunctor_3231_);
lean_dec(v_toApplicative_3227_);
v___x_3236_ = lean_box(0);
v_isShared_3237_ = v_isSharedCheck_3257_;
goto v_resetjp_3235_;
}
v_resetjp_3235_:
{
lean_object* v___f_3238_; lean_object* v___f_3239_; lean_object* v___f_3240_; lean_object* v___f_3241_; lean_object* v___f_3242_; lean_object* v___x_3243_; lean_object* v___f_3244_; lean_object* v___f_3245_; lean_object* v___f_3246_; lean_object* v___x_3248_; 
v___f_3238_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Probe_toString___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_3238_, 0, v_inst_3203_);
v___f_3239_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__4));
v___f_3240_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__5));
lean_inc_ref(v_toFunctor_3231_);
v___f_3241_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3241_, 0, v_toFunctor_3231_);
v___f_3242_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3242_, 0, v_toFunctor_3231_);
v___x_3243_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3243_, 0, v___f_3241_);
lean_ctor_set(v___x_3243_, 1, v___f_3242_);
v___f_3244_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3244_, 0, v_toSeqRight_3234_);
v___f_3245_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3245_, 0, v_toSeqLeft_3233_);
v___f_3246_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3246_, 0, v_toSeq_3232_);
if (v_isShared_3237_ == 0)
{
lean_ctor_set(v___x_3236_, 4, v___f_3244_);
lean_ctor_set(v___x_3236_, 3, v___f_3245_);
lean_ctor_set(v___x_3236_, 2, v___f_3246_);
lean_ctor_set(v___x_3236_, 1, v___f_3239_);
lean_ctor_set(v___x_3236_, 0, v___x_3243_);
v___x_3248_ = v___x_3236_;
goto v_reusejp_3247_;
}
else
{
lean_object* v_reuseFailAlloc_3256_; 
v_reuseFailAlloc_3256_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3256_, 0, v___x_3243_);
lean_ctor_set(v_reuseFailAlloc_3256_, 1, v___f_3239_);
lean_ctor_set(v_reuseFailAlloc_3256_, 2, v___f_3246_);
lean_ctor_set(v_reuseFailAlloc_3256_, 3, v___f_3245_);
lean_ctor_set(v_reuseFailAlloc_3256_, 4, v___f_3244_);
v___x_3248_ = v_reuseFailAlloc_3256_;
goto v_reusejp_3247_;
}
v_reusejp_3247_:
{
lean_object* v___x_3250_; 
if (v_isShared_3230_ == 0)
{
lean_ctor_set(v___x_3229_, 1, v___f_3240_);
lean_ctor_set(v___x_3229_, 0, v___x_3248_);
v___x_3250_ = v___x_3229_;
goto v_reusejp_3249_;
}
else
{
lean_object* v_reuseFailAlloc_3255_; 
v_reuseFailAlloc_3255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3255_, 0, v___x_3248_);
lean_ctor_set(v_reuseFailAlloc_3255_, 1, v___f_3240_);
v___x_3250_ = v_reuseFailAlloc_3255_;
goto v_reusejp_3249_;
}
v_reusejp_3249_:
{
size_t v_sz_3251_; size_t v___x_3252_; lean_object* v___x_57__overap_3253_; lean_object* v___x_3254_; 
v_sz_3251_ = lean_array_size(v_a_3204_);
v___x_3252_ = ((size_t)0ULL);
v___x_57__overap_3253_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_3250_, v___f_3238_, v_sz_3251_, v___x_3252_, v_a_3204_);
lean_inc(v_a_3208_);
lean_inc_ref(v_a_3207_);
lean_inc(v_a_3206_);
lean_inc_ref(v_a_3205_);
v___x_3254_ = lean_apply_5(v___x_57__overap_3253_, v_a_3205_, v_a_3206_, v_a_3207_, v_a_3208_, lean_box(0));
return v___x_3254_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toString___redArg___boxed(lean_object* v_inst_3261_, lean_object* v_a_3262_, lean_object* v_a_3263_, lean_object* v_a_3264_, lean_object* v_a_3265_, lean_object* v_a_3266_, lean_object* v_a_3267_){
_start:
{
lean_object* v_res_3268_; 
v_res_3268_ = l_Lean_Compiler_LCNF_Probe_toString___redArg(v_inst_3261_, v_a_3262_, v_a_3263_, v_a_3264_, v_a_3265_, v_a_3266_);
lean_dec(v_a_3266_);
lean_dec_ref(v_a_3265_);
lean_dec(v_a_3264_);
lean_dec_ref(v_a_3263_);
return v_res_3268_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toString(lean_object* v_00_u03b1_3269_, lean_object* v_inst_3270_, lean_object* v_a_3271_, lean_object* v_a_3272_, lean_object* v_a_3273_, lean_object* v_a_3274_, lean_object* v_a_3275_){
_start:
{
lean_object* v___x_3277_; lean_object* v_toApplicative_3278_; lean_object* v_toFunctor_3279_; lean_object* v_toSeq_3280_; lean_object* v_toSeqLeft_3281_; lean_object* v_toSeqRight_3282_; lean_object* v___f_3283_; lean_object* v___f_3284_; lean_object* v___f_3285_; lean_object* v___f_3286_; lean_object* v___x_3287_; lean_object* v___f_3288_; lean_object* v___f_3289_; lean_object* v___f_3290_; lean_object* v___x_3291_; lean_object* v___x_3292_; lean_object* v___x_3293_; lean_object* v_toApplicative_3294_; lean_object* v___x_3296_; uint8_t v_isShared_3297_; uint8_t v_isSharedCheck_3326_; 
v___x_3277_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1, &l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1);
v_toApplicative_3278_ = lean_ctor_get(v___x_3277_, 0);
v_toFunctor_3279_ = lean_ctor_get(v_toApplicative_3278_, 0);
v_toSeq_3280_ = lean_ctor_get(v_toApplicative_3278_, 2);
v_toSeqLeft_3281_ = lean_ctor_get(v_toApplicative_3278_, 3);
v_toSeqRight_3282_ = lean_ctor_get(v_toApplicative_3278_, 4);
v___f_3283_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__2));
v___f_3284_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_3279_, 2);
v___f_3285_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3285_, 0, v_toFunctor_3279_);
v___f_3286_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3286_, 0, v_toFunctor_3279_);
v___x_3287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3287_, 0, v___f_3285_);
lean_ctor_set(v___x_3287_, 1, v___f_3286_);
lean_inc(v_toSeqRight_3282_);
v___f_3288_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3288_, 0, v_toSeqRight_3282_);
lean_inc(v_toSeqLeft_3281_);
v___f_3289_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3289_, 0, v_toSeqLeft_3281_);
lean_inc(v_toSeq_3280_);
v___f_3290_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3290_, 0, v_toSeq_3280_);
v___x_3291_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3291_, 0, v___x_3287_);
lean_ctor_set(v___x_3291_, 1, v___f_3283_);
lean_ctor_set(v___x_3291_, 2, v___f_3290_);
lean_ctor_set(v___x_3291_, 3, v___f_3289_);
lean_ctor_set(v___x_3291_, 4, v___f_3288_);
v___x_3292_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3292_, 0, v___x_3291_);
lean_ctor_set(v___x_3292_, 1, v___f_3284_);
v___x_3293_ = l_StateRefT_x27_instMonad___redArg(v___x_3292_);
v_toApplicative_3294_ = lean_ctor_get(v___x_3293_, 0);
v_isSharedCheck_3326_ = !lean_is_exclusive(v___x_3293_);
if (v_isSharedCheck_3326_ == 0)
{
lean_object* v_unused_3327_; 
v_unused_3327_ = lean_ctor_get(v___x_3293_, 1);
lean_dec(v_unused_3327_);
v___x_3296_ = v___x_3293_;
v_isShared_3297_ = v_isSharedCheck_3326_;
goto v_resetjp_3295_;
}
else
{
lean_inc(v_toApplicative_3294_);
lean_dec(v___x_3293_);
v___x_3296_ = lean_box(0);
v_isShared_3297_ = v_isSharedCheck_3326_;
goto v_resetjp_3295_;
}
v_resetjp_3295_:
{
lean_object* v_toFunctor_3298_; lean_object* v_toSeq_3299_; lean_object* v_toSeqLeft_3300_; lean_object* v_toSeqRight_3301_; lean_object* v___x_3303_; uint8_t v_isShared_3304_; uint8_t v_isSharedCheck_3324_; 
v_toFunctor_3298_ = lean_ctor_get(v_toApplicative_3294_, 0);
v_toSeq_3299_ = lean_ctor_get(v_toApplicative_3294_, 2);
v_toSeqLeft_3300_ = lean_ctor_get(v_toApplicative_3294_, 3);
v_toSeqRight_3301_ = lean_ctor_get(v_toApplicative_3294_, 4);
v_isSharedCheck_3324_ = !lean_is_exclusive(v_toApplicative_3294_);
if (v_isSharedCheck_3324_ == 0)
{
lean_object* v_unused_3325_; 
v_unused_3325_ = lean_ctor_get(v_toApplicative_3294_, 1);
lean_dec(v_unused_3325_);
v___x_3303_ = v_toApplicative_3294_;
v_isShared_3304_ = v_isSharedCheck_3324_;
goto v_resetjp_3302_;
}
else
{
lean_inc(v_toSeqRight_3301_);
lean_inc(v_toSeqLeft_3300_);
lean_inc(v_toSeq_3299_);
lean_inc(v_toFunctor_3298_);
lean_dec(v_toApplicative_3294_);
v___x_3303_ = lean_box(0);
v_isShared_3304_ = v_isSharedCheck_3324_;
goto v_resetjp_3302_;
}
v_resetjp_3302_:
{
lean_object* v___f_3305_; lean_object* v___f_3306_; lean_object* v___f_3307_; lean_object* v___f_3308_; lean_object* v___f_3309_; lean_object* v___x_3310_; lean_object* v___f_3311_; lean_object* v___f_3312_; lean_object* v___f_3313_; lean_object* v___x_3315_; 
v___f_3305_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Probe_toString___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_3305_, 0, v_inst_3270_);
v___f_3306_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__4));
v___f_3307_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__5));
lean_inc_ref(v_toFunctor_3298_);
v___f_3308_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3308_, 0, v_toFunctor_3298_);
v___f_3309_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3309_, 0, v_toFunctor_3298_);
v___x_3310_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3310_, 0, v___f_3308_);
lean_ctor_set(v___x_3310_, 1, v___f_3309_);
v___f_3311_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3311_, 0, v_toSeqRight_3301_);
v___f_3312_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3312_, 0, v_toSeqLeft_3300_);
v___f_3313_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3313_, 0, v_toSeq_3299_);
if (v_isShared_3304_ == 0)
{
lean_ctor_set(v___x_3303_, 4, v___f_3311_);
lean_ctor_set(v___x_3303_, 3, v___f_3312_);
lean_ctor_set(v___x_3303_, 2, v___f_3313_);
lean_ctor_set(v___x_3303_, 1, v___f_3306_);
lean_ctor_set(v___x_3303_, 0, v___x_3310_);
v___x_3315_ = v___x_3303_;
goto v_reusejp_3314_;
}
else
{
lean_object* v_reuseFailAlloc_3323_; 
v_reuseFailAlloc_3323_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3323_, 0, v___x_3310_);
lean_ctor_set(v_reuseFailAlloc_3323_, 1, v___f_3306_);
lean_ctor_set(v_reuseFailAlloc_3323_, 2, v___f_3313_);
lean_ctor_set(v_reuseFailAlloc_3323_, 3, v___f_3312_);
lean_ctor_set(v_reuseFailAlloc_3323_, 4, v___f_3311_);
v___x_3315_ = v_reuseFailAlloc_3323_;
goto v_reusejp_3314_;
}
v_reusejp_3314_:
{
lean_object* v___x_3317_; 
if (v_isShared_3297_ == 0)
{
lean_ctor_set(v___x_3296_, 1, v___f_3307_);
lean_ctor_set(v___x_3296_, 0, v___x_3315_);
v___x_3317_ = v___x_3296_;
goto v_reusejp_3316_;
}
else
{
lean_object* v_reuseFailAlloc_3322_; 
v_reuseFailAlloc_3322_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3322_, 0, v___x_3315_);
lean_ctor_set(v_reuseFailAlloc_3322_, 1, v___f_3307_);
v___x_3317_ = v_reuseFailAlloc_3322_;
goto v_reusejp_3316_;
}
v_reusejp_3316_:
{
size_t v_sz_3318_; size_t v___x_3319_; lean_object* v___x_118__overap_3320_; lean_object* v___x_3321_; 
v_sz_3318_ = lean_array_size(v_a_3271_);
v___x_3319_ = ((size_t)0ULL);
v___x_118__overap_3320_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_3317_, v___f_3305_, v_sz_3318_, v___x_3319_, v_a_3271_);
lean_inc(v_a_3275_);
lean_inc_ref(v_a_3274_);
lean_inc(v_a_3273_);
lean_inc_ref(v_a_3272_);
v___x_3321_ = lean_apply_5(v___x_118__overap_3320_, v_a_3272_, v_a_3273_, v_a_3274_, v_a_3275_, lean_box(0));
return v___x_3321_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toString___boxed(lean_object* v_00_u03b1_3328_, lean_object* v_inst_3329_, lean_object* v_a_3330_, lean_object* v_a_3331_, lean_object* v_a_3332_, lean_object* v_a_3333_, lean_object* v_a_3334_, lean_object* v_a_3335_){
_start:
{
lean_object* v_res_3336_; 
v_res_3336_ = l_Lean_Compiler_LCNF_Probe_toString(v_00_u03b1_3328_, v_inst_3329_, v_a_3330_, v_a_3331_, v_a_3332_, v_a_3333_, v_a_3334_);
lean_dec(v_a_3334_);
lean_dec_ref(v_a_3333_);
lean_dec(v_a_3332_);
lean_dec_ref(v_a_3331_);
return v_res_3336_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_count___redArg(lean_object* v_data_3337_){
_start:
{
lean_object* v___x_3339_; lean_object* v___x_3340_; lean_object* v___x_3341_; lean_object* v___x_3342_; lean_object* v___x_3343_; 
v___x_3339_ = lean_array_get_size(v_data_3337_);
v___x_3340_ = lean_unsigned_to_nat(1u);
v___x_3341_ = lean_mk_empty_array_with_capacity(v___x_3340_);
v___x_3342_ = lean_array_push(v___x_3341_, v___x_3339_);
v___x_3343_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3343_, 0, v___x_3342_);
return v___x_3343_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_count___redArg___boxed(lean_object* v_data_3344_, lean_object* v_a_3345_){
_start:
{
lean_object* v_res_3346_; 
v_res_3346_ = l_Lean_Compiler_LCNF_Probe_count___redArg(v_data_3344_);
lean_dec_ref(v_data_3344_);
return v_res_3346_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_count(lean_object* v_00_u03b1_3347_, lean_object* v_data_3348_, lean_object* v_a_3349_, lean_object* v_a_3350_, lean_object* v_a_3351_, lean_object* v_a_3352_){
_start:
{
lean_object* v___x_3354_; lean_object* v___x_3355_; lean_object* v___x_3356_; lean_object* v___x_3357_; lean_object* v___x_3358_; 
v___x_3354_ = lean_array_get_size(v_data_3348_);
v___x_3355_ = lean_unsigned_to_nat(1u);
v___x_3356_ = lean_mk_empty_array_with_capacity(v___x_3355_);
v___x_3357_ = lean_array_push(v___x_3356_, v___x_3354_);
v___x_3358_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3358_, 0, v___x_3357_);
return v___x_3358_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_count___boxed(lean_object* v_00_u03b1_3359_, lean_object* v_data_3360_, lean_object* v_a_3361_, lean_object* v_a_3362_, lean_object* v_a_3363_, lean_object* v_a_3364_, lean_object* v_a_3365_){
_start:
{
lean_object* v_res_3366_; 
v_res_3366_ = l_Lean_Compiler_LCNF_Probe_count(v_00_u03b1_3359_, v_data_3360_, v_a_3361_, v_a_3362_, v_a_3363_, v_a_3364_);
lean_dec(v_a_3364_);
lean_dec_ref(v_a_3363_);
lean_dec(v_a_3362_);
lean_dec_ref(v_a_3361_);
lean_dec_ref(v_data_3360_);
return v_res_3366_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sum___redArg(lean_object* v_data_3368_){
_start:
{
lean_object* v___y_3371_; lean_object* v___x_3376_; lean_object* v___x_3377_; lean_object* v___x_3378_; uint8_t v___x_3379_; 
v___x_3376_ = lean_unsigned_to_nat(0u);
v___x_3377_ = lean_array_get_size(v_data_3368_);
v___x_3378_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__9));
v___x_3379_ = lean_nat_dec_lt(v___x_3376_, v___x_3377_);
if (v___x_3379_ == 0)
{
lean_dec_ref(v_data_3368_);
v___y_3371_ = v___x_3376_;
goto v___jp_3370_;
}
else
{
lean_object* v___f_3380_; size_t v___x_3381_; size_t v___x_3382_; lean_object* v___x_3383_; 
v___f_3380_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_sum___redArg___closed__0));
v___x_3381_ = ((size_t)0ULL);
v___x_3382_ = lean_usize_of_nat(v___x_3377_);
v___x_3383_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_3378_, v___f_3380_, v_data_3368_, v___x_3381_, v___x_3382_, v___x_3376_);
v___y_3371_ = v___x_3383_;
goto v___jp_3370_;
}
v___jp_3370_:
{
lean_object* v___x_3372_; lean_object* v___x_3373_; lean_object* v___x_3374_; lean_object* v___x_3375_; 
v___x_3372_ = lean_unsigned_to_nat(1u);
v___x_3373_ = lean_mk_empty_array_with_capacity(v___x_3372_);
v___x_3374_ = lean_array_push(v___x_3373_, v___y_3371_);
v___x_3375_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3375_, 0, v___x_3374_);
return v___x_3375_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sum___redArg___boxed(lean_object* v_data_3384_, lean_object* v_a_3385_){
_start:
{
lean_object* v_res_3386_; 
v_res_3386_ = l_Lean_Compiler_LCNF_Probe_sum___redArg(v_data_3384_);
return v_res_3386_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sum(lean_object* v_data_3387_, lean_object* v_a_3388_, lean_object* v_a_3389_, lean_object* v_a_3390_, lean_object* v_a_3391_){
_start:
{
lean_object* v___y_3394_; lean_object* v___x_3399_; lean_object* v___x_3400_; lean_object* v___x_3401_; uint8_t v___x_3402_; 
v___x_3399_ = lean_unsigned_to_nat(0u);
v___x_3400_ = lean_array_get_size(v_data_3387_);
v___x_3401_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__9));
v___x_3402_ = lean_nat_dec_lt(v___x_3399_, v___x_3400_);
if (v___x_3402_ == 0)
{
lean_dec_ref(v_data_3387_);
v___y_3394_ = v___x_3399_;
goto v___jp_3393_;
}
else
{
lean_object* v___f_3403_; size_t v___x_3404_; size_t v___x_3405_; lean_object* v___x_3406_; 
v___f_3403_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_sum___redArg___closed__0));
v___x_3404_ = ((size_t)0ULL);
v___x_3405_ = lean_usize_of_nat(v___x_3400_);
v___x_3406_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_3401_, v___f_3403_, v_data_3387_, v___x_3404_, v___x_3405_, v___x_3399_);
v___y_3394_ = v___x_3406_;
goto v___jp_3393_;
}
v___jp_3393_:
{
lean_object* v___x_3395_; lean_object* v___x_3396_; lean_object* v___x_3397_; lean_object* v___x_3398_; 
v___x_3395_ = lean_unsigned_to_nat(1u);
v___x_3396_ = lean_mk_empty_array_with_capacity(v___x_3395_);
v___x_3397_ = lean_array_push(v___x_3396_, v___y_3394_);
v___x_3398_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3398_, 0, v___x_3397_);
return v___x_3398_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sum___boxed(lean_object* v_data_3407_, lean_object* v_a_3408_, lean_object* v_a_3409_, lean_object* v_a_3410_, lean_object* v_a_3411_, lean_object* v_a_3412_){
_start:
{
lean_object* v_res_3413_; 
v_res_3413_ = l_Lean_Compiler_LCNF_Probe_sum(v_data_3407_, v_a_3408_, v_a_3409_, v_a_3410_, v_a_3411_);
lean_dec(v_a_3411_);
lean_dec_ref(v_a_3410_);
lean_dec(v_a_3409_);
lean_dec_ref(v_a_3408_);
return v_res_3413_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_tail___redArg(lean_object* v_n_3414_, lean_object* v_data_3415_){
_start:
{
lean_object* v_lower_3418_; lean_object* v_upper_3419_; lean_object* v___x_3423_; lean_object* v___x_3424_; lean_object* v___x_3425_; uint8_t v___x_3426_; 
v___x_3423_ = lean_array_get_size(v_data_3415_);
v___x_3424_ = lean_nat_sub(v___x_3423_, v_n_3414_);
v___x_3425_ = lean_unsigned_to_nat(0u);
v___x_3426_ = lean_nat_dec_le(v___x_3424_, v___x_3425_);
if (v___x_3426_ == 0)
{
v_lower_3418_ = v___x_3424_;
v_upper_3419_ = v___x_3423_;
goto v___jp_3417_;
}
else
{
lean_dec(v___x_3424_);
v_lower_3418_ = v___x_3425_;
v_upper_3419_ = v___x_3423_;
goto v___jp_3417_;
}
v___jp_3417_:
{
lean_object* v___x_3420_; lean_object* v___x_3421_; lean_object* v___x_3422_; 
v___x_3420_ = l_Array_toSubarray___redArg(v_data_3415_, v_lower_3418_, v_upper_3419_);
v___x_3421_ = l_Subarray_copy___redArg(v___x_3420_);
v___x_3422_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3422_, 0, v___x_3421_);
return v___x_3422_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_tail___redArg___boxed(lean_object* v_n_3427_, lean_object* v_data_3428_, lean_object* v_a_3429_){
_start:
{
lean_object* v_res_3430_; 
v_res_3430_ = l_Lean_Compiler_LCNF_Probe_tail___redArg(v_n_3427_, v_data_3428_);
lean_dec(v_n_3427_);
return v_res_3430_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_tail(lean_object* v_00_u03b1_3431_, lean_object* v_n_3432_, lean_object* v_data_3433_, lean_object* v_a_3434_, lean_object* v_a_3435_, lean_object* v_a_3436_, lean_object* v_a_3437_){
_start:
{
lean_object* v_lower_3440_; lean_object* v_upper_3441_; lean_object* v___x_3445_; lean_object* v___x_3446_; lean_object* v___x_3447_; uint8_t v___x_3448_; 
v___x_3445_ = lean_array_get_size(v_data_3433_);
v___x_3446_ = lean_nat_sub(v___x_3445_, v_n_3432_);
v___x_3447_ = lean_unsigned_to_nat(0u);
v___x_3448_ = lean_nat_dec_le(v___x_3446_, v___x_3447_);
if (v___x_3448_ == 0)
{
v_lower_3440_ = v___x_3446_;
v_upper_3441_ = v___x_3445_;
goto v___jp_3439_;
}
else
{
lean_dec(v___x_3446_);
v_lower_3440_ = v___x_3447_;
v_upper_3441_ = v___x_3445_;
goto v___jp_3439_;
}
v___jp_3439_:
{
lean_object* v___x_3442_; lean_object* v___x_3443_; lean_object* v___x_3444_; 
v___x_3442_ = l_Array_toSubarray___redArg(v_data_3433_, v_lower_3440_, v_upper_3441_);
v___x_3443_ = l_Subarray_copy___redArg(v___x_3442_);
v___x_3444_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3444_, 0, v___x_3443_);
return v___x_3444_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_tail___boxed(lean_object* v_00_u03b1_3449_, lean_object* v_n_3450_, lean_object* v_data_3451_, lean_object* v_a_3452_, lean_object* v_a_3453_, lean_object* v_a_3454_, lean_object* v_a_3455_, lean_object* v_a_3456_){
_start:
{
lean_object* v_res_3457_; 
v_res_3457_ = l_Lean_Compiler_LCNF_Probe_tail(v_00_u03b1_3449_, v_n_3450_, v_data_3451_, v_a_3452_, v_a_3453_, v_a_3454_, v_a_3455_);
lean_dec(v_a_3455_);
lean_dec_ref(v_a_3454_);
lean_dec(v_a_3453_);
lean_dec_ref(v_a_3452_);
lean_dec(v_n_3450_);
return v_res_3457_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_head___redArg(lean_object* v_n_3458_, lean_object* v_data_3459_){
_start:
{
lean_object* v___x_3461_; lean_object* v___x_3462_; lean_object* v___x_3463_; lean_object* v___x_3464_; 
v___x_3461_ = lean_unsigned_to_nat(0u);
v___x_3462_ = l_Array_toSubarray___redArg(v_data_3459_, v___x_3461_, v_n_3458_);
v___x_3463_ = l_Subarray_copy___redArg(v___x_3462_);
v___x_3464_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3464_, 0, v___x_3463_);
return v___x_3464_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_head___redArg___boxed(lean_object* v_n_3465_, lean_object* v_data_3466_, lean_object* v_a_3467_){
_start:
{
lean_object* v_res_3468_; 
v_res_3468_ = l_Lean_Compiler_LCNF_Probe_head___redArg(v_n_3465_, v_data_3466_);
return v_res_3468_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_head(lean_object* v_00_u03b1_3469_, lean_object* v_n_3470_, lean_object* v_data_3471_, lean_object* v_a_3472_, lean_object* v_a_3473_, lean_object* v_a_3474_, lean_object* v_a_3475_){
_start:
{
lean_object* v___x_3477_; lean_object* v___x_3478_; lean_object* v___x_3479_; lean_object* v___x_3480_; 
v___x_3477_ = lean_unsigned_to_nat(0u);
v___x_3478_ = l_Array_toSubarray___redArg(v_data_3471_, v___x_3477_, v_n_3470_);
v___x_3479_ = l_Subarray_copy___redArg(v___x_3478_);
v___x_3480_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3480_, 0, v___x_3479_);
return v___x_3480_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_head___boxed(lean_object* v_00_u03b1_3481_, lean_object* v_n_3482_, lean_object* v_data_3483_, lean_object* v_a_3484_, lean_object* v_a_3485_, lean_object* v_a_3486_, lean_object* v_a_3487_, lean_object* v_a_3488_){
_start:
{
lean_object* v_res_3489_; 
v_res_3489_ = l_Lean_Compiler_LCNF_Probe_head(v_00_u03b1_3481_, v_n_3482_, v_data_3483_, v_a_3484_, v_a_3485_, v_a_3486_, v_a_3487_);
lean_dec(v_a_3487_);
lean_dec_ref(v_a_3486_);
lean_dec(v_a_3485_);
lean_dec_ref(v_a_3484_);
return v_res_3489_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0(lean_object* v_probe_3495_, lean_object* v___x_3496_, lean_object* v_inst_3497_, lean_object* v___x_3498_, lean_object* v___x_3499_, lean_object* v_toMonadRef_3500_, lean_object* v___f_3501_, lean_object* v_decls_3502_, lean_object* v___y_3503_, lean_object* v___y_3504_, lean_object* v___y_3505_, lean_object* v___y_3506_){
_start:
{
lean_object* v___x_3508_; 
lean_inc(v___y_3506_);
lean_inc_ref(v___y_3505_);
lean_inc(v___y_3504_);
lean_inc_ref(v___y_3503_);
lean_inc_ref(v_decls_3502_);
v___x_3508_ = lean_apply_6(v_probe_3495_, v_decls_3502_, v___y_3503_, v___y_3504_, v___y_3505_, v___y_3506_, lean_box(0));
if (lean_ptr_tag(v___x_3508_) == 0)
{
lean_object* v_toCold_3509_; lean_object* v_options_3510_; uint8_t v_hasTrace_3511_; 
v_toCold_3509_ = lean_ctor_get(v___y_3505_, 0);
v_options_3510_ = lean_ctor_get(v_toCold_3509_, 2);
v_hasTrace_3511_ = lean_ctor_get_uint8(v_options_3510_, sizeof(void*)*1);
if (v_hasTrace_3511_ == 0)
{
lean_object* v___x_3513_; uint8_t v_isShared_3514_; uint8_t v_isSharedCheck_3518_; 
lean_dec_ref(v___f_3501_);
lean_dec_ref(v_toMonadRef_3500_);
lean_dec_ref(v___x_3499_);
lean_dec_ref(v___x_3498_);
lean_dec_ref(v_inst_3497_);
lean_dec_ref(v___x_3496_);
v_isSharedCheck_3518_ = !lean_is_exclusive(v___x_3508_);
if (v_isSharedCheck_3518_ == 0)
{
lean_object* v_unused_3519_; 
v_unused_3519_ = lean_ctor_get(v___x_3508_, 0);
lean_dec(v_unused_3519_);
v___x_3513_ = v___x_3508_;
v_isShared_3514_ = v_isSharedCheck_3518_;
goto v_resetjp_3512_;
}
else
{
lean_dec(v___x_3508_);
v___x_3513_ = lean_box(0);
v_isShared_3514_ = v_isSharedCheck_3518_;
goto v_resetjp_3512_;
}
v_resetjp_3512_:
{
lean_object* v___x_3516_; 
if (v_isShared_3514_ == 0)
{
lean_ctor_set(v___x_3513_, 0, v_decls_3502_);
v___x_3516_ = v___x_3513_;
goto v_reusejp_3515_;
}
else
{
lean_object* v_reuseFailAlloc_3517_; 
v_reuseFailAlloc_3517_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3517_, 0, v_decls_3502_);
v___x_3516_ = v_reuseFailAlloc_3517_;
goto v_reusejp_3515_;
}
v_reusejp_3515_:
{
return v___x_3516_;
}
}
}
else
{
lean_object* v_a_3520_; lean_object* v___x_3522_; uint8_t v_isShared_3523_; uint8_t v_isSharedCheck_3557_; 
v_a_3520_ = lean_ctor_get(v___x_3508_, 0);
v_isSharedCheck_3557_ = !lean_is_exclusive(v___x_3508_);
if (v_isSharedCheck_3557_ == 0)
{
v___x_3522_ = v___x_3508_;
v_isShared_3523_ = v_isSharedCheck_3557_;
goto v_resetjp_3521_;
}
else
{
lean_inc(v_a_3520_);
lean_dec(v___x_3508_);
v___x_3522_ = lean_box(0);
v_isShared_3523_ = v_isSharedCheck_3557_;
goto v_resetjp_3521_;
}
v_resetjp_3521_:
{
lean_object* v_inheritedTraceOptions_3524_; lean_object* v___x_3525_; lean_object* v___x_3526_; lean_object* v___x_3527_; lean_object* v___x_3528_; uint8_t v___x_3529_; 
v_inheritedTraceOptions_3524_ = lean_ctor_get(v_toCold_3509_, 11);
v___x_3525_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__0));
v___x_3526_ = l_Lean_Name_mkStr2(v___x_3525_, v___x_3496_);
v___x_3527_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__2));
lean_inc(v___x_3526_);
v___x_3528_ = l_Lean_Name_append(v___x_3527_, v___x_3526_);
v___x_3529_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3524_, v_options_3510_, v___x_3528_);
lean_dec(v___x_3528_);
if (v___x_3529_ == 0)
{
lean_object* v___x_3531_; 
lean_dec(v___x_3526_);
lean_dec(v_a_3520_);
lean_dec_ref(v___f_3501_);
lean_dec_ref(v_toMonadRef_3500_);
lean_dec_ref(v___x_3499_);
lean_dec_ref(v___x_3498_);
lean_dec_ref(v_inst_3497_);
if (v_isShared_3523_ == 0)
{
lean_ctor_set(v___x_3522_, 0, v_decls_3502_);
v___x_3531_ = v___x_3522_;
goto v_reusejp_3530_;
}
else
{
lean_object* v_reuseFailAlloc_3532_; 
v_reuseFailAlloc_3532_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3532_, 0, v_decls_3502_);
v___x_3531_ = v_reuseFailAlloc_3532_;
goto v_reusejp_3530_;
}
v_reusejp_3530_:
{
return v___x_3531_;
}
}
else
{
lean_object* v___x_3533_; lean_object* v___x_3534_; lean_object* v___x_3535_; lean_object* v___x_3536_; lean_object* v___x_3537_; lean_object* v___x_3538_; lean_object* v___x_785__overap_3539_; lean_object* v___x_3540_; 
lean_del_object(v___x_3522_);
v___x_3533_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__3));
v___x_3534_ = lean_array_to_list(v_a_3520_);
v___x_3535_ = l_List_toString___redArg(v_inst_3497_, v___x_3534_);
v___x_3536_ = lean_string_append(v___x_3533_, v___x_3535_);
lean_dec_ref(v___x_3535_);
v___x_3537_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3537_, 0, v___x_3536_);
v___x_3538_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3538_, 0, v___x_3537_);
v___x_785__overap_3539_ = l_Lean_addTrace___redArg(v___x_3498_, v___x_3499_, v_toMonadRef_3500_, v___f_3501_, v___x_3526_, v___x_3538_);
lean_inc(v___y_3506_);
lean_inc_ref(v___y_3505_);
lean_inc(v___y_3504_);
lean_inc_ref(v___y_3503_);
v___x_3540_ = lean_apply_5(v___x_785__overap_3539_, v___y_3503_, v___y_3504_, v___y_3505_, v___y_3506_, lean_box(0));
if (lean_obj_tag(v___x_3540_) == 0)
{
lean_object* v___x_3542_; uint8_t v_isShared_3543_; uint8_t v_isSharedCheck_3547_; 
v_isSharedCheck_3547_ = !lean_is_exclusive(v___x_3540_);
if (v_isSharedCheck_3547_ == 0)
{
lean_object* v_unused_3548_; 
v_unused_3548_ = lean_ctor_get(v___x_3540_, 0);
lean_dec(v_unused_3548_);
v___x_3542_ = v___x_3540_;
v_isShared_3543_ = v_isSharedCheck_3547_;
goto v_resetjp_3541_;
}
else
{
lean_dec(v___x_3540_);
v___x_3542_ = lean_box(0);
v_isShared_3543_ = v_isSharedCheck_3547_;
goto v_resetjp_3541_;
}
v_resetjp_3541_:
{
lean_object* v___x_3545_; 
if (v_isShared_3543_ == 0)
{
lean_ctor_set(v___x_3542_, 0, v_decls_3502_);
v___x_3545_ = v___x_3542_;
goto v_reusejp_3544_;
}
else
{
lean_object* v_reuseFailAlloc_3546_; 
v_reuseFailAlloc_3546_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3546_, 0, v_decls_3502_);
v___x_3545_ = v_reuseFailAlloc_3546_;
goto v_reusejp_3544_;
}
v_reusejp_3544_:
{
return v___x_3545_;
}
}
}
else
{
lean_object* v_a_3549_; lean_object* v___x_3551_; uint8_t v_isShared_3552_; uint8_t v_isSharedCheck_3556_; 
lean_dec_ref(v_decls_3502_);
v_a_3549_ = lean_ctor_get(v___x_3540_, 0);
v_isSharedCheck_3556_ = !lean_is_exclusive(v___x_3540_);
if (v_isSharedCheck_3556_ == 0)
{
v___x_3551_ = v___x_3540_;
v_isShared_3552_ = v_isSharedCheck_3556_;
goto v_resetjp_3550_;
}
else
{
lean_inc(v_a_3549_);
lean_dec(v___x_3540_);
v___x_3551_ = lean_box(0);
v_isShared_3552_ = v_isSharedCheck_3556_;
goto v_resetjp_3550_;
}
v_resetjp_3550_:
{
lean_object* v___x_3554_; 
if (v_isShared_3552_ == 0)
{
v___x_3554_ = v___x_3551_;
goto v_reusejp_3553_;
}
else
{
lean_object* v_reuseFailAlloc_3555_; 
v_reuseFailAlloc_3555_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3555_, 0, v_a_3549_);
v___x_3554_ = v_reuseFailAlloc_3555_;
goto v_reusejp_3553_;
}
v_reusejp_3553_:
{
return v___x_3554_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3558_; lean_object* v___x_3560_; uint8_t v_isShared_3561_; uint8_t v_isSharedCheck_3565_; 
lean_dec_ref(v_decls_3502_);
lean_dec_ref(v___f_3501_);
lean_dec_ref(v_toMonadRef_3500_);
lean_dec_ref(v___x_3499_);
lean_dec_ref(v___x_3498_);
lean_dec_ref(v_inst_3497_);
lean_dec_ref(v___x_3496_);
v_a_3558_ = lean_ctor_get(v___x_3508_, 0);
v_isSharedCheck_3565_ = !lean_is_exclusive(v___x_3508_);
if (v_isSharedCheck_3565_ == 0)
{
v___x_3560_ = v___x_3508_;
v_isShared_3561_ = v_isSharedCheck_3565_;
goto v_resetjp_3559_;
}
else
{
lean_inc(v_a_3558_);
lean_dec(v___x_3508_);
v___x_3560_ = lean_box(0);
v_isShared_3561_ = v_isSharedCheck_3565_;
goto v_resetjp_3559_;
}
v_resetjp_3559_:
{
lean_object* v___x_3563_; 
if (v_isShared_3561_ == 0)
{
v___x_3563_ = v___x_3560_;
goto v_reusejp_3562_;
}
else
{
lean_object* v_reuseFailAlloc_3564_; 
v_reuseFailAlloc_3564_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3564_, 0, v_a_3558_);
v___x_3563_ = v_reuseFailAlloc_3564_;
goto v_reusejp_3562_;
}
v_reusejp_3562_:
{
return v___x_3563_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___boxed(lean_object* v_probe_3566_, lean_object* v___x_3567_, lean_object* v_inst_3568_, lean_object* v___x_3569_, lean_object* v___x_3570_, lean_object* v_toMonadRef_3571_, lean_object* v___f_3572_, lean_object* v_decls_3573_, lean_object* v___y_3574_, lean_object* v___y_3575_, lean_object* v___y_3576_, lean_object* v___y_3577_, lean_object* v___y_3578_){
_start:
{
lean_object* v_res_3579_; 
v_res_3579_ = l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0(v_probe_3566_, v___x_3567_, v_inst_3568_, v___x_3569_, v___x_3570_, v_toMonadRef_3571_, v___f_3572_, v_decls_3573_, v___y_3574_, v___y_3575_, v___y_3576_, v___y_3577_);
lean_dec(v___y_3577_);
lean_dec_ref(v___y_3576_);
lean_dec(v___y_3575_);
lean_dec_ref(v___y_3574_);
return v_res_3579_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__2(void){
_start:
{
lean_object* v___x_3582_; lean_object* v___x_3583_; lean_object* v___x_3584_; 
v___x_3582_ = l_Lean_Core_instMonadTraceCoreM;
v___x_3583_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__1));
v___x_3584_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___x_3583_, v___x_3582_);
return v___x_3584_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__3(void){
_start:
{
lean_object* v___x_3585_; lean_object* v___f_3586_; lean_object* v___x_3587_; 
v___x_3585_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__2, &l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__2_once, _init_l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__2);
v___f_3586_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__0));
v___x_3587_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___f_3586_, v___x_3585_);
return v___x_3587_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__6(void){
_start:
{
lean_object* v___x_3590_; lean_object* v___x_3591_; lean_object* v___x_3592_; lean_object* v___x_3593_; 
v___x_3590_ = l_Lean_Core_instMonadQuotationCoreM;
v___x_3591_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__1));
v___x_3592_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__5));
v___x_3593_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_3592_, v___x_3591_, v___x_3590_);
return v___x_3593_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__7(void){
_start:
{
lean_object* v___x_3594_; lean_object* v___f_3595_; lean_object* v___f_3596_; lean_object* v___x_3597_; 
v___x_3594_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__6, &l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__6_once, _init_l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__6);
v___f_3595_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__0));
v___f_3596_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__4));
v___x_3597_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_3596_, v___f_3595_, v___x_3594_);
return v___x_3597_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg(lean_object* v_inst_3602_, uint8_t v_phase_3603_, lean_object* v_probe_3604_){
_start:
{
lean_object* v___x_3605_; lean_object* v_toApplicative_3606_; lean_object* v_toFunctor_3607_; lean_object* v_toSeq_3608_; lean_object* v_toSeqLeft_3609_; lean_object* v_toSeqRight_3610_; lean_object* v___f_3611_; lean_object* v___f_3612_; lean_object* v___f_3613_; lean_object* v___f_3614_; lean_object* v___x_3615_; lean_object* v___f_3616_; lean_object* v___f_3617_; lean_object* v___f_3618_; lean_object* v___x_3619_; lean_object* v___x_3620_; lean_object* v___x_3621_; lean_object* v_toApplicative_3622_; lean_object* v___x_3624_; uint8_t v_isShared_3625_; uint8_t v_isSharedCheck_3659_; 
v___x_3605_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1, &l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1);
v_toApplicative_3606_ = lean_ctor_get(v___x_3605_, 0);
v_toFunctor_3607_ = lean_ctor_get(v_toApplicative_3606_, 0);
v_toSeq_3608_ = lean_ctor_get(v_toApplicative_3606_, 2);
v_toSeqLeft_3609_ = lean_ctor_get(v_toApplicative_3606_, 3);
v_toSeqRight_3610_ = lean_ctor_get(v_toApplicative_3606_, 4);
v___f_3611_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__2));
v___f_3612_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_3607_, 2);
v___f_3613_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3613_, 0, v_toFunctor_3607_);
v___f_3614_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3614_, 0, v_toFunctor_3607_);
v___x_3615_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3615_, 0, v___f_3613_);
lean_ctor_set(v___x_3615_, 1, v___f_3614_);
lean_inc(v_toSeqRight_3610_);
v___f_3616_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3616_, 0, v_toSeqRight_3610_);
lean_inc(v_toSeqLeft_3609_);
v___f_3617_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3617_, 0, v_toSeqLeft_3609_);
lean_inc(v_toSeq_3608_);
v___f_3618_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3618_, 0, v_toSeq_3608_);
v___x_3619_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3619_, 0, v___x_3615_);
lean_ctor_set(v___x_3619_, 1, v___f_3611_);
lean_ctor_set(v___x_3619_, 2, v___f_3618_);
lean_ctor_set(v___x_3619_, 3, v___f_3617_);
lean_ctor_set(v___x_3619_, 4, v___f_3616_);
v___x_3620_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3620_, 0, v___x_3619_);
lean_ctor_set(v___x_3620_, 1, v___f_3612_);
v___x_3621_ = l_StateRefT_x27_instMonad___redArg(v___x_3620_);
v_toApplicative_3622_ = lean_ctor_get(v___x_3621_, 0);
v_isSharedCheck_3659_ = !lean_is_exclusive(v___x_3621_);
if (v_isSharedCheck_3659_ == 0)
{
lean_object* v_unused_3660_; 
v_unused_3660_ = lean_ctor_get(v___x_3621_, 1);
lean_dec(v_unused_3660_);
v___x_3624_ = v___x_3621_;
v_isShared_3625_ = v_isSharedCheck_3659_;
goto v_resetjp_3623_;
}
else
{
lean_inc(v_toApplicative_3622_);
lean_dec(v___x_3621_);
v___x_3624_ = lean_box(0);
v_isShared_3625_ = v_isSharedCheck_3659_;
goto v_resetjp_3623_;
}
v_resetjp_3623_:
{
lean_object* v_toFunctor_3626_; lean_object* v_toSeq_3627_; lean_object* v_toSeqLeft_3628_; lean_object* v_toSeqRight_3629_; lean_object* v___x_3631_; uint8_t v_isShared_3632_; uint8_t v_isSharedCheck_3657_; 
v_toFunctor_3626_ = lean_ctor_get(v_toApplicative_3622_, 0);
v_toSeq_3627_ = lean_ctor_get(v_toApplicative_3622_, 2);
v_toSeqLeft_3628_ = lean_ctor_get(v_toApplicative_3622_, 3);
v_toSeqRight_3629_ = lean_ctor_get(v_toApplicative_3622_, 4);
v_isSharedCheck_3657_ = !lean_is_exclusive(v_toApplicative_3622_);
if (v_isSharedCheck_3657_ == 0)
{
lean_object* v_unused_3658_; 
v_unused_3658_ = lean_ctor_get(v_toApplicative_3622_, 1);
lean_dec(v_unused_3658_);
v___x_3631_ = v_toApplicative_3622_;
v_isShared_3632_ = v_isSharedCheck_3657_;
goto v_resetjp_3630_;
}
else
{
lean_inc(v_toSeqRight_3629_);
lean_inc(v_toSeqLeft_3628_);
lean_inc(v_toSeq_3627_);
lean_inc(v_toFunctor_3626_);
lean_dec(v_toApplicative_3622_);
v___x_3631_ = lean_box(0);
v_isShared_3632_ = v_isSharedCheck_3657_;
goto v_resetjp_3630_;
}
v_resetjp_3630_:
{
lean_object* v___f_3633_; lean_object* v___f_3634_; lean_object* v___f_3635_; lean_object* v___f_3636_; lean_object* v___x_3637_; lean_object* v___f_3638_; lean_object* v___f_3639_; lean_object* v___f_3640_; lean_object* v___x_3642_; 
v___f_3633_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__4));
v___f_3634_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__5));
lean_inc_ref(v_toFunctor_3626_);
v___f_3635_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3635_, 0, v_toFunctor_3626_);
v___f_3636_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3636_, 0, v_toFunctor_3626_);
v___x_3637_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3637_, 0, v___f_3635_);
lean_ctor_set(v___x_3637_, 1, v___f_3636_);
v___f_3638_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3638_, 0, v_toSeqRight_3629_);
v___f_3639_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3639_, 0, v_toSeqLeft_3628_);
v___f_3640_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3640_, 0, v_toSeq_3627_);
if (v_isShared_3632_ == 0)
{
lean_ctor_set(v___x_3631_, 4, v___f_3638_);
lean_ctor_set(v___x_3631_, 3, v___f_3639_);
lean_ctor_set(v___x_3631_, 2, v___f_3640_);
lean_ctor_set(v___x_3631_, 1, v___f_3633_);
lean_ctor_set(v___x_3631_, 0, v___x_3637_);
v___x_3642_ = v___x_3631_;
goto v_reusejp_3641_;
}
else
{
lean_object* v_reuseFailAlloc_3656_; 
v_reuseFailAlloc_3656_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3656_, 0, v___x_3637_);
lean_ctor_set(v_reuseFailAlloc_3656_, 1, v___f_3633_);
lean_ctor_set(v_reuseFailAlloc_3656_, 2, v___f_3640_);
lean_ctor_set(v_reuseFailAlloc_3656_, 3, v___f_3639_);
lean_ctor_set(v_reuseFailAlloc_3656_, 4, v___f_3638_);
v___x_3642_ = v_reuseFailAlloc_3656_;
goto v_reusejp_3641_;
}
v_reusejp_3641_:
{
lean_object* v___x_3644_; 
if (v_isShared_3625_ == 0)
{
lean_ctor_set(v___x_3624_, 1, v___f_3634_);
lean_ctor_set(v___x_3624_, 0, v___x_3642_);
v___x_3644_ = v___x_3624_;
goto v_reusejp_3643_;
}
else
{
lean_object* v_reuseFailAlloc_3655_; 
v_reuseFailAlloc_3655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3655_, 0, v___x_3642_);
lean_ctor_set(v_reuseFailAlloc_3655_, 1, v___f_3634_);
v___x_3644_ = v_reuseFailAlloc_3655_;
goto v_reusejp_3643_;
}
v_reusejp_3643_:
{
lean_object* v___x_3645_; lean_object* v___x_3646_; lean_object* v_toMonadRef_3647_; lean_object* v___f_3648_; lean_object* v___x_3649_; uint8_t v___x_3650_; lean_object* v___x_3651_; lean_object* v___f_3652_; lean_object* v___x_3653_; lean_object* v___x_3654_; 
v___x_3645_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__3, &l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__3_once, _init_l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__3);
v___x_3646_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__7, &l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__7_once, _init_l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__7);
v_toMonadRef_3647_ = lean_ctor_get(v___x_3646_, 0);
v___f_3648_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__8));
v___x_3649_ = lean_unsigned_to_nat(0u);
v___x_3650_ = 0;
v___x_3651_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__9));
lean_inc_ref(v_toMonadRef_3647_);
v___f_3652_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___boxed), 13, 7);
lean_closure_set(v___f_3652_, 0, v_probe_3604_);
lean_closure_set(v___f_3652_, 1, v___x_3651_);
lean_closure_set(v___f_3652_, 2, v_inst_3602_);
lean_closure_set(v___f_3652_, 3, v___x_3644_);
lean_closure_set(v___f_3652_, 4, v___x_3645_);
lean_closure_set(v___f_3652_, 5, v_toMonadRef_3647_);
lean_closure_set(v___f_3652_, 6, v___f_3648_);
v___x_3653_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__10));
v___x_3654_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_3654_, 0, v___x_3649_);
lean_ctor_set(v___x_3654_, 1, v___x_3653_);
lean_ctor_set(v___x_3654_, 2, v___f_3652_);
lean_ctor_set_uint8(v___x_3654_, sizeof(void*)*3, v_phase_3603_);
lean_ctor_set_uint8(v___x_3654_, sizeof(void*)*3 + 1, v_phase_3603_);
lean_ctor_set_uint8(v___x_3654_, sizeof(void*)*3 + 2, v___x_3650_);
return v___x_3654_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___boxed(lean_object* v_inst_3661_, lean_object* v_phase_3662_, lean_object* v_probe_3663_){
_start:
{
uint8_t v_phase_boxed_3664_; lean_object* v_res_3665_; 
v_phase_boxed_3664_ = lean_unbox(v_phase_3662_);
v_res_3665_ = l_Lean_Compiler_LCNF_Probe_toPass___redArg(v_inst_3661_, v_phase_boxed_3664_, v_probe_3663_);
return v_res_3665_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toPass(lean_object* v_00_u03b2_3666_, lean_object* v_inst_3667_, uint8_t v_phase_3668_, lean_object* v_probe_3669_){
_start:
{
lean_object* v___x_3670_; 
v___x_3670_ = l_Lean_Compiler_LCNF_Probe_toPass___redArg(v_inst_3667_, v_phase_3668_, v_probe_3669_);
return v___x_3670_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toPass___boxed(lean_object* v_00_u03b2_3671_, lean_object* v_inst_3672_, lean_object* v_phase_3673_, lean_object* v_probe_3674_){
_start:
{
uint8_t v_phase_boxed_3675_; lean_object* v_res_3676_; 
v_phase_boxed_3675_ = lean_unbox(v_phase_3673_);
v_res_3676_ = l_Lean_Compiler_LCNF_Probe_toPass(v_00_u03b2_3671_, v_inst_3672_, v_phase_boxed_3675_, v_probe_3674_);
return v_res_3676_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__24_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3735_; lean_object* v___x_3736_; lean_object* v___x_3737_; 
v___x_3735_ = lean_unsigned_to_nat(4008565020u);
v___x_3736_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__23_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_));
v___x_3737_ = l_Lean_Name_num___override(v___x_3736_, v___x_3735_);
return v___x_3737_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__26_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3739_; lean_object* v___x_3740_; lean_object* v___x_3741_; 
v___x_3739_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__25_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_));
v___x_3740_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__24_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__24_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__24_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_);
v___x_3741_ = l_Lean_Name_str___override(v___x_3740_, v___x_3739_);
return v___x_3741_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__28_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3743_; lean_object* v___x_3744_; lean_object* v___x_3745_; 
v___x_3743_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__27_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_));
v___x_3744_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__26_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__26_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__26_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_);
v___x_3745_ = l_Lean_Name_str___override(v___x_3744_, v___x_3743_);
return v___x_3745_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__29_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3746_; lean_object* v___x_3747_; lean_object* v___x_3748_; 
v___x_3746_ = lean_unsigned_to_nat(2u);
v___x_3747_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__28_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__28_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__28_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_);
v___x_3748_ = l_Lean_Name_num___override(v___x_3747_, v___x_3746_);
return v___x_3748_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3750_; uint8_t v___x_3751_; lean_object* v___x_3752_; lean_object* v___x_3753_; 
v___x_3750_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__0_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_));
v___x_3751_ = 1;
v___x_3752_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__29_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__29_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__29_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_);
v___x_3753_ = l_Lean_registerTraceClass(v___x_3750_, v___x_3751_, v___x_3752_);
return v___x_3753_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2____boxed(lean_object* v_a_3754_){
_start:
{
lean_object* v_res_3755_; 
v_res_3755_ = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_();
return v_res_3755_;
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
