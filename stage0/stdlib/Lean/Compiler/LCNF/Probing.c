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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_map___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_map___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_map___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_filter___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filter___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Compiler_LCNF_Probe_filter___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_Probe_filter___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_filter___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_filter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_filter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_Probe_sorted___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sorted___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_sorted___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sorted___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_sorted(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_sortedBySize(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_countUnique___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUnique___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUnique___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUnique___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_Probe_countUnique___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_Probe_countUnique___redArg___lam__1, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Probe_countUnique___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_countUnique___redArg___closed__0_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Probe_countUnique___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_Probe_countUnique___redArg___lam__2, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__9_value),((lean_object*)&l_Lean_Compiler_LCNF_Probe_countUnique___redArg___closed__0_value)} };
static const lean_object* l_Lean_Compiler_LCNF_Probe_countUnique___redArg___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_countUnique___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_countUnique___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUnique___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_countUnique(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUnique___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_countUniqueSorted(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUniqueSorted___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go_spec__0(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__1(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Compiler_LCNF_Probe_getLetValues___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_Probe_getLetValues___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_getLetValues___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_getLetValues(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_getLetValues___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go_spec__0(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__1(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Compiler_LCNF_Probe_getJps___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_Probe_getJps___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_getJps___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_getJps(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_getJps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__1(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_filterByLet(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFun_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFun_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_filterByFun(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByFun___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJp_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJp_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_filterByJp(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByJp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFunDecl_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFunDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_filterByFunDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByFunDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByCases_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByCases_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_filterByCases(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByCases___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJmp_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJmp_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_filterByJmp(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByJmp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByReturn_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByReturn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_filterByReturn(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByReturn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByUnreach_spec__0(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByUnreach_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_filterByUnreach(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByUnreach___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_declNames___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_declNames___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_Probe_declNames___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_Probe_declNames___redArg___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Probe_declNames___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_declNames___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_declNames___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_declNames___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_declNames(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_declNames___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_toString___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toString___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_toString___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toString___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_toString(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toString___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_count___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_count___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_count(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_count___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_Probe_sum___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Nat_add___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Probe_sum___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_sum___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_sum___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sum___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_sum(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sum___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_tail___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_tail___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_tail(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_tail___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_head___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_head___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_head(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_head___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Compiler"};
static const lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__0_value;
static const lean_string_object l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__2_value;
static const lean_string_object l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "#"};
static const lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_();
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
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_map___redArg(lean_object* v_f_8_, lean_object* v_data_9_, lean_object* v_a_10_, lean_object* v_a_11_, lean_object* v_a_12_, lean_object* v_a_13_){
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
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_58_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_58_);
lean_dec_ref(v___x_58_);
return _res;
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
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_map___redArg(v_f_65_, v_data_66_, v_a_67_, v_a_68_, v_a_69_, v_a_70_);
v_res_72_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_72_, 0, _res.v0);
}
lean_dec(v_a_70_);
lean_dec_ref(v_a_69_);
lean_dec(v_a_68_);
lean_dec_ref(v_a_67_);
return v_res_72_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_map(lean_object* v_00_u03b1_73_, lean_object* v_00_u03b2_74_, lean_object* v_f_75_, lean_object* v_data_76_, lean_object* v_a_77_, lean_object* v_a_78_, lean_object* v_a_79_, lean_object* v_a_80_){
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
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_125_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_125_);
lean_dec_ref(v___x_125_);
return _res;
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
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_map(v_00_u03b1_132_, v_00_u03b2_133_, v_f_134_, v_data_135_, v_a_136_, v_a_137_, v_a_138_, v_a_139_);
v_res_141_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_141_, 0, _res.v0);
}
lean_dec(v_a_139_);
lean_dec_ref(v_a_138_);
lean_dec(v_a_137_);
lean_dec_ref(v_a_136_);
return v_res_141_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_filter___redArg___lam__0(lean_object* v_f_142_, lean_object* v_acc_143_, lean_object* v_a_144_, lean_object* v___y_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_){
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
lean_object* v_a_151_; uint8_t v___x_152_; 
v_a_151_ = lean_ctor_get(v___x_150_, 0);
lean_inc(v_a_151_);
lean_dec_ref_known(v___x_150_, 1);
v___x_152_ = lean_unbox(v_a_151_);
lean_dec(v_a_151_);
if (v___x_152_ == 0)
{
uint8_t v_tag_153_; 
lean_dec(v_a_144_);
v_tag_153_ = 0;
struct lean_results_1 _res = {v_acc_143_, v_tag_153_};
return _res;
}
else
{
lean_object* v___x_154_; uint8_t v_tag_155_; 
v___x_154_ = lean_array_push(v_acc_143_, v_a_144_);
v_tag_155_ = 0;
struct lean_results_1 _res = {v___x_154_, v_tag_155_};
return _res;
}
}
else
{
lean_object* v_a_156_; uint8_t v_tag_157_; 
lean_dec(v_a_144_);
lean_dec_ref(v_acc_143_);
v_a_156_ = lean_ctor_get(v___x_150_, 0);
lean_inc(v_a_156_);
lean_dec_ref_known(v___x_150_, 1);
v_tag_157_ = 1;
struct lean_results_1 _res = {v_a_156_, v_tag_157_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filter___redArg___lam__0___boxed(lean_object* v_f_158_, lean_object* v_acc_159_, lean_object* v_a_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_){
_start:
{
lean_object* v_res_166_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_filter___redArg___lam__0(v_f_158_, v_acc_159_, v_a_160_, v___y_161_, v___y_162_, v___y_163_, v___y_164_);
v_res_166_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_166_, 0, _res.v0);
}
lean_dec(v___y_164_);
lean_dec_ref(v___y_163_);
lean_dec(v___y_162_);
lean_dec_ref(v___y_161_);
return v_res_166_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_filter___redArg(lean_object* v_f_169_, lean_object* v_data_170_, lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_){
_start:
{
lean_object* v___x_176_; lean_object* v_toApplicative_177_; lean_object* v_toFunctor_178_; lean_object* v_toSeq_179_; lean_object* v_toSeqLeft_180_; lean_object* v_toSeqRight_181_; lean_object* v___f_182_; lean_object* v___f_183_; lean_object* v___f_184_; lean_object* v___f_185_; lean_object* v___x_186_; lean_object* v___f_187_; lean_object* v___f_188_; lean_object* v___f_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v_toApplicative_193_; lean_object* v___x_195_; uint8_t v_isShared_196_; uint8_t v_isSharedCheck_230_; 
v___x_176_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1, &l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1);
v_toApplicative_177_ = lean_ctor_get(v___x_176_, 0);
v_toFunctor_178_ = lean_ctor_get(v_toApplicative_177_, 0);
v_toSeq_179_ = lean_ctor_get(v_toApplicative_177_, 2);
v_toSeqLeft_180_ = lean_ctor_get(v_toApplicative_177_, 3);
v_toSeqRight_181_ = lean_ctor_get(v_toApplicative_177_, 4);
v___f_182_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__2));
v___f_183_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_178_, 2);
v___f_184_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_184_, 0, v_toFunctor_178_);
v___f_185_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_185_, 0, v_toFunctor_178_);
v___x_186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_186_, 0, v___f_184_);
lean_ctor_set(v___x_186_, 1, v___f_185_);
lean_inc(v_toSeqRight_181_);
v___f_187_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_187_, 0, v_toSeqRight_181_);
lean_inc(v_toSeqLeft_180_);
v___f_188_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_188_, 0, v_toSeqLeft_180_);
lean_inc(v_toSeq_179_);
v___f_189_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_189_, 0, v_toSeq_179_);
v___x_190_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_190_, 0, v___x_186_);
lean_ctor_set(v___x_190_, 1, v___f_182_);
lean_ctor_set(v___x_190_, 2, v___f_189_);
lean_ctor_set(v___x_190_, 3, v___f_188_);
lean_ctor_set(v___x_190_, 4, v___f_187_);
v___x_191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_191_, 0, v___x_190_);
lean_ctor_set(v___x_191_, 1, v___f_183_);
v___x_192_ = l_StateRefT_x27_instMonad___redArg(v___x_191_);
v_toApplicative_193_ = lean_ctor_get(v___x_192_, 0);
v_isSharedCheck_230_ = !lean_is_exclusive(v___x_192_);
if (v_isSharedCheck_230_ == 0)
{
lean_object* v_unused_231_; 
v_unused_231_ = lean_ctor_get(v___x_192_, 1);
lean_dec(v_unused_231_);
v___x_195_ = v___x_192_;
v_isShared_196_ = v_isSharedCheck_230_;
goto v_resetjp_194_;
}
else
{
lean_inc(v_toApplicative_193_);
lean_dec(v___x_192_);
v___x_195_ = lean_box(0);
v_isShared_196_ = v_isSharedCheck_230_;
goto v_resetjp_194_;
}
v_resetjp_194_:
{
lean_object* v_toFunctor_197_; lean_object* v_toSeq_198_; lean_object* v_toSeqLeft_199_; lean_object* v_toSeqRight_200_; lean_object* v___x_202_; uint8_t v_isShared_203_; uint8_t v_isSharedCheck_228_; 
v_toFunctor_197_ = lean_ctor_get(v_toApplicative_193_, 0);
v_toSeq_198_ = lean_ctor_get(v_toApplicative_193_, 2);
v_toSeqLeft_199_ = lean_ctor_get(v_toApplicative_193_, 3);
v_toSeqRight_200_ = lean_ctor_get(v_toApplicative_193_, 4);
v_isSharedCheck_228_ = !lean_is_exclusive(v_toApplicative_193_);
if (v_isSharedCheck_228_ == 0)
{
lean_object* v_unused_229_; 
v_unused_229_ = lean_ctor_get(v_toApplicative_193_, 1);
lean_dec(v_unused_229_);
v___x_202_ = v_toApplicative_193_;
v_isShared_203_ = v_isSharedCheck_228_;
goto v_resetjp_201_;
}
else
{
lean_inc(v_toSeqRight_200_);
lean_inc(v_toSeqLeft_199_);
lean_inc(v_toSeq_198_);
lean_inc(v_toFunctor_197_);
lean_dec(v_toApplicative_193_);
v___x_202_ = lean_box(0);
v_isShared_203_ = v_isSharedCheck_228_;
goto v_resetjp_201_;
}
v_resetjp_201_:
{
lean_object* v___f_204_; lean_object* v___f_205_; lean_object* v___f_206_; lean_object* v___f_207_; lean_object* v___x_208_; lean_object* v___f_209_; lean_object* v___f_210_; lean_object* v___f_211_; lean_object* v___x_213_; 
v___f_204_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__4));
v___f_205_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__5));
lean_inc_ref(v_toFunctor_197_);
v___f_206_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_206_, 0, v_toFunctor_197_);
v___f_207_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_207_, 0, v_toFunctor_197_);
v___x_208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_208_, 0, v___f_206_);
lean_ctor_set(v___x_208_, 1, v___f_207_);
v___f_209_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_209_, 0, v_toSeqRight_200_);
v___f_210_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_210_, 0, v_toSeqLeft_199_);
v___f_211_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_211_, 0, v_toSeq_198_);
if (v_isShared_203_ == 0)
{
lean_ctor_set(v___x_202_, 4, v___f_209_);
lean_ctor_set(v___x_202_, 3, v___f_210_);
lean_ctor_set(v___x_202_, 2, v___f_211_);
lean_ctor_set(v___x_202_, 1, v___f_204_);
lean_ctor_set(v___x_202_, 0, v___x_208_);
v___x_213_ = v___x_202_;
goto v_reusejp_212_;
}
else
{
lean_object* v_reuseFailAlloc_227_; 
v_reuseFailAlloc_227_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_227_, 0, v___x_208_);
lean_ctor_set(v_reuseFailAlloc_227_, 1, v___f_204_);
lean_ctor_set(v_reuseFailAlloc_227_, 2, v___f_211_);
lean_ctor_set(v_reuseFailAlloc_227_, 3, v___f_210_);
lean_ctor_set(v_reuseFailAlloc_227_, 4, v___f_209_);
v___x_213_ = v_reuseFailAlloc_227_;
goto v_reusejp_212_;
}
v_reusejp_212_:
{
lean_object* v___x_215_; 
if (v_isShared_196_ == 0)
{
lean_ctor_set(v___x_195_, 1, v___f_205_);
lean_ctor_set(v___x_195_, 0, v___x_213_);
v___x_215_ = v___x_195_;
goto v_reusejp_214_;
}
else
{
lean_object* v_reuseFailAlloc_226_; 
v_reuseFailAlloc_226_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_226_, 0, v___x_213_);
lean_ctor_set(v_reuseFailAlloc_226_, 1, v___f_205_);
v___x_215_ = v_reuseFailAlloc_226_;
goto v_reusejp_214_;
}
v_reusejp_214_:
{
lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; uint8_t v___x_219_; 
v___x_216_ = lean_unsigned_to_nat(0u);
v___x_217_ = lean_array_get_size(v_data_170_);
v___x_218_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_filter___redArg___closed__0));
v___x_219_ = lean_nat_dec_lt(v___x_216_, v___x_217_);
if (v___x_219_ == 0)
{
uint8_t v_tag_220_; 
lean_dec_ref(v___x_215_);
lean_dec_ref(v_data_170_);
lean_dec_ref(v_f_169_);
v_tag_220_ = 0;
struct lean_results_1 _res = {v___x_218_, v_tag_220_};
return _res;
}
else
{
lean_object* v___f_221_; size_t v___x_222_; size_t v___x_223_; lean_object* v___x_230__overap_224_; lean_object* v___x_225_; 
v___f_221_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Probe_filter___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_221_, 0, v_f_169_);
v___x_222_ = ((size_t)0ULL);
v___x_223_ = lean_usize_of_nat(v___x_217_);
v___x_230__overap_224_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_215_, v___f_221_, v_data_170_, v___x_222_, v___x_223_, v___x_218_);
lean_inc(v_a_174_);
lean_inc_ref(v_a_173_);
lean_inc(v_a_172_);
lean_inc_ref(v_a_171_);
v___x_225_ = lean_apply_5(v___x_230__overap_224_, v_a_171_, v_a_172_, v_a_173_, v_a_174_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_225_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_225_);
lean_dec_ref(v___x_225_);
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filter___redArg___boxed(lean_object* v_f_232_, lean_object* v_data_233_, lean_object* v_a_234_, lean_object* v_a_235_, lean_object* v_a_236_, lean_object* v_a_237_, lean_object* v_a_238_){
_start:
{
lean_object* v_res_239_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_filter___redArg(v_f_232_, v_data_233_, v_a_234_, v_a_235_, v_a_236_, v_a_237_);
v_res_239_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_239_, 0, _res.v0);
}
lean_dec(v_a_237_);
lean_dec_ref(v_a_236_);
lean_dec(v_a_235_);
lean_dec_ref(v_a_234_);
return v_res_239_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_filter(lean_object* v_00_u03b1_240_, lean_object* v_f_241_, lean_object* v_data_242_, lean_object* v_a_243_, lean_object* v_a_244_, lean_object* v_a_245_, lean_object* v_a_246_){
_start:
{
lean_object* v___x_248_; lean_object* v_toApplicative_249_; lean_object* v_toFunctor_250_; lean_object* v_toSeq_251_; lean_object* v_toSeqLeft_252_; lean_object* v_toSeqRight_253_; lean_object* v___f_254_; lean_object* v___f_255_; lean_object* v___f_256_; lean_object* v___f_257_; lean_object* v___x_258_; lean_object* v___f_259_; lean_object* v___f_260_; lean_object* v___f_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v_toApplicative_265_; lean_object* v___x_267_; uint8_t v_isShared_268_; uint8_t v_isSharedCheck_302_; 
v___x_248_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1, &l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1);
v_toApplicative_249_ = lean_ctor_get(v___x_248_, 0);
v_toFunctor_250_ = lean_ctor_get(v_toApplicative_249_, 0);
v_toSeq_251_ = lean_ctor_get(v_toApplicative_249_, 2);
v_toSeqLeft_252_ = lean_ctor_get(v_toApplicative_249_, 3);
v_toSeqRight_253_ = lean_ctor_get(v_toApplicative_249_, 4);
v___f_254_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__2));
v___f_255_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_250_, 2);
v___f_256_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_256_, 0, v_toFunctor_250_);
v___f_257_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_257_, 0, v_toFunctor_250_);
v___x_258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_258_, 0, v___f_256_);
lean_ctor_set(v___x_258_, 1, v___f_257_);
lean_inc(v_toSeqRight_253_);
v___f_259_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_259_, 0, v_toSeqRight_253_);
lean_inc(v_toSeqLeft_252_);
v___f_260_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_260_, 0, v_toSeqLeft_252_);
lean_inc(v_toSeq_251_);
v___f_261_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_261_, 0, v_toSeq_251_);
v___x_262_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_262_, 0, v___x_258_);
lean_ctor_set(v___x_262_, 1, v___f_254_);
lean_ctor_set(v___x_262_, 2, v___f_261_);
lean_ctor_set(v___x_262_, 3, v___f_260_);
lean_ctor_set(v___x_262_, 4, v___f_259_);
v___x_263_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_263_, 0, v___x_262_);
lean_ctor_set(v___x_263_, 1, v___f_255_);
v___x_264_ = l_StateRefT_x27_instMonad___redArg(v___x_263_);
v_toApplicative_265_ = lean_ctor_get(v___x_264_, 0);
v_isSharedCheck_302_ = !lean_is_exclusive(v___x_264_);
if (v_isSharedCheck_302_ == 0)
{
lean_object* v_unused_303_; 
v_unused_303_ = lean_ctor_get(v___x_264_, 1);
lean_dec(v_unused_303_);
v___x_267_ = v___x_264_;
v_isShared_268_ = v_isSharedCheck_302_;
goto v_resetjp_266_;
}
else
{
lean_inc(v_toApplicative_265_);
lean_dec(v___x_264_);
v___x_267_ = lean_box(0);
v_isShared_268_ = v_isSharedCheck_302_;
goto v_resetjp_266_;
}
v_resetjp_266_:
{
lean_object* v_toFunctor_269_; lean_object* v_toSeq_270_; lean_object* v_toSeqLeft_271_; lean_object* v_toSeqRight_272_; lean_object* v___x_274_; uint8_t v_isShared_275_; uint8_t v_isSharedCheck_300_; 
v_toFunctor_269_ = lean_ctor_get(v_toApplicative_265_, 0);
v_toSeq_270_ = lean_ctor_get(v_toApplicative_265_, 2);
v_toSeqLeft_271_ = lean_ctor_get(v_toApplicative_265_, 3);
v_toSeqRight_272_ = lean_ctor_get(v_toApplicative_265_, 4);
v_isSharedCheck_300_ = !lean_is_exclusive(v_toApplicative_265_);
if (v_isSharedCheck_300_ == 0)
{
lean_object* v_unused_301_; 
v_unused_301_ = lean_ctor_get(v_toApplicative_265_, 1);
lean_dec(v_unused_301_);
v___x_274_ = v_toApplicative_265_;
v_isShared_275_ = v_isSharedCheck_300_;
goto v_resetjp_273_;
}
else
{
lean_inc(v_toSeqRight_272_);
lean_inc(v_toSeqLeft_271_);
lean_inc(v_toSeq_270_);
lean_inc(v_toFunctor_269_);
lean_dec(v_toApplicative_265_);
v___x_274_ = lean_box(0);
v_isShared_275_ = v_isSharedCheck_300_;
goto v_resetjp_273_;
}
v_resetjp_273_:
{
lean_object* v___f_276_; lean_object* v___f_277_; lean_object* v___f_278_; lean_object* v___f_279_; lean_object* v___x_280_; lean_object* v___f_281_; lean_object* v___f_282_; lean_object* v___f_283_; lean_object* v___x_285_; 
v___f_276_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__4));
v___f_277_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__5));
lean_inc_ref(v_toFunctor_269_);
v___f_278_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_278_, 0, v_toFunctor_269_);
v___f_279_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_279_, 0, v_toFunctor_269_);
v___x_280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_280_, 0, v___f_278_);
lean_ctor_set(v___x_280_, 1, v___f_279_);
v___f_281_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_281_, 0, v_toSeqRight_272_);
v___f_282_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_282_, 0, v_toSeqLeft_271_);
v___f_283_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_283_, 0, v_toSeq_270_);
if (v_isShared_275_ == 0)
{
lean_ctor_set(v___x_274_, 4, v___f_281_);
lean_ctor_set(v___x_274_, 3, v___f_282_);
lean_ctor_set(v___x_274_, 2, v___f_283_);
lean_ctor_set(v___x_274_, 1, v___f_276_);
lean_ctor_set(v___x_274_, 0, v___x_280_);
v___x_285_ = v___x_274_;
goto v_reusejp_284_;
}
else
{
lean_object* v_reuseFailAlloc_299_; 
v_reuseFailAlloc_299_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_299_, 0, v___x_280_);
lean_ctor_set(v_reuseFailAlloc_299_, 1, v___f_276_);
lean_ctor_set(v_reuseFailAlloc_299_, 2, v___f_283_);
lean_ctor_set(v_reuseFailAlloc_299_, 3, v___f_282_);
lean_ctor_set(v_reuseFailAlloc_299_, 4, v___f_281_);
v___x_285_ = v_reuseFailAlloc_299_;
goto v_reusejp_284_;
}
v_reusejp_284_:
{
lean_object* v___x_287_; 
if (v_isShared_268_ == 0)
{
lean_ctor_set(v___x_267_, 1, v___f_277_);
lean_ctor_set(v___x_267_, 0, v___x_285_);
v___x_287_ = v___x_267_;
goto v_reusejp_286_;
}
else
{
lean_object* v_reuseFailAlloc_298_; 
v_reuseFailAlloc_298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_298_, 0, v___x_285_);
lean_ctor_set(v_reuseFailAlloc_298_, 1, v___f_277_);
v___x_287_ = v_reuseFailAlloc_298_;
goto v_reusejp_286_;
}
v_reusejp_286_:
{
lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; uint8_t v___x_291_; 
v___x_288_ = lean_unsigned_to_nat(0u);
v___x_289_ = lean_array_get_size(v_data_242_);
v___x_290_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_filter___redArg___closed__0));
v___x_291_ = lean_nat_dec_lt(v___x_288_, v___x_289_);
if (v___x_291_ == 0)
{
uint8_t v_tag_292_; 
lean_dec_ref(v___x_287_);
lean_dec_ref(v_data_242_);
lean_dec_ref(v_f_241_);
v_tag_292_ = 0;
struct lean_results_1 _res = {v___x_290_, v_tag_292_};
return _res;
}
else
{
lean_object* v___f_293_; size_t v___x_294_; size_t v___x_295_; lean_object* v___x_316__overap_296_; lean_object* v___x_297_; 
v___f_293_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Probe_filter___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_293_, 0, v_f_241_);
v___x_294_ = ((size_t)0ULL);
v___x_295_ = lean_usize_of_nat(v___x_289_);
v___x_316__overap_296_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_287_, v___f_293_, v_data_242_, v___x_294_, v___x_295_, v___x_290_);
lean_inc(v_a_246_);
lean_inc_ref(v_a_245_);
lean_inc(v_a_244_);
lean_inc_ref(v_a_243_);
v___x_297_ = lean_apply_5(v___x_316__overap_296_, v_a_243_, v_a_244_, v_a_245_, v_a_246_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_297_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_297_);
lean_dec_ref(v___x_297_);
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filter___boxed(lean_object* v_00_u03b1_304_, lean_object* v_f_305_, lean_object* v_data_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_){
_start:
{
lean_object* v_res_312_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_filter(v_00_u03b1_304_, v_f_305_, v_data_306_, v_a_307_, v_a_308_, v_a_309_, v_a_310_);
v_res_312_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_312_, 0, _res.v0);
}
lean_dec(v_a_310_);
lean_dec_ref(v_a_309_);
lean_dec(v_a_308_);
lean_dec_ref(v_a_307_);
return v_res_312_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_Probe_sorted___redArg___lam__0(lean_object* v_inst_313_, lean_object* v_x1_314_, lean_object* v_x2_315_){
_start:
{
lean_object* v___x_316_; uint8_t v___x_317_; 
v___x_316_ = lean_apply_2(v_inst_313_, v_x1_314_, v_x2_315_);
v___x_317_ = lean_unbox(v___x_316_);
return v___x_317_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sorted___redArg___lam__0___boxed(lean_object* v_inst_318_, lean_object* v_x1_319_, lean_object* v_x2_320_){
_start:
{
uint8_t v_res_321_; lean_object* v_r_322_; 
v_res_321_ = l_Lean_Compiler_LCNF_Probe_sorted___redArg___lam__0(v_inst_318_, v_x1_319_, v_x2_320_);
v_r_322_ = lean_box(v_res_321_);
return v_r_322_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_sorted___redArg(lean_object* v_inst_323_, lean_object* v_data_324_){
_start:
{
lean_object* v___x_326_; lean_object* v___x_327_; uint8_t v___x_328_; 
v___x_326_ = lean_array_get_size(v_data_324_);
v___x_327_ = lean_unsigned_to_nat(0u);
v___x_328_ = lean_nat_dec_eq(v___x_326_, v___x_327_);
if (v___x_328_ == 0)
{
lean_object* v___f_329_; lean_object* v___y_331_; lean_object* v___y_332_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___y_345_; uint8_t v___x_347_; 
v___f_329_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Probe_sorted___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_329_, 0, v_inst_323_);
v___x_342_ = lean_unsigned_to_nat(1u);
v___x_343_ = lean_nat_sub(v___x_326_, v___x_342_);
v___x_347_ = lean_nat_dec_le(v___x_327_, v___x_343_);
if (v___x_347_ == 0)
{
lean_inc(v___x_343_);
v___y_345_ = v___x_343_;
goto v___jp_344_;
}
else
{
v___y_345_ = v___x_327_;
goto v___jp_344_;
}
v___jp_330_:
{
size_t v___x_333_; lean_object* v___x_334_; uint8_t v___x_335_; 
v___x_333_ = lean_usize_of_nat(v___x_326_);
v___x_334_ = lean_usize_to_nat(v___x_333_);
v___x_335_ = lean_nat_dec_eq(v___x_334_, v___x_326_);
lean_dec(v___x_334_);
if (v___x_335_ == 0)
{
lean_object* v___x_336_; uint8_t v_tag_337_; 
v___x_336_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_329_, v___x_326_, v_data_324_, v___y_331_, v___y_332_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_332_);
v_tag_337_ = 0;
struct lean_results_1 _res = {v___x_336_, v_tag_337_};
return _res;
}
else
{
size_t v_lo_338_; size_t v_hi_339_; lean_object* v___x_340_; uint8_t v_tag_341_; 
v_lo_338_ = lean_usize_of_nat(v___y_331_);
lean_dec(v___y_331_);
v_hi_339_ = lean_usize_of_nat(v___y_332_);
lean_dec(v___y_332_);
v___x_340_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_box(0), v___f_329_, v___x_326_, v_data_324_, v_lo_338_, v_hi_339_, v_lo_338_, v_lo_338_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
v_tag_341_ = 0;
struct lean_results_1 _res = {v___x_340_, v_tag_341_};
return _res;
}
}
v___jp_344_:
{
uint8_t v___x_346_; 
v___x_346_ = lean_nat_dec_le(v___y_345_, v___x_343_);
if (v___x_346_ == 0)
{
lean_dec(v___x_343_);
lean_inc(v___y_345_);
v___y_331_ = v___y_345_;
v___y_332_ = v___y_345_;
goto v___jp_330_;
}
else
{
v___y_331_ = v___y_345_;
v___y_332_ = v___x_343_;
goto v___jp_330_;
}
}
}
else
{
uint8_t v_tag_348_; 
lean_dec_ref(v_inst_323_);
v_tag_348_ = 0;
struct lean_results_1 _res = {v_data_324_, v_tag_348_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sorted___redArg___boxed(lean_object* v_inst_349_, lean_object* v_data_350_, lean_object* v_a_351_){
_start:
{
lean_object* v_res_352_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_sorted___redArg(v_inst_349_, v_data_350_);
v_res_352_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_352_, 0, _res.v0);
}
return v_res_352_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_sorted(lean_object* v_00_u03b1_353_, lean_object* v_inst_354_, lean_object* v_inst_355_, lean_object* v_inst_356_, lean_object* v_data_357_, lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_a_360_, lean_object* v_a_361_){
_start:
{
lean_object* v___x_363_; lean_object* v___x_364_; uint8_t v___x_365_; 
v___x_363_ = lean_array_get_size(v_data_357_);
v___x_364_ = lean_unsigned_to_nat(0u);
v___x_365_ = lean_nat_dec_eq(v___x_363_, v___x_364_);
if (v___x_365_ == 0)
{
lean_object* v___f_366_; lean_object* v___y_368_; lean_object* v___y_369_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___y_382_; uint8_t v___x_384_; 
v___f_366_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Probe_sorted___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_366_, 0, v_inst_356_);
v___x_379_ = lean_unsigned_to_nat(1u);
v___x_380_ = lean_nat_sub(v___x_363_, v___x_379_);
v___x_384_ = lean_nat_dec_le(v___x_364_, v___x_380_);
if (v___x_384_ == 0)
{
lean_inc(v___x_380_);
v___y_382_ = v___x_380_;
goto v___jp_381_;
}
else
{
v___y_382_ = v___x_364_;
goto v___jp_381_;
}
v___jp_367_:
{
size_t v___x_370_; lean_object* v___x_371_; uint8_t v___x_372_; 
v___x_370_ = lean_usize_of_nat(v___x_363_);
v___x_371_ = lean_usize_to_nat(v___x_370_);
v___x_372_ = lean_nat_dec_eq(v___x_371_, v___x_363_);
lean_dec(v___x_371_);
if (v___x_372_ == 0)
{
lean_object* v___x_373_; uint8_t v_tag_374_; 
v___x_373_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_366_, v___x_363_, v_data_357_, v___y_368_, v___y_369_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_369_);
v_tag_374_ = 0;
struct lean_results_1 _res = {v___x_373_, v_tag_374_};
return _res;
}
else
{
size_t v_lo_375_; size_t v_hi_376_; lean_object* v___x_377_; uint8_t v_tag_378_; 
v_lo_375_ = lean_usize_of_nat(v___y_368_);
lean_dec(v___y_368_);
v_hi_376_ = lean_usize_of_nat(v___y_369_);
lean_dec(v___y_369_);
v___x_377_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_box(0), v___f_366_, v___x_363_, v_data_357_, v_lo_375_, v_hi_376_, v_lo_375_, v_lo_375_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
v_tag_378_ = 0;
struct lean_results_1 _res = {v___x_377_, v_tag_378_};
return _res;
}
}
v___jp_381_:
{
uint8_t v___x_383_; 
v___x_383_ = lean_nat_dec_le(v___y_382_, v___x_380_);
if (v___x_383_ == 0)
{
lean_dec(v___x_380_);
lean_inc(v___y_382_);
v___y_368_ = v___y_382_;
v___y_369_ = v___y_382_;
goto v___jp_367_;
}
else
{
v___y_368_ = v___y_382_;
v___y_369_ = v___x_380_;
goto v___jp_367_;
}
}
}
else
{
uint8_t v_tag_385_; 
lean_dec_ref(v_inst_356_);
v_tag_385_ = 0;
struct lean_results_1 _res = {v_data_357_, v_tag_385_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sorted___boxed(lean_object* v_00_u03b1_386_, lean_object* v_inst_387_, lean_object* v_inst_388_, lean_object* v_inst_389_, lean_object* v_data_390_, lean_object* v_a_391_, lean_object* v_a_392_, lean_object* v_a_393_, lean_object* v_a_394_, lean_object* v_a_395_){
_start:
{
lean_object* v_res_396_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_sorted(v_00_u03b1_386_, v_inst_387_, v_inst_388_, v_inst_389_, v_data_390_, v_a_391_, v_a_392_, v_a_393_, v_a_394_);
v_res_396_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_396_, 0, _res.v0);
}
lean_dec(v_a_394_);
lean_dec_ref(v_a_393_);
lean_dec(v_a_392_);
lean_dec_ref(v_a_391_);
lean_dec(v_inst_387_);
return v_res_396_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___lam__0(uint8_t v_pu_397_, lean_object* v_x_398_){
_start:
{
lean_object* v___x_399_; lean_object* v___x_400_; 
v___x_399_ = l_Lean_Compiler_LCNF_Decl_size(v_pu_397_, v_x_398_);
v___x_400_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_400_, 0, v___x_399_);
lean_ctor_set(v___x_400_, 1, v_x_398_);
return v___x_400_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___lam__0___boxed(lean_object* v_pu_401_, lean_object* v_x_402_){
_start:
{
uint8_t v_pu_boxed_403_; lean_object* v_res_404_; 
v_pu_boxed_403_ = lean_unbox(v_pu_401_);
v_res_404_ = l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___lam__0(v_pu_boxed_403_, v_x_402_);
return v_res_404_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___lam__1(lean_object* v_x_405_, lean_object* v_x_406_){
_start:
{
lean_object* v_fst_407_; lean_object* v_snd_408_; lean_object* v_fst_409_; lean_object* v_snd_410_; uint8_t v___x_411_; 
v_fst_407_ = lean_ctor_get(v_x_405_, 0);
v_snd_408_ = lean_ctor_get(v_x_405_, 1);
v_fst_409_ = lean_ctor_get(v_x_406_, 0);
v_snd_410_ = lean_ctor_get(v_x_406_, 1);
v___x_411_ = lean_nat_dec_eq(v_fst_407_, v_fst_409_);
if (v___x_411_ == 0)
{
uint8_t v___x_412_; 
v___x_412_ = lean_nat_dec_lt(v_fst_407_, v_fst_409_);
return v___x_412_;
}
else
{
lean_object* v_toSignature_413_; lean_object* v_toSignature_414_; lean_object* v_name_415_; lean_object* v_name_416_; uint8_t v___x_417_; 
v_toSignature_413_ = lean_ctor_get(v_snd_408_, 0);
v_toSignature_414_ = lean_ctor_get(v_snd_410_, 0);
v_name_415_ = lean_ctor_get(v_toSignature_413_, 0);
v_name_416_ = lean_ctor_get(v_toSignature_414_, 0);
v___x_417_ = l_Lean_Name_lt(v_name_415_, v_name_416_);
return v___x_417_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___lam__1___boxed(lean_object* v_x_418_, lean_object* v_x_419_){
_start:
{
uint8_t v_res_420_; lean_object* v_r_421_; 
v_res_420_ = l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___lam__1(v_x_418_, v_x_419_);
lean_dec_ref(v_x_419_);
lean_dec_ref(v_x_418_);
v_r_421_ = lean_box(v_res_420_);
return v_r_421_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg(uint8_t v_pu_442_, lean_object* v_decls_443_){
_start:
{
lean_object* v___x_445_; lean_object* v___f_446_; lean_object* v___x_447_; size_t v_sz_448_; size_t v___x_449_; lean_object* v_decls_450_; lean_object* v___x_451_; lean_object* v___x_452_; uint8_t v___x_453_; 
v___x_445_ = lean_box(v_pu_442_);
v___f_446_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_446_, 0, v___x_445_);
v___x_447_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__9));
v_sz_448_ = lean_array_size(v_decls_443_);
v___x_449_ = ((size_t)0ULL);
v_decls_450_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_447_, v___f_446_, v_sz_448_, v___x_449_, v_decls_443_);
v___x_451_ = lean_array_get_size(v_decls_450_);
v___x_452_ = lean_unsigned_to_nat(0u);
v___x_453_ = lean_nat_dec_eq(v___x_451_, v___x_452_);
if (v___x_453_ == 0)
{
lean_object* v___f_454_; lean_object* v___y_456_; lean_object* v___y_457_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___y_470_; uint8_t v___x_472_; 
v___f_454_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__10));
v___x_467_ = lean_unsigned_to_nat(1u);
v___x_468_ = lean_nat_sub(v___x_451_, v___x_467_);
v___x_472_ = lean_nat_dec_le(v___x_452_, v___x_468_);
if (v___x_472_ == 0)
{
lean_inc(v___x_468_);
v___y_470_ = v___x_468_;
goto v___jp_469_;
}
else
{
v___y_470_ = v___x_452_;
goto v___jp_469_;
}
v___jp_455_:
{
size_t v___x_458_; lean_object* v___x_459_; uint8_t v___x_460_; 
v___x_458_ = lean_usize_of_nat(v___x_451_);
v___x_459_ = lean_usize_to_nat(v___x_458_);
v___x_460_ = lean_nat_dec_eq(v___x_459_, v___x_451_);
lean_dec(v___x_459_);
if (v___x_460_ == 0)
{
lean_object* v___x_461_; uint8_t v_tag_462_; 
v___x_461_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_454_, v___x_451_, v_decls_450_, v___y_456_, v___y_457_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_457_);
v_tag_462_ = 0;
struct lean_results_1 _res = {v___x_461_, v_tag_462_};
return _res;
}
else
{
size_t v_lo_463_; size_t v_hi_464_; lean_object* v___x_465_; uint8_t v_tag_466_; 
v_lo_463_ = lean_usize_of_nat(v___y_456_);
lean_dec(v___y_456_);
v_hi_464_ = lean_usize_of_nat(v___y_457_);
lean_dec(v___y_457_);
v___x_465_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_box(0), v___f_454_, v___x_451_, v_decls_450_, v_lo_463_, v_hi_464_, v_lo_463_, v_lo_463_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
v_tag_466_ = 0;
struct lean_results_1 _res = {v___x_465_, v_tag_466_};
return _res;
}
}
v___jp_469_:
{
uint8_t v___x_471_; 
v___x_471_ = lean_nat_dec_le(v___y_470_, v___x_468_);
if (v___x_471_ == 0)
{
lean_dec(v___x_468_);
lean_inc(v___y_470_);
v___y_456_ = v___y_470_;
v___y_457_ = v___y_470_;
goto v___jp_455_;
}
else
{
v___y_456_ = v___y_470_;
v___y_457_ = v___x_468_;
goto v___jp_455_;
}
}
}
else
{
uint8_t v_tag_473_; 
v_tag_473_ = 0;
struct lean_results_1 _res = {v_decls_450_, v_tag_473_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___boxed(lean_object* v_pu_474_, lean_object* v_decls_475_, lean_object* v_a_476_){
_start:
{
uint8_t v_pu_boxed_477_; lean_object* v_res_478_; 
v_pu_boxed_477_ = lean_unbox(v_pu_474_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg(v_pu_boxed_477_, v_decls_475_);
v_res_478_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_478_, 0, _res.v0);
}
return v_res_478_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_sortedBySize(uint8_t v_pu_479_, lean_object* v_decls_480_, lean_object* v_a_481_, lean_object* v_a_482_, lean_object* v_a_483_, lean_object* v_a_484_){
_start:
{
lean_object* v___x_486_; lean_object* v___f_487_; lean_object* v___x_488_; size_t v_sz_489_; size_t v___x_490_; lean_object* v_decls_491_; lean_object* v___x_492_; lean_object* v___x_493_; uint8_t v___x_494_; 
v___x_486_ = lean_box(v_pu_479_);
v___f_487_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_487_, 0, v___x_486_);
v___x_488_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__9));
v_sz_489_ = lean_array_size(v_decls_480_);
v___x_490_ = ((size_t)0ULL);
v_decls_491_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_488_, v___f_487_, v_sz_489_, v___x_490_, v_decls_480_);
v___x_492_ = lean_array_get_size(v_decls_491_);
v___x_493_ = lean_unsigned_to_nat(0u);
v___x_494_ = lean_nat_dec_eq(v___x_492_, v___x_493_);
if (v___x_494_ == 0)
{
lean_object* v___f_495_; lean_object* v___y_497_; lean_object* v___y_498_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___y_511_; uint8_t v___x_513_; 
v___f_495_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__10));
v___x_508_ = lean_unsigned_to_nat(1u);
v___x_509_ = lean_nat_sub(v___x_492_, v___x_508_);
v___x_513_ = lean_nat_dec_le(v___x_493_, v___x_509_);
if (v___x_513_ == 0)
{
lean_inc(v___x_509_);
v___y_511_ = v___x_509_;
goto v___jp_510_;
}
else
{
v___y_511_ = v___x_493_;
goto v___jp_510_;
}
v___jp_496_:
{
size_t v___x_499_; lean_object* v___x_500_; uint8_t v___x_501_; 
v___x_499_ = lean_usize_of_nat(v___x_492_);
v___x_500_ = lean_usize_to_nat(v___x_499_);
v___x_501_ = lean_nat_dec_eq(v___x_500_, v___x_492_);
lean_dec(v___x_500_);
if (v___x_501_ == 0)
{
lean_object* v___x_502_; uint8_t v_tag_503_; 
v___x_502_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_495_, v___x_492_, v_decls_491_, v___y_497_, v___y_498_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_498_);
v_tag_503_ = 0;
struct lean_results_1 _res = {v___x_502_, v_tag_503_};
return _res;
}
else
{
size_t v_lo_504_; size_t v_hi_505_; lean_object* v___x_506_; uint8_t v_tag_507_; 
v_lo_504_ = lean_usize_of_nat(v___y_497_);
lean_dec(v___y_497_);
v_hi_505_ = lean_usize_of_nat(v___y_498_);
lean_dec(v___y_498_);
v___x_506_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_box(0), v___f_495_, v___x_492_, v_decls_491_, v_lo_504_, v_hi_505_, v_lo_504_, v_lo_504_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
v_tag_507_ = 0;
struct lean_results_1 _res = {v___x_506_, v_tag_507_};
return _res;
}
}
v___jp_510_:
{
uint8_t v___x_512_; 
v___x_512_ = lean_nat_dec_le(v___y_511_, v___x_509_);
if (v___x_512_ == 0)
{
lean_dec(v___x_509_);
lean_inc(v___y_511_);
v___y_497_ = v___y_511_;
v___y_498_ = v___y_511_;
goto v___jp_496_;
}
else
{
v___y_497_ = v___y_511_;
v___y_498_ = v___x_509_;
goto v___jp_496_;
}
}
}
else
{
uint8_t v_tag_514_; 
v_tag_514_ = 0;
struct lean_results_1 _res = {v_decls_491_, v_tag_514_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sortedBySize___boxed(lean_object* v_pu_515_, lean_object* v_decls_516_, lean_object* v_a_517_, lean_object* v_a_518_, lean_object* v_a_519_, lean_object* v_a_520_, lean_object* v_a_521_){
_start:
{
uint8_t v_pu_boxed_522_; lean_object* v_res_523_; 
v_pu_boxed_522_ = lean_unbox(v_pu_515_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_sortedBySize(v_pu_boxed_522_, v_decls_516_, v_a_517_, v_a_518_, v_a_519_, v_a_520_);
v_res_523_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_523_, 0, _res.v0);
}
lean_dec(v_a_520_);
lean_dec_ref(v_a_519_);
lean_dec(v_a_518_);
lean_dec_ref(v_a_517_);
return v_res_523_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_countUnique___redArg___lam__0(lean_object* v_inst_524_, lean_object* v_inst_525_, lean_object* v_a_526_, lean_object* v_x_527_, lean_object* v___y_528_, lean_object* v___y_529_, lean_object* v___y_530_, lean_object* v___y_531_, lean_object* v___y_532_){
_start:
{
lean_object* v___x_534_; 
lean_inc(v_a_526_);
lean_inc_ref(v_inst_525_);
lean_inc_ref(v_inst_524_);
v___x_534_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v_inst_524_, v_inst_525_, v___y_528_, v_a_526_);
if (lean_obj_tag(v___x_534_) == 1)
{
lean_object* v_val_535_; lean_object* v___x_537_; uint8_t v_isShared_538_; uint8_t v_isSharedCheck_546_; 
v_val_535_ = lean_ctor_get(v___x_534_, 0);
v_isSharedCheck_546_ = !lean_is_exclusive(v___x_534_);
if (v_isSharedCheck_546_ == 0)
{
v___x_537_ = v___x_534_;
v_isShared_538_ = v_isSharedCheck_546_;
goto v_resetjp_536_;
}
else
{
lean_inc(v_val_535_);
lean_dec(v___x_534_);
v___x_537_ = lean_box(0);
v_isShared_538_ = v_isSharedCheck_546_;
goto v_resetjp_536_;
}
v_resetjp_536_:
{
lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_543_; 
v___x_539_ = lean_unsigned_to_nat(1u);
v___x_540_ = lean_nat_add(v_val_535_, v___x_539_);
lean_dec(v_val_535_);
v___x_541_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v_inst_524_, v_inst_525_, v___y_528_, v_a_526_, v___x_540_);
if (v_isShared_538_ == 0)
{
lean_ctor_set(v___x_537_, 0, v___x_541_);
v___x_543_ = v___x_537_;
goto v_reusejp_542_;
}
else
{
lean_object* v_reuseFailAlloc_545_; 
v_reuseFailAlloc_545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_545_, 0, v___x_541_);
v___x_543_ = v_reuseFailAlloc_545_;
goto v_reusejp_542_;
}
v_reusejp_542_:
{
uint8_t v_tag_544_; 
v_tag_544_ = 0;
struct lean_results_1 _res = {v___x_543_, v_tag_544_};
return _res;
}
}
}
else
{
lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; uint8_t v_tag_550_; 
lean_dec(v___x_534_);
v___x_547_ = lean_unsigned_to_nat(1u);
v___x_548_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v_inst_524_, v_inst_525_, v___y_528_, v_a_526_, v___x_547_);
v___x_549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_549_, 0, v___x_548_);
v_tag_550_ = 0;
struct lean_results_1 _res = {v___x_549_, v_tag_550_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUnique___redArg___lam__0___boxed(lean_object* v_inst_551_, lean_object* v_inst_552_, lean_object* v_a_553_, lean_object* v_x_554_, lean_object* v___y_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_){
_start:
{
lean_object* v_res_561_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_countUnique___redArg___lam__0(v_inst_551_, v_inst_552_, v_a_553_, v_x_554_, v___y_555_, v___y_556_, v___y_557_, v___y_558_, v___y_559_);
v_res_561_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_561_, 0, _res.v0);
}
lean_dec(v___y_559_);
lean_dec_ref(v___y_558_);
lean_dec(v___y_557_);
lean_dec_ref(v___y_556_);
return v_res_561_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUnique___redArg___lam__1(lean_object* v_x1_562_, lean_object* v_x2_563_, lean_object* v_x3_564_){
_start:
{
lean_object* v___x_565_; lean_object* v___x_566_; 
v___x_565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_565_, 0, v_x2_563_);
lean_ctor_set(v___x_565_, 1, v_x3_564_);
v___x_566_ = lean_array_push(v_x1_562_, v___x_565_);
return v___x_566_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUnique___redArg___lam__2(lean_object* v___x_567_, lean_object* v___f_568_, lean_object* v_acc_569_, lean_object* v_l_570_){
_start:
{
lean_object* v___x_571_; 
v___x_571_ = l_Std_DHashMap_Internal_AssocList_foldlM___redArg(v___x_567_, v___f_568_, v_acc_569_, v_l_570_);
return v___x_571_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_countUnique___redArg(lean_object* v_inst_576_, lean_object* v_inst_577_, lean_object* v_data_578_, lean_object* v_a_579_, lean_object* v_a_580_, lean_object* v_a_581_, lean_object* v_a_582_){
_start:
{
lean_object* v___x_584_; lean_object* v_toApplicative_585_; lean_object* v_toFunctor_586_; lean_object* v_toSeq_587_; lean_object* v_toSeqLeft_588_; lean_object* v_toSeqRight_589_; lean_object* v___f_590_; lean_object* v___f_591_; lean_object* v___f_592_; lean_object* v___f_593_; lean_object* v___x_594_; lean_object* v___f_595_; lean_object* v___f_596_; lean_object* v___f_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v_toApplicative_601_; lean_object* v___x_603_; uint8_t v_isShared_604_; uint8_t v_isSharedCheck_657_; 
v___x_584_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1, &l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1);
v_toApplicative_585_ = lean_ctor_get(v___x_584_, 0);
v_toFunctor_586_ = lean_ctor_get(v_toApplicative_585_, 0);
v_toSeq_587_ = lean_ctor_get(v_toApplicative_585_, 2);
v_toSeqLeft_588_ = lean_ctor_get(v_toApplicative_585_, 3);
v_toSeqRight_589_ = lean_ctor_get(v_toApplicative_585_, 4);
v___f_590_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__2));
v___f_591_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_586_, 2);
v___f_592_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_592_, 0, v_toFunctor_586_);
v___f_593_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_593_, 0, v_toFunctor_586_);
v___x_594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_594_, 0, v___f_592_);
lean_ctor_set(v___x_594_, 1, v___f_593_);
lean_inc(v_toSeqRight_589_);
v___f_595_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_595_, 0, v_toSeqRight_589_);
lean_inc(v_toSeqLeft_588_);
v___f_596_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_596_, 0, v_toSeqLeft_588_);
lean_inc(v_toSeq_587_);
v___f_597_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_597_, 0, v_toSeq_587_);
v___x_598_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_598_, 0, v___x_594_);
lean_ctor_set(v___x_598_, 1, v___f_590_);
lean_ctor_set(v___x_598_, 2, v___f_597_);
lean_ctor_set(v___x_598_, 3, v___f_596_);
lean_ctor_set(v___x_598_, 4, v___f_595_);
v___x_599_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_599_, 0, v___x_598_);
lean_ctor_set(v___x_599_, 1, v___f_591_);
v___x_600_ = l_StateRefT_x27_instMonad___redArg(v___x_599_);
v_toApplicative_601_ = lean_ctor_get(v___x_600_, 0);
v_isSharedCheck_657_ = !lean_is_exclusive(v___x_600_);
if (v_isSharedCheck_657_ == 0)
{
lean_object* v_unused_658_; 
v_unused_658_ = lean_ctor_get(v___x_600_, 1);
lean_dec(v_unused_658_);
v___x_603_ = v___x_600_;
v_isShared_604_ = v_isSharedCheck_657_;
goto v_resetjp_602_;
}
else
{
lean_inc(v_toApplicative_601_);
lean_dec(v___x_600_);
v___x_603_ = lean_box(0);
v_isShared_604_ = v_isSharedCheck_657_;
goto v_resetjp_602_;
}
v_resetjp_602_:
{
lean_object* v_toFunctor_605_; lean_object* v_toSeq_606_; lean_object* v_toSeqLeft_607_; lean_object* v_toSeqRight_608_; lean_object* v___x_610_; uint8_t v_isShared_611_; uint8_t v_isSharedCheck_655_; 
v_toFunctor_605_ = lean_ctor_get(v_toApplicative_601_, 0);
v_toSeq_606_ = lean_ctor_get(v_toApplicative_601_, 2);
v_toSeqLeft_607_ = lean_ctor_get(v_toApplicative_601_, 3);
v_toSeqRight_608_ = lean_ctor_get(v_toApplicative_601_, 4);
v_isSharedCheck_655_ = !lean_is_exclusive(v_toApplicative_601_);
if (v_isSharedCheck_655_ == 0)
{
lean_object* v_unused_656_; 
v_unused_656_ = lean_ctor_get(v_toApplicative_601_, 1);
lean_dec(v_unused_656_);
v___x_610_ = v_toApplicative_601_;
v_isShared_611_ = v_isSharedCheck_655_;
goto v_resetjp_609_;
}
else
{
lean_inc(v_toSeqRight_608_);
lean_inc(v_toSeqLeft_607_);
lean_inc(v_toSeq_606_);
lean_inc(v_toFunctor_605_);
lean_dec(v_toApplicative_601_);
v___x_610_ = lean_box(0);
v_isShared_611_ = v_isSharedCheck_655_;
goto v_resetjp_609_;
}
v_resetjp_609_:
{
lean_object* v___f_612_; lean_object* v___f_613_; lean_object* v___f_614_; lean_object* v___f_615_; lean_object* v___f_616_; lean_object* v___x_617_; lean_object* v___f_618_; lean_object* v___f_619_; lean_object* v___f_620_; lean_object* v___x_622_; 
v___f_612_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Probe_countUnique___redArg___lam__0___boxed), 10, 2);
lean_closure_set(v___f_612_, 0, v_inst_576_);
lean_closure_set(v___f_612_, 1, v_inst_577_);
v___f_613_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__4));
v___f_614_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__5));
lean_inc_ref(v_toFunctor_605_);
v___f_615_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_615_, 0, v_toFunctor_605_);
v___f_616_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_616_, 0, v_toFunctor_605_);
v___x_617_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_617_, 0, v___f_615_);
lean_ctor_set(v___x_617_, 1, v___f_616_);
v___f_618_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_618_, 0, v_toSeqRight_608_);
v___f_619_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_619_, 0, v_toSeqLeft_607_);
v___f_620_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_620_, 0, v_toSeq_606_);
if (v_isShared_611_ == 0)
{
lean_ctor_set(v___x_610_, 4, v___f_618_);
lean_ctor_set(v___x_610_, 3, v___f_619_);
lean_ctor_set(v___x_610_, 2, v___f_620_);
lean_ctor_set(v___x_610_, 1, v___f_613_);
lean_ctor_set(v___x_610_, 0, v___x_617_);
v___x_622_ = v___x_610_;
goto v_reusejp_621_;
}
else
{
lean_object* v_reuseFailAlloc_654_; 
v_reuseFailAlloc_654_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_654_, 0, v___x_617_);
lean_ctor_set(v_reuseFailAlloc_654_, 1, v___f_613_);
lean_ctor_set(v_reuseFailAlloc_654_, 2, v___f_620_);
lean_ctor_set(v_reuseFailAlloc_654_, 3, v___f_619_);
lean_ctor_set(v_reuseFailAlloc_654_, 4, v___f_618_);
v___x_622_ = v_reuseFailAlloc_654_;
goto v_reusejp_621_;
}
v_reusejp_621_:
{
lean_object* v___x_624_; 
if (v_isShared_604_ == 0)
{
lean_ctor_set(v___x_603_, 1, v___f_614_);
lean_ctor_set(v___x_603_, 0, v___x_622_);
v___x_624_ = v___x_603_;
goto v_reusejp_623_;
}
else
{
lean_object* v_reuseFailAlloc_653_; 
v_reuseFailAlloc_653_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_653_, 0, v___x_622_);
lean_ctor_set(v_reuseFailAlloc_653_, 1, v___f_614_);
v___x_624_ = v_reuseFailAlloc_653_;
goto v_reusejp_623_;
}
v_reusejp_623_:
{
lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v_map_634_; size_t v_sz_635_; size_t v___x_636_; lean_object* v___x_473__overap_637_; lean_object* v___x_638_; 
v___x_625_ = lean_array_get_size(v_data_578_);
v___x_626_ = lean_unsigned_to_nat(0u);
v___x_627_ = lean_unsigned_to_nat(4u);
v___x_628_ = lean_nat_mul(v___x_625_, v___x_627_);
v___x_629_ = lean_unsigned_to_nat(3u);
v___x_630_ = lean_nat_div(v___x_628_, v___x_629_);
lean_dec(v___x_628_);
v___x_631_ = l_Nat_nextPowerOfTwo(v___x_630_);
lean_dec(v___x_630_);
v___x_632_ = lean_box(0);
v___x_633_ = lean_mk_array(v___x_631_, v___x_632_);
v_map_634_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_map_634_, 0, v___x_626_);
lean_ctor_set(v_map_634_, 1, v___x_633_);
v_sz_635_ = lean_array_size(v_data_578_);
v___x_636_ = ((size_t)0ULL);
v___x_473__overap_637_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_624_, v_data_578_, v___f_612_, v_sz_635_, v___x_636_, v_map_634_);
lean_inc(v_a_582_);
lean_inc_ref(v_a_581_);
lean_inc(v_a_580_);
lean_inc_ref(v_a_579_);
v___x_638_ = lean_apply_5(v___x_473__overap_637_, v_a_579_, v_a_580_, v_a_581_, v_a_582_, lean_box(0));
if (lean_ptr_tag(v___x_638_) == 0)
{
lean_object* v_a_639_; lean_object* v_size_640_; lean_object* v_buckets_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; uint8_t v___x_645_; 
v_a_639_ = lean_ctor_get(v___x_638_, 0);
lean_inc(v_a_639_);
lean_dec_ref_known(v___x_638_, 1);
v_size_640_ = lean_ctor_get(v_a_639_, 0);
lean_inc(v_size_640_);
v_buckets_641_ = lean_ctor_get(v_a_639_, 1);
lean_inc_ref(v_buckets_641_);
lean_dec(v_a_639_);
v___x_642_ = lean_mk_empty_array_with_capacity(v_size_640_);
lean_dec(v_size_640_);
v___x_643_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__9));
v___x_644_ = lean_array_get_size(v_buckets_641_);
v___x_645_ = lean_nat_dec_lt(v___x_626_, v___x_644_);
if (v___x_645_ == 0)
{
uint8_t v_tag_646_; 
lean_dec_ref(v_buckets_641_);
v_tag_646_ = 0;
struct lean_results_1 _res = {v___x_642_, v_tag_646_};
return _res;
}
else
{
lean_object* v___f_647_; size_t v___x_648_; lean_object* v___x_649_; uint8_t v_tag_650_; 
v___f_647_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_countUnique___redArg___closed__1));
v___x_648_ = lean_usize_of_nat(v___x_644_);
v___x_649_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_643_, v___f_647_, v_buckets_641_, v___x_636_, v___x_648_, v___x_642_);
v_tag_650_ = 0;
struct lean_results_1 _res = {v___x_649_, v_tag_650_};
return _res;
}
}
else
{
lean_object* v_a_651_; uint8_t v_tag_652_; 
v_a_651_ = lean_ctor_get(v___x_638_, 0);
lean_inc(v_a_651_);
lean_dec_ref_known(v___x_638_, 1);
v_tag_652_ = 1;
struct lean_results_1 _res = {v_a_651_, v_tag_652_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUnique___redArg___boxed(lean_object* v_inst_659_, lean_object* v_inst_660_, lean_object* v_data_661_, lean_object* v_a_662_, lean_object* v_a_663_, lean_object* v_a_664_, lean_object* v_a_665_, lean_object* v_a_666_){
_start:
{
lean_object* v_res_667_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_countUnique___redArg(v_inst_659_, v_inst_660_, v_data_661_, v_a_662_, v_a_663_, v_a_664_, v_a_665_);
v_res_667_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_667_, 0, _res.v0);
}
lean_dec(v_a_665_);
lean_dec_ref(v_a_664_);
lean_dec(v_a_663_);
lean_dec_ref(v_a_662_);
return v_res_667_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_countUnique(lean_object* v_00_u03b1_668_, lean_object* v_inst_669_, lean_object* v_inst_670_, lean_object* v_inst_671_, lean_object* v_data_672_, lean_object* v_a_673_, lean_object* v_a_674_, lean_object* v_a_675_, lean_object* v_a_676_){
_start:
{
return l_Lean_Compiler_LCNF_Probe_countUnique___redArg(v_inst_670_, v_inst_671_, v_data_672_, v_a_673_, v_a_674_, v_a_675_, v_a_676_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUnique___boxed(lean_object* v_00_u03b1_680_, lean_object* v_inst_681_, lean_object* v_inst_682_, lean_object* v_inst_683_, lean_object* v_data_684_, lean_object* v_a_685_, lean_object* v_a_686_, lean_object* v_a_687_, lean_object* v_a_688_, lean_object* v_a_689_){
_start:
{
lean_object* v_res_690_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_countUnique(v_00_u03b1_680_, v_inst_681_, v_inst_682_, v_inst_683_, v_data_684_, v_a_685_, v_a_686_, v_a_687_, v_a_688_);
v_res_690_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_690_, 0, _res.v0);
}
lean_dec(v_a_688_);
lean_dec_ref(v_a_687_);
lean_dec(v_a_686_);
lean_dec_ref(v_a_685_);
lean_dec_ref(v_inst_681_);
return v_res_690_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg___lam__0(lean_object* v_l_691_, lean_object* v_r_692_){
_start:
{
lean_object* v_snd_693_; lean_object* v_snd_694_; uint8_t v___x_695_; 
v_snd_693_ = lean_ctor_get(v_l_691_, 1);
v_snd_694_ = lean_ctor_get(v_r_692_, 1);
v___x_695_ = lean_nat_dec_lt(v_snd_693_, v_snd_694_);
return v___x_695_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg___lam__0___boxed(lean_object* v_l_696_, lean_object* v_r_697_){
_start:
{
uint8_t v_res_698_; lean_object* v_r_699_; 
v_res_698_ = l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg___lam__0(v_l_696_, v_r_697_);
lean_dec_ref(v_r_697_);
lean_dec_ref(v_l_696_);
v_r_699_ = lean_box(v_res_698_);
return v_r_699_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg(lean_object* v_inst_701_, lean_object* v_inst_702_, lean_object* v_a_703_, lean_object* v_a_704_, lean_object* v_a_705_, lean_object* v_a_706_, lean_object* v_a_707_){
_start:
{
lean_object* v___f_709_; lean_object* v___y_710_; uint8_t v___y_711_; 
v___f_709_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg___closed__0));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_countUnique___redArg(v_inst_701_, v_inst_702_, v_a_703_, v_a_704_, v_a_705_, v_a_706_, v_a_707_);
v___y_710_ = _res.v0;
v___y_711_ = _res.v1;
}
if (v___y_711_ == 0)
{
lean_object* v___x_712_; lean_object* v___y_714_; lean_object* v___y_715_; lean_object* v___x_725_; uint8_t v___x_726_; 
v___x_712_ = lean_array_get_size(v___y_710_);
v___x_725_ = lean_unsigned_to_nat(0u);
v___x_726_ = lean_nat_dec_eq(v___x_712_, v___x_725_);
if (v___x_726_ == 0)
{
lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___y_730_; uint8_t v___x_732_; 
v___x_727_ = lean_unsigned_to_nat(1u);
v___x_728_ = lean_nat_sub(v___x_712_, v___x_727_);
v___x_732_ = lean_nat_dec_le(v___x_725_, v___x_728_);
if (v___x_732_ == 0)
{
lean_inc(v___x_728_);
v___y_730_ = v___x_728_;
goto v___jp_729_;
}
else
{
v___y_730_ = v___x_725_;
goto v___jp_729_;
}
v___jp_729_:
{
uint8_t v___x_731_; 
v___x_731_ = lean_nat_dec_le(v___y_730_, v___x_728_);
if (v___x_731_ == 0)
{
lean_dec(v___x_728_);
lean_inc(v___y_730_);
v___y_714_ = v___y_730_;
v___y_715_ = v___y_730_;
goto v___jp_713_;
}
else
{
v___y_714_ = v___y_730_;
v___y_715_ = v___x_728_;
goto v___jp_713_;
}
}
}
else
{
struct lean_results_1 _res = {v___y_710_, v___y_711_};
return _res;
}
v___jp_713_:
{
size_t v___x_716_; lean_object* v___x_717_; uint8_t v___x_718_; 
v___x_716_ = lean_usize_of_nat(v___x_712_);
v___x_717_ = lean_usize_to_nat(v___x_716_);
v___x_718_ = lean_nat_dec_eq(v___x_717_, v___x_712_);
lean_dec(v___x_717_);
if (v___x_718_ == 0)
{
lean_object* v___x_719_; uint8_t v_tag_720_; 
v___x_719_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_709_, v___x_712_, v___y_710_, v___y_714_, v___y_715_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_715_);
v_tag_720_ = 0;
struct lean_results_1 _res = {v___x_719_, v_tag_720_};
return _res;
}
else
{
size_t v_lo_721_; size_t v_hi_722_; lean_object* v___x_723_; uint8_t v_tag_724_; 
v_lo_721_ = lean_usize_of_nat(v___y_714_);
lean_dec(v___y_714_);
v_hi_722_ = lean_usize_of_nat(v___y_715_);
lean_dec(v___y_715_);
v___x_723_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_box(0), v___f_709_, v___x_712_, v___y_710_, v_lo_721_, v_hi_722_, v_lo_721_, v_lo_721_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
v_tag_724_ = 0;
struct lean_results_1 _res = {v___x_723_, v_tag_724_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_710_, v___y_711_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg___boxed(lean_object* v_inst_733_, lean_object* v_inst_734_, lean_object* v_a_735_, lean_object* v_a_736_, lean_object* v_a_737_, lean_object* v_a_738_, lean_object* v_a_739_, lean_object* v_a_740_){
_start:
{
lean_object* v_res_741_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg(v_inst_733_, v_inst_734_, v_a_735_, v_a_736_, v_a_737_, v_a_738_, v_a_739_);
v_res_741_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_741_, 0, _res.v0);
}
lean_dec(v_a_739_);
lean_dec_ref(v_a_738_);
lean_dec(v_a_737_);
lean_dec_ref(v_a_736_);
return v_res_741_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_countUniqueSorted(lean_object* v_00_u03b1_742_, lean_object* v_inst_743_, lean_object* v_inst_744_, lean_object* v_inst_745_, lean_object* v_inst_746_, lean_object* v_a_747_, lean_object* v_a_748_, lean_object* v_a_749_, lean_object* v_a_750_, lean_object* v_a_751_){
_start:
{
lean_object* v___f_753_; lean_object* v___y_754_; uint8_t v___y_755_; 
v___f_753_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_countUniqueSorted___redArg___closed__0));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_countUnique___redArg(v_inst_744_, v_inst_745_, v_a_747_, v_a_748_, v_a_749_, v_a_750_, v_a_751_);
v___y_754_ = _res.v0;
v___y_755_ = _res.v1;
}
if (v___y_755_ == 0)
{
lean_object* v___x_756_; lean_object* v___y_758_; lean_object* v___y_759_; lean_object* v___x_769_; uint8_t v___x_770_; 
v___x_756_ = lean_array_get_size(v___y_754_);
v___x_769_ = lean_unsigned_to_nat(0u);
v___x_770_ = lean_nat_dec_eq(v___x_756_, v___x_769_);
if (v___x_770_ == 0)
{
lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___y_774_; uint8_t v___x_776_; 
v___x_771_ = lean_unsigned_to_nat(1u);
v___x_772_ = lean_nat_sub(v___x_756_, v___x_771_);
v___x_776_ = lean_nat_dec_le(v___x_769_, v___x_772_);
if (v___x_776_ == 0)
{
lean_inc(v___x_772_);
v___y_774_ = v___x_772_;
goto v___jp_773_;
}
else
{
v___y_774_ = v___x_769_;
goto v___jp_773_;
}
v___jp_773_:
{
uint8_t v___x_775_; 
v___x_775_ = lean_nat_dec_le(v___y_774_, v___x_772_);
if (v___x_775_ == 0)
{
lean_dec(v___x_772_);
lean_inc(v___y_774_);
v___y_758_ = v___y_774_;
v___y_759_ = v___y_774_;
goto v___jp_757_;
}
else
{
v___y_758_ = v___y_774_;
v___y_759_ = v___x_772_;
goto v___jp_757_;
}
}
}
else
{
struct lean_results_1 _res = {v___y_754_, v___y_755_};
return _res;
}
v___jp_757_:
{
size_t v___x_760_; lean_object* v___x_761_; uint8_t v___x_762_; 
v___x_760_ = lean_usize_of_nat(v___x_756_);
v___x_761_ = lean_usize_to_nat(v___x_760_);
v___x_762_ = lean_nat_dec_eq(v___x_761_, v___x_756_);
lean_dec(v___x_761_);
if (v___x_762_ == 0)
{
lean_object* v___x_763_; uint8_t v_tag_764_; 
v___x_763_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_753_, v___x_756_, v___y_754_, v___y_758_, v___y_759_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_759_);
v_tag_764_ = 0;
struct lean_results_1 _res = {v___x_763_, v_tag_764_};
return _res;
}
else
{
size_t v_lo_765_; size_t v_hi_766_; lean_object* v___x_767_; uint8_t v_tag_768_; 
v_lo_765_ = lean_usize_of_nat(v___y_758_);
lean_dec(v___y_758_);
v_hi_766_ = lean_usize_of_nat(v___y_759_);
lean_dec(v___y_759_);
v___x_767_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_box(0), v___f_753_, v___x_756_, v___y_754_, v_lo_765_, v_hi_766_, v_lo_765_, v_lo_765_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
v_tag_768_ = 0;
struct lean_results_1 _res = {v___x_767_, v_tag_768_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_754_, v___y_755_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_countUniqueSorted___boxed(lean_object* v_00_u03b1_777_, lean_object* v_inst_778_, lean_object* v_inst_779_, lean_object* v_inst_780_, lean_object* v_inst_781_, lean_object* v_a_782_, lean_object* v_a_783_, lean_object* v_a_784_, lean_object* v_a_785_, lean_object* v_a_786_, lean_object* v_a_787_){
_start:
{
lean_object* v_res_788_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_countUniqueSorted(v_00_u03b1_777_, v_inst_778_, v_inst_779_, v_inst_780_, v_inst_781_, v_a_782_, v_a_783_, v_a_784_, v_a_785_, v_a_786_);
v_res_788_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_788_, 0, _res.v0);
}
lean_dec(v_a_786_);
lean_dec_ref(v_a_785_);
lean_dec(v_a_784_);
lean_dec_ref(v_a_783_);
lean_dec(v_inst_781_);
lean_dec_ref(v_inst_778_);
return v_res_788_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go(uint8_t v_pu_789_, lean_object* v_c_790_, lean_object* v_a_791_, lean_object* v_a_792_, lean_object* v_a_793_, lean_object* v_a_794_, lean_object* v_a_795_){
_start:
{
switch(lean_ptr_tag(v_c_790_))
{
case 0:
{
lean_object* v_decl_797_; lean_object* v_k_798_; lean_object* v___x_799_; lean_object* v_value_800_; lean_object* v___x_801_; lean_object* v___x_802_; 
v_decl_797_ = lean_ctor_get(v_c_790_, 0);
lean_inc_ref(v_decl_797_);
v_k_798_ = lean_ctor_get(v_c_790_, 1);
lean_inc_ref(v_k_798_);
lean_dec_ref_known(v_c_790_, 2);
v___x_799_ = lean_st_ref_take(v_a_791_);
v_value_800_ = lean_ctor_get(v_decl_797_, 3);
lean_inc(v_value_800_);
lean_dec_ref(v_decl_797_);
v___x_801_ = lean_array_push(v___x_799_, v_value_800_);
v___x_802_ = lean_st_ref_put(v_a_791_, v___x_801_);
v_c_790_ = v_k_798_;
goto _start;
}
case 1:
{
lean_object* v_decl_805_; lean_object* v_k_806_; lean_object* v_value_807_; lean_object* v___y_808_; uint8_t v___y_809_; 
v_decl_805_ = lean_ctor_get(v_c_790_, 0);
lean_inc_ref(v_decl_805_);
v_k_806_ = lean_ctor_get(v_c_790_, 1);
lean_inc_ref(v_k_806_);
lean_dec_ref_known(v_c_790_, 2);
v_value_807_ = lean_ctor_get(v_decl_805_, 4);
lean_inc_ref(v_value_807_);
lean_dec_ref(v_decl_805_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go(v_pu_789_, v_value_807_, v_a_791_, v_a_792_, v_a_793_, v_a_794_, v_a_795_);
v___y_808_ = _res.v0;
v___y_809_ = _res.v1;
}
if (v___y_809_ == 0)
{
lean_dec(v___y_808_);
v_c_790_ = v_k_806_;
goto _start;
}
else
{
lean_dec_ref(v_k_806_);
struct lean_results_1 _res = {v___y_808_, v___y_809_};
return _res;
}
}
case 2:
{
lean_object* v_decl_812_; lean_object* v_k_813_; lean_object* v_value_814_; lean_object* v___y_815_; uint8_t v___y_816_; 
v_decl_812_ = lean_ctor_get(v_c_790_, 0);
lean_inc_ref(v_decl_812_);
v_k_813_ = lean_ctor_get(v_c_790_, 1);
lean_inc_ref(v_k_813_);
lean_dec_ref_known(v_c_790_, 2);
v_value_814_ = lean_ctor_get(v_decl_812_, 4);
lean_inc_ref(v_value_814_);
lean_dec_ref(v_decl_812_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go(v_pu_789_, v_value_814_, v_a_791_, v_a_792_, v_a_793_, v_a_794_, v_a_795_);
v___y_815_ = _res.v0;
v___y_816_ = _res.v1;
}
if (v___y_816_ == 0)
{
lean_dec(v___y_815_);
v_c_790_ = v_k_813_;
goto _start;
}
else
{
lean_dec_ref(v_k_813_);
struct lean_results_1 _res = {v___y_815_, v___y_816_};
return _res;
}
}
case 4:
{
lean_object* v_cases_819_; lean_object* v_alts_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; uint8_t v___x_824_; 
v_cases_819_ = lean_ctor_get(v_c_790_, 0);
lean_inc_ref(v_cases_819_);
lean_dec_ref_known(v_c_790_, 1);
v_alts_820_ = lean_ctor_get(v_cases_819_, 3);
lean_inc_ref(v_alts_820_);
lean_dec_ref(v_cases_819_);
v___x_821_ = lean_unsigned_to_nat(0u);
v___x_822_ = lean_array_get_size(v_alts_820_);
v___x_823_ = lean_box(0);
v___x_824_ = lean_nat_dec_lt(v___x_821_, v___x_822_);
if (v___x_824_ == 0)
{
uint8_t v_tag_825_; 
lean_dec_ref(v_alts_820_);
v_tag_825_ = 0;
struct lean_results_1 _res = {v___x_823_, v_tag_825_};
return _res;
}
else
{
size_t v___x_826_; size_t v___x_827_; lean_object* v___y_828_; uint8_t v___y_829_; 
v___x_826_ = ((size_t)0ULL);
v___x_827_ = lean_usize_of_nat(v___x_822_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go_spec__0(v_pu_789_, v_alts_820_, v___x_826_, v___x_827_, v___x_823_, v_a_791_, v_a_792_, v_a_793_, v_a_794_, v_a_795_);
v___y_828_ = _res.v0;
v___y_829_ = _res.v1;
}
lean_dec_ref(v_alts_820_);
struct lean_results_1 _res = {v___y_828_, v___y_829_};
return _res;
}
}
case 7:
{
lean_object* v_k_830_; 
v_k_830_ = lean_ctor_get(v_c_790_, 3);
lean_inc_ref(v_k_830_);
lean_dec_ref_known(v_c_790_, 4);
v_c_790_ = v_k_830_;
goto _start;
}
case 8:
{
lean_object* v_k_833_; 
v_k_833_ = lean_ctor_get(v_c_790_, 3);
lean_inc_ref(v_k_833_);
lean_dec_ref_known(v_c_790_, 4);
v_c_790_ = v_k_833_;
goto _start;
}
case 9:
{
lean_object* v_k_836_; 
v_k_836_ = lean_ctor_get(v_c_790_, 5);
lean_inc_ref(v_k_836_);
lean_dec_ref_known(v_c_790_, 6);
v_c_790_ = v_k_836_;
goto _start;
}
case 10:
{
lean_object* v_k_839_; 
v_k_839_ = lean_ctor_get(v_c_790_, 2);
lean_inc_ref(v_k_839_);
lean_dec_ref_known(v_c_790_, 3);
v_c_790_ = v_k_839_;
goto _start;
}
case 11:
{
lean_object* v_k_842_; 
v_k_842_ = lean_ctor_get(v_c_790_, 2);
lean_inc_ref(v_k_842_);
lean_dec_ref_known(v_c_790_, 3);
v_c_790_ = v_k_842_;
goto _start;
}
case 12:
{
lean_object* v_k_845_; 
v_k_845_ = lean_ctor_get(v_c_790_, 3);
lean_inc_ref(v_k_845_);
lean_dec_ref_known(v_c_790_, 4);
v_c_790_ = v_k_845_;
goto _start;
}
case 13:
{
lean_object* v_k_848_; 
v_k_848_ = lean_ctor_get(v_c_790_, 1);
lean_inc_ref(v_k_848_);
lean_dec_ref_known(v_c_790_, 2);
v_c_790_ = v_k_848_;
goto _start;
}
case 14:
{
lean_object* v_k_851_; 
v_k_851_ = lean_ctor_get(v_c_790_, 3);
lean_inc_ref(v_k_851_);
lean_dec_ref_known(v_c_790_, 4);
v_c_790_ = v_k_851_;
goto _start;
}
default: 
{
lean_object* v___x_854_; uint8_t v_tag_855_; 
lean_dec_ref(v_c_790_);
v___x_854_ = lean_box(0);
v_tag_855_ = 0;
struct lean_results_1 _res = {v___x_854_, v_tag_855_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go_spec__0(uint8_t v_pu_856_, lean_object* v_as_857_, size_t v_i_858_, size_t v_stop_859_, lean_object* v_b_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_){
_start:
{
lean_object* v___y_868_; uint8_t v___x_875_; 
v___x_875_ = lean_usize_dec_eq(v_i_858_, v_stop_859_);
if (v___x_875_ == 0)
{
lean_object* v___x_876_; 
v___x_876_ = lean_array_uget_borrowed(v_as_857_, v_i_858_);
switch(lean_obj_tag(v___x_876_))
{
case 0:
{
lean_object* v_code_877_; 
v_code_877_ = lean_ctor_get(v___x_876_, 2);
lean_inc_ref(v_code_877_);
v___y_868_ = v_code_877_;
goto v___jp_867_;
}
case 1:
{
lean_object* v_code_878_; 
v_code_878_ = lean_ctor_get(v___x_876_, 1);
lean_inc_ref(v_code_878_);
v___y_868_ = v_code_878_;
goto v___jp_867_;
}
case 2:
{
lean_object* v_code_879_; 
v_code_879_ = lean_ctor_get(v___x_876_, 0);
lean_inc_ref(v_code_879_);
v___y_868_ = v_code_879_;
goto v___jp_867_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_880_; 
v_tag_880_ = 0;
struct lean_results_1 _res = {v_b_860_, v_tag_880_};
return _res;
}
v___jp_867_:
{
lean_object* v___y_869_; uint8_t v___y_870_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go(v_pu_856_, v___y_868_, v___y_861_, v___y_862_, v___y_863_, v___y_864_, v___y_865_);
v___y_869_ = _res.v0;
v___y_870_ = _res.v1;
}
if (v___y_870_ == 0)
{
size_t v___x_871_; size_t v___x_872_; 
v___x_871_ = ((size_t)1ULL);
v___x_872_ = lean_usize_add(v_i_858_, v___x_871_);
v_i_858_ = v___x_872_;
v_b_860_ = v___y_869_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_869_, v___y_870_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go_spec__0___boxed(lean_object* v_pu_881_, lean_object* v_as_882_, lean_object* v_i_883_, lean_object* v_stop_884_, lean_object* v_b_885_, lean_object* v___y_886_, lean_object* v___y_887_, lean_object* v___y_888_, lean_object* v___y_889_, lean_object* v___y_890_, lean_object* v___y_891_){
_start:
{
uint8_t v_pu_boxed_892_; size_t v_i_boxed_893_; size_t v_stop_boxed_894_; lean_object* v_res_895_; 
v_pu_boxed_892_ = lean_unbox(v_pu_881_);
v_i_boxed_893_ = lean_unbox_usize(v_i_883_);
lean_dec(v_i_883_);
v_stop_boxed_894_ = lean_unbox_usize(v_stop_884_);
lean_dec(v_stop_884_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go_spec__0(v_pu_boxed_892_, v_as_882_, v_i_boxed_893_, v_stop_boxed_894_, v_b_885_, v___y_886_, v___y_887_, v___y_888_, v___y_889_, v___y_890_);
v_res_895_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_895_, 0, _res.v0);
}
lean_dec(v___y_890_);
lean_dec_ref(v___y_889_);
lean_dec(v___y_888_);
lean_dec_ref(v___y_887_);
lean_dec(v___y_886_);
lean_dec_ref(v_as_882_);
return v_res_895_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go___boxed(lean_object* v_pu_896_, lean_object* v_c_897_, lean_object* v_a_898_, lean_object* v_a_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_, lean_object* v_a_903_){
_start:
{
uint8_t v_pu_boxed_904_; lean_object* v_res_905_; 
v_pu_boxed_904_ = lean_unbox(v_pu_896_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go(v_pu_boxed_904_, v_c_897_, v_a_898_, v_a_899_, v_a_900_, v_a_901_, v_a_902_);
v_res_905_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_905_, 0, _res.v0);
}
lean_dec(v_a_902_);
lean_dec_ref(v_a_901_);
lean_dec(v_a_900_);
lean_dec_ref(v_a_899_);
lean_dec(v_a_898_);
return v_res_905_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0___redArg(lean_object* v_f_906_, lean_object* v_v_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_){
_start:
{
if (lean_ptr_tag(v_v_907_) == 0)
{
lean_object* v_code_914_; lean_object* v___x_915_; 
v_code_914_ = lean_ctor_get(v_v_907_, 0);
lean_inc_ref(v_code_914_);
lean_dec_ref_known(v_v_907_, 1);
lean_inc(v___y_912_);
lean_inc_ref(v___y_911_);
lean_inc(v___y_910_);
lean_inc_ref(v___y_909_);
lean_inc(v___y_908_);
v___x_915_ = lean_apply_7(v_f_906_, v_code_914_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_915_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_915_);
lean_dec_ref(v___x_915_);
return _res;
}
else
{
lean_object* v___x_916_; uint8_t v_tag_917_; 
lean_dec_ref_known(v_v_907_, 1);
lean_dec_ref(v_f_906_);
v___x_916_ = lean_box(0);
v_tag_917_ = 0;
struct lean_results_1 _res = {v___x_916_, v_tag_917_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0___redArg___boxed(lean_object* v_f_918_, lean_object* v_v_919_, lean_object* v___y_920_, lean_object* v___y_921_, lean_object* v___y_922_, lean_object* v___y_923_, lean_object* v___y_924_, lean_object* v___y_925_){
_start:
{
lean_object* v_res_926_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0___redArg(v_f_918_, v_v_919_, v___y_920_, v___y_921_, v___y_922_, v___y_923_, v___y_924_);
v_res_926_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_926_, 0, _res.v0);
}
lean_dec(v___y_924_);
lean_dec_ref(v___y_923_);
lean_dec(v___y_922_);
lean_dec_ref(v___y_921_);
lean_dec(v___y_920_);
return v_res_926_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0(uint8_t v_pu_927_, lean_object* v_f_928_, lean_object* v_v_929_, lean_object* v___y_930_, lean_object* v___y_931_, lean_object* v___y_932_, lean_object* v___y_933_, lean_object* v___y_934_){
_start:
{
return l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0___redArg(v_f_928_, v_v_929_, v___y_930_, v___y_931_, v___y_932_, v___y_933_, v___y_934_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0___boxed(lean_object* v_pu_938_, lean_object* v_f_939_, lean_object* v_v_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_){
_start:
{
uint8_t v_pu_boxed_947_; lean_object* v_res_948_; 
v_pu_boxed_947_ = lean_unbox(v_pu_938_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0(v_pu_boxed_947_, v_f_939_, v_v_940_, v___y_941_, v___y_942_, v___y_943_, v___y_944_, v___y_945_);
v_res_948_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_948_, 0, _res.v0);
}
lean_dec(v___y_945_);
lean_dec_ref(v___y_944_);
lean_dec(v___y_943_);
lean_dec_ref(v___y_942_);
lean_dec(v___y_941_);
return v_res_948_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__1(uint8_t v_pu_949_, lean_object* v_as_950_, size_t v_i_951_, size_t v_stop_952_, lean_object* v_b_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_, lean_object* v___y_957_, lean_object* v___y_958_){
_start:
{
uint8_t v___x_960_; 
v___x_960_ = lean_usize_dec_eq(v_i_951_, v_stop_952_);
if (v___x_960_ == 0)
{
lean_object* v___x_961_; lean_object* v_value_962_; lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___y_965_; uint8_t v___y_966_; 
v___x_961_ = lean_array_uget_borrowed(v_as_950_, v_i_951_);
v_value_962_ = lean_ctor_get(v___x_961_, 1);
v___x_963_ = lean_box(v_pu_949_);
v___x_964_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_go___boxed), 8, 1);
lean_closure_set(v___x_964_, 0, v___x_963_);
lean_inc_ref(v_value_962_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__0___redArg(v___x_964_, v_value_962_, v___y_954_, v___y_955_, v___y_956_, v___y_957_, v___y_958_);
v___y_965_ = _res.v0;
v___y_966_ = _res.v1;
}
if (v___y_966_ == 0)
{
size_t v___x_967_; size_t v___x_968_; 
v___x_967_ = ((size_t)1ULL);
v___x_968_ = lean_usize_add(v_i_951_, v___x_967_);
v_i_951_ = v___x_968_;
v_b_953_ = v___y_965_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_965_, v___y_966_};
return _res;
}
}
else
{
uint8_t v_tag_971_; 
v_tag_971_ = 0;
struct lean_results_1 _res = {v_b_953_, v_tag_971_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__1___boxed(lean_object* v_pu_972_, lean_object* v_as_973_, lean_object* v_i_974_, lean_object* v_stop_975_, lean_object* v_b_976_, lean_object* v___y_977_, lean_object* v___y_978_, lean_object* v___y_979_, lean_object* v___y_980_, lean_object* v___y_981_, lean_object* v___y_982_){
_start:
{
uint8_t v_pu_boxed_983_; size_t v_i_boxed_984_; size_t v_stop_boxed_985_; lean_object* v_res_986_; 
v_pu_boxed_983_ = lean_unbox(v_pu_972_);
v_i_boxed_984_ = lean_unbox_usize(v_i_974_);
lean_dec(v_i_974_);
v_stop_boxed_985_ = lean_unbox_usize(v_stop_975_);
lean_dec(v_stop_975_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__1(v_pu_boxed_983_, v_as_973_, v_i_boxed_984_, v_stop_boxed_985_, v_b_976_, v___y_977_, v___y_978_, v___y_979_, v___y_980_, v___y_981_);
v_res_986_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_986_, 0, _res.v0);
}
lean_dec(v___y_981_);
lean_dec_ref(v___y_980_);
lean_dec(v___y_979_);
lean_dec_ref(v___y_978_);
lean_dec(v___y_977_);
lean_dec_ref(v_as_973_);
return v_res_986_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start(uint8_t v_pu_987_, lean_object* v_decls_988_, lean_object* v_a_989_, lean_object* v_a_990_, lean_object* v_a_991_, lean_object* v_a_992_, lean_object* v_a_993_){
_start:
{
lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; uint8_t v___x_998_; 
v___x_995_ = lean_unsigned_to_nat(0u);
v___x_996_ = lean_array_get_size(v_decls_988_);
v___x_997_ = lean_box(0);
v___x_998_ = lean_nat_dec_lt(v___x_995_, v___x_996_);
if (v___x_998_ == 0)
{
uint8_t v_tag_999_; 
v_tag_999_ = 0;
struct lean_results_1 _res = {v___x_997_, v_tag_999_};
return _res;
}
else
{
size_t v___x_1000_; size_t v___x_1001_; 
v___x_1000_ = ((size_t)0ULL);
v___x_1001_ = lean_usize_of_nat(v___x_996_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start_spec__1(v_pu_987_, v_decls_988_, v___x_1000_, v___x_1001_, v___x_997_, v_a_989_, v_a_990_, v_a_991_, v_a_992_, v_a_993_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start___boxed(lean_object* v_pu_1004_, lean_object* v_decls_1005_, lean_object* v_a_1006_, lean_object* v_a_1007_, lean_object* v_a_1008_, lean_object* v_a_1009_, lean_object* v_a_1010_, lean_object* v_a_1011_){
_start:
{
uint8_t v_pu_boxed_1012_; lean_object* v_res_1013_; 
v_pu_boxed_1012_ = lean_unbox(v_pu_1004_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start(v_pu_boxed_1012_, v_decls_1005_, v_a_1006_, v_a_1007_, v_a_1008_, v_a_1009_, v_a_1010_);
v_res_1013_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1013_, 0, _res.v0);
}
lean_dec(v_a_1010_);
lean_dec_ref(v_a_1009_);
lean_dec(v_a_1008_);
lean_dec_ref(v_a_1007_);
lean_dec(v_a_1006_);
lean_dec_ref(v_decls_1005_);
return v_res_1013_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_getLetValues(uint8_t v_pu_1016_, lean_object* v_decls_1017_, lean_object* v_a_1018_, lean_object* v_a_1019_, lean_object* v_a_1020_, lean_object* v_a_1021_){
_start:
{
lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___y_1025_; uint8_t v___y_1026_; 
v___x_1023_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_getLetValues___closed__0));
v___x_1024_ = lean_st_mk_ref(v___x_1023_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getLetValues_start(v_pu_1016_, v_decls_1017_, v___x_1024_, v_a_1018_, v_a_1019_, v_a_1020_, v_a_1021_);
v___y_1025_ = _res.v0;
v___y_1026_ = _res.v1;
}
if (v___y_1026_ == 0)
{
lean_object* v___x_1027_; uint8_t v_tag_1028_; 
lean_dec(v___y_1025_);
v___x_1027_ = lean_st_ref_get(v___x_1024_);
lean_dec(v___x_1024_);
v_tag_1028_ = 0;
struct lean_results_1 _res = {v___x_1027_, v_tag_1028_};
return _res;
}
else
{
uint8_t v_tag_1029_; 
lean_dec(v___x_1024_);
v_tag_1029_ = 1;
struct lean_results_1 _res = {v___y_1025_, v_tag_1029_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_getLetValues___boxed(lean_object* v_pu_1030_, lean_object* v_decls_1031_, lean_object* v_a_1032_, lean_object* v_a_1033_, lean_object* v_a_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_){
_start:
{
uint8_t v_pu_boxed_1037_; lean_object* v_res_1038_; 
v_pu_boxed_1037_ = lean_unbox(v_pu_1030_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_getLetValues(v_pu_boxed_1037_, v_decls_1031_, v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_);
v_res_1038_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1038_, 0, _res.v0);
}
lean_dec(v_a_1035_);
lean_dec_ref(v_a_1034_);
lean_dec(v_a_1033_);
lean_dec_ref(v_a_1032_);
lean_dec_ref(v_decls_1031_);
return v_res_1038_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go(uint8_t v_pu_1039_, lean_object* v_code_1040_, lean_object* v_a_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_, lean_object* v_a_1044_, lean_object* v_a_1045_){
_start:
{
switch(lean_ptr_tag(v_code_1040_))
{
case 0:
{
lean_object* v_k_1047_; 
v_k_1047_ = lean_ctor_get(v_code_1040_, 1);
lean_inc_ref(v_k_1047_);
lean_dec_ref_known(v_code_1040_, 2);
v_code_1040_ = v_k_1047_;
goto _start;
}
case 1:
{
lean_object* v_decl_1050_; lean_object* v_k_1051_; lean_object* v_value_1052_; lean_object* v___y_1053_; uint8_t v___y_1054_; 
v_decl_1050_ = lean_ctor_get(v_code_1040_, 0);
lean_inc_ref(v_decl_1050_);
v_k_1051_ = lean_ctor_get(v_code_1040_, 1);
lean_inc_ref(v_k_1051_);
lean_dec_ref_known(v_code_1040_, 2);
v_value_1052_ = lean_ctor_get(v_decl_1050_, 4);
lean_inc_ref(v_value_1052_);
lean_dec_ref(v_decl_1050_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go(v_pu_1039_, v_value_1052_, v_a_1041_, v_a_1042_, v_a_1043_, v_a_1044_, v_a_1045_);
v___y_1053_ = _res.v0;
v___y_1054_ = _res.v1;
}
if (v___y_1054_ == 0)
{
lean_dec(v___y_1053_);
v_code_1040_ = v_k_1051_;
goto _start;
}
else
{
lean_dec_ref(v_k_1051_);
struct lean_results_1 _res = {v___y_1053_, v___y_1054_};
return _res;
}
}
case 2:
{
lean_object* v_decl_1057_; lean_object* v_k_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v_value_1062_; lean_object* v___y_1063_; uint8_t v___y_1064_; 
v_decl_1057_ = lean_ctor_get(v_code_1040_, 0);
lean_inc_ref_n(v_decl_1057_, 2);
v_k_1058_ = lean_ctor_get(v_code_1040_, 1);
lean_inc_ref(v_k_1058_);
lean_dec_ref_known(v_code_1040_, 2);
v___x_1059_ = lean_st_ref_take(v_a_1041_);
v___x_1060_ = lean_array_push(v___x_1059_, v_decl_1057_);
v___x_1061_ = lean_st_ref_put(v_a_1041_, v___x_1060_);
v_value_1062_ = lean_ctor_get(v_decl_1057_, 4);
lean_inc_ref(v_value_1062_);
lean_dec_ref(v_decl_1057_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go(v_pu_1039_, v_value_1062_, v_a_1041_, v_a_1042_, v_a_1043_, v_a_1044_, v_a_1045_);
v___y_1063_ = _res.v0;
v___y_1064_ = _res.v1;
}
if (v___y_1064_ == 0)
{
lean_dec(v___y_1063_);
v_code_1040_ = v_k_1058_;
goto _start;
}
else
{
lean_dec_ref(v_k_1058_);
struct lean_results_1 _res = {v___y_1063_, v___y_1064_};
return _res;
}
}
case 4:
{
lean_object* v_cases_1067_; lean_object* v_alts_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; uint8_t v___x_1072_; 
v_cases_1067_ = lean_ctor_get(v_code_1040_, 0);
lean_inc_ref(v_cases_1067_);
lean_dec_ref_known(v_code_1040_, 1);
v_alts_1068_ = lean_ctor_get(v_cases_1067_, 3);
lean_inc_ref(v_alts_1068_);
lean_dec_ref(v_cases_1067_);
v___x_1069_ = lean_unsigned_to_nat(0u);
v___x_1070_ = lean_array_get_size(v_alts_1068_);
v___x_1071_ = lean_box(0);
v___x_1072_ = lean_nat_dec_lt(v___x_1069_, v___x_1070_);
if (v___x_1072_ == 0)
{
uint8_t v_tag_1073_; 
lean_dec_ref(v_alts_1068_);
v_tag_1073_ = 0;
struct lean_results_1 _res = {v___x_1071_, v_tag_1073_};
return _res;
}
else
{
size_t v___x_1074_; size_t v___x_1075_; lean_object* v___y_1076_; uint8_t v___y_1077_; 
v___x_1074_ = ((size_t)0ULL);
v___x_1075_ = lean_usize_of_nat(v___x_1070_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go_spec__0(v_pu_1039_, v_alts_1068_, v___x_1074_, v___x_1075_, v___x_1071_, v_a_1041_, v_a_1042_, v_a_1043_, v_a_1044_, v_a_1045_);
v___y_1076_ = _res.v0;
v___y_1077_ = _res.v1;
}
lean_dec_ref(v_alts_1068_);
struct lean_results_1 _res = {v___y_1076_, v___y_1077_};
return _res;
}
}
case 7:
{
lean_object* v_k_1078_; 
v_k_1078_ = lean_ctor_get(v_code_1040_, 3);
lean_inc_ref(v_k_1078_);
lean_dec_ref_known(v_code_1040_, 4);
v_code_1040_ = v_k_1078_;
goto _start;
}
case 8:
{
lean_object* v_k_1081_; 
v_k_1081_ = lean_ctor_get(v_code_1040_, 3);
lean_inc_ref(v_k_1081_);
lean_dec_ref_known(v_code_1040_, 4);
v_code_1040_ = v_k_1081_;
goto _start;
}
case 9:
{
lean_object* v_k_1084_; 
v_k_1084_ = lean_ctor_get(v_code_1040_, 5);
lean_inc_ref(v_k_1084_);
lean_dec_ref_known(v_code_1040_, 6);
v_code_1040_ = v_k_1084_;
goto _start;
}
case 10:
{
lean_object* v_k_1087_; 
v_k_1087_ = lean_ctor_get(v_code_1040_, 2);
lean_inc_ref(v_k_1087_);
lean_dec_ref_known(v_code_1040_, 3);
v_code_1040_ = v_k_1087_;
goto _start;
}
case 11:
{
lean_object* v_k_1090_; 
v_k_1090_ = lean_ctor_get(v_code_1040_, 2);
lean_inc_ref(v_k_1090_);
lean_dec_ref_known(v_code_1040_, 3);
v_code_1040_ = v_k_1090_;
goto _start;
}
case 12:
{
lean_object* v_k_1093_; 
v_k_1093_ = lean_ctor_get(v_code_1040_, 3);
lean_inc_ref(v_k_1093_);
lean_dec_ref_known(v_code_1040_, 4);
v_code_1040_ = v_k_1093_;
goto _start;
}
case 13:
{
lean_object* v_k_1096_; 
v_k_1096_ = lean_ctor_get(v_code_1040_, 1);
lean_inc_ref(v_k_1096_);
lean_dec_ref_known(v_code_1040_, 2);
v_code_1040_ = v_k_1096_;
goto _start;
}
case 14:
{
lean_object* v_k_1099_; 
v_k_1099_ = lean_ctor_get(v_code_1040_, 3);
lean_inc_ref(v_k_1099_);
lean_dec_ref_known(v_code_1040_, 4);
v_code_1040_ = v_k_1099_;
goto _start;
}
default: 
{
lean_object* v___x_1102_; uint8_t v_tag_1103_; 
lean_dec_ref(v_code_1040_);
v___x_1102_ = lean_box(0);
v_tag_1103_ = 0;
struct lean_results_1 _res = {v___x_1102_, v_tag_1103_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go_spec__0(uint8_t v_pu_1104_, lean_object* v_as_1105_, size_t v_i_1106_, size_t v_stop_1107_, lean_object* v_b_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_){
_start:
{
lean_object* v___y_1116_; uint8_t v___x_1123_; 
v___x_1123_ = lean_usize_dec_eq(v_i_1106_, v_stop_1107_);
if (v___x_1123_ == 0)
{
lean_object* v___x_1124_; 
v___x_1124_ = lean_array_uget_borrowed(v_as_1105_, v_i_1106_);
switch(lean_obj_tag(v___x_1124_))
{
case 0:
{
lean_object* v_code_1125_; 
v_code_1125_ = lean_ctor_get(v___x_1124_, 2);
lean_inc_ref(v_code_1125_);
v___y_1116_ = v_code_1125_;
goto v___jp_1115_;
}
case 1:
{
lean_object* v_code_1126_; 
v_code_1126_ = lean_ctor_get(v___x_1124_, 1);
lean_inc_ref(v_code_1126_);
v___y_1116_ = v_code_1126_;
goto v___jp_1115_;
}
case 2:
{
lean_object* v_code_1127_; 
v_code_1127_ = lean_ctor_get(v___x_1124_, 0);
lean_inc_ref(v_code_1127_);
v___y_1116_ = v_code_1127_;
goto v___jp_1115_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_1128_; 
v_tag_1128_ = 0;
struct lean_results_1 _res = {v_b_1108_, v_tag_1128_};
return _res;
}
v___jp_1115_:
{
lean_object* v___y_1117_; uint8_t v___y_1118_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go(v_pu_1104_, v___y_1116_, v___y_1109_, v___y_1110_, v___y_1111_, v___y_1112_, v___y_1113_);
v___y_1117_ = _res.v0;
v___y_1118_ = _res.v1;
}
if (v___y_1118_ == 0)
{
size_t v___x_1119_; size_t v___x_1120_; 
v___x_1119_ = ((size_t)1ULL);
v___x_1120_ = lean_usize_add(v_i_1106_, v___x_1119_);
v_i_1106_ = v___x_1120_;
v_b_1108_ = v___y_1117_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1117_, v___y_1118_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go_spec__0___boxed(lean_object* v_pu_1129_, lean_object* v_as_1130_, lean_object* v_i_1131_, lean_object* v_stop_1132_, lean_object* v_b_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_){
_start:
{
uint8_t v_pu_boxed_1140_; size_t v_i_boxed_1141_; size_t v_stop_boxed_1142_; lean_object* v_res_1143_; 
v_pu_boxed_1140_ = lean_unbox(v_pu_1129_);
v_i_boxed_1141_ = lean_unbox_usize(v_i_1131_);
lean_dec(v_i_1131_);
v_stop_boxed_1142_ = lean_unbox_usize(v_stop_1132_);
lean_dec(v_stop_1132_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go_spec__0(v_pu_boxed_1140_, v_as_1130_, v_i_boxed_1141_, v_stop_boxed_1142_, v_b_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_);
v_res_1143_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1143_, 0, _res.v0);
}
lean_dec(v___y_1138_);
lean_dec_ref(v___y_1137_);
lean_dec(v___y_1136_);
lean_dec_ref(v___y_1135_);
lean_dec(v___y_1134_);
lean_dec_ref(v_as_1130_);
return v_res_1143_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go___boxed(lean_object* v_pu_1144_, lean_object* v_code_1145_, lean_object* v_a_1146_, lean_object* v_a_1147_, lean_object* v_a_1148_, lean_object* v_a_1149_, lean_object* v_a_1150_, lean_object* v_a_1151_){
_start:
{
uint8_t v_pu_boxed_1152_; lean_object* v_res_1153_; 
v_pu_boxed_1152_ = lean_unbox(v_pu_1144_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go(v_pu_boxed_1152_, v_code_1145_, v_a_1146_, v_a_1147_, v_a_1148_, v_a_1149_, v_a_1150_);
v_res_1153_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1153_, 0, _res.v0);
}
lean_dec(v_a_1150_);
lean_dec_ref(v_a_1149_);
lean_dec(v_a_1148_);
lean_dec_ref(v_a_1147_);
lean_dec(v_a_1146_);
return v_res_1153_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0___redArg(lean_object* v_f_1154_, lean_object* v_v_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_){
_start:
{
if (lean_ptr_tag(v_v_1155_) == 0)
{
lean_object* v_code_1162_; lean_object* v___x_1163_; 
v_code_1162_ = lean_ctor_get(v_v_1155_, 0);
lean_inc_ref(v_code_1162_);
lean_dec_ref_known(v_v_1155_, 1);
lean_inc(v___y_1160_);
lean_inc_ref(v___y_1159_);
lean_inc(v___y_1158_);
lean_inc_ref(v___y_1157_);
lean_inc(v___y_1156_);
v___x_1163_ = lean_apply_7(v_f_1154_, v_code_1162_, v___y_1156_, v___y_1157_, v___y_1158_, v___y_1159_, v___y_1160_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1163_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1163_);
lean_dec_ref(v___x_1163_);
return _res;
}
else
{
lean_object* v___x_1164_; uint8_t v_tag_1165_; 
lean_dec_ref_known(v_v_1155_, 1);
lean_dec_ref(v_f_1154_);
v___x_1164_ = lean_box(0);
v_tag_1165_ = 0;
struct lean_results_1 _res = {v___x_1164_, v_tag_1165_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0___redArg___boxed(lean_object* v_f_1166_, lean_object* v_v_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_){
_start:
{
lean_object* v_res_1174_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0___redArg(v_f_1166_, v_v_1167_, v___y_1168_, v___y_1169_, v___y_1170_, v___y_1171_, v___y_1172_);
v_res_1174_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1174_, 0, _res.v0);
}
lean_dec(v___y_1172_);
lean_dec_ref(v___y_1171_);
lean_dec(v___y_1170_);
lean_dec_ref(v___y_1169_);
lean_dec(v___y_1168_);
return v_res_1174_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0(uint8_t v_pu_1175_, lean_object* v_f_1176_, lean_object* v_v_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_){
_start:
{
return l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0___redArg(v_f_1176_, v_v_1177_, v___y_1178_, v___y_1179_, v___y_1180_, v___y_1181_, v___y_1182_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0___boxed(lean_object* v_pu_1186_, lean_object* v_f_1187_, lean_object* v_v_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_){
_start:
{
uint8_t v_pu_boxed_1195_; lean_object* v_res_1196_; 
v_pu_boxed_1195_ = lean_unbox(v_pu_1186_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0(v_pu_boxed_1195_, v_f_1187_, v_v_1188_, v___y_1189_, v___y_1190_, v___y_1191_, v___y_1192_, v___y_1193_);
v_res_1196_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1196_, 0, _res.v0);
}
lean_dec(v___y_1193_);
lean_dec_ref(v___y_1192_);
lean_dec(v___y_1191_);
lean_dec_ref(v___y_1190_);
lean_dec(v___y_1189_);
return v_res_1196_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__1(uint8_t v_pu_1197_, lean_object* v_as_1198_, size_t v_i_1199_, size_t v_stop_1200_, lean_object* v_b_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_){
_start:
{
uint8_t v___x_1208_; 
v___x_1208_ = lean_usize_dec_eq(v_i_1199_, v_stop_1200_);
if (v___x_1208_ == 0)
{
lean_object* v___x_1209_; lean_object* v_value_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___y_1213_; uint8_t v___y_1214_; 
v___x_1209_ = lean_array_uget_borrowed(v_as_1198_, v_i_1199_);
v_value_1210_ = lean_ctor_get(v___x_1209_, 1);
v___x_1211_ = lean_box(v_pu_1197_);
v___x_1212_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_go___boxed), 8, 1);
lean_closure_set(v___x_1212_, 0, v___x_1211_);
lean_inc_ref(v_value_1210_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_forCodeM___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__0___redArg(v___x_1212_, v_value_1210_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_, v___y_1206_);
v___y_1213_ = _res.v0;
v___y_1214_ = _res.v1;
}
if (v___y_1214_ == 0)
{
size_t v___x_1215_; size_t v___x_1216_; 
v___x_1215_ = ((size_t)1ULL);
v___x_1216_ = lean_usize_add(v_i_1199_, v___x_1215_);
v_i_1199_ = v___x_1216_;
v_b_1201_ = v___y_1213_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1213_, v___y_1214_};
return _res;
}
}
else
{
uint8_t v_tag_1219_; 
v_tag_1219_ = 0;
struct lean_results_1 _res = {v_b_1201_, v_tag_1219_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__1___boxed(lean_object* v_pu_1220_, lean_object* v_as_1221_, lean_object* v_i_1222_, lean_object* v_stop_1223_, lean_object* v_b_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_){
_start:
{
uint8_t v_pu_boxed_1231_; size_t v_i_boxed_1232_; size_t v_stop_boxed_1233_; lean_object* v_res_1234_; 
v_pu_boxed_1231_ = lean_unbox(v_pu_1220_);
v_i_boxed_1232_ = lean_unbox_usize(v_i_1222_);
lean_dec(v_i_1222_);
v_stop_boxed_1233_ = lean_unbox_usize(v_stop_1223_);
lean_dec(v_stop_1223_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__1(v_pu_boxed_1231_, v_as_1221_, v_i_boxed_1232_, v_stop_boxed_1233_, v_b_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_);
v_res_1234_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1234_, 0, _res.v0);
}
lean_dec(v___y_1229_);
lean_dec_ref(v___y_1228_);
lean_dec(v___y_1227_);
lean_dec_ref(v___y_1226_);
lean_dec(v___y_1225_);
lean_dec_ref(v_as_1221_);
return v_res_1234_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start(uint8_t v_pu_1235_, lean_object* v_decls_1236_, lean_object* v_a_1237_, lean_object* v_a_1238_, lean_object* v_a_1239_, lean_object* v_a_1240_, lean_object* v_a_1241_){
_start:
{
lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; uint8_t v___x_1246_; 
v___x_1243_ = lean_unsigned_to_nat(0u);
v___x_1244_ = lean_array_get_size(v_decls_1236_);
v___x_1245_ = lean_box(0);
v___x_1246_ = lean_nat_dec_lt(v___x_1243_, v___x_1244_);
if (v___x_1246_ == 0)
{
uint8_t v_tag_1247_; 
v_tag_1247_ = 0;
struct lean_results_1 _res = {v___x_1245_, v_tag_1247_};
return _res;
}
else
{
size_t v___x_1248_; size_t v___x_1249_; 
v___x_1248_ = ((size_t)0ULL);
v___x_1249_ = lean_usize_of_nat(v___x_1244_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start_spec__1(v_pu_1235_, v_decls_1236_, v___x_1248_, v___x_1249_, v___x_1245_, v_a_1237_, v_a_1238_, v_a_1239_, v_a_1240_, v_a_1241_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start___boxed(lean_object* v_pu_1252_, lean_object* v_decls_1253_, lean_object* v_a_1254_, lean_object* v_a_1255_, lean_object* v_a_1256_, lean_object* v_a_1257_, lean_object* v_a_1258_, lean_object* v_a_1259_){
_start:
{
uint8_t v_pu_boxed_1260_; lean_object* v_res_1261_; 
v_pu_boxed_1260_ = lean_unbox(v_pu_1252_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start(v_pu_boxed_1260_, v_decls_1253_, v_a_1254_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v_res_1261_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1261_, 0, _res.v0);
}
lean_dec(v_a_1258_);
lean_dec_ref(v_a_1257_);
lean_dec(v_a_1256_);
lean_dec_ref(v_a_1255_);
lean_dec(v_a_1254_);
lean_dec_ref(v_decls_1253_);
return v_res_1261_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_getJps(uint8_t v_pu_1264_, lean_object* v_decls_1265_, lean_object* v_a_1266_, lean_object* v_a_1267_, lean_object* v_a_1268_, lean_object* v_a_1269_){
_start:
{
lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___y_1273_; uint8_t v___y_1274_; 
v___x_1271_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_getJps___closed__0));
v___x_1272_ = lean_st_mk_ref(v___x_1271_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_getJps_start(v_pu_1264_, v_decls_1265_, v___x_1272_, v_a_1266_, v_a_1267_, v_a_1268_, v_a_1269_);
v___y_1273_ = _res.v0;
v___y_1274_ = _res.v1;
}
if (v___y_1274_ == 0)
{
lean_object* v___x_1275_; uint8_t v_tag_1276_; 
lean_dec(v___y_1273_);
v___x_1275_ = lean_st_ref_get(v___x_1272_);
lean_dec(v___x_1272_);
v_tag_1276_ = 0;
struct lean_results_1 _res = {v___x_1275_, v_tag_1276_};
return _res;
}
else
{
uint8_t v_tag_1277_; 
lean_dec(v___x_1272_);
v_tag_1277_ = 1;
struct lean_results_1 _res = {v___y_1273_, v_tag_1277_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_getJps___boxed(lean_object* v_pu_1278_, lean_object* v_decls_1279_, lean_object* v_a_1280_, lean_object* v_a_1281_, lean_object* v_a_1282_, lean_object* v_a_1283_, lean_object* v_a_1284_){
_start:
{
uint8_t v_pu_boxed_1285_; lean_object* v_res_1286_; 
v_pu_boxed_1285_ = lean_unbox(v_pu_1278_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_getJps(v_pu_boxed_1285_, v_decls_1279_, v_a_1280_, v_a_1281_, v_a_1282_, v_a_1283_);
v_res_1286_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1286_, 0, _res.v0);
}
lean_dec(v_a_1283_);
lean_dec_ref(v_a_1282_);
lean_dec(v_a_1281_);
lean_dec_ref(v_a_1280_);
lean_dec_ref(v_decls_1279_);
return v_res_1286_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go(uint8_t v_pu_1287_, lean_object* v_f_1288_, lean_object* v_a_1289_, lean_object* v_a_1290_, lean_object* v_a_1291_, lean_object* v_a_1292_, lean_object* v_a_1293_){
_start:
{
switch(lean_ptr_tag(v_a_1289_))
{
case 0:
{
lean_object* v_decl_1295_; lean_object* v_k_1296_; lean_object* v___x_1297_; 
v_decl_1295_ = lean_ctor_get(v_a_1289_, 0);
lean_inc_ref(v_decl_1295_);
v_k_1296_ = lean_ctor_get(v_a_1289_, 1);
lean_inc_ref(v_k_1296_);
lean_dec_ref_known(v_a_1289_, 2);
lean_inc_ref(v_f_1288_);
lean_inc(v_a_1293_);
lean_inc_ref(v_a_1292_);
lean_inc(v_a_1291_);
lean_inc_ref(v_a_1290_);
v___x_1297_ = lean_apply_6(v_f_1288_, v_decl_1295_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_, lean_box(0));
if (lean_ptr_tag(v___x_1297_) == 0)
{
lean_object* v_a_1298_; uint8_t v___x_1299_; 
v_a_1298_ = lean_ctor_get(v___x_1297_, 0);
lean_inc(v_a_1298_);
v___x_1299_ = lean_unbox(v_a_1298_);
lean_dec(v_a_1298_);
if (v___x_1299_ == 0)
{
lean_dec_ref_known(v___x_1297_, 1);
v_a_1289_ = v_k_1296_;
goto _start;
}
else
{
lean_dec_ref(v_k_1296_);
lean_dec_ref(v_f_1288_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1297_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1297_);
lean_dec_ref(v___x_1297_);
return _res;
}
}
else
{
lean_dec_ref(v_k_1296_);
lean_dec_ref(v_f_1288_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1297_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1297_);
lean_dec_ref(v___x_1297_);
return _res;
}
}
case 1:
{
lean_object* v_decl_1302_; lean_object* v_k_1303_; lean_object* v_value_1304_; lean_object* v___y_1305_; uint8_t v___y_1306_; 
v_decl_1302_ = lean_ctor_get(v_a_1289_, 0);
lean_inc_ref(v_decl_1302_);
v_k_1303_ = lean_ctor_get(v_a_1289_, 1);
lean_inc_ref(v_k_1303_);
lean_dec_ref_known(v_a_1289_, 2);
v_value_1304_ = lean_ctor_get(v_decl_1302_, 4);
lean_inc_ref(v_value_1304_);
lean_dec_ref(v_decl_1302_);
lean_inc_ref(v_f_1288_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go(v_pu_1287_, v_f_1288_, v_value_1304_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_);
v___y_1305_ = _res.v0;
v___y_1306_ = _res.v1;
}
if (v___y_1306_ == 0)
{
uint8_t v___x_1307_; 
v___x_1307_ = lean_unbox(v___y_1305_);
if (v___x_1307_ == 0)
{
lean_dec(v___y_1305_);
v_a_1289_ = v_k_1303_;
goto _start;
}
else
{
lean_dec_ref(v_k_1303_);
lean_dec_ref(v_f_1288_);
struct lean_results_1 _res = {v___y_1305_, v___y_1306_};
return _res;
}
}
else
{
lean_dec_ref(v_k_1303_);
lean_dec_ref(v_f_1288_);
struct lean_results_1 _res = {v___y_1305_, v___y_1306_};
return _res;
}
}
case 2:
{
lean_object* v_decl_1310_; lean_object* v_k_1311_; lean_object* v_value_1312_; lean_object* v___y_1313_; uint8_t v___y_1314_; 
v_decl_1310_ = lean_ctor_get(v_a_1289_, 0);
lean_inc_ref(v_decl_1310_);
v_k_1311_ = lean_ctor_get(v_a_1289_, 1);
lean_inc_ref(v_k_1311_);
lean_dec_ref_known(v_a_1289_, 2);
v_value_1312_ = lean_ctor_get(v_decl_1310_, 4);
lean_inc_ref(v_value_1312_);
lean_dec_ref(v_decl_1310_);
lean_inc_ref(v_f_1288_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go(v_pu_1287_, v_f_1288_, v_value_1312_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_);
v___y_1313_ = _res.v0;
v___y_1314_ = _res.v1;
}
if (v___y_1314_ == 0)
{
uint8_t v___x_1315_; 
v___x_1315_ = lean_unbox(v___y_1313_);
if (v___x_1315_ == 0)
{
lean_dec(v___y_1313_);
v_a_1289_ = v_k_1311_;
goto _start;
}
else
{
lean_dec_ref(v_k_1311_);
lean_dec_ref(v_f_1288_);
struct lean_results_1 _res = {v___y_1313_, v___y_1314_};
return _res;
}
}
else
{
lean_dec_ref(v_k_1311_);
lean_dec_ref(v_f_1288_);
struct lean_results_1 _res = {v___y_1313_, v___y_1314_};
return _res;
}
}
case 4:
{
lean_object* v_cases_1318_; lean_object* v_alts_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; uint8_t v___x_1322_; 
v_cases_1318_ = lean_ctor_get(v_a_1289_, 0);
lean_inc_ref(v_cases_1318_);
lean_dec_ref_known(v_a_1289_, 1);
v_alts_1319_ = lean_ctor_get(v_cases_1318_, 3);
lean_inc_ref(v_alts_1319_);
lean_dec_ref(v_cases_1318_);
v___x_1320_ = lean_unsigned_to_nat(0u);
v___x_1321_ = lean_array_get_size(v_alts_1319_);
v___x_1322_ = lean_nat_dec_lt(v___x_1320_, v___x_1321_);
if (v___x_1322_ == 0)
{
uint8_t v_tag_1323_; lean_object* v___x_1324_; 
lean_dec_ref(v_alts_1319_);
lean_dec_ref(v_f_1288_);
v_tag_1323_ = 0;
v___x_1324_ = lean_box(v___x_1322_);
struct lean_results_1 _res = {v___x_1324_, v_tag_1323_};
return _res;
}
else
{
if (v___x_1322_ == 0)
{
uint8_t v_tag_1325_; lean_object* v___x_1326_; 
lean_dec_ref(v_alts_1319_);
lean_dec_ref(v_f_1288_);
v_tag_1325_ = 0;
v___x_1326_ = lean_box(v___x_1322_);
struct lean_results_1 _res = {v___x_1326_, v_tag_1325_};
return _res;
}
else
{
size_t v___x_1327_; size_t v___x_1328_; lean_object* v___y_1329_; uint8_t v___y_1330_; 
v___x_1327_ = ((size_t)0ULL);
v___x_1328_ = lean_usize_of_nat(v___x_1321_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go_spec__0(v_pu_1287_, v_f_1288_, v_alts_1319_, v___x_1327_, v___x_1328_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_);
v___y_1329_ = _res.v0;
v___y_1330_ = _res.v1;
}
lean_dec_ref(v_alts_1319_);
struct lean_results_1 _res = {v___y_1329_, v___y_1330_};
return _res;
}
}
}
case 7:
{
lean_object* v_k_1331_; 
v_k_1331_ = lean_ctor_get(v_a_1289_, 3);
lean_inc_ref(v_k_1331_);
lean_dec_ref_known(v_a_1289_, 4);
v_a_1289_ = v_k_1331_;
goto _start;
}
case 8:
{
lean_object* v_k_1334_; 
v_k_1334_ = lean_ctor_get(v_a_1289_, 3);
lean_inc_ref(v_k_1334_);
lean_dec_ref_known(v_a_1289_, 4);
v_a_1289_ = v_k_1334_;
goto _start;
}
case 9:
{
lean_object* v_k_1337_; 
v_k_1337_ = lean_ctor_get(v_a_1289_, 5);
lean_inc_ref(v_k_1337_);
lean_dec_ref_known(v_a_1289_, 6);
v_a_1289_ = v_k_1337_;
goto _start;
}
case 10:
{
lean_object* v_k_1340_; 
v_k_1340_ = lean_ctor_get(v_a_1289_, 2);
lean_inc_ref(v_k_1340_);
lean_dec_ref_known(v_a_1289_, 3);
v_a_1289_ = v_k_1340_;
goto _start;
}
case 11:
{
lean_object* v_k_1343_; 
v_k_1343_ = lean_ctor_get(v_a_1289_, 2);
lean_inc_ref(v_k_1343_);
lean_dec_ref_known(v_a_1289_, 3);
v_a_1289_ = v_k_1343_;
goto _start;
}
case 12:
{
lean_object* v_k_1346_; 
v_k_1346_ = lean_ctor_get(v_a_1289_, 3);
lean_inc_ref(v_k_1346_);
lean_dec_ref_known(v_a_1289_, 4);
v_a_1289_ = v_k_1346_;
goto _start;
}
case 13:
{
lean_object* v_k_1349_; 
v_k_1349_ = lean_ctor_get(v_a_1289_, 1);
lean_inc_ref(v_k_1349_);
lean_dec_ref_known(v_a_1289_, 2);
v_a_1289_ = v_k_1349_;
goto _start;
}
case 14:
{
lean_object* v_k_1352_; 
v_k_1352_ = lean_ctor_get(v_a_1289_, 3);
lean_inc_ref(v_k_1352_);
lean_dec_ref_known(v_a_1289_, 4);
v_a_1289_ = v_k_1352_;
goto _start;
}
default: 
{
uint8_t v___x_1355_; uint8_t v_tag_1356_; lean_object* v___x_1357_; 
lean_dec_ref(v_a_1289_);
lean_dec_ref(v_f_1288_);
v___x_1355_ = 0;
v_tag_1356_ = 0;
v___x_1357_ = lean_box(v___x_1355_);
struct lean_results_1 _res = {v___x_1357_, v_tag_1356_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go_spec__0(uint8_t v_pu_1358_, lean_object* v_f_1359_, lean_object* v_as_1360_, size_t v_i_1361_, size_t v_stop_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_){
_start:
{
uint8_t v___x_1368_; 
v___x_1368_ = lean_usize_dec_eq(v_i_1361_, v_stop_1362_);
if (v___x_1368_ == 0)
{
uint8_t v___x_1369_; lean_object* v___y_1371_; lean_object* v___x_1381_; 
v___x_1369_ = 1;
v___x_1381_ = lean_array_uget_borrowed(v_as_1360_, v_i_1361_);
switch(lean_obj_tag(v___x_1381_))
{
case 0:
{
lean_object* v_code_1382_; 
v_code_1382_ = lean_ctor_get(v___x_1381_, 2);
lean_inc_ref(v_code_1382_);
v___y_1371_ = v_code_1382_;
goto v___jp_1370_;
}
case 1:
{
lean_object* v_code_1383_; 
v_code_1383_ = lean_ctor_get(v___x_1381_, 1);
lean_inc_ref(v_code_1383_);
v___y_1371_ = v_code_1383_;
goto v___jp_1370_;
}
case 2:
{
lean_object* v_code_1384_; 
v_code_1384_ = lean_ctor_get(v___x_1381_, 0);
lean_inc_ref(v_code_1384_);
v___y_1371_ = v_code_1384_;
goto v___jp_1370_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1370_:
{
lean_object* v___y_1372_; uint8_t v___y_1373_; 
lean_inc_ref(v_f_1359_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go(v_pu_1358_, v_f_1359_, v___y_1371_, v___y_1363_, v___y_1364_, v___y_1365_, v___y_1366_);
v___y_1372_ = _res.v0;
v___y_1373_ = _res.v1;
}
if (v___y_1373_ == 0)
{
uint8_t v___x_1374_; 
v___x_1374_ = lean_unbox(v___y_1372_);
lean_dec(v___y_1372_);
if (v___x_1374_ == 0)
{
size_t v___x_1375_; size_t v___x_1376_; 
v___x_1375_ = ((size_t)1ULL);
v___x_1376_ = lean_usize_add(v_i_1361_, v___x_1375_);
v_i_1361_ = v___x_1376_;
goto _start;
}
else
{
uint8_t v_tag_1379_; lean_object* v___x_1380_; 
lean_dec_ref(v_f_1359_);
v_tag_1379_ = 0;
v___x_1380_ = lean_box(v___x_1369_);
struct lean_results_1 _res = {v___x_1380_, v_tag_1379_};
return _res;
}
}
else
{
lean_dec_ref(v_f_1359_);
struct lean_results_1 _res = {v___y_1372_, v___y_1373_};
return _res;
}
}
}
else
{
uint8_t v___x_1385_; uint8_t v_tag_1386_; lean_object* v___x_1387_; 
lean_dec_ref(v_f_1359_);
v___x_1385_ = 0;
v_tag_1386_ = 0;
v___x_1387_ = lean_box(v___x_1385_);
struct lean_results_1 _res = {v___x_1387_, v_tag_1386_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go_spec__0___boxed(lean_object* v_pu_1388_, lean_object* v_f_1389_, lean_object* v_as_1390_, lean_object* v_i_1391_, lean_object* v_stop_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_){
_start:
{
uint8_t v_pu_boxed_1398_; size_t v_i_boxed_1399_; size_t v_stop_boxed_1400_; lean_object* v_res_1401_; 
v_pu_boxed_1398_ = lean_unbox(v_pu_1388_);
v_i_boxed_1399_ = lean_unbox_usize(v_i_1391_);
lean_dec(v_i_1391_);
v_stop_boxed_1400_ = lean_unbox_usize(v_stop_1392_);
lean_dec(v_stop_1392_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go_spec__0(v_pu_boxed_1398_, v_f_1389_, v_as_1390_, v_i_boxed_1399_, v_stop_boxed_1400_, v___y_1393_, v___y_1394_, v___y_1395_, v___y_1396_);
v_res_1401_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1401_, 0, _res.v0);
}
lean_dec(v___y_1396_);
lean_dec_ref(v___y_1395_);
lean_dec(v___y_1394_);
lean_dec_ref(v___y_1393_);
lean_dec_ref(v_as_1390_);
return v_res_1401_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go___boxed(lean_object* v_pu_1402_, lean_object* v_f_1403_, lean_object* v_a_1404_, lean_object* v_a_1405_, lean_object* v_a_1406_, lean_object* v_a_1407_, lean_object* v_a_1408_, lean_object* v_a_1409_){
_start:
{
uint8_t v_pu_boxed_1410_; lean_object* v_res_1411_; 
v_pu_boxed_1410_ = lean_unbox(v_pu_1402_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go(v_pu_boxed_1410_, v_f_1403_, v_a_1404_, v_a_1405_, v_a_1406_, v_a_1407_, v_a_1408_);
v_res_1411_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1411_, 0, _res.v0);
}
lean_dec(v_a_1408_);
lean_dec_ref(v_a_1407_);
lean_dec(v_a_1406_);
lean_dec_ref(v_a_1405_);
return v_res_1411_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(lean_object* v_v_1412_, lean_object* v_f_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_){
_start:
{
if (lean_ptr_tag(v_v_1412_) == 0)
{
lean_object* v_code_1419_; lean_object* v___x_1420_; 
v_code_1419_ = lean_ctor_get(v_v_1412_, 0);
lean_inc_ref(v_code_1419_);
lean_dec_ref_known(v_v_1412_, 1);
lean_inc(v___y_1417_);
lean_inc_ref(v___y_1416_);
lean_inc(v___y_1415_);
lean_inc_ref(v___y_1414_);
v___x_1420_ = lean_apply_6(v_f_1413_, v_code_1419_, v___y_1414_, v___y_1415_, v___y_1416_, v___y_1417_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1420_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1420_);
lean_dec_ref(v___x_1420_);
return _res;
}
else
{
uint8_t v___x_1421_; uint8_t v_tag_1422_; lean_object* v___x_1423_; 
lean_dec_ref_known(v_v_1412_, 1);
lean_dec_ref(v_f_1413_);
v___x_1421_ = 0;
v_tag_1422_ = 0;
v___x_1423_ = lean_box(v___x_1421_);
struct lean_results_1 _res = {v___x_1423_, v_tag_1422_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg___boxed(lean_object* v_v_1424_, lean_object* v_f_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_){
_start:
{
lean_object* v_res_1431_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_v_1424_, v_f_1425_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_);
v_res_1431_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1431_, 0, _res.v0);
}
lean_dec(v___y_1429_);
lean_dec_ref(v___y_1428_);
lean_dec(v___y_1427_);
lean_dec_ref(v___y_1426_);
return v_res_1431_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0(uint8_t v_pu_1432_, lean_object* v_v_1433_, lean_object* v_f_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_, lean_object* v___y_1438_){
_start:
{
return l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_v_1433_, v_f_1434_, v___y_1435_, v___y_1436_, v___y_1437_, v___y_1438_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___boxed(lean_object* v_pu_1442_, lean_object* v_v_1443_, lean_object* v_f_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_){
_start:
{
uint8_t v_pu_boxed_1450_; lean_object* v_res_1451_; 
v_pu_boxed_1450_ = lean_unbox(v_pu_1442_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0(v_pu_boxed_1450_, v_v_1443_, v_f_1444_, v___y_1445_, v___y_1446_, v___y_1447_, v___y_1448_);
v_res_1451_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1451_, 0, _res.v0);
}
lean_dec(v___y_1448_);
lean_dec_ref(v___y_1447_);
lean_dec(v___y_1446_);
lean_dec_ref(v___y_1445_);
return v_res_1451_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__1(uint8_t v_pu_1452_, lean_object* v_f_1453_, lean_object* v_as_1454_, size_t v_i_1455_, size_t v_stop_1456_, lean_object* v_b_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_){
_start:
{
lean_object* v_a_1464_; uint8_t v___x_1469_; 
v___x_1469_ = lean_usize_dec_eq(v_i_1455_, v_stop_1456_);
if (v___x_1469_ == 0)
{
lean_object* v___x_1470_; lean_object* v_value_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___y_1474_; uint8_t v___y_1475_; 
v___x_1470_ = lean_array_uget_borrowed(v_as_1454_, v_i_1455_);
v_value_1471_ = lean_ctor_get(v___x_1470_, 1);
v___x_1472_ = lean_box(v_pu_1452_);
lean_inc_ref(v_f_1453_);
v___x_1473_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByLet_go___boxed), 8, 2);
lean_closure_set(v___x_1473_, 0, v___x_1472_);
lean_closure_set(v___x_1473_, 1, v_f_1453_);
lean_inc_ref(v_value_1471_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_value_1471_, v___x_1473_, v___y_1458_, v___y_1459_, v___y_1460_, v___y_1461_);
v___y_1474_ = _res.v0;
v___y_1475_ = _res.v1;
}
if (v___y_1475_ == 0)
{
uint8_t v___x_1476_; 
v___x_1476_ = lean_unbox(v___y_1474_);
lean_dec(v___y_1474_);
if (v___x_1476_ == 0)
{
v_a_1464_ = v_b_1457_;
goto v___jp_1463_;
}
else
{
lean_object* v___x_1477_; 
lean_inc(v___x_1470_);
v___x_1477_ = lean_array_push(v_b_1457_, v___x_1470_);
v_a_1464_ = v___x_1477_;
goto v___jp_1463_;
}
}
else
{
uint8_t v_tag_1478_; 
lean_dec_ref(v_b_1457_);
lean_dec_ref(v_f_1453_);
v_tag_1478_ = 1;
struct lean_results_1 _res = {v___y_1474_, v_tag_1478_};
return _res;
}
}
else
{
uint8_t v_tag_1479_; 
lean_dec_ref(v_f_1453_);
v_tag_1479_ = 0;
struct lean_results_1 _res = {v_b_1457_, v_tag_1479_};
return _res;
}
v___jp_1463_:
{
size_t v___x_1465_; size_t v___x_1466_; 
v___x_1465_ = ((size_t)1ULL);
v___x_1466_ = lean_usize_add(v_i_1455_, v___x_1465_);
v_i_1455_ = v___x_1466_;
v_b_1457_ = v_a_1464_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__1___boxed(lean_object* v_pu_1480_, lean_object* v_f_1481_, lean_object* v_as_1482_, lean_object* v_i_1483_, lean_object* v_stop_1484_, lean_object* v_b_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_, lean_object* v___y_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_){
_start:
{
uint8_t v_pu_boxed_1491_; size_t v_i_boxed_1492_; size_t v_stop_boxed_1493_; lean_object* v_res_1494_; 
v_pu_boxed_1491_ = lean_unbox(v_pu_1480_);
v_i_boxed_1492_ = lean_unbox_usize(v_i_1483_);
lean_dec(v_i_1483_);
v_stop_boxed_1493_ = lean_unbox_usize(v_stop_1484_);
lean_dec(v_stop_1484_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__1(v_pu_boxed_1491_, v_f_1481_, v_as_1482_, v_i_boxed_1492_, v_stop_boxed_1493_, v_b_1485_, v___y_1486_, v___y_1487_, v___y_1488_, v___y_1489_);
v_res_1494_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1494_, 0, _res.v0);
}
lean_dec(v___y_1489_);
lean_dec_ref(v___y_1488_);
lean_dec(v___y_1487_);
lean_dec_ref(v___y_1486_);
lean_dec_ref(v_as_1482_);
return v_res_1494_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_filterByLet(uint8_t v_pu_1497_, lean_object* v_f_1498_, lean_object* v_a_1499_, lean_object* v_a_1500_, lean_object* v_a_1501_, lean_object* v_a_1502_, lean_object* v_a_1503_){
_start:
{
lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; uint8_t v___x_1508_; 
v___x_1505_ = lean_unsigned_to_nat(0u);
v___x_1506_ = lean_array_get_size(v_a_1499_);
v___x_1507_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0));
v___x_1508_ = lean_nat_dec_lt(v___x_1505_, v___x_1506_);
if (v___x_1508_ == 0)
{
uint8_t v_tag_1509_; 
lean_dec_ref(v_f_1498_);
v_tag_1509_ = 0;
struct lean_results_1 _res = {v___x_1507_, v_tag_1509_};
return _res;
}
else
{
size_t v___x_1510_; size_t v___x_1511_; 
v___x_1510_ = ((size_t)0ULL);
v___x_1511_ = lean_usize_of_nat(v___x_1506_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__1(v_pu_1497_, v_f_1498_, v_a_1499_, v___x_1510_, v___x_1511_, v___x_1507_, v_a_1500_, v_a_1501_, v_a_1502_, v_a_1503_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByLet___boxed(lean_object* v_pu_1514_, lean_object* v_f_1515_, lean_object* v_a_1516_, lean_object* v_a_1517_, lean_object* v_a_1518_, lean_object* v_a_1519_, lean_object* v_a_1520_, lean_object* v_a_1521_){
_start:
{
uint8_t v_pu_boxed_1522_; lean_object* v_res_1523_; 
v_pu_boxed_1522_ = lean_unbox(v_pu_1514_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_filterByLet(v_pu_boxed_1522_, v_f_1515_, v_a_1516_, v_a_1517_, v_a_1518_, v_a_1519_, v_a_1520_);
v_res_1523_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1523_, 0, _res.v0);
}
lean_dec(v_a_1520_);
lean_dec_ref(v_a_1519_);
lean_dec(v_a_1518_);
lean_dec_ref(v_a_1517_);
lean_dec_ref(v_a_1516_);
return v_res_1523_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go(uint8_t v_pu_1524_, lean_object* v_f_1525_, lean_object* v_a_1526_, lean_object* v_a_1527_, lean_object* v_a_1528_, lean_object* v_a_1529_, lean_object* v_a_1530_){
_start:
{
switch(lean_ptr_tag(v_a_1526_))
{
case 0:
{
lean_object* v_k_1532_; 
v_k_1532_ = lean_ctor_get(v_a_1526_, 1);
lean_inc_ref(v_k_1532_);
lean_dec_ref_known(v_a_1526_, 2);
v_a_1526_ = v_k_1532_;
goto _start;
}
case 1:
{
lean_object* v_decl_1535_; lean_object* v_k_1536_; lean_object* v___x_1537_; 
v_decl_1535_ = lean_ctor_get(v_a_1526_, 0);
lean_inc_ref_n(v_decl_1535_, 2);
v_k_1536_ = lean_ctor_get(v_a_1526_, 1);
lean_inc_ref(v_k_1536_);
lean_dec_ref_known(v_a_1526_, 2);
lean_inc_ref(v_f_1525_);
lean_inc(v_a_1530_);
lean_inc_ref(v_a_1529_);
lean_inc(v_a_1528_);
lean_inc_ref(v_a_1527_);
v___x_1537_ = lean_apply_6(v_f_1525_, v_decl_1535_, v_a_1527_, v_a_1528_, v_a_1529_, v_a_1530_, lean_box(0));
if (lean_ptr_tag(v___x_1537_) == 0)
{
lean_object* v_a_1538_; uint8_t v___x_1539_; 
v_a_1538_ = lean_ctor_get(v___x_1537_, 0);
lean_inc(v_a_1538_);
v___x_1539_ = lean_unbox(v_a_1538_);
lean_dec(v_a_1538_);
if (v___x_1539_ == 0)
{
lean_object* v_value_1540_; lean_object* v___y_1541_; uint8_t v___y_1542_; 
lean_dec_ref_known(v___x_1537_, 1);
v_value_1540_ = lean_ctor_get(v_decl_1535_, 4);
lean_inc_ref(v_value_1540_);
lean_dec_ref(v_decl_1535_);
lean_inc_ref(v_f_1525_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go(v_pu_1524_, v_f_1525_, v_value_1540_, v_a_1527_, v_a_1528_, v_a_1529_, v_a_1530_);
v___y_1541_ = _res.v0;
v___y_1542_ = _res.v1;
}
if (v___y_1542_ == 0)
{
uint8_t v___x_1543_; 
v___x_1543_ = lean_unbox(v___y_1541_);
if (v___x_1543_ == 0)
{
lean_dec(v___y_1541_);
v_a_1526_ = v_k_1536_;
goto _start;
}
else
{
lean_dec_ref(v_k_1536_);
lean_dec_ref(v_f_1525_);
struct lean_results_1 _res = {v___y_1541_, v___y_1542_};
return _res;
}
}
else
{
lean_dec_ref(v_k_1536_);
lean_dec_ref(v_f_1525_);
struct lean_results_1 _res = {v___y_1541_, v___y_1542_};
return _res;
}
}
else
{
lean_dec_ref(v_k_1536_);
lean_dec_ref(v_decl_1535_);
lean_dec_ref(v_f_1525_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1537_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1537_);
lean_dec_ref(v___x_1537_);
return _res;
}
}
else
{
lean_dec_ref(v_k_1536_);
lean_dec_ref(v_decl_1535_);
lean_dec_ref(v_f_1525_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1537_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1537_);
lean_dec_ref(v___x_1537_);
return _res;
}
}
case 2:
{
lean_object* v_k_1546_; 
v_k_1546_ = lean_ctor_get(v_a_1526_, 1);
lean_inc_ref(v_k_1546_);
lean_dec_ref_known(v_a_1526_, 2);
v_a_1526_ = v_k_1546_;
goto _start;
}
case 4:
{
lean_object* v_cases_1549_; lean_object* v_alts_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; uint8_t v___x_1553_; 
v_cases_1549_ = lean_ctor_get(v_a_1526_, 0);
lean_inc_ref(v_cases_1549_);
lean_dec_ref_known(v_a_1526_, 1);
v_alts_1550_ = lean_ctor_get(v_cases_1549_, 3);
lean_inc_ref(v_alts_1550_);
lean_dec_ref(v_cases_1549_);
v___x_1551_ = lean_unsigned_to_nat(0u);
v___x_1552_ = lean_array_get_size(v_alts_1550_);
v___x_1553_ = lean_nat_dec_lt(v___x_1551_, v___x_1552_);
if (v___x_1553_ == 0)
{
uint8_t v_tag_1554_; lean_object* v___x_1555_; 
lean_dec_ref(v_alts_1550_);
lean_dec_ref(v_f_1525_);
v_tag_1554_ = 0;
v___x_1555_ = lean_box(v___x_1553_);
struct lean_results_1 _res = {v___x_1555_, v_tag_1554_};
return _res;
}
else
{
if (v___x_1553_ == 0)
{
uint8_t v_tag_1556_; lean_object* v___x_1557_; 
lean_dec_ref(v_alts_1550_);
lean_dec_ref(v_f_1525_);
v_tag_1556_ = 0;
v___x_1557_ = lean_box(v___x_1553_);
struct lean_results_1 _res = {v___x_1557_, v_tag_1556_};
return _res;
}
else
{
size_t v___x_1558_; size_t v___x_1559_; lean_object* v___y_1560_; uint8_t v___y_1561_; 
v___x_1558_ = ((size_t)0ULL);
v___x_1559_ = lean_usize_of_nat(v___x_1552_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go_spec__0(v_pu_1524_, v_f_1525_, v_alts_1550_, v___x_1558_, v___x_1559_, v_a_1527_, v_a_1528_, v_a_1529_, v_a_1530_);
v___y_1560_ = _res.v0;
v___y_1561_ = _res.v1;
}
lean_dec_ref(v_alts_1550_);
struct lean_results_1 _res = {v___y_1560_, v___y_1561_};
return _res;
}
}
}
case 7:
{
lean_object* v_k_1562_; 
v_k_1562_ = lean_ctor_get(v_a_1526_, 3);
lean_inc_ref(v_k_1562_);
lean_dec_ref_known(v_a_1526_, 4);
v_a_1526_ = v_k_1562_;
goto _start;
}
case 8:
{
lean_object* v_k_1565_; 
v_k_1565_ = lean_ctor_get(v_a_1526_, 3);
lean_inc_ref(v_k_1565_);
lean_dec_ref_known(v_a_1526_, 4);
v_a_1526_ = v_k_1565_;
goto _start;
}
case 9:
{
lean_object* v_k_1568_; 
v_k_1568_ = lean_ctor_get(v_a_1526_, 5);
lean_inc_ref(v_k_1568_);
lean_dec_ref_known(v_a_1526_, 6);
v_a_1526_ = v_k_1568_;
goto _start;
}
case 10:
{
lean_object* v_k_1571_; 
v_k_1571_ = lean_ctor_get(v_a_1526_, 2);
lean_inc_ref(v_k_1571_);
lean_dec_ref_known(v_a_1526_, 3);
v_a_1526_ = v_k_1571_;
goto _start;
}
case 11:
{
lean_object* v_k_1574_; 
v_k_1574_ = lean_ctor_get(v_a_1526_, 2);
lean_inc_ref(v_k_1574_);
lean_dec_ref_known(v_a_1526_, 3);
v_a_1526_ = v_k_1574_;
goto _start;
}
case 12:
{
lean_object* v_k_1577_; 
v_k_1577_ = lean_ctor_get(v_a_1526_, 3);
lean_inc_ref(v_k_1577_);
lean_dec_ref_known(v_a_1526_, 4);
v_a_1526_ = v_k_1577_;
goto _start;
}
case 13:
{
lean_object* v_k_1580_; 
v_k_1580_ = lean_ctor_get(v_a_1526_, 1);
lean_inc_ref(v_k_1580_);
lean_dec_ref_known(v_a_1526_, 2);
v_a_1526_ = v_k_1580_;
goto _start;
}
case 14:
{
lean_object* v_k_1583_; 
v_k_1583_ = lean_ctor_get(v_a_1526_, 3);
lean_inc_ref(v_k_1583_);
lean_dec_ref_known(v_a_1526_, 4);
v_a_1526_ = v_k_1583_;
goto _start;
}
default: 
{
uint8_t v___x_1586_; uint8_t v_tag_1587_; lean_object* v___x_1588_; 
lean_dec_ref(v_a_1526_);
lean_dec_ref(v_f_1525_);
v___x_1586_ = 0;
v_tag_1587_ = 0;
v___x_1588_ = lean_box(v___x_1586_);
struct lean_results_1 _res = {v___x_1588_, v_tag_1587_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go_spec__0(uint8_t v_pu_1589_, lean_object* v_f_1590_, lean_object* v_as_1591_, size_t v_i_1592_, size_t v_stop_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_){
_start:
{
uint8_t v___x_1599_; 
v___x_1599_ = lean_usize_dec_eq(v_i_1592_, v_stop_1593_);
if (v___x_1599_ == 0)
{
uint8_t v___x_1600_; lean_object* v___y_1602_; lean_object* v___x_1612_; 
v___x_1600_ = 1;
v___x_1612_ = lean_array_uget_borrowed(v_as_1591_, v_i_1592_);
switch(lean_obj_tag(v___x_1612_))
{
case 0:
{
lean_object* v_code_1613_; 
v_code_1613_ = lean_ctor_get(v___x_1612_, 2);
lean_inc_ref(v_code_1613_);
v___y_1602_ = v_code_1613_;
goto v___jp_1601_;
}
case 1:
{
lean_object* v_code_1614_; 
v_code_1614_ = lean_ctor_get(v___x_1612_, 1);
lean_inc_ref(v_code_1614_);
v___y_1602_ = v_code_1614_;
goto v___jp_1601_;
}
case 2:
{
lean_object* v_code_1615_; 
v_code_1615_ = lean_ctor_get(v___x_1612_, 0);
lean_inc_ref(v_code_1615_);
v___y_1602_ = v_code_1615_;
goto v___jp_1601_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1601_:
{
lean_object* v___y_1603_; uint8_t v___y_1604_; 
lean_inc_ref(v_f_1590_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go(v_pu_1589_, v_f_1590_, v___y_1602_, v___y_1594_, v___y_1595_, v___y_1596_, v___y_1597_);
v___y_1603_ = _res.v0;
v___y_1604_ = _res.v1;
}
if (v___y_1604_ == 0)
{
uint8_t v___x_1605_; 
v___x_1605_ = lean_unbox(v___y_1603_);
lean_dec(v___y_1603_);
if (v___x_1605_ == 0)
{
size_t v___x_1606_; size_t v___x_1607_; 
v___x_1606_ = ((size_t)1ULL);
v___x_1607_ = lean_usize_add(v_i_1592_, v___x_1606_);
v_i_1592_ = v___x_1607_;
goto _start;
}
else
{
uint8_t v_tag_1610_; lean_object* v___x_1611_; 
lean_dec_ref(v_f_1590_);
v_tag_1610_ = 0;
v___x_1611_ = lean_box(v___x_1600_);
struct lean_results_1 _res = {v___x_1611_, v_tag_1610_};
return _res;
}
}
else
{
lean_dec_ref(v_f_1590_);
struct lean_results_1 _res = {v___y_1603_, v___y_1604_};
return _res;
}
}
}
else
{
uint8_t v___x_1616_; uint8_t v_tag_1617_; lean_object* v___x_1618_; 
lean_dec_ref(v_f_1590_);
v___x_1616_ = 0;
v_tag_1617_ = 0;
v___x_1618_ = lean_box(v___x_1616_);
struct lean_results_1 _res = {v___x_1618_, v_tag_1617_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go_spec__0___boxed(lean_object* v_pu_1619_, lean_object* v_f_1620_, lean_object* v_as_1621_, lean_object* v_i_1622_, lean_object* v_stop_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_, lean_object* v___y_1627_, lean_object* v___y_1628_){
_start:
{
uint8_t v_pu_boxed_1629_; size_t v_i_boxed_1630_; size_t v_stop_boxed_1631_; lean_object* v_res_1632_; 
v_pu_boxed_1629_ = lean_unbox(v_pu_1619_);
v_i_boxed_1630_ = lean_unbox_usize(v_i_1622_);
lean_dec(v_i_1622_);
v_stop_boxed_1631_ = lean_unbox_usize(v_stop_1623_);
lean_dec(v_stop_1623_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go_spec__0(v_pu_boxed_1629_, v_f_1620_, v_as_1621_, v_i_boxed_1630_, v_stop_boxed_1631_, v___y_1624_, v___y_1625_, v___y_1626_, v___y_1627_);
v_res_1632_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1632_, 0, _res.v0);
}
lean_dec(v___y_1627_);
lean_dec_ref(v___y_1626_);
lean_dec(v___y_1625_);
lean_dec_ref(v___y_1624_);
lean_dec_ref(v_as_1621_);
return v_res_1632_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go___boxed(lean_object* v_pu_1633_, lean_object* v_f_1634_, lean_object* v_a_1635_, lean_object* v_a_1636_, lean_object* v_a_1637_, lean_object* v_a_1638_, lean_object* v_a_1639_, lean_object* v_a_1640_){
_start:
{
uint8_t v_pu_boxed_1641_; lean_object* v_res_1642_; 
v_pu_boxed_1641_ = lean_unbox(v_pu_1633_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go(v_pu_boxed_1641_, v_f_1634_, v_a_1635_, v_a_1636_, v_a_1637_, v_a_1638_, v_a_1639_);
v_res_1642_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1642_, 0, _res.v0);
}
lean_dec(v_a_1639_);
lean_dec_ref(v_a_1638_);
lean_dec(v_a_1637_);
lean_dec_ref(v_a_1636_);
return v_res_1642_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFun_spec__0(uint8_t v_pu_1643_, lean_object* v_f_1644_, lean_object* v_as_1645_, size_t v_i_1646_, size_t v_stop_1647_, lean_object* v_b_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_, lean_object* v___y_1652_){
_start:
{
lean_object* v_a_1655_; uint8_t v___x_1660_; 
v___x_1660_ = lean_usize_dec_eq(v_i_1646_, v_stop_1647_);
if (v___x_1660_ == 0)
{
lean_object* v___x_1661_; lean_object* v_value_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___y_1665_; uint8_t v___y_1666_; 
v___x_1661_ = lean_array_uget_borrowed(v_as_1645_, v_i_1646_);
v_value_1662_ = lean_ctor_get(v___x_1661_, 1);
v___x_1663_ = lean_box(v_pu_1643_);
lean_inc_ref(v_f_1644_);
v___x_1664_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFun_go___boxed), 8, 2);
lean_closure_set(v___x_1664_, 0, v___x_1663_);
lean_closure_set(v___x_1664_, 1, v_f_1644_);
lean_inc_ref(v_value_1662_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_value_1662_, v___x_1664_, v___y_1649_, v___y_1650_, v___y_1651_, v___y_1652_);
v___y_1665_ = _res.v0;
v___y_1666_ = _res.v1;
}
if (v___y_1666_ == 0)
{
uint8_t v___x_1667_; 
v___x_1667_ = lean_unbox(v___y_1665_);
lean_dec(v___y_1665_);
if (v___x_1667_ == 0)
{
v_a_1655_ = v_b_1648_;
goto v___jp_1654_;
}
else
{
lean_object* v___x_1668_; 
lean_inc(v___x_1661_);
v___x_1668_ = lean_array_push(v_b_1648_, v___x_1661_);
v_a_1655_ = v___x_1668_;
goto v___jp_1654_;
}
}
else
{
uint8_t v_tag_1669_; 
lean_dec_ref(v_b_1648_);
lean_dec_ref(v_f_1644_);
v_tag_1669_ = 1;
struct lean_results_1 _res = {v___y_1665_, v_tag_1669_};
return _res;
}
}
else
{
uint8_t v_tag_1670_; 
lean_dec_ref(v_f_1644_);
v_tag_1670_ = 0;
struct lean_results_1 _res = {v_b_1648_, v_tag_1670_};
return _res;
}
v___jp_1654_:
{
size_t v___x_1656_; size_t v___x_1657_; 
v___x_1656_ = ((size_t)1ULL);
v___x_1657_ = lean_usize_add(v_i_1646_, v___x_1656_);
v_i_1646_ = v___x_1657_;
v_b_1648_ = v_a_1655_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFun_spec__0___boxed(lean_object* v_pu_1671_, lean_object* v_f_1672_, lean_object* v_as_1673_, lean_object* v_i_1674_, lean_object* v_stop_1675_, lean_object* v_b_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_){
_start:
{
uint8_t v_pu_boxed_1682_; size_t v_i_boxed_1683_; size_t v_stop_boxed_1684_; lean_object* v_res_1685_; 
v_pu_boxed_1682_ = lean_unbox(v_pu_1671_);
v_i_boxed_1683_ = lean_unbox_usize(v_i_1674_);
lean_dec(v_i_1674_);
v_stop_boxed_1684_ = lean_unbox_usize(v_stop_1675_);
lean_dec(v_stop_1675_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFun_spec__0(v_pu_boxed_1682_, v_f_1672_, v_as_1673_, v_i_boxed_1683_, v_stop_boxed_1684_, v_b_1676_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_);
v_res_1685_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1685_, 0, _res.v0);
}
lean_dec(v___y_1680_);
lean_dec_ref(v___y_1679_);
lean_dec(v___y_1678_);
lean_dec_ref(v___y_1677_);
lean_dec_ref(v_as_1673_);
return v_res_1685_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_filterByFun(uint8_t v_pu_1686_, lean_object* v_f_1687_, lean_object* v_a_1688_, lean_object* v_a_1689_, lean_object* v_a_1690_, lean_object* v_a_1691_, lean_object* v_a_1692_){
_start:
{
lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; uint8_t v___x_1697_; 
v___x_1694_ = lean_unsigned_to_nat(0u);
v___x_1695_ = lean_array_get_size(v_a_1688_);
v___x_1696_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0));
v___x_1697_ = lean_nat_dec_lt(v___x_1694_, v___x_1695_);
if (v___x_1697_ == 0)
{
uint8_t v_tag_1698_; 
lean_dec_ref(v_f_1687_);
v_tag_1698_ = 0;
struct lean_results_1 _res = {v___x_1696_, v_tag_1698_};
return _res;
}
else
{
size_t v___x_1699_; size_t v___x_1700_; 
v___x_1699_ = ((size_t)0ULL);
v___x_1700_ = lean_usize_of_nat(v___x_1695_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFun_spec__0(v_pu_1686_, v_f_1687_, v_a_1688_, v___x_1699_, v___x_1700_, v___x_1696_, v_a_1689_, v_a_1690_, v_a_1691_, v_a_1692_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByFun___boxed(lean_object* v_pu_1703_, lean_object* v_f_1704_, lean_object* v_a_1705_, lean_object* v_a_1706_, lean_object* v_a_1707_, lean_object* v_a_1708_, lean_object* v_a_1709_, lean_object* v_a_1710_){
_start:
{
uint8_t v_pu_boxed_1711_; lean_object* v_res_1712_; 
v_pu_boxed_1711_ = lean_unbox(v_pu_1703_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_filterByFun(v_pu_boxed_1711_, v_f_1704_, v_a_1705_, v_a_1706_, v_a_1707_, v_a_1708_, v_a_1709_);
v_res_1712_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1712_, 0, _res.v0);
}
lean_dec(v_a_1709_);
lean_dec_ref(v_a_1708_);
lean_dec(v_a_1707_);
lean_dec_ref(v_a_1706_);
lean_dec_ref(v_a_1705_);
return v_res_1712_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go(uint8_t v_pu_1713_, lean_object* v_f_1714_, lean_object* v_a_1715_, lean_object* v_a_1716_, lean_object* v_a_1717_, lean_object* v_a_1718_, lean_object* v_a_1719_){
_start:
{
switch(lean_ptr_tag(v_a_1715_))
{
case 0:
{
lean_object* v_k_1721_; 
v_k_1721_ = lean_ctor_get(v_a_1715_, 1);
lean_inc_ref(v_k_1721_);
lean_dec_ref_known(v_a_1715_, 2);
v_a_1715_ = v_k_1721_;
goto _start;
}
case 1:
{
lean_object* v_decl_1724_; lean_object* v_k_1725_; lean_object* v_value_1726_; lean_object* v___y_1727_; uint8_t v___y_1728_; 
v_decl_1724_ = lean_ctor_get(v_a_1715_, 0);
lean_inc_ref(v_decl_1724_);
v_k_1725_ = lean_ctor_get(v_a_1715_, 1);
lean_inc_ref(v_k_1725_);
lean_dec_ref_known(v_a_1715_, 2);
v_value_1726_ = lean_ctor_get(v_decl_1724_, 4);
lean_inc_ref(v_value_1726_);
lean_dec_ref(v_decl_1724_);
lean_inc_ref(v_f_1714_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go(v_pu_1713_, v_f_1714_, v_value_1726_, v_a_1716_, v_a_1717_, v_a_1718_, v_a_1719_);
v___y_1727_ = _res.v0;
v___y_1728_ = _res.v1;
}
if (v___y_1728_ == 0)
{
uint8_t v___x_1729_; 
v___x_1729_ = lean_unbox(v___y_1727_);
if (v___x_1729_ == 0)
{
lean_dec(v___y_1727_);
v_a_1715_ = v_k_1725_;
goto _start;
}
else
{
lean_dec_ref(v_k_1725_);
lean_dec_ref(v_f_1714_);
struct lean_results_1 _res = {v___y_1727_, v___y_1728_};
return _res;
}
}
else
{
lean_dec_ref(v_k_1725_);
lean_dec_ref(v_f_1714_);
struct lean_results_1 _res = {v___y_1727_, v___y_1728_};
return _res;
}
}
case 2:
{
lean_object* v_decl_1732_; lean_object* v_k_1733_; lean_object* v___x_1734_; 
v_decl_1732_ = lean_ctor_get(v_a_1715_, 0);
lean_inc_ref_n(v_decl_1732_, 2);
v_k_1733_ = lean_ctor_get(v_a_1715_, 1);
lean_inc_ref(v_k_1733_);
lean_dec_ref_known(v_a_1715_, 2);
lean_inc_ref(v_f_1714_);
lean_inc(v_a_1719_);
lean_inc_ref(v_a_1718_);
lean_inc(v_a_1717_);
lean_inc_ref(v_a_1716_);
v___x_1734_ = lean_apply_6(v_f_1714_, v_decl_1732_, v_a_1716_, v_a_1717_, v_a_1718_, v_a_1719_, lean_box(0));
if (lean_ptr_tag(v___x_1734_) == 0)
{
lean_object* v_a_1735_; uint8_t v___x_1736_; 
v_a_1735_ = lean_ctor_get(v___x_1734_, 0);
lean_inc(v_a_1735_);
v___x_1736_ = lean_unbox(v_a_1735_);
lean_dec(v_a_1735_);
if (v___x_1736_ == 0)
{
lean_object* v_value_1737_; lean_object* v___y_1738_; uint8_t v___y_1739_; 
lean_dec_ref_known(v___x_1734_, 1);
v_value_1737_ = lean_ctor_get(v_decl_1732_, 4);
lean_inc_ref(v_value_1737_);
lean_dec_ref(v_decl_1732_);
lean_inc_ref(v_f_1714_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go(v_pu_1713_, v_f_1714_, v_value_1737_, v_a_1716_, v_a_1717_, v_a_1718_, v_a_1719_);
v___y_1738_ = _res.v0;
v___y_1739_ = _res.v1;
}
if (v___y_1739_ == 0)
{
uint8_t v___x_1740_; 
v___x_1740_ = lean_unbox(v___y_1738_);
if (v___x_1740_ == 0)
{
lean_dec(v___y_1738_);
v_a_1715_ = v_k_1733_;
goto _start;
}
else
{
lean_dec_ref(v_k_1733_);
lean_dec_ref(v_f_1714_);
struct lean_results_1 _res = {v___y_1738_, v___y_1739_};
return _res;
}
}
else
{
lean_dec_ref(v_k_1733_);
lean_dec_ref(v_f_1714_);
struct lean_results_1 _res = {v___y_1738_, v___y_1739_};
return _res;
}
}
else
{
lean_dec_ref(v_k_1733_);
lean_dec_ref(v_decl_1732_);
lean_dec_ref(v_f_1714_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1734_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1734_);
lean_dec_ref(v___x_1734_);
return _res;
}
}
else
{
lean_dec_ref(v_k_1733_);
lean_dec_ref(v_decl_1732_);
lean_dec_ref(v_f_1714_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1734_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1734_);
lean_dec_ref(v___x_1734_);
return _res;
}
}
case 4:
{
lean_object* v_cases_1743_; lean_object* v_alts_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; uint8_t v___x_1747_; 
v_cases_1743_ = lean_ctor_get(v_a_1715_, 0);
lean_inc_ref(v_cases_1743_);
lean_dec_ref_known(v_a_1715_, 1);
v_alts_1744_ = lean_ctor_get(v_cases_1743_, 3);
lean_inc_ref(v_alts_1744_);
lean_dec_ref(v_cases_1743_);
v___x_1745_ = lean_unsigned_to_nat(0u);
v___x_1746_ = lean_array_get_size(v_alts_1744_);
v___x_1747_ = lean_nat_dec_lt(v___x_1745_, v___x_1746_);
if (v___x_1747_ == 0)
{
uint8_t v_tag_1748_; lean_object* v___x_1749_; 
lean_dec_ref(v_alts_1744_);
lean_dec_ref(v_f_1714_);
v_tag_1748_ = 0;
v___x_1749_ = lean_box(v___x_1747_);
struct lean_results_1 _res = {v___x_1749_, v_tag_1748_};
return _res;
}
else
{
if (v___x_1747_ == 0)
{
uint8_t v_tag_1750_; lean_object* v___x_1751_; 
lean_dec_ref(v_alts_1744_);
lean_dec_ref(v_f_1714_);
v_tag_1750_ = 0;
v___x_1751_ = lean_box(v___x_1747_);
struct lean_results_1 _res = {v___x_1751_, v_tag_1750_};
return _res;
}
else
{
size_t v___x_1752_; size_t v___x_1753_; lean_object* v___y_1754_; uint8_t v___y_1755_; 
v___x_1752_ = ((size_t)0ULL);
v___x_1753_ = lean_usize_of_nat(v___x_1746_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go_spec__0(v_pu_1713_, v_f_1714_, v_alts_1744_, v___x_1752_, v___x_1753_, v_a_1716_, v_a_1717_, v_a_1718_, v_a_1719_);
v___y_1754_ = _res.v0;
v___y_1755_ = _res.v1;
}
lean_dec_ref(v_alts_1744_);
struct lean_results_1 _res = {v___y_1754_, v___y_1755_};
return _res;
}
}
}
case 7:
{
lean_object* v_k_1756_; 
v_k_1756_ = lean_ctor_get(v_a_1715_, 3);
lean_inc_ref(v_k_1756_);
lean_dec_ref_known(v_a_1715_, 4);
v_a_1715_ = v_k_1756_;
goto _start;
}
case 8:
{
lean_object* v_k_1759_; 
v_k_1759_ = lean_ctor_get(v_a_1715_, 3);
lean_inc_ref(v_k_1759_);
lean_dec_ref_known(v_a_1715_, 4);
v_a_1715_ = v_k_1759_;
goto _start;
}
case 9:
{
lean_object* v_k_1762_; 
v_k_1762_ = lean_ctor_get(v_a_1715_, 5);
lean_inc_ref(v_k_1762_);
lean_dec_ref_known(v_a_1715_, 6);
v_a_1715_ = v_k_1762_;
goto _start;
}
case 10:
{
lean_object* v_k_1765_; 
v_k_1765_ = lean_ctor_get(v_a_1715_, 2);
lean_inc_ref(v_k_1765_);
lean_dec_ref_known(v_a_1715_, 3);
v_a_1715_ = v_k_1765_;
goto _start;
}
case 11:
{
lean_object* v_k_1768_; 
v_k_1768_ = lean_ctor_get(v_a_1715_, 2);
lean_inc_ref(v_k_1768_);
lean_dec_ref_known(v_a_1715_, 3);
v_a_1715_ = v_k_1768_;
goto _start;
}
case 12:
{
lean_object* v_k_1771_; 
v_k_1771_ = lean_ctor_get(v_a_1715_, 3);
lean_inc_ref(v_k_1771_);
lean_dec_ref_known(v_a_1715_, 4);
v_a_1715_ = v_k_1771_;
goto _start;
}
case 13:
{
lean_object* v_k_1774_; 
v_k_1774_ = lean_ctor_get(v_a_1715_, 1);
lean_inc_ref(v_k_1774_);
lean_dec_ref_known(v_a_1715_, 2);
v_a_1715_ = v_k_1774_;
goto _start;
}
case 14:
{
lean_object* v_k_1777_; 
v_k_1777_ = lean_ctor_get(v_a_1715_, 3);
lean_inc_ref(v_k_1777_);
lean_dec_ref_known(v_a_1715_, 4);
v_a_1715_ = v_k_1777_;
goto _start;
}
default: 
{
uint8_t v___x_1780_; uint8_t v_tag_1781_; lean_object* v___x_1782_; 
lean_dec_ref(v_a_1715_);
lean_dec_ref(v_f_1714_);
v___x_1780_ = 0;
v_tag_1781_ = 0;
v___x_1782_ = lean_box(v___x_1780_);
struct lean_results_1 _res = {v___x_1782_, v_tag_1781_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go_spec__0(uint8_t v_pu_1783_, lean_object* v_f_1784_, lean_object* v_as_1785_, size_t v_i_1786_, size_t v_stop_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_, lean_object* v___y_1791_){
_start:
{
uint8_t v___x_1793_; 
v___x_1793_ = lean_usize_dec_eq(v_i_1786_, v_stop_1787_);
if (v___x_1793_ == 0)
{
uint8_t v___x_1794_; lean_object* v___y_1796_; lean_object* v___x_1806_; 
v___x_1794_ = 1;
v___x_1806_ = lean_array_uget_borrowed(v_as_1785_, v_i_1786_);
switch(lean_obj_tag(v___x_1806_))
{
case 0:
{
lean_object* v_code_1807_; 
v_code_1807_ = lean_ctor_get(v___x_1806_, 2);
lean_inc_ref(v_code_1807_);
v___y_1796_ = v_code_1807_;
goto v___jp_1795_;
}
case 1:
{
lean_object* v_code_1808_; 
v_code_1808_ = lean_ctor_get(v___x_1806_, 1);
lean_inc_ref(v_code_1808_);
v___y_1796_ = v_code_1808_;
goto v___jp_1795_;
}
case 2:
{
lean_object* v_code_1809_; 
v_code_1809_ = lean_ctor_get(v___x_1806_, 0);
lean_inc_ref(v_code_1809_);
v___y_1796_ = v_code_1809_;
goto v___jp_1795_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1795_:
{
lean_object* v___y_1797_; uint8_t v___y_1798_; 
lean_inc_ref(v_f_1784_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go(v_pu_1783_, v_f_1784_, v___y_1796_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___y_1797_ = _res.v0;
v___y_1798_ = _res.v1;
}
if (v___y_1798_ == 0)
{
uint8_t v___x_1799_; 
v___x_1799_ = lean_unbox(v___y_1797_);
lean_dec(v___y_1797_);
if (v___x_1799_ == 0)
{
size_t v___x_1800_; size_t v___x_1801_; 
v___x_1800_ = ((size_t)1ULL);
v___x_1801_ = lean_usize_add(v_i_1786_, v___x_1800_);
v_i_1786_ = v___x_1801_;
goto _start;
}
else
{
uint8_t v_tag_1804_; lean_object* v___x_1805_; 
lean_dec_ref(v_f_1784_);
v_tag_1804_ = 0;
v___x_1805_ = lean_box(v___x_1794_);
struct lean_results_1 _res = {v___x_1805_, v_tag_1804_};
return _res;
}
}
else
{
lean_dec_ref(v_f_1784_);
struct lean_results_1 _res = {v___y_1797_, v___y_1798_};
return _res;
}
}
}
else
{
uint8_t v___x_1810_; uint8_t v_tag_1811_; lean_object* v___x_1812_; 
lean_dec_ref(v_f_1784_);
v___x_1810_ = 0;
v_tag_1811_ = 0;
v___x_1812_ = lean_box(v___x_1810_);
struct lean_results_1 _res = {v___x_1812_, v_tag_1811_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go_spec__0___boxed(lean_object* v_pu_1813_, lean_object* v_f_1814_, lean_object* v_as_1815_, lean_object* v_i_1816_, lean_object* v_stop_1817_, lean_object* v___y_1818_, lean_object* v___y_1819_, lean_object* v___y_1820_, lean_object* v___y_1821_, lean_object* v___y_1822_){
_start:
{
uint8_t v_pu_boxed_1823_; size_t v_i_boxed_1824_; size_t v_stop_boxed_1825_; lean_object* v_res_1826_; 
v_pu_boxed_1823_ = lean_unbox(v_pu_1813_);
v_i_boxed_1824_ = lean_unbox_usize(v_i_1816_);
lean_dec(v_i_1816_);
v_stop_boxed_1825_ = lean_unbox_usize(v_stop_1817_);
lean_dec(v_stop_1817_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go_spec__0(v_pu_boxed_1823_, v_f_1814_, v_as_1815_, v_i_boxed_1824_, v_stop_boxed_1825_, v___y_1818_, v___y_1819_, v___y_1820_, v___y_1821_);
v_res_1826_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1826_, 0, _res.v0);
}
lean_dec(v___y_1821_);
lean_dec_ref(v___y_1820_);
lean_dec(v___y_1819_);
lean_dec_ref(v___y_1818_);
lean_dec_ref(v_as_1815_);
return v_res_1826_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go___boxed(lean_object* v_pu_1827_, lean_object* v_f_1828_, lean_object* v_a_1829_, lean_object* v_a_1830_, lean_object* v_a_1831_, lean_object* v_a_1832_, lean_object* v_a_1833_, lean_object* v_a_1834_){
_start:
{
uint8_t v_pu_boxed_1835_; lean_object* v_res_1836_; 
v_pu_boxed_1835_ = lean_unbox(v_pu_1827_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go(v_pu_boxed_1835_, v_f_1828_, v_a_1829_, v_a_1830_, v_a_1831_, v_a_1832_, v_a_1833_);
v_res_1836_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1836_, 0, _res.v0);
}
lean_dec(v_a_1833_);
lean_dec_ref(v_a_1832_);
lean_dec(v_a_1831_);
lean_dec_ref(v_a_1830_);
return v_res_1836_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJp_spec__0(uint8_t v_pu_1837_, lean_object* v_f_1838_, lean_object* v_as_1839_, size_t v_i_1840_, size_t v_stop_1841_, lean_object* v_b_1842_, lean_object* v___y_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_, lean_object* v___y_1846_){
_start:
{
lean_object* v_a_1849_; uint8_t v___x_1854_; 
v___x_1854_ = lean_usize_dec_eq(v_i_1840_, v_stop_1841_);
if (v___x_1854_ == 0)
{
lean_object* v___x_1855_; lean_object* v_value_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___y_1859_; uint8_t v___y_1860_; 
v___x_1855_ = lean_array_uget_borrowed(v_as_1839_, v_i_1840_);
v_value_1856_ = lean_ctor_get(v___x_1855_, 1);
v___x_1857_ = lean_box(v_pu_1837_);
lean_inc_ref(v_f_1838_);
v___x_1858_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJp_go___boxed), 8, 2);
lean_closure_set(v___x_1858_, 0, v___x_1857_);
lean_closure_set(v___x_1858_, 1, v_f_1838_);
lean_inc_ref(v_value_1856_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_value_1856_, v___x_1858_, v___y_1843_, v___y_1844_, v___y_1845_, v___y_1846_);
v___y_1859_ = _res.v0;
v___y_1860_ = _res.v1;
}
if (v___y_1860_ == 0)
{
uint8_t v___x_1861_; 
v___x_1861_ = lean_unbox(v___y_1859_);
lean_dec(v___y_1859_);
if (v___x_1861_ == 0)
{
v_a_1849_ = v_b_1842_;
goto v___jp_1848_;
}
else
{
lean_object* v___x_1862_; 
lean_inc(v___x_1855_);
v___x_1862_ = lean_array_push(v_b_1842_, v___x_1855_);
v_a_1849_ = v___x_1862_;
goto v___jp_1848_;
}
}
else
{
uint8_t v_tag_1863_; 
lean_dec_ref(v_b_1842_);
lean_dec_ref(v_f_1838_);
v_tag_1863_ = 1;
struct lean_results_1 _res = {v___y_1859_, v_tag_1863_};
return _res;
}
}
else
{
uint8_t v_tag_1864_; 
lean_dec_ref(v_f_1838_);
v_tag_1864_ = 0;
struct lean_results_1 _res = {v_b_1842_, v_tag_1864_};
return _res;
}
v___jp_1848_:
{
size_t v___x_1850_; size_t v___x_1851_; 
v___x_1850_ = ((size_t)1ULL);
v___x_1851_ = lean_usize_add(v_i_1840_, v___x_1850_);
v_i_1840_ = v___x_1851_;
v_b_1842_ = v_a_1849_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJp_spec__0___boxed(lean_object* v_pu_1865_, lean_object* v_f_1866_, lean_object* v_as_1867_, lean_object* v_i_1868_, lean_object* v_stop_1869_, lean_object* v_b_1870_, lean_object* v___y_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_, lean_object* v___y_1874_, lean_object* v___y_1875_){
_start:
{
uint8_t v_pu_boxed_1876_; size_t v_i_boxed_1877_; size_t v_stop_boxed_1878_; lean_object* v_res_1879_; 
v_pu_boxed_1876_ = lean_unbox(v_pu_1865_);
v_i_boxed_1877_ = lean_unbox_usize(v_i_1868_);
lean_dec(v_i_1868_);
v_stop_boxed_1878_ = lean_unbox_usize(v_stop_1869_);
lean_dec(v_stop_1869_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJp_spec__0(v_pu_boxed_1876_, v_f_1866_, v_as_1867_, v_i_boxed_1877_, v_stop_boxed_1878_, v_b_1870_, v___y_1871_, v___y_1872_, v___y_1873_, v___y_1874_);
v_res_1879_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1879_, 0, _res.v0);
}
lean_dec(v___y_1874_);
lean_dec_ref(v___y_1873_);
lean_dec(v___y_1872_);
lean_dec_ref(v___y_1871_);
lean_dec_ref(v_as_1867_);
return v_res_1879_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_filterByJp(uint8_t v_pu_1880_, lean_object* v_f_1881_, lean_object* v_a_1882_, lean_object* v_a_1883_, lean_object* v_a_1884_, lean_object* v_a_1885_, lean_object* v_a_1886_){
_start:
{
lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; uint8_t v___x_1891_; 
v___x_1888_ = lean_unsigned_to_nat(0u);
v___x_1889_ = lean_array_get_size(v_a_1882_);
v___x_1890_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0));
v___x_1891_ = lean_nat_dec_lt(v___x_1888_, v___x_1889_);
if (v___x_1891_ == 0)
{
uint8_t v_tag_1892_; 
lean_dec_ref(v_f_1881_);
v_tag_1892_ = 0;
struct lean_results_1 _res = {v___x_1890_, v_tag_1892_};
return _res;
}
else
{
size_t v___x_1893_; size_t v___x_1894_; 
v___x_1893_ = ((size_t)0ULL);
v___x_1894_ = lean_usize_of_nat(v___x_1889_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJp_spec__0(v_pu_1880_, v_f_1881_, v_a_1882_, v___x_1893_, v___x_1894_, v___x_1890_, v_a_1883_, v_a_1884_, v_a_1885_, v_a_1886_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByJp___boxed(lean_object* v_pu_1897_, lean_object* v_f_1898_, lean_object* v_a_1899_, lean_object* v_a_1900_, lean_object* v_a_1901_, lean_object* v_a_1902_, lean_object* v_a_1903_, lean_object* v_a_1904_){
_start:
{
uint8_t v_pu_boxed_1905_; lean_object* v_res_1906_; 
v_pu_boxed_1905_ = lean_unbox(v_pu_1897_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_filterByJp(v_pu_boxed_1905_, v_f_1898_, v_a_1899_, v_a_1900_, v_a_1901_, v_a_1902_, v_a_1903_);
v_res_1906_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1906_, 0, _res.v0);
}
lean_dec(v_a_1903_);
lean_dec_ref(v_a_1902_);
lean_dec(v_a_1901_);
lean_dec_ref(v_a_1900_);
lean_dec_ref(v_a_1899_);
return v_res_1906_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go(uint8_t v_pu_1907_, lean_object* v_f_1908_, lean_object* v_a_1909_, lean_object* v_a_1910_, lean_object* v_a_1911_, lean_object* v_a_1912_, lean_object* v_a_1913_){
_start:
{
switch(lean_ptr_tag(v_a_1909_))
{
case 0:
{
lean_object* v_k_1915_; 
v_k_1915_ = lean_ctor_get(v_a_1909_, 1);
lean_inc_ref(v_k_1915_);
lean_dec_ref_known(v_a_1909_, 2);
v_a_1909_ = v_k_1915_;
goto _start;
}
case 1:
{
lean_object* v_decl_1918_; lean_object* v_k_1919_; lean_object* v___x_1920_; 
v_decl_1918_ = lean_ctor_get(v_a_1909_, 0);
lean_inc_ref_n(v_decl_1918_, 2);
v_k_1919_ = lean_ctor_get(v_a_1909_, 1);
lean_inc_ref(v_k_1919_);
lean_dec_ref_known(v_a_1909_, 2);
lean_inc_ref(v_f_1908_);
lean_inc(v_a_1913_);
lean_inc_ref(v_a_1912_);
lean_inc(v_a_1911_);
lean_inc_ref(v_a_1910_);
v___x_1920_ = lean_apply_6(v_f_1908_, v_decl_1918_, v_a_1910_, v_a_1911_, v_a_1912_, v_a_1913_, lean_box(0));
if (lean_ptr_tag(v___x_1920_) == 0)
{
lean_object* v_a_1921_; uint8_t v___x_1922_; 
v_a_1921_ = lean_ctor_get(v___x_1920_, 0);
lean_inc(v_a_1921_);
v___x_1922_ = lean_unbox(v_a_1921_);
lean_dec(v_a_1921_);
if (v___x_1922_ == 0)
{
lean_object* v_value_1923_; lean_object* v___y_1924_; uint8_t v___y_1925_; 
lean_dec_ref_known(v___x_1920_, 1);
v_value_1923_ = lean_ctor_get(v_decl_1918_, 4);
lean_inc_ref(v_value_1923_);
lean_dec_ref(v_decl_1918_);
lean_inc_ref(v_f_1908_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go(v_pu_1907_, v_f_1908_, v_value_1923_, v_a_1910_, v_a_1911_, v_a_1912_, v_a_1913_);
v___y_1924_ = _res.v0;
v___y_1925_ = _res.v1;
}
if (v___y_1925_ == 0)
{
uint8_t v___x_1926_; 
v___x_1926_ = lean_unbox(v___y_1924_);
if (v___x_1926_ == 0)
{
lean_dec(v___y_1924_);
v_a_1909_ = v_k_1919_;
goto _start;
}
else
{
lean_dec_ref(v_k_1919_);
lean_dec_ref(v_f_1908_);
struct lean_results_1 _res = {v___y_1924_, v___y_1925_};
return _res;
}
}
else
{
lean_dec_ref(v_k_1919_);
lean_dec_ref(v_f_1908_);
struct lean_results_1 _res = {v___y_1924_, v___y_1925_};
return _res;
}
}
else
{
lean_dec_ref(v_k_1919_);
lean_dec_ref(v_decl_1918_);
lean_dec_ref(v_f_1908_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1920_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1920_);
lean_dec_ref(v___x_1920_);
return _res;
}
}
else
{
lean_dec_ref(v_k_1919_);
lean_dec_ref(v_decl_1918_);
lean_dec_ref(v_f_1908_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1920_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1920_);
lean_dec_ref(v___x_1920_);
return _res;
}
}
case 2:
{
lean_object* v_decl_1929_; lean_object* v_k_1930_; lean_object* v___x_1931_; 
v_decl_1929_ = lean_ctor_get(v_a_1909_, 0);
lean_inc_ref_n(v_decl_1929_, 2);
v_k_1930_ = lean_ctor_get(v_a_1909_, 1);
lean_inc_ref(v_k_1930_);
lean_dec_ref_known(v_a_1909_, 2);
lean_inc_ref(v_f_1908_);
lean_inc(v_a_1913_);
lean_inc_ref(v_a_1912_);
lean_inc(v_a_1911_);
lean_inc_ref(v_a_1910_);
v___x_1931_ = lean_apply_6(v_f_1908_, v_decl_1929_, v_a_1910_, v_a_1911_, v_a_1912_, v_a_1913_, lean_box(0));
if (lean_ptr_tag(v___x_1931_) == 0)
{
lean_object* v_a_1932_; uint8_t v___x_1933_; 
v_a_1932_ = lean_ctor_get(v___x_1931_, 0);
lean_inc(v_a_1932_);
v___x_1933_ = lean_unbox(v_a_1932_);
lean_dec(v_a_1932_);
if (v___x_1933_ == 0)
{
lean_object* v_value_1934_; lean_object* v___y_1935_; uint8_t v___y_1936_; 
lean_dec_ref_known(v___x_1931_, 1);
v_value_1934_ = lean_ctor_get(v_decl_1929_, 4);
lean_inc_ref(v_value_1934_);
lean_dec_ref(v_decl_1929_);
lean_inc_ref(v_f_1908_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go(v_pu_1907_, v_f_1908_, v_value_1934_, v_a_1910_, v_a_1911_, v_a_1912_, v_a_1913_);
v___y_1935_ = _res.v0;
v___y_1936_ = _res.v1;
}
if (v___y_1936_ == 0)
{
uint8_t v___x_1937_; 
v___x_1937_ = lean_unbox(v___y_1935_);
if (v___x_1937_ == 0)
{
lean_dec(v___y_1935_);
v_a_1909_ = v_k_1930_;
goto _start;
}
else
{
lean_dec_ref(v_k_1930_);
lean_dec_ref(v_f_1908_);
struct lean_results_1 _res = {v___y_1935_, v___y_1936_};
return _res;
}
}
else
{
lean_dec_ref(v_k_1930_);
lean_dec_ref(v_f_1908_);
struct lean_results_1 _res = {v___y_1935_, v___y_1936_};
return _res;
}
}
else
{
lean_dec_ref(v_k_1930_);
lean_dec_ref(v_decl_1929_);
lean_dec_ref(v_f_1908_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1931_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1931_);
lean_dec_ref(v___x_1931_);
return _res;
}
}
else
{
lean_dec_ref(v_k_1930_);
lean_dec_ref(v_decl_1929_);
lean_dec_ref(v_f_1908_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1931_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1931_);
lean_dec_ref(v___x_1931_);
return _res;
}
}
case 4:
{
lean_object* v_cases_1940_; lean_object* v_alts_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; uint8_t v___x_1944_; 
v_cases_1940_ = lean_ctor_get(v_a_1909_, 0);
lean_inc_ref(v_cases_1940_);
lean_dec_ref_known(v_a_1909_, 1);
v_alts_1941_ = lean_ctor_get(v_cases_1940_, 3);
lean_inc_ref(v_alts_1941_);
lean_dec_ref(v_cases_1940_);
v___x_1942_ = lean_unsigned_to_nat(0u);
v___x_1943_ = lean_array_get_size(v_alts_1941_);
v___x_1944_ = lean_nat_dec_lt(v___x_1942_, v___x_1943_);
if (v___x_1944_ == 0)
{
uint8_t v_tag_1945_; lean_object* v___x_1946_; 
lean_dec_ref(v_alts_1941_);
lean_dec_ref(v_f_1908_);
v_tag_1945_ = 0;
v___x_1946_ = lean_box(v___x_1944_);
struct lean_results_1 _res = {v___x_1946_, v_tag_1945_};
return _res;
}
else
{
if (v___x_1944_ == 0)
{
uint8_t v_tag_1947_; lean_object* v___x_1948_; 
lean_dec_ref(v_alts_1941_);
lean_dec_ref(v_f_1908_);
v_tag_1947_ = 0;
v___x_1948_ = lean_box(v___x_1944_);
struct lean_results_1 _res = {v___x_1948_, v_tag_1947_};
return _res;
}
else
{
size_t v___x_1949_; size_t v___x_1950_; lean_object* v___y_1951_; uint8_t v___y_1952_; 
v___x_1949_ = ((size_t)0ULL);
v___x_1950_ = lean_usize_of_nat(v___x_1943_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go_spec__0(v_pu_1907_, v_f_1908_, v_alts_1941_, v___x_1949_, v___x_1950_, v_a_1910_, v_a_1911_, v_a_1912_, v_a_1913_);
v___y_1951_ = _res.v0;
v___y_1952_ = _res.v1;
}
lean_dec_ref(v_alts_1941_);
struct lean_results_1 _res = {v___y_1951_, v___y_1952_};
return _res;
}
}
}
case 7:
{
lean_object* v_k_1953_; 
v_k_1953_ = lean_ctor_get(v_a_1909_, 3);
lean_inc_ref(v_k_1953_);
lean_dec_ref_known(v_a_1909_, 4);
v_a_1909_ = v_k_1953_;
goto _start;
}
case 8:
{
lean_object* v_k_1956_; 
v_k_1956_ = lean_ctor_get(v_a_1909_, 3);
lean_inc_ref(v_k_1956_);
lean_dec_ref_known(v_a_1909_, 4);
v_a_1909_ = v_k_1956_;
goto _start;
}
case 9:
{
lean_object* v_k_1959_; 
v_k_1959_ = lean_ctor_get(v_a_1909_, 5);
lean_inc_ref(v_k_1959_);
lean_dec_ref_known(v_a_1909_, 6);
v_a_1909_ = v_k_1959_;
goto _start;
}
case 10:
{
lean_object* v_k_1962_; 
v_k_1962_ = lean_ctor_get(v_a_1909_, 2);
lean_inc_ref(v_k_1962_);
lean_dec_ref_known(v_a_1909_, 3);
v_a_1909_ = v_k_1962_;
goto _start;
}
case 11:
{
lean_object* v_k_1965_; 
v_k_1965_ = lean_ctor_get(v_a_1909_, 2);
lean_inc_ref(v_k_1965_);
lean_dec_ref_known(v_a_1909_, 3);
v_a_1909_ = v_k_1965_;
goto _start;
}
case 12:
{
lean_object* v_k_1968_; 
v_k_1968_ = lean_ctor_get(v_a_1909_, 3);
lean_inc_ref(v_k_1968_);
lean_dec_ref_known(v_a_1909_, 4);
v_a_1909_ = v_k_1968_;
goto _start;
}
case 13:
{
lean_object* v_k_1971_; 
v_k_1971_ = lean_ctor_get(v_a_1909_, 1);
lean_inc_ref(v_k_1971_);
lean_dec_ref_known(v_a_1909_, 2);
v_a_1909_ = v_k_1971_;
goto _start;
}
case 14:
{
lean_object* v_k_1974_; 
v_k_1974_ = lean_ctor_get(v_a_1909_, 3);
lean_inc_ref(v_k_1974_);
lean_dec_ref_known(v_a_1909_, 4);
v_a_1909_ = v_k_1974_;
goto _start;
}
default: 
{
uint8_t v___x_1977_; uint8_t v_tag_1978_; lean_object* v___x_1979_; 
lean_dec_ref(v_a_1909_);
lean_dec_ref(v_f_1908_);
v___x_1977_ = 0;
v_tag_1978_ = 0;
v___x_1979_ = lean_box(v___x_1977_);
struct lean_results_1 _res = {v___x_1979_, v_tag_1978_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go_spec__0(uint8_t v_pu_1980_, lean_object* v_f_1981_, lean_object* v_as_1982_, size_t v_i_1983_, size_t v_stop_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_, lean_object* v___y_1988_){
_start:
{
uint8_t v___x_1990_; 
v___x_1990_ = lean_usize_dec_eq(v_i_1983_, v_stop_1984_);
if (v___x_1990_ == 0)
{
uint8_t v___x_1991_; lean_object* v___y_1993_; lean_object* v___x_2003_; 
v___x_1991_ = 1;
v___x_2003_ = lean_array_uget_borrowed(v_as_1982_, v_i_1983_);
switch(lean_obj_tag(v___x_2003_))
{
case 0:
{
lean_object* v_code_2004_; 
v_code_2004_ = lean_ctor_get(v___x_2003_, 2);
lean_inc_ref(v_code_2004_);
v___y_1993_ = v_code_2004_;
goto v___jp_1992_;
}
case 1:
{
lean_object* v_code_2005_; 
v_code_2005_ = lean_ctor_get(v___x_2003_, 1);
lean_inc_ref(v_code_2005_);
v___y_1993_ = v_code_2005_;
goto v___jp_1992_;
}
case 2:
{
lean_object* v_code_2006_; 
v_code_2006_ = lean_ctor_get(v___x_2003_, 0);
lean_inc_ref(v_code_2006_);
v___y_1993_ = v_code_2006_;
goto v___jp_1992_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1992_:
{
lean_object* v___y_1994_; uint8_t v___y_1995_; 
lean_inc_ref(v_f_1981_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go(v_pu_1980_, v_f_1981_, v___y_1993_, v___y_1985_, v___y_1986_, v___y_1987_, v___y_1988_);
v___y_1994_ = _res.v0;
v___y_1995_ = _res.v1;
}
if (v___y_1995_ == 0)
{
uint8_t v___x_1996_; 
v___x_1996_ = lean_unbox(v___y_1994_);
lean_dec(v___y_1994_);
if (v___x_1996_ == 0)
{
size_t v___x_1997_; size_t v___x_1998_; 
v___x_1997_ = ((size_t)1ULL);
v___x_1998_ = lean_usize_add(v_i_1983_, v___x_1997_);
v_i_1983_ = v___x_1998_;
goto _start;
}
else
{
uint8_t v_tag_2001_; lean_object* v___x_2002_; 
lean_dec_ref(v_f_1981_);
v_tag_2001_ = 0;
v___x_2002_ = lean_box(v___x_1991_);
struct lean_results_1 _res = {v___x_2002_, v_tag_2001_};
return _res;
}
}
else
{
lean_dec_ref(v_f_1981_);
struct lean_results_1 _res = {v___y_1994_, v___y_1995_};
return _res;
}
}
}
else
{
uint8_t v___x_2007_; uint8_t v_tag_2008_; lean_object* v___x_2009_; 
lean_dec_ref(v_f_1981_);
v___x_2007_ = 0;
v_tag_2008_ = 0;
v___x_2009_ = lean_box(v___x_2007_);
struct lean_results_1 _res = {v___x_2009_, v_tag_2008_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go_spec__0___boxed(lean_object* v_pu_2010_, lean_object* v_f_2011_, lean_object* v_as_2012_, lean_object* v_i_2013_, lean_object* v_stop_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_){
_start:
{
uint8_t v_pu_boxed_2020_; size_t v_i_boxed_2021_; size_t v_stop_boxed_2022_; lean_object* v_res_2023_; 
v_pu_boxed_2020_ = lean_unbox(v_pu_2010_);
v_i_boxed_2021_ = lean_unbox_usize(v_i_2013_);
lean_dec(v_i_2013_);
v_stop_boxed_2022_ = lean_unbox_usize(v_stop_2014_);
lean_dec(v_stop_2014_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go_spec__0(v_pu_boxed_2020_, v_f_2011_, v_as_2012_, v_i_boxed_2021_, v_stop_boxed_2022_, v___y_2015_, v___y_2016_, v___y_2017_, v___y_2018_);
v_res_2023_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2023_, 0, _res.v0);
}
lean_dec(v___y_2018_);
lean_dec_ref(v___y_2017_);
lean_dec(v___y_2016_);
lean_dec_ref(v___y_2015_);
lean_dec_ref(v_as_2012_);
return v_res_2023_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go___boxed(lean_object* v_pu_2024_, lean_object* v_f_2025_, lean_object* v_a_2026_, lean_object* v_a_2027_, lean_object* v_a_2028_, lean_object* v_a_2029_, lean_object* v_a_2030_, lean_object* v_a_2031_){
_start:
{
uint8_t v_pu_boxed_2032_; lean_object* v_res_2033_; 
v_pu_boxed_2032_ = lean_unbox(v_pu_2024_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go(v_pu_boxed_2032_, v_f_2025_, v_a_2026_, v_a_2027_, v_a_2028_, v_a_2029_, v_a_2030_);
v_res_2033_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2033_, 0, _res.v0);
}
lean_dec(v_a_2030_);
lean_dec_ref(v_a_2029_);
lean_dec(v_a_2028_);
lean_dec_ref(v_a_2027_);
return v_res_2033_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFunDecl_spec__0(uint8_t v_pu_2034_, lean_object* v_f_2035_, lean_object* v_as_2036_, size_t v_i_2037_, size_t v_stop_2038_, lean_object* v_b_2039_, lean_object* v___y_2040_, lean_object* v___y_2041_, lean_object* v___y_2042_, lean_object* v___y_2043_){
_start:
{
lean_object* v_a_2046_; uint8_t v___x_2051_; 
v___x_2051_ = lean_usize_dec_eq(v_i_2037_, v_stop_2038_);
if (v___x_2051_ == 0)
{
lean_object* v___x_2052_; lean_object* v_value_2053_; lean_object* v___x_2054_; lean_object* v___x_2055_; lean_object* v___y_2056_; uint8_t v___y_2057_; 
v___x_2052_ = lean_array_uget_borrowed(v_as_2036_, v_i_2037_);
v_value_2053_ = lean_ctor_get(v___x_2052_, 1);
v___x_2054_ = lean_box(v_pu_2034_);
lean_inc_ref(v_f_2035_);
v___x_2055_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByFunDecl_go___boxed), 8, 2);
lean_closure_set(v___x_2055_, 0, v___x_2054_);
lean_closure_set(v___x_2055_, 1, v_f_2035_);
lean_inc_ref(v_value_2053_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_value_2053_, v___x_2055_, v___y_2040_, v___y_2041_, v___y_2042_, v___y_2043_);
v___y_2056_ = _res.v0;
v___y_2057_ = _res.v1;
}
if (v___y_2057_ == 0)
{
uint8_t v___x_2058_; 
v___x_2058_ = lean_unbox(v___y_2056_);
lean_dec(v___y_2056_);
if (v___x_2058_ == 0)
{
v_a_2046_ = v_b_2039_;
goto v___jp_2045_;
}
else
{
lean_object* v___x_2059_; 
lean_inc(v___x_2052_);
v___x_2059_ = lean_array_push(v_b_2039_, v___x_2052_);
v_a_2046_ = v___x_2059_;
goto v___jp_2045_;
}
}
else
{
uint8_t v_tag_2060_; 
lean_dec_ref(v_b_2039_);
lean_dec_ref(v_f_2035_);
v_tag_2060_ = 1;
struct lean_results_1 _res = {v___y_2056_, v_tag_2060_};
return _res;
}
}
else
{
uint8_t v_tag_2061_; 
lean_dec_ref(v_f_2035_);
v_tag_2061_ = 0;
struct lean_results_1 _res = {v_b_2039_, v_tag_2061_};
return _res;
}
v___jp_2045_:
{
size_t v___x_2047_; size_t v___x_2048_; 
v___x_2047_ = ((size_t)1ULL);
v___x_2048_ = lean_usize_add(v_i_2037_, v___x_2047_);
v_i_2037_ = v___x_2048_;
v_b_2039_ = v_a_2046_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFunDecl_spec__0___boxed(lean_object* v_pu_2062_, lean_object* v_f_2063_, lean_object* v_as_2064_, lean_object* v_i_2065_, lean_object* v_stop_2066_, lean_object* v_b_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_){
_start:
{
uint8_t v_pu_boxed_2073_; size_t v_i_boxed_2074_; size_t v_stop_boxed_2075_; lean_object* v_res_2076_; 
v_pu_boxed_2073_ = lean_unbox(v_pu_2062_);
v_i_boxed_2074_ = lean_unbox_usize(v_i_2065_);
lean_dec(v_i_2065_);
v_stop_boxed_2075_ = lean_unbox_usize(v_stop_2066_);
lean_dec(v_stop_2066_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFunDecl_spec__0(v_pu_boxed_2073_, v_f_2063_, v_as_2064_, v_i_boxed_2074_, v_stop_boxed_2075_, v_b_2067_, v___y_2068_, v___y_2069_, v___y_2070_, v___y_2071_);
v_res_2076_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2076_, 0, _res.v0);
}
lean_dec(v___y_2071_);
lean_dec_ref(v___y_2070_);
lean_dec(v___y_2069_);
lean_dec_ref(v___y_2068_);
lean_dec_ref(v_as_2064_);
return v_res_2076_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_filterByFunDecl(uint8_t v_pu_2077_, lean_object* v_f_2078_, lean_object* v_a_2079_, lean_object* v_a_2080_, lean_object* v_a_2081_, lean_object* v_a_2082_, lean_object* v_a_2083_){
_start:
{
lean_object* v___x_2085_; lean_object* v___x_2086_; lean_object* v___x_2087_; uint8_t v___x_2088_; 
v___x_2085_ = lean_unsigned_to_nat(0u);
v___x_2086_ = lean_array_get_size(v_a_2079_);
v___x_2087_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0));
v___x_2088_ = lean_nat_dec_lt(v___x_2085_, v___x_2086_);
if (v___x_2088_ == 0)
{
uint8_t v_tag_2089_; 
lean_dec_ref(v_f_2078_);
v_tag_2089_ = 0;
struct lean_results_1 _res = {v___x_2087_, v_tag_2089_};
return _res;
}
else
{
size_t v___x_2090_; size_t v___x_2091_; 
v___x_2090_ = ((size_t)0ULL);
v___x_2091_ = lean_usize_of_nat(v___x_2086_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByFunDecl_spec__0(v_pu_2077_, v_f_2078_, v_a_2079_, v___x_2090_, v___x_2091_, v___x_2087_, v_a_2080_, v_a_2081_, v_a_2082_, v_a_2083_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByFunDecl___boxed(lean_object* v_pu_2094_, lean_object* v_f_2095_, lean_object* v_a_2096_, lean_object* v_a_2097_, lean_object* v_a_2098_, lean_object* v_a_2099_, lean_object* v_a_2100_, lean_object* v_a_2101_){
_start:
{
uint8_t v_pu_boxed_2102_; lean_object* v_res_2103_; 
v_pu_boxed_2102_ = lean_unbox(v_pu_2094_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_filterByFunDecl(v_pu_boxed_2102_, v_f_2095_, v_a_2096_, v_a_2097_, v_a_2098_, v_a_2099_, v_a_2100_);
v_res_2103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2103_, 0, _res.v0);
}
lean_dec(v_a_2100_);
lean_dec_ref(v_a_2099_);
lean_dec(v_a_2098_);
lean_dec_ref(v_a_2097_);
lean_dec_ref(v_a_2096_);
return v_res_2103_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go(uint8_t v_pu_2104_, lean_object* v_f_2105_, lean_object* v_a_2106_, lean_object* v_a_2107_, lean_object* v_a_2108_, lean_object* v_a_2109_, lean_object* v_a_2110_){
_start:
{
switch(lean_ptr_tag(v_a_2106_))
{
case 0:
{
lean_object* v_k_2112_; 
v_k_2112_ = lean_ctor_get(v_a_2106_, 1);
lean_inc_ref(v_k_2112_);
lean_dec_ref_known(v_a_2106_, 2);
v_a_2106_ = v_k_2112_;
goto _start;
}
case 1:
{
lean_object* v_decl_2115_; lean_object* v_k_2116_; lean_object* v_value_2117_; lean_object* v___y_2118_; uint8_t v___y_2119_; 
v_decl_2115_ = lean_ctor_get(v_a_2106_, 0);
lean_inc_ref(v_decl_2115_);
v_k_2116_ = lean_ctor_get(v_a_2106_, 1);
lean_inc_ref(v_k_2116_);
lean_dec_ref_known(v_a_2106_, 2);
v_value_2117_ = lean_ctor_get(v_decl_2115_, 4);
lean_inc_ref(v_value_2117_);
lean_dec_ref(v_decl_2115_);
lean_inc_ref(v_f_2105_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go(v_pu_2104_, v_f_2105_, v_value_2117_, v_a_2107_, v_a_2108_, v_a_2109_, v_a_2110_);
v___y_2118_ = _res.v0;
v___y_2119_ = _res.v1;
}
if (v___y_2119_ == 0)
{
uint8_t v___x_2120_; 
v___x_2120_ = lean_unbox(v___y_2118_);
if (v___x_2120_ == 0)
{
lean_dec(v___y_2118_);
v_a_2106_ = v_k_2116_;
goto _start;
}
else
{
lean_dec_ref(v_k_2116_);
lean_dec_ref(v_f_2105_);
struct lean_results_1 _res = {v___y_2118_, v___y_2119_};
return _res;
}
}
else
{
lean_dec_ref(v_k_2116_);
lean_dec_ref(v_f_2105_);
struct lean_results_1 _res = {v___y_2118_, v___y_2119_};
return _res;
}
}
case 2:
{
lean_object* v_decl_2123_; lean_object* v_k_2124_; lean_object* v_value_2125_; lean_object* v___y_2126_; uint8_t v___y_2127_; 
v_decl_2123_ = lean_ctor_get(v_a_2106_, 0);
lean_inc_ref(v_decl_2123_);
v_k_2124_ = lean_ctor_get(v_a_2106_, 1);
lean_inc_ref(v_k_2124_);
lean_dec_ref_known(v_a_2106_, 2);
v_value_2125_ = lean_ctor_get(v_decl_2123_, 4);
lean_inc_ref(v_value_2125_);
lean_dec_ref(v_decl_2123_);
lean_inc_ref(v_f_2105_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go(v_pu_2104_, v_f_2105_, v_value_2125_, v_a_2107_, v_a_2108_, v_a_2109_, v_a_2110_);
v___y_2126_ = _res.v0;
v___y_2127_ = _res.v1;
}
if (v___y_2127_ == 0)
{
uint8_t v___x_2128_; 
v___x_2128_ = lean_unbox(v___y_2126_);
if (v___x_2128_ == 0)
{
lean_dec(v___y_2126_);
v_a_2106_ = v_k_2124_;
goto _start;
}
else
{
lean_dec_ref(v_k_2124_);
lean_dec_ref(v_f_2105_);
struct lean_results_1 _res = {v___y_2126_, v___y_2127_};
return _res;
}
}
else
{
lean_dec_ref(v_k_2124_);
lean_dec_ref(v_f_2105_);
struct lean_results_1 _res = {v___y_2126_, v___y_2127_};
return _res;
}
}
case 4:
{
lean_object* v_cases_2131_; lean_object* v___x_2132_; 
v_cases_2131_ = lean_ctor_get(v_a_2106_, 0);
lean_inc_ref_n(v_cases_2131_, 2);
lean_dec_ref_known(v_a_2106_, 1);
lean_inc_ref(v_f_2105_);
lean_inc(v_a_2110_);
lean_inc_ref(v_a_2109_);
lean_inc(v_a_2108_);
lean_inc_ref(v_a_2107_);
v___x_2132_ = lean_apply_6(v_f_2105_, v_cases_2131_, v_a_2107_, v_a_2108_, v_a_2109_, v_a_2110_, lean_box(0));
if (lean_ptr_tag(v___x_2132_) == 0)
{
lean_object* v_a_2133_; uint8_t v___x_2134_; 
v_a_2133_ = lean_ctor_get(v___x_2132_, 0);
lean_inc(v_a_2133_);
v___x_2134_ = lean_unbox(v_a_2133_);
lean_dec(v_a_2133_);
if (v___x_2134_ == 0)
{
lean_object* v_alts_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; uint8_t v___x_2138_; 
lean_dec_ref_known(v___x_2132_, 1);
v_alts_2135_ = lean_ctor_get(v_cases_2131_, 3);
lean_inc_ref(v_alts_2135_);
lean_dec_ref(v_cases_2131_);
v___x_2136_ = lean_unsigned_to_nat(0u);
v___x_2137_ = lean_array_get_size(v_alts_2135_);
v___x_2138_ = lean_nat_dec_lt(v___x_2136_, v___x_2137_);
if (v___x_2138_ == 0)
{
uint8_t v_tag_2139_; lean_object* v___x_2140_; 
lean_dec_ref(v_alts_2135_);
lean_dec_ref(v_f_2105_);
v_tag_2139_ = 0;
v___x_2140_ = lean_box(v___x_2138_);
struct lean_results_1 _res = {v___x_2140_, v_tag_2139_};
return _res;
}
else
{
if (v___x_2138_ == 0)
{
uint8_t v_tag_2141_; lean_object* v___x_2142_; 
lean_dec_ref(v_alts_2135_);
lean_dec_ref(v_f_2105_);
v_tag_2141_ = 0;
v___x_2142_ = lean_box(v___x_2138_);
struct lean_results_1 _res = {v___x_2142_, v_tag_2141_};
return _res;
}
else
{
size_t v___x_2143_; size_t v___x_2144_; lean_object* v___y_2145_; uint8_t v___y_2146_; 
v___x_2143_ = ((size_t)0ULL);
v___x_2144_ = lean_usize_of_nat(v___x_2137_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go_spec__0(v_pu_2104_, v_f_2105_, v_alts_2135_, v___x_2143_, v___x_2144_, v_a_2107_, v_a_2108_, v_a_2109_, v_a_2110_);
v___y_2145_ = _res.v0;
v___y_2146_ = _res.v1;
}
lean_dec_ref(v_alts_2135_);
struct lean_results_1 _res = {v___y_2145_, v___y_2146_};
return _res;
}
}
}
else
{
lean_dec_ref(v_cases_2131_);
lean_dec_ref(v_f_2105_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2132_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2132_);
lean_dec_ref(v___x_2132_);
return _res;
}
}
else
{
lean_dec_ref(v_cases_2131_);
lean_dec_ref(v_f_2105_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2132_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2132_);
lean_dec_ref(v___x_2132_);
return _res;
}
}
case 7:
{
lean_object* v_k_2147_; 
v_k_2147_ = lean_ctor_get(v_a_2106_, 3);
lean_inc_ref(v_k_2147_);
lean_dec_ref_known(v_a_2106_, 4);
v_a_2106_ = v_k_2147_;
goto _start;
}
case 8:
{
lean_object* v_k_2150_; 
v_k_2150_ = lean_ctor_get(v_a_2106_, 3);
lean_inc_ref(v_k_2150_);
lean_dec_ref_known(v_a_2106_, 4);
v_a_2106_ = v_k_2150_;
goto _start;
}
case 9:
{
lean_object* v_k_2153_; 
v_k_2153_ = lean_ctor_get(v_a_2106_, 5);
lean_inc_ref(v_k_2153_);
lean_dec_ref_known(v_a_2106_, 6);
v_a_2106_ = v_k_2153_;
goto _start;
}
case 10:
{
lean_object* v_k_2156_; 
v_k_2156_ = lean_ctor_get(v_a_2106_, 2);
lean_inc_ref(v_k_2156_);
lean_dec_ref_known(v_a_2106_, 3);
v_a_2106_ = v_k_2156_;
goto _start;
}
case 11:
{
lean_object* v_k_2159_; 
v_k_2159_ = lean_ctor_get(v_a_2106_, 2);
lean_inc_ref(v_k_2159_);
lean_dec_ref_known(v_a_2106_, 3);
v_a_2106_ = v_k_2159_;
goto _start;
}
case 12:
{
lean_object* v_k_2162_; 
v_k_2162_ = lean_ctor_get(v_a_2106_, 3);
lean_inc_ref(v_k_2162_);
lean_dec_ref_known(v_a_2106_, 4);
v_a_2106_ = v_k_2162_;
goto _start;
}
case 13:
{
lean_object* v_k_2165_; 
v_k_2165_ = lean_ctor_get(v_a_2106_, 1);
lean_inc_ref(v_k_2165_);
lean_dec_ref_known(v_a_2106_, 2);
v_a_2106_ = v_k_2165_;
goto _start;
}
case 14:
{
lean_object* v_k_2168_; 
v_k_2168_ = lean_ctor_get(v_a_2106_, 3);
lean_inc_ref(v_k_2168_);
lean_dec_ref_known(v_a_2106_, 4);
v_a_2106_ = v_k_2168_;
goto _start;
}
default: 
{
uint8_t v___x_2171_; uint8_t v_tag_2172_; lean_object* v___x_2173_; 
lean_dec_ref(v_a_2106_);
lean_dec_ref(v_f_2105_);
v___x_2171_ = 0;
v_tag_2172_ = 0;
v___x_2173_ = lean_box(v___x_2171_);
struct lean_results_1 _res = {v___x_2173_, v_tag_2172_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go_spec__0(uint8_t v_pu_2174_, lean_object* v_f_2175_, lean_object* v_as_2176_, size_t v_i_2177_, size_t v_stop_2178_, lean_object* v___y_2179_, lean_object* v___y_2180_, lean_object* v___y_2181_, lean_object* v___y_2182_){
_start:
{
uint8_t v___x_2184_; 
v___x_2184_ = lean_usize_dec_eq(v_i_2177_, v_stop_2178_);
if (v___x_2184_ == 0)
{
uint8_t v___x_2185_; lean_object* v___y_2187_; lean_object* v___x_2197_; 
v___x_2185_ = 1;
v___x_2197_ = lean_array_uget_borrowed(v_as_2176_, v_i_2177_);
switch(lean_obj_tag(v___x_2197_))
{
case 0:
{
lean_object* v_code_2198_; 
v_code_2198_ = lean_ctor_get(v___x_2197_, 2);
lean_inc_ref(v_code_2198_);
v___y_2187_ = v_code_2198_;
goto v___jp_2186_;
}
case 1:
{
lean_object* v_code_2199_; 
v_code_2199_ = lean_ctor_get(v___x_2197_, 1);
lean_inc_ref(v_code_2199_);
v___y_2187_ = v_code_2199_;
goto v___jp_2186_;
}
case 2:
{
lean_object* v_code_2200_; 
v_code_2200_ = lean_ctor_get(v___x_2197_, 0);
lean_inc_ref(v_code_2200_);
v___y_2187_ = v_code_2200_;
goto v___jp_2186_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2186_:
{
lean_object* v___y_2188_; uint8_t v___y_2189_; 
lean_inc_ref(v_f_2175_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go(v_pu_2174_, v_f_2175_, v___y_2187_, v___y_2179_, v___y_2180_, v___y_2181_, v___y_2182_);
v___y_2188_ = _res.v0;
v___y_2189_ = _res.v1;
}
if (v___y_2189_ == 0)
{
uint8_t v___x_2190_; 
v___x_2190_ = lean_unbox(v___y_2188_);
lean_dec(v___y_2188_);
if (v___x_2190_ == 0)
{
size_t v___x_2191_; size_t v___x_2192_; 
v___x_2191_ = ((size_t)1ULL);
v___x_2192_ = lean_usize_add(v_i_2177_, v___x_2191_);
v_i_2177_ = v___x_2192_;
goto _start;
}
else
{
uint8_t v_tag_2195_; lean_object* v___x_2196_; 
lean_dec_ref(v_f_2175_);
v_tag_2195_ = 0;
v___x_2196_ = lean_box(v___x_2185_);
struct lean_results_1 _res = {v___x_2196_, v_tag_2195_};
return _res;
}
}
else
{
lean_dec_ref(v_f_2175_);
struct lean_results_1 _res = {v___y_2188_, v___y_2189_};
return _res;
}
}
}
else
{
uint8_t v___x_2201_; uint8_t v_tag_2202_; lean_object* v___x_2203_; 
lean_dec_ref(v_f_2175_);
v___x_2201_ = 0;
v_tag_2202_ = 0;
v___x_2203_ = lean_box(v___x_2201_);
struct lean_results_1 _res = {v___x_2203_, v_tag_2202_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go_spec__0___boxed(lean_object* v_pu_2204_, lean_object* v_f_2205_, lean_object* v_as_2206_, lean_object* v_i_2207_, lean_object* v_stop_2208_, lean_object* v___y_2209_, lean_object* v___y_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_, lean_object* v___y_2213_){
_start:
{
uint8_t v_pu_boxed_2214_; size_t v_i_boxed_2215_; size_t v_stop_boxed_2216_; lean_object* v_res_2217_; 
v_pu_boxed_2214_ = lean_unbox(v_pu_2204_);
v_i_boxed_2215_ = lean_unbox_usize(v_i_2207_);
lean_dec(v_i_2207_);
v_stop_boxed_2216_ = lean_unbox_usize(v_stop_2208_);
lean_dec(v_stop_2208_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go_spec__0(v_pu_boxed_2214_, v_f_2205_, v_as_2206_, v_i_boxed_2215_, v_stop_boxed_2216_, v___y_2209_, v___y_2210_, v___y_2211_, v___y_2212_);
v_res_2217_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2217_, 0, _res.v0);
}
lean_dec(v___y_2212_);
lean_dec_ref(v___y_2211_);
lean_dec(v___y_2210_);
lean_dec_ref(v___y_2209_);
lean_dec_ref(v_as_2206_);
return v_res_2217_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go___boxed(lean_object* v_pu_2218_, lean_object* v_f_2219_, lean_object* v_a_2220_, lean_object* v_a_2221_, lean_object* v_a_2222_, lean_object* v_a_2223_, lean_object* v_a_2224_, lean_object* v_a_2225_){
_start:
{
uint8_t v_pu_boxed_2226_; lean_object* v_res_2227_; 
v_pu_boxed_2226_ = lean_unbox(v_pu_2218_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go(v_pu_boxed_2226_, v_f_2219_, v_a_2220_, v_a_2221_, v_a_2222_, v_a_2223_, v_a_2224_);
v_res_2227_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2227_, 0, _res.v0);
}
lean_dec(v_a_2224_);
lean_dec_ref(v_a_2223_);
lean_dec(v_a_2222_);
lean_dec_ref(v_a_2221_);
return v_res_2227_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByCases_spec__0(uint8_t v_pu_2228_, lean_object* v_f_2229_, lean_object* v_as_2230_, size_t v_i_2231_, size_t v_stop_2232_, lean_object* v_b_2233_, lean_object* v___y_2234_, lean_object* v___y_2235_, lean_object* v___y_2236_, lean_object* v___y_2237_){
_start:
{
lean_object* v_a_2240_; uint8_t v___x_2245_; 
v___x_2245_ = lean_usize_dec_eq(v_i_2231_, v_stop_2232_);
if (v___x_2245_ == 0)
{
lean_object* v___x_2246_; lean_object* v_value_2247_; lean_object* v___x_2248_; lean_object* v___x_2249_; lean_object* v___y_2250_; uint8_t v___y_2251_; 
v___x_2246_ = lean_array_uget_borrowed(v_as_2230_, v_i_2231_);
v_value_2247_ = lean_ctor_get(v___x_2246_, 1);
v___x_2248_ = lean_box(v_pu_2228_);
lean_inc_ref(v_f_2229_);
v___x_2249_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByCases_go___boxed), 8, 2);
lean_closure_set(v___x_2249_, 0, v___x_2248_);
lean_closure_set(v___x_2249_, 1, v_f_2229_);
lean_inc_ref(v_value_2247_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_value_2247_, v___x_2249_, v___y_2234_, v___y_2235_, v___y_2236_, v___y_2237_);
v___y_2250_ = _res.v0;
v___y_2251_ = _res.v1;
}
if (v___y_2251_ == 0)
{
uint8_t v___x_2252_; 
v___x_2252_ = lean_unbox(v___y_2250_);
lean_dec(v___y_2250_);
if (v___x_2252_ == 0)
{
v_a_2240_ = v_b_2233_;
goto v___jp_2239_;
}
else
{
lean_object* v___x_2253_; 
lean_inc(v___x_2246_);
v___x_2253_ = lean_array_push(v_b_2233_, v___x_2246_);
v_a_2240_ = v___x_2253_;
goto v___jp_2239_;
}
}
else
{
uint8_t v_tag_2254_; 
lean_dec_ref(v_b_2233_);
lean_dec_ref(v_f_2229_);
v_tag_2254_ = 1;
struct lean_results_1 _res = {v___y_2250_, v_tag_2254_};
return _res;
}
}
else
{
uint8_t v_tag_2255_; 
lean_dec_ref(v_f_2229_);
v_tag_2255_ = 0;
struct lean_results_1 _res = {v_b_2233_, v_tag_2255_};
return _res;
}
v___jp_2239_:
{
size_t v___x_2241_; size_t v___x_2242_; 
v___x_2241_ = ((size_t)1ULL);
v___x_2242_ = lean_usize_add(v_i_2231_, v___x_2241_);
v_i_2231_ = v___x_2242_;
v_b_2233_ = v_a_2240_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByCases_spec__0___boxed(lean_object* v_pu_2256_, lean_object* v_f_2257_, lean_object* v_as_2258_, lean_object* v_i_2259_, lean_object* v_stop_2260_, lean_object* v_b_2261_, lean_object* v___y_2262_, lean_object* v___y_2263_, lean_object* v___y_2264_, lean_object* v___y_2265_, lean_object* v___y_2266_){
_start:
{
uint8_t v_pu_boxed_2267_; size_t v_i_boxed_2268_; size_t v_stop_boxed_2269_; lean_object* v_res_2270_; 
v_pu_boxed_2267_ = lean_unbox(v_pu_2256_);
v_i_boxed_2268_ = lean_unbox_usize(v_i_2259_);
lean_dec(v_i_2259_);
v_stop_boxed_2269_ = lean_unbox_usize(v_stop_2260_);
lean_dec(v_stop_2260_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByCases_spec__0(v_pu_boxed_2267_, v_f_2257_, v_as_2258_, v_i_boxed_2268_, v_stop_boxed_2269_, v_b_2261_, v___y_2262_, v___y_2263_, v___y_2264_, v___y_2265_);
v_res_2270_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2270_, 0, _res.v0);
}
lean_dec(v___y_2265_);
lean_dec_ref(v___y_2264_);
lean_dec(v___y_2263_);
lean_dec_ref(v___y_2262_);
lean_dec_ref(v_as_2258_);
return v_res_2270_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_filterByCases(uint8_t v_pu_2271_, lean_object* v_f_2272_, lean_object* v_a_2273_, lean_object* v_a_2274_, lean_object* v_a_2275_, lean_object* v_a_2276_, lean_object* v_a_2277_){
_start:
{
lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; uint8_t v___x_2282_; 
v___x_2279_ = lean_unsigned_to_nat(0u);
v___x_2280_ = lean_array_get_size(v_a_2273_);
v___x_2281_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0));
v___x_2282_ = lean_nat_dec_lt(v___x_2279_, v___x_2280_);
if (v___x_2282_ == 0)
{
uint8_t v_tag_2283_; 
lean_dec_ref(v_f_2272_);
v_tag_2283_ = 0;
struct lean_results_1 _res = {v___x_2281_, v_tag_2283_};
return _res;
}
else
{
size_t v___x_2284_; size_t v___x_2285_; 
v___x_2284_ = ((size_t)0ULL);
v___x_2285_ = lean_usize_of_nat(v___x_2280_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByCases_spec__0(v_pu_2271_, v_f_2272_, v_a_2273_, v___x_2284_, v___x_2285_, v___x_2281_, v_a_2274_, v_a_2275_, v_a_2276_, v_a_2277_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByCases___boxed(lean_object* v_pu_2288_, lean_object* v_f_2289_, lean_object* v_a_2290_, lean_object* v_a_2291_, lean_object* v_a_2292_, lean_object* v_a_2293_, lean_object* v_a_2294_, lean_object* v_a_2295_){
_start:
{
uint8_t v_pu_boxed_2296_; lean_object* v_res_2297_; 
v_pu_boxed_2296_ = lean_unbox(v_pu_2288_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_filterByCases(v_pu_boxed_2296_, v_f_2289_, v_a_2290_, v_a_2291_, v_a_2292_, v_a_2293_, v_a_2294_);
v_res_2297_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2297_, 0, _res.v0);
}
lean_dec(v_a_2294_);
lean_dec_ref(v_a_2293_);
lean_dec(v_a_2292_);
lean_dec_ref(v_a_2291_);
lean_dec_ref(v_a_2290_);
return v_res_2297_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go(uint8_t v_pu_2298_, lean_object* v_f_2299_, lean_object* v_a_2300_, lean_object* v_a_2301_, lean_object* v_a_2302_, lean_object* v_a_2303_, lean_object* v_a_2304_){
_start:
{
switch(lean_ptr_tag(v_a_2300_))
{
case 0:
{
lean_object* v_k_2306_; 
v_k_2306_ = lean_ctor_get(v_a_2300_, 1);
lean_inc_ref(v_k_2306_);
lean_dec_ref_known(v_a_2300_, 2);
v_a_2300_ = v_k_2306_;
goto _start;
}
case 1:
{
lean_object* v_decl_2309_; lean_object* v_k_2310_; lean_object* v_value_2311_; lean_object* v___y_2312_; uint8_t v___y_2313_; 
v_decl_2309_ = lean_ctor_get(v_a_2300_, 0);
lean_inc_ref(v_decl_2309_);
v_k_2310_ = lean_ctor_get(v_a_2300_, 1);
lean_inc_ref(v_k_2310_);
lean_dec_ref_known(v_a_2300_, 2);
v_value_2311_ = lean_ctor_get(v_decl_2309_, 4);
lean_inc_ref(v_value_2311_);
lean_dec_ref(v_decl_2309_);
lean_inc_ref(v_f_2299_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go(v_pu_2298_, v_f_2299_, v_value_2311_, v_a_2301_, v_a_2302_, v_a_2303_, v_a_2304_);
v___y_2312_ = _res.v0;
v___y_2313_ = _res.v1;
}
if (v___y_2313_ == 0)
{
uint8_t v___x_2314_; 
v___x_2314_ = lean_unbox(v___y_2312_);
if (v___x_2314_ == 0)
{
lean_dec(v___y_2312_);
v_a_2300_ = v_k_2310_;
goto _start;
}
else
{
lean_dec_ref(v_k_2310_);
lean_dec_ref(v_f_2299_);
struct lean_results_1 _res = {v___y_2312_, v___y_2313_};
return _res;
}
}
else
{
lean_dec_ref(v_k_2310_);
lean_dec_ref(v_f_2299_);
struct lean_results_1 _res = {v___y_2312_, v___y_2313_};
return _res;
}
}
case 2:
{
lean_object* v_decl_2317_; lean_object* v_k_2318_; lean_object* v_value_2319_; lean_object* v___y_2320_; uint8_t v___y_2321_; 
v_decl_2317_ = lean_ctor_get(v_a_2300_, 0);
lean_inc_ref(v_decl_2317_);
v_k_2318_ = lean_ctor_get(v_a_2300_, 1);
lean_inc_ref(v_k_2318_);
lean_dec_ref_known(v_a_2300_, 2);
v_value_2319_ = lean_ctor_get(v_decl_2317_, 4);
lean_inc_ref(v_value_2319_);
lean_dec_ref(v_decl_2317_);
lean_inc_ref(v_f_2299_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go(v_pu_2298_, v_f_2299_, v_value_2319_, v_a_2301_, v_a_2302_, v_a_2303_, v_a_2304_);
v___y_2320_ = _res.v0;
v___y_2321_ = _res.v1;
}
if (v___y_2321_ == 0)
{
uint8_t v___x_2322_; 
v___x_2322_ = lean_unbox(v___y_2320_);
if (v___x_2322_ == 0)
{
lean_dec(v___y_2320_);
v_a_2300_ = v_k_2318_;
goto _start;
}
else
{
lean_dec_ref(v_k_2318_);
lean_dec_ref(v_f_2299_);
struct lean_results_1 _res = {v___y_2320_, v___y_2321_};
return _res;
}
}
else
{
lean_dec_ref(v_k_2318_);
lean_dec_ref(v_f_2299_);
struct lean_results_1 _res = {v___y_2320_, v___y_2321_};
return _res;
}
}
case 3:
{
lean_object* v_fvarId_2325_; lean_object* v_args_2326_; lean_object* v___x_2327_; 
v_fvarId_2325_ = lean_ctor_get(v_a_2300_, 0);
lean_inc(v_fvarId_2325_);
v_args_2326_ = lean_ctor_get(v_a_2300_, 1);
lean_inc_ref(v_args_2326_);
lean_dec_ref_known(v_a_2300_, 2);
lean_inc(v_a_2304_);
lean_inc_ref(v_a_2303_);
lean_inc(v_a_2302_);
lean_inc_ref(v_a_2301_);
v___x_2327_ = lean_apply_7(v_f_2299_, v_fvarId_2325_, v_args_2326_, v_a_2301_, v_a_2302_, v_a_2303_, v_a_2304_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2327_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2327_);
lean_dec_ref(v___x_2327_);
return _res;
}
case 4:
{
lean_object* v_cases_2328_; lean_object* v_alts_2329_; lean_object* v___x_2330_; lean_object* v___x_2331_; uint8_t v___x_2332_; 
v_cases_2328_ = lean_ctor_get(v_a_2300_, 0);
lean_inc_ref(v_cases_2328_);
lean_dec_ref_known(v_a_2300_, 1);
v_alts_2329_ = lean_ctor_get(v_cases_2328_, 3);
lean_inc_ref(v_alts_2329_);
lean_dec_ref(v_cases_2328_);
v___x_2330_ = lean_unsigned_to_nat(0u);
v___x_2331_ = lean_array_get_size(v_alts_2329_);
v___x_2332_ = lean_nat_dec_lt(v___x_2330_, v___x_2331_);
if (v___x_2332_ == 0)
{
uint8_t v_tag_2333_; lean_object* v___x_2334_; 
lean_dec_ref(v_alts_2329_);
lean_dec_ref(v_f_2299_);
v_tag_2333_ = 0;
v___x_2334_ = lean_box(v___x_2332_);
struct lean_results_1 _res = {v___x_2334_, v_tag_2333_};
return _res;
}
else
{
if (v___x_2332_ == 0)
{
uint8_t v_tag_2335_; lean_object* v___x_2336_; 
lean_dec_ref(v_alts_2329_);
lean_dec_ref(v_f_2299_);
v_tag_2335_ = 0;
v___x_2336_ = lean_box(v___x_2332_);
struct lean_results_1 _res = {v___x_2336_, v_tag_2335_};
return _res;
}
else
{
size_t v___x_2337_; size_t v___x_2338_; lean_object* v___y_2339_; uint8_t v___y_2340_; 
v___x_2337_ = ((size_t)0ULL);
v___x_2338_ = lean_usize_of_nat(v___x_2331_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go_spec__0(v_pu_2298_, v_f_2299_, v_alts_2329_, v___x_2337_, v___x_2338_, v_a_2301_, v_a_2302_, v_a_2303_, v_a_2304_);
v___y_2339_ = _res.v0;
v___y_2340_ = _res.v1;
}
lean_dec_ref(v_alts_2329_);
struct lean_results_1 _res = {v___y_2339_, v___y_2340_};
return _res;
}
}
}
case 7:
{
lean_object* v_k_2341_; 
v_k_2341_ = lean_ctor_get(v_a_2300_, 3);
lean_inc_ref(v_k_2341_);
lean_dec_ref_known(v_a_2300_, 4);
v_a_2300_ = v_k_2341_;
goto _start;
}
case 8:
{
lean_object* v_k_2344_; 
v_k_2344_ = lean_ctor_get(v_a_2300_, 3);
lean_inc_ref(v_k_2344_);
lean_dec_ref_known(v_a_2300_, 4);
v_a_2300_ = v_k_2344_;
goto _start;
}
case 9:
{
lean_object* v_k_2347_; 
v_k_2347_ = lean_ctor_get(v_a_2300_, 5);
lean_inc_ref(v_k_2347_);
lean_dec_ref_known(v_a_2300_, 6);
v_a_2300_ = v_k_2347_;
goto _start;
}
case 10:
{
lean_object* v_k_2350_; 
v_k_2350_ = lean_ctor_get(v_a_2300_, 2);
lean_inc_ref(v_k_2350_);
lean_dec_ref_known(v_a_2300_, 3);
v_a_2300_ = v_k_2350_;
goto _start;
}
case 11:
{
lean_object* v_k_2353_; 
v_k_2353_ = lean_ctor_get(v_a_2300_, 2);
lean_inc_ref(v_k_2353_);
lean_dec_ref_known(v_a_2300_, 3);
v_a_2300_ = v_k_2353_;
goto _start;
}
case 12:
{
lean_object* v_k_2356_; 
v_k_2356_ = lean_ctor_get(v_a_2300_, 3);
lean_inc_ref(v_k_2356_);
lean_dec_ref_known(v_a_2300_, 4);
v_a_2300_ = v_k_2356_;
goto _start;
}
case 13:
{
lean_object* v_k_2359_; 
v_k_2359_ = lean_ctor_get(v_a_2300_, 1);
lean_inc_ref(v_k_2359_);
lean_dec_ref_known(v_a_2300_, 2);
v_a_2300_ = v_k_2359_;
goto _start;
}
case 14:
{
lean_object* v_k_2362_; 
v_k_2362_ = lean_ctor_get(v_a_2300_, 3);
lean_inc_ref(v_k_2362_);
lean_dec_ref_known(v_a_2300_, 4);
v_a_2300_ = v_k_2362_;
goto _start;
}
default: 
{
uint8_t v___x_2365_; uint8_t v_tag_2366_; lean_object* v___x_2367_; 
lean_dec_ref(v_a_2300_);
lean_dec_ref(v_f_2299_);
v___x_2365_ = 0;
v_tag_2366_ = 0;
v___x_2367_ = lean_box(v___x_2365_);
struct lean_results_1 _res = {v___x_2367_, v_tag_2366_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go_spec__0(uint8_t v_pu_2368_, lean_object* v_f_2369_, lean_object* v_as_2370_, size_t v_i_2371_, size_t v_stop_2372_, lean_object* v___y_2373_, lean_object* v___y_2374_, lean_object* v___y_2375_, lean_object* v___y_2376_){
_start:
{
uint8_t v___x_2378_; 
v___x_2378_ = lean_usize_dec_eq(v_i_2371_, v_stop_2372_);
if (v___x_2378_ == 0)
{
uint8_t v___x_2379_; lean_object* v___y_2381_; lean_object* v___x_2391_; 
v___x_2379_ = 1;
v___x_2391_ = lean_array_uget_borrowed(v_as_2370_, v_i_2371_);
switch(lean_obj_tag(v___x_2391_))
{
case 0:
{
lean_object* v_code_2392_; 
v_code_2392_ = lean_ctor_get(v___x_2391_, 2);
lean_inc_ref(v_code_2392_);
v___y_2381_ = v_code_2392_;
goto v___jp_2380_;
}
case 1:
{
lean_object* v_code_2393_; 
v_code_2393_ = lean_ctor_get(v___x_2391_, 1);
lean_inc_ref(v_code_2393_);
v___y_2381_ = v_code_2393_;
goto v___jp_2380_;
}
case 2:
{
lean_object* v_code_2394_; 
v_code_2394_ = lean_ctor_get(v___x_2391_, 0);
lean_inc_ref(v_code_2394_);
v___y_2381_ = v_code_2394_;
goto v___jp_2380_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2380_:
{
lean_object* v___y_2382_; uint8_t v___y_2383_; 
lean_inc_ref(v_f_2369_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go(v_pu_2368_, v_f_2369_, v___y_2381_, v___y_2373_, v___y_2374_, v___y_2375_, v___y_2376_);
v___y_2382_ = _res.v0;
v___y_2383_ = _res.v1;
}
if (v___y_2383_ == 0)
{
uint8_t v___x_2384_; 
v___x_2384_ = lean_unbox(v___y_2382_);
lean_dec(v___y_2382_);
if (v___x_2384_ == 0)
{
size_t v___x_2385_; size_t v___x_2386_; 
v___x_2385_ = ((size_t)1ULL);
v___x_2386_ = lean_usize_add(v_i_2371_, v___x_2385_);
v_i_2371_ = v___x_2386_;
goto _start;
}
else
{
uint8_t v_tag_2389_; lean_object* v___x_2390_; 
lean_dec_ref(v_f_2369_);
v_tag_2389_ = 0;
v___x_2390_ = lean_box(v___x_2379_);
struct lean_results_1 _res = {v___x_2390_, v_tag_2389_};
return _res;
}
}
else
{
lean_dec_ref(v_f_2369_);
struct lean_results_1 _res = {v___y_2382_, v___y_2383_};
return _res;
}
}
}
else
{
uint8_t v___x_2395_; uint8_t v_tag_2396_; lean_object* v___x_2397_; 
lean_dec_ref(v_f_2369_);
v___x_2395_ = 0;
v_tag_2396_ = 0;
v___x_2397_ = lean_box(v___x_2395_);
struct lean_results_1 _res = {v___x_2397_, v_tag_2396_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go_spec__0___boxed(lean_object* v_pu_2398_, lean_object* v_f_2399_, lean_object* v_as_2400_, lean_object* v_i_2401_, lean_object* v_stop_2402_, lean_object* v___y_2403_, lean_object* v___y_2404_, lean_object* v___y_2405_, lean_object* v___y_2406_, lean_object* v___y_2407_){
_start:
{
uint8_t v_pu_boxed_2408_; size_t v_i_boxed_2409_; size_t v_stop_boxed_2410_; lean_object* v_res_2411_; 
v_pu_boxed_2408_ = lean_unbox(v_pu_2398_);
v_i_boxed_2409_ = lean_unbox_usize(v_i_2401_);
lean_dec(v_i_2401_);
v_stop_boxed_2410_ = lean_unbox_usize(v_stop_2402_);
lean_dec(v_stop_2402_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go_spec__0(v_pu_boxed_2408_, v_f_2399_, v_as_2400_, v_i_boxed_2409_, v_stop_boxed_2410_, v___y_2403_, v___y_2404_, v___y_2405_, v___y_2406_);
v_res_2411_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2411_, 0, _res.v0);
}
lean_dec(v___y_2406_);
lean_dec_ref(v___y_2405_);
lean_dec(v___y_2404_);
lean_dec_ref(v___y_2403_);
lean_dec_ref(v_as_2400_);
return v_res_2411_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go___boxed(lean_object* v_pu_2412_, lean_object* v_f_2413_, lean_object* v_a_2414_, lean_object* v_a_2415_, lean_object* v_a_2416_, lean_object* v_a_2417_, lean_object* v_a_2418_, lean_object* v_a_2419_){
_start:
{
uint8_t v_pu_boxed_2420_; lean_object* v_res_2421_; 
v_pu_boxed_2420_ = lean_unbox(v_pu_2412_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go(v_pu_boxed_2420_, v_f_2413_, v_a_2414_, v_a_2415_, v_a_2416_, v_a_2417_, v_a_2418_);
v_res_2421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2421_, 0, _res.v0);
}
lean_dec(v_a_2418_);
lean_dec_ref(v_a_2417_);
lean_dec(v_a_2416_);
lean_dec_ref(v_a_2415_);
return v_res_2421_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJmp_spec__0(uint8_t v_pu_2422_, lean_object* v_f_2423_, lean_object* v_as_2424_, size_t v_i_2425_, size_t v_stop_2426_, lean_object* v_b_2427_, lean_object* v___y_2428_, lean_object* v___y_2429_, lean_object* v___y_2430_, lean_object* v___y_2431_){
_start:
{
lean_object* v_a_2434_; uint8_t v___x_2439_; 
v___x_2439_ = lean_usize_dec_eq(v_i_2425_, v_stop_2426_);
if (v___x_2439_ == 0)
{
lean_object* v___x_2440_; lean_object* v_value_2441_; lean_object* v___x_2442_; lean_object* v___x_2443_; lean_object* v___y_2444_; uint8_t v___y_2445_; 
v___x_2440_ = lean_array_uget_borrowed(v_as_2424_, v_i_2425_);
v_value_2441_ = lean_ctor_get(v___x_2440_, 1);
v___x_2442_ = lean_box(v_pu_2422_);
lean_inc_ref(v_f_2423_);
v___x_2443_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByJmp_go___boxed), 8, 2);
lean_closure_set(v___x_2443_, 0, v___x_2442_);
lean_closure_set(v___x_2443_, 1, v_f_2423_);
lean_inc_ref(v_value_2441_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_value_2441_, v___x_2443_, v___y_2428_, v___y_2429_, v___y_2430_, v___y_2431_);
v___y_2444_ = _res.v0;
v___y_2445_ = _res.v1;
}
if (v___y_2445_ == 0)
{
uint8_t v___x_2446_; 
v___x_2446_ = lean_unbox(v___y_2444_);
lean_dec(v___y_2444_);
if (v___x_2446_ == 0)
{
v_a_2434_ = v_b_2427_;
goto v___jp_2433_;
}
else
{
lean_object* v___x_2447_; 
lean_inc(v___x_2440_);
v___x_2447_ = lean_array_push(v_b_2427_, v___x_2440_);
v_a_2434_ = v___x_2447_;
goto v___jp_2433_;
}
}
else
{
uint8_t v_tag_2448_; 
lean_dec_ref(v_b_2427_);
lean_dec_ref(v_f_2423_);
v_tag_2448_ = 1;
struct lean_results_1 _res = {v___y_2444_, v_tag_2448_};
return _res;
}
}
else
{
uint8_t v_tag_2449_; 
lean_dec_ref(v_f_2423_);
v_tag_2449_ = 0;
struct lean_results_1 _res = {v_b_2427_, v_tag_2449_};
return _res;
}
v___jp_2433_:
{
size_t v___x_2435_; size_t v___x_2436_; 
v___x_2435_ = ((size_t)1ULL);
v___x_2436_ = lean_usize_add(v_i_2425_, v___x_2435_);
v_i_2425_ = v___x_2436_;
v_b_2427_ = v_a_2434_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJmp_spec__0___boxed(lean_object* v_pu_2450_, lean_object* v_f_2451_, lean_object* v_as_2452_, lean_object* v_i_2453_, lean_object* v_stop_2454_, lean_object* v_b_2455_, lean_object* v___y_2456_, lean_object* v___y_2457_, lean_object* v___y_2458_, lean_object* v___y_2459_, lean_object* v___y_2460_){
_start:
{
uint8_t v_pu_boxed_2461_; size_t v_i_boxed_2462_; size_t v_stop_boxed_2463_; lean_object* v_res_2464_; 
v_pu_boxed_2461_ = lean_unbox(v_pu_2450_);
v_i_boxed_2462_ = lean_unbox_usize(v_i_2453_);
lean_dec(v_i_2453_);
v_stop_boxed_2463_ = lean_unbox_usize(v_stop_2454_);
lean_dec(v_stop_2454_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJmp_spec__0(v_pu_boxed_2461_, v_f_2451_, v_as_2452_, v_i_boxed_2462_, v_stop_boxed_2463_, v_b_2455_, v___y_2456_, v___y_2457_, v___y_2458_, v___y_2459_);
v_res_2464_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2464_, 0, _res.v0);
}
lean_dec(v___y_2459_);
lean_dec_ref(v___y_2458_);
lean_dec(v___y_2457_);
lean_dec_ref(v___y_2456_);
lean_dec_ref(v_as_2452_);
return v_res_2464_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_filterByJmp(uint8_t v_pu_2465_, lean_object* v_f_2466_, lean_object* v_a_2467_, lean_object* v_a_2468_, lean_object* v_a_2469_, lean_object* v_a_2470_, lean_object* v_a_2471_){
_start:
{
lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; uint8_t v___x_2476_; 
v___x_2473_ = lean_unsigned_to_nat(0u);
v___x_2474_ = lean_array_get_size(v_a_2467_);
v___x_2475_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0));
v___x_2476_ = lean_nat_dec_lt(v___x_2473_, v___x_2474_);
if (v___x_2476_ == 0)
{
uint8_t v_tag_2477_; 
lean_dec_ref(v_f_2466_);
v_tag_2477_ = 0;
struct lean_results_1 _res = {v___x_2475_, v_tag_2477_};
return _res;
}
else
{
size_t v___x_2478_; size_t v___x_2479_; 
v___x_2478_ = ((size_t)0ULL);
v___x_2479_ = lean_usize_of_nat(v___x_2474_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByJmp_spec__0(v_pu_2465_, v_f_2466_, v_a_2467_, v___x_2478_, v___x_2479_, v___x_2475_, v_a_2468_, v_a_2469_, v_a_2470_, v_a_2471_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByJmp___boxed(lean_object* v_pu_2482_, lean_object* v_f_2483_, lean_object* v_a_2484_, lean_object* v_a_2485_, lean_object* v_a_2486_, lean_object* v_a_2487_, lean_object* v_a_2488_, lean_object* v_a_2489_){
_start:
{
uint8_t v_pu_boxed_2490_; lean_object* v_res_2491_; 
v_pu_boxed_2490_ = lean_unbox(v_pu_2482_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_filterByJmp(v_pu_boxed_2490_, v_f_2483_, v_a_2484_, v_a_2485_, v_a_2486_, v_a_2487_, v_a_2488_);
v_res_2491_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2491_, 0, _res.v0);
}
lean_dec(v_a_2488_);
lean_dec_ref(v_a_2487_);
lean_dec(v_a_2486_);
lean_dec_ref(v_a_2485_);
lean_dec_ref(v_a_2484_);
return v_res_2491_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go_spec__1(lean_object* v_f_2492_, lean_object* v_as_2493_, size_t v_i_2494_, size_t v_stop_2495_, lean_object* v___y_2496_, lean_object* v___y_2497_, lean_object* v___y_2498_, lean_object* v___y_2499_){
_start:
{
uint8_t v___x_2506_; 
v___x_2506_ = lean_usize_dec_eq(v_i_2494_, v_stop_2495_);
if (v___x_2506_ == 0)
{
lean_object* v___x_2507_; 
v___x_2507_ = lean_array_uget_borrowed(v_as_2493_, v_i_2494_);
if (lean_obj_tag(v___x_2507_) == 1)
{
lean_object* v_fvarId_2508_; uint8_t v___x_2509_; lean_object* v___x_2510_; 
v_fvarId_2508_ = lean_ctor_get(v___x_2507_, 0);
v___x_2509_ = 1;
lean_inc_ref(v_f_2492_);
lean_inc(v___y_2499_);
lean_inc_ref(v___y_2498_);
lean_inc(v___y_2497_);
lean_inc_ref(v___y_2496_);
lean_inc(v_fvarId_2508_);
v___x_2510_ = lean_apply_6(v_f_2492_, v_fvarId_2508_, v___y_2496_, v___y_2497_, v___y_2498_, v___y_2499_, lean_box(0));
if (lean_ptr_tag(v___x_2510_) == 0)
{
lean_object* v_a_2511_; uint8_t v___x_2512_; 
v_a_2511_ = lean_ctor_get(v___x_2510_, 0);
lean_inc(v_a_2511_);
lean_dec_ref_known(v___x_2510_, 1);
v___x_2512_ = lean_unbox(v_a_2511_);
lean_dec(v_a_2511_);
if (v___x_2512_ == 0)
{
goto v___jp_2501_;
}
else
{
uint8_t v_tag_2513_; lean_object* v___x_2514_; 
lean_dec_ref(v_f_2492_);
v_tag_2513_ = 0;
v___x_2514_ = lean_box(v___x_2509_);
struct lean_results_1 _res = {v___x_2514_, v_tag_2513_};
return _res;
}
}
else
{
lean_dec_ref(v_f_2492_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2510_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2510_);
lean_dec_ref(v___x_2510_);
return _res;
}
}
else
{
goto v___jp_2501_;
}
}
else
{
uint8_t v___x_2515_; uint8_t v_tag_2516_; lean_object* v___x_2517_; 
lean_dec_ref(v_f_2492_);
v___x_2515_ = 0;
v_tag_2516_ = 0;
v___x_2517_ = lean_box(v___x_2515_);
struct lean_results_1 _res = {v___x_2517_, v_tag_2516_};
return _res;
}
v___jp_2501_:
{
size_t v___x_2502_; size_t v___x_2503_; 
v___x_2502_ = ((size_t)1ULL);
v___x_2503_ = lean_usize_add(v_i_2494_, v___x_2502_);
v_i_2494_ = v___x_2503_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go_spec__1___boxed(lean_object* v_f_2518_, lean_object* v_as_2519_, lean_object* v_i_2520_, lean_object* v_stop_2521_, lean_object* v___y_2522_, lean_object* v___y_2523_, lean_object* v___y_2524_, lean_object* v___y_2525_, lean_object* v___y_2526_){
_start:
{
size_t v_i_boxed_2527_; size_t v_stop_boxed_2528_; lean_object* v_res_2529_; 
v_i_boxed_2527_ = lean_unbox_usize(v_i_2520_);
lean_dec(v_i_2520_);
v_stop_boxed_2528_ = lean_unbox_usize(v_stop_2521_);
lean_dec(v_stop_2521_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go_spec__1(v_f_2518_, v_as_2519_, v_i_boxed_2527_, v_stop_boxed_2528_, v___y_2522_, v___y_2523_, v___y_2524_, v___y_2525_);
v_res_2529_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2529_, 0, _res.v0);
}
lean_dec(v___y_2525_);
lean_dec_ref(v___y_2524_);
lean_dec(v___y_2523_);
lean_dec_ref(v___y_2522_);
lean_dec_ref(v_as_2519_);
return v_res_2529_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go(uint8_t v_pu_2530_, lean_object* v_f_2531_, lean_object* v_a_2532_, lean_object* v_a_2533_, lean_object* v_a_2534_, lean_object* v_a_2535_, lean_object* v_a_2536_){
_start:
{
switch(lean_ptr_tag(v_a_2532_))
{
case 0:
{
lean_object* v_k_2538_; 
v_k_2538_ = lean_ctor_get(v_a_2532_, 1);
lean_inc_ref(v_k_2538_);
lean_dec_ref_known(v_a_2532_, 2);
v_a_2532_ = v_k_2538_;
goto _start;
}
case 1:
{
lean_object* v_decl_2541_; lean_object* v_k_2542_; lean_object* v_value_2543_; lean_object* v___y_2544_; uint8_t v___y_2545_; 
v_decl_2541_ = lean_ctor_get(v_a_2532_, 0);
lean_inc_ref(v_decl_2541_);
v_k_2542_ = lean_ctor_get(v_a_2532_, 1);
lean_inc_ref(v_k_2542_);
lean_dec_ref_known(v_a_2532_, 2);
v_value_2543_ = lean_ctor_get(v_decl_2541_, 4);
lean_inc_ref(v_value_2543_);
lean_dec_ref(v_decl_2541_);
lean_inc_ref(v_f_2531_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go(v_pu_2530_, v_f_2531_, v_value_2543_, v_a_2533_, v_a_2534_, v_a_2535_, v_a_2536_);
v___y_2544_ = _res.v0;
v___y_2545_ = _res.v1;
}
if (v___y_2545_ == 0)
{
uint8_t v___x_2546_; 
v___x_2546_ = lean_unbox(v___y_2544_);
if (v___x_2546_ == 0)
{
lean_dec(v___y_2544_);
v_a_2532_ = v_k_2542_;
goto _start;
}
else
{
lean_dec_ref(v_k_2542_);
lean_dec_ref(v_f_2531_);
struct lean_results_1 _res = {v___y_2544_, v___y_2545_};
return _res;
}
}
else
{
lean_dec_ref(v_k_2542_);
lean_dec_ref(v_f_2531_);
struct lean_results_1 _res = {v___y_2544_, v___y_2545_};
return _res;
}
}
case 2:
{
lean_object* v_decl_2549_; lean_object* v_k_2550_; lean_object* v_value_2551_; lean_object* v___y_2552_; uint8_t v___y_2553_; 
v_decl_2549_ = lean_ctor_get(v_a_2532_, 0);
lean_inc_ref(v_decl_2549_);
v_k_2550_ = lean_ctor_get(v_a_2532_, 1);
lean_inc_ref(v_k_2550_);
lean_dec_ref_known(v_a_2532_, 2);
v_value_2551_ = lean_ctor_get(v_decl_2549_, 4);
lean_inc_ref(v_value_2551_);
lean_dec_ref(v_decl_2549_);
lean_inc_ref(v_f_2531_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go(v_pu_2530_, v_f_2531_, v_value_2551_, v_a_2533_, v_a_2534_, v_a_2535_, v_a_2536_);
v___y_2552_ = _res.v0;
v___y_2553_ = _res.v1;
}
if (v___y_2553_ == 0)
{
uint8_t v___x_2554_; 
v___x_2554_ = lean_unbox(v___y_2552_);
if (v___x_2554_ == 0)
{
lean_dec(v___y_2552_);
v_a_2532_ = v_k_2550_;
goto _start;
}
else
{
lean_dec_ref(v_k_2550_);
lean_dec_ref(v_f_2531_);
struct lean_results_1 _res = {v___y_2552_, v___y_2553_};
return _res;
}
}
else
{
lean_dec_ref(v_k_2550_);
lean_dec_ref(v_f_2531_);
struct lean_results_1 _res = {v___y_2552_, v___y_2553_};
return _res;
}
}
case 4:
{
lean_object* v_cases_2557_; lean_object* v_alts_2558_; lean_object* v___x_2559_; lean_object* v___x_2560_; uint8_t v___x_2561_; 
v_cases_2557_ = lean_ctor_get(v_a_2532_, 0);
lean_inc_ref(v_cases_2557_);
lean_dec_ref_known(v_a_2532_, 1);
v_alts_2558_ = lean_ctor_get(v_cases_2557_, 3);
lean_inc_ref(v_alts_2558_);
lean_dec_ref(v_cases_2557_);
v___x_2559_ = lean_unsigned_to_nat(0u);
v___x_2560_ = lean_array_get_size(v_alts_2558_);
v___x_2561_ = lean_nat_dec_lt(v___x_2559_, v___x_2560_);
if (v___x_2561_ == 0)
{
uint8_t v_tag_2562_; lean_object* v___x_2563_; 
lean_dec_ref(v_alts_2558_);
lean_dec_ref(v_f_2531_);
v_tag_2562_ = 0;
v___x_2563_ = lean_box(v___x_2561_);
struct lean_results_1 _res = {v___x_2563_, v_tag_2562_};
return _res;
}
else
{
if (v___x_2561_ == 0)
{
uint8_t v_tag_2564_; lean_object* v___x_2565_; 
lean_dec_ref(v_alts_2558_);
lean_dec_ref(v_f_2531_);
v_tag_2564_ = 0;
v___x_2565_ = lean_box(v___x_2561_);
struct lean_results_1 _res = {v___x_2565_, v_tag_2564_};
return _res;
}
else
{
size_t v___x_2566_; size_t v___x_2567_; lean_object* v___y_2568_; uint8_t v___y_2569_; 
v___x_2566_ = ((size_t)0ULL);
v___x_2567_ = lean_usize_of_nat(v___x_2560_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go_spec__0(v_pu_2530_, v_f_2531_, v_alts_2558_, v___x_2566_, v___x_2567_, v_a_2533_, v_a_2534_, v_a_2535_, v_a_2536_);
v___y_2568_ = _res.v0;
v___y_2569_ = _res.v1;
}
lean_dec_ref(v_alts_2558_);
struct lean_results_1 _res = {v___y_2568_, v___y_2569_};
return _res;
}
}
}
case 5:
{
lean_object* v_fvarId_2570_; lean_object* v___x_2571_; 
v_fvarId_2570_ = lean_ctor_get(v_a_2532_, 0);
lean_inc(v_fvarId_2570_);
lean_dec_ref_known(v_a_2532_, 1);
lean_inc(v_a_2536_);
lean_inc_ref(v_a_2535_);
lean_inc(v_a_2534_);
lean_inc_ref(v_a_2533_);
v___x_2571_ = lean_apply_6(v_f_2531_, v_fvarId_2570_, v_a_2533_, v_a_2534_, v_a_2535_, v_a_2536_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2571_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2571_);
lean_dec_ref(v___x_2571_);
return _res;
}
case 7:
{
lean_object* v_k_2572_; 
v_k_2572_ = lean_ctor_get(v_a_2532_, 3);
lean_inc_ref(v_k_2572_);
lean_dec_ref_known(v_a_2532_, 4);
v_a_2532_ = v_k_2572_;
goto _start;
}
case 8:
{
lean_object* v_k_2575_; 
v_k_2575_ = lean_ctor_get(v_a_2532_, 3);
lean_inc_ref(v_k_2575_);
lean_dec_ref_known(v_a_2532_, 4);
v_a_2532_ = v_k_2575_;
goto _start;
}
case 9:
{
lean_object* v_k_2578_; 
v_k_2578_ = lean_ctor_get(v_a_2532_, 5);
lean_inc_ref(v_k_2578_);
lean_dec_ref_known(v_a_2532_, 6);
v_a_2532_ = v_k_2578_;
goto _start;
}
case 10:
{
lean_object* v_k_2581_; 
v_k_2581_ = lean_ctor_get(v_a_2532_, 2);
lean_inc_ref(v_k_2581_);
lean_dec_ref_known(v_a_2532_, 3);
v_a_2532_ = v_k_2581_;
goto _start;
}
case 11:
{
lean_object* v_k_2584_; 
v_k_2584_ = lean_ctor_get(v_a_2532_, 2);
lean_inc_ref(v_k_2584_);
lean_dec_ref_known(v_a_2532_, 3);
v_a_2532_ = v_k_2584_;
goto _start;
}
case 12:
{
lean_object* v_k_2587_; 
v_k_2587_ = lean_ctor_get(v_a_2532_, 3);
lean_inc_ref(v_k_2587_);
lean_dec_ref_known(v_a_2532_, 4);
v_a_2532_ = v_k_2587_;
goto _start;
}
case 13:
{
lean_object* v_k_2590_; 
v_k_2590_ = lean_ctor_get(v_a_2532_, 1);
lean_inc_ref(v_k_2590_);
lean_dec_ref_known(v_a_2532_, 2);
v_a_2532_ = v_k_2590_;
goto _start;
}
case 14:
{
lean_object* v_k_2593_; 
v_k_2593_ = lean_ctor_get(v_a_2532_, 3);
lean_inc_ref(v_k_2593_);
lean_dec_ref_known(v_a_2532_, 4);
v_a_2532_ = v_k_2593_;
goto _start;
}
case 15:
{
lean_object* v_args_2596_; lean_object* v___x_2597_; lean_object* v___x_2598_; uint8_t v___x_2599_; 
v_args_2596_ = lean_ctor_get(v_a_2532_, 0);
lean_inc_ref(v_args_2596_);
lean_dec_ref_known(v_a_2532_, 1);
v___x_2597_ = lean_unsigned_to_nat(0u);
v___x_2598_ = lean_array_get_size(v_args_2596_);
v___x_2599_ = lean_nat_dec_lt(v___x_2597_, v___x_2598_);
if (v___x_2599_ == 0)
{
uint8_t v_tag_2600_; lean_object* v___x_2601_; 
lean_dec_ref(v_args_2596_);
lean_dec_ref(v_f_2531_);
v_tag_2600_ = 0;
v___x_2601_ = lean_box(v___x_2599_);
struct lean_results_1 _res = {v___x_2601_, v_tag_2600_};
return _res;
}
else
{
if (v___x_2599_ == 0)
{
uint8_t v_tag_2602_; lean_object* v___x_2603_; 
lean_dec_ref(v_args_2596_);
lean_dec_ref(v_f_2531_);
v_tag_2602_ = 0;
v___x_2603_ = lean_box(v___x_2599_);
struct lean_results_1 _res = {v___x_2603_, v_tag_2602_};
return _res;
}
else
{
size_t v___x_2604_; size_t v___x_2605_; lean_object* v___y_2606_; uint8_t v___y_2607_; 
v___x_2604_ = ((size_t)0ULL);
v___x_2605_ = lean_usize_of_nat(v___x_2598_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go_spec__1(v_f_2531_, v_args_2596_, v___x_2604_, v___x_2605_, v_a_2533_, v_a_2534_, v_a_2535_, v_a_2536_);
v___y_2606_ = _res.v0;
v___y_2607_ = _res.v1;
}
lean_dec_ref(v_args_2596_);
struct lean_results_1 _res = {v___y_2606_, v___y_2607_};
return _res;
}
}
}
default: 
{
uint8_t v___x_2608_; uint8_t v_tag_2609_; lean_object* v___x_2610_; 
lean_dec_ref(v_a_2532_);
lean_dec_ref(v_f_2531_);
v___x_2608_ = 0;
v_tag_2609_ = 0;
v___x_2610_ = lean_box(v___x_2608_);
struct lean_results_1 _res = {v___x_2610_, v_tag_2609_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go_spec__0(uint8_t v_pu_2611_, lean_object* v_f_2612_, lean_object* v_as_2613_, size_t v_i_2614_, size_t v_stop_2615_, lean_object* v___y_2616_, lean_object* v___y_2617_, lean_object* v___y_2618_, lean_object* v___y_2619_){
_start:
{
uint8_t v___x_2621_; 
v___x_2621_ = lean_usize_dec_eq(v_i_2614_, v_stop_2615_);
if (v___x_2621_ == 0)
{
uint8_t v___x_2622_; lean_object* v___y_2624_; lean_object* v___x_2634_; 
v___x_2622_ = 1;
v___x_2634_ = lean_array_uget_borrowed(v_as_2613_, v_i_2614_);
switch(lean_obj_tag(v___x_2634_))
{
case 0:
{
lean_object* v_code_2635_; 
v_code_2635_ = lean_ctor_get(v___x_2634_, 2);
lean_inc_ref(v_code_2635_);
v___y_2624_ = v_code_2635_;
goto v___jp_2623_;
}
case 1:
{
lean_object* v_code_2636_; 
v_code_2636_ = lean_ctor_get(v___x_2634_, 1);
lean_inc_ref(v_code_2636_);
v___y_2624_ = v_code_2636_;
goto v___jp_2623_;
}
case 2:
{
lean_object* v_code_2637_; 
v_code_2637_ = lean_ctor_get(v___x_2634_, 0);
lean_inc_ref(v_code_2637_);
v___y_2624_ = v_code_2637_;
goto v___jp_2623_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2623_:
{
lean_object* v___y_2625_; uint8_t v___y_2626_; 
lean_inc_ref(v_f_2612_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go(v_pu_2611_, v_f_2612_, v___y_2624_, v___y_2616_, v___y_2617_, v___y_2618_, v___y_2619_);
v___y_2625_ = _res.v0;
v___y_2626_ = _res.v1;
}
if (v___y_2626_ == 0)
{
uint8_t v___x_2627_; 
v___x_2627_ = lean_unbox(v___y_2625_);
lean_dec(v___y_2625_);
if (v___x_2627_ == 0)
{
size_t v___x_2628_; size_t v___x_2629_; 
v___x_2628_ = ((size_t)1ULL);
v___x_2629_ = lean_usize_add(v_i_2614_, v___x_2628_);
v_i_2614_ = v___x_2629_;
goto _start;
}
else
{
uint8_t v_tag_2632_; lean_object* v___x_2633_; 
lean_dec_ref(v_f_2612_);
v_tag_2632_ = 0;
v___x_2633_ = lean_box(v___x_2622_);
struct lean_results_1 _res = {v___x_2633_, v_tag_2632_};
return _res;
}
}
else
{
lean_dec_ref(v_f_2612_);
struct lean_results_1 _res = {v___y_2625_, v___y_2626_};
return _res;
}
}
}
else
{
uint8_t v___x_2638_; uint8_t v_tag_2639_; lean_object* v___x_2640_; 
lean_dec_ref(v_f_2612_);
v___x_2638_ = 0;
v_tag_2639_ = 0;
v___x_2640_ = lean_box(v___x_2638_);
struct lean_results_1 _res = {v___x_2640_, v_tag_2639_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go_spec__0___boxed(lean_object* v_pu_2641_, lean_object* v_f_2642_, lean_object* v_as_2643_, lean_object* v_i_2644_, lean_object* v_stop_2645_, lean_object* v___y_2646_, lean_object* v___y_2647_, lean_object* v___y_2648_, lean_object* v___y_2649_, lean_object* v___y_2650_){
_start:
{
uint8_t v_pu_boxed_2651_; size_t v_i_boxed_2652_; size_t v_stop_boxed_2653_; lean_object* v_res_2654_; 
v_pu_boxed_2651_ = lean_unbox(v_pu_2641_);
v_i_boxed_2652_ = lean_unbox_usize(v_i_2644_);
lean_dec(v_i_2644_);
v_stop_boxed_2653_ = lean_unbox_usize(v_stop_2645_);
lean_dec(v_stop_2645_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go_spec__0(v_pu_boxed_2651_, v_f_2642_, v_as_2643_, v_i_boxed_2652_, v_stop_boxed_2653_, v___y_2646_, v___y_2647_, v___y_2648_, v___y_2649_);
v_res_2654_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2654_, 0, _res.v0);
}
lean_dec(v___y_2649_);
lean_dec_ref(v___y_2648_);
lean_dec(v___y_2647_);
lean_dec_ref(v___y_2646_);
lean_dec_ref(v_as_2643_);
return v_res_2654_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go___boxed(lean_object* v_pu_2655_, lean_object* v_f_2656_, lean_object* v_a_2657_, lean_object* v_a_2658_, lean_object* v_a_2659_, lean_object* v_a_2660_, lean_object* v_a_2661_, lean_object* v_a_2662_){
_start:
{
uint8_t v_pu_boxed_2663_; lean_object* v_res_2664_; 
v_pu_boxed_2663_ = lean_unbox(v_pu_2655_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go(v_pu_boxed_2663_, v_f_2656_, v_a_2657_, v_a_2658_, v_a_2659_, v_a_2660_, v_a_2661_);
v_res_2664_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2664_, 0, _res.v0);
}
lean_dec(v_a_2661_);
lean_dec_ref(v_a_2660_);
lean_dec(v_a_2659_);
lean_dec_ref(v_a_2658_);
return v_res_2664_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByReturn_spec__0(uint8_t v_pu_2665_, lean_object* v_f_2666_, lean_object* v_as_2667_, size_t v_i_2668_, size_t v_stop_2669_, lean_object* v_b_2670_, lean_object* v___y_2671_, lean_object* v___y_2672_, lean_object* v___y_2673_, lean_object* v___y_2674_){
_start:
{
lean_object* v_a_2677_; uint8_t v___x_2682_; 
v___x_2682_ = lean_usize_dec_eq(v_i_2668_, v_stop_2669_);
if (v___x_2682_ == 0)
{
lean_object* v___x_2683_; lean_object* v_value_2684_; lean_object* v___x_2685_; lean_object* v___x_2686_; lean_object* v___y_2687_; uint8_t v___y_2688_; 
v___x_2683_ = lean_array_uget_borrowed(v_as_2667_, v_i_2668_);
v_value_2684_ = lean_ctor_get(v___x_2683_, 1);
v___x_2685_ = lean_box(v_pu_2665_);
lean_inc_ref(v_f_2666_);
v___x_2686_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByReturn_go___boxed), 8, 2);
lean_closure_set(v___x_2686_, 0, v___x_2685_);
lean_closure_set(v___x_2686_, 1, v_f_2666_);
lean_inc_ref(v_value_2684_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_value_2684_, v___x_2686_, v___y_2671_, v___y_2672_, v___y_2673_, v___y_2674_);
v___y_2687_ = _res.v0;
v___y_2688_ = _res.v1;
}
if (v___y_2688_ == 0)
{
uint8_t v___x_2689_; 
v___x_2689_ = lean_unbox(v___y_2687_);
lean_dec(v___y_2687_);
if (v___x_2689_ == 0)
{
v_a_2677_ = v_b_2670_;
goto v___jp_2676_;
}
else
{
lean_object* v___x_2690_; 
lean_inc(v___x_2683_);
v___x_2690_ = lean_array_push(v_b_2670_, v___x_2683_);
v_a_2677_ = v___x_2690_;
goto v___jp_2676_;
}
}
else
{
uint8_t v_tag_2691_; 
lean_dec_ref(v_b_2670_);
lean_dec_ref(v_f_2666_);
v_tag_2691_ = 1;
struct lean_results_1 _res = {v___y_2687_, v_tag_2691_};
return _res;
}
}
else
{
uint8_t v_tag_2692_; 
lean_dec_ref(v_f_2666_);
v_tag_2692_ = 0;
struct lean_results_1 _res = {v_b_2670_, v_tag_2692_};
return _res;
}
v___jp_2676_:
{
size_t v___x_2678_; size_t v___x_2679_; 
v___x_2678_ = ((size_t)1ULL);
v___x_2679_ = lean_usize_add(v_i_2668_, v___x_2678_);
v_i_2668_ = v___x_2679_;
v_b_2670_ = v_a_2677_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByReturn_spec__0___boxed(lean_object* v_pu_2693_, lean_object* v_f_2694_, lean_object* v_as_2695_, lean_object* v_i_2696_, lean_object* v_stop_2697_, lean_object* v_b_2698_, lean_object* v___y_2699_, lean_object* v___y_2700_, lean_object* v___y_2701_, lean_object* v___y_2702_, lean_object* v___y_2703_){
_start:
{
uint8_t v_pu_boxed_2704_; size_t v_i_boxed_2705_; size_t v_stop_boxed_2706_; lean_object* v_res_2707_; 
v_pu_boxed_2704_ = lean_unbox(v_pu_2693_);
v_i_boxed_2705_ = lean_unbox_usize(v_i_2696_);
lean_dec(v_i_2696_);
v_stop_boxed_2706_ = lean_unbox_usize(v_stop_2697_);
lean_dec(v_stop_2697_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByReturn_spec__0(v_pu_boxed_2704_, v_f_2694_, v_as_2695_, v_i_boxed_2705_, v_stop_boxed_2706_, v_b_2698_, v___y_2699_, v___y_2700_, v___y_2701_, v___y_2702_);
v_res_2707_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2707_, 0, _res.v0);
}
lean_dec(v___y_2702_);
lean_dec_ref(v___y_2701_);
lean_dec(v___y_2700_);
lean_dec_ref(v___y_2699_);
lean_dec_ref(v_as_2695_);
return v_res_2707_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_filterByReturn(uint8_t v_pu_2708_, lean_object* v_f_2709_, lean_object* v_a_2710_, lean_object* v_a_2711_, lean_object* v_a_2712_, lean_object* v_a_2713_, lean_object* v_a_2714_){
_start:
{
lean_object* v___x_2716_; lean_object* v___x_2717_; lean_object* v___x_2718_; uint8_t v___x_2719_; 
v___x_2716_ = lean_unsigned_to_nat(0u);
v___x_2717_ = lean_array_get_size(v_a_2710_);
v___x_2718_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0));
v___x_2719_ = lean_nat_dec_lt(v___x_2716_, v___x_2717_);
if (v___x_2719_ == 0)
{
uint8_t v_tag_2720_; 
lean_dec_ref(v_f_2709_);
v_tag_2720_ = 0;
struct lean_results_1 _res = {v___x_2718_, v_tag_2720_};
return _res;
}
else
{
size_t v___x_2721_; size_t v___x_2722_; 
v___x_2721_ = ((size_t)0ULL);
v___x_2722_ = lean_usize_of_nat(v___x_2717_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByReturn_spec__0(v_pu_2708_, v_f_2709_, v_a_2710_, v___x_2721_, v___x_2722_, v___x_2718_, v_a_2711_, v_a_2712_, v_a_2713_, v_a_2714_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByReturn___boxed(lean_object* v_pu_2725_, lean_object* v_f_2726_, lean_object* v_a_2727_, lean_object* v_a_2728_, lean_object* v_a_2729_, lean_object* v_a_2730_, lean_object* v_a_2731_, lean_object* v_a_2732_){
_start:
{
uint8_t v_pu_boxed_2733_; lean_object* v_res_2734_; 
v_pu_boxed_2733_ = lean_unbox(v_pu_2725_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_filterByReturn(v_pu_boxed_2733_, v_f_2726_, v_a_2727_, v_a_2728_, v_a_2729_, v_a_2730_, v_a_2731_);
v_res_2734_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2734_, 0, _res.v0);
}
lean_dec(v_a_2731_);
lean_dec_ref(v_a_2730_);
lean_dec(v_a_2729_);
lean_dec_ref(v_a_2728_);
lean_dec_ref(v_a_2727_);
return v_res_2734_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go(uint8_t v_pu_2735_, lean_object* v_f_2736_, lean_object* v_a_2737_, lean_object* v_a_2738_, lean_object* v_a_2739_, lean_object* v_a_2740_, lean_object* v_a_2741_){
_start:
{
switch(lean_ptr_tag(v_a_2737_))
{
case 0:
{
lean_object* v_k_2743_; 
v_k_2743_ = lean_ctor_get(v_a_2737_, 1);
lean_inc_ref(v_k_2743_);
lean_dec_ref_known(v_a_2737_, 2);
v_a_2737_ = v_k_2743_;
goto _start;
}
case 1:
{
lean_object* v_decl_2746_; lean_object* v_k_2747_; lean_object* v_value_2748_; lean_object* v___y_2749_; uint8_t v___y_2750_; 
v_decl_2746_ = lean_ctor_get(v_a_2737_, 0);
lean_inc_ref(v_decl_2746_);
v_k_2747_ = lean_ctor_get(v_a_2737_, 1);
lean_inc_ref(v_k_2747_);
lean_dec_ref_known(v_a_2737_, 2);
v_value_2748_ = lean_ctor_get(v_decl_2746_, 4);
lean_inc_ref(v_value_2748_);
lean_dec_ref(v_decl_2746_);
lean_inc_ref(v_f_2736_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go(v_pu_2735_, v_f_2736_, v_value_2748_, v_a_2738_, v_a_2739_, v_a_2740_, v_a_2741_);
v___y_2749_ = _res.v0;
v___y_2750_ = _res.v1;
}
if (v___y_2750_ == 0)
{
uint8_t v___x_2751_; 
v___x_2751_ = lean_unbox(v___y_2749_);
if (v___x_2751_ == 0)
{
lean_dec(v___y_2749_);
v_a_2737_ = v_k_2747_;
goto _start;
}
else
{
lean_dec_ref(v_k_2747_);
lean_dec_ref(v_f_2736_);
struct lean_results_1 _res = {v___y_2749_, v___y_2750_};
return _res;
}
}
else
{
lean_dec_ref(v_k_2747_);
lean_dec_ref(v_f_2736_);
struct lean_results_1 _res = {v___y_2749_, v___y_2750_};
return _res;
}
}
case 2:
{
lean_object* v_decl_2754_; lean_object* v_k_2755_; lean_object* v_value_2756_; lean_object* v___y_2757_; uint8_t v___y_2758_; 
v_decl_2754_ = lean_ctor_get(v_a_2737_, 0);
lean_inc_ref(v_decl_2754_);
v_k_2755_ = lean_ctor_get(v_a_2737_, 1);
lean_inc_ref(v_k_2755_);
lean_dec_ref_known(v_a_2737_, 2);
v_value_2756_ = lean_ctor_get(v_decl_2754_, 4);
lean_inc_ref(v_value_2756_);
lean_dec_ref(v_decl_2754_);
lean_inc_ref(v_f_2736_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go(v_pu_2735_, v_f_2736_, v_value_2756_, v_a_2738_, v_a_2739_, v_a_2740_, v_a_2741_);
v___y_2757_ = _res.v0;
v___y_2758_ = _res.v1;
}
if (v___y_2758_ == 0)
{
uint8_t v___x_2759_; 
v___x_2759_ = lean_unbox(v___y_2757_);
if (v___x_2759_ == 0)
{
lean_dec(v___y_2757_);
v_a_2737_ = v_k_2755_;
goto _start;
}
else
{
lean_dec_ref(v_k_2755_);
lean_dec_ref(v_f_2736_);
struct lean_results_1 _res = {v___y_2757_, v___y_2758_};
return _res;
}
}
else
{
lean_dec_ref(v_k_2755_);
lean_dec_ref(v_f_2736_);
struct lean_results_1 _res = {v___y_2757_, v___y_2758_};
return _res;
}
}
case 4:
{
lean_object* v_cases_2762_; lean_object* v_alts_2763_; lean_object* v___x_2764_; lean_object* v___x_2765_; uint8_t v___x_2766_; 
v_cases_2762_ = lean_ctor_get(v_a_2737_, 0);
lean_inc_ref(v_cases_2762_);
lean_dec_ref_known(v_a_2737_, 1);
v_alts_2763_ = lean_ctor_get(v_cases_2762_, 3);
lean_inc_ref(v_alts_2763_);
lean_dec_ref(v_cases_2762_);
v___x_2764_ = lean_unsigned_to_nat(0u);
v___x_2765_ = lean_array_get_size(v_alts_2763_);
v___x_2766_ = lean_nat_dec_lt(v___x_2764_, v___x_2765_);
if (v___x_2766_ == 0)
{
uint8_t v_tag_2767_; lean_object* v___x_2768_; 
lean_dec_ref(v_alts_2763_);
lean_dec_ref(v_f_2736_);
v_tag_2767_ = 0;
v___x_2768_ = lean_box(v___x_2766_);
struct lean_results_1 _res = {v___x_2768_, v_tag_2767_};
return _res;
}
else
{
if (v___x_2766_ == 0)
{
uint8_t v_tag_2769_; lean_object* v___x_2770_; 
lean_dec_ref(v_alts_2763_);
lean_dec_ref(v_f_2736_);
v_tag_2769_ = 0;
v___x_2770_ = lean_box(v___x_2766_);
struct lean_results_1 _res = {v___x_2770_, v_tag_2769_};
return _res;
}
else
{
size_t v___x_2771_; size_t v___x_2772_; lean_object* v___y_2773_; uint8_t v___y_2774_; 
v___x_2771_ = ((size_t)0ULL);
v___x_2772_ = lean_usize_of_nat(v___x_2765_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go_spec__0(v_pu_2735_, v_f_2736_, v_alts_2763_, v___x_2771_, v___x_2772_, v_a_2738_, v_a_2739_, v_a_2740_, v_a_2741_);
v___y_2773_ = _res.v0;
v___y_2774_ = _res.v1;
}
lean_dec_ref(v_alts_2763_);
struct lean_results_1 _res = {v___y_2773_, v___y_2774_};
return _res;
}
}
}
case 6:
{
lean_object* v_type_2775_; lean_object* v___x_2776_; 
v_type_2775_ = lean_ctor_get(v_a_2737_, 0);
lean_inc_ref(v_type_2775_);
lean_dec_ref_known(v_a_2737_, 1);
lean_inc(v_a_2741_);
lean_inc_ref(v_a_2740_);
lean_inc(v_a_2739_);
lean_inc_ref(v_a_2738_);
v___x_2776_ = lean_apply_6(v_f_2736_, v_type_2775_, v_a_2738_, v_a_2739_, v_a_2740_, v_a_2741_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2776_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2776_);
lean_dec_ref(v___x_2776_);
return _res;
}
case 7:
{
lean_object* v_k_2777_; 
v_k_2777_ = lean_ctor_get(v_a_2737_, 3);
lean_inc_ref(v_k_2777_);
lean_dec_ref_known(v_a_2737_, 4);
v_a_2737_ = v_k_2777_;
goto _start;
}
case 8:
{
lean_object* v_k_2780_; 
v_k_2780_ = lean_ctor_get(v_a_2737_, 3);
lean_inc_ref(v_k_2780_);
lean_dec_ref_known(v_a_2737_, 4);
v_a_2737_ = v_k_2780_;
goto _start;
}
case 9:
{
lean_object* v_k_2783_; 
v_k_2783_ = lean_ctor_get(v_a_2737_, 5);
lean_inc_ref(v_k_2783_);
lean_dec_ref_known(v_a_2737_, 6);
v_a_2737_ = v_k_2783_;
goto _start;
}
case 10:
{
lean_object* v_k_2786_; 
v_k_2786_ = lean_ctor_get(v_a_2737_, 2);
lean_inc_ref(v_k_2786_);
lean_dec_ref_known(v_a_2737_, 3);
v_a_2737_ = v_k_2786_;
goto _start;
}
case 11:
{
lean_object* v_k_2789_; 
v_k_2789_ = lean_ctor_get(v_a_2737_, 2);
lean_inc_ref(v_k_2789_);
lean_dec_ref_known(v_a_2737_, 3);
v_a_2737_ = v_k_2789_;
goto _start;
}
case 12:
{
lean_object* v_k_2792_; 
v_k_2792_ = lean_ctor_get(v_a_2737_, 3);
lean_inc_ref(v_k_2792_);
lean_dec_ref_known(v_a_2737_, 4);
v_a_2737_ = v_k_2792_;
goto _start;
}
case 13:
{
lean_object* v_k_2795_; 
v_k_2795_ = lean_ctor_get(v_a_2737_, 1);
lean_inc_ref(v_k_2795_);
lean_dec_ref_known(v_a_2737_, 2);
v_a_2737_ = v_k_2795_;
goto _start;
}
case 14:
{
lean_object* v_k_2798_; 
v_k_2798_ = lean_ctor_get(v_a_2737_, 3);
lean_inc_ref(v_k_2798_);
lean_dec_ref_known(v_a_2737_, 4);
v_a_2737_ = v_k_2798_;
goto _start;
}
default: 
{
uint8_t v___x_2801_; uint8_t v_tag_2802_; lean_object* v___x_2803_; 
lean_dec_ref(v_a_2737_);
lean_dec_ref(v_f_2736_);
v___x_2801_ = 0;
v_tag_2802_ = 0;
v___x_2803_ = lean_box(v___x_2801_);
struct lean_results_1 _res = {v___x_2803_, v_tag_2802_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go_spec__0(uint8_t v_pu_2804_, lean_object* v_f_2805_, lean_object* v_as_2806_, size_t v_i_2807_, size_t v_stop_2808_, lean_object* v___y_2809_, lean_object* v___y_2810_, lean_object* v___y_2811_, lean_object* v___y_2812_){
_start:
{
uint8_t v___x_2814_; 
v___x_2814_ = lean_usize_dec_eq(v_i_2807_, v_stop_2808_);
if (v___x_2814_ == 0)
{
uint8_t v___x_2815_; lean_object* v___y_2817_; lean_object* v___x_2827_; 
v___x_2815_ = 1;
v___x_2827_ = lean_array_uget_borrowed(v_as_2806_, v_i_2807_);
switch(lean_obj_tag(v___x_2827_))
{
case 0:
{
lean_object* v_code_2828_; 
v_code_2828_ = lean_ctor_get(v___x_2827_, 2);
lean_inc_ref(v_code_2828_);
v___y_2817_ = v_code_2828_;
goto v___jp_2816_;
}
case 1:
{
lean_object* v_code_2829_; 
v_code_2829_ = lean_ctor_get(v___x_2827_, 1);
lean_inc_ref(v_code_2829_);
v___y_2817_ = v_code_2829_;
goto v___jp_2816_;
}
case 2:
{
lean_object* v_code_2830_; 
v_code_2830_ = lean_ctor_get(v___x_2827_, 0);
lean_inc_ref(v_code_2830_);
v___y_2817_ = v_code_2830_;
goto v___jp_2816_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2816_:
{
lean_object* v___y_2818_; uint8_t v___y_2819_; 
lean_inc_ref(v_f_2805_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go(v_pu_2804_, v_f_2805_, v___y_2817_, v___y_2809_, v___y_2810_, v___y_2811_, v___y_2812_);
v___y_2818_ = _res.v0;
v___y_2819_ = _res.v1;
}
if (v___y_2819_ == 0)
{
uint8_t v___x_2820_; 
v___x_2820_ = lean_unbox(v___y_2818_);
lean_dec(v___y_2818_);
if (v___x_2820_ == 0)
{
size_t v___x_2821_; size_t v___x_2822_; 
v___x_2821_ = ((size_t)1ULL);
v___x_2822_ = lean_usize_add(v_i_2807_, v___x_2821_);
v_i_2807_ = v___x_2822_;
goto _start;
}
else
{
uint8_t v_tag_2825_; lean_object* v___x_2826_; 
lean_dec_ref(v_f_2805_);
v_tag_2825_ = 0;
v___x_2826_ = lean_box(v___x_2815_);
struct lean_results_1 _res = {v___x_2826_, v_tag_2825_};
return _res;
}
}
else
{
lean_dec_ref(v_f_2805_);
struct lean_results_1 _res = {v___y_2818_, v___y_2819_};
return _res;
}
}
}
else
{
uint8_t v___x_2831_; uint8_t v_tag_2832_; lean_object* v___x_2833_; 
lean_dec_ref(v_f_2805_);
v___x_2831_ = 0;
v_tag_2832_ = 0;
v___x_2833_ = lean_box(v___x_2831_);
struct lean_results_1 _res = {v___x_2833_, v_tag_2832_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go_spec__0___boxed(lean_object* v_pu_2834_, lean_object* v_f_2835_, lean_object* v_as_2836_, lean_object* v_i_2837_, lean_object* v_stop_2838_, lean_object* v___y_2839_, lean_object* v___y_2840_, lean_object* v___y_2841_, lean_object* v___y_2842_, lean_object* v___y_2843_){
_start:
{
uint8_t v_pu_boxed_2844_; size_t v_i_boxed_2845_; size_t v_stop_boxed_2846_; lean_object* v_res_2847_; 
v_pu_boxed_2844_ = lean_unbox(v_pu_2834_);
v_i_boxed_2845_ = lean_unbox_usize(v_i_2837_);
lean_dec(v_i_2837_);
v_stop_boxed_2846_ = lean_unbox_usize(v_stop_2838_);
lean_dec(v_stop_2838_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go_spec__0(v_pu_boxed_2844_, v_f_2835_, v_as_2836_, v_i_boxed_2845_, v_stop_boxed_2846_, v___y_2839_, v___y_2840_, v___y_2841_, v___y_2842_);
v_res_2847_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2847_, 0, _res.v0);
}
lean_dec(v___y_2842_);
lean_dec_ref(v___y_2841_);
lean_dec(v___y_2840_);
lean_dec_ref(v___y_2839_);
lean_dec_ref(v_as_2836_);
return v_res_2847_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go___boxed(lean_object* v_pu_2848_, lean_object* v_f_2849_, lean_object* v_a_2850_, lean_object* v_a_2851_, lean_object* v_a_2852_, lean_object* v_a_2853_, lean_object* v_a_2854_, lean_object* v_a_2855_){
_start:
{
uint8_t v_pu_boxed_2856_; lean_object* v_res_2857_; 
v_pu_boxed_2856_ = lean_unbox(v_pu_2848_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go(v_pu_boxed_2856_, v_f_2849_, v_a_2850_, v_a_2851_, v_a_2852_, v_a_2853_, v_a_2854_);
v_res_2857_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2857_, 0, _res.v0);
}
lean_dec(v_a_2854_);
lean_dec_ref(v_a_2853_);
lean_dec(v_a_2852_);
lean_dec_ref(v_a_2851_);
return v_res_2857_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByUnreach_spec__0(uint8_t v_pu_2858_, lean_object* v_f_2859_, lean_object* v_as_2860_, size_t v_i_2861_, size_t v_stop_2862_, lean_object* v_b_2863_, lean_object* v___y_2864_, lean_object* v___y_2865_, lean_object* v___y_2866_, lean_object* v___y_2867_){
_start:
{
lean_object* v_a_2870_; uint8_t v___x_2875_; 
v___x_2875_ = lean_usize_dec_eq(v_i_2861_, v_stop_2862_);
if (v___x_2875_ == 0)
{
lean_object* v___x_2876_; lean_object* v_value_2877_; lean_object* v___x_2878_; lean_object* v___x_2879_; lean_object* v___y_2880_; uint8_t v___y_2881_; 
v___x_2876_ = lean_array_uget_borrowed(v_as_2860_, v_i_2861_);
v_value_2877_ = lean_ctor_get(v___x_2876_, 1);
v___x_2878_ = lean_box(v_pu_2858_);
lean_inc_ref(v_f_2859_);
v___x_2879_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_filterByUnreach_go___boxed), 8, 2);
lean_closure_set(v___x_2879_, 0, v___x_2878_);
lean_closure_set(v___x_2879_, 1, v_f_2859_);
lean_inc_ref(v_value_2877_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_isCodeAndM___at___00Lean_Compiler_LCNF_Probe_filterByLet_spec__0___redArg(v_value_2877_, v___x_2879_, v___y_2864_, v___y_2865_, v___y_2866_, v___y_2867_);
v___y_2880_ = _res.v0;
v___y_2881_ = _res.v1;
}
if (v___y_2881_ == 0)
{
uint8_t v___x_2882_; 
v___x_2882_ = lean_unbox(v___y_2880_);
lean_dec(v___y_2880_);
if (v___x_2882_ == 0)
{
v_a_2870_ = v_b_2863_;
goto v___jp_2869_;
}
else
{
lean_object* v___x_2883_; 
lean_inc(v___x_2876_);
v___x_2883_ = lean_array_push(v_b_2863_, v___x_2876_);
v_a_2870_ = v___x_2883_;
goto v___jp_2869_;
}
}
else
{
uint8_t v_tag_2884_; 
lean_dec_ref(v_b_2863_);
lean_dec_ref(v_f_2859_);
v_tag_2884_ = 1;
struct lean_results_1 _res = {v___y_2880_, v_tag_2884_};
return _res;
}
}
else
{
uint8_t v_tag_2885_; 
lean_dec_ref(v_f_2859_);
v_tag_2885_ = 0;
struct lean_results_1 _res = {v_b_2863_, v_tag_2885_};
return _res;
}
v___jp_2869_:
{
size_t v___x_2871_; size_t v___x_2872_; 
v___x_2871_ = ((size_t)1ULL);
v___x_2872_ = lean_usize_add(v_i_2861_, v___x_2871_);
v_i_2861_ = v___x_2872_;
v_b_2863_ = v_a_2870_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByUnreach_spec__0___boxed(lean_object* v_pu_2886_, lean_object* v_f_2887_, lean_object* v_as_2888_, lean_object* v_i_2889_, lean_object* v_stop_2890_, lean_object* v_b_2891_, lean_object* v___y_2892_, lean_object* v___y_2893_, lean_object* v___y_2894_, lean_object* v___y_2895_, lean_object* v___y_2896_){
_start:
{
uint8_t v_pu_boxed_2897_; size_t v_i_boxed_2898_; size_t v_stop_boxed_2899_; lean_object* v_res_2900_; 
v_pu_boxed_2897_ = lean_unbox(v_pu_2886_);
v_i_boxed_2898_ = lean_unbox_usize(v_i_2889_);
lean_dec(v_i_2889_);
v_stop_boxed_2899_ = lean_unbox_usize(v_stop_2890_);
lean_dec(v_stop_2890_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByUnreach_spec__0(v_pu_boxed_2897_, v_f_2887_, v_as_2888_, v_i_boxed_2898_, v_stop_boxed_2899_, v_b_2891_, v___y_2892_, v___y_2893_, v___y_2894_, v___y_2895_);
v_res_2900_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2900_, 0, _res.v0);
}
lean_dec(v___y_2895_);
lean_dec_ref(v___y_2894_);
lean_dec(v___y_2893_);
lean_dec_ref(v___y_2892_);
lean_dec_ref(v_as_2888_);
return v_res_2900_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_filterByUnreach(uint8_t v_pu_2901_, lean_object* v_f_2902_, lean_object* v_a_2903_, lean_object* v_a_2904_, lean_object* v_a_2905_, lean_object* v_a_2906_, lean_object* v_a_2907_){
_start:
{
lean_object* v___x_2909_; lean_object* v___x_2910_; lean_object* v___x_2911_; uint8_t v___x_2912_; 
v___x_2909_ = lean_unsigned_to_nat(0u);
v___x_2910_ = lean_array_get_size(v_a_2903_);
v___x_2911_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_filterByLet___closed__0));
v___x_2912_ = lean_nat_dec_lt(v___x_2909_, v___x_2910_);
if (v___x_2912_ == 0)
{
uint8_t v_tag_2913_; 
lean_dec_ref(v_f_2902_);
v_tag_2913_ = 0;
struct lean_results_1 _res = {v___x_2911_, v_tag_2913_};
return _res;
}
else
{
size_t v___x_2914_; size_t v___x_2915_; 
v___x_2914_ = ((size_t)0ULL);
v___x_2915_ = lean_usize_of_nat(v___x_2910_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Probe_filterByUnreach_spec__0(v_pu_2901_, v_f_2902_, v_a_2903_, v___x_2914_, v___x_2915_, v___x_2911_, v_a_2904_, v_a_2905_, v_a_2906_, v_a_2907_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_filterByUnreach___boxed(lean_object* v_pu_2918_, lean_object* v_f_2919_, lean_object* v_a_2920_, lean_object* v_a_2921_, lean_object* v_a_2922_, lean_object* v_a_2923_, lean_object* v_a_2924_, lean_object* v_a_2925_){
_start:
{
uint8_t v_pu_boxed_2926_; lean_object* v_res_2927_; 
v_pu_boxed_2926_ = lean_unbox(v_pu_2918_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_filterByUnreach(v_pu_boxed_2926_, v_f_2919_, v_a_2920_, v_a_2921_, v_a_2922_, v_a_2923_, v_a_2924_);
v_res_2927_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2927_, 0, _res.v0);
}
lean_dec(v_a_2924_);
lean_dec_ref(v_a_2923_);
lean_dec(v_a_2922_);
lean_dec_ref(v_a_2921_);
lean_dec_ref(v_a_2920_);
return v_res_2927_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_declNames___redArg___lam__0(lean_object* v_decl_2928_, lean_object* v___y_2929_, lean_object* v___y_2930_, lean_object* v___y_2931_, lean_object* v___y_2932_){
_start:
{
lean_object* v_toSignature_2934_; lean_object* v_name_2935_; uint8_t v_tag_2936_; 
v_toSignature_2934_ = lean_ctor_get(v_decl_2928_, 0);
v_name_2935_ = lean_ctor_get(v_toSignature_2934_, 0);
v_tag_2936_ = 0;
lean_inc(v_name_2935_);
struct lean_results_1 _res = {v_name_2935_, v_tag_2936_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_declNames___redArg___lam__0___boxed(lean_object* v_decl_2937_, lean_object* v___y_2938_, lean_object* v___y_2939_, lean_object* v___y_2940_, lean_object* v___y_2941_, lean_object* v___y_2942_){
_start:
{
lean_object* v_res_2943_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_declNames___redArg___lam__0(v_decl_2937_, v___y_2938_, v___y_2939_, v___y_2940_, v___y_2941_);
v_res_2943_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2943_, 0, _res.v0);
}
lean_dec(v___y_2941_);
lean_dec_ref(v___y_2940_);
lean_dec(v___y_2939_);
lean_dec_ref(v___y_2938_);
lean_dec_ref(v_decl_2937_);
return v_res_2943_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_declNames___redArg(lean_object* v_a_2945_, lean_object* v_a_2946_, lean_object* v_a_2947_, lean_object* v_a_2948_, lean_object* v_a_2949_){
_start:
{
lean_object* v___x_2951_; lean_object* v_toApplicative_2952_; lean_object* v_toFunctor_2953_; lean_object* v_toSeq_2954_; lean_object* v_toSeqLeft_2955_; lean_object* v_toSeqRight_2956_; lean_object* v___f_2957_; lean_object* v___f_2958_; lean_object* v___f_2959_; lean_object* v___f_2960_; lean_object* v___x_2961_; lean_object* v___f_2962_; lean_object* v___f_2963_; lean_object* v___f_2964_; lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v___x_2967_; lean_object* v_toApplicative_2968_; lean_object* v___x_2970_; uint8_t v_isShared_2971_; uint8_t v_isSharedCheck_3000_; 
v___x_2951_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1, &l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1);
v_toApplicative_2952_ = lean_ctor_get(v___x_2951_, 0);
v_toFunctor_2953_ = lean_ctor_get(v_toApplicative_2952_, 0);
v_toSeq_2954_ = lean_ctor_get(v_toApplicative_2952_, 2);
v_toSeqLeft_2955_ = lean_ctor_get(v_toApplicative_2952_, 3);
v_toSeqRight_2956_ = lean_ctor_get(v_toApplicative_2952_, 4);
v___f_2957_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__2));
v___f_2958_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_2953_, 2);
v___f_2959_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2959_, 0, v_toFunctor_2953_);
v___f_2960_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2960_, 0, v_toFunctor_2953_);
v___x_2961_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2961_, 0, v___f_2959_);
lean_ctor_set(v___x_2961_, 1, v___f_2960_);
lean_inc(v_toSeqRight_2956_);
v___f_2962_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2962_, 0, v_toSeqRight_2956_);
lean_inc(v_toSeqLeft_2955_);
v___f_2963_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2963_, 0, v_toSeqLeft_2955_);
lean_inc(v_toSeq_2954_);
v___f_2964_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2964_, 0, v_toSeq_2954_);
v___x_2965_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2965_, 0, v___x_2961_);
lean_ctor_set(v___x_2965_, 1, v___f_2957_);
lean_ctor_set(v___x_2965_, 2, v___f_2964_);
lean_ctor_set(v___x_2965_, 3, v___f_2963_);
lean_ctor_set(v___x_2965_, 4, v___f_2962_);
v___x_2966_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2966_, 0, v___x_2965_);
lean_ctor_set(v___x_2966_, 1, v___f_2958_);
v___x_2967_ = l_StateRefT_x27_instMonad___redArg(v___x_2966_);
v_toApplicative_2968_ = lean_ctor_get(v___x_2967_, 0);
v_isSharedCheck_3000_ = !lean_is_exclusive(v___x_2967_);
if (v_isSharedCheck_3000_ == 0)
{
lean_object* v_unused_3001_; 
v_unused_3001_ = lean_ctor_get(v___x_2967_, 1);
lean_dec(v_unused_3001_);
v___x_2970_ = v___x_2967_;
v_isShared_2971_ = v_isSharedCheck_3000_;
goto v_resetjp_2969_;
}
else
{
lean_inc(v_toApplicative_2968_);
lean_dec(v___x_2967_);
v___x_2970_ = lean_box(0);
v_isShared_2971_ = v_isSharedCheck_3000_;
goto v_resetjp_2969_;
}
v_resetjp_2969_:
{
lean_object* v_toFunctor_2972_; lean_object* v_toSeq_2973_; lean_object* v_toSeqLeft_2974_; lean_object* v_toSeqRight_2975_; lean_object* v___x_2977_; uint8_t v_isShared_2978_; uint8_t v_isSharedCheck_2998_; 
v_toFunctor_2972_ = lean_ctor_get(v_toApplicative_2968_, 0);
v_toSeq_2973_ = lean_ctor_get(v_toApplicative_2968_, 2);
v_toSeqLeft_2974_ = lean_ctor_get(v_toApplicative_2968_, 3);
v_toSeqRight_2975_ = lean_ctor_get(v_toApplicative_2968_, 4);
v_isSharedCheck_2998_ = !lean_is_exclusive(v_toApplicative_2968_);
if (v_isSharedCheck_2998_ == 0)
{
lean_object* v_unused_2999_; 
v_unused_2999_ = lean_ctor_get(v_toApplicative_2968_, 1);
lean_dec(v_unused_2999_);
v___x_2977_ = v_toApplicative_2968_;
v_isShared_2978_ = v_isSharedCheck_2998_;
goto v_resetjp_2976_;
}
else
{
lean_inc(v_toSeqRight_2975_);
lean_inc(v_toSeqLeft_2974_);
lean_inc(v_toSeq_2973_);
lean_inc(v_toFunctor_2972_);
lean_dec(v_toApplicative_2968_);
v___x_2977_ = lean_box(0);
v_isShared_2978_ = v_isSharedCheck_2998_;
goto v_resetjp_2976_;
}
v_resetjp_2976_:
{
lean_object* v___f_2979_; lean_object* v___f_2980_; lean_object* v___f_2981_; lean_object* v___f_2982_; lean_object* v___f_2983_; lean_object* v___x_2984_; lean_object* v___f_2985_; lean_object* v___f_2986_; lean_object* v___f_2987_; lean_object* v___x_2989_; 
v___f_2979_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_declNames___redArg___closed__0));
v___f_2980_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__4));
v___f_2981_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__5));
lean_inc_ref(v_toFunctor_2972_);
v___f_2982_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2982_, 0, v_toFunctor_2972_);
v___f_2983_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2983_, 0, v_toFunctor_2972_);
v___x_2984_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2984_, 0, v___f_2982_);
lean_ctor_set(v___x_2984_, 1, v___f_2983_);
v___f_2985_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2985_, 0, v_toSeqRight_2975_);
v___f_2986_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2986_, 0, v_toSeqLeft_2974_);
v___f_2987_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2987_, 0, v_toSeq_2973_);
if (v_isShared_2978_ == 0)
{
lean_ctor_set(v___x_2977_, 4, v___f_2985_);
lean_ctor_set(v___x_2977_, 3, v___f_2986_);
lean_ctor_set(v___x_2977_, 2, v___f_2987_);
lean_ctor_set(v___x_2977_, 1, v___f_2980_);
lean_ctor_set(v___x_2977_, 0, v___x_2984_);
v___x_2989_ = v___x_2977_;
goto v_reusejp_2988_;
}
else
{
lean_object* v_reuseFailAlloc_2997_; 
v_reuseFailAlloc_2997_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2997_, 0, v___x_2984_);
lean_ctor_set(v_reuseFailAlloc_2997_, 1, v___f_2980_);
lean_ctor_set(v_reuseFailAlloc_2997_, 2, v___f_2987_);
lean_ctor_set(v_reuseFailAlloc_2997_, 3, v___f_2986_);
lean_ctor_set(v_reuseFailAlloc_2997_, 4, v___f_2985_);
v___x_2989_ = v_reuseFailAlloc_2997_;
goto v_reusejp_2988_;
}
v_reusejp_2988_:
{
lean_object* v___x_2991_; 
if (v_isShared_2971_ == 0)
{
lean_ctor_set(v___x_2970_, 1, v___f_2981_);
lean_ctor_set(v___x_2970_, 0, v___x_2989_);
v___x_2991_ = v___x_2970_;
goto v_reusejp_2990_;
}
else
{
lean_object* v_reuseFailAlloc_2996_; 
v_reuseFailAlloc_2996_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2996_, 0, v___x_2989_);
lean_ctor_set(v_reuseFailAlloc_2996_, 1, v___f_2981_);
v___x_2991_ = v_reuseFailAlloc_2996_;
goto v_reusejp_2990_;
}
v_reusejp_2990_:
{
size_t v_sz_2992_; size_t v___x_2993_; lean_object* v___x_55__overap_2994_; lean_object* v___x_2995_; 
v_sz_2992_ = lean_array_size(v_a_2945_);
v___x_2993_ = ((size_t)0ULL);
v___x_55__overap_2994_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2991_, v___f_2979_, v_sz_2992_, v___x_2993_, v_a_2945_);
lean_inc(v_a_2949_);
lean_inc_ref(v_a_2948_);
lean_inc(v_a_2947_);
lean_inc_ref(v_a_2946_);
v___x_2995_ = lean_apply_5(v___x_55__overap_2994_, v_a_2946_, v_a_2947_, v_a_2948_, v_a_2949_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2995_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2995_);
lean_dec_ref(v___x_2995_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_declNames___redArg___boxed(lean_object* v_a_3002_, lean_object* v_a_3003_, lean_object* v_a_3004_, lean_object* v_a_3005_, lean_object* v_a_3006_, lean_object* v_a_3007_){
_start:
{
lean_object* v_res_3008_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_declNames___redArg(v_a_3002_, v_a_3003_, v_a_3004_, v_a_3005_, v_a_3006_);
v_res_3008_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3008_, 0, _res.v0);
}
lean_dec(v_a_3006_);
lean_dec_ref(v_a_3005_);
lean_dec(v_a_3004_);
lean_dec_ref(v_a_3003_);
return v_res_3008_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_declNames(uint8_t v_pu_3009_, lean_object* v_a_3010_, lean_object* v_a_3011_, lean_object* v_a_3012_, lean_object* v_a_3013_, lean_object* v_a_3014_){
_start:
{
lean_object* v___x_3016_; lean_object* v_toApplicative_3017_; lean_object* v_toFunctor_3018_; lean_object* v_toSeq_3019_; lean_object* v_toSeqLeft_3020_; lean_object* v_toSeqRight_3021_; lean_object* v___f_3022_; lean_object* v___f_3023_; lean_object* v___f_3024_; lean_object* v___f_3025_; lean_object* v___x_3026_; lean_object* v___f_3027_; lean_object* v___f_3028_; lean_object* v___f_3029_; lean_object* v___x_3030_; lean_object* v___x_3031_; lean_object* v___x_3032_; lean_object* v_toApplicative_3033_; lean_object* v___x_3035_; uint8_t v_isShared_3036_; uint8_t v_isSharedCheck_3065_; 
v___x_3016_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1, &l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1);
v_toApplicative_3017_ = lean_ctor_get(v___x_3016_, 0);
v_toFunctor_3018_ = lean_ctor_get(v_toApplicative_3017_, 0);
v_toSeq_3019_ = lean_ctor_get(v_toApplicative_3017_, 2);
v_toSeqLeft_3020_ = lean_ctor_get(v_toApplicative_3017_, 3);
v_toSeqRight_3021_ = lean_ctor_get(v_toApplicative_3017_, 4);
v___f_3022_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__2));
v___f_3023_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_3018_, 2);
v___f_3024_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3024_, 0, v_toFunctor_3018_);
v___f_3025_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3025_, 0, v_toFunctor_3018_);
v___x_3026_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3026_, 0, v___f_3024_);
lean_ctor_set(v___x_3026_, 1, v___f_3025_);
lean_inc(v_toSeqRight_3021_);
v___f_3027_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3027_, 0, v_toSeqRight_3021_);
lean_inc(v_toSeqLeft_3020_);
v___f_3028_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3028_, 0, v_toSeqLeft_3020_);
lean_inc(v_toSeq_3019_);
v___f_3029_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3029_, 0, v_toSeq_3019_);
v___x_3030_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3030_, 0, v___x_3026_);
lean_ctor_set(v___x_3030_, 1, v___f_3022_);
lean_ctor_set(v___x_3030_, 2, v___f_3029_);
lean_ctor_set(v___x_3030_, 3, v___f_3028_);
lean_ctor_set(v___x_3030_, 4, v___f_3027_);
v___x_3031_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3031_, 0, v___x_3030_);
lean_ctor_set(v___x_3031_, 1, v___f_3023_);
v___x_3032_ = l_StateRefT_x27_instMonad___redArg(v___x_3031_);
v_toApplicative_3033_ = lean_ctor_get(v___x_3032_, 0);
v_isSharedCheck_3065_ = !lean_is_exclusive(v___x_3032_);
if (v_isSharedCheck_3065_ == 0)
{
lean_object* v_unused_3066_; 
v_unused_3066_ = lean_ctor_get(v___x_3032_, 1);
lean_dec(v_unused_3066_);
v___x_3035_ = v___x_3032_;
v_isShared_3036_ = v_isSharedCheck_3065_;
goto v_resetjp_3034_;
}
else
{
lean_inc(v_toApplicative_3033_);
lean_dec(v___x_3032_);
v___x_3035_ = lean_box(0);
v_isShared_3036_ = v_isSharedCheck_3065_;
goto v_resetjp_3034_;
}
v_resetjp_3034_:
{
lean_object* v_toFunctor_3037_; lean_object* v_toSeq_3038_; lean_object* v_toSeqLeft_3039_; lean_object* v_toSeqRight_3040_; lean_object* v___x_3042_; uint8_t v_isShared_3043_; uint8_t v_isSharedCheck_3063_; 
v_toFunctor_3037_ = lean_ctor_get(v_toApplicative_3033_, 0);
v_toSeq_3038_ = lean_ctor_get(v_toApplicative_3033_, 2);
v_toSeqLeft_3039_ = lean_ctor_get(v_toApplicative_3033_, 3);
v_toSeqRight_3040_ = lean_ctor_get(v_toApplicative_3033_, 4);
v_isSharedCheck_3063_ = !lean_is_exclusive(v_toApplicative_3033_);
if (v_isSharedCheck_3063_ == 0)
{
lean_object* v_unused_3064_; 
v_unused_3064_ = lean_ctor_get(v_toApplicative_3033_, 1);
lean_dec(v_unused_3064_);
v___x_3042_ = v_toApplicative_3033_;
v_isShared_3043_ = v_isSharedCheck_3063_;
goto v_resetjp_3041_;
}
else
{
lean_inc(v_toSeqRight_3040_);
lean_inc(v_toSeqLeft_3039_);
lean_inc(v_toSeq_3038_);
lean_inc(v_toFunctor_3037_);
lean_dec(v_toApplicative_3033_);
v___x_3042_ = lean_box(0);
v_isShared_3043_ = v_isSharedCheck_3063_;
goto v_resetjp_3041_;
}
v_resetjp_3041_:
{
lean_object* v___f_3044_; lean_object* v___f_3045_; lean_object* v___f_3046_; lean_object* v___f_3047_; lean_object* v___f_3048_; lean_object* v___x_3049_; lean_object* v___f_3050_; lean_object* v___f_3051_; lean_object* v___f_3052_; lean_object* v___x_3054_; 
v___f_3044_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_declNames___redArg___closed__0));
v___f_3045_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__4));
v___f_3046_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__5));
lean_inc_ref(v_toFunctor_3037_);
v___f_3047_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3047_, 0, v_toFunctor_3037_);
v___f_3048_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3048_, 0, v_toFunctor_3037_);
v___x_3049_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3049_, 0, v___f_3047_);
lean_ctor_set(v___x_3049_, 1, v___f_3048_);
v___f_3050_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3050_, 0, v_toSeqRight_3040_);
v___f_3051_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3051_, 0, v_toSeqLeft_3039_);
v___f_3052_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3052_, 0, v_toSeq_3038_);
if (v_isShared_3043_ == 0)
{
lean_ctor_set(v___x_3042_, 4, v___f_3050_);
lean_ctor_set(v___x_3042_, 3, v___f_3051_);
lean_ctor_set(v___x_3042_, 2, v___f_3052_);
lean_ctor_set(v___x_3042_, 1, v___f_3045_);
lean_ctor_set(v___x_3042_, 0, v___x_3049_);
v___x_3054_ = v___x_3042_;
goto v_reusejp_3053_;
}
else
{
lean_object* v_reuseFailAlloc_3062_; 
v_reuseFailAlloc_3062_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3062_, 0, v___x_3049_);
lean_ctor_set(v_reuseFailAlloc_3062_, 1, v___f_3045_);
lean_ctor_set(v_reuseFailAlloc_3062_, 2, v___f_3052_);
lean_ctor_set(v_reuseFailAlloc_3062_, 3, v___f_3051_);
lean_ctor_set(v_reuseFailAlloc_3062_, 4, v___f_3050_);
v___x_3054_ = v_reuseFailAlloc_3062_;
goto v_reusejp_3053_;
}
v_reusejp_3053_:
{
lean_object* v___x_3056_; 
if (v_isShared_3036_ == 0)
{
lean_ctor_set(v___x_3035_, 1, v___f_3046_);
lean_ctor_set(v___x_3035_, 0, v___x_3054_);
v___x_3056_ = v___x_3035_;
goto v_reusejp_3055_;
}
else
{
lean_object* v_reuseFailAlloc_3061_; 
v_reuseFailAlloc_3061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3061_, 0, v___x_3054_);
lean_ctor_set(v_reuseFailAlloc_3061_, 1, v___f_3046_);
v___x_3056_ = v_reuseFailAlloc_3061_;
goto v_reusejp_3055_;
}
v_reusejp_3055_:
{
size_t v_sz_3057_; size_t v___x_3058_; lean_object* v___x_113__overap_3059_; lean_object* v___x_3060_; 
v_sz_3057_ = lean_array_size(v_a_3010_);
v___x_3058_ = ((size_t)0ULL);
v___x_113__overap_3059_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_3056_, v___f_3044_, v_sz_3057_, v___x_3058_, v_a_3010_);
lean_inc(v_a_3014_);
lean_inc_ref(v_a_3013_);
lean_inc(v_a_3012_);
lean_inc_ref(v_a_3011_);
v___x_3060_ = lean_apply_5(v___x_113__overap_3059_, v_a_3011_, v_a_3012_, v_a_3013_, v_a_3014_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3060_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3060_);
lean_dec_ref(v___x_3060_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_declNames___boxed(lean_object* v_pu_3067_, lean_object* v_a_3068_, lean_object* v_a_3069_, lean_object* v_a_3070_, lean_object* v_a_3071_, lean_object* v_a_3072_, lean_object* v_a_3073_){
_start:
{
uint8_t v_pu_boxed_3074_; lean_object* v_res_3075_; 
v_pu_boxed_3074_ = lean_unbox(v_pu_3067_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_declNames(v_pu_boxed_3074_, v_a_3068_, v_a_3069_, v_a_3070_, v_a_3071_, v_a_3072_);
v_res_3075_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3075_, 0, _res.v0);
}
lean_dec(v_a_3072_);
lean_dec_ref(v_a_3071_);
lean_dec(v_a_3070_);
lean_dec_ref(v_a_3069_);
return v_res_3075_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_toString___redArg___lam__0(lean_object* v_inst_3076_, lean_object* v_x_3077_, lean_object* v___y_3078_, lean_object* v___y_3079_, lean_object* v___y_3080_, lean_object* v___y_3081_){
_start:
{
lean_object* v___x_3083_; uint8_t v_tag_3084_; 
v___x_3083_ = lean_apply_1(v_inst_3076_, v_x_3077_);
v_tag_3084_ = 0;
struct lean_results_1 _res = {v___x_3083_, v_tag_3084_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toString___redArg___lam__0___boxed(lean_object* v_inst_3085_, lean_object* v_x_3086_, lean_object* v___y_3087_, lean_object* v___y_3088_, lean_object* v___y_3089_, lean_object* v___y_3090_, lean_object* v___y_3091_){
_start:
{
lean_object* v_res_3092_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_toString___redArg___lam__0(v_inst_3085_, v_x_3086_, v___y_3087_, v___y_3088_, v___y_3089_, v___y_3090_);
v_res_3092_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3092_, 0, _res.v0);
}
lean_dec(v___y_3090_);
lean_dec_ref(v___y_3089_);
lean_dec(v___y_3088_);
lean_dec_ref(v___y_3087_);
return v_res_3092_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_toString___redArg(lean_object* v_inst_3093_, lean_object* v_a_3094_, lean_object* v_a_3095_, lean_object* v_a_3096_, lean_object* v_a_3097_, lean_object* v_a_3098_){
_start:
{
lean_object* v___x_3100_; lean_object* v_toApplicative_3101_; lean_object* v_toFunctor_3102_; lean_object* v_toSeq_3103_; lean_object* v_toSeqLeft_3104_; lean_object* v_toSeqRight_3105_; lean_object* v___f_3106_; lean_object* v___f_3107_; lean_object* v___f_3108_; lean_object* v___f_3109_; lean_object* v___x_3110_; lean_object* v___f_3111_; lean_object* v___f_3112_; lean_object* v___f_3113_; lean_object* v___x_3114_; lean_object* v___x_3115_; lean_object* v___x_3116_; lean_object* v_toApplicative_3117_; lean_object* v___x_3119_; uint8_t v_isShared_3120_; uint8_t v_isSharedCheck_3149_; 
v___x_3100_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1, &l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1);
v_toApplicative_3101_ = lean_ctor_get(v___x_3100_, 0);
v_toFunctor_3102_ = lean_ctor_get(v_toApplicative_3101_, 0);
v_toSeq_3103_ = lean_ctor_get(v_toApplicative_3101_, 2);
v_toSeqLeft_3104_ = lean_ctor_get(v_toApplicative_3101_, 3);
v_toSeqRight_3105_ = lean_ctor_get(v_toApplicative_3101_, 4);
v___f_3106_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__2));
v___f_3107_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_3102_, 2);
v___f_3108_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3108_, 0, v_toFunctor_3102_);
v___f_3109_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3109_, 0, v_toFunctor_3102_);
v___x_3110_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3110_, 0, v___f_3108_);
lean_ctor_set(v___x_3110_, 1, v___f_3109_);
lean_inc(v_toSeqRight_3105_);
v___f_3111_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3111_, 0, v_toSeqRight_3105_);
lean_inc(v_toSeqLeft_3104_);
v___f_3112_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3112_, 0, v_toSeqLeft_3104_);
lean_inc(v_toSeq_3103_);
v___f_3113_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3113_, 0, v_toSeq_3103_);
v___x_3114_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3114_, 0, v___x_3110_);
lean_ctor_set(v___x_3114_, 1, v___f_3106_);
lean_ctor_set(v___x_3114_, 2, v___f_3113_);
lean_ctor_set(v___x_3114_, 3, v___f_3112_);
lean_ctor_set(v___x_3114_, 4, v___f_3111_);
v___x_3115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3115_, 0, v___x_3114_);
lean_ctor_set(v___x_3115_, 1, v___f_3107_);
v___x_3116_ = l_StateRefT_x27_instMonad___redArg(v___x_3115_);
v_toApplicative_3117_ = lean_ctor_get(v___x_3116_, 0);
v_isSharedCheck_3149_ = !lean_is_exclusive(v___x_3116_);
if (v_isSharedCheck_3149_ == 0)
{
lean_object* v_unused_3150_; 
v_unused_3150_ = lean_ctor_get(v___x_3116_, 1);
lean_dec(v_unused_3150_);
v___x_3119_ = v___x_3116_;
v_isShared_3120_ = v_isSharedCheck_3149_;
goto v_resetjp_3118_;
}
else
{
lean_inc(v_toApplicative_3117_);
lean_dec(v___x_3116_);
v___x_3119_ = lean_box(0);
v_isShared_3120_ = v_isSharedCheck_3149_;
goto v_resetjp_3118_;
}
v_resetjp_3118_:
{
lean_object* v_toFunctor_3121_; lean_object* v_toSeq_3122_; lean_object* v_toSeqLeft_3123_; lean_object* v_toSeqRight_3124_; lean_object* v___x_3126_; uint8_t v_isShared_3127_; uint8_t v_isSharedCheck_3147_; 
v_toFunctor_3121_ = lean_ctor_get(v_toApplicative_3117_, 0);
v_toSeq_3122_ = lean_ctor_get(v_toApplicative_3117_, 2);
v_toSeqLeft_3123_ = lean_ctor_get(v_toApplicative_3117_, 3);
v_toSeqRight_3124_ = lean_ctor_get(v_toApplicative_3117_, 4);
v_isSharedCheck_3147_ = !lean_is_exclusive(v_toApplicative_3117_);
if (v_isSharedCheck_3147_ == 0)
{
lean_object* v_unused_3148_; 
v_unused_3148_ = lean_ctor_get(v_toApplicative_3117_, 1);
lean_dec(v_unused_3148_);
v___x_3126_ = v_toApplicative_3117_;
v_isShared_3127_ = v_isSharedCheck_3147_;
goto v_resetjp_3125_;
}
else
{
lean_inc(v_toSeqRight_3124_);
lean_inc(v_toSeqLeft_3123_);
lean_inc(v_toSeq_3122_);
lean_inc(v_toFunctor_3121_);
lean_dec(v_toApplicative_3117_);
v___x_3126_ = lean_box(0);
v_isShared_3127_ = v_isSharedCheck_3147_;
goto v_resetjp_3125_;
}
v_resetjp_3125_:
{
lean_object* v___f_3128_; lean_object* v___f_3129_; lean_object* v___f_3130_; lean_object* v___f_3131_; lean_object* v___f_3132_; lean_object* v___x_3133_; lean_object* v___f_3134_; lean_object* v___f_3135_; lean_object* v___f_3136_; lean_object* v___x_3138_; 
v___f_3128_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Probe_toString___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_3128_, 0, v_inst_3093_);
v___f_3129_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__4));
v___f_3130_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__5));
lean_inc_ref(v_toFunctor_3121_);
v___f_3131_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3131_, 0, v_toFunctor_3121_);
v___f_3132_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3132_, 0, v_toFunctor_3121_);
v___x_3133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3133_, 0, v___f_3131_);
lean_ctor_set(v___x_3133_, 1, v___f_3132_);
v___f_3134_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3134_, 0, v_toSeqRight_3124_);
v___f_3135_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3135_, 0, v_toSeqLeft_3123_);
v___f_3136_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3136_, 0, v_toSeq_3122_);
if (v_isShared_3127_ == 0)
{
lean_ctor_set(v___x_3126_, 4, v___f_3134_);
lean_ctor_set(v___x_3126_, 3, v___f_3135_);
lean_ctor_set(v___x_3126_, 2, v___f_3136_);
lean_ctor_set(v___x_3126_, 1, v___f_3129_);
lean_ctor_set(v___x_3126_, 0, v___x_3133_);
v___x_3138_ = v___x_3126_;
goto v_reusejp_3137_;
}
else
{
lean_object* v_reuseFailAlloc_3146_; 
v_reuseFailAlloc_3146_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3146_, 0, v___x_3133_);
lean_ctor_set(v_reuseFailAlloc_3146_, 1, v___f_3129_);
lean_ctor_set(v_reuseFailAlloc_3146_, 2, v___f_3136_);
lean_ctor_set(v_reuseFailAlloc_3146_, 3, v___f_3135_);
lean_ctor_set(v_reuseFailAlloc_3146_, 4, v___f_3134_);
v___x_3138_ = v_reuseFailAlloc_3146_;
goto v_reusejp_3137_;
}
v_reusejp_3137_:
{
lean_object* v___x_3140_; 
if (v_isShared_3120_ == 0)
{
lean_ctor_set(v___x_3119_, 1, v___f_3130_);
lean_ctor_set(v___x_3119_, 0, v___x_3138_);
v___x_3140_ = v___x_3119_;
goto v_reusejp_3139_;
}
else
{
lean_object* v_reuseFailAlloc_3145_; 
v_reuseFailAlloc_3145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3145_, 0, v___x_3138_);
lean_ctor_set(v_reuseFailAlloc_3145_, 1, v___f_3130_);
v___x_3140_ = v_reuseFailAlloc_3145_;
goto v_reusejp_3139_;
}
v_reusejp_3139_:
{
size_t v_sz_3141_; size_t v___x_3142_; lean_object* v___x_57__overap_3143_; lean_object* v___x_3144_; 
v_sz_3141_ = lean_array_size(v_a_3094_);
v___x_3142_ = ((size_t)0ULL);
v___x_57__overap_3143_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_3140_, v___f_3128_, v_sz_3141_, v___x_3142_, v_a_3094_);
lean_inc(v_a_3098_);
lean_inc_ref(v_a_3097_);
lean_inc(v_a_3096_);
lean_inc_ref(v_a_3095_);
v___x_3144_ = lean_apply_5(v___x_57__overap_3143_, v_a_3095_, v_a_3096_, v_a_3097_, v_a_3098_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3144_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3144_);
lean_dec_ref(v___x_3144_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toString___redArg___boxed(lean_object* v_inst_3151_, lean_object* v_a_3152_, lean_object* v_a_3153_, lean_object* v_a_3154_, lean_object* v_a_3155_, lean_object* v_a_3156_, lean_object* v_a_3157_){
_start:
{
lean_object* v_res_3158_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_toString___redArg(v_inst_3151_, v_a_3152_, v_a_3153_, v_a_3154_, v_a_3155_, v_a_3156_);
v_res_3158_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3158_, 0, _res.v0);
}
lean_dec(v_a_3156_);
lean_dec_ref(v_a_3155_);
lean_dec(v_a_3154_);
lean_dec_ref(v_a_3153_);
return v_res_3158_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_toString(lean_object* v_00_u03b1_3159_, lean_object* v_inst_3160_, lean_object* v_a_3161_, lean_object* v_a_3162_, lean_object* v_a_3163_, lean_object* v_a_3164_, lean_object* v_a_3165_){
_start:
{
lean_object* v___x_3167_; lean_object* v_toApplicative_3168_; lean_object* v_toFunctor_3169_; lean_object* v_toSeq_3170_; lean_object* v_toSeqLeft_3171_; lean_object* v_toSeqRight_3172_; lean_object* v___f_3173_; lean_object* v___f_3174_; lean_object* v___f_3175_; lean_object* v___f_3176_; lean_object* v___x_3177_; lean_object* v___f_3178_; lean_object* v___f_3179_; lean_object* v___f_3180_; lean_object* v___x_3181_; lean_object* v___x_3182_; lean_object* v___x_3183_; lean_object* v_toApplicative_3184_; lean_object* v___x_3186_; uint8_t v_isShared_3187_; uint8_t v_isSharedCheck_3216_; 
v___x_3167_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1, &l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1);
v_toApplicative_3168_ = lean_ctor_get(v___x_3167_, 0);
v_toFunctor_3169_ = lean_ctor_get(v_toApplicative_3168_, 0);
v_toSeq_3170_ = lean_ctor_get(v_toApplicative_3168_, 2);
v_toSeqLeft_3171_ = lean_ctor_get(v_toApplicative_3168_, 3);
v_toSeqRight_3172_ = lean_ctor_get(v_toApplicative_3168_, 4);
v___f_3173_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__2));
v___f_3174_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_3169_, 2);
v___f_3175_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3175_, 0, v_toFunctor_3169_);
v___f_3176_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3176_, 0, v_toFunctor_3169_);
v___x_3177_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3177_, 0, v___f_3175_);
lean_ctor_set(v___x_3177_, 1, v___f_3176_);
lean_inc(v_toSeqRight_3172_);
v___f_3178_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3178_, 0, v_toSeqRight_3172_);
lean_inc(v_toSeqLeft_3171_);
v___f_3179_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3179_, 0, v_toSeqLeft_3171_);
lean_inc(v_toSeq_3170_);
v___f_3180_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3180_, 0, v_toSeq_3170_);
v___x_3181_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3181_, 0, v___x_3177_);
lean_ctor_set(v___x_3181_, 1, v___f_3173_);
lean_ctor_set(v___x_3181_, 2, v___f_3180_);
lean_ctor_set(v___x_3181_, 3, v___f_3179_);
lean_ctor_set(v___x_3181_, 4, v___f_3178_);
v___x_3182_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3182_, 0, v___x_3181_);
lean_ctor_set(v___x_3182_, 1, v___f_3174_);
v___x_3183_ = l_StateRefT_x27_instMonad___redArg(v___x_3182_);
v_toApplicative_3184_ = lean_ctor_get(v___x_3183_, 0);
v_isSharedCheck_3216_ = !lean_is_exclusive(v___x_3183_);
if (v_isSharedCheck_3216_ == 0)
{
lean_object* v_unused_3217_; 
v_unused_3217_ = lean_ctor_get(v___x_3183_, 1);
lean_dec(v_unused_3217_);
v___x_3186_ = v___x_3183_;
v_isShared_3187_ = v_isSharedCheck_3216_;
goto v_resetjp_3185_;
}
else
{
lean_inc(v_toApplicative_3184_);
lean_dec(v___x_3183_);
v___x_3186_ = lean_box(0);
v_isShared_3187_ = v_isSharedCheck_3216_;
goto v_resetjp_3185_;
}
v_resetjp_3185_:
{
lean_object* v_toFunctor_3188_; lean_object* v_toSeq_3189_; lean_object* v_toSeqLeft_3190_; lean_object* v_toSeqRight_3191_; lean_object* v___x_3193_; uint8_t v_isShared_3194_; uint8_t v_isSharedCheck_3214_; 
v_toFunctor_3188_ = lean_ctor_get(v_toApplicative_3184_, 0);
v_toSeq_3189_ = lean_ctor_get(v_toApplicative_3184_, 2);
v_toSeqLeft_3190_ = lean_ctor_get(v_toApplicative_3184_, 3);
v_toSeqRight_3191_ = lean_ctor_get(v_toApplicative_3184_, 4);
v_isSharedCheck_3214_ = !lean_is_exclusive(v_toApplicative_3184_);
if (v_isSharedCheck_3214_ == 0)
{
lean_object* v_unused_3215_; 
v_unused_3215_ = lean_ctor_get(v_toApplicative_3184_, 1);
lean_dec(v_unused_3215_);
v___x_3193_ = v_toApplicative_3184_;
v_isShared_3194_ = v_isSharedCheck_3214_;
goto v_resetjp_3192_;
}
else
{
lean_inc(v_toSeqRight_3191_);
lean_inc(v_toSeqLeft_3190_);
lean_inc(v_toSeq_3189_);
lean_inc(v_toFunctor_3188_);
lean_dec(v_toApplicative_3184_);
v___x_3193_ = lean_box(0);
v_isShared_3194_ = v_isSharedCheck_3214_;
goto v_resetjp_3192_;
}
v_resetjp_3192_:
{
lean_object* v___f_3195_; lean_object* v___f_3196_; lean_object* v___f_3197_; lean_object* v___f_3198_; lean_object* v___f_3199_; lean_object* v___x_3200_; lean_object* v___f_3201_; lean_object* v___f_3202_; lean_object* v___f_3203_; lean_object* v___x_3205_; 
v___f_3195_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Probe_toString___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_3195_, 0, v_inst_3160_);
v___f_3196_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__4));
v___f_3197_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__5));
lean_inc_ref(v_toFunctor_3188_);
v___f_3198_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3198_, 0, v_toFunctor_3188_);
v___f_3199_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3199_, 0, v_toFunctor_3188_);
v___x_3200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3200_, 0, v___f_3198_);
lean_ctor_set(v___x_3200_, 1, v___f_3199_);
v___f_3201_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3201_, 0, v_toSeqRight_3191_);
v___f_3202_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3202_, 0, v_toSeqLeft_3190_);
v___f_3203_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3203_, 0, v_toSeq_3189_);
if (v_isShared_3194_ == 0)
{
lean_ctor_set(v___x_3193_, 4, v___f_3201_);
lean_ctor_set(v___x_3193_, 3, v___f_3202_);
lean_ctor_set(v___x_3193_, 2, v___f_3203_);
lean_ctor_set(v___x_3193_, 1, v___f_3196_);
lean_ctor_set(v___x_3193_, 0, v___x_3200_);
v___x_3205_ = v___x_3193_;
goto v_reusejp_3204_;
}
else
{
lean_object* v_reuseFailAlloc_3213_; 
v_reuseFailAlloc_3213_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3213_, 0, v___x_3200_);
lean_ctor_set(v_reuseFailAlloc_3213_, 1, v___f_3196_);
lean_ctor_set(v_reuseFailAlloc_3213_, 2, v___f_3203_);
lean_ctor_set(v_reuseFailAlloc_3213_, 3, v___f_3202_);
lean_ctor_set(v_reuseFailAlloc_3213_, 4, v___f_3201_);
v___x_3205_ = v_reuseFailAlloc_3213_;
goto v_reusejp_3204_;
}
v_reusejp_3204_:
{
lean_object* v___x_3207_; 
if (v_isShared_3187_ == 0)
{
lean_ctor_set(v___x_3186_, 1, v___f_3197_);
lean_ctor_set(v___x_3186_, 0, v___x_3205_);
v___x_3207_ = v___x_3186_;
goto v_reusejp_3206_;
}
else
{
lean_object* v_reuseFailAlloc_3212_; 
v_reuseFailAlloc_3212_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3212_, 0, v___x_3205_);
lean_ctor_set(v_reuseFailAlloc_3212_, 1, v___f_3197_);
v___x_3207_ = v_reuseFailAlloc_3212_;
goto v_reusejp_3206_;
}
v_reusejp_3206_:
{
size_t v_sz_3208_; size_t v___x_3209_; lean_object* v___x_118__overap_3210_; lean_object* v___x_3211_; 
v_sz_3208_ = lean_array_size(v_a_3161_);
v___x_3209_ = ((size_t)0ULL);
v___x_118__overap_3210_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_3207_, v___f_3195_, v_sz_3208_, v___x_3209_, v_a_3161_);
lean_inc(v_a_3165_);
lean_inc_ref(v_a_3164_);
lean_inc(v_a_3163_);
lean_inc_ref(v_a_3162_);
v___x_3211_ = lean_apply_5(v___x_118__overap_3210_, v_a_3162_, v_a_3163_, v_a_3164_, v_a_3165_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3211_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3211_);
lean_dec_ref(v___x_3211_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toString___boxed(lean_object* v_00_u03b1_3218_, lean_object* v_inst_3219_, lean_object* v_a_3220_, lean_object* v_a_3221_, lean_object* v_a_3222_, lean_object* v_a_3223_, lean_object* v_a_3224_, lean_object* v_a_3225_){
_start:
{
lean_object* v_res_3226_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_toString(v_00_u03b1_3218_, v_inst_3219_, v_a_3220_, v_a_3221_, v_a_3222_, v_a_3223_, v_a_3224_);
v_res_3226_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3226_, 0, _res.v0);
}
lean_dec(v_a_3224_);
lean_dec_ref(v_a_3223_);
lean_dec(v_a_3222_);
lean_dec_ref(v_a_3221_);
return v_res_3226_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_count___redArg(lean_object* v_data_3227_){
_start:
{
lean_object* v___x_3229_; lean_object* v___x_3230_; lean_object* v___x_3231_; lean_object* v___x_3232_; uint8_t v_tag_3233_; 
v___x_3229_ = lean_array_get_size(v_data_3227_);
v___x_3230_ = lean_unsigned_to_nat(1u);
v___x_3231_ = lean_mk_empty_array_with_capacity(v___x_3230_);
v___x_3232_ = lean_array_push(v___x_3231_, v___x_3229_);
v_tag_3233_ = 0;
struct lean_results_1 _res = {v___x_3232_, v_tag_3233_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_count___redArg___boxed(lean_object* v_data_3234_, lean_object* v_a_3235_){
_start:
{
lean_object* v_res_3236_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_count___redArg(v_data_3234_);
v_res_3236_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3236_, 0, _res.v0);
}
lean_dec_ref(v_data_3234_);
return v_res_3236_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_count(lean_object* v_00_u03b1_3237_, lean_object* v_data_3238_, lean_object* v_a_3239_, lean_object* v_a_3240_, lean_object* v_a_3241_, lean_object* v_a_3242_){
_start:
{
lean_object* v___x_3244_; lean_object* v___x_3245_; lean_object* v___x_3246_; lean_object* v___x_3247_; uint8_t v_tag_3248_; 
v___x_3244_ = lean_array_get_size(v_data_3238_);
v___x_3245_ = lean_unsigned_to_nat(1u);
v___x_3246_ = lean_mk_empty_array_with_capacity(v___x_3245_);
v___x_3247_ = lean_array_push(v___x_3246_, v___x_3244_);
v_tag_3248_ = 0;
struct lean_results_1 _res = {v___x_3247_, v_tag_3248_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_count___boxed(lean_object* v_00_u03b1_3249_, lean_object* v_data_3250_, lean_object* v_a_3251_, lean_object* v_a_3252_, lean_object* v_a_3253_, lean_object* v_a_3254_, lean_object* v_a_3255_){
_start:
{
lean_object* v_res_3256_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_count(v_00_u03b1_3249_, v_data_3250_, v_a_3251_, v_a_3252_, v_a_3253_, v_a_3254_);
v_res_3256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3256_, 0, _res.v0);
}
lean_dec(v_a_3254_);
lean_dec_ref(v_a_3253_);
lean_dec(v_a_3252_);
lean_dec_ref(v_a_3251_);
lean_dec_ref(v_data_3250_);
return v_res_3256_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_sum___redArg(lean_object* v_data_3258_){
_start:
{
lean_object* v___y_3261_; lean_object* v___x_3266_; lean_object* v___x_3267_; lean_object* v___x_3268_; uint8_t v___x_3269_; 
v___x_3266_ = lean_unsigned_to_nat(0u);
v___x_3267_ = lean_array_get_size(v_data_3258_);
v___x_3268_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__9));
v___x_3269_ = lean_nat_dec_lt(v___x_3266_, v___x_3267_);
if (v___x_3269_ == 0)
{
lean_dec_ref(v_data_3258_);
v___y_3261_ = v___x_3266_;
goto v___jp_3260_;
}
else
{
lean_object* v___f_3270_; size_t v___x_3271_; size_t v___x_3272_; lean_object* v___x_3273_; 
v___f_3270_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_sum___redArg___closed__0));
v___x_3271_ = ((size_t)0ULL);
v___x_3272_ = lean_usize_of_nat(v___x_3267_);
v___x_3273_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_3268_, v___f_3270_, v_data_3258_, v___x_3271_, v___x_3272_, v___x_3266_);
v___y_3261_ = v___x_3273_;
goto v___jp_3260_;
}
v___jp_3260_:
{
lean_object* v___x_3262_; lean_object* v___x_3263_; lean_object* v___x_3264_; uint8_t v_tag_3265_; 
v___x_3262_ = lean_unsigned_to_nat(1u);
v___x_3263_ = lean_mk_empty_array_with_capacity(v___x_3262_);
v___x_3264_ = lean_array_push(v___x_3263_, v___y_3261_);
v_tag_3265_ = 0;
struct lean_results_1 _res = {v___x_3264_, v_tag_3265_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sum___redArg___boxed(lean_object* v_data_3274_, lean_object* v_a_3275_){
_start:
{
lean_object* v_res_3276_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_sum___redArg(v_data_3274_);
v_res_3276_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3276_, 0, _res.v0);
}
return v_res_3276_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_sum(lean_object* v_data_3277_, lean_object* v_a_3278_, lean_object* v_a_3279_, lean_object* v_a_3280_, lean_object* v_a_3281_){
_start:
{
lean_object* v___y_3284_; lean_object* v___x_3289_; lean_object* v___x_3290_; lean_object* v___x_3291_; uint8_t v___x_3292_; 
v___x_3289_ = lean_unsigned_to_nat(0u);
v___x_3290_ = lean_array_get_size(v_data_3277_);
v___x_3291_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_sortedBySize___redArg___closed__9));
v___x_3292_ = lean_nat_dec_lt(v___x_3289_, v___x_3290_);
if (v___x_3292_ == 0)
{
lean_dec_ref(v_data_3277_);
v___y_3284_ = v___x_3289_;
goto v___jp_3283_;
}
else
{
lean_object* v___f_3293_; size_t v___x_3294_; size_t v___x_3295_; lean_object* v___x_3296_; 
v___f_3293_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_sum___redArg___closed__0));
v___x_3294_ = ((size_t)0ULL);
v___x_3295_ = lean_usize_of_nat(v___x_3290_);
v___x_3296_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_3291_, v___f_3293_, v_data_3277_, v___x_3294_, v___x_3295_, v___x_3289_);
v___y_3284_ = v___x_3296_;
goto v___jp_3283_;
}
v___jp_3283_:
{
lean_object* v___x_3285_; lean_object* v___x_3286_; lean_object* v___x_3287_; uint8_t v_tag_3288_; 
v___x_3285_ = lean_unsigned_to_nat(1u);
v___x_3286_ = lean_mk_empty_array_with_capacity(v___x_3285_);
v___x_3287_ = lean_array_push(v___x_3286_, v___y_3284_);
v_tag_3288_ = 0;
struct lean_results_1 _res = {v___x_3287_, v_tag_3288_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_sum___boxed(lean_object* v_data_3297_, lean_object* v_a_3298_, lean_object* v_a_3299_, lean_object* v_a_3300_, lean_object* v_a_3301_, lean_object* v_a_3302_){
_start:
{
lean_object* v_res_3303_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_sum(v_data_3297_, v_a_3298_, v_a_3299_, v_a_3300_, v_a_3301_);
v_res_3303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3303_, 0, _res.v0);
}
lean_dec(v_a_3301_);
lean_dec_ref(v_a_3300_);
lean_dec(v_a_3299_);
lean_dec_ref(v_a_3298_);
return v_res_3303_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_tail___redArg(lean_object* v_n_3304_, lean_object* v_data_3305_){
_start:
{
lean_object* v_lower_3308_; lean_object* v_upper_3309_; lean_object* v___x_3313_; lean_object* v___x_3314_; lean_object* v___x_3315_; uint8_t v___x_3316_; 
v___x_3313_ = lean_array_get_size(v_data_3305_);
v___x_3314_ = lean_nat_sub(v___x_3313_, v_n_3304_);
v___x_3315_ = lean_unsigned_to_nat(0u);
v___x_3316_ = lean_nat_dec_le(v___x_3314_, v___x_3315_);
if (v___x_3316_ == 0)
{
v_lower_3308_ = v___x_3314_;
v_upper_3309_ = v___x_3313_;
goto v___jp_3307_;
}
else
{
lean_dec(v___x_3314_);
v_lower_3308_ = v___x_3315_;
v_upper_3309_ = v___x_3313_;
goto v___jp_3307_;
}
v___jp_3307_:
{
lean_object* v___x_3310_; lean_object* v___x_3311_; uint8_t v_tag_3312_; 
v___x_3310_ = l_Array_toSubarray___redArg(v_data_3305_, v_lower_3308_, v_upper_3309_);
v___x_3311_ = l_Subarray_copy___redArg(v___x_3310_);
v_tag_3312_ = 0;
struct lean_results_1 _res = {v___x_3311_, v_tag_3312_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_tail___redArg___boxed(lean_object* v_n_3317_, lean_object* v_data_3318_, lean_object* v_a_3319_){
_start:
{
lean_object* v_res_3320_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_tail___redArg(v_n_3317_, v_data_3318_);
v_res_3320_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3320_, 0, _res.v0);
}
lean_dec(v_n_3317_);
return v_res_3320_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_tail(lean_object* v_00_u03b1_3321_, lean_object* v_n_3322_, lean_object* v_data_3323_, lean_object* v_a_3324_, lean_object* v_a_3325_, lean_object* v_a_3326_, lean_object* v_a_3327_){
_start:
{
lean_object* v_lower_3330_; lean_object* v_upper_3331_; lean_object* v___x_3335_; lean_object* v___x_3336_; lean_object* v___x_3337_; uint8_t v___x_3338_; 
v___x_3335_ = lean_array_get_size(v_data_3323_);
v___x_3336_ = lean_nat_sub(v___x_3335_, v_n_3322_);
v___x_3337_ = lean_unsigned_to_nat(0u);
v___x_3338_ = lean_nat_dec_le(v___x_3336_, v___x_3337_);
if (v___x_3338_ == 0)
{
v_lower_3330_ = v___x_3336_;
v_upper_3331_ = v___x_3335_;
goto v___jp_3329_;
}
else
{
lean_dec(v___x_3336_);
v_lower_3330_ = v___x_3337_;
v_upper_3331_ = v___x_3335_;
goto v___jp_3329_;
}
v___jp_3329_:
{
lean_object* v___x_3332_; lean_object* v___x_3333_; uint8_t v_tag_3334_; 
v___x_3332_ = l_Array_toSubarray___redArg(v_data_3323_, v_lower_3330_, v_upper_3331_);
v___x_3333_ = l_Subarray_copy___redArg(v___x_3332_);
v_tag_3334_ = 0;
struct lean_results_1 _res = {v___x_3333_, v_tag_3334_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_tail___boxed(lean_object* v_00_u03b1_3339_, lean_object* v_n_3340_, lean_object* v_data_3341_, lean_object* v_a_3342_, lean_object* v_a_3343_, lean_object* v_a_3344_, lean_object* v_a_3345_, lean_object* v_a_3346_){
_start:
{
lean_object* v_res_3347_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_tail(v_00_u03b1_3339_, v_n_3340_, v_data_3341_, v_a_3342_, v_a_3343_, v_a_3344_, v_a_3345_);
v_res_3347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3347_, 0, _res.v0);
}
lean_dec(v_a_3345_);
lean_dec_ref(v_a_3344_);
lean_dec(v_a_3343_);
lean_dec_ref(v_a_3342_);
lean_dec(v_n_3340_);
return v_res_3347_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_head___redArg(lean_object* v_n_3348_, lean_object* v_data_3349_){
_start:
{
lean_object* v___x_3351_; lean_object* v___x_3352_; lean_object* v___x_3353_; uint8_t v_tag_3354_; 
v___x_3351_ = lean_unsigned_to_nat(0u);
v___x_3352_ = l_Array_toSubarray___redArg(v_data_3349_, v___x_3351_, v_n_3348_);
v___x_3353_ = l_Subarray_copy___redArg(v___x_3352_);
v_tag_3354_ = 0;
struct lean_results_1 _res = {v___x_3353_, v_tag_3354_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_head___redArg___boxed(lean_object* v_n_3355_, lean_object* v_data_3356_, lean_object* v_a_3357_){
_start:
{
lean_object* v_res_3358_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_head___redArg(v_n_3355_, v_data_3356_);
v_res_3358_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3358_, 0, _res.v0);
}
return v_res_3358_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_head(lean_object* v_00_u03b1_3359_, lean_object* v_n_3360_, lean_object* v_data_3361_, lean_object* v_a_3362_, lean_object* v_a_3363_, lean_object* v_a_3364_, lean_object* v_a_3365_){
_start:
{
lean_object* v___x_3367_; lean_object* v___x_3368_; lean_object* v___x_3369_; uint8_t v_tag_3370_; 
v___x_3367_ = lean_unsigned_to_nat(0u);
v___x_3368_ = l_Array_toSubarray___redArg(v_data_3361_, v___x_3367_, v_n_3360_);
v___x_3369_ = l_Subarray_copy___redArg(v___x_3368_);
v_tag_3370_ = 0;
struct lean_results_1 _res = {v___x_3369_, v_tag_3370_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_head___boxed(lean_object* v_00_u03b1_3371_, lean_object* v_n_3372_, lean_object* v_data_3373_, lean_object* v_a_3374_, lean_object* v_a_3375_, lean_object* v_a_3376_, lean_object* v_a_3377_, lean_object* v_a_3378_){
_start:
{
lean_object* v_res_3379_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_head(v_00_u03b1_3371_, v_n_3372_, v_data_3373_, v_a_3374_, v_a_3375_, v_a_3376_, v_a_3377_);
v_res_3379_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3379_, 0, _res.v0);
}
lean_dec(v_a_3377_);
lean_dec_ref(v_a_3376_);
lean_dec(v_a_3375_);
lean_dec_ref(v_a_3374_);
return v_res_3379_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0(lean_object* v_probe_3385_, lean_object* v___x_3386_, lean_object* v_inst_3387_, lean_object* v___x_3388_, lean_object* v___x_3389_, lean_object* v_toMonadRef_3390_, lean_object* v___f_3391_, lean_object* v_decls_3392_, lean_object* v___y_3393_, lean_object* v___y_3394_, lean_object* v___y_3395_, lean_object* v___y_3396_){
_start:
{
lean_object* v___x_3398_; 
lean_inc(v___y_3396_);
lean_inc_ref(v___y_3395_);
lean_inc(v___y_3394_);
lean_inc_ref(v___y_3393_);
lean_inc_ref(v_decls_3392_);
v___x_3398_ = lean_apply_6(v_probe_3385_, v_decls_3392_, v___y_3393_, v___y_3394_, v___y_3395_, v___y_3396_, lean_box(0));
if (lean_ptr_tag(v___x_3398_) == 0)
{
lean_object* v_toCold_3399_; lean_object* v_options_3400_; uint8_t v_hasTrace_3401_; 
v_toCold_3399_ = lean_ctor_get(v___y_3395_, 0);
v_options_3400_ = lean_ctor_get(v_toCold_3399_, 2);
v_hasTrace_3401_ = lean_ctor_get_uint8(v_options_3400_, sizeof(void*)*1);
if (v_hasTrace_3401_ == 0)
{
uint8_t v_tag_3402_; 
lean_dec_ref_known(v___x_3398_, 1);
lean_dec_ref(v___f_3391_);
lean_dec_ref(v_toMonadRef_3390_);
lean_dec_ref(v___x_3389_);
lean_dec_ref(v___x_3388_);
lean_dec_ref(v_inst_3387_);
lean_dec_ref(v___x_3386_);
v_tag_3402_ = 0;
struct lean_results_1 _res = {v_decls_3392_, v_tag_3402_};
return _res;
}
else
{
lean_object* v_a_3403_; lean_object* v___x_3405_; uint8_t v_isShared_3406_; uint8_t v_isSharedCheck_3427_; 
v_a_3403_ = lean_ctor_get(v___x_3398_, 0);
v_isSharedCheck_3427_ = !lean_is_exclusive(v___x_3398_);
if (v_isSharedCheck_3427_ == 0)
{
v___x_3405_ = v___x_3398_;
v_isShared_3406_ = v_isSharedCheck_3427_;
goto v_resetjp_3404_;
}
else
{
lean_inc(v_a_3403_);
lean_dec(v___x_3398_);
v___x_3405_ = lean_box(0);
v_isShared_3406_ = v_isSharedCheck_3427_;
goto v_resetjp_3404_;
}
v_resetjp_3404_:
{
lean_object* v_inheritedTraceOptions_3407_; lean_object* v___x_3408_; lean_object* v___x_3409_; lean_object* v___x_3410_; lean_object* v___x_3411_; uint8_t v___x_3412_; 
v_inheritedTraceOptions_3407_ = lean_ctor_get(v_toCold_3399_, 11);
v___x_3408_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__0));
v___x_3409_ = l_Lean_Name_mkStr2(v___x_3408_, v___x_3386_);
v___x_3410_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__2));
lean_inc(v___x_3409_);
v___x_3411_ = l_Lean_Name_append(v___x_3410_, v___x_3409_);
v___x_3412_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3407_, v_options_3400_, v___x_3411_);
lean_dec(v___x_3411_);
if (v___x_3412_ == 0)
{
uint8_t v_tag_3413_; 
lean_dec(v___x_3409_);
lean_del_object(v___x_3405_);
lean_dec(v_a_3403_);
lean_dec_ref(v___f_3391_);
lean_dec_ref(v_toMonadRef_3390_);
lean_dec_ref(v___x_3389_);
lean_dec_ref(v___x_3388_);
lean_dec_ref(v_inst_3387_);
v_tag_3413_ = 0;
struct lean_results_1 _res = {v_decls_3392_, v_tag_3413_};
return _res;
}
else
{
lean_object* v___x_3414_; lean_object* v___x_3415_; lean_object* v___x_3416_; lean_object* v___x_3417_; lean_object* v___x_3419_; 
v___x_3414_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___closed__3));
v___x_3415_ = lean_array_to_list(v_a_3403_);
v___x_3416_ = l_List_toString___redArg(v_inst_3387_, v___x_3415_);
v___x_3417_ = lean_string_append(v___x_3414_, v___x_3416_);
lean_dec_ref(v___x_3416_);
if (v_isShared_3406_ == 0)
{
lean_ctor_set_tag(v___x_3405_, 3);
lean_ctor_set(v___x_3405_, 0, v___x_3417_);
v___x_3419_ = v___x_3405_;
goto v_reusejp_3418_;
}
else
{
lean_object* v_reuseFailAlloc_3426_; 
v_reuseFailAlloc_3426_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3426_, 0, v___x_3417_);
v___x_3419_ = v_reuseFailAlloc_3426_;
goto v_reusejp_3418_;
}
v_reusejp_3418_:
{
lean_object* v___x_3420_; lean_object* v___x_785__overap_3421_; lean_object* v___x_3422_; 
v___x_3420_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3420_, 0, v___x_3419_);
v___x_785__overap_3421_ = l_Lean_addTrace___redArg(v___x_3388_, v___x_3389_, v_toMonadRef_3390_, v___f_3391_, v___x_3409_, v___x_3420_);
lean_inc(v___y_3396_);
lean_inc_ref(v___y_3395_);
lean_inc(v___y_3394_);
lean_inc_ref(v___y_3393_);
v___x_3422_ = lean_apply_5(v___x_785__overap_3421_, v___y_3393_, v___y_3394_, v___y_3395_, v___y_3396_, lean_box(0));
if (lean_obj_tag(v___x_3422_) == 0)
{
uint8_t v_tag_3423_; 
lean_dec_ref_known(v___x_3422_, 1);
v_tag_3423_ = 0;
struct lean_results_1 _res = {v_decls_3392_, v_tag_3423_};
return _res;
}
else
{
lean_object* v_a_3424_; uint8_t v_tag_3425_; 
lean_dec_ref(v_decls_3392_);
v_a_3424_ = lean_ctor_get(v___x_3422_, 0);
lean_inc(v_a_3424_);
lean_dec_ref_known(v___x_3422_, 1);
v_tag_3425_ = 1;
struct lean_results_1 _res = {v_a_3424_, v_tag_3425_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v_a_3428_; uint8_t v_tag_3429_; 
lean_dec_ref(v_decls_3392_);
lean_dec_ref(v___f_3391_);
lean_dec_ref(v_toMonadRef_3390_);
lean_dec_ref(v___x_3389_);
lean_dec_ref(v___x_3388_);
lean_dec_ref(v_inst_3387_);
lean_dec_ref(v___x_3386_);
v_a_3428_ = lean_ctor_get(v___x_3398_, 0);
lean_inc(v_a_3428_);
lean_dec_ref_known(v___x_3398_, 1);
v_tag_3429_ = 1;
struct lean_results_1 _res = {v_a_3428_, v_tag_3429_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___boxed(lean_object* v_probe_3430_, lean_object* v___x_3431_, lean_object* v_inst_3432_, lean_object* v___x_3433_, lean_object* v___x_3434_, lean_object* v_toMonadRef_3435_, lean_object* v___f_3436_, lean_object* v_decls_3437_, lean_object* v___y_3438_, lean_object* v___y_3439_, lean_object* v___y_3440_, lean_object* v___y_3441_, lean_object* v___y_3442_){
_start:
{
lean_object* v_res_3443_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0(v_probe_3430_, v___x_3431_, v_inst_3432_, v___x_3433_, v___x_3434_, v_toMonadRef_3435_, v___f_3436_, v_decls_3437_, v___y_3438_, v___y_3439_, v___y_3440_, v___y_3441_);
v_res_3443_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3443_, 0, _res.v0);
}
lean_dec(v___y_3441_);
lean_dec_ref(v___y_3440_);
lean_dec(v___y_3439_);
lean_dec_ref(v___y_3438_);
return v_res_3443_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__2(void){
_start:
{
lean_object* v___x_3446_; lean_object* v___x_3447_; lean_object* v___x_3448_; 
v___x_3446_ = l_Lean_Core_instMonadTraceCoreM;
v___x_3447_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__1));
v___x_3448_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___x_3447_, v___x_3446_);
return v___x_3448_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__3(void){
_start:
{
lean_object* v___x_3449_; lean_object* v___f_3450_; lean_object* v___x_3451_; 
v___x_3449_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__2, &l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__2_once, _init_l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__2);
v___f_3450_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__0));
v___x_3451_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___f_3450_, v___x_3449_);
return v___x_3451_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__6(void){
_start:
{
lean_object* v___x_3454_; lean_object* v___x_3455_; lean_object* v___x_3456_; lean_object* v___x_3457_; 
v___x_3454_ = l_Lean_Core_instMonadQuotationCoreM;
v___x_3455_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__1));
v___x_3456_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__5));
v___x_3457_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_3456_, v___x_3455_, v___x_3454_);
return v___x_3457_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__7(void){
_start:
{
lean_object* v___x_3458_; lean_object* v___f_3459_; lean_object* v___f_3460_; lean_object* v___x_3461_; 
v___x_3458_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__6, &l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__6_once, _init_l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__6);
v___f_3459_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__0));
v___f_3460_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__4));
v___x_3461_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_3460_, v___f_3459_, v___x_3458_);
return v___x_3461_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg(lean_object* v_inst_3466_, uint8_t v_phase_3467_, lean_object* v_probe_3468_){
_start:
{
lean_object* v___x_3469_; lean_object* v_toApplicative_3470_; lean_object* v_toFunctor_3471_; lean_object* v_toSeq_3472_; lean_object* v_toSeqLeft_3473_; lean_object* v_toSeqRight_3474_; lean_object* v___f_3475_; lean_object* v___f_3476_; lean_object* v___f_3477_; lean_object* v___f_3478_; lean_object* v___x_3479_; lean_object* v___f_3480_; lean_object* v___f_3481_; lean_object* v___f_3482_; lean_object* v___x_3483_; lean_object* v___x_3484_; lean_object* v___x_3485_; lean_object* v_toApplicative_3486_; lean_object* v___x_3488_; uint8_t v_isShared_3489_; uint8_t v_isSharedCheck_3523_; 
v___x_3469_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1, &l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_Probe_map___redArg___closed__1);
v_toApplicative_3470_ = lean_ctor_get(v___x_3469_, 0);
v_toFunctor_3471_ = lean_ctor_get(v_toApplicative_3470_, 0);
v_toSeq_3472_ = lean_ctor_get(v_toApplicative_3470_, 2);
v_toSeqLeft_3473_ = lean_ctor_get(v_toApplicative_3470_, 3);
v_toSeqRight_3474_ = lean_ctor_get(v_toApplicative_3470_, 4);
v___f_3475_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__2));
v___f_3476_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_3471_, 2);
v___f_3477_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3477_, 0, v_toFunctor_3471_);
v___f_3478_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3478_, 0, v_toFunctor_3471_);
v___x_3479_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3479_, 0, v___f_3477_);
lean_ctor_set(v___x_3479_, 1, v___f_3478_);
lean_inc(v_toSeqRight_3474_);
v___f_3480_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3480_, 0, v_toSeqRight_3474_);
lean_inc(v_toSeqLeft_3473_);
v___f_3481_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3481_, 0, v_toSeqLeft_3473_);
lean_inc(v_toSeq_3472_);
v___f_3482_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3482_, 0, v_toSeq_3472_);
v___x_3483_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3483_, 0, v___x_3479_);
lean_ctor_set(v___x_3483_, 1, v___f_3475_);
lean_ctor_set(v___x_3483_, 2, v___f_3482_);
lean_ctor_set(v___x_3483_, 3, v___f_3481_);
lean_ctor_set(v___x_3483_, 4, v___f_3480_);
v___x_3484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3484_, 0, v___x_3483_);
lean_ctor_set(v___x_3484_, 1, v___f_3476_);
v___x_3485_ = l_StateRefT_x27_instMonad___redArg(v___x_3484_);
v_toApplicative_3486_ = lean_ctor_get(v___x_3485_, 0);
v_isSharedCheck_3523_ = !lean_is_exclusive(v___x_3485_);
if (v_isSharedCheck_3523_ == 0)
{
lean_object* v_unused_3524_; 
v_unused_3524_ = lean_ctor_get(v___x_3485_, 1);
lean_dec(v_unused_3524_);
v___x_3488_ = v___x_3485_;
v_isShared_3489_ = v_isSharedCheck_3523_;
goto v_resetjp_3487_;
}
else
{
lean_inc(v_toApplicative_3486_);
lean_dec(v___x_3485_);
v___x_3488_ = lean_box(0);
v_isShared_3489_ = v_isSharedCheck_3523_;
goto v_resetjp_3487_;
}
v_resetjp_3487_:
{
lean_object* v_toFunctor_3490_; lean_object* v_toSeq_3491_; lean_object* v_toSeqLeft_3492_; lean_object* v_toSeqRight_3493_; lean_object* v___x_3495_; uint8_t v_isShared_3496_; uint8_t v_isSharedCheck_3521_; 
v_toFunctor_3490_ = lean_ctor_get(v_toApplicative_3486_, 0);
v_toSeq_3491_ = lean_ctor_get(v_toApplicative_3486_, 2);
v_toSeqLeft_3492_ = lean_ctor_get(v_toApplicative_3486_, 3);
v_toSeqRight_3493_ = lean_ctor_get(v_toApplicative_3486_, 4);
v_isSharedCheck_3521_ = !lean_is_exclusive(v_toApplicative_3486_);
if (v_isSharedCheck_3521_ == 0)
{
lean_object* v_unused_3522_; 
v_unused_3522_ = lean_ctor_get(v_toApplicative_3486_, 1);
lean_dec(v_unused_3522_);
v___x_3495_ = v_toApplicative_3486_;
v_isShared_3496_ = v_isSharedCheck_3521_;
goto v_resetjp_3494_;
}
else
{
lean_inc(v_toSeqRight_3493_);
lean_inc(v_toSeqLeft_3492_);
lean_inc(v_toSeq_3491_);
lean_inc(v_toFunctor_3490_);
lean_dec(v_toApplicative_3486_);
v___x_3495_ = lean_box(0);
v_isShared_3496_ = v_isSharedCheck_3521_;
goto v_resetjp_3494_;
}
v_resetjp_3494_:
{
lean_object* v___f_3497_; lean_object* v___f_3498_; lean_object* v___f_3499_; lean_object* v___f_3500_; lean_object* v___x_3501_; lean_object* v___f_3502_; lean_object* v___f_3503_; lean_object* v___f_3504_; lean_object* v___x_3506_; 
v___f_3497_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__4));
v___f_3498_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_map___redArg___closed__5));
lean_inc_ref(v_toFunctor_3490_);
v___f_3499_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3499_, 0, v_toFunctor_3490_);
v___f_3500_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3500_, 0, v_toFunctor_3490_);
v___x_3501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3501_, 0, v___f_3499_);
lean_ctor_set(v___x_3501_, 1, v___f_3500_);
v___f_3502_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3502_, 0, v_toSeqRight_3493_);
v___f_3503_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3503_, 0, v_toSeqLeft_3492_);
v___f_3504_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3504_, 0, v_toSeq_3491_);
if (v_isShared_3496_ == 0)
{
lean_ctor_set(v___x_3495_, 4, v___f_3502_);
lean_ctor_set(v___x_3495_, 3, v___f_3503_);
lean_ctor_set(v___x_3495_, 2, v___f_3504_);
lean_ctor_set(v___x_3495_, 1, v___f_3497_);
lean_ctor_set(v___x_3495_, 0, v___x_3501_);
v___x_3506_ = v___x_3495_;
goto v_reusejp_3505_;
}
else
{
lean_object* v_reuseFailAlloc_3520_; 
v_reuseFailAlloc_3520_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3520_, 0, v___x_3501_);
lean_ctor_set(v_reuseFailAlloc_3520_, 1, v___f_3497_);
lean_ctor_set(v_reuseFailAlloc_3520_, 2, v___f_3504_);
lean_ctor_set(v_reuseFailAlloc_3520_, 3, v___f_3503_);
lean_ctor_set(v_reuseFailAlloc_3520_, 4, v___f_3502_);
v___x_3506_ = v_reuseFailAlloc_3520_;
goto v_reusejp_3505_;
}
v_reusejp_3505_:
{
lean_object* v___x_3508_; 
if (v_isShared_3489_ == 0)
{
lean_ctor_set(v___x_3488_, 1, v___f_3498_);
lean_ctor_set(v___x_3488_, 0, v___x_3506_);
v___x_3508_ = v___x_3488_;
goto v_reusejp_3507_;
}
else
{
lean_object* v_reuseFailAlloc_3519_; 
v_reuseFailAlloc_3519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3519_, 0, v___x_3506_);
lean_ctor_set(v_reuseFailAlloc_3519_, 1, v___f_3498_);
v___x_3508_ = v_reuseFailAlloc_3519_;
goto v_reusejp_3507_;
}
v_reusejp_3507_:
{
lean_object* v___x_3509_; lean_object* v___x_3510_; lean_object* v_toMonadRef_3511_; lean_object* v___f_3512_; lean_object* v___x_3513_; uint8_t v___x_3514_; lean_object* v___x_3515_; lean_object* v___f_3516_; lean_object* v___x_3517_; lean_object* v___x_3518_; 
v___x_3509_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__3, &l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__3_once, _init_l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__3);
v___x_3510_ = lean_obj_once(&l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__7, &l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__7_once, _init_l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__7);
v_toMonadRef_3511_ = lean_ctor_get(v___x_3510_, 0);
v___f_3512_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__8));
v___x_3513_ = lean_unsigned_to_nat(0u);
v___x_3514_ = 0;
v___x_3515_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__9));
lean_inc_ref(v_toMonadRef_3511_);
v___f_3516_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___lam__0___boxed), 13, 7);
lean_closure_set(v___f_3516_, 0, v_probe_3468_);
lean_closure_set(v___f_3516_, 1, v___x_3515_);
lean_closure_set(v___f_3516_, 2, v_inst_3466_);
lean_closure_set(v___f_3516_, 3, v___x_3508_);
lean_closure_set(v___f_3516_, 4, v___x_3509_);
lean_closure_set(v___f_3516_, 5, v_toMonadRef_3511_);
lean_closure_set(v___f_3516_, 6, v___f_3512_);
v___x_3517_ = ((lean_object*)(l_Lean_Compiler_LCNF_Probe_toPass___redArg___closed__10));
v___x_3518_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_3518_, 0, v___x_3513_);
lean_ctor_set(v___x_3518_, 1, v___x_3517_);
lean_ctor_set(v___x_3518_, 2, v___f_3516_);
lean_ctor_set_uint8(v___x_3518_, sizeof(void*)*3, v_phase_3467_);
lean_ctor_set_uint8(v___x_3518_, sizeof(void*)*3 + 1, v_phase_3467_);
lean_ctor_set_uint8(v___x_3518_, sizeof(void*)*3 + 2, v___x_3514_);
return v___x_3518_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toPass___redArg___boxed(lean_object* v_inst_3525_, lean_object* v_phase_3526_, lean_object* v_probe_3527_){
_start:
{
uint8_t v_phase_boxed_3528_; lean_object* v_res_3529_; 
v_phase_boxed_3528_ = lean_unbox(v_phase_3526_);
v_res_3529_ = l_Lean_Compiler_LCNF_Probe_toPass___redArg(v_inst_3525_, v_phase_boxed_3528_, v_probe_3527_);
return v_res_3529_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toPass(lean_object* v_00_u03b2_3530_, lean_object* v_inst_3531_, uint8_t v_phase_3532_, lean_object* v_probe_3533_){
_start:
{
lean_object* v___x_3534_; 
v___x_3534_ = l_Lean_Compiler_LCNF_Probe_toPass___redArg(v_inst_3531_, v_phase_3532_, v_probe_3533_);
return v___x_3534_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Probe_toPass___boxed(lean_object* v_00_u03b2_3535_, lean_object* v_inst_3536_, lean_object* v_phase_3537_, lean_object* v_probe_3538_){
_start:
{
uint8_t v_phase_boxed_3539_; lean_object* v_res_3540_; 
v_phase_boxed_3539_ = lean_unbox(v_phase_3537_);
v_res_3540_ = l_Lean_Compiler_LCNF_Probe_toPass(v_00_u03b2_3535_, v_inst_3536_, v_phase_boxed_3539_, v_probe_3538_);
return v_res_3540_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__24_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3599_; lean_object* v___x_3600_; lean_object* v___x_3601_; 
v___x_3599_ = lean_unsigned_to_nat(4008565020u);
v___x_3600_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__23_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_));
v___x_3601_ = l_Lean_Name_num___override(v___x_3600_, v___x_3599_);
return v___x_3601_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__26_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3603_; lean_object* v___x_3604_; lean_object* v___x_3605_; 
v___x_3603_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__25_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_));
v___x_3604_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__24_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__24_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__24_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_);
v___x_3605_ = l_Lean_Name_str___override(v___x_3604_, v___x_3603_);
return v___x_3605_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__28_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3607_; lean_object* v___x_3608_; lean_object* v___x_3609_; 
v___x_3607_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__27_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_));
v___x_3608_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__26_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__26_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__26_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_);
v___x_3609_ = l_Lean_Name_str___override(v___x_3608_, v___x_3607_);
return v___x_3609_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__29_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3610_; lean_object* v___x_3611_; lean_object* v___x_3612_; 
v___x_3610_ = lean_unsigned_to_nat(2u);
v___x_3611_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__28_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__28_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__28_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_);
v___x_3612_ = l_Lean_Name_num___override(v___x_3611_, v___x_3610_);
return v___x_3612_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3614_; uint8_t v___x_3615_; lean_object* v___x_3616_; 
v___x_3614_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__0_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_));
v___x_3615_ = 1;
v___x_3616_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__29_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__29_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn___closed__29_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_3614_, v___x_3615_, v___x_3616_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2____boxed(lean_object* v_a_3619_){
_start:
{
lean_object* v_res_3620_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2_();
v_res_3620_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3620_, 0, _res.v0);
}
return v_res_3620_;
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
res = l___private_Lean_Compiler_LCNF_Probing_0__Lean_Compiler_LCNF_Probe_initFn_00___x40_Lean_Compiler_LCNF_Probing_4008565020____hygCtx___hyg_2____boxed(lean_box(0));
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
