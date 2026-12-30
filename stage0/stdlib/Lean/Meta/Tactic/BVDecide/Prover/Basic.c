// Lean compiler output
// Module: Lean.Meta.Tactic.BVDecide.Prover.Basic
// Imports: public import Lean.Meta.Tactic.BVDecide.Reflect public import Lean.Meta.Tactic.BVDecide.Counterexample public import Lean.Meta.Tactic.BVDecide.LRAT.Cert import Lean.Meta.Sym.SymM import Lean.Meta.Sym.Util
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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_SatAtBVLogical_and___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_toString(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_SatAtBVLogical_of___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_LemmaM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_sharecommon_quick(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_mono_nanos_now();
lean_object* lean_io_get_num_heartbeats();
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_UnsatProver_map___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_UnsatProver_map___redArg___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_UnsatProver_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_UnsatProver_map___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__1_spec__3_spec__8___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0___redArg(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "bv_decide"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__1_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__2;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__3;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_reflectBV___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 443, .m_capacity = 443, .m_length = 442, .m_data = "None of the hypotheses are in the supported BitVec fragment after applying preprocessing.\nThere are three potential reasons for this:\n1. If you are using custom BitVec constructs simplify them to built-in ones.\n2. If your problem is using only built-in ones it might currently be out of reach.\n   Consider expressing it in terms of different operations that are better supported.\n3. The original goal was reduced to False and is thus invalid."};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_reflectBV___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_reflectBV___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_reflectBV___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_reflectBV___lam__0___closed__0_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_reflectBV___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_reflectBV___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_reflectBV___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_reflectBV___lam__0___closed__1_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_reflectBV___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_reflectBV___lam__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_reflectBV___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_reflectBV___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_reflectBV___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_reflectBV___closed__0;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_reflectBV___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_reflectBV___closed__1;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_reflectBV___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_reflectBV___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_reflectBV(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_reflectBV___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__2___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__1_spec__3_spec__8(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__1___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__1___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Reflecting goal into BVLogicalExpr"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__0___closed__0_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__0___closed__1_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__0___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__3_spec__5(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__6___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__5___boxed(lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3___boxed(lean_object**);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__1___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__1___closed__1_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Reflected bv logical expression: "};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__1___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__1___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__1___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__1___boxed(lean_object**);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__0___boxed, .m_arity = 14, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___closed__0_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___closed__1_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___closed__2_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "bv"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(139, 41, 106, 94, 234, 34, 111, 146)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__3___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_UnsatProver_map___redArg(lean_object* v_f_1_, lean_object* v_x_2_, lean_object* v_g_3_, lean_object* v_r_4_, lean_object* v_a_5_, lean_object* v_a_6_, lean_object* v_a_7_, lean_object* v_a_8_, lean_object* v_a_9_, lean_object* v_a_10_, lean_object* v_a_11_, lean_object* v_a_12_, lean_object* v_a_13_, lean_object* v_a_14_, lean_object* v_a_15_, lean_object* v_a_16_){
_start:
{
lean_object* v___x_18_; 
lean_inc(v_a_16_);
lean_inc_ref(v_a_15_);
lean_inc(v_a_14_);
lean_inc_ref(v_a_13_);
lean_inc(v_a_12_);
lean_inc_ref(v_a_11_);
lean_inc(v_a_10_);
lean_inc_ref(v_a_9_);
lean_inc(v_a_8_);
lean_inc(v_a_7_);
lean_inc_ref(v_a_6_);
lean_inc(v_a_5_);
v___x_18_ = lean_apply_15(v_x_2_, v_g_3_, v_r_4_, v_a_5_, v_a_6_, v_a_7_, v_a_8_, v_a_9_, v_a_10_, v_a_11_, v_a_12_, v_a_13_, v_a_14_, v_a_15_, v_a_16_, lean_box(0));
if (lean_ptr_tag(v___x_18_) == 0)
{
lean_object* v_a_19_; 
v_a_19_ = lean_ctor_get(v___x_18_, 0);
lean_inc(v_a_19_);
lean_dec_ref_known(v___x_18_, 1);
if (lean_obj_tag(v_a_19_) == 0)
{
lean_object* v_a_20_; lean_object* v___x_22_; uint8_t v_isShared_23_; uint8_t v_isSharedCheck_28_; 
lean_dec(v_f_1_);
v_a_20_ = lean_ctor_get(v_a_19_, 0);
v_isSharedCheck_28_ = !lean_is_exclusive(v_a_19_);
if (v_isSharedCheck_28_ == 0)
{
v___x_22_ = v_a_19_;
v_isShared_23_ = v_isSharedCheck_28_;
goto v_resetjp_21_;
}
else
{
lean_inc(v_a_20_);
lean_dec(v_a_19_);
v___x_22_ = lean_box(0);
v_isShared_23_ = v_isSharedCheck_28_;
goto v_resetjp_21_;
}
v_resetjp_21_:
{
lean_object* v___x_25_; 
if (v_isShared_23_ == 0)
{
v___x_25_ = v___x_22_;
goto v_reusejp_24_;
}
else
{
lean_object* v_reuseFailAlloc_27_; 
v_reuseFailAlloc_27_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_27_, 0, v_a_20_);
v___x_25_ = v_reuseFailAlloc_27_;
goto v_reusejp_24_;
}
v_reusejp_24_:
{
uint8_t v_tag_26_; 
v_tag_26_ = 0;
struct lean_results_1 _res = {v___x_25_, v_tag_26_};
return _res;
}
}
}
else
{
lean_object* v_a_29_; lean_object* v___x_31_; uint8_t v_isShared_32_; uint8_t v_isSharedCheck_38_; 
v_a_29_ = lean_ctor_get(v_a_19_, 0);
v_isSharedCheck_38_ = !lean_is_exclusive(v_a_19_);
if (v_isSharedCheck_38_ == 0)
{
v___x_31_ = v_a_19_;
v_isShared_32_ = v_isSharedCheck_38_;
goto v_resetjp_30_;
}
else
{
lean_inc(v_a_29_);
lean_dec(v_a_19_);
v___x_31_ = lean_box(0);
v_isShared_32_ = v_isSharedCheck_38_;
goto v_resetjp_30_;
}
v_resetjp_30_:
{
lean_object* v___x_33_; lean_object* v___x_35_; 
v___x_33_ = lean_apply_1(v_f_1_, v_a_29_);
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 0, v___x_33_);
v___x_35_ = v___x_31_;
goto v_reusejp_34_;
}
else
{
lean_object* v_reuseFailAlloc_37_; 
v_reuseFailAlloc_37_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_37_, 0, v___x_33_);
v___x_35_ = v_reuseFailAlloc_37_;
goto v_reusejp_34_;
}
v_reusejp_34_:
{
uint8_t v_tag_36_; 
v_tag_36_ = 0;
struct lean_results_1 _res = {v___x_35_, v_tag_36_};
return _res;
}
}
}
}
else
{
lean_object* v_a_39_; uint8_t v_tag_40_; 
lean_dec(v_f_1_);
v_a_39_ = lean_ctor_get(v___x_18_, 0);
lean_inc(v_a_39_);
lean_dec_ref_known(v___x_18_, 1);
v_tag_40_ = 1;
struct lean_results_1 _res = {v_a_39_, v_tag_40_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_UnsatProver_map___redArg___boxed(lean_object** _args){
lean_object* v_f_41_ = _args[0];
lean_object* v_x_42_ = _args[1];
lean_object* v_g_43_ = _args[2];
lean_object* v_r_44_ = _args[3];
lean_object* v_a_45_ = _args[4];
lean_object* v_a_46_ = _args[5];
lean_object* v_a_47_ = _args[6];
lean_object* v_a_48_ = _args[7];
lean_object* v_a_49_ = _args[8];
lean_object* v_a_50_ = _args[9];
lean_object* v_a_51_ = _args[10];
lean_object* v_a_52_ = _args[11];
lean_object* v_a_53_ = _args[12];
lean_object* v_a_54_ = _args[13];
lean_object* v_a_55_ = _args[14];
lean_object* v_a_56_ = _args[15];
lean_object* v_a_57_ = _args[16];
_start:
{
lean_object* v_res_58_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_UnsatProver_map___redArg(v_f_41_, v_x_42_, v_g_43_, v_r_44_, v_a_45_, v_a_46_, v_a_47_, v_a_48_, v_a_49_, v_a_50_, v_a_51_, v_a_52_, v_a_53_, v_a_54_, v_a_55_, v_a_56_);
v_res_58_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_58_, 0, _res.v0);
}
lean_dec(v_a_56_);
lean_dec_ref(v_a_55_);
lean_dec(v_a_54_);
lean_dec_ref(v_a_53_);
lean_dec(v_a_52_);
lean_dec_ref(v_a_51_);
lean_dec(v_a_50_);
lean_dec_ref(v_a_49_);
lean_dec(v_a_48_);
lean_dec(v_a_47_);
lean_dec_ref(v_a_46_);
lean_dec(v_a_45_);
return v_res_58_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_UnsatProver_map(lean_object* v_00_u03b1_59_, lean_object* v_00_u03b2_60_, lean_object* v_f_61_, lean_object* v_x_62_, lean_object* v_g_63_, lean_object* v_r_64_, lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_, lean_object* v_a_74_, lean_object* v_a_75_, lean_object* v_a_76_){
_start:
{
return l_Lean_Meta_Tactic_BVDecide_UnsatProver_map___redArg(v_f_61_, v_x_62_, v_g_63_, v_r_64_, v_a_65_, v_a_66_, v_a_67_, v_a_68_, v_a_69_, v_a_70_, v_a_71_, v_a_72_, v_a_73_, v_a_74_, v_a_75_, v_a_76_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_UnsatProver_map___boxed(lean_object** _args){
lean_object* v_00_u03b1_80_ = _args[0];
lean_object* v_00_u03b2_81_ = _args[1];
lean_object* v_f_82_ = _args[2];
lean_object* v_x_83_ = _args[3];
lean_object* v_g_84_ = _args[4];
lean_object* v_r_85_ = _args[5];
lean_object* v_a_86_ = _args[6];
lean_object* v_a_87_ = _args[7];
lean_object* v_a_88_ = _args[8];
lean_object* v_a_89_ = _args[9];
lean_object* v_a_90_ = _args[10];
lean_object* v_a_91_ = _args[11];
lean_object* v_a_92_ = _args[12];
lean_object* v_a_93_ = _args[13];
lean_object* v_a_94_ = _args[14];
lean_object* v_a_95_ = _args[15];
lean_object* v_a_96_ = _args[16];
lean_object* v_a_97_ = _args[17];
lean_object* v_a_98_ = _args[18];
_start:
{
lean_object* v_res_99_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_UnsatProver_map(v_00_u03b1_80_, v_00_u03b2_81_, v_f_82_, v_x_83_, v_g_84_, v_r_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_, v_a_90_, v_a_91_, v_a_92_, v_a_93_, v_a_94_, v_a_95_, v_a_96_, v_a_97_);
v_res_99_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_99_, 0, _res.v0);
}
lean_dec(v_a_97_);
lean_dec_ref(v_a_96_);
lean_dec(v_a_95_);
lean_dec_ref(v_a_94_);
lean_dec(v_a_93_);
lean_dec_ref(v_a_92_);
lean_dec(v_a_91_);
lean_dec_ref(v_a_90_);
lean_dec(v_a_89_);
lean_dec(v_a_88_);
lean_dec_ref(v_a_87_);
lean_dec(v_a_86_);
return v_res_99_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__4___redArg___lam__0(lean_object* v_x_100_, lean_object* v___y_101_, lean_object* v___y_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_){
_start:
{
lean_object* v___x_113_; 
lean_inc(v___y_107_);
lean_inc_ref(v___y_106_);
lean_inc(v___y_105_);
lean_inc_ref(v___y_104_);
lean_inc(v___y_103_);
lean_inc(v___y_102_);
lean_inc_ref(v___y_101_);
v___x_113_ = lean_apply_12(v_x_100_, v___y_101_, v___y_102_, v___y_103_, v___y_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_, v___y_109_, v___y_110_, v___y_111_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_113_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_113_);
lean_dec_ref(v___x_113_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__4___redArg___lam__0___boxed(lean_object* v_x_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_, lean_object* v___y_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_){
_start:
{
lean_object* v_res_127_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__4___redArg___lam__0(v_x_114_, v___y_115_, v___y_116_, v___y_117_, v___y_118_, v___y_119_, v___y_120_, v___y_121_, v___y_122_, v___y_123_, v___y_124_, v___y_125_);
v_res_127_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_127_, 0, _res.v0);
}
lean_dec(v___y_121_);
lean_dec_ref(v___y_120_);
lean_dec(v___y_119_);
lean_dec_ref(v___y_118_);
lean_dec(v___y_117_);
lean_dec(v___y_116_);
lean_dec_ref(v___y_115_);
return v_res_127_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__4___redArg(lean_object* v_mvarId_128_, lean_object* v_x_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_){
_start:
{
lean_object* v___f_142_; lean_object* v___y_143_; uint8_t v___y_144_; 
lean_inc(v___y_136_);
lean_inc_ref(v___y_135_);
lean_inc(v___y_134_);
lean_inc_ref(v___y_133_);
lean_inc(v___y_132_);
lean_inc(v___y_131_);
lean_inc_ref(v___y_130_);
v___f_142_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__4___redArg___lam__0___boxed), 13, 8);
lean_closure_set(v___f_142_, 0, v_x_129_);
lean_closure_set(v___f_142_, 1, v___y_130_);
lean_closure_set(v___f_142_, 2, v___y_131_);
lean_closure_set(v___f_142_, 3, v___y_132_);
lean_closure_set(v___f_142_, 4, v___y_133_);
lean_closure_set(v___f_142_, 5, v___y_134_);
lean_closure_set(v___f_142_, 6, v___y_135_);
lean_closure_set(v___f_142_, 7, v___y_136_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_128_, v___f_142_, v___y_137_, v___y_138_, v___y_139_, v___y_140_);
v___y_143_ = _res.v0;
v___y_144_ = _res.v1;
}
if (v___y_144_ == 0)
{
struct lean_results_1 _res = {v___y_143_, v___y_144_};
return _res;
}
else
{
uint8_t v_tag_145_; 
v_tag_145_ = 1;
struct lean_results_1 _res = {v___y_143_, v_tag_145_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__4___redArg___boxed(lean_object* v_mvarId_146_, lean_object* v_x_147_, lean_object* v___y_148_, lean_object* v___y_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_){
_start:
{
lean_object* v_res_160_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__4___redArg(v_mvarId_146_, v_x_147_, v___y_148_, v___y_149_, v___y_150_, v___y_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_, v___y_156_, v___y_157_, v___y_158_);
v_res_160_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_160_, 0, _res.v0);
}
lean_dec(v___y_158_);
lean_dec_ref(v___y_157_);
lean_dec(v___y_156_);
lean_dec_ref(v___y_155_);
lean_dec(v___y_154_);
lean_dec_ref(v___y_153_);
lean_dec(v___y_152_);
lean_dec_ref(v___y_151_);
lean_dec(v___y_150_);
lean_dec(v___y_149_);
lean_dec_ref(v___y_148_);
return v_res_160_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__4(lean_object* v_00_u03b1_161_, lean_object* v_mvarId_162_, lean_object* v_x_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_, lean_object* v___y_168_, lean_object* v___y_169_, lean_object* v___y_170_, lean_object* v___y_171_, lean_object* v___y_172_, lean_object* v___y_173_, lean_object* v___y_174_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__4___redArg(v_mvarId_162_, v_x_163_, v___y_164_, v___y_165_, v___y_166_, v___y_167_, v___y_168_, v___y_169_, v___y_170_, v___y_171_, v___y_172_, v___y_173_, v___y_174_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__4___boxed(lean_object* v_00_u03b1_178_, lean_object* v_mvarId_179_, lean_object* v_x_180_, lean_object* v___y_181_, lean_object* v___y_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_){
_start:
{
lean_object* v_res_193_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__4(v_00_u03b1_178_, v_mvarId_179_, v_x_180_, v___y_181_, v___y_182_, v___y_183_, v___y_184_, v___y_185_, v___y_186_, v___y_187_, v___y_188_, v___y_189_, v___y_190_, v___y_191_);
v_res_193_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_193_, 0, _res.v0);
}
lean_dec(v___y_191_);
lean_dec_ref(v___y_190_);
lean_dec(v___y_189_);
lean_dec_ref(v___y_188_);
lean_dec(v___y_187_);
lean_dec_ref(v___y_186_);
lean_dec(v___y_185_);
lean_dec_ref(v___y_184_);
lean_dec(v___y_183_);
lean_dec(v___y_182_);
lean_dec_ref(v___y_181_);
return v_res_193_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__3_spec__5(lean_object* v_msgData_194_, lean_object* v___y_195_, lean_object* v___y_196_, lean_object* v___y_197_, lean_object* v___y_198_){
_start:
{
lean_object* v___x_200_; lean_object* v_env_201_; uint8_t v___x_202_; lean_object* v_env_203_; lean_object* v___x_204_; lean_object* v_toCold_205_; lean_object* v_mctx_206_; lean_object* v_lctx_207_; lean_object* v_options_208_; lean_object* v___x_209_; lean_object* v___x_210_; uint8_t v_tag_211_; 
v___x_200_ = lean_st_ref_get(v___y_198_);
v_env_201_ = lean_ctor_get(v___x_200_, 0);
lean_inc_ref(v_env_201_);
lean_dec(v___x_200_);
v___x_202_ = 0;
v_env_203_ = l_Lean_Environment_setRecordingDeps(v_env_201_, v___x_202_);
v___x_204_ = lean_st_ref_get(v___y_196_);
v_toCold_205_ = lean_ctor_get(v___y_197_, 0);
v_mctx_206_ = lean_ctor_get(v___x_204_, 0);
lean_inc_ref(v_mctx_206_);
lean_dec(v___x_204_);
v_lctx_207_ = lean_ctor_get(v___y_195_, 2);
v_options_208_ = lean_ctor_get(v_toCold_205_, 2);
lean_inc_ref(v_options_208_);
lean_inc_ref(v_lctx_207_);
v___x_209_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_209_, 0, v_env_203_);
lean_ctor_set(v___x_209_, 1, v_mctx_206_);
lean_ctor_set(v___x_209_, 2, v_lctx_207_);
lean_ctor_set(v___x_209_, 3, v_options_208_);
v___x_210_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_210_, 0, v___x_209_);
lean_ctor_set(v___x_210_, 1, v_msgData_194_);
v_tag_211_ = 0;
struct lean_results_1 _res = {v___x_210_, v_tag_211_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__3_spec__5___boxed(lean_object* v_msgData_212_, lean_object* v___y_213_, lean_object* v___y_214_, lean_object* v___y_215_, lean_object* v___y_216_, lean_object* v___y_217_){
_start:
{
lean_object* v_res_218_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__3_spec__5(v_msgData_212_, v___y_213_, v___y_214_, v___y_215_, v___y_216_);
v_res_218_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_218_, 0, _res.v0);
}
lean_dec(v___y_216_);
lean_dec_ref(v___y_215_);
lean_dec(v___y_214_);
lean_dec_ref(v___y_213_);
return v_res_218_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__3___redArg(lean_object* v_msg_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_){
_start:
{
lean_object* v_ref_225_; lean_object* v___y_226_; uint8_t v___y_227_; lean_object* v___x_228_; uint8_t v_tag_229_; 
v_ref_225_ = lean_ctor_get(v___y_222_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__3_spec__5(v_msg_219_, v___y_220_, v___y_221_, v___y_222_, v___y_223_);
v___y_226_ = _res.v0;
v___y_227_ = _res.v1;
}
lean_inc(v_ref_225_);
v___x_228_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_228_, 0, v_ref_225_);
lean_ctor_set(v___x_228_, 1, v___y_226_);
v_tag_229_ = 1;
struct lean_results_1 _res = {v___x_228_, v_tag_229_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__3___redArg___boxed(lean_object* v_msg_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_, lean_object* v___y_234_, lean_object* v___y_235_){
_start:
{
lean_object* v_res_236_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__3___redArg(v_msg_230_, v___y_231_, v___y_232_, v___y_233_, v___y_234_);
v_res_236_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_236_, 0, _res.v0);
}
lean_dec(v___y_234_);
lean_dec_ref(v___y_233_);
lean_dec(v___y_232_);
lean_dec_ref(v___y_231_);
return v_res_236_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__0___redArg(lean_object* v_a_237_, lean_object* v_x_238_){
_start:
{
if (!lean_is_scalar(v_x_238_))
{
lean_object* v_key_240_; lean_object* v_tail_241_; lean_object* v_type_242_; lean_object* v_type_243_; uint8_t v___x_244_; 
v_key_240_ = lean_ctor_get(v_x_238_, 0);
v_tail_241_ = lean_ctor_get(v_x_238_, 2);
v_type_242_ = lean_ctor_get(v_key_240_, 1);
v_type_243_ = lean_ctor_get(v_a_237_, 1);
v___x_244_ = lean_expr_eqv(v_type_242_, v_type_243_);
if (v___x_244_ == 0)
{
v_x_238_ = v_tail_241_;
goto _start;
}
else
{
return v___x_244_;
}
}
else
{
uint8_t v___x_239_; 
v___x_239_ = 0;
return v___x_239_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__0___redArg___boxed(lean_object* v_a_246_, lean_object* v_x_247_){
_start:
{
uint8_t v_res_248_; lean_object* v_r_249_; 
v_res_248_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__0___redArg(v_a_246_, v_x_247_);
lean_dec(v_x_247_);
lean_dec_ref(v_a_246_);
v_r_249_ = lean_box(v_res_248_);
return v_r_249_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__1_spec__3_spec__8___redArg(lean_object* v_x_250_, lean_object* v_x_251_){
_start:
{
if (!lean_is_scalar(v_x_251_))
{
lean_object* v_key_252_; lean_object* v_value_253_; lean_object* v_tail_254_; lean_object* v___x_256_; uint8_t v_isShared_257_; uint8_t v_isSharedCheck_278_; 
v_key_252_ = lean_ctor_get(v_x_251_, 0);
v_value_253_ = lean_ctor_get(v_x_251_, 1);
v_tail_254_ = lean_ctor_get(v_x_251_, 2);
v_isSharedCheck_278_ = !lean_is_exclusive(v_x_251_);
if (v_isSharedCheck_278_ == 0)
{
v___x_256_ = v_x_251_;
v_isShared_257_ = v_isSharedCheck_278_;
goto v_resetjp_255_;
}
else
{
lean_inc(v_tail_254_);
lean_inc(v_value_253_);
lean_inc(v_key_252_);
lean_dec(v_x_251_);
v___x_256_ = lean_box(0);
v_isShared_257_ = v_isSharedCheck_278_;
goto v_resetjp_255_;
}
v_resetjp_255_:
{
lean_object* v_type_258_; lean_object* v___x_259_; uint64_t v___x_260_; uint64_t v___x_261_; uint64_t v___x_262_; uint64_t v_fold_263_; uint64_t v___x_264_; uint64_t v___x_265_; uint64_t v___x_266_; size_t v___x_267_; size_t v___x_268_; size_t v___x_269_; size_t v___x_270_; size_t v___x_271_; lean_object* v___x_272_; lean_object* v___x_274_; 
v_type_258_ = lean_ctor_get(v_key_252_, 1);
v___x_259_ = lean_array_get_size(v_x_250_);
v___x_260_ = l_Lean_Expr_hash(v_type_258_);
v___x_261_ = 32ULL;
v___x_262_ = lean_uint64_shift_right(v___x_260_, v___x_261_);
v_fold_263_ = lean_uint64_xor(v___x_260_, v___x_262_);
v___x_264_ = 16ULL;
v___x_265_ = lean_uint64_shift_right(v_fold_263_, v___x_264_);
v___x_266_ = lean_uint64_xor(v_fold_263_, v___x_265_);
v___x_267_ = lean_uint64_to_usize(v___x_266_);
v___x_268_ = lean_usize_of_nat(v___x_259_);
v___x_269_ = ((size_t)1ULL);
v___x_270_ = lean_usize_sub(v___x_268_, v___x_269_);
v___x_271_ = lean_usize_land(v___x_267_, v___x_270_);
v___x_272_ = lean_array_uget_borrowed(v_x_250_, v___x_271_);
lean_inc(v___x_272_);
if (v_isShared_257_ == 0)
{
lean_ctor_set(v___x_256_, 2, v___x_272_);
v___x_274_ = v___x_256_;
goto v_reusejp_273_;
}
else
{
lean_object* v_reuseFailAlloc_277_; 
v_reuseFailAlloc_277_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_277_, 0, v_key_252_);
lean_ctor_set(v_reuseFailAlloc_277_, 1, v_value_253_);
lean_ctor_set(v_reuseFailAlloc_277_, 2, v___x_272_);
v___x_274_ = v_reuseFailAlloc_277_;
goto v_reusejp_273_;
}
v_reusejp_273_:
{
lean_object* v___x_275_; 
v___x_275_ = lean_array_uset(v_x_250_, v___x_271_, v___x_274_);
v_x_250_ = v___x_275_;
v_x_251_ = v_tail_254_;
goto _start;
}
}
}
else
{
return v_x_250_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__1_spec__3___redArg(lean_object* v_i_279_, lean_object* v_source_280_, lean_object* v_target_281_){
_start:
{
lean_object* v___x_282_; uint8_t v___x_283_; 
v___x_282_ = lean_array_get_size(v_source_280_);
v___x_283_ = lean_nat_dec_lt(v_i_279_, v___x_282_);
if (v___x_283_ == 0)
{
lean_dec_ref(v_source_280_);
lean_dec(v_i_279_);
return v_target_281_;
}
else
{
lean_object* v_xs_284_; lean_object* v_es_285_; lean_object* v___x_286_; lean_object* v_source_287_; lean_object* v_target_288_; lean_object* v___x_289_; lean_object* v___x_290_; 
v_xs_284_ = lean_ensure_exclusive_array(v_source_280_);
v_es_285_ = lean_array_fget_borrowed(v_xs_284_, v_i_279_);
v___x_286_ = lean_box(0);
v_source_287_ = lean_array_fset_exclusive_no_dec(v_xs_284_, v_i_279_, v___x_286_);
v_target_288_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__1_spec__3_spec__8___redArg(v_target_281_, v_es_285_);
v___x_289_ = lean_unsigned_to_nat(1u);
v___x_290_ = lean_nat_add(v_i_279_, v___x_289_);
lean_dec(v_i_279_);
v_i_279_ = v___x_290_;
v_source_280_ = v_source_287_;
v_target_281_ = v_target_288_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__1___redArg(lean_object* v_data_292_){
_start:
{
lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v_nbuckets_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; 
v___x_293_ = lean_array_get_size(v_data_292_);
v___x_294_ = lean_unsigned_to_nat(2u);
v_nbuckets_295_ = lean_nat_mul(v___x_293_, v___x_294_);
v___x_296_ = lean_unsigned_to_nat(0u);
v___x_297_ = lean_box(0);
v___x_298_ = lean_mk_array(v_nbuckets_295_, v___x_297_);
v___x_299_ = lean_array_propagate_mark(v_data_292_, v___x_298_);
v___x_300_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__1_spec__3___redArg(v___x_296_, v_data_292_, v___x_299_);
return v___x_300_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0___redArg(lean_object* v_m_301_, lean_object* v_a_302_, lean_object* v_b_303_){
_start:
{
lean_object* v_size_304_; lean_object* v_buckets_305_; lean_object* v_type_306_; lean_object* v___x_307_; uint64_t v___x_308_; uint64_t v___x_309_; uint64_t v___x_310_; uint64_t v_fold_311_; uint64_t v___x_312_; uint64_t v___x_313_; uint64_t v___x_314_; size_t v___x_315_; size_t v___x_316_; size_t v___x_317_; size_t v___x_318_; size_t v___x_319_; lean_object* v_bkt_320_; uint8_t v___x_321_; 
v_size_304_ = lean_ctor_get(v_m_301_, 0);
v_buckets_305_ = lean_ctor_get(v_m_301_, 1);
v_type_306_ = lean_ctor_get(v_a_302_, 1);
v___x_307_ = lean_array_get_size(v_buckets_305_);
v___x_308_ = l_Lean_Expr_hash(v_type_306_);
v___x_309_ = 32ULL;
v___x_310_ = lean_uint64_shift_right(v___x_308_, v___x_309_);
v_fold_311_ = lean_uint64_xor(v___x_308_, v___x_310_);
v___x_312_ = 16ULL;
v___x_313_ = lean_uint64_shift_right(v_fold_311_, v___x_312_);
v___x_314_ = lean_uint64_xor(v_fold_311_, v___x_313_);
v___x_315_ = lean_uint64_to_usize(v___x_314_);
v___x_316_ = lean_usize_of_nat(v___x_307_);
v___x_317_ = ((size_t)1ULL);
v___x_318_ = lean_usize_sub(v___x_316_, v___x_317_);
v___x_319_ = lean_usize_land(v___x_315_, v___x_318_);
v_bkt_320_ = lean_array_uget_borrowed(v_buckets_305_, v___x_319_);
v___x_321_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__0___redArg(v_a_302_, v_bkt_320_);
if (v___x_321_ == 0)
{
lean_object* v___x_323_; uint8_t v_isShared_324_; uint8_t v_isSharedCheck_342_; 
lean_inc_ref(v_buckets_305_);
lean_inc(v_size_304_);
v_isSharedCheck_342_ = !lean_is_exclusive(v_m_301_);
if (v_isSharedCheck_342_ == 0)
{
lean_object* v_unused_343_; lean_object* v_unused_344_; 
v_unused_343_ = lean_ctor_get(v_m_301_, 1);
lean_dec(v_unused_343_);
v_unused_344_ = lean_ctor_get(v_m_301_, 0);
lean_dec(v_unused_344_);
v___x_323_ = v_m_301_;
v_isShared_324_ = v_isSharedCheck_342_;
goto v_resetjp_322_;
}
else
{
lean_dec(v_m_301_);
v___x_323_ = lean_box(0);
v_isShared_324_ = v_isSharedCheck_342_;
goto v_resetjp_322_;
}
v_resetjp_322_:
{
lean_object* v___x_325_; lean_object* v_size_x27_326_; lean_object* v___x_327_; lean_object* v_buckets_x27_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; uint8_t v___x_334_; 
v___x_325_ = lean_unsigned_to_nat(1u);
v_size_x27_326_ = lean_nat_add(v_size_304_, v___x_325_);
lean_dec(v_size_304_);
lean_inc(v_bkt_320_);
v___x_327_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_327_, 0, v_a_302_);
lean_ctor_set(v___x_327_, 1, v_b_303_);
lean_ctor_set(v___x_327_, 2, v_bkt_320_);
v_buckets_x27_328_ = lean_array_uset(v_buckets_305_, v___x_319_, v___x_327_);
v___x_329_ = lean_unsigned_to_nat(4u);
v___x_330_ = lean_nat_mul(v_size_x27_326_, v___x_329_);
v___x_331_ = lean_unsigned_to_nat(3u);
v___x_332_ = lean_nat_div(v___x_330_, v___x_331_);
lean_dec(v___x_330_);
v___x_333_ = lean_array_get_size(v_buckets_x27_328_);
v___x_334_ = lean_nat_dec_le(v___x_332_, v___x_333_);
lean_dec(v___x_332_);
if (v___x_334_ == 0)
{
lean_object* v_val_335_; lean_object* v___x_337_; 
v_val_335_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__1___redArg(v_buckets_x27_328_);
if (v_isShared_324_ == 0)
{
lean_ctor_set(v___x_323_, 1, v_val_335_);
lean_ctor_set(v___x_323_, 0, v_size_x27_326_);
v___x_337_ = v___x_323_;
goto v_reusejp_336_;
}
else
{
lean_object* v_reuseFailAlloc_338_; 
v_reuseFailAlloc_338_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_338_, 0, v_size_x27_326_);
lean_ctor_set(v_reuseFailAlloc_338_, 1, v_val_335_);
v___x_337_ = v_reuseFailAlloc_338_;
goto v_reusejp_336_;
}
v_reusejp_336_:
{
return v___x_337_;
}
}
else
{
lean_object* v___x_340_; 
if (v_isShared_324_ == 0)
{
lean_ctor_set(v___x_323_, 1, v_buckets_x27_328_);
lean_ctor_set(v___x_323_, 0, v_size_x27_326_);
v___x_340_ = v___x_323_;
goto v_reusejp_339_;
}
else
{
lean_object* v_reuseFailAlloc_341_; 
v_reuseFailAlloc_341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_341_, 0, v_size_x27_326_);
lean_ctor_set(v_reuseFailAlloc_341_, 1, v_buckets_x27_328_);
v___x_340_ = v_reuseFailAlloc_341_;
goto v_reusejp_339_;
}
v_reusejp_339_:
{
return v___x_340_;
}
}
}
}
else
{
lean_dec(v_b_303_);
lean_dec_ref(v_a_302_);
return v_m_301_;
}
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__2(void){
_start:
{
lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; 
v___x_348_ = lean_box(0);
v___x_349_ = lean_unsigned_to_nat(16u);
v___x_350_ = lean_mk_array(v___x_349_, v___x_348_);
return v___x_350_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__3(void){
_start:
{
lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; 
v___x_351_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__2);
v___x_352_ = lean_unsigned_to_nat(0u);
v___x_353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_353_, 0, v___x_352_);
lean_ctor_set(v___x_353_, 1, v___x_351_);
return v___x_353_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__4(void){
_start:
{
lean_object* v___x_354_; lean_object* v_sats_355_; lean_object* v___x_356_; 
v___x_354_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__3);
v_sats_355_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__0));
v___x_356_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_356_, 0, v_sats_355_);
lean_ctor_set(v___x_356_, 1, v___x_354_);
lean_ctor_set(v___x_356_, 2, v___x_354_);
lean_ctor_set(v___x_356_, 3, v___x_354_);
return v___x_356_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1(lean_object* v_as_357_, size_t v_sz_358_, size_t v_i_359_, lean_object* v_b_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_){
_start:
{
lean_object* v_a_374_; uint8_t v___x_379_; 
v___x_379_ = lean_usize_dec_lt(v_i_359_, v_sz_358_);
if (v___x_379_ == 0)
{
uint8_t v_tag_380_; 
v_tag_380_ = 0;
struct lean_results_1 _res = {v_b_360_, v_tag_380_};
return _res;
}
else
{
lean_object* v_fst_381_; lean_object* v_snd_382_; lean_object* v_a_383_; lean_object* v___x_384_; lean_object* v___y_385_; uint8_t v___y_386_; 
v_fst_381_ = lean_ctor_get(v_b_360_, 0);
lean_inc(v_fst_381_);
v_snd_382_ = lean_ctor_get(v_b_360_, 1);
lean_inc(v_snd_382_);
lean_dec_ref(v_b_360_);
v_a_383_ = lean_array_uget_borrowed(v_as_357_, v_i_359_);
v___x_384_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__1));
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_384_, v___y_370_, v___y_371_);
v___y_385_ = _res.v0;
v___y_386_ = _res.v1;
}
if (v___y_386_ == 0)
{
lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___y_389_; uint8_t v___y_390_; 
lean_dec(v___y_385_);
lean_inc(v_a_383_);
v___x_387_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_SatAtBVLogical_of___boxed), 14, 1);
lean_closure_set(v___x_387_, 0, v_a_383_);
v___x_388_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__4, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__4);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_LemmaM_run___redArg(v___x_387_, v___x_388_, v___y_361_, v___y_362_, v___y_363_, v___y_364_, v___y_365_, v___y_366_, v___y_367_, v___y_368_, v___y_369_, v___y_370_, v___y_371_);
v___y_389_ = _res.v0;
v___y_390_ = _res.v1;
}
if (v___y_390_ == 0)
{
lean_object* v_fst_391_; 
v_fst_391_ = lean_ctor_get(v___y_389_, 0);
if (lean_obj_tag(v_fst_391_) == 1)
{
lean_object* v_snd_392_; lean_object* v___x_394_; uint8_t v_isShared_395_; uint8_t v_isSharedCheck_402_; 
lean_inc_ref(v_fst_391_);
v_snd_392_ = lean_ctor_get(v___y_389_, 1);
v_isSharedCheck_402_ = !lean_is_exclusive(v___y_389_);
if (v_isSharedCheck_402_ == 0)
{
lean_object* v_unused_403_; 
v_unused_403_ = lean_ctor_get(v___y_389_, 0);
lean_dec(v_unused_403_);
v___x_394_ = v___y_389_;
v_isShared_395_ = v_isSharedCheck_402_;
goto v_resetjp_393_;
}
else
{
lean_inc(v_snd_392_);
lean_dec(v___y_389_);
v___x_394_ = lean_box(0);
v_isShared_395_ = v_isSharedCheck_402_;
goto v_resetjp_393_;
}
v_resetjp_393_:
{
lean_object* v_val_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_400_; 
v_val_396_ = lean_ctor_get(v_fst_391_, 0);
lean_inc(v_val_396_);
lean_dec_ref_known(v_fst_391_, 1);
v___x_397_ = l_Array_append___redArg(v_fst_381_, v_snd_392_);
lean_dec(v_snd_392_);
v___x_398_ = lean_array_push(v___x_397_, v_val_396_);
if (v_isShared_395_ == 0)
{
lean_ctor_set(v___x_394_, 1, v_snd_382_);
lean_ctor_set(v___x_394_, 0, v___x_398_);
v___x_400_ = v___x_394_;
goto v_reusejp_399_;
}
else
{
lean_object* v_reuseFailAlloc_401_; 
v_reuseFailAlloc_401_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_401_, 0, v___x_398_);
lean_ctor_set(v_reuseFailAlloc_401_, 1, v_snd_382_);
v___x_400_ = v_reuseFailAlloc_401_;
goto v_reusejp_399_;
}
v_reusejp_399_:
{
v_a_374_ = v___x_400_;
goto v___jp_373_;
}
}
}
else
{
lean_object* v___x_405_; uint8_t v_isShared_406_; uint8_t v_isSharedCheck_412_; 
v_isSharedCheck_412_ = !lean_is_exclusive(v___y_389_);
if (v_isSharedCheck_412_ == 0)
{
lean_object* v_unused_413_; lean_object* v_unused_414_; 
v_unused_413_ = lean_ctor_get(v___y_389_, 1);
lean_dec(v_unused_413_);
v_unused_414_ = lean_ctor_get(v___y_389_, 0);
lean_dec(v_unused_414_);
v___x_405_ = v___y_389_;
v_isShared_406_ = v_isSharedCheck_412_;
goto v_resetjp_404_;
}
else
{
lean_dec(v___y_389_);
v___x_405_ = lean_box(0);
v_isShared_406_ = v_isSharedCheck_412_;
goto v_resetjp_404_;
}
v_resetjp_404_:
{
lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_410_; 
v___x_407_ = lean_box(0);
lean_inc(v_a_383_);
v___x_408_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0___redArg(v_snd_382_, v_a_383_, v___x_407_);
if (v_isShared_406_ == 0)
{
lean_ctor_set(v___x_405_, 1, v___x_408_);
lean_ctor_set(v___x_405_, 0, v_fst_381_);
v___x_410_ = v___x_405_;
goto v_reusejp_409_;
}
else
{
lean_object* v_reuseFailAlloc_411_; 
v_reuseFailAlloc_411_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_411_, 0, v_fst_381_);
lean_ctor_set(v_reuseFailAlloc_411_, 1, v___x_408_);
v___x_410_ = v_reuseFailAlloc_411_;
goto v_reusejp_409_;
}
v_reusejp_409_:
{
v_a_374_ = v___x_410_;
goto v___jp_373_;
}
}
}
}
else
{
uint8_t v_tag_415_; 
lean_dec(v_snd_382_);
lean_dec(v_fst_381_);
v_tag_415_ = 1;
struct lean_results_1 _res = {v___y_389_, v_tag_415_};
return _res;
}
}
else
{
uint8_t v_tag_416_; 
lean_dec(v_snd_382_);
lean_dec(v_fst_381_);
v_tag_416_ = 1;
struct lean_results_1 _res = {v___y_385_, v_tag_416_};
return _res;
}
}
v___jp_373_:
{
size_t v___x_375_; size_t v___x_376_; 
v___x_375_ = ((size_t)1ULL);
v___x_376_ = lean_usize_add(v_i_359_, v___x_375_);
v_i_359_ = v___x_376_;
v_b_360_ = v_a_374_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___boxed(lean_object* v_as_417_, lean_object* v_sz_418_, lean_object* v_i_419_, lean_object* v_b_420_, lean_object* v___y_421_, lean_object* v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_, lean_object* v___y_425_, lean_object* v___y_426_, lean_object* v___y_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_, lean_object* v___y_432_){
_start:
{
size_t v_sz_boxed_433_; size_t v_i_boxed_434_; lean_object* v_res_435_; 
v_sz_boxed_433_ = lean_unbox_usize(v_sz_418_);
lean_dec(v_sz_418_);
v_i_boxed_434_ = lean_unbox_usize(v_i_419_);
lean_dec(v_i_419_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1(v_as_417_, v_sz_boxed_433_, v_i_boxed_434_, v_b_420_, v___y_421_, v___y_422_, v___y_423_, v___y_424_, v___y_425_, v___y_426_, v___y_427_, v___y_428_, v___y_429_, v___y_430_, v___y_431_);
v_res_435_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_435_, 0, _res.v0);
}
lean_dec(v___y_431_);
lean_dec_ref(v___y_430_);
lean_dec(v___y_429_);
lean_dec_ref(v___y_428_);
lean_dec(v___y_427_);
lean_dec_ref(v___y_426_);
lean_dec(v___y_425_);
lean_dec_ref(v___y_424_);
lean_dec(v___y_423_);
lean_dec(v___y_422_);
lean_dec_ref(v___y_421_);
lean_dec_ref(v_as_417_);
return v_res_435_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__2___redArg(lean_object* v_a_436_, lean_object* v_b_437_, lean_object* v___y_438_, lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_){
_start:
{
lean_object* v_array_445_; lean_object* v_start_446_; lean_object* v_stop_447_; lean_object* v___x_449_; uint8_t v_isShared_450_; uint8_t v_isSharedCheck_463_; 
v_array_445_ = lean_ctor_get(v_a_436_, 0);
v_start_446_ = lean_ctor_get(v_a_436_, 1);
v_stop_447_ = lean_ctor_get(v_a_436_, 2);
v_isSharedCheck_463_ = !lean_is_exclusive(v_a_436_);
if (v_isSharedCheck_463_ == 0)
{
v___x_449_ = v_a_436_;
v_isShared_450_ = v_isSharedCheck_463_;
goto v_resetjp_448_;
}
else
{
lean_inc(v_stop_447_);
lean_inc(v_start_446_);
lean_inc(v_array_445_);
lean_dec(v_a_436_);
v___x_449_ = lean_box(0);
v_isShared_450_ = v_isSharedCheck_463_;
goto v_resetjp_448_;
}
v_resetjp_448_:
{
uint8_t v___x_451_; 
v___x_451_ = lean_nat_dec_lt(v_start_446_, v_stop_447_);
if (v___x_451_ == 0)
{
uint8_t v_tag_452_; 
lean_del_object(v___x_449_);
lean_dec(v_stop_447_);
lean_dec(v_start_446_);
lean_dec_ref(v_array_445_);
v_tag_452_ = 0;
struct lean_results_1 _res = {v_b_437_, v_tag_452_};
return _res;
}
else
{
lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_456_; 
v___x_453_ = lean_unsigned_to_nat(1u);
v___x_454_ = lean_nat_add(v_start_446_, v___x_453_);
lean_inc_ref(v_array_445_);
if (v_isShared_450_ == 0)
{
lean_ctor_set(v___x_449_, 1, v___x_454_);
v___x_456_ = v___x_449_;
goto v_reusejp_455_;
}
else
{
lean_object* v_reuseFailAlloc_462_; 
v_reuseFailAlloc_462_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_462_, 0, v_array_445_);
lean_ctor_set(v_reuseFailAlloc_462_, 1, v___x_454_);
lean_ctor_set(v_reuseFailAlloc_462_, 2, v_stop_447_);
v___x_456_ = v_reuseFailAlloc_462_;
goto v_reusejp_455_;
}
v_reusejp_455_:
{
lean_object* v___x_457_; lean_object* v___y_458_; uint8_t v___y_459_; 
v___x_457_ = lean_array_fget(v_array_445_, v_start_446_);
lean_dec(v_start_446_);
lean_dec_ref(v_array_445_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_SatAtBVLogical_and___redArg(v_b_437_, v___x_457_, v___y_438_, v___y_439_, v___y_440_, v___y_441_, v___y_442_, v___y_443_);
v___y_458_ = _res.v0;
v___y_459_ = _res.v1;
}
if (v___y_459_ == 0)
{
v_a_436_ = v___x_456_;
v_b_437_ = v___y_458_;
goto _start;
}
else
{
lean_dec_ref(v___x_456_);
struct lean_results_1 _res = {v___y_458_, v___y_459_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__2___redArg___boxed(lean_object* v_a_464_, lean_object* v_b_465_, lean_object* v___y_466_, lean_object* v___y_467_, lean_object* v___y_468_, lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_){
_start:
{
lean_object* v_res_473_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__2___redArg(v_a_464_, v_b_465_, v___y_466_, v___y_467_, v___y_468_, v___y_469_, v___y_470_, v___y_471_);
v_res_473_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_473_, 0, _res.v0);
}
lean_dec(v___y_471_);
lean_dec_ref(v___y_470_);
lean_dec(v___y_469_);
lean_dec_ref(v___y_468_);
lean_dec(v___y_467_);
lean_dec_ref(v___y_466_);
return v_res_473_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_reflectBV___lam__0(lean_object* v_sats_479_, lean_object* v_unusedHypotheses_480_, lean_object* v___x_481_, lean_object* v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_, lean_object* v___y_491_, lean_object* v___y_492_){
_start:
{
lean_object* v_hypotheses_494_; lean_object* v___x_495_; size_t v_sz_496_; size_t v___x_497_; lean_object* v___y_498_; uint8_t v___y_499_; 
v_hypotheses_494_ = lean_ctor_get(v___y_482_, 0);
v___x_495_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_495_, 0, v_sats_479_);
lean_ctor_set(v___x_495_, 1, v_unusedHypotheses_480_);
v_sz_496_ = lean_array_size(v_hypotheses_494_);
v___x_497_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1(v_hypotheses_494_, v_sz_496_, v___x_497_, v___x_495_, v___y_482_, v___y_483_, v___y_484_, v___y_485_, v___y_486_, v___y_487_, v___y_488_, v___y_489_, v___y_490_, v___y_491_, v___y_492_);
v___y_498_ = _res.v0;
v___y_499_ = _res.v1;
}
if (v___y_499_ == 0)
{
lean_object* v_fst_500_; lean_object* v_snd_501_; lean_object* v___x_503_; uint8_t v_isShared_504_; uint8_t v_isSharedCheck_531_; 
v_fst_500_ = lean_ctor_get(v___y_498_, 0);
v_snd_501_ = lean_ctor_get(v___y_498_, 1);
v_isSharedCheck_531_ = !lean_is_exclusive(v___y_498_);
if (v_isSharedCheck_531_ == 0)
{
v___x_503_ = v___y_498_;
v_isShared_504_ = v_isSharedCheck_531_;
goto v_resetjp_502_;
}
else
{
lean_inc(v_snd_501_);
lean_inc(v_fst_500_);
lean_dec(v___y_498_);
v___x_503_ = lean_box(0);
v_isShared_504_ = v_isSharedCheck_531_;
goto v_resetjp_502_;
}
v_resetjp_502_:
{
lean_object* v___x_505_; uint8_t v___x_506_; 
v___x_505_ = lean_array_get_size(v_fst_500_);
v___x_506_ = lean_nat_dec_eq(v___x_505_, v___x_481_);
if (v___x_506_ == 0)
{
lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___y_510_; uint8_t v___y_511_; 
v___x_507_ = lean_array_fget(v_fst_500_, v___x_481_);
v___x_508_ = lean_unsigned_to_nat(1u);
v___x_509_ = l_Array_toSubarray___redArg(v_fst_500_, v___x_508_, v___x_505_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__2___redArg(v___x_509_, v___x_507_, v___y_487_, v___y_488_, v___y_489_, v___y_490_, v___y_491_, v___y_492_);
v___y_510_ = _res.v0;
v___y_511_ = _res.v1;
}
if (v___y_511_ == 0)
{
lean_object* v_bvExpr_512_; lean_object* v_satAtAtoms_513_; lean_object* v_expr_514_; lean_object* v___x_516_; uint8_t v_isShared_517_; uint8_t v_isSharedCheck_526_; 
v_bvExpr_512_ = lean_ctor_get(v___y_510_, 0);
v_satAtAtoms_513_ = lean_ctor_get(v___y_510_, 1);
v_expr_514_ = lean_ctor_get(v___y_510_, 2);
v_isSharedCheck_526_ = !lean_is_exclusive(v___y_510_);
if (v_isSharedCheck_526_ == 0)
{
v___x_516_ = v___y_510_;
v_isShared_517_ = v_isSharedCheck_526_;
goto v_resetjp_515_;
}
else
{
lean_inc(v_expr_514_);
lean_inc(v_satAtAtoms_513_);
lean_inc(v_bvExpr_512_);
lean_dec(v___y_510_);
v___x_516_ = lean_box(0);
v_isShared_517_ = v_isSharedCheck_526_;
goto v_resetjp_515_;
}
v_resetjp_515_:
{
lean_object* v___x_518_; lean_object* v___x_520_; 
v___x_518_ = lean_sharecommon_quick(v_bvExpr_512_);
lean_dec_ref(v_bvExpr_512_);
if (v_isShared_517_ == 0)
{
lean_ctor_set(v___x_516_, 0, v___x_518_);
v___x_520_ = v___x_516_;
goto v_reusejp_519_;
}
else
{
lean_object* v_reuseFailAlloc_525_; 
v_reuseFailAlloc_525_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_525_, 0, v___x_518_);
lean_ctor_set(v_reuseFailAlloc_525_, 1, v_satAtAtoms_513_);
lean_ctor_set(v_reuseFailAlloc_525_, 2, v_expr_514_);
v___x_520_ = v_reuseFailAlloc_525_;
goto v_reusejp_519_;
}
v_reusejp_519_:
{
lean_object* v___x_522_; 
if (v_isShared_504_ == 0)
{
lean_ctor_set(v___x_503_, 0, v___x_520_);
v___x_522_ = v___x_503_;
goto v_reusejp_521_;
}
else
{
lean_object* v_reuseFailAlloc_524_; 
v_reuseFailAlloc_524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_524_, 0, v___x_520_);
lean_ctor_set(v_reuseFailAlloc_524_, 1, v_snd_501_);
v___x_522_ = v_reuseFailAlloc_524_;
goto v_reusejp_521_;
}
v_reusejp_521_:
{
uint8_t v_tag_523_; 
v_tag_523_ = 0;
struct lean_results_1 _res = {v___x_522_, v_tag_523_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_527_; 
lean_del_object(v___x_503_);
lean_dec(v_snd_501_);
v_tag_527_ = 1;
struct lean_results_1 _res = {v___y_510_, v_tag_527_};
return _res;
}
}
else
{
lean_object* v___x_528_; 
lean_del_object(v___x_503_);
lean_dec(v_snd_501_);
lean_dec(v_fst_500_);
v___x_528_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_reflectBV___lam__0___closed__2));
return l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__3___redArg(v___x_528_, v___y_489_, v___y_490_, v___y_491_, v___y_492_);
}
}
}
else
{
uint8_t v_tag_532_; 
v_tag_532_ = 1;
struct lean_results_1 _res = {v___y_498_, v_tag_532_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_reflectBV___lam__0___boxed(lean_object* v_sats_533_, lean_object* v_unusedHypotheses_534_, lean_object* v___x_535_, lean_object* v___y_536_, lean_object* v___y_537_, lean_object* v___y_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_, lean_object* v___y_546_, lean_object* v___y_547_){
_start:
{
lean_object* v_res_548_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_reflectBV___lam__0(v_sats_533_, v_unusedHypotheses_534_, v___x_535_, v___y_536_, v___y_537_, v___y_538_, v___y_539_, v___y_540_, v___y_541_, v___y_542_, v___y_543_, v___y_544_, v___y_545_, v___y_546_);
v_res_548_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_548_, 0, _res.v0);
}
lean_dec(v___y_546_);
lean_dec_ref(v___y_545_);
lean_dec(v___y_544_);
lean_dec_ref(v___y_543_);
lean_dec(v___y_542_);
lean_dec_ref(v___y_541_);
lean_dec(v___y_540_);
lean_dec_ref(v___y_539_);
lean_dec(v___y_538_);
lean_dec(v___y_537_);
lean_dec_ref(v___y_536_);
lean_dec(v___x_535_);
return v_res_548_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_reflectBV___closed__0(void){
_start:
{
lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; 
v___x_549_ = lean_box(0);
v___x_550_ = lean_unsigned_to_nat(16u);
v___x_551_ = lean_mk_array(v___x_550_, v___x_549_);
return v___x_551_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_reflectBV___closed__1(void){
_start:
{
lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v_unusedHypotheses_554_; 
v___x_552_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_reflectBV___closed__0, &l_Lean_Meta_Tactic_BVDecide_reflectBV___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_reflectBV___closed__0);
v___x_553_ = lean_unsigned_to_nat(0u);
v_unusedHypotheses_554_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_unusedHypotheses_554_, 0, v___x_553_);
lean_ctor_set(v_unusedHypotheses_554_, 1, v___x_552_);
return v_unusedHypotheses_554_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_reflectBV___closed__2(void){
_start:
{
lean_object* v___x_555_; lean_object* v_unusedHypotheses_556_; lean_object* v_sats_557_; lean_object* v___f_558_; 
v___x_555_ = lean_unsigned_to_nat(0u);
v_unusedHypotheses_556_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_reflectBV___closed__1, &l_Lean_Meta_Tactic_BVDecide_reflectBV___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_reflectBV___closed__1);
v_sats_557_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__0));
v___f_558_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_reflectBV___lam__0___boxed), 15, 3);
lean_closure_set(v___f_558_, 0, v_sats_557_);
lean_closure_set(v___f_558_, 1, v_unusedHypotheses_556_);
lean_closure_set(v___f_558_, 2, v___x_555_);
return v___f_558_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_reflectBV(lean_object* v_g_559_, lean_object* v_a_560_, lean_object* v_a_561_, lean_object* v_a_562_, lean_object* v_a_563_, lean_object* v_a_564_, lean_object* v_a_565_, lean_object* v_a_566_, lean_object* v_a_567_, lean_object* v_a_568_, lean_object* v_a_569_, lean_object* v_a_570_){
_start:
{
lean_object* v___f_572_; 
v___f_572_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_reflectBV___closed__2, &l_Lean_Meta_Tactic_BVDecide_reflectBV___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_reflectBV___closed__2);
return l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__4___redArg(v_g_559_, v___f_572_, v_a_560_, v_a_561_, v_a_562_, v_a_563_, v_a_564_, v_a_565_, v_a_566_, v_a_567_, v_a_568_, v_a_569_, v_a_570_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_reflectBV___boxed(lean_object* v_g_575_, lean_object* v_a_576_, lean_object* v_a_577_, lean_object* v_a_578_, lean_object* v_a_579_, lean_object* v_a_580_, lean_object* v_a_581_, lean_object* v_a_582_, lean_object* v_a_583_, lean_object* v_a_584_, lean_object* v_a_585_, lean_object* v_a_586_, lean_object* v_a_587_){
_start:
{
lean_object* v_res_588_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_reflectBV(v_g_575_, v_a_576_, v_a_577_, v_a_578_, v_a_579_, v_a_580_, v_a_581_, v_a_582_, v_a_583_, v_a_584_, v_a_585_, v_a_586_);
v_res_588_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_588_, 0, _res.v0);
}
lean_dec(v_a_586_);
lean_dec_ref(v_a_585_);
lean_dec(v_a_584_);
lean_dec_ref(v_a_583_);
lean_dec(v_a_582_);
lean_dec_ref(v_a_581_);
lean_dec(v_a_580_);
lean_dec_ref(v_a_579_);
lean_dec(v_a_578_);
lean_dec(v_a_577_);
lean_dec_ref(v_a_576_);
return v_res_588_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0(lean_object* v_00_u03b2_589_, lean_object* v_m_590_, lean_object* v_a_591_, lean_object* v_b_592_){
_start:
{
lean_object* v___x_593_; 
v___x_593_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0___redArg(v_m_590_, v_a_591_, v_b_592_);
return v___x_593_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__2(lean_object* v_inst_594_, lean_object* v_R_595_, lean_object* v_a_596_, lean_object* v_b_597_, lean_object* v_c_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_, lean_object* v___y_609_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__2___redArg(v_a_596_, v_b_597_, v___y_604_, v___y_605_, v___y_606_, v___y_607_, v___y_608_, v___y_609_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__2___boxed(lean_object** _args){
lean_object* v_inst_613_ = _args[0];
lean_object* v_R_614_ = _args[1];
lean_object* v_a_615_ = _args[2];
lean_object* v_b_616_ = _args[3];
lean_object* v_c_617_ = _args[4];
lean_object* v___y_618_ = _args[5];
lean_object* v___y_619_ = _args[6];
lean_object* v___y_620_ = _args[7];
lean_object* v___y_621_ = _args[8];
lean_object* v___y_622_ = _args[9];
lean_object* v___y_623_ = _args[10];
lean_object* v___y_624_ = _args[11];
lean_object* v___y_625_ = _args[12];
lean_object* v___y_626_ = _args[13];
lean_object* v___y_627_ = _args[14];
lean_object* v___y_628_ = _args[15];
lean_object* v___y_629_ = _args[16];
_start:
{
lean_object* v_res_630_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__2(v_inst_613_, v_R_614_, v_a_615_, v_b_616_, v_c_617_, v___y_618_, v___y_619_, v___y_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_, v___y_625_, v___y_626_, v___y_627_, v___y_628_);
v_res_630_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_630_, 0, _res.v0);
}
lean_dec(v___y_628_);
lean_dec_ref(v___y_627_);
lean_dec(v___y_626_);
lean_dec_ref(v___y_625_);
lean_dec(v___y_624_);
lean_dec_ref(v___y_623_);
lean_dec(v___y_622_);
lean_dec_ref(v___y_621_);
lean_dec(v___y_620_);
lean_dec(v___y_619_);
lean_dec_ref(v___y_618_);
return v_res_630_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__3(lean_object* v_00_u03b1_631_, lean_object* v_msg_632_, lean_object* v___y_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_, lean_object* v___y_638_, lean_object* v___y_639_, lean_object* v___y_640_, lean_object* v___y_641_, lean_object* v___y_642_, lean_object* v___y_643_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__3___redArg(v_msg_632_, v___y_640_, v___y_641_, v___y_642_, v___y_643_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__3___boxed(lean_object* v_00_u03b1_647_, lean_object* v_msg_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_, lean_object* v___y_654_, lean_object* v___y_655_, lean_object* v___y_656_, lean_object* v___y_657_, lean_object* v___y_658_, lean_object* v___y_659_, lean_object* v___y_660_){
_start:
{
lean_object* v_res_661_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__3(v_00_u03b1_647_, v_msg_648_, v___y_649_, v___y_650_, v___y_651_, v___y_652_, v___y_653_, v___y_654_, v___y_655_, v___y_656_, v___y_657_, v___y_658_, v___y_659_);
v_res_661_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_661_, 0, _res.v0);
}
lean_dec(v___y_659_);
lean_dec_ref(v___y_658_);
lean_dec(v___y_657_);
lean_dec_ref(v___y_656_);
lean_dec(v___y_655_);
lean_dec_ref(v___y_654_);
lean_dec(v___y_653_);
lean_dec_ref(v___y_652_);
lean_dec(v___y_651_);
lean_dec(v___y_650_);
lean_dec_ref(v___y_649_);
return v_res_661_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__0(lean_object* v_00_u03b2_662_, lean_object* v_a_663_, lean_object* v_x_664_){
_start:
{
uint8_t v___x_665_; 
v___x_665_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__0___redArg(v_a_663_, v_x_664_);
return v___x_665_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__0___boxed(lean_object* v_00_u03b2_666_, lean_object* v_a_667_, lean_object* v_x_668_){
_start:
{
uint8_t v_res_669_; lean_object* v_r_670_; 
v_res_669_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__0(v_00_u03b2_666_, v_a_667_, v_x_668_);
lean_dec(v_x_668_);
lean_dec_ref(v_a_667_);
v_r_670_ = lean_box(v_res_669_);
return v_r_670_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__1(lean_object* v_00_u03b2_671_, lean_object* v_data_672_){
_start:
{
lean_object* v___x_673_; 
v___x_673_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__1___redArg(v_data_672_);
return v___x_673_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_674_, lean_object* v_i_675_, lean_object* v_source_676_, lean_object* v_target_677_){
_start:
{
lean_object* v___x_678_; 
v___x_678_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__1_spec__3___redArg(v_i_675_, v_source_676_, v_target_677_);
return v___x_678_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__1_spec__3_spec__8(lean_object* v_00_u03b2_679_, lean_object* v_x_680_, lean_object* v_x_681_){
_start:
{
lean_object* v___x_682_; 
v___x_682_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__0_spec__1_spec__3_spec__8___redArg(v_x_680_, v_x_681_);
return v___x_682_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; 
v___x_683_ = lean_unsigned_to_nat(32u);
v___x_684_ = lean_mk_empty_array_with_capacity(v___x_683_);
v___x_685_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_685_, 0, v___x_684_);
return v___x_685_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__1___redArg___closed__1(void){
_start:
{
size_t v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___x_691_; 
v___x_686_ = ((size_t)5ULL);
v___x_687_ = lean_unsigned_to_nat(0u);
v___x_688_ = lean_unsigned_to_nat(32u);
v___x_689_ = lean_mk_empty_array_with_capacity(v___x_688_);
v___x_690_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__1___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__1___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__1___redArg___closed__0);
v___x_691_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_691_, 0, v___x_690_);
lean_ctor_set(v___x_691_, 1, v___x_689_);
lean_ctor_set(v___x_691_, 2, v___x_687_);
lean_ctor_set(v___x_691_, 3, v___x_687_);
lean_ctor_set_usize(v___x_691_, 4, v___x_686_);
return v___x_691_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__1___redArg(lean_object* v___y_692_){
_start:
{
lean_object* v___x_694_; lean_object* v_traceState_695_; lean_object* v_traces_696_; lean_object* v___x_697_; lean_object* v_traceState_698_; lean_object* v_env_699_; lean_object* v_nextMacroScope_700_; lean_object* v_ngen_701_; lean_object* v_auxDeclNGen_702_; lean_object* v_cache_703_; lean_object* v_recordedDeps_704_; lean_object* v_messages_705_; lean_object* v_infoState_706_; lean_object* v_snapshotTasks_707_; lean_object* v___x_709_; uint8_t v_isShared_710_; uint8_t v_isSharedCheck_726_; 
v___x_694_ = lean_st_ref_get(v___y_692_);
v_traceState_695_ = lean_ctor_get(v___x_694_, 4);
lean_inc_ref(v_traceState_695_);
lean_dec(v___x_694_);
v_traces_696_ = lean_ctor_get(v_traceState_695_, 0);
lean_inc_ref(v_traces_696_);
lean_dec_ref(v_traceState_695_);
v___x_697_ = lean_st_ref_take(v___y_692_);
v_traceState_698_ = lean_ctor_get(v___x_697_, 4);
v_env_699_ = lean_ctor_get(v___x_697_, 0);
v_nextMacroScope_700_ = lean_ctor_get(v___x_697_, 1);
v_ngen_701_ = lean_ctor_get(v___x_697_, 2);
v_auxDeclNGen_702_ = lean_ctor_get(v___x_697_, 3);
v_cache_703_ = lean_ctor_get(v___x_697_, 5);
v_recordedDeps_704_ = lean_ctor_get(v___x_697_, 6);
v_messages_705_ = lean_ctor_get(v___x_697_, 7);
v_infoState_706_ = lean_ctor_get(v___x_697_, 8);
v_snapshotTasks_707_ = lean_ctor_get(v___x_697_, 9);
v_isSharedCheck_726_ = !lean_is_exclusive(v___x_697_);
if (v_isSharedCheck_726_ == 0)
{
v___x_709_ = v___x_697_;
v_isShared_710_ = v_isSharedCheck_726_;
goto v_resetjp_708_;
}
else
{
lean_inc(v_snapshotTasks_707_);
lean_inc(v_infoState_706_);
lean_inc(v_messages_705_);
lean_inc(v_recordedDeps_704_);
lean_inc(v_cache_703_);
lean_inc(v_traceState_698_);
lean_inc(v_auxDeclNGen_702_);
lean_inc(v_ngen_701_);
lean_inc(v_nextMacroScope_700_);
lean_inc(v_env_699_);
lean_dec(v___x_697_);
v___x_709_ = lean_box(0);
v_isShared_710_ = v_isSharedCheck_726_;
goto v_resetjp_708_;
}
v_resetjp_708_:
{
uint64_t v_tid_711_; lean_object* v___x_713_; uint8_t v_isShared_714_; uint8_t v_isSharedCheck_724_; 
v_tid_711_ = lean_ctor_get_uint64(v_traceState_698_, sizeof(void*)*1);
v_isSharedCheck_724_ = !lean_is_exclusive(v_traceState_698_);
if (v_isSharedCheck_724_ == 0)
{
lean_object* v_unused_725_; 
v_unused_725_ = lean_ctor_get(v_traceState_698_, 0);
lean_dec(v_unused_725_);
v___x_713_ = v_traceState_698_;
v_isShared_714_ = v_isSharedCheck_724_;
goto v_resetjp_712_;
}
else
{
lean_dec(v_traceState_698_);
v___x_713_ = lean_box(0);
v_isShared_714_ = v_isSharedCheck_724_;
goto v_resetjp_712_;
}
v_resetjp_712_:
{
lean_object* v___x_715_; lean_object* v___x_717_; 
v___x_715_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__1___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__1___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__1___redArg___closed__1);
if (v_isShared_714_ == 0)
{
lean_ctor_set(v___x_713_, 0, v___x_715_);
v___x_717_ = v___x_713_;
goto v_reusejp_716_;
}
else
{
lean_object* v_reuseFailAlloc_723_; 
v_reuseFailAlloc_723_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_723_, 0, v___x_715_);
lean_ctor_set_uint64(v_reuseFailAlloc_723_, sizeof(void*)*1, v_tid_711_);
v___x_717_ = v_reuseFailAlloc_723_;
goto v_reusejp_716_;
}
v_reusejp_716_:
{
lean_object* v___x_719_; 
if (v_isShared_710_ == 0)
{
lean_ctor_set(v___x_709_, 4, v___x_717_);
v___x_719_ = v___x_709_;
goto v_reusejp_718_;
}
else
{
lean_object* v_reuseFailAlloc_722_; 
v_reuseFailAlloc_722_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_722_, 0, v_env_699_);
lean_ctor_set(v_reuseFailAlloc_722_, 1, v_nextMacroScope_700_);
lean_ctor_set(v_reuseFailAlloc_722_, 2, v_ngen_701_);
lean_ctor_set(v_reuseFailAlloc_722_, 3, v_auxDeclNGen_702_);
lean_ctor_set(v_reuseFailAlloc_722_, 4, v___x_717_);
lean_ctor_set(v_reuseFailAlloc_722_, 5, v_cache_703_);
lean_ctor_set(v_reuseFailAlloc_722_, 6, v_recordedDeps_704_);
lean_ctor_set(v_reuseFailAlloc_722_, 7, v_messages_705_);
lean_ctor_set(v_reuseFailAlloc_722_, 8, v_infoState_706_);
lean_ctor_set(v_reuseFailAlloc_722_, 9, v_snapshotTasks_707_);
v___x_719_ = v_reuseFailAlloc_722_;
goto v_reusejp_718_;
}
v_reusejp_718_:
{
lean_object* v___x_720_; uint8_t v_tag_721_; 
v___x_720_ = lean_st_ref_put(v___y_692_, v___x_719_);
v_tag_721_ = 0;
struct lean_results_1 _res = {v_traces_696_, v_tag_721_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__1___redArg___boxed(lean_object* v___y_727_, lean_object* v___y_728_){
_start:
{
lean_object* v_res_729_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__1___redArg(v___y_727_);
v_res_729_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_729_, 0, _res.v0);
}
lean_dec(v___y_727_);
return v_res_729_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__1(lean_object* v___y_730_, lean_object* v___y_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_, lean_object* v___y_739_, lean_object* v___y_740_, lean_object* v___y_741_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__1___redArg(v___y_741_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__1___boxed(lean_object* v___y_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_, lean_object* v___y_753_, lean_object* v___y_754_, lean_object* v___y_755_, lean_object* v___y_756_, lean_object* v___y_757_){
_start:
{
lean_object* v_res_758_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__1(v___y_745_, v___y_746_, v___y_747_, v___y_748_, v___y_749_, v___y_750_, v___y_751_, v___y_752_, v___y_753_, v___y_754_, v___y_755_, v___y_756_);
v_res_758_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_758_, 0, _res.v0);
}
lean_dec(v___y_756_);
lean_dec_ref(v___y_755_);
lean_dec(v___y_754_);
lean_dec_ref(v___y_753_);
lean_dec(v___y_752_);
lean_dec_ref(v___y_751_);
lean_dec(v___y_750_);
lean_dec_ref(v___y_749_);
lean_dec(v___y_748_);
lean_dec(v___y_747_);
lean_dec_ref(v___y_746_);
lean_dec(v___y_745_);
return v_res_758_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__2(lean_object* v_opts_759_, lean_object* v_opt_760_){
_start:
{
lean_object* v_name_761_; lean_object* v_defValue_762_; lean_object* v_map_763_; lean_object* v___x_764_; 
v_name_761_ = lean_ctor_get(v_opt_760_, 0);
v_defValue_762_ = lean_ctor_get(v_opt_760_, 1);
v_map_763_ = lean_ctor_get(v_opts_759_, 0);
v___x_764_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_763_, v_name_761_);
if (!lean_is_scalar(v___x_764_))
{
lean_object* v_val_766_; 
v_val_766_ = lean_ctor_get(v___x_764_, 0);
lean_inc(v_val_766_);
lean_dec_ref_known(v___x_764_, 1);
if (lean_obj_tag(v_val_766_) == 1)
{
uint8_t v_v_767_; 
v_v_767_ = lean_ctor_get_uint8(v_val_766_, 0);
lean_dec_ref_known(v_val_766_, 0);
return v_v_767_;
}
else
{
uint8_t v___x_768_; 
lean_dec(v_val_766_);
v___x_768_ = lean_unbox(v_defValue_762_);
return v___x_768_;
}
}
else
{
uint8_t v___x_765_; 
v___x_765_ = lean_unbox(v_defValue_762_);
return v___x_765_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__2___boxed(lean_object* v_opts_769_, lean_object* v_opt_770_){
_start:
{
uint8_t v_res_771_; lean_object* v_r_772_; 
v_res_771_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__2(v_opts_769_, v_opt_770_);
lean_dec_ref(v_opt_770_);
lean_dec_ref(v_opts_769_);
v_r_772_ = lean_box(v_res_771_);
return v_r_772_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__4___redArg___lam__0(lean_object* v_x_773_, lean_object* v___y_774_, lean_object* v___y_775_, lean_object* v___y_776_, lean_object* v___y_777_, lean_object* v___y_778_, lean_object* v___y_779_, lean_object* v___y_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_){
_start:
{
lean_object* v___x_787_; 
lean_inc(v___y_781_);
lean_inc_ref(v___y_780_);
lean_inc(v___y_779_);
lean_inc_ref(v___y_778_);
lean_inc(v___y_777_);
lean_inc(v___y_776_);
lean_inc_ref(v___y_775_);
lean_inc(v___y_774_);
v___x_787_ = lean_apply_13(v_x_773_, v___y_774_, v___y_775_, v___y_776_, v___y_777_, v___y_778_, v___y_779_, v___y_780_, v___y_781_, v___y_782_, v___y_783_, v___y_784_, v___y_785_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_787_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_787_);
lean_dec_ref(v___x_787_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__4___redArg___lam__0___boxed(lean_object* v_x_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_, lean_object* v___y_801_){
_start:
{
lean_object* v_res_802_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__4___redArg___lam__0(v_x_788_, v___y_789_, v___y_790_, v___y_791_, v___y_792_, v___y_793_, v___y_794_, v___y_795_, v___y_796_, v___y_797_, v___y_798_, v___y_799_, v___y_800_);
v_res_802_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_802_, 0, _res.v0);
}
lean_dec(v___y_796_);
lean_dec_ref(v___y_795_);
lean_dec(v___y_794_);
lean_dec_ref(v___y_793_);
lean_dec(v___y_792_);
lean_dec(v___y_791_);
lean_dec_ref(v___y_790_);
lean_dec(v___y_789_);
return v_res_802_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__4___redArg(lean_object* v_mvarId_803_, lean_object* v_x_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_, lean_object* v___y_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v___y_813_, lean_object* v___y_814_, lean_object* v___y_815_, lean_object* v___y_816_){
_start:
{
lean_object* v___f_818_; lean_object* v___y_819_; uint8_t v___y_820_; 
lean_inc(v___y_812_);
lean_inc_ref(v___y_811_);
lean_inc(v___y_810_);
lean_inc_ref(v___y_809_);
lean_inc(v___y_808_);
lean_inc(v___y_807_);
lean_inc_ref(v___y_806_);
lean_inc(v___y_805_);
v___f_818_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__4___redArg___lam__0___boxed), 14, 9);
lean_closure_set(v___f_818_, 0, v_x_804_);
lean_closure_set(v___f_818_, 1, v___y_805_);
lean_closure_set(v___f_818_, 2, v___y_806_);
lean_closure_set(v___f_818_, 3, v___y_807_);
lean_closure_set(v___f_818_, 4, v___y_808_);
lean_closure_set(v___f_818_, 5, v___y_809_);
lean_closure_set(v___f_818_, 6, v___y_810_);
lean_closure_set(v___f_818_, 7, v___y_811_);
lean_closure_set(v___f_818_, 8, v___y_812_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_803_, v___f_818_, v___y_813_, v___y_814_, v___y_815_, v___y_816_);
v___y_819_ = _res.v0;
v___y_820_ = _res.v1;
}
if (v___y_820_ == 0)
{
struct lean_results_1 _res = {v___y_819_, v___y_820_};
return _res;
}
else
{
uint8_t v_tag_821_; 
v_tag_821_ = 1;
struct lean_results_1 _res = {v___y_819_, v_tag_821_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__4___redArg___boxed(lean_object* v_mvarId_822_, lean_object* v_x_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_, lean_object* v___y_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_){
_start:
{
lean_object* v_res_837_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__4___redArg(v_mvarId_822_, v_x_823_, v___y_824_, v___y_825_, v___y_826_, v___y_827_, v___y_828_, v___y_829_, v___y_830_, v___y_831_, v___y_832_, v___y_833_, v___y_834_, v___y_835_);
v_res_837_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_837_, 0, _res.v0);
}
lean_dec(v___y_835_);
lean_dec_ref(v___y_834_);
lean_dec(v___y_833_);
lean_dec_ref(v___y_832_);
lean_dec(v___y_831_);
lean_dec_ref(v___y_830_);
lean_dec(v___y_829_);
lean_dec_ref(v___y_828_);
lean_dec(v___y_827_);
lean_dec(v___y_826_);
lean_dec_ref(v___y_825_);
lean_dec(v___y_824_);
return v_res_837_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__4(lean_object* v_00_u03b1_838_, lean_object* v_mvarId_839_, lean_object* v_x_840_, lean_object* v___y_841_, lean_object* v___y_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_, lean_object* v___y_846_, lean_object* v___y_847_, lean_object* v___y_848_, lean_object* v___y_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__4___redArg(v_mvarId_839_, v_x_840_, v___y_841_, v___y_842_, v___y_843_, v___y_844_, v___y_845_, v___y_846_, v___y_847_, v___y_848_, v___y_849_, v___y_850_, v___y_851_, v___y_852_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__4___boxed(lean_object* v_00_u03b1_856_, lean_object* v_mvarId_857_, lean_object* v_x_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_){
_start:
{
lean_object* v_res_872_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__4(v_00_u03b1_856_, v_mvarId_857_, v_x_858_, v___y_859_, v___y_860_, v___y_861_, v___y_862_, v___y_863_, v___y_864_, v___y_865_, v___y_866_, v___y_867_, v___y_868_, v___y_869_, v___y_870_);
v_res_872_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_872_, 0, _res.v0);
}
lean_dec(v___y_870_);
lean_dec_ref(v___y_869_);
lean_dec(v___y_868_);
lean_dec_ref(v___y_867_);
lean_dec(v___y_866_);
lean_dec_ref(v___y_865_);
lean_dec(v___y_864_);
lean_dec_ref(v___y_863_);
lean_dec(v___y_862_);
lean_dec(v___y_861_);
lean_dec_ref(v___y_860_);
lean_dec(v___y_859_);
return v_res_872_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__0(lean_object* v_x_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_, lean_object* v___y_886_, lean_object* v___y_887_, lean_object* v___y_888_, lean_object* v___y_889_, lean_object* v___y_890_){
_start:
{
lean_object* v___x_892_; uint8_t v_tag_893_; 
v___x_892_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__0___closed__2));
v_tag_893_ = 0;
struct lean_results_1 _res = {v___x_892_, v_tag_893_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__0___boxed(lean_object* v_x_894_, lean_object* v___y_895_, lean_object* v___y_896_, lean_object* v___y_897_, lean_object* v___y_898_, lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_, lean_object* v___y_902_, lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_, lean_object* v___y_906_, lean_object* v___y_907_){
_start:
{
lean_object* v_res_908_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__0(v_x_894_, v___y_895_, v___y_896_, v___y_897_, v___y_898_, v___y_899_, v___y_900_, v___y_901_, v___y_902_, v___y_903_, v___y_904_, v___y_905_, v___y_906_);
v_res_908_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_908_, 0, _res.v0);
}
lean_dec(v___y_906_);
lean_dec_ref(v___y_905_);
lean_dec(v___y_904_);
lean_dec_ref(v___y_903_);
lean_dec(v___y_902_);
lean_dec_ref(v___y_901_);
lean_dec(v___y_900_);
lean_dec_ref(v___y_899_);
lean_dec(v___y_898_);
lean_dec(v___y_897_);
lean_dec_ref(v___y_896_);
lean_dec(v___y_895_);
lean_dec_ref(v_x_894_);
return v_res_908_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__0___redArg(lean_object* v_cls_912_, lean_object* v_msg_913_, lean_object* v___y_914_, lean_object* v___y_915_, lean_object* v___y_916_, lean_object* v___y_917_){
_start:
{
lean_object* v_ref_919_; lean_object* v___y_920_; uint8_t v___y_921_; lean_object* v___x_922_; lean_object* v_traceState_923_; lean_object* v_env_924_; lean_object* v_nextMacroScope_925_; lean_object* v_ngen_926_; lean_object* v_auxDeclNGen_927_; lean_object* v_cache_928_; lean_object* v_recordedDeps_929_; lean_object* v_messages_930_; lean_object* v_infoState_931_; lean_object* v_snapshotTasks_932_; lean_object* v___x_934_; uint8_t v_isShared_935_; uint8_t v_isSharedCheck_960_; 
v_ref_919_ = lean_ctor_get(v___y_916_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__3_spec__5(v_msg_913_, v___y_914_, v___y_915_, v___y_916_, v___y_917_);
v___y_920_ = _res.v0;
v___y_921_ = _res.v1;
}
v___x_922_ = lean_st_ref_take(v___y_917_);
v_traceState_923_ = lean_ctor_get(v___x_922_, 4);
v_env_924_ = lean_ctor_get(v___x_922_, 0);
v_nextMacroScope_925_ = lean_ctor_get(v___x_922_, 1);
v_ngen_926_ = lean_ctor_get(v___x_922_, 2);
v_auxDeclNGen_927_ = lean_ctor_get(v___x_922_, 3);
v_cache_928_ = lean_ctor_get(v___x_922_, 5);
v_recordedDeps_929_ = lean_ctor_get(v___x_922_, 6);
v_messages_930_ = lean_ctor_get(v___x_922_, 7);
v_infoState_931_ = lean_ctor_get(v___x_922_, 8);
v_snapshotTasks_932_ = lean_ctor_get(v___x_922_, 9);
v_isSharedCheck_960_ = !lean_is_exclusive(v___x_922_);
if (v_isSharedCheck_960_ == 0)
{
v___x_934_ = v___x_922_;
v_isShared_935_ = v_isSharedCheck_960_;
goto v_resetjp_933_;
}
else
{
lean_inc(v_snapshotTasks_932_);
lean_inc(v_infoState_931_);
lean_inc(v_messages_930_);
lean_inc(v_recordedDeps_929_);
lean_inc(v_cache_928_);
lean_inc(v_traceState_923_);
lean_inc(v_auxDeclNGen_927_);
lean_inc(v_ngen_926_);
lean_inc(v_nextMacroScope_925_);
lean_inc(v_env_924_);
lean_dec(v___x_922_);
v___x_934_ = lean_box(0);
v_isShared_935_ = v_isSharedCheck_960_;
goto v_resetjp_933_;
}
v_resetjp_933_:
{
uint64_t v_tid_936_; lean_object* v_traces_937_; lean_object* v___x_939_; uint8_t v_isShared_940_; uint8_t v_isSharedCheck_959_; 
v_tid_936_ = lean_ctor_get_uint64(v_traceState_923_, sizeof(void*)*1);
v_traces_937_ = lean_ctor_get(v_traceState_923_, 0);
v_isSharedCheck_959_ = !lean_is_exclusive(v_traceState_923_);
if (v_isSharedCheck_959_ == 0)
{
v___x_939_ = v_traceState_923_;
v_isShared_940_ = v_isSharedCheck_959_;
goto v_resetjp_938_;
}
else
{
lean_inc(v_traces_937_);
lean_dec(v_traceState_923_);
v___x_939_ = lean_box(0);
v_isShared_940_ = v_isSharedCheck_959_;
goto v_resetjp_938_;
}
v_resetjp_938_:
{
lean_object* v___x_941_; lean_object* v___x_942_; double v___x_943_; uint8_t v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_952_; 
v___x_941_ = lean_box(0);
v___x_942_ = lean_box(0);
v___x_943_ = lean_float_of_bits(0ULL);
v___x_944_ = 0;
v___x_945_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__0___redArg___closed__0));
v___x_946_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_946_, 0, v_cls_912_);
lean_ctor_set(v___x_946_, 1, v___x_942_);
lean_ctor_set(v___x_946_, 2, v___x_945_);
lean_ctor_set_float(v___x_946_, sizeof(void*)*3, v___x_943_);
lean_ctor_set_float(v___x_946_, sizeof(void*)*3 + 8, v___x_943_);
lean_ctor_set_uint8(v___x_946_, sizeof(void*)*3 + 16, v___x_944_);
v___x_947_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__0___redArg___closed__1));
v___x_948_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_948_, 0, v___x_946_);
lean_ctor_set(v___x_948_, 1, v___y_920_);
lean_ctor_set(v___x_948_, 2, v___x_947_);
lean_inc(v_ref_919_);
v___x_949_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_949_, 0, v_ref_919_);
lean_ctor_set(v___x_949_, 1, v___x_948_);
v___x_950_ = l_Lean_PersistentArray_push___redArg(v_traces_937_, v___x_949_);
if (v_isShared_940_ == 0)
{
lean_ctor_set(v___x_939_, 0, v___x_950_);
v___x_952_ = v___x_939_;
goto v_reusejp_951_;
}
else
{
lean_object* v_reuseFailAlloc_958_; 
v_reuseFailAlloc_958_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_958_, 0, v___x_950_);
lean_ctor_set_uint64(v_reuseFailAlloc_958_, sizeof(void*)*1, v_tid_936_);
v___x_952_ = v_reuseFailAlloc_958_;
goto v_reusejp_951_;
}
v_reusejp_951_:
{
lean_object* v___x_954_; 
if (v_isShared_935_ == 0)
{
lean_ctor_set(v___x_934_, 4, v___x_952_);
v___x_954_ = v___x_934_;
goto v_reusejp_953_;
}
else
{
lean_object* v_reuseFailAlloc_957_; 
v_reuseFailAlloc_957_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_957_, 0, v_env_924_);
lean_ctor_set(v_reuseFailAlloc_957_, 1, v_nextMacroScope_925_);
lean_ctor_set(v_reuseFailAlloc_957_, 2, v_ngen_926_);
lean_ctor_set(v_reuseFailAlloc_957_, 3, v_auxDeclNGen_927_);
lean_ctor_set(v_reuseFailAlloc_957_, 4, v___x_952_);
lean_ctor_set(v_reuseFailAlloc_957_, 5, v_cache_928_);
lean_ctor_set(v_reuseFailAlloc_957_, 6, v_recordedDeps_929_);
lean_ctor_set(v_reuseFailAlloc_957_, 7, v_messages_930_);
lean_ctor_set(v_reuseFailAlloc_957_, 8, v_infoState_931_);
lean_ctor_set(v_reuseFailAlloc_957_, 9, v_snapshotTasks_932_);
v___x_954_ = v_reuseFailAlloc_957_;
goto v_reusejp_953_;
}
v_reusejp_953_:
{
lean_object* v___x_955_; uint8_t v_tag_956_; 
v___x_955_ = lean_st_ref_put(v___y_917_, v___x_954_);
v_tag_956_ = 0;
struct lean_results_1 _res = {v___x_941_, v_tag_956_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__0___redArg___boxed(lean_object* v_cls_961_, lean_object* v_msg_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_){
_start:
{
lean_object* v_res_968_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__0___redArg(v_cls_961_, v_msg_962_, v___y_963_, v___y_964_, v___y_965_, v___y_966_);
v_res_968_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_968_, 0, _res.v0);
}
lean_dec(v___y_966_);
lean_dec_ref(v___y_965_);
lean_dec(v___y_964_);
lean_dec_ref(v___y_963_);
return v_res_968_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__3_spec__5(size_t v_sz_969_, size_t v_i_970_, lean_object* v_bs_971_){
_start:
{
uint8_t v___x_972_; 
v___x_972_ = lean_usize_dec_lt(v_i_970_, v_sz_969_);
if (v___x_972_ == 0)
{
return v_bs_971_;
}
else
{
lean_object* v_v_973_; lean_object* v_msg_974_; lean_object* v___x_975_; lean_object* v_bs_x27_976_; size_t v___x_977_; size_t v___x_978_; lean_object* v___x_979_; 
v_v_973_ = lean_array_uget_borrowed(v_bs_971_, v_i_970_);
v_msg_974_ = lean_ctor_get(v_v_973_, 1);
lean_inc_ref(v_msg_974_);
v___x_975_ = lean_unsigned_to_nat(0u);
v_bs_x27_976_ = lean_array_uset(v_bs_971_, v_i_970_, v___x_975_);
v___x_977_ = ((size_t)1ULL);
v___x_978_ = lean_usize_add(v_i_970_, v___x_977_);
v___x_979_ = lean_array_uset(v_bs_x27_976_, v_i_970_, v_msg_974_);
v_i_970_ = v___x_978_;
v_bs_971_ = v___x_979_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__3_spec__5___boxed(lean_object* v_sz_981_, lean_object* v_i_982_, lean_object* v_bs_983_){
_start:
{
size_t v_sz_boxed_984_; size_t v_i_boxed_985_; lean_object* v_res_986_; 
v_sz_boxed_984_ = lean_unbox_usize(v_sz_981_);
lean_dec(v_sz_981_);
v_i_boxed_985_ = lean_unbox_usize(v_i_982_);
lean_dec(v_i_982_);
v_res_986_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__3_spec__5(v_sz_boxed_984_, v_i_boxed_985_, v_bs_983_);
return v_res_986_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__3___redArg(lean_object* v_oldTraces_987_, lean_object* v_data_988_, lean_object* v_ref_989_, lean_object* v_msg_990_, lean_object* v___y_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_){
_start:
{
lean_object* v_toCold_996_; lean_object* v_currRecDepth_997_; lean_object* v_ref_998_; uint16_t v_optionFlags_999_; uint8_t v_suppressElabErrors_1000_; uint8_t v_checkDeprecated_1001_; uint8_t v_isRecordingDeps_1002_; lean_object* v_ref_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v_traceState_1006_; lean_object* v_traces_1007_; lean_object* v___x_1008_; size_t v_sz_1009_; size_t v___x_1010_; lean_object* v___x_1011_; lean_object* v_msg_1012_; lean_object* v___y_1013_; uint8_t v___y_1014_; lean_object* v___x_1015_; lean_object* v_traceState_1016_; lean_object* v_env_1017_; lean_object* v_nextMacroScope_1018_; lean_object* v_ngen_1019_; lean_object* v_auxDeclNGen_1020_; lean_object* v_cache_1021_; lean_object* v_recordedDeps_1022_; lean_object* v_messages_1023_; lean_object* v_infoState_1024_; lean_object* v_snapshotTasks_1025_; lean_object* v___x_1027_; uint8_t v_isShared_1028_; uint8_t v_isSharedCheck_1046_; 
v_toCold_996_ = lean_ctor_get(v___y_993_, 0);
v_currRecDepth_997_ = lean_ctor_get(v___y_993_, 1);
v_ref_998_ = lean_ctor_get(v___y_993_, 2);
v_optionFlags_999_ = lean_ctor_get_uint16(v___y_993_, sizeof(void*)*3);
v_suppressElabErrors_1000_ = lean_ctor_get_uint8(v___y_993_, sizeof(void*)*3 + 2);
v_checkDeprecated_1001_ = lean_ctor_get_uint8(v___y_993_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1002_ = lean_ctor_get_uint8(v___y_993_, sizeof(void*)*3 + 4);
v_ref_1003_ = l_Lean_replaceRef(v_ref_989_, v_ref_998_);
lean_inc(v_currRecDepth_997_);
lean_inc_ref(v_toCold_996_);
v___x_1004_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1004_, 0, v_toCold_996_);
lean_ctor_set(v___x_1004_, 1, v_currRecDepth_997_);
lean_ctor_set(v___x_1004_, 2, v_ref_1003_);
lean_ctor_set_uint16(v___x_1004_, sizeof(void*)*3, v_optionFlags_999_);
lean_ctor_set_uint8(v___x_1004_, sizeof(void*)*3 + 2, v_suppressElabErrors_1000_);
lean_ctor_set_uint8(v___x_1004_, sizeof(void*)*3 + 3, v_checkDeprecated_1001_);
lean_ctor_set_uint8(v___x_1004_, sizeof(void*)*3 + 4, v_isRecordingDeps_1002_);
v___x_1005_ = lean_st_ref_get(v___y_994_);
v_traceState_1006_ = lean_ctor_get(v___x_1005_, 4);
lean_inc_ref(v_traceState_1006_);
lean_dec(v___x_1005_);
v_traces_1007_ = lean_ctor_get(v_traceState_1006_, 0);
lean_inc_ref(v_traces_1007_);
lean_dec_ref(v_traceState_1006_);
v___x_1008_ = l_Lean_PersistentArray_toArray___redArg(v_traces_1007_);
lean_dec_ref(v_traces_1007_);
v_sz_1009_ = lean_array_size(v___x_1008_);
v___x_1010_ = ((size_t)0ULL);
v___x_1011_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__3_spec__5(v_sz_1009_, v___x_1010_, v___x_1008_);
v_msg_1012_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_1012_, 0, v_data_988_);
lean_ctor_set(v_msg_1012_, 1, v_msg_990_);
lean_ctor_set(v_msg_1012_, 2, v___x_1011_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__3_spec__5(v_msg_1012_, v___y_991_, v___y_992_, v___x_1004_, v___y_994_);
v___y_1013_ = _res.v0;
v___y_1014_ = _res.v1;
}
lean_dec_ref_known(v___x_1004_, 3);
v___x_1015_ = lean_st_ref_take(v___y_994_);
v_traceState_1016_ = lean_ctor_get(v___x_1015_, 4);
v_env_1017_ = lean_ctor_get(v___x_1015_, 0);
v_nextMacroScope_1018_ = lean_ctor_get(v___x_1015_, 1);
v_ngen_1019_ = lean_ctor_get(v___x_1015_, 2);
v_auxDeclNGen_1020_ = lean_ctor_get(v___x_1015_, 3);
v_cache_1021_ = lean_ctor_get(v___x_1015_, 5);
v_recordedDeps_1022_ = lean_ctor_get(v___x_1015_, 6);
v_messages_1023_ = lean_ctor_get(v___x_1015_, 7);
v_infoState_1024_ = lean_ctor_get(v___x_1015_, 8);
v_snapshotTasks_1025_ = lean_ctor_get(v___x_1015_, 9);
v_isSharedCheck_1046_ = !lean_is_exclusive(v___x_1015_);
if (v_isSharedCheck_1046_ == 0)
{
v___x_1027_ = v___x_1015_;
v_isShared_1028_ = v_isSharedCheck_1046_;
goto v_resetjp_1026_;
}
else
{
lean_inc(v_snapshotTasks_1025_);
lean_inc(v_infoState_1024_);
lean_inc(v_messages_1023_);
lean_inc(v_recordedDeps_1022_);
lean_inc(v_cache_1021_);
lean_inc(v_traceState_1016_);
lean_inc(v_auxDeclNGen_1020_);
lean_inc(v_ngen_1019_);
lean_inc(v_nextMacroScope_1018_);
lean_inc(v_env_1017_);
lean_dec(v___x_1015_);
v___x_1027_ = lean_box(0);
v_isShared_1028_ = v_isSharedCheck_1046_;
goto v_resetjp_1026_;
}
v_resetjp_1026_:
{
uint64_t v_tid_1029_; lean_object* v___x_1031_; uint8_t v_isShared_1032_; uint8_t v_isSharedCheck_1044_; 
v_tid_1029_ = lean_ctor_get_uint64(v_traceState_1016_, sizeof(void*)*1);
v_isSharedCheck_1044_ = !lean_is_exclusive(v_traceState_1016_);
if (v_isSharedCheck_1044_ == 0)
{
lean_object* v_unused_1045_; 
v_unused_1045_ = lean_ctor_get(v_traceState_1016_, 0);
lean_dec(v_unused_1045_);
v___x_1031_ = v_traceState_1016_;
v_isShared_1032_ = v_isSharedCheck_1044_;
goto v_resetjp_1030_;
}
else
{
lean_dec(v_traceState_1016_);
v___x_1031_ = lean_box(0);
v_isShared_1032_ = v_isSharedCheck_1044_;
goto v_resetjp_1030_;
}
v_resetjp_1030_:
{
lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1037_; 
v___x_1033_ = lean_box(0);
v___x_1034_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1034_, 0, v_ref_989_);
lean_ctor_set(v___x_1034_, 1, v___y_1013_);
v___x_1035_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_987_, v___x_1034_);
if (v_isShared_1032_ == 0)
{
lean_ctor_set(v___x_1031_, 0, v___x_1035_);
v___x_1037_ = v___x_1031_;
goto v_reusejp_1036_;
}
else
{
lean_object* v_reuseFailAlloc_1043_; 
v_reuseFailAlloc_1043_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1043_, 0, v___x_1035_);
lean_ctor_set_uint64(v_reuseFailAlloc_1043_, sizeof(void*)*1, v_tid_1029_);
v___x_1037_ = v_reuseFailAlloc_1043_;
goto v_reusejp_1036_;
}
v_reusejp_1036_:
{
lean_object* v___x_1039_; 
if (v_isShared_1028_ == 0)
{
lean_ctor_set(v___x_1027_, 4, v___x_1037_);
v___x_1039_ = v___x_1027_;
goto v_reusejp_1038_;
}
else
{
lean_object* v_reuseFailAlloc_1042_; 
v_reuseFailAlloc_1042_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1042_, 0, v_env_1017_);
lean_ctor_set(v_reuseFailAlloc_1042_, 1, v_nextMacroScope_1018_);
lean_ctor_set(v_reuseFailAlloc_1042_, 2, v_ngen_1019_);
lean_ctor_set(v_reuseFailAlloc_1042_, 3, v_auxDeclNGen_1020_);
lean_ctor_set(v_reuseFailAlloc_1042_, 4, v___x_1037_);
lean_ctor_set(v_reuseFailAlloc_1042_, 5, v_cache_1021_);
lean_ctor_set(v_reuseFailAlloc_1042_, 6, v_recordedDeps_1022_);
lean_ctor_set(v_reuseFailAlloc_1042_, 7, v_messages_1023_);
lean_ctor_set(v_reuseFailAlloc_1042_, 8, v_infoState_1024_);
lean_ctor_set(v_reuseFailAlloc_1042_, 9, v_snapshotTasks_1025_);
v___x_1039_ = v_reuseFailAlloc_1042_;
goto v_reusejp_1038_;
}
v_reusejp_1038_:
{
lean_object* v___x_1040_; uint8_t v_tag_1041_; 
v___x_1040_ = lean_st_ref_put(v___y_994_, v___x_1039_);
v_tag_1041_ = 0;
struct lean_results_1 _res = {v___x_1033_, v_tag_1041_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__3___redArg___boxed(lean_object* v_oldTraces_1047_, lean_object* v_data_1048_, lean_object* v_ref_1049_, lean_object* v_msg_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_){
_start:
{
lean_object* v_res_1056_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__3___redArg(v_oldTraces_1047_, v_data_1048_, v_ref_1049_, v_msg_1050_, v___y_1051_, v___y_1052_, v___y_1053_, v___y_1054_);
v_res_1056_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1056_, 0, _res.v0);
}
lean_dec(v___y_1054_);
lean_dec_ref(v___y_1053_);
lean_dec(v___y_1052_);
lean_dec_ref(v___y_1051_);
return v_res_1056_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__4___redArg(lean_object* v_x_1057_){
_start:
{
if (lean_ptr_tag(v_x_1057_) == 0)
{
lean_object* v_a_1059_; uint8_t v_tag_1060_; 
v_a_1059_ = lean_ctor_get(v_x_1057_, 0);
v_tag_1060_ = 1;
lean_inc(v_a_1059_);
struct lean_results_1 _res = {v_a_1059_, v_tag_1060_};
return _res;
}
else
{
lean_object* v_a_1061_; uint8_t v_tag_1062_; 
v_a_1061_ = lean_ctor_get(v_x_1057_, 0);
v_tag_1062_ = 0;
lean_inc(v_a_1061_);
struct lean_results_1 _res = {v_a_1061_, v_tag_1062_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__4___redArg___boxed(lean_object* v_x_1063_, lean_object* v___y_1064_){
_start:
{
lean_object* v_res_1065_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__4___redArg(v_x_1063_);
v_res_1065_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1065_, 0, _res.v0);
}
lean_dec_ref(v_x_1063_);
return v_res_1065_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__6(lean_object* v_opts_1066_, lean_object* v_opt_1067_){
_start:
{
lean_object* v_name_1068_; lean_object* v_defValue_1069_; lean_object* v_map_1070_; lean_object* v___x_1071_; 
v_name_1068_ = lean_ctor_get(v_opt_1067_, 0);
v_defValue_1069_ = lean_ctor_get(v_opt_1067_, 1);
v_map_1070_ = lean_ctor_get(v_opts_1066_, 0);
v___x_1071_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1070_, v_name_1068_);
if (!lean_is_scalar(v___x_1071_))
{
lean_object* v_val_1072_; 
v_val_1072_ = lean_ctor_get(v___x_1071_, 0);
lean_inc(v_val_1072_);
lean_dec_ref_known(v___x_1071_, 1);
if (lean_obj_tag(v_val_1072_) == 3)
{
lean_object* v_v_1073_; 
v_v_1073_ = lean_ctor_get(v_val_1072_, 0);
lean_inc(v_v_1073_);
lean_dec_ref_known(v_val_1072_, 1);
return v_v_1073_;
}
else
{
lean_dec(v_val_1072_);
lean_inc(v_defValue_1069_);
return v_defValue_1069_;
}
}
else
{
lean_inc(v_defValue_1069_);
return v_defValue_1069_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__6___boxed(lean_object* v_opts_1074_, lean_object* v_opt_1075_){
_start:
{
lean_object* v_res_1076_; 
v_res_1076_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__6(v_opts_1074_, v_opt_1075_);
lean_dec_ref(v_opt_1075_);
lean_dec_ref(v_opts_1074_);
return v_res_1076_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__5(lean_object* v_e_1077_){
_start:
{
if (lean_ptr_tag(v_e_1077_) == 0)
{
uint8_t v___x_1078_; 
v___x_1078_ = 2;
return v___x_1078_;
}
else
{
uint8_t v___x_1079_; 
v___x_1079_ = 0;
return v___x_1079_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__5___boxed(lean_object* v_e_1080_){
_start:
{
uint8_t v_res_1081_; lean_object* v_r_1082_; 
v_res_1081_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__5(v_e_1080_);
lean_dec_ref(v_e_1080_);
v_r_1082_ = lean_box(v_res_1081_);
return v_r_1082_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3___closed__1(void){
_start:
{
lean_object* v___x_1084_; lean_object* v___x_1085_; 
v___x_1084_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3___closed__0));
v___x_1085_ = l_Lean_stringToMessageData(v___x_1084_);
return v___x_1085_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3(lean_object* v_cls_1086_, uint8_t v_collapsed_1087_, lean_object* v_tag_1088_, lean_object* v_opts_1089_, uint8_t v_clsEnabled_1090_, lean_object* v_oldTraces_1091_, lean_object* v_msg_1092_, lean_object* v_resStartStop_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_){
_start:
{
lean_object* v_fst_1107_; lean_object* v_snd_1108_; lean_object* v___y_1110_; lean_object* v___y_1111_; lean_object* v_data_1112_; lean_object* v_fst_1118_; lean_object* v_snd_1119_; lean_object* v___x_1120_; uint8_t v___x_1121_; lean_object* v___y_1123_; lean_object* v_a_1124_; uint8_t v___y_1139_; double v___y_1172_; 
v_fst_1107_ = lean_ctor_get(v_resStartStop_1093_, 0);
lean_inc(v_fst_1107_);
v_snd_1108_ = lean_ctor_get(v_resStartStop_1093_, 1);
lean_inc(v_snd_1108_);
lean_dec_ref(v_resStartStop_1093_);
v_fst_1118_ = lean_ctor_get(v_snd_1108_, 0);
lean_inc(v_fst_1118_);
v_snd_1119_ = lean_ctor_get(v_snd_1108_, 1);
lean_inc(v_snd_1119_);
lean_dec(v_snd_1108_);
v___x_1120_ = l_Lean_trace_profiler;
v___x_1121_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__2(v_opts_1089_, v___x_1120_);
if (v___x_1121_ == 0)
{
v___y_1139_ = v___x_1121_;
goto v___jp_1138_;
}
else
{
lean_object* v___x_1177_; uint8_t v___x_1178_; 
v___x_1177_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1178_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__2(v_opts_1089_, v___x_1177_);
if (v___x_1178_ == 0)
{
lean_object* v___x_1179_; lean_object* v___x_1180_; double v___x_1181_; double v___x_1182_; double v___x_1183_; 
v___x_1179_ = l_Lean_trace_profiler_threshold;
v___x_1180_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__6(v_opts_1089_, v___x_1179_);
v___x_1181_ = lean_float_of_nat(v___x_1180_);
lean_dec(v___x_1180_);
v___x_1182_ = lean_float_of_bits(4652007308841189376ULL);
v___x_1183_ = lean_float_div(v___x_1181_, v___x_1182_);
v___y_1172_ = v___x_1183_;
goto v___jp_1171_;
}
else
{
lean_object* v___x_1184_; lean_object* v___x_1185_; double v___x_1186_; 
v___x_1184_ = l_Lean_trace_profiler_threshold;
v___x_1185_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__6(v_opts_1089_, v___x_1184_);
v___x_1186_ = lean_float_of_nat(v___x_1185_);
lean_dec(v___x_1185_);
v___y_1172_ = v___x_1186_;
goto v___jp_1171_;
}
}
v___jp_1109_:
{
lean_object* v___y_1113_; uint8_t v___y_1114_; 
lean_inc(v___y_1111_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__3___redArg(v_oldTraces_1091_, v_data_1112_, v___y_1111_, v___y_1110_, v___y_1102_, v___y_1103_, v___y_1104_, v___y_1105_);
v___y_1113_ = _res.v0;
v___y_1114_ = _res.v1;
}
if (v___y_1114_ == 0)
{
lean_object* v___y_1115_; uint8_t v___y_1116_; 
lean_dec(v___y_1113_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__4___redArg(v_fst_1107_);
v___y_1115_ = _res.v0;
v___y_1116_ = _res.v1;
}
lean_dec(v_fst_1107_);
struct lean_results_1 _res = {v___y_1115_, v___y_1116_};
return _res;
}
else
{
uint8_t v_tag_1117_; 
lean_dec(v_fst_1107_);
v_tag_1117_ = 1;
struct lean_results_1 _res = {v___y_1113_, v_tag_1117_};
return _res;
}
}
v___jp_1122_:
{
uint8_t v_result_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; double v___x_1128_; lean_object* v_data_1129_; 
v_result_1125_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__5(v_fst_1107_);
v___x_1126_ = lean_box(v_result_1125_);
v___x_1127_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1127_, 0, v___x_1126_);
v___x_1128_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_1088_);
lean_inc_ref(v___x_1127_);
lean_inc(v_cls_1086_);
v_data_1129_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1129_, 0, v_cls_1086_);
lean_ctor_set(v_data_1129_, 1, v___x_1127_);
lean_ctor_set(v_data_1129_, 2, v_tag_1088_);
lean_ctor_set_float(v_data_1129_, sizeof(void*)*3, v___x_1128_);
lean_ctor_set_float(v_data_1129_, sizeof(void*)*3 + 8, v___x_1128_);
lean_ctor_set_uint8(v_data_1129_, sizeof(void*)*3 + 16, v_collapsed_1087_);
if (v___x_1121_ == 0)
{
lean_dec_ref_known(v___x_1127_, 1);
lean_dec(v_snd_1119_);
lean_dec(v_fst_1118_);
lean_dec_ref(v_tag_1088_);
lean_dec(v_cls_1086_);
v___y_1110_ = v_a_1124_;
v___y_1111_ = v___y_1123_;
v_data_1112_ = v_data_1129_;
goto v___jp_1109_;
}
else
{
lean_object* v_data_1130_; double v___x_1131_; double v___x_1132_; 
lean_dec_ref_known(v_data_1129_, 3);
v_data_1130_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1130_, 0, v_cls_1086_);
lean_ctor_set(v_data_1130_, 1, v___x_1127_);
lean_ctor_set(v_data_1130_, 2, v_tag_1088_);
v___x_1131_ = lean_unbox_float(v_fst_1118_);
lean_dec(v_fst_1118_);
lean_ctor_set_float(v_data_1130_, sizeof(void*)*3, v___x_1131_);
v___x_1132_ = lean_unbox_float(v_snd_1119_);
lean_dec(v_snd_1119_);
lean_ctor_set_float(v_data_1130_, sizeof(void*)*3 + 8, v___x_1132_);
lean_ctor_set_uint8(v_data_1130_, sizeof(void*)*3 + 16, v_collapsed_1087_);
v___y_1110_ = v_a_1124_;
v___y_1111_ = v___y_1123_;
v_data_1112_ = v_data_1130_;
goto v___jp_1109_;
}
}
v___jp_1133_:
{
lean_object* v_ref_1134_; lean_object* v___x_1135_; 
v_ref_1134_ = lean_ctor_get(v___y_1104_, 2);
lean_inc(v___y_1105_);
lean_inc_ref(v___y_1104_);
lean_inc(v___y_1103_);
lean_inc_ref(v___y_1102_);
lean_inc(v___y_1101_);
lean_inc_ref(v___y_1100_);
lean_inc(v___y_1099_);
lean_inc_ref(v___y_1098_);
lean_inc(v___y_1097_);
lean_inc(v___y_1096_);
lean_inc_ref(v___y_1095_);
lean_inc(v___y_1094_);
lean_inc(v_fst_1107_);
v___x_1135_ = lean_apply_14(v_msg_1092_, v_fst_1107_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_, v___y_1104_, v___y_1105_, lean_box(0));
if (lean_ptr_tag(v___x_1135_) == 0)
{
lean_object* v_a_1136_; 
v_a_1136_ = lean_ctor_get(v___x_1135_, 0);
lean_inc(v_a_1136_);
lean_dec_ref_known(v___x_1135_, 1);
v___y_1123_ = v_ref_1134_;
v_a_1124_ = v_a_1136_;
goto v___jp_1122_;
}
else
{
lean_object* v___x_1137_; 
lean_dec_ref_known(v___x_1135_, 1);
v___x_1137_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3___closed__1);
v___y_1123_ = v_ref_1134_;
v_a_1124_ = v___x_1137_;
goto v___jp_1122_;
}
}
v___jp_1138_:
{
if (v_clsEnabled_1090_ == 0)
{
if (v___y_1139_ == 0)
{
lean_object* v___x_1140_; lean_object* v_traceState_1141_; lean_object* v_env_1142_; lean_object* v_nextMacroScope_1143_; lean_object* v_ngen_1144_; lean_object* v_auxDeclNGen_1145_; lean_object* v_cache_1146_; lean_object* v_recordedDeps_1147_; lean_object* v_messages_1148_; lean_object* v_infoState_1149_; lean_object* v_snapshotTasks_1150_; lean_object* v___x_1152_; uint8_t v_isShared_1153_; uint8_t v_isSharedCheck_1170_; 
lean_dec(v_snd_1119_);
lean_dec(v_fst_1118_);
lean_dec_ref(v_msg_1092_);
lean_dec_ref(v_tag_1088_);
lean_dec(v_cls_1086_);
v___x_1140_ = lean_st_ref_take(v___y_1105_);
v_traceState_1141_ = lean_ctor_get(v___x_1140_, 4);
v_env_1142_ = lean_ctor_get(v___x_1140_, 0);
v_nextMacroScope_1143_ = lean_ctor_get(v___x_1140_, 1);
v_ngen_1144_ = lean_ctor_get(v___x_1140_, 2);
v_auxDeclNGen_1145_ = lean_ctor_get(v___x_1140_, 3);
v_cache_1146_ = lean_ctor_get(v___x_1140_, 5);
v_recordedDeps_1147_ = lean_ctor_get(v___x_1140_, 6);
v_messages_1148_ = lean_ctor_get(v___x_1140_, 7);
v_infoState_1149_ = lean_ctor_get(v___x_1140_, 8);
v_snapshotTasks_1150_ = lean_ctor_get(v___x_1140_, 9);
v_isSharedCheck_1170_ = !lean_is_exclusive(v___x_1140_);
if (v_isSharedCheck_1170_ == 0)
{
v___x_1152_ = v___x_1140_;
v_isShared_1153_ = v_isSharedCheck_1170_;
goto v_resetjp_1151_;
}
else
{
lean_inc(v_snapshotTasks_1150_);
lean_inc(v_infoState_1149_);
lean_inc(v_messages_1148_);
lean_inc(v_recordedDeps_1147_);
lean_inc(v_cache_1146_);
lean_inc(v_traceState_1141_);
lean_inc(v_auxDeclNGen_1145_);
lean_inc(v_ngen_1144_);
lean_inc(v_nextMacroScope_1143_);
lean_inc(v_env_1142_);
lean_dec(v___x_1140_);
v___x_1152_ = lean_box(0);
v_isShared_1153_ = v_isSharedCheck_1170_;
goto v_resetjp_1151_;
}
v_resetjp_1151_:
{
uint64_t v_tid_1154_; lean_object* v_traces_1155_; lean_object* v___x_1157_; uint8_t v_isShared_1158_; uint8_t v_isSharedCheck_1169_; 
v_tid_1154_ = lean_ctor_get_uint64(v_traceState_1141_, sizeof(void*)*1);
v_traces_1155_ = lean_ctor_get(v_traceState_1141_, 0);
v_isSharedCheck_1169_ = !lean_is_exclusive(v_traceState_1141_);
if (v_isSharedCheck_1169_ == 0)
{
v___x_1157_ = v_traceState_1141_;
v_isShared_1158_ = v_isSharedCheck_1169_;
goto v_resetjp_1156_;
}
else
{
lean_inc(v_traces_1155_);
lean_dec(v_traceState_1141_);
v___x_1157_ = lean_box(0);
v_isShared_1158_ = v_isSharedCheck_1169_;
goto v_resetjp_1156_;
}
v_resetjp_1156_:
{
lean_object* v___x_1159_; lean_object* v___x_1161_; 
v___x_1159_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_1091_, v_traces_1155_);
lean_dec_ref(v_traces_1155_);
if (v_isShared_1158_ == 0)
{
lean_ctor_set(v___x_1157_, 0, v___x_1159_);
v___x_1161_ = v___x_1157_;
goto v_reusejp_1160_;
}
else
{
lean_object* v_reuseFailAlloc_1168_; 
v_reuseFailAlloc_1168_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1168_, 0, v___x_1159_);
lean_ctor_set_uint64(v_reuseFailAlloc_1168_, sizeof(void*)*1, v_tid_1154_);
v___x_1161_ = v_reuseFailAlloc_1168_;
goto v_reusejp_1160_;
}
v_reusejp_1160_:
{
lean_object* v___x_1163_; 
if (v_isShared_1153_ == 0)
{
lean_ctor_set(v___x_1152_, 4, v___x_1161_);
v___x_1163_ = v___x_1152_;
goto v_reusejp_1162_;
}
else
{
lean_object* v_reuseFailAlloc_1167_; 
v_reuseFailAlloc_1167_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1167_, 0, v_env_1142_);
lean_ctor_set(v_reuseFailAlloc_1167_, 1, v_nextMacroScope_1143_);
lean_ctor_set(v_reuseFailAlloc_1167_, 2, v_ngen_1144_);
lean_ctor_set(v_reuseFailAlloc_1167_, 3, v_auxDeclNGen_1145_);
lean_ctor_set(v_reuseFailAlloc_1167_, 4, v___x_1161_);
lean_ctor_set(v_reuseFailAlloc_1167_, 5, v_cache_1146_);
lean_ctor_set(v_reuseFailAlloc_1167_, 6, v_recordedDeps_1147_);
lean_ctor_set(v_reuseFailAlloc_1167_, 7, v_messages_1148_);
lean_ctor_set(v_reuseFailAlloc_1167_, 8, v_infoState_1149_);
lean_ctor_set(v_reuseFailAlloc_1167_, 9, v_snapshotTasks_1150_);
v___x_1163_ = v_reuseFailAlloc_1167_;
goto v_reusejp_1162_;
}
v_reusejp_1162_:
{
lean_object* v___x_1164_; lean_object* v___y_1165_; uint8_t v___y_1166_; 
v___x_1164_ = lean_st_ref_put(v___y_1105_, v___x_1163_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__4___redArg(v_fst_1107_);
v___y_1165_ = _res.v0;
v___y_1166_ = _res.v1;
}
lean_dec(v_fst_1107_);
struct lean_results_1 _res = {v___y_1165_, v___y_1166_};
return _res;
}
}
}
}
}
else
{
goto v___jp_1133_;
}
}
else
{
goto v___jp_1133_;
}
}
v___jp_1171_:
{
double v___x_1173_; double v___x_1174_; double v___x_1175_; uint8_t v___x_1176_; 
v___x_1173_ = lean_unbox_float(v_snd_1119_);
v___x_1174_ = lean_unbox_float(v_fst_1118_);
v___x_1175_ = lean_float_sub(v___x_1173_, v___x_1174_);
v___x_1176_ = lean_float_decLt(v___y_1172_, v___x_1175_);
v___y_1139_ = v___x_1176_;
goto v___jp_1138_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3___boxed(lean_object** _args){
lean_object* v_cls_1187_ = _args[0];
lean_object* v_collapsed_1188_ = _args[1];
lean_object* v_tag_1189_ = _args[2];
lean_object* v_opts_1190_ = _args[3];
lean_object* v_clsEnabled_1191_ = _args[4];
lean_object* v_oldTraces_1192_ = _args[5];
lean_object* v_msg_1193_ = _args[6];
lean_object* v_resStartStop_1194_ = _args[7];
lean_object* v___y_1195_ = _args[8];
lean_object* v___y_1196_ = _args[9];
lean_object* v___y_1197_ = _args[10];
lean_object* v___y_1198_ = _args[11];
lean_object* v___y_1199_ = _args[12];
lean_object* v___y_1200_ = _args[13];
lean_object* v___y_1201_ = _args[14];
lean_object* v___y_1202_ = _args[15];
lean_object* v___y_1203_ = _args[16];
lean_object* v___y_1204_ = _args[17];
lean_object* v___y_1205_ = _args[18];
lean_object* v___y_1206_ = _args[19];
lean_object* v___y_1207_ = _args[20];
_start:
{
uint8_t v_collapsed_boxed_1208_; uint8_t v_clsEnabled_boxed_1209_; lean_object* v_res_1210_; 
v_collapsed_boxed_1208_ = lean_unbox(v_collapsed_1188_);
v_clsEnabled_boxed_1209_ = lean_unbox(v_clsEnabled_1191_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3(v_cls_1187_, v_collapsed_boxed_1208_, v_tag_1189_, v_opts_1190_, v_clsEnabled_boxed_1209_, v_oldTraces_1192_, v_msg_1193_, v_resStartStop_1194_, v___y_1195_, v___y_1196_, v___y_1197_, v___y_1198_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_, v___y_1206_);
v_res_1210_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1210_, 0, _res.v0);
}
lean_dec(v___y_1206_);
lean_dec_ref(v___y_1205_);
lean_dec(v___y_1204_);
lean_dec_ref(v___y_1203_);
lean_dec(v___y_1202_);
lean_dec_ref(v___y_1201_);
lean_dec(v___y_1200_);
lean_dec_ref(v___y_1199_);
lean_dec(v___y_1198_);
lean_dec(v___y_1197_);
lean_dec_ref(v___y_1196_);
lean_dec(v___y_1195_);
lean_dec_ref(v_opts_1190_);
return v_res_1210_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__1___closed__3(void){
_start:
{
lean_object* v___x_1215_; lean_object* v___x_1216_; 
v___x_1215_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__1___closed__2));
v___x_1216_ = l_Lean_stringToMessageData(v___x_1215_);
return v___x_1216_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__1(lean_object* v_unsatProver_1217_, lean_object* v_g_1218_, lean_object* v_cls_1219_, uint8_t v___x_1220_, lean_object* v___x_1221_, lean_object* v___f_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_){
_start:
{
lean_object* v_toCold_1236_; lean_object* v_options_1237_; lean_object* v_inheritedTraceOptions_1238_; uint8_t v_hasTrace_1239_; lean_object* v___y_1241_; 
v_toCold_1236_ = lean_ctor_get(v___y_1233_, 0);
v_options_1237_ = lean_ctor_get(v_toCold_1236_, 2);
v_inheritedTraceOptions_1238_ = lean_ctor_get(v_toCold_1236_, 11);
v_hasTrace_1239_ = lean_ctor_get_uint8(v_options_1237_, sizeof(void*)*1);
if (v_hasTrace_1239_ == 0)
{
lean_object* v___x_1268_; 
lean_dec_ref(v___f_1222_);
lean_dec_ref(v___x_1221_);
lean_inc(v_g_1218_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_reflectBV(v_g_1218_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_);
v___x_1268_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1268_, 0, _res.v0);
}
v___y_1241_ = v___x_1268_;
goto v___jp_1240_;
}
else
{
lean_object* v___x_1269_; lean_object* v___x_1270_; uint8_t v___x_1271_; lean_object* v___y_1273_; lean_object* v___y_1274_; lean_object* v_a_1275_; lean_object* v___y_1288_; lean_object* v___y_1289_; lean_object* v_a_1290_; 
v___x_1269_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__1___closed__1));
lean_inc(v_cls_1219_);
v___x_1270_ = l_Lean_Name_append(v___x_1269_, v_cls_1219_);
v___x_1271_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1238_, v_options_1237_, v___x_1270_);
lean_dec(v___x_1270_);
if (v___x_1271_ == 0)
{
lean_object* v___x_1314_; uint8_t v___x_1315_; 
v___x_1314_ = l_Lean_trace_profiler;
v___x_1315_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__2(v_options_1237_, v___x_1314_);
if (v___x_1315_ == 0)
{
lean_object* v___x_1316_; 
lean_dec_ref(v___f_1222_);
lean_dec_ref(v___x_1221_);
lean_inc(v_g_1218_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_reflectBV(v_g_1218_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_);
v___x_1316_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1316_, 0, _res.v0);
}
v___y_1241_ = v___x_1316_;
goto v___jp_1240_;
}
else
{
goto v___jp_1299_;
}
}
else
{
goto v___jp_1299_;
}
v___jp_1272_:
{
lean_object* v___x_1276_; double v___x_1277_; double v___x_1278_; double v___x_1279_; double v___x_1280_; double v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; 
v___x_1276_ = lean_io_mono_nanos_now();
v___x_1277_ = lean_float_of_nat(v___y_1274_);
lean_dec(v___y_1274_);
v___x_1278_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1279_ = lean_float_div(v___x_1277_, v___x_1278_);
v___x_1280_ = lean_float_of_nat(v___x_1276_);
lean_dec(v___x_1276_);
v___x_1281_ = lean_float_div(v___x_1280_, v___x_1278_);
v___x_1282_ = lean_box_float(v___x_1279_);
v___x_1283_ = lean_box_float(v___x_1281_);
v___x_1284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1284_, 0, v___x_1282_);
lean_ctor_set(v___x_1284_, 1, v___x_1283_);
v___x_1285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1285_, 0, v_a_1275_);
lean_ctor_set(v___x_1285_, 1, v___x_1284_);
lean_inc(v_cls_1219_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3(v_cls_1219_, v___x_1220_, v___x_1221_, v_options_1237_, v___x_1271_, v___y_1273_, v___f_1222_, v___x_1285_, v___y_1223_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_);
v___x_1286_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1286_, 0, _res.v0);
}
v___y_1241_ = v___x_1286_;
goto v___jp_1240_;
}
v___jp_1287_:
{
lean_object* v___x_1291_; double v___x_1292_; double v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; 
v___x_1291_ = lean_io_get_num_heartbeats();
v___x_1292_ = lean_float_of_nat(v___y_1289_);
lean_dec(v___y_1289_);
v___x_1293_ = lean_float_of_nat(v___x_1291_);
lean_dec(v___x_1291_);
v___x_1294_ = lean_box_float(v___x_1292_);
v___x_1295_ = lean_box_float(v___x_1293_);
v___x_1296_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1296_, 0, v___x_1294_);
lean_ctor_set(v___x_1296_, 1, v___x_1295_);
v___x_1297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1297_, 0, v_a_1290_);
lean_ctor_set(v___x_1297_, 1, v___x_1296_);
lean_inc(v_cls_1219_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3(v_cls_1219_, v___x_1220_, v___x_1221_, v_options_1237_, v___x_1271_, v___y_1288_, v___f_1222_, v___x_1297_, v___y_1223_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_);
v___x_1298_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1298_, 0, _res.v0);
}
v___y_1241_ = v___x_1298_;
goto v___jp_1240_;
}
v___jp_1299_:
{
lean_object* v___y_1300_; uint8_t v___y_1301_; lean_object* v___x_1302_; uint8_t v___x_1303_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__1___redArg(v___y_1234_);
v___y_1300_ = _res.v0;
v___y_1301_ = _res.v1;
}
v___x_1302_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1303_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__2(v_options_1237_, v___x_1302_);
if (v___x_1303_ == 0)
{
lean_object* v___x_1304_; lean_object* v___y_1305_; uint8_t v___y_1306_; 
v___x_1304_ = lean_io_mono_nanos_now();
lean_inc(v_g_1218_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_reflectBV(v_g_1218_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_);
v___y_1305_ = _res.v0;
v___y_1306_ = _res.v1;
}
if (v___y_1306_ == 0)
{
lean_object* v___x_1307_; 
v___x_1307_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1307_, 0, v___y_1305_);
v___y_1273_ = v___y_1300_;
v___y_1274_ = v___x_1304_;
v_a_1275_ = v___x_1307_;
goto v___jp_1272_;
}
else
{
lean_object* v___x_1308_; 
v___x_1308_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1308_, 0, v___y_1305_);
v___y_1273_ = v___y_1300_;
v___y_1274_ = v___x_1304_;
v_a_1275_ = v___x_1308_;
goto v___jp_1272_;
}
}
else
{
lean_object* v___x_1309_; lean_object* v___y_1310_; uint8_t v___y_1311_; 
v___x_1309_ = lean_io_get_num_heartbeats();
lean_inc(v_g_1218_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_reflectBV(v_g_1218_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_);
v___y_1310_ = _res.v0;
v___y_1311_ = _res.v1;
}
if (v___y_1311_ == 0)
{
lean_object* v___x_1312_; 
v___x_1312_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1312_, 0, v___y_1310_);
v___y_1288_ = v___y_1300_;
v___y_1289_ = v___x_1309_;
v_a_1290_ = v___x_1312_;
goto v___jp_1287_;
}
else
{
lean_object* v___x_1313_; 
v___x_1313_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1313_, 0, v___y_1310_);
v___y_1288_ = v___y_1300_;
v___y_1289_ = v___x_1309_;
v_a_1290_ = v___x_1313_;
goto v___jp_1287_;
}
}
}
}
v___jp_1240_:
{
if (lean_ptr_tag(v___y_1241_) == 0)
{
if (v_hasTrace_1239_ == 0)
{
lean_object* v_a_1242_; lean_object* v___x_1243_; 
lean_dec(v_cls_1219_);
v_a_1242_ = lean_ctor_get(v___y_1241_, 0);
lean_inc(v_a_1242_);
lean_dec_ref_known(v___y_1241_, 1);
lean_inc(v___y_1234_);
lean_inc_ref(v___y_1233_);
lean_inc(v___y_1232_);
lean_inc_ref(v___y_1231_);
lean_inc(v___y_1230_);
lean_inc_ref(v___y_1229_);
lean_inc(v___y_1228_);
lean_inc_ref(v___y_1227_);
lean_inc(v___y_1226_);
lean_inc(v___y_1225_);
lean_inc_ref(v___y_1224_);
lean_inc(v___y_1223_);
v___x_1243_ = lean_apply_15(v_unsatProver_1217_, v_g_1218_, v_a_1242_, v___y_1223_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1243_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1243_);
lean_dec_ref(v___x_1243_);
return _res;
}
else
{
lean_object* v_a_1244_; lean_object* v___x_1246_; uint8_t v_isShared_1247_; uint8_t v_isSharedCheck_1265_; 
v_a_1244_ = lean_ctor_get(v___y_1241_, 0);
v_isSharedCheck_1265_ = !lean_is_exclusive(v___y_1241_);
if (v_isSharedCheck_1265_ == 0)
{
v___x_1246_ = v___y_1241_;
v_isShared_1247_ = v_isSharedCheck_1265_;
goto v_resetjp_1245_;
}
else
{
lean_inc(v_a_1244_);
lean_dec(v___y_1241_);
v___x_1246_ = lean_box(0);
v_isShared_1247_ = v_isSharedCheck_1265_;
goto v_resetjp_1245_;
}
v_resetjp_1245_:
{
lean_object* v___x_1248_; lean_object* v___x_1249_; uint8_t v___x_1250_; 
v___x_1248_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__1___closed__1));
lean_inc(v_cls_1219_);
v___x_1249_ = l_Lean_Name_append(v___x_1248_, v_cls_1219_);
v___x_1250_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1238_, v_options_1237_, v___x_1249_);
lean_dec(v___x_1249_);
if (v___x_1250_ == 0)
{
lean_object* v___x_1251_; 
lean_del_object(v___x_1246_);
lean_dec(v_cls_1219_);
lean_inc(v___y_1234_);
lean_inc_ref(v___y_1233_);
lean_inc(v___y_1232_);
lean_inc_ref(v___y_1231_);
lean_inc(v___y_1230_);
lean_inc_ref(v___y_1229_);
lean_inc(v___y_1228_);
lean_inc_ref(v___y_1227_);
lean_inc(v___y_1226_);
lean_inc(v___y_1225_);
lean_inc_ref(v___y_1224_);
lean_inc(v___y_1223_);
v___x_1251_ = lean_apply_15(v_unsatProver_1217_, v_g_1218_, v_a_1244_, v___y_1223_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1251_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1251_);
lean_dec_ref(v___x_1251_);
return _res;
}
else
{
lean_object* v_satExpr_1252_; lean_object* v_bvExpr_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1257_; 
v_satExpr_1252_ = lean_ctor_get(v_a_1244_, 0);
v_bvExpr_1253_ = lean_ctor_get(v_satExpr_1252_, 0);
v___x_1254_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__1___closed__3, &l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__1___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__1___closed__3);
lean_inc_ref(v_bvExpr_1253_);
v___x_1255_ = l_Std_Tactic_BVDecide_BVLogicalExpr_toString(v_bvExpr_1253_);
if (v_isShared_1247_ == 0)
{
lean_ctor_set_tag(v___x_1246_, 3);
lean_ctor_set(v___x_1246_, 0, v___x_1255_);
v___x_1257_ = v___x_1246_;
goto v_reusejp_1256_;
}
else
{
lean_object* v_reuseFailAlloc_1264_; 
v_reuseFailAlloc_1264_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1264_, 0, v___x_1255_);
v___x_1257_ = v_reuseFailAlloc_1264_;
goto v_reusejp_1256_;
}
v_reusejp_1256_:
{
lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___y_1260_; uint8_t v___y_1261_; 
v___x_1258_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1258_, 0, v___x_1257_);
v___x_1259_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1259_, 0, v___x_1254_);
lean_ctor_set(v___x_1259_, 1, v___x_1258_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__0___redArg(v_cls_1219_, v___x_1259_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_);
v___y_1260_ = _res.v0;
v___y_1261_ = _res.v1;
}
if (v___y_1261_ == 0)
{
lean_object* v___x_1262_; 
lean_dec(v___y_1260_);
lean_inc(v___y_1234_);
lean_inc_ref(v___y_1233_);
lean_inc(v___y_1232_);
lean_inc_ref(v___y_1231_);
lean_inc(v___y_1230_);
lean_inc_ref(v___y_1229_);
lean_inc(v___y_1228_);
lean_inc_ref(v___y_1227_);
lean_inc(v___y_1226_);
lean_inc(v___y_1225_);
lean_inc_ref(v___y_1224_);
lean_inc(v___y_1223_);
v___x_1262_ = lean_apply_15(v_unsatProver_1217_, v_g_1218_, v_a_1244_, v___y_1223_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1262_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1262_);
lean_dec_ref(v___x_1262_);
return _res;
}
else
{
uint8_t v_tag_1263_; 
lean_dec(v_a_1244_);
lean_dec(v_g_1218_);
lean_dec_ref(v_unsatProver_1217_);
v_tag_1263_ = 1;
struct lean_results_1 _res = {v___y_1260_, v_tag_1263_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v_a_1266_; uint8_t v_tag_1267_; 
lean_dec(v_cls_1219_);
lean_dec(v_g_1218_);
lean_dec_ref(v_unsatProver_1217_);
v_a_1266_ = lean_ctor_get(v___y_1241_, 0);
lean_inc(v_a_1266_);
lean_dec_ref_known(v___y_1241_, 1);
v_tag_1267_ = 1;
struct lean_results_1 _res = {v_a_1266_, v_tag_1267_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__1___boxed(lean_object** _args){
lean_object* v_unsatProver_1317_ = _args[0];
lean_object* v_g_1318_ = _args[1];
lean_object* v_cls_1319_ = _args[2];
lean_object* v___x_1320_ = _args[3];
lean_object* v___x_1321_ = _args[4];
lean_object* v___f_1322_ = _args[5];
lean_object* v___y_1323_ = _args[6];
lean_object* v___y_1324_ = _args[7];
lean_object* v___y_1325_ = _args[8];
lean_object* v___y_1326_ = _args[9];
lean_object* v___y_1327_ = _args[10];
lean_object* v___y_1328_ = _args[11];
lean_object* v___y_1329_ = _args[12];
lean_object* v___y_1330_ = _args[13];
lean_object* v___y_1331_ = _args[14];
lean_object* v___y_1332_ = _args[15];
lean_object* v___y_1333_ = _args[16];
lean_object* v___y_1334_ = _args[17];
lean_object* v___y_1335_ = _args[18];
_start:
{
uint8_t v___x_56276__boxed_1336_; lean_object* v_res_1337_; 
v___x_56276__boxed_1336_ = lean_unbox(v___x_1320_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__1(v_unsatProver_1317_, v_g_1318_, v_cls_1319_, v___x_56276__boxed_1336_, v___x_1321_, v___f_1322_, v___y_1323_, v___y_1324_, v___y_1325_, v___y_1326_, v___y_1327_, v___y_1328_, v___y_1329_, v___y_1330_, v___y_1331_, v___y_1332_, v___y_1333_, v___y_1334_);
v_res_1337_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1337_, 0, _res.v0);
}
lean_dec(v___y_1334_);
lean_dec_ref(v___y_1333_);
lean_dec(v___y_1332_);
lean_dec_ref(v___y_1331_);
lean_dec(v___y_1330_);
lean_dec_ref(v___y_1329_);
lean_dec(v___y_1328_);
lean_dec_ref(v___y_1327_);
lean_dec(v___y_1326_);
lean_dec(v___y_1325_);
lean_dec_ref(v___y_1324_);
lean_dec(v___y_1323_);
return v_res_1337_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg(lean_object* v_g_1346_, lean_object* v_unsatProver_1347_, lean_object* v_a_1348_, lean_object* v_a_1349_, lean_object* v_a_1350_, lean_object* v_a_1351_, lean_object* v_a_1352_, lean_object* v_a_1353_, lean_object* v_a_1354_, lean_object* v_a_1355_, lean_object* v_a_1356_, lean_object* v_a_1357_, lean_object* v_a_1358_){
_start:
{
lean_object* v___f_1360_; lean_object* v_cls_1361_; uint8_t v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___f_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___y_1368_; uint8_t v___y_1369_; 
v___f_1360_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___closed__0));
v_cls_1361_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___closed__4));
v___x_1362_ = 1;
v___x_1363_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__0___redArg___closed__0));
v___x_1364_ = lean_box(v___x_1362_);
lean_inc(v_g_1346_);
v___f_1365_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___lam__1___boxed), 19, 6);
lean_closure_set(v___f_1365_, 0, v_unsatProver_1347_);
lean_closure_set(v___f_1365_, 1, v_g_1346_);
lean_closure_set(v___f_1365_, 2, v_cls_1361_);
lean_closure_set(v___f_1365_, 3, v___x_1364_);
lean_closure_set(v___f_1365_, 4, v___x_1363_);
lean_closure_set(v___f_1365_, 5, v___f_1360_);
v___x_1366_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__4___boxed), 16, 3);
lean_closure_set(v___x_1366_, 0, lean_box(0));
lean_closure_set(v___x_1366_, 1, v_g_1346_);
lean_closure_set(v___x_1366_, 2, v___f_1365_);
v___x_1367_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__4, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_reflectBV_spec__1___closed__4);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_LemmaM_run___redArg(v___x_1366_, v___x_1367_, v_a_1348_, v_a_1349_, v_a_1350_, v_a_1351_, v_a_1352_, v_a_1353_, v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_);
v___y_1368_ = _res.v0;
v___y_1369_ = _res.v1;
}
if (v___y_1369_ == 0)
{
lean_object* v_fst_1370_; uint8_t v_tag_1371_; 
v_fst_1370_ = lean_ctor_get(v___y_1368_, 0);
lean_inc(v_fst_1370_);
lean_dec(v___y_1368_);
v_tag_1371_ = 0;
struct lean_results_1 _res = {v_fst_1370_, v_tag_1371_};
return _res;
}
else
{
uint8_t v_tag_1372_; 
v_tag_1372_ = 1;
struct lean_results_1 _res = {v___y_1368_, v_tag_1372_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg___boxed(lean_object* v_g_1373_, lean_object* v_unsatProver_1374_, lean_object* v_a_1375_, lean_object* v_a_1376_, lean_object* v_a_1377_, lean_object* v_a_1378_, lean_object* v_a_1379_, lean_object* v_a_1380_, lean_object* v_a_1381_, lean_object* v_a_1382_, lean_object* v_a_1383_, lean_object* v_a_1384_, lean_object* v_a_1385_, lean_object* v_a_1386_){
_start:
{
lean_object* v_res_1387_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg(v_g_1373_, v_unsatProver_1374_, v_a_1375_, v_a_1376_, v_a_1377_, v_a_1378_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_, v_a_1383_, v_a_1384_, v_a_1385_);
v_res_1387_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1387_, 0, _res.v0);
}
lean_dec(v_a_1385_);
lean_dec_ref(v_a_1384_);
lean_dec(v_a_1383_);
lean_dec_ref(v_a_1382_);
lean_dec(v_a_1381_);
lean_dec_ref(v_a_1380_);
lean_dec(v_a_1379_);
lean_dec_ref(v_a_1378_);
lean_dec(v_a_1377_);
lean_dec(v_a_1376_);
lean_dec_ref(v_a_1375_);
return v_res_1387_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection(lean_object* v_00_u03b1_1388_, lean_object* v_g_1389_, lean_object* v_unsatProver_1390_, lean_object* v_a_1391_, lean_object* v_a_1392_, lean_object* v_a_1393_, lean_object* v_a_1394_, lean_object* v_a_1395_, lean_object* v_a_1396_, lean_object* v_a_1397_, lean_object* v_a_1398_, lean_object* v_a_1399_, lean_object* v_a_1400_, lean_object* v_a_1401_){
_start:
{
return l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___redArg(v_g_1389_, v_unsatProver_1390_, v_a_1391_, v_a_1392_, v_a_1393_, v_a_1394_, v_a_1395_, v_a_1396_, v_a_1397_, v_a_1398_, v_a_1399_, v_a_1400_, v_a_1401_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection___boxed(lean_object* v_00_u03b1_1405_, lean_object* v_g_1406_, lean_object* v_unsatProver_1407_, lean_object* v_a_1408_, lean_object* v_a_1409_, lean_object* v_a_1410_, lean_object* v_a_1411_, lean_object* v_a_1412_, lean_object* v_a_1413_, lean_object* v_a_1414_, lean_object* v_a_1415_, lean_object* v_a_1416_, lean_object* v_a_1417_, lean_object* v_a_1418_, lean_object* v_a_1419_){
_start:
{
lean_object* v_res_1420_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_closeWithBVReflection(v_00_u03b1_1405_, v_g_1406_, v_unsatProver_1407_, v_a_1408_, v_a_1409_, v_a_1410_, v_a_1411_, v_a_1412_, v_a_1413_, v_a_1414_, v_a_1415_, v_a_1416_, v_a_1417_, v_a_1418_);
v_res_1420_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1420_, 0, _res.v0);
}
lean_dec(v_a_1418_);
lean_dec_ref(v_a_1417_);
lean_dec(v_a_1416_);
lean_dec_ref(v_a_1415_);
lean_dec(v_a_1414_);
lean_dec_ref(v_a_1413_);
lean_dec(v_a_1412_);
lean_dec_ref(v_a_1411_);
lean_dec(v_a_1410_);
lean_dec(v_a_1409_);
lean_dec_ref(v_a_1408_);
return v_res_1420_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__0(lean_object* v_cls_1421_, lean_object* v_msg_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__0___redArg(v_cls_1421_, v_msg_1422_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__0___boxed(lean_object* v_cls_1438_, lean_object* v_msg_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_){
_start:
{
lean_object* v_res_1453_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__0(v_cls_1438_, v_msg_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_, v___y_1444_, v___y_1445_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_, v___y_1450_, v___y_1451_);
v_res_1453_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1453_, 0, _res.v0);
}
lean_dec(v___y_1451_);
lean_dec_ref(v___y_1450_);
lean_dec(v___y_1449_);
lean_dec_ref(v___y_1448_);
lean_dec(v___y_1447_);
lean_dec_ref(v___y_1446_);
lean_dec(v___y_1445_);
lean_dec_ref(v___y_1444_);
lean_dec(v___y_1443_);
lean_dec(v___y_1442_);
lean_dec_ref(v___y_1441_);
lean_dec(v___y_1440_);
return v_res_1453_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__4(lean_object* v_00_u03b1_1454_, lean_object* v_x_1455_, lean_object* v___y_1456_, lean_object* v___y_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__4___redArg(v_x_1455_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__4___boxed(lean_object* v_00_u03b1_1471_, lean_object* v_x_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_){
_start:
{
lean_object* v_res_1486_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__4(v_00_u03b1_1471_, v_x_1472_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_, v___y_1477_, v___y_1478_, v___y_1479_, v___y_1480_, v___y_1481_, v___y_1482_, v___y_1483_, v___y_1484_);
v_res_1486_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1486_, 0, _res.v0);
}
lean_dec(v___y_1484_);
lean_dec_ref(v___y_1483_);
lean_dec(v___y_1482_);
lean_dec_ref(v___y_1481_);
lean_dec(v___y_1480_);
lean_dec_ref(v___y_1479_);
lean_dec(v___y_1478_);
lean_dec_ref(v___y_1477_);
lean_dec(v___y_1476_);
lean_dec(v___y_1475_);
lean_dec_ref(v___y_1474_);
lean_dec(v___y_1473_);
lean_dec_ref(v_x_1472_);
return v_res_1486_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__3(lean_object* v_oldTraces_1487_, lean_object* v_data_1488_, lean_object* v_ref_1489_, lean_object* v_msg_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__3___redArg(v_oldTraces_1487_, v_data_1488_, v_ref_1489_, v_msg_1490_, v___y_1499_, v___y_1500_, v___y_1501_, v___y_1502_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__3___boxed(lean_object** _args){
lean_object* v_oldTraces_1506_ = _args[0];
lean_object* v_data_1507_ = _args[1];
lean_object* v_ref_1508_ = _args[2];
lean_object* v_msg_1509_ = _args[3];
lean_object* v___y_1510_ = _args[4];
lean_object* v___y_1511_ = _args[5];
lean_object* v___y_1512_ = _args[6];
lean_object* v___y_1513_ = _args[7];
lean_object* v___y_1514_ = _args[8];
lean_object* v___y_1515_ = _args[9];
lean_object* v___y_1516_ = _args[10];
lean_object* v___y_1517_ = _args[11];
lean_object* v___y_1518_ = _args[12];
lean_object* v___y_1519_ = _args[13];
lean_object* v___y_1520_ = _args[14];
lean_object* v___y_1521_ = _args[15];
lean_object* v___y_1522_ = _args[16];
_start:
{
lean_object* v_res_1523_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_closeWithBVReflection_spec__3_spec__3(v_oldTraces_1506_, v_data_1507_, v_ref_1508_, v_msg_1509_, v___y_1510_, v___y_1511_, v___y_1512_, v___y_1513_, v___y_1514_, v___y_1515_, v___y_1516_, v___y_1517_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_);
v_res_1523_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1523_, 0, _res.v0);
}
lean_dec(v___y_1521_);
lean_dec_ref(v___y_1520_);
lean_dec(v___y_1519_);
lean_dec_ref(v___y_1518_);
lean_dec(v___y_1517_);
lean_dec_ref(v___y_1516_);
lean_dec(v___y_1515_);
lean_dec_ref(v___y_1514_);
lean_dec(v___y_1513_);
lean_dec(v___y_1512_);
lean_dec_ref(v___y_1511_);
lean_dec(v___y_1510_);
return v_res_1523_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Reflect(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Counterexample(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_LRAT_Cert(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Util(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Reflect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Counterexample(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_LRAT_Cert(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_BVDecide_Prover_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Reflect(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Counterexample(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_LRAT_Cert(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Util(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_BVDecide_Prover_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_BVDecide_Reflect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Counterexample(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_LRAT_Cert(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_BVDecide_Prover_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_BVDecide_Prover_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
