// Lean compiler output
// Module: Lean.Meta.Tactic.BVDecide.Prover.Cegar.Lemmas
// Imports: public import Lean.Meta.Tactic.BVDecide.Prover.Cegar.Basic import Lean.Meta.Tactic.BVDecide.Normalize import Lean.Meta.Tactic.Grind.Main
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_SatAtBVLogical_and___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
struct lean_results_1 l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_LemmaM_resetLemmas___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_SatAtBVLogical_of(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_LemmaM_getLemmas___redArg(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_TacticContext_preProcessContext(lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessContext_new(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_mono_nanos_now();
lean_object* lean_io_get_num_heartbeats();
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_solved_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_solved_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_solved_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_solved_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_newHyps_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_newHyps_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_newHyps_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_newHyps_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_none_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_none_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_none_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_none_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__6___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "bv_decide"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "True"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(78, 21, 103, 131, 118, 13, 187, 164)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Failed to reify CEGAR lemma "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___closed__3_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___boxed(lean_object**);
static const lean_array_object l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0___boxed(lean_object**);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Processing new lemmas"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__11(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__11___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8_spec__9(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__10(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__10___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___boxed(lean_object**);
static const lean_array_object l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__0_value),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__0_value)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__3;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__4;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__6;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__7;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8;
static const lean_array_object l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__9 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__9_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10;
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2___boxed, .m_arity = 16, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__11 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__11_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__12 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__12_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__13 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__13_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "bv"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__14 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__14_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__12_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__15_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__15_value_aux_0),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__13_value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__15_value_aux_1),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__14_value),LEAN_SCALAR_PTR_LITERAL(139, 41, 106, 94, 234, 34, 111, 146)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__15 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__15_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__16 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__16_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__17 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__17_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__17_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__18 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__18_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__19;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_ctorIdx___impl(uint8_t v_x_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_box(v_x_1_);
v___x_3_ = lean_obj_tag_nat(v___x_2_);
lean_dec(v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_ctorIdx___impl___boxed(lean_object* v_x_4_){
_start:
{
uint8_t v_x_4__boxed_5_; lean_object* v_res_6_; 
v_x_4__boxed_5_ = lean_unbox(v_x_4_);
v_res_6_ = l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_ctorIdx___impl(v_x_4__boxed_5_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_ctorElim___redArg(lean_object* v_k_7_){
_start:
{
lean_inc(v_k_7_);
return v_k_7_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_ctorElim___redArg___boxed(lean_object* v_k_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_ctorElim___redArg(v_k_8_);
lean_dec(v_k_8_);
return v_res_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_ctorElim(lean_object* v_motive_10_, lean_object* v_ctorIdx_11_, uint8_t v_t_12_, lean_object* v_h_13_, lean_object* v_k_14_){
_start:
{
lean_inc(v_k_14_);
return v_k_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
uint8_t v_t_boxed_20_; lean_object* v_res_21_; 
v_t_boxed_20_ = lean_unbox(v_t_17_);
v_res_21_ = l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_boxed_20_, v_h_18_, v_k_19_);
lean_dec(v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_21_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_solved_elim___redArg(lean_object* v_solved_22_){
_start:
{
lean_inc(v_solved_22_);
return v_solved_22_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_solved_elim___redArg___boxed(lean_object* v_solved_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_solved_elim___redArg(v_solved_23_);
lean_dec(v_solved_23_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_solved_elim(lean_object* v_motive_25_, uint8_t v_t_26_, lean_object* v_h_27_, lean_object* v_solved_28_){
_start:
{
lean_inc(v_solved_28_);
return v_solved_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_solved_elim___boxed(lean_object* v_motive_29_, lean_object* v_t_30_, lean_object* v_h_31_, lean_object* v_solved_32_){
_start:
{
uint8_t v_t_boxed_33_; lean_object* v_res_34_; 
v_t_boxed_33_ = lean_unbox(v_t_30_);
v_res_34_ = l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_solved_elim(v_motive_29_, v_t_boxed_33_, v_h_31_, v_solved_32_);
lean_dec(v_solved_32_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_newHyps_elim___redArg(lean_object* v_newHyps_35_){
_start:
{
lean_inc(v_newHyps_35_);
return v_newHyps_35_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_newHyps_elim___redArg___boxed(lean_object* v_newHyps_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_newHyps_elim___redArg(v_newHyps_36_);
lean_dec(v_newHyps_36_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_newHyps_elim(lean_object* v_motive_38_, uint8_t v_t_39_, lean_object* v_h_40_, lean_object* v_newHyps_41_){
_start:
{
lean_inc(v_newHyps_41_);
return v_newHyps_41_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_newHyps_elim___boxed(lean_object* v_motive_42_, lean_object* v_t_43_, lean_object* v_h_44_, lean_object* v_newHyps_45_){
_start:
{
uint8_t v_t_boxed_46_; lean_object* v_res_47_; 
v_t_boxed_46_ = lean_unbox(v_t_43_);
v_res_47_ = l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_newHyps_elim(v_motive_42_, v_t_boxed_46_, v_h_44_, v_newHyps_45_);
lean_dec(v_newHyps_45_);
return v_res_47_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_none_elim___redArg(lean_object* v_none_48_){
_start:
{
lean_inc(v_none_48_);
return v_none_48_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_none_elim___redArg___boxed(lean_object* v_none_49_){
_start:
{
lean_object* v_res_50_; 
v_res_50_ = l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_none_elim___redArg(v_none_49_);
lean_dec(v_none_49_);
return v_res_50_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_none_elim(lean_object* v_motive_51_, uint8_t v_t_52_, lean_object* v_h_53_, lean_object* v_none_54_){
_start:
{
lean_inc(v_none_54_);
return v_none_54_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_none_elim___boxed(lean_object* v_motive_55_, lean_object* v_t_56_, lean_object* v_h_57_, lean_object* v_none_58_){
_start:
{
uint8_t v_t_boxed_59_; lean_object* v_res_60_; 
v_t_boxed_59_ = lean_unbox(v_t_56_);
v_res_60_ = l_Lean_Meta_Tactic_BVDecide_ProcessHypResult_none_elim(v_motive_55_, v_t_boxed_59_, v_h_57_, v_none_58_);
lean_dec(v_none_58_);
return v_res_60_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; 
v___x_61_ = lean_unsigned_to_nat(32u);
v___x_62_ = lean_mk_empty_array_with_capacity(v___x_61_);
v___x_63_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_63_, 0, v___x_62_);
return v___x_63_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___redArg___closed__1(void){
_start:
{
size_t v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; 
v___x_64_ = ((size_t)5ULL);
v___x_65_ = lean_unsigned_to_nat(0u);
v___x_66_ = lean_unsigned_to_nat(32u);
v___x_67_ = lean_mk_empty_array_with_capacity(v___x_66_);
v___x_68_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___redArg___closed__0);
v___x_69_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_69_, 0, v___x_68_);
lean_ctor_set(v___x_69_, 1, v___x_67_);
lean_ctor_set(v___x_69_, 2, v___x_65_);
lean_ctor_set(v___x_69_, 3, v___x_65_);
lean_ctor_set_usize(v___x_69_, 4, v___x_64_);
return v___x_69_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___redArg(lean_object* v___y_70_){
_start:
{
lean_object* v___x_72_; lean_object* v_traceState_73_; lean_object* v_traces_74_; lean_object* v___x_75_; lean_object* v_traceState_76_; lean_object* v_env_77_; lean_object* v_nextMacroScope_78_; lean_object* v_ngen_79_; lean_object* v_auxDeclNGen_80_; lean_object* v_cache_81_; lean_object* v_recordedDeps_82_; lean_object* v_messages_83_; lean_object* v_infoState_84_; lean_object* v_snapshotTasks_85_; lean_object* v___x_87_; uint8_t v_isShared_88_; uint8_t v_isSharedCheck_104_; 
v___x_72_ = lean_st_ref_get(v___y_70_);
v_traceState_73_ = lean_ctor_get(v___x_72_, 4);
lean_inc_ref(v_traceState_73_);
lean_dec(v___x_72_);
v_traces_74_ = lean_ctor_get(v_traceState_73_, 0);
lean_inc_ref(v_traces_74_);
lean_dec_ref(v_traceState_73_);
v___x_75_ = lean_st_ref_take(v___y_70_);
v_traceState_76_ = lean_ctor_get(v___x_75_, 4);
v_env_77_ = lean_ctor_get(v___x_75_, 0);
v_nextMacroScope_78_ = lean_ctor_get(v___x_75_, 1);
v_ngen_79_ = lean_ctor_get(v___x_75_, 2);
v_auxDeclNGen_80_ = lean_ctor_get(v___x_75_, 3);
v_cache_81_ = lean_ctor_get(v___x_75_, 5);
v_recordedDeps_82_ = lean_ctor_get(v___x_75_, 6);
v_messages_83_ = lean_ctor_get(v___x_75_, 7);
v_infoState_84_ = lean_ctor_get(v___x_75_, 8);
v_snapshotTasks_85_ = lean_ctor_get(v___x_75_, 9);
v_isSharedCheck_104_ = !lean_is_exclusive(v___x_75_);
if (v_isSharedCheck_104_ == 0)
{
v___x_87_ = v___x_75_;
v_isShared_88_ = v_isSharedCheck_104_;
goto v_resetjp_86_;
}
else
{
lean_inc(v_snapshotTasks_85_);
lean_inc(v_infoState_84_);
lean_inc(v_messages_83_);
lean_inc(v_recordedDeps_82_);
lean_inc(v_cache_81_);
lean_inc(v_traceState_76_);
lean_inc(v_auxDeclNGen_80_);
lean_inc(v_ngen_79_);
lean_inc(v_nextMacroScope_78_);
lean_inc(v_env_77_);
lean_dec(v___x_75_);
v___x_87_ = lean_box(0);
v_isShared_88_ = v_isSharedCheck_104_;
goto v_resetjp_86_;
}
v_resetjp_86_:
{
uint64_t v_tid_89_; lean_object* v___x_91_; uint8_t v_isShared_92_; uint8_t v_isSharedCheck_102_; 
v_tid_89_ = lean_ctor_get_uint64(v_traceState_76_, sizeof(void*)*1);
v_isSharedCheck_102_ = !lean_is_exclusive(v_traceState_76_);
if (v_isSharedCheck_102_ == 0)
{
lean_object* v_unused_103_; 
v_unused_103_ = lean_ctor_get(v_traceState_76_, 0);
lean_dec(v_unused_103_);
v___x_91_ = v_traceState_76_;
v_isShared_92_ = v_isSharedCheck_102_;
goto v_resetjp_90_;
}
else
{
lean_dec(v_traceState_76_);
v___x_91_ = lean_box(0);
v_isShared_92_ = v_isSharedCheck_102_;
goto v_resetjp_90_;
}
v_resetjp_90_:
{
lean_object* v___x_93_; lean_object* v___x_95_; 
v___x_93_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___redArg___closed__1);
if (v_isShared_92_ == 0)
{
lean_ctor_set(v___x_91_, 0, v___x_93_);
v___x_95_ = v___x_91_;
goto v_reusejp_94_;
}
else
{
lean_object* v_reuseFailAlloc_101_; 
v_reuseFailAlloc_101_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_101_, 0, v___x_93_);
lean_ctor_set_uint64(v_reuseFailAlloc_101_, sizeof(void*)*1, v_tid_89_);
v___x_95_ = v_reuseFailAlloc_101_;
goto v_reusejp_94_;
}
v_reusejp_94_:
{
lean_object* v___x_97_; 
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 4, v___x_95_);
v___x_97_ = v___x_87_;
goto v_reusejp_96_;
}
else
{
lean_object* v_reuseFailAlloc_100_; 
v_reuseFailAlloc_100_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_100_, 0, v_env_77_);
lean_ctor_set(v_reuseFailAlloc_100_, 1, v_nextMacroScope_78_);
lean_ctor_set(v_reuseFailAlloc_100_, 2, v_ngen_79_);
lean_ctor_set(v_reuseFailAlloc_100_, 3, v_auxDeclNGen_80_);
lean_ctor_set(v_reuseFailAlloc_100_, 4, v___x_95_);
lean_ctor_set(v_reuseFailAlloc_100_, 5, v_cache_81_);
lean_ctor_set(v_reuseFailAlloc_100_, 6, v_recordedDeps_82_);
lean_ctor_set(v_reuseFailAlloc_100_, 7, v_messages_83_);
lean_ctor_set(v_reuseFailAlloc_100_, 8, v_infoState_84_);
lean_ctor_set(v_reuseFailAlloc_100_, 9, v_snapshotTasks_85_);
v___x_97_ = v_reuseFailAlloc_100_;
goto v_reusejp_96_;
}
v_reusejp_96_:
{
lean_object* v___x_98_; uint8_t v_tag_99_; 
v___x_98_ = lean_st_ref_put(v___y_70_, v___x_97_);
v_tag_99_ = 0;
struct lean_results_1 _res = {v_traces_74_, v_tag_99_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___redArg___boxed(lean_object* v___y_105_, lean_object* v___y_106_){
_start:
{
lean_object* v_res_107_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___redArg(v___y_105_);
v_res_107_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_107_, 0, _res.v0);
}
lean_dec(v___y_105_);
return v_res_107_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5(lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_, lean_object* v___y_121_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___redArg(v___y_121_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___boxed(lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_, lean_object* v___y_139_){
_start:
{
lean_object* v_res_140_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5(v___y_125_, v___y_126_, v___y_127_, v___y_128_, v___y_129_, v___y_130_, v___y_131_, v___y_132_, v___y_133_, v___y_134_, v___y_135_, v___y_136_, v___y_137_, v___y_138_);
v_res_140_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_140_, 0, _res.v0);
}
lean_dec(v___y_138_);
lean_dec_ref(v___y_137_);
lean_dec(v___y_136_);
lean_dec_ref(v___y_135_);
lean_dec(v___y_134_);
lean_dec_ref(v___y_133_);
lean_dec(v___y_132_);
lean_dec_ref(v___y_131_);
lean_dec(v___y_130_);
lean_dec(v___y_129_);
lean_dec_ref(v___y_128_);
lean_dec(v___y_127_);
lean_dec(v___y_126_);
lean_dec_ref(v___y_125_);
return v_res_140_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__6(lean_object* v_opts_141_, lean_object* v_opt_142_){
_start:
{
lean_object* v_name_143_; lean_object* v_defValue_144_; lean_object* v_map_145_; lean_object* v___x_146_; 
v_name_143_ = lean_ctor_get(v_opt_142_, 0);
v_defValue_144_ = lean_ctor_get(v_opt_142_, 1);
v_map_145_ = lean_ctor_get(v_opts_141_, 0);
v___x_146_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_145_, v_name_143_);
if (!lean_is_scalar(v___x_146_))
{
lean_object* v_val_148_; 
v_val_148_ = lean_ctor_get(v___x_146_, 0);
lean_inc(v_val_148_);
lean_dec_ref_known(v___x_146_, 1);
if (lean_obj_tag(v_val_148_) == 1)
{
uint8_t v_v_149_; 
v_v_149_ = lean_ctor_get_uint8(v_val_148_, 0);
lean_dec_ref_known(v_val_148_, 0);
return v_v_149_;
}
else
{
uint8_t v___x_150_; 
lean_dec(v_val_148_);
v___x_150_ = lean_unbox(v_defValue_144_);
return v___x_150_;
}
}
else
{
uint8_t v___x_147_; 
v___x_147_ = lean_unbox(v_defValue_144_);
return v___x_147_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__6___boxed(lean_object* v_opts_151_, lean_object* v_opt_152_){
_start:
{
uint8_t v_res_153_; lean_object* v_r_154_; 
v_res_153_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__6(v_opts_151_, v_opt_152_);
lean_dec_ref(v_opt_152_);
lean_dec_ref(v_opts_151_);
v_r_154_ = lean_box(v_res_153_);
return v_r_154_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2___redArg(lean_object* v_as_155_, size_t v_i_156_, size_t v_stop_157_, lean_object* v_b_158_, lean_object* v___y_159_, lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_){
_start:
{
uint8_t v___x_166_; 
v___x_166_ = lean_usize_dec_eq(v_i_156_, v_stop_157_);
if (v___x_166_ == 0)
{
lean_object* v___x_167_; lean_object* v___y_168_; uint8_t v___y_169_; 
v___x_167_ = lean_array_uget_borrowed(v_as_155_, v_i_156_);
lean_inc(v___x_167_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_SatAtBVLogical_and___redArg(v_b_158_, v___x_167_, v___y_159_, v___y_160_, v___y_161_, v___y_162_, v___y_163_, v___y_164_);
v___y_168_ = _res.v0;
v___y_169_ = _res.v1;
}
if (v___y_169_ == 0)
{
size_t v___x_170_; size_t v___x_171_; 
v___x_170_ = ((size_t)1ULL);
v___x_171_ = lean_usize_add(v_i_156_, v___x_170_);
v_i_156_ = v___x_171_;
v_b_158_ = v___y_168_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_168_, v___y_169_};
return _res;
}
}
else
{
uint8_t v_tag_174_; 
v_tag_174_ = 0;
struct lean_results_1 _res = {v_b_158_, v_tag_174_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2___redArg___boxed(lean_object* v_as_175_, lean_object* v_i_176_, lean_object* v_stop_177_, lean_object* v_b_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_){
_start:
{
size_t v_i_boxed_186_; size_t v_stop_boxed_187_; lean_object* v_res_188_; 
v_i_boxed_186_ = lean_unbox_usize(v_i_176_);
lean_dec(v_i_176_);
v_stop_boxed_187_ = lean_unbox_usize(v_stop_177_);
lean_dec(v_stop_177_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2___redArg(v_as_175_, v_i_boxed_186_, v_stop_boxed_187_, v_b_178_, v___y_179_, v___y_180_, v___y_181_, v___y_182_, v___y_183_, v___y_184_);
v_res_188_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_188_, 0, _res.v0);
}
lean_dec(v___y_184_);
lean_dec_ref(v___y_183_);
lean_dec(v___y_182_);
lean_dec_ref(v___y_181_);
lean_dec(v___y_180_);
lean_dec_ref(v___y_179_);
lean_dec_ref(v_as_175_);
return v_res_188_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0_spec__0(lean_object* v_msgData_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_){
_start:
{
lean_object* v___x_195_; lean_object* v_env_196_; uint8_t v___x_197_; lean_object* v_env_198_; lean_object* v___x_199_; lean_object* v_toCold_200_; lean_object* v_mctx_201_; lean_object* v_lctx_202_; lean_object* v_options_203_; lean_object* v___x_204_; lean_object* v___x_205_; uint8_t v_tag_206_; 
v___x_195_ = lean_st_ref_get(v___y_193_);
v_env_196_ = lean_ctor_get(v___x_195_, 0);
lean_inc_ref(v_env_196_);
lean_dec(v___x_195_);
v___x_197_ = 0;
v_env_198_ = l_Lean_Environment_setRecordingDeps(v_env_196_, v___x_197_);
v___x_199_ = lean_st_ref_get(v___y_191_);
v_toCold_200_ = lean_ctor_get(v___y_192_, 0);
v_mctx_201_ = lean_ctor_get(v___x_199_, 0);
lean_inc_ref(v_mctx_201_);
lean_dec(v___x_199_);
v_lctx_202_ = lean_ctor_get(v___y_190_, 2);
v_options_203_ = lean_ctor_get(v_toCold_200_, 2);
lean_inc_ref(v_options_203_);
lean_inc_ref(v_lctx_202_);
v___x_204_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_204_, 0, v_env_198_);
lean_ctor_set(v___x_204_, 1, v_mctx_201_);
lean_ctor_set(v___x_204_, 2, v_lctx_202_);
lean_ctor_set(v___x_204_, 3, v_options_203_);
v___x_205_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_205_, 0, v___x_204_);
lean_ctor_set(v___x_205_, 1, v_msgData_189_);
v_tag_206_ = 0;
struct lean_results_1 _res = {v___x_205_, v_tag_206_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0_spec__0___boxed(lean_object* v_msgData_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_){
_start:
{
lean_object* v_res_213_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0_spec__0(v_msgData_207_, v___y_208_, v___y_209_, v___y_210_, v___y_211_);
v_res_213_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_213_, 0, _res.v0);
}
lean_dec(v___y_211_);
lean_dec_ref(v___y_210_);
lean_dec(v___y_209_);
lean_dec_ref(v___y_208_);
return v_res_213_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0___redArg(lean_object* v_msg_214_, lean_object* v___y_215_, lean_object* v___y_216_, lean_object* v___y_217_, lean_object* v___y_218_){
_start:
{
lean_object* v_ref_220_; lean_object* v___y_221_; uint8_t v___y_222_; lean_object* v___x_223_; uint8_t v_tag_224_; 
v_ref_220_ = lean_ctor_get(v___y_217_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0_spec__0(v_msg_214_, v___y_215_, v___y_216_, v___y_217_, v___y_218_);
v___y_221_ = _res.v0;
v___y_222_ = _res.v1;
}
lean_inc(v_ref_220_);
v___x_223_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_223_, 0, v_ref_220_);
lean_ctor_set(v___x_223_, 1, v___y_221_);
v_tag_224_ = 1;
struct lean_results_1 _res = {v___x_223_, v_tag_224_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0___redArg___boxed(lean_object* v_msg_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_, lean_object* v___y_229_, lean_object* v___y_230_){
_start:
{
lean_object* v_res_231_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0___redArg(v_msg_225_, v___y_226_, v___y_227_, v___y_228_, v___y_229_);
v_res_231_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_231_, 0, _res.v0);
}
lean_dec(v___y_229_);
lean_dec_ref(v___y_228_);
lean_dec(v___y_227_);
lean_dec_ref(v___y_226_);
return v_res_231_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___closed__4(void){
_start:
{
lean_object* v___x_237_; lean_object* v___x_238_; 
v___x_237_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___closed__3));
v___x_238_ = l_Lean_stringToMessageData(v___x_237_);
return v___x_238_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1(lean_object* v_as_239_, size_t v_sz_240_, size_t v_i_241_, lean_object* v_b_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_, lean_object* v___y_246_, lean_object* v___y_247_, lean_object* v___y_248_, lean_object* v___y_249_, lean_object* v___y_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_){
_start:
{
lean_object* v_a_259_; uint8_t v___x_264_; 
v___x_264_ = lean_usize_dec_lt(v_i_241_, v_sz_240_);
if (v___x_264_ == 0)
{
uint8_t v_tag_265_; 
v_tag_265_ = 0;
struct lean_results_1 _res = {v_b_242_, v_tag_265_};
return _res;
}
else
{
lean_object* v_a_266_; lean_object* v___x_267_; lean_object* v___y_268_; uint8_t v___y_269_; 
v_a_266_ = lean_array_uget_borrowed(v_as_239_, v_i_241_);
v___x_267_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___closed__0));
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_267_, v___y_255_, v___y_256_);
v___y_268_ = _res.v0;
v___y_269_ = _res.v1;
}
if (v___y_269_ == 0)
{
lean_object* v_type_270_; lean_object* v___x_271_; uint8_t v___x_272_; 
lean_dec(v___y_268_);
v_type_270_ = lean_ctor_get(v_a_266_, 1);
v___x_271_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___closed__2));
v___x_272_ = l_Lean_Expr_isConstOf(v_type_270_, v___x_271_);
if (v___x_272_ == 0)
{
lean_object* v___y_273_; uint8_t v___y_274_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_LemmaM_resetLemmas___redArg(v___y_245_);
v___y_273_ = _res.v0;
v___y_274_ = _res.v1;
}
if (v___y_274_ == 0)
{
lean_object* v___y_275_; uint8_t v___y_276_; 
lean_dec(v___y_273_);
lean_inc(v_a_266_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_SatAtBVLogical_of(v_a_266_, v___y_245_, v___y_246_, v___y_247_, v___y_248_, v___y_249_, v___y_250_, v___y_251_, v___y_252_, v___y_253_, v___y_254_, v___y_255_, v___y_256_);
v___y_275_ = _res.v0;
v___y_276_ = _res.v1;
}
if (v___y_276_ == 0)
{
if (lean_obj_tag(v___y_275_) == 1)
{
lean_object* v_val_277_; lean_object* v___y_278_; uint8_t v___y_279_; 
v_val_277_ = lean_ctor_get(v___y_275_, 0);
lean_inc(v_val_277_);
lean_dec_ref_known(v___y_275_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_LemmaM_getLemmas___redArg(v___y_245_);
v___y_278_ = _res.v0;
v___y_279_ = _res.v1;
}
if (v___y_279_ == 0)
{
lean_object* v___x_280_; lean_object* v___x_281_; 
v___x_280_ = l_Array_append___redArg(v_b_242_, v___y_278_);
lean_dec(v___y_278_);
v___x_281_ = lean_array_push(v___x_280_, v_val_277_);
v_a_259_ = v___x_281_;
goto v___jp_258_;
}
else
{
lean_dec(v_val_277_);
lean_dec_ref(v_b_242_);
struct lean_results_1 _res = {v___y_278_, v___y_279_};
return _res;
}
}
else
{
lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___y_285_; uint8_t v___y_286_; 
lean_dec(v___y_275_);
v___x_282_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___closed__4, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___closed__4);
lean_inc_ref(v_type_270_);
v___x_283_ = l_Lean_MessageData_ofExpr(v_type_270_);
v___x_284_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_284_, 0, v___x_282_);
lean_ctor_set(v___x_284_, 1, v___x_283_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0___redArg(v___x_284_, v___y_253_, v___y_254_, v___y_255_, v___y_256_);
v___y_285_ = _res.v0;
v___y_286_ = _res.v1;
}
if (v___y_286_ == 0)
{
lean_dec(v___y_285_);
v_a_259_ = v_b_242_;
goto v___jp_258_;
}
else
{
uint8_t v_tag_287_; 
lean_dec_ref(v_b_242_);
v_tag_287_ = 1;
struct lean_results_1 _res = {v___y_285_, v_tag_287_};
return _res;
}
}
}
else
{
uint8_t v_tag_288_; 
lean_dec_ref(v_b_242_);
v_tag_288_ = 1;
struct lean_results_1 _res = {v___y_275_, v_tag_288_};
return _res;
}
}
else
{
uint8_t v_tag_289_; 
lean_dec_ref(v_b_242_);
v_tag_289_ = 1;
struct lean_results_1 _res = {v___y_273_, v_tag_289_};
return _res;
}
}
else
{
v_a_259_ = v_b_242_;
goto v___jp_258_;
}
}
else
{
uint8_t v_tag_290_; 
lean_dec_ref(v_b_242_);
v_tag_290_ = 1;
struct lean_results_1 _res = {v___y_268_, v_tag_290_};
return _res;
}
}
v___jp_258_:
{
size_t v___x_260_; size_t v___x_261_; 
v___x_260_ = ((size_t)1ULL);
v___x_261_ = lean_usize_add(v_i_241_, v___x_260_);
v_i_241_ = v___x_261_;
v_b_242_ = v_a_259_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___boxed(lean_object** _args){
lean_object* v_as_291_ = _args[0];
lean_object* v_sz_292_ = _args[1];
lean_object* v_i_293_ = _args[2];
lean_object* v_b_294_ = _args[3];
lean_object* v___y_295_ = _args[4];
lean_object* v___y_296_ = _args[5];
lean_object* v___y_297_ = _args[6];
lean_object* v___y_298_ = _args[7];
lean_object* v___y_299_ = _args[8];
lean_object* v___y_300_ = _args[9];
lean_object* v___y_301_ = _args[10];
lean_object* v___y_302_ = _args[11];
lean_object* v___y_303_ = _args[12];
lean_object* v___y_304_ = _args[13];
lean_object* v___y_305_ = _args[14];
lean_object* v___y_306_ = _args[15];
lean_object* v___y_307_ = _args[16];
lean_object* v___y_308_ = _args[17];
lean_object* v___y_309_ = _args[18];
_start:
{
size_t v_sz_boxed_310_; size_t v_i_boxed_311_; lean_object* v_res_312_; 
v_sz_boxed_310_ = lean_unbox_usize(v_sz_292_);
lean_dec(v_sz_292_);
v_i_boxed_311_ = lean_unbox_usize(v_i_293_);
lean_dec(v_i_293_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1(v_as_291_, v_sz_boxed_310_, v_i_boxed_311_, v_b_294_, v___y_295_, v___y_296_, v___y_297_, v___y_298_, v___y_299_, v___y_300_, v___y_301_, v___y_302_, v___y_303_, v___y_304_, v___y_305_, v___y_306_, v___y_307_, v___y_308_);
v_res_312_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_312_, 0, _res.v0);
}
lean_dec(v___y_308_);
lean_dec_ref(v___y_307_);
lean_dec(v___y_306_);
lean_dec_ref(v___y_305_);
lean_dec(v___y_304_);
lean_dec_ref(v___y_303_);
lean_dec(v___y_302_);
lean_dec_ref(v___y_301_);
lean_dec(v___y_300_);
lean_dec(v___y_299_);
lean_dec_ref(v___y_298_);
lean_dec(v___y_297_);
lean_dec(v___y_296_);
lean_dec_ref(v___y_295_);
lean_dec_ref(v_as_291_);
return v_res_312_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0(lean_object* v_____r_315_, lean_object* v_hypQueue_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_, lean_object* v___y_326_, lean_object* v___y_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_){
_start:
{
lean_object* v_a_333_; lean_object* v___x_353_; lean_object* v___x_354_; size_t v_sz_355_; size_t v___x_356_; lean_object* v___y_357_; uint8_t v___y_358_; 
v___x_353_ = lean_unsigned_to_nat(0u);
v___x_354_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0___closed__0));
v_sz_355_ = lean_array_size(v_hypQueue_316_);
v___x_356_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1(v_hypQueue_316_, v_sz_355_, v___x_356_, v___x_354_, v___y_317_, v___y_318_, v___y_319_, v___y_320_, v___y_321_, v___y_322_, v___y_323_, v___y_324_, v___y_325_, v___y_326_, v___y_327_, v___y_328_, v___y_329_, v___y_330_);
v___y_357_ = _res.v0;
v___y_358_ = _res.v1;
}
if (v___y_358_ == 0)
{
lean_object* v___x_359_; uint8_t v___x_360_; 
v___x_359_ = lean_array_get_size(v___y_357_);
v___x_360_ = lean_nat_dec_eq(v___x_359_, v___x_353_);
if (v___x_360_ == 0)
{
lean_object* v___x_361_; lean_object* v_satExpr_362_; uint8_t v___x_363_; 
v___x_361_ = lean_st_ref_get(v___y_318_);
v_satExpr_362_ = lean_ctor_get(v___x_361_, 0);
lean_inc_ref(v_satExpr_362_);
lean_dec(v___x_361_);
v___x_363_ = lean_nat_dec_lt(v___x_353_, v___x_359_);
if (v___x_363_ == 0)
{
lean_dec(v___y_357_);
v_a_333_ = v_satExpr_362_;
goto v___jp_332_;
}
else
{
size_t v___x_364_; lean_object* v___y_365_; uint8_t v___y_366_; 
v___x_364_ = lean_usize_of_nat(v___x_359_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2___redArg(v___y_357_, v___x_356_, v___x_364_, v_satExpr_362_, v___y_325_, v___y_326_, v___y_327_, v___y_328_, v___y_329_, v___y_330_);
v___y_365_ = _res.v0;
v___y_366_ = _res.v1;
}
lean_dec(v___y_357_);
if (v___y_366_ == 0)
{
v_a_333_ = v___y_365_;
goto v___jp_332_;
}
else
{
uint8_t v_tag_367_; 
v_tag_367_ = 1;
struct lean_results_1 _res = {v___y_365_, v_tag_367_};
return _res;
}
}
}
else
{
uint8_t v___x_368_; uint8_t v_tag_369_; lean_object* v___x_370_; 
lean_dec(v___y_357_);
v___x_368_ = 2;
v_tag_369_ = 0;
v___x_370_ = lean_box(v___x_368_);
struct lean_results_1 _res = {v___x_370_, v_tag_369_};
return _res;
}
}
else
{
uint8_t v_tag_371_; 
v_tag_371_ = 1;
struct lean_results_1 _res = {v___y_357_, v_tag_371_};
return _res;
}
v___jp_332_:
{
lean_object* v___x_334_; lean_object* v_hypQueue_335_; lean_object* v_usedHyps_336_; uint8_t v_didChange_337_; lean_object* v_theoryState_338_; lean_object* v_solverTimeBudgetMs_339_; lean_object* v_roundBudget_340_; lean_object* v___x_342_; uint8_t v_isShared_343_; uint8_t v_isSharedCheck_351_; 
v___x_334_ = lean_st_ref_take(v___y_318_);
v_hypQueue_335_ = lean_ctor_get(v___x_334_, 1);
v_usedHyps_336_ = lean_ctor_get(v___x_334_, 2);
v_didChange_337_ = lean_ctor_get_uint8(v___x_334_, sizeof(void*)*6);
v_theoryState_338_ = lean_ctor_get(v___x_334_, 3);
v_solverTimeBudgetMs_339_ = lean_ctor_get(v___x_334_, 4);
v_roundBudget_340_ = lean_ctor_get(v___x_334_, 5);
v_isSharedCheck_351_ = !lean_is_exclusive(v___x_334_);
if (v_isSharedCheck_351_ == 0)
{
lean_object* v_unused_352_; 
v_unused_352_ = lean_ctor_get(v___x_334_, 0);
lean_dec(v_unused_352_);
v___x_342_ = v___x_334_;
v_isShared_343_ = v_isSharedCheck_351_;
goto v_resetjp_341_;
}
else
{
lean_inc(v_roundBudget_340_);
lean_inc(v_solverTimeBudgetMs_339_);
lean_inc(v_theoryState_338_);
lean_inc(v_usedHyps_336_);
lean_inc(v_hypQueue_335_);
lean_dec(v___x_334_);
v___x_342_ = lean_box(0);
v_isShared_343_ = v_isSharedCheck_351_;
goto v_resetjp_341_;
}
v_resetjp_341_:
{
lean_object* v___x_345_; 
if (v_isShared_343_ == 0)
{
lean_ctor_set(v___x_342_, 0, v_a_333_);
v___x_345_ = v___x_342_;
goto v_reusejp_344_;
}
else
{
lean_object* v_reuseFailAlloc_350_; 
v_reuseFailAlloc_350_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_350_, 0, v_a_333_);
lean_ctor_set(v_reuseFailAlloc_350_, 1, v_hypQueue_335_);
lean_ctor_set(v_reuseFailAlloc_350_, 2, v_usedHyps_336_);
lean_ctor_set(v_reuseFailAlloc_350_, 3, v_theoryState_338_);
lean_ctor_set(v_reuseFailAlloc_350_, 4, v_solverTimeBudgetMs_339_);
lean_ctor_set(v_reuseFailAlloc_350_, 5, v_roundBudget_340_);
lean_ctor_set_uint8(v_reuseFailAlloc_350_, sizeof(void*)*6, v_didChange_337_);
v___x_345_ = v_reuseFailAlloc_350_;
goto v_reusejp_344_;
}
v_reusejp_344_:
{
lean_object* v___x_346_; uint8_t v___x_347_; uint8_t v_tag_348_; lean_object* v___x_349_; 
v___x_346_ = lean_st_ref_put(v___y_318_, v___x_345_);
v___x_347_ = 1;
v_tag_348_ = 0;
v___x_349_ = lean_box(v___x_347_);
struct lean_results_1 _res = {v___x_349_, v_tag_348_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0___boxed(lean_object** _args){
lean_object* v_____r_372_ = _args[0];
lean_object* v_hypQueue_373_ = _args[1];
lean_object* v___y_374_ = _args[2];
lean_object* v___y_375_ = _args[3];
lean_object* v___y_376_ = _args[4];
lean_object* v___y_377_ = _args[5];
lean_object* v___y_378_ = _args[6];
lean_object* v___y_379_ = _args[7];
lean_object* v___y_380_ = _args[8];
lean_object* v___y_381_ = _args[9];
lean_object* v___y_382_ = _args[10];
lean_object* v___y_383_ = _args[11];
lean_object* v___y_384_ = _args[12];
lean_object* v___y_385_ = _args[13];
lean_object* v___y_386_ = _args[14];
lean_object* v___y_387_ = _args[15];
lean_object* v___y_388_ = _args[16];
_start:
{
lean_object* v_res_389_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0(v_____r_372_, v_hypQueue_373_, v___y_374_, v___y_375_, v___y_376_, v___y_377_, v___y_378_, v___y_379_, v___y_380_, v___y_381_, v___y_382_, v___y_383_, v___y_384_, v___y_385_, v___y_386_, v___y_387_);
v_res_389_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_389_, 0, _res.v0);
}
lean_dec(v___y_387_);
lean_dec_ref(v___y_386_);
lean_dec(v___y_385_);
lean_dec_ref(v___y_384_);
lean_dec(v___y_383_);
lean_dec_ref(v___y_382_);
lean_dec(v___y_381_);
lean_dec_ref(v___y_380_);
lean_dec(v___y_379_);
lean_dec(v___y_378_);
lean_dec_ref(v___y_377_);
lean_dec(v___y_376_);
lean_dec(v___y_375_);
lean_dec_ref(v___y_374_);
lean_dec_ref(v_hypQueue_373_);
return v_res_389_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2___closed__1(void){
_start:
{
lean_object* v___x_391_; lean_object* v___x_392_; 
v___x_391_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2___closed__0));
v___x_392_ = l_Lean_stringToMessageData(v___x_391_);
return v___x_392_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2(lean_object* v_x_393_, lean_object* v___y_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_){
_start:
{
lean_object* v___x_409_; uint8_t v_tag_410_; 
v___x_409_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2___closed__1);
v_tag_410_ = 0;
struct lean_results_1 _res = {v___x_409_, v_tag_410_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2___boxed(lean_object* v_x_411_, lean_object* v___y_412_, lean_object* v___y_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_, lean_object* v___y_425_, lean_object* v___y_426_){
_start:
{
lean_object* v_res_427_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2(v_x_411_, v___y_412_, v___y_413_, v___y_414_, v___y_415_, v___y_416_, v___y_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_, v___y_423_, v___y_424_, v___y_425_);
v_res_427_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_427_, 0, _res.v0);
}
lean_dec(v___y_425_);
lean_dec_ref(v___y_424_);
lean_dec(v___y_423_);
lean_dec_ref(v___y_422_);
lean_dec(v___y_421_);
lean_dec_ref(v___y_420_);
lean_dec(v___y_419_);
lean_dec_ref(v___y_418_);
lean_dec(v___y_417_);
lean_dec(v___y_416_);
lean_dec_ref(v___y_415_);
lean_dec(v___y_414_);
lean_dec(v___y_413_);
lean_dec_ref(v___y_412_);
lean_dec_ref(v_x_411_);
return v_res_427_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__4(size_t v_sz_428_, size_t v_i_429_, lean_object* v_bs_430_){
_start:
{
uint8_t v___x_431_; 
v___x_431_ = lean_usize_dec_lt(v_i_429_, v_sz_428_);
if (v___x_431_ == 0)
{
return v_bs_430_;
}
else
{
lean_object* v_v_432_; lean_object* v_hyp_433_; lean_object* v___x_434_; lean_object* v_bs_x27_435_; size_t v___x_436_; size_t v___x_437_; lean_object* v___x_438_; 
v_v_432_ = lean_array_uget_borrowed(v_bs_430_, v_i_429_);
v_hyp_433_ = lean_ctor_get(v_v_432_, 0);
lean_inc_ref(v_hyp_433_);
v___x_434_ = lean_unsigned_to_nat(0u);
v_bs_x27_435_ = lean_array_uset(v_bs_430_, v_i_429_, v___x_434_);
v___x_436_ = ((size_t)1ULL);
v___x_437_ = lean_usize_add(v_i_429_, v___x_436_);
v___x_438_ = lean_array_uset(v_bs_x27_435_, v_i_429_, v_hyp_433_);
v_i_429_ = v___x_437_;
v_bs_430_ = v___x_438_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__4___boxed(lean_object* v_sz_440_, lean_object* v_i_441_, lean_object* v_bs_442_){
_start:
{
size_t v_sz_boxed_443_; size_t v_i_boxed_444_; lean_object* v_res_445_; 
v_sz_boxed_443_ = lean_unbox_usize(v_sz_440_);
lean_dec(v_sz_440_);
v_i_boxed_444_ = lean_unbox_usize(v_i_441_);
lean_dec(v_i_441_);
v_res_445_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__4(v_sz_boxed_443_, v_i_boxed_444_, v_bs_442_);
return v_res_445_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__3(lean_object* v_as_446_, size_t v_sz_447_, size_t v_i_448_, lean_object* v_b_449_){
_start:
{
lean_object* v_a_451_; uint8_t v___x_455_; 
v___x_455_ = lean_usize_dec_lt(v_i_448_, v_sz_447_);
if (v___x_455_ == 0)
{
return v_b_449_;
}
else
{
lean_object* v_fst_456_; lean_object* v_snd_457_; lean_object* v___x_459_; uint8_t v_isShared_460_; uint8_t v_isSharedCheck_471_; 
v_fst_456_ = lean_ctor_get(v_b_449_, 0);
v_snd_457_ = lean_ctor_get(v_b_449_, 1);
v_isSharedCheck_471_ = !lean_is_exclusive(v_b_449_);
if (v_isSharedCheck_471_ == 0)
{
v___x_459_ = v_b_449_;
v_isShared_460_ = v_isSharedCheck_471_;
goto v_resetjp_458_;
}
else
{
lean_inc(v_snd_457_);
lean_inc(v_fst_456_);
lean_dec(v_b_449_);
v___x_459_ = lean_box(0);
v_isShared_460_ = v_isSharedCheck_471_;
goto v_resetjp_458_;
}
v_resetjp_458_:
{
lean_object* v_a_461_; uint8_t v_isNormalized_462_; 
v_a_461_ = lean_array_uget_borrowed(v_as_446_, v_i_448_);
v_isNormalized_462_ = lean_ctor_get_uint8(v_a_461_, sizeof(void*)*3);
if (v_isNormalized_462_ == 0)
{
lean_object* v___x_463_; lean_object* v___x_465_; 
lean_inc(v_a_461_);
v___x_463_ = lean_array_push(v_snd_457_, v_a_461_);
if (v_isShared_460_ == 0)
{
lean_ctor_set(v___x_459_, 1, v___x_463_);
v___x_465_ = v___x_459_;
goto v_reusejp_464_;
}
else
{
lean_object* v_reuseFailAlloc_466_; 
v_reuseFailAlloc_466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_466_, 0, v_fst_456_);
lean_ctor_set(v_reuseFailAlloc_466_, 1, v___x_463_);
v___x_465_ = v_reuseFailAlloc_466_;
goto v_reusejp_464_;
}
v_reusejp_464_:
{
v_a_451_ = v___x_465_;
goto v___jp_450_;
}
}
else
{
lean_object* v___x_467_; lean_object* v___x_469_; 
lean_inc(v_a_461_);
v___x_467_ = lean_array_push(v_fst_456_, v_a_461_);
if (v_isShared_460_ == 0)
{
lean_ctor_set(v___x_459_, 0, v___x_467_);
v___x_469_ = v___x_459_;
goto v_reusejp_468_;
}
else
{
lean_object* v_reuseFailAlloc_470_; 
v_reuseFailAlloc_470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_470_, 0, v___x_467_);
lean_ctor_set(v_reuseFailAlloc_470_, 1, v_snd_457_);
v___x_469_ = v_reuseFailAlloc_470_;
goto v_reusejp_468_;
}
v_reusejp_468_:
{
v_a_451_ = v___x_469_;
goto v___jp_450_;
}
}
}
}
v___jp_450_:
{
size_t v___x_452_; size_t v___x_453_; 
v___x_452_ = ((size_t)1ULL);
v___x_453_ = lean_usize_add(v_i_448_, v___x_452_);
v_i_448_ = v___x_453_;
v_b_449_ = v_a_451_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__3___boxed(lean_object* v_as_472_, lean_object* v_sz_473_, lean_object* v_i_474_, lean_object* v_b_475_){
_start:
{
size_t v_sz_boxed_476_; size_t v_i_boxed_477_; lean_object* v_res_478_; 
v_sz_boxed_476_ = lean_unbox_usize(v_sz_473_);
lean_dec(v_sz_473_);
v_i_boxed_477_ = lean_unbox_usize(v_i_474_);
lean_dec(v_i_474_);
v_res_478_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__3(v_as_472_, v_sz_boxed_476_, v_i_boxed_477_, v_b_475_);
lean_dec_ref(v_as_472_);
return v_res_478_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__11(lean_object* v_opts_479_, lean_object* v_opt_480_){
_start:
{
lean_object* v_name_481_; lean_object* v_defValue_482_; lean_object* v_map_483_; lean_object* v___x_484_; 
v_name_481_ = lean_ctor_get(v_opt_480_, 0);
v_defValue_482_ = lean_ctor_get(v_opt_480_, 1);
v_map_483_ = lean_ctor_get(v_opts_479_, 0);
v___x_484_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_483_, v_name_481_);
if (!lean_is_scalar(v___x_484_))
{
lean_object* v_val_485_; 
v_val_485_ = lean_ctor_get(v___x_484_, 0);
lean_inc(v_val_485_);
lean_dec_ref_known(v___x_484_, 1);
if (lean_obj_tag(v_val_485_) == 3)
{
lean_object* v_v_486_; 
v_v_486_ = lean_ctor_get(v_val_485_, 0);
lean_inc(v_v_486_);
lean_dec_ref_known(v_val_485_, 1);
return v_v_486_;
}
else
{
lean_dec(v_val_485_);
lean_inc(v_defValue_482_);
return v_defValue_482_;
}
}
else
{
lean_inc(v_defValue_482_);
return v_defValue_482_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__11___boxed(lean_object* v_opts_487_, lean_object* v_opt_488_){
_start:
{
lean_object* v_res_489_; 
v_res_489_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__11(v_opts_487_, v_opt_488_);
lean_dec_ref(v_opt_488_);
lean_dec_ref(v_opts_487_);
return v_res_489_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8_spec__9(size_t v_sz_490_, size_t v_i_491_, lean_object* v_bs_492_){
_start:
{
uint8_t v___x_493_; 
v___x_493_ = lean_usize_dec_lt(v_i_491_, v_sz_490_);
if (v___x_493_ == 0)
{
return v_bs_492_;
}
else
{
lean_object* v_v_494_; lean_object* v_msg_495_; lean_object* v___x_496_; lean_object* v_bs_x27_497_; size_t v___x_498_; size_t v___x_499_; lean_object* v___x_500_; 
v_v_494_ = lean_array_uget_borrowed(v_bs_492_, v_i_491_);
v_msg_495_ = lean_ctor_get(v_v_494_, 1);
lean_inc_ref(v_msg_495_);
v___x_496_ = lean_unsigned_to_nat(0u);
v_bs_x27_497_ = lean_array_uset(v_bs_492_, v_i_491_, v___x_496_);
v___x_498_ = ((size_t)1ULL);
v___x_499_ = lean_usize_add(v_i_491_, v___x_498_);
v___x_500_ = lean_array_uset(v_bs_x27_497_, v_i_491_, v_msg_495_);
v_i_491_ = v___x_499_;
v_bs_492_ = v___x_500_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8_spec__9___boxed(lean_object* v_sz_502_, lean_object* v_i_503_, lean_object* v_bs_504_){
_start:
{
size_t v_sz_boxed_505_; size_t v_i_boxed_506_; lean_object* v_res_507_; 
v_sz_boxed_505_ = lean_unbox_usize(v_sz_502_);
lean_dec(v_sz_502_);
v_i_boxed_506_ = lean_unbox_usize(v_i_503_);
lean_dec(v_i_503_);
v_res_507_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8_spec__9(v_sz_boxed_505_, v_i_boxed_506_, v_bs_504_);
return v_res_507_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8___redArg(lean_object* v_oldTraces_508_, lean_object* v_data_509_, lean_object* v_ref_510_, lean_object* v_msg_511_, lean_object* v___y_512_, lean_object* v___y_513_, lean_object* v___y_514_, lean_object* v___y_515_){
_start:
{
lean_object* v_toCold_517_; lean_object* v_currRecDepth_518_; lean_object* v_ref_519_; uint16_t v_optionFlags_520_; uint8_t v_suppressElabErrors_521_; uint8_t v_checkDeprecated_522_; uint8_t v_isRecordingDeps_523_; lean_object* v_ref_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v_traceState_527_; lean_object* v_traces_528_; lean_object* v___x_529_; size_t v_sz_530_; size_t v___x_531_; lean_object* v___x_532_; lean_object* v_msg_533_; lean_object* v___y_534_; uint8_t v___y_535_; lean_object* v___x_536_; lean_object* v_traceState_537_; lean_object* v_env_538_; lean_object* v_nextMacroScope_539_; lean_object* v_ngen_540_; lean_object* v_auxDeclNGen_541_; lean_object* v_cache_542_; lean_object* v_recordedDeps_543_; lean_object* v_messages_544_; lean_object* v_infoState_545_; lean_object* v_snapshotTasks_546_; lean_object* v___x_548_; uint8_t v_isShared_549_; uint8_t v_isSharedCheck_567_; 
v_toCold_517_ = lean_ctor_get(v___y_514_, 0);
v_currRecDepth_518_ = lean_ctor_get(v___y_514_, 1);
v_ref_519_ = lean_ctor_get(v___y_514_, 2);
v_optionFlags_520_ = lean_ctor_get_uint16(v___y_514_, sizeof(void*)*3);
v_suppressElabErrors_521_ = lean_ctor_get_uint8(v___y_514_, sizeof(void*)*3 + 2);
v_checkDeprecated_522_ = lean_ctor_get_uint8(v___y_514_, sizeof(void*)*3 + 3);
v_isRecordingDeps_523_ = lean_ctor_get_uint8(v___y_514_, sizeof(void*)*3 + 4);
v_ref_524_ = l_Lean_replaceRef(v_ref_510_, v_ref_519_);
lean_inc(v_currRecDepth_518_);
lean_inc_ref(v_toCold_517_);
v___x_525_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_525_, 0, v_toCold_517_);
lean_ctor_set(v___x_525_, 1, v_currRecDepth_518_);
lean_ctor_set(v___x_525_, 2, v_ref_524_);
lean_ctor_set_uint16(v___x_525_, sizeof(void*)*3, v_optionFlags_520_);
lean_ctor_set_uint8(v___x_525_, sizeof(void*)*3 + 2, v_suppressElabErrors_521_);
lean_ctor_set_uint8(v___x_525_, sizeof(void*)*3 + 3, v_checkDeprecated_522_);
lean_ctor_set_uint8(v___x_525_, sizeof(void*)*3 + 4, v_isRecordingDeps_523_);
v___x_526_ = lean_st_ref_get(v___y_515_);
v_traceState_527_ = lean_ctor_get(v___x_526_, 4);
lean_inc_ref(v_traceState_527_);
lean_dec(v___x_526_);
v_traces_528_ = lean_ctor_get(v_traceState_527_, 0);
lean_inc_ref(v_traces_528_);
lean_dec_ref(v_traceState_527_);
v___x_529_ = l_Lean_PersistentArray_toArray___redArg(v_traces_528_);
lean_dec_ref(v_traces_528_);
v_sz_530_ = lean_array_size(v___x_529_);
v___x_531_ = ((size_t)0ULL);
v___x_532_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8_spec__9(v_sz_530_, v___x_531_, v___x_529_);
v_msg_533_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_533_, 0, v_data_509_);
lean_ctor_set(v_msg_533_, 1, v_msg_511_);
lean_ctor_set(v_msg_533_, 2, v___x_532_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0_spec__0(v_msg_533_, v___y_512_, v___y_513_, v___x_525_, v___y_515_);
v___y_534_ = _res.v0;
v___y_535_ = _res.v1;
}
lean_dec_ref_known(v___x_525_, 3);
v___x_536_ = lean_st_ref_take(v___y_515_);
v_traceState_537_ = lean_ctor_get(v___x_536_, 4);
v_env_538_ = lean_ctor_get(v___x_536_, 0);
v_nextMacroScope_539_ = lean_ctor_get(v___x_536_, 1);
v_ngen_540_ = lean_ctor_get(v___x_536_, 2);
v_auxDeclNGen_541_ = lean_ctor_get(v___x_536_, 3);
v_cache_542_ = lean_ctor_get(v___x_536_, 5);
v_recordedDeps_543_ = lean_ctor_get(v___x_536_, 6);
v_messages_544_ = lean_ctor_get(v___x_536_, 7);
v_infoState_545_ = lean_ctor_get(v___x_536_, 8);
v_snapshotTasks_546_ = lean_ctor_get(v___x_536_, 9);
v_isSharedCheck_567_ = !lean_is_exclusive(v___x_536_);
if (v_isSharedCheck_567_ == 0)
{
v___x_548_ = v___x_536_;
v_isShared_549_ = v_isSharedCheck_567_;
goto v_resetjp_547_;
}
else
{
lean_inc(v_snapshotTasks_546_);
lean_inc(v_infoState_545_);
lean_inc(v_messages_544_);
lean_inc(v_recordedDeps_543_);
lean_inc(v_cache_542_);
lean_inc(v_traceState_537_);
lean_inc(v_auxDeclNGen_541_);
lean_inc(v_ngen_540_);
lean_inc(v_nextMacroScope_539_);
lean_inc(v_env_538_);
lean_dec(v___x_536_);
v___x_548_ = lean_box(0);
v_isShared_549_ = v_isSharedCheck_567_;
goto v_resetjp_547_;
}
v_resetjp_547_:
{
uint64_t v_tid_550_; lean_object* v___x_552_; uint8_t v_isShared_553_; uint8_t v_isSharedCheck_565_; 
v_tid_550_ = lean_ctor_get_uint64(v_traceState_537_, sizeof(void*)*1);
v_isSharedCheck_565_ = !lean_is_exclusive(v_traceState_537_);
if (v_isSharedCheck_565_ == 0)
{
lean_object* v_unused_566_; 
v_unused_566_ = lean_ctor_get(v_traceState_537_, 0);
lean_dec(v_unused_566_);
v___x_552_ = v_traceState_537_;
v_isShared_553_ = v_isSharedCheck_565_;
goto v_resetjp_551_;
}
else
{
lean_dec(v_traceState_537_);
v___x_552_ = lean_box(0);
v_isShared_553_ = v_isSharedCheck_565_;
goto v_resetjp_551_;
}
v_resetjp_551_:
{
lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_558_; 
v___x_554_ = lean_box(0);
v___x_555_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_555_, 0, v_ref_510_);
lean_ctor_set(v___x_555_, 1, v___y_534_);
v___x_556_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_508_, v___x_555_);
if (v_isShared_553_ == 0)
{
lean_ctor_set(v___x_552_, 0, v___x_556_);
v___x_558_ = v___x_552_;
goto v_reusejp_557_;
}
else
{
lean_object* v_reuseFailAlloc_564_; 
v_reuseFailAlloc_564_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_564_, 0, v___x_556_);
lean_ctor_set_uint64(v_reuseFailAlloc_564_, sizeof(void*)*1, v_tid_550_);
v___x_558_ = v_reuseFailAlloc_564_;
goto v_reusejp_557_;
}
v_reusejp_557_:
{
lean_object* v___x_560_; 
if (v_isShared_549_ == 0)
{
lean_ctor_set(v___x_548_, 4, v___x_558_);
v___x_560_ = v___x_548_;
goto v_reusejp_559_;
}
else
{
lean_object* v_reuseFailAlloc_563_; 
v_reuseFailAlloc_563_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_563_, 0, v_env_538_);
lean_ctor_set(v_reuseFailAlloc_563_, 1, v_nextMacroScope_539_);
lean_ctor_set(v_reuseFailAlloc_563_, 2, v_ngen_540_);
lean_ctor_set(v_reuseFailAlloc_563_, 3, v_auxDeclNGen_541_);
lean_ctor_set(v_reuseFailAlloc_563_, 4, v___x_558_);
lean_ctor_set(v_reuseFailAlloc_563_, 5, v_cache_542_);
lean_ctor_set(v_reuseFailAlloc_563_, 6, v_recordedDeps_543_);
lean_ctor_set(v_reuseFailAlloc_563_, 7, v_messages_544_);
lean_ctor_set(v_reuseFailAlloc_563_, 8, v_infoState_545_);
lean_ctor_set(v_reuseFailAlloc_563_, 9, v_snapshotTasks_546_);
v___x_560_ = v_reuseFailAlloc_563_;
goto v_reusejp_559_;
}
v_reusejp_559_:
{
lean_object* v___x_561_; uint8_t v_tag_562_; 
v___x_561_ = lean_st_ref_put(v___y_515_, v___x_560_);
v_tag_562_ = 0;
struct lean_results_1 _res = {v___x_554_, v_tag_562_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8___redArg___boxed(lean_object* v_oldTraces_568_, lean_object* v_data_569_, lean_object* v_ref_570_, lean_object* v_msg_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_){
_start:
{
lean_object* v_res_577_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8___redArg(v_oldTraces_568_, v_data_569_, v_ref_570_, v_msg_571_, v___y_572_, v___y_573_, v___y_574_, v___y_575_);
v_res_577_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_577_, 0, _res.v0);
}
lean_dec(v___y_575_);
lean_dec_ref(v___y_574_);
lean_dec(v___y_573_);
lean_dec_ref(v___y_572_);
return v_res_577_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__10(lean_object* v_e_578_){
_start:
{
if (lean_ptr_tag(v_e_578_) == 0)
{
uint8_t v___x_579_; 
v___x_579_ = 2;
return v___x_579_;
}
else
{
uint8_t v___x_580_; 
v___x_580_ = 0;
return v___x_580_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__10___boxed(lean_object* v_e_581_){
_start:
{
uint8_t v_res_582_; lean_object* v_r_583_; 
v_res_582_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__10(v_e_581_);
lean_dec_ref(v_e_581_);
v_r_583_ = lean_box(v_res_582_);
return v_r_583_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9___redArg(lean_object* v_x_584_){
_start:
{
if (lean_ptr_tag(v_x_584_) == 0)
{
lean_object* v_a_586_; uint8_t v_tag_587_; 
v_a_586_ = lean_ctor_get(v_x_584_, 0);
v_tag_587_ = 1;
lean_inc(v_a_586_);
struct lean_results_1 _res = {v_a_586_, v_tag_587_};
return _res;
}
else
{
lean_object* v_a_588_; uint8_t v_tag_589_; 
v_a_588_ = lean_ctor_get(v_x_584_, 0);
v_tag_589_ = 0;
lean_inc(v_a_588_);
struct lean_results_1 _res = {v_a_588_, v_tag_589_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9___redArg___boxed(lean_object* v_x_590_, lean_object* v___y_591_){
_start:
{
lean_object* v_res_592_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9___redArg(v_x_590_);
v_res_592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_592_, 0, _res.v0);
}
lean_dec_ref(v_x_590_);
return v_res_592_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__1(void){
_start:
{
lean_object* v___x_594_; lean_object* v___x_595_; 
v___x_594_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__0));
v___x_595_ = l_Lean_stringToMessageData(v___x_594_);
return v___x_595_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7(lean_object* v_cls_596_, uint8_t v_collapsed_597_, lean_object* v_tag_598_, lean_object* v_opts_599_, uint8_t v_clsEnabled_600_, lean_object* v_oldTraces_601_, lean_object* v_msg_602_, lean_object* v_resStartStop_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_){
_start:
{
lean_object* v_fst_619_; lean_object* v_snd_620_; lean_object* v___y_622_; lean_object* v___y_623_; lean_object* v_data_624_; lean_object* v_fst_630_; lean_object* v_snd_631_; lean_object* v___x_632_; uint8_t v___x_633_; lean_object* v___y_635_; lean_object* v_a_636_; uint8_t v___y_651_; double v___y_684_; 
v_fst_619_ = lean_ctor_get(v_resStartStop_603_, 0);
lean_inc(v_fst_619_);
v_snd_620_ = lean_ctor_get(v_resStartStop_603_, 1);
lean_inc(v_snd_620_);
lean_dec_ref(v_resStartStop_603_);
v_fst_630_ = lean_ctor_get(v_snd_620_, 0);
lean_inc(v_fst_630_);
v_snd_631_ = lean_ctor_get(v_snd_620_, 1);
lean_inc(v_snd_631_);
lean_dec(v_snd_620_);
v___x_632_ = l_Lean_trace_profiler;
v___x_633_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__6(v_opts_599_, v___x_632_);
if (v___x_633_ == 0)
{
v___y_651_ = v___x_633_;
goto v___jp_650_;
}
else
{
lean_object* v___x_689_; uint8_t v___x_690_; 
v___x_689_ = l_Lean_trace_profiler_useHeartbeats;
v___x_690_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__6(v_opts_599_, v___x_689_);
if (v___x_690_ == 0)
{
lean_object* v___x_691_; lean_object* v___x_692_; double v___x_693_; double v___x_694_; double v___x_695_; 
v___x_691_ = l_Lean_trace_profiler_threshold;
v___x_692_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__11(v_opts_599_, v___x_691_);
v___x_693_ = lean_float_of_nat(v___x_692_);
lean_dec(v___x_692_);
v___x_694_ = lean_float_of_bits(4652007308841189376ULL);
v___x_695_ = lean_float_div(v___x_693_, v___x_694_);
v___y_684_ = v___x_695_;
goto v___jp_683_;
}
else
{
lean_object* v___x_696_; lean_object* v___x_697_; double v___x_698_; 
v___x_696_ = l_Lean_trace_profiler_threshold;
v___x_697_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__11(v_opts_599_, v___x_696_);
v___x_698_ = lean_float_of_nat(v___x_697_);
lean_dec(v___x_697_);
v___y_684_ = v___x_698_;
goto v___jp_683_;
}
}
v___jp_621_:
{
lean_object* v___y_625_; uint8_t v___y_626_; 
lean_inc(v___y_623_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8___redArg(v_oldTraces_601_, v_data_624_, v___y_623_, v___y_622_, v___y_614_, v___y_615_, v___y_616_, v___y_617_);
v___y_625_ = _res.v0;
v___y_626_ = _res.v1;
}
if (v___y_626_ == 0)
{
lean_object* v___y_627_; uint8_t v___y_628_; 
lean_dec(v___y_625_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9___redArg(v_fst_619_);
v___y_627_ = _res.v0;
v___y_628_ = _res.v1;
}
lean_dec(v_fst_619_);
struct lean_results_1 _res = {v___y_627_, v___y_628_};
return _res;
}
else
{
uint8_t v_tag_629_; 
lean_dec(v_fst_619_);
v_tag_629_ = 1;
struct lean_results_1 _res = {v___y_625_, v_tag_629_};
return _res;
}
}
v___jp_634_:
{
uint8_t v_result_637_; lean_object* v___x_638_; lean_object* v___x_639_; double v___x_640_; lean_object* v_data_641_; 
v_result_637_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__10(v_fst_619_);
v___x_638_ = lean_box(v_result_637_);
v___x_639_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_639_, 0, v___x_638_);
v___x_640_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_598_);
lean_inc_ref(v___x_639_);
lean_inc(v_cls_596_);
v_data_641_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_641_, 0, v_cls_596_);
lean_ctor_set(v_data_641_, 1, v___x_639_);
lean_ctor_set(v_data_641_, 2, v_tag_598_);
lean_ctor_set_float(v_data_641_, sizeof(void*)*3, v___x_640_);
lean_ctor_set_float(v_data_641_, sizeof(void*)*3 + 8, v___x_640_);
lean_ctor_set_uint8(v_data_641_, sizeof(void*)*3 + 16, v_collapsed_597_);
if (v___x_633_ == 0)
{
lean_dec_ref_known(v___x_639_, 1);
lean_dec(v_snd_631_);
lean_dec(v_fst_630_);
lean_dec_ref(v_tag_598_);
lean_dec(v_cls_596_);
v___y_622_ = v_a_636_;
v___y_623_ = v___y_635_;
v_data_624_ = v_data_641_;
goto v___jp_621_;
}
else
{
lean_object* v_data_642_; double v___x_643_; double v___x_644_; 
lean_dec_ref_known(v_data_641_, 3);
v_data_642_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_642_, 0, v_cls_596_);
lean_ctor_set(v_data_642_, 1, v___x_639_);
lean_ctor_set(v_data_642_, 2, v_tag_598_);
v___x_643_ = lean_unbox_float(v_fst_630_);
lean_dec(v_fst_630_);
lean_ctor_set_float(v_data_642_, sizeof(void*)*3, v___x_643_);
v___x_644_ = lean_unbox_float(v_snd_631_);
lean_dec(v_snd_631_);
lean_ctor_set_float(v_data_642_, sizeof(void*)*3 + 8, v___x_644_);
lean_ctor_set_uint8(v_data_642_, sizeof(void*)*3 + 16, v_collapsed_597_);
v___y_622_ = v_a_636_;
v___y_623_ = v___y_635_;
v_data_624_ = v_data_642_;
goto v___jp_621_;
}
}
v___jp_645_:
{
lean_object* v_ref_646_; lean_object* v___x_647_; 
v_ref_646_ = lean_ctor_get(v___y_616_, 2);
lean_inc(v___y_617_);
lean_inc_ref(v___y_616_);
lean_inc(v___y_615_);
lean_inc_ref(v___y_614_);
lean_inc(v___y_613_);
lean_inc_ref(v___y_612_);
lean_inc(v___y_611_);
lean_inc_ref(v___y_610_);
lean_inc(v___y_609_);
lean_inc(v___y_608_);
lean_inc_ref(v___y_607_);
lean_inc(v___y_606_);
lean_inc(v___y_605_);
lean_inc_ref(v___y_604_);
lean_inc(v_fst_619_);
v___x_647_ = lean_apply_16(v_msg_602_, v_fst_619_, v___y_604_, v___y_605_, v___y_606_, v___y_607_, v___y_608_, v___y_609_, v___y_610_, v___y_611_, v___y_612_, v___y_613_, v___y_614_, v___y_615_, v___y_616_, v___y_617_, lean_box(0));
if (lean_ptr_tag(v___x_647_) == 0)
{
lean_object* v_a_648_; 
v_a_648_ = lean_ctor_get(v___x_647_, 0);
lean_inc(v_a_648_);
lean_dec_ref_known(v___x_647_, 1);
v___y_635_ = v_ref_646_;
v_a_636_ = v_a_648_;
goto v___jp_634_;
}
else
{
lean_object* v___x_649_; 
lean_dec_ref_known(v___x_647_, 1);
v___x_649_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__1);
v___y_635_ = v_ref_646_;
v_a_636_ = v___x_649_;
goto v___jp_634_;
}
}
v___jp_650_:
{
if (v_clsEnabled_600_ == 0)
{
if (v___y_651_ == 0)
{
lean_object* v___x_652_; lean_object* v_traceState_653_; lean_object* v_env_654_; lean_object* v_nextMacroScope_655_; lean_object* v_ngen_656_; lean_object* v_auxDeclNGen_657_; lean_object* v_cache_658_; lean_object* v_recordedDeps_659_; lean_object* v_messages_660_; lean_object* v_infoState_661_; lean_object* v_snapshotTasks_662_; lean_object* v___x_664_; uint8_t v_isShared_665_; uint8_t v_isSharedCheck_682_; 
lean_dec(v_snd_631_);
lean_dec(v_fst_630_);
lean_dec_ref(v_msg_602_);
lean_dec_ref(v_tag_598_);
lean_dec(v_cls_596_);
v___x_652_ = lean_st_ref_take(v___y_617_);
v_traceState_653_ = lean_ctor_get(v___x_652_, 4);
v_env_654_ = lean_ctor_get(v___x_652_, 0);
v_nextMacroScope_655_ = lean_ctor_get(v___x_652_, 1);
v_ngen_656_ = lean_ctor_get(v___x_652_, 2);
v_auxDeclNGen_657_ = lean_ctor_get(v___x_652_, 3);
v_cache_658_ = lean_ctor_get(v___x_652_, 5);
v_recordedDeps_659_ = lean_ctor_get(v___x_652_, 6);
v_messages_660_ = lean_ctor_get(v___x_652_, 7);
v_infoState_661_ = lean_ctor_get(v___x_652_, 8);
v_snapshotTasks_662_ = lean_ctor_get(v___x_652_, 9);
v_isSharedCheck_682_ = !lean_is_exclusive(v___x_652_);
if (v_isSharedCheck_682_ == 0)
{
v___x_664_ = v___x_652_;
v_isShared_665_ = v_isSharedCheck_682_;
goto v_resetjp_663_;
}
else
{
lean_inc(v_snapshotTasks_662_);
lean_inc(v_infoState_661_);
lean_inc(v_messages_660_);
lean_inc(v_recordedDeps_659_);
lean_inc(v_cache_658_);
lean_inc(v_traceState_653_);
lean_inc(v_auxDeclNGen_657_);
lean_inc(v_ngen_656_);
lean_inc(v_nextMacroScope_655_);
lean_inc(v_env_654_);
lean_dec(v___x_652_);
v___x_664_ = lean_box(0);
v_isShared_665_ = v_isSharedCheck_682_;
goto v_resetjp_663_;
}
v_resetjp_663_:
{
uint64_t v_tid_666_; lean_object* v_traces_667_; lean_object* v___x_669_; uint8_t v_isShared_670_; uint8_t v_isSharedCheck_681_; 
v_tid_666_ = lean_ctor_get_uint64(v_traceState_653_, sizeof(void*)*1);
v_traces_667_ = lean_ctor_get(v_traceState_653_, 0);
v_isSharedCheck_681_ = !lean_is_exclusive(v_traceState_653_);
if (v_isSharedCheck_681_ == 0)
{
v___x_669_ = v_traceState_653_;
v_isShared_670_ = v_isSharedCheck_681_;
goto v_resetjp_668_;
}
else
{
lean_inc(v_traces_667_);
lean_dec(v_traceState_653_);
v___x_669_ = lean_box(0);
v_isShared_670_ = v_isSharedCheck_681_;
goto v_resetjp_668_;
}
v_resetjp_668_:
{
lean_object* v___x_671_; lean_object* v___x_673_; 
v___x_671_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_601_, v_traces_667_);
lean_dec_ref(v_traces_667_);
if (v_isShared_670_ == 0)
{
lean_ctor_set(v___x_669_, 0, v___x_671_);
v___x_673_ = v___x_669_;
goto v_reusejp_672_;
}
else
{
lean_object* v_reuseFailAlloc_680_; 
v_reuseFailAlloc_680_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_680_, 0, v___x_671_);
lean_ctor_set_uint64(v_reuseFailAlloc_680_, sizeof(void*)*1, v_tid_666_);
v___x_673_ = v_reuseFailAlloc_680_;
goto v_reusejp_672_;
}
v_reusejp_672_:
{
lean_object* v___x_675_; 
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 4, v___x_673_);
v___x_675_ = v___x_664_;
goto v_reusejp_674_;
}
else
{
lean_object* v_reuseFailAlloc_679_; 
v_reuseFailAlloc_679_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_679_, 0, v_env_654_);
lean_ctor_set(v_reuseFailAlloc_679_, 1, v_nextMacroScope_655_);
lean_ctor_set(v_reuseFailAlloc_679_, 2, v_ngen_656_);
lean_ctor_set(v_reuseFailAlloc_679_, 3, v_auxDeclNGen_657_);
lean_ctor_set(v_reuseFailAlloc_679_, 4, v___x_673_);
lean_ctor_set(v_reuseFailAlloc_679_, 5, v_cache_658_);
lean_ctor_set(v_reuseFailAlloc_679_, 6, v_recordedDeps_659_);
lean_ctor_set(v_reuseFailAlloc_679_, 7, v_messages_660_);
lean_ctor_set(v_reuseFailAlloc_679_, 8, v_infoState_661_);
lean_ctor_set(v_reuseFailAlloc_679_, 9, v_snapshotTasks_662_);
v___x_675_ = v_reuseFailAlloc_679_;
goto v_reusejp_674_;
}
v_reusejp_674_:
{
lean_object* v___x_676_; lean_object* v___y_677_; uint8_t v___y_678_; 
v___x_676_ = lean_st_ref_put(v___y_617_, v___x_675_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9___redArg(v_fst_619_);
v___y_677_ = _res.v0;
v___y_678_ = _res.v1;
}
lean_dec(v_fst_619_);
struct lean_results_1 _res = {v___y_677_, v___y_678_};
return _res;
}
}
}
}
}
else
{
goto v___jp_645_;
}
}
else
{
goto v___jp_645_;
}
}
v___jp_683_:
{
double v___x_685_; double v___x_686_; double v___x_687_; uint8_t v___x_688_; 
v___x_685_ = lean_unbox_float(v_snd_631_);
v___x_686_ = lean_unbox_float(v_fst_630_);
v___x_687_ = lean_float_sub(v___x_685_, v___x_686_);
v___x_688_ = lean_float_decLt(v___y_684_, v___x_687_);
v___y_651_ = v___x_688_;
goto v___jp_650_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___boxed(lean_object** _args){
lean_object* v_cls_699_ = _args[0];
lean_object* v_collapsed_700_ = _args[1];
lean_object* v_tag_701_ = _args[2];
lean_object* v_opts_702_ = _args[3];
lean_object* v_clsEnabled_703_ = _args[4];
lean_object* v_oldTraces_704_ = _args[5];
lean_object* v_msg_705_ = _args[6];
lean_object* v_resStartStop_706_ = _args[7];
lean_object* v___y_707_ = _args[8];
lean_object* v___y_708_ = _args[9];
lean_object* v___y_709_ = _args[10];
lean_object* v___y_710_ = _args[11];
lean_object* v___y_711_ = _args[12];
lean_object* v___y_712_ = _args[13];
lean_object* v___y_713_ = _args[14];
lean_object* v___y_714_ = _args[15];
lean_object* v___y_715_ = _args[16];
lean_object* v___y_716_ = _args[17];
lean_object* v___y_717_ = _args[18];
lean_object* v___y_718_ = _args[19];
lean_object* v___y_719_ = _args[20];
lean_object* v___y_720_ = _args[21];
lean_object* v___y_721_ = _args[22];
_start:
{
uint8_t v_collapsed_boxed_722_; uint8_t v_clsEnabled_boxed_723_; lean_object* v_res_724_; 
v_collapsed_boxed_722_ = lean_unbox(v_collapsed_700_);
v_clsEnabled_boxed_723_ = lean_unbox(v_clsEnabled_703_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7(v_cls_699_, v_collapsed_boxed_722_, v_tag_701_, v_opts_702_, v_clsEnabled_boxed_723_, v_oldTraces_704_, v_msg_705_, v_resStartStop_706_, v___y_707_, v___y_708_, v___y_709_, v___y_710_, v___y_711_, v___y_712_, v___y_713_, v___y_714_, v___y_715_, v___y_716_, v___y_717_, v___y_718_, v___y_719_, v___y_720_);
v_res_724_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_724_, 0, _res.v0);
}
lean_dec(v___y_720_);
lean_dec_ref(v___y_719_);
lean_dec(v___y_718_);
lean_dec_ref(v___y_717_);
lean_dec(v___y_716_);
lean_dec_ref(v___y_715_);
lean_dec(v___y_714_);
lean_dec_ref(v___y_713_);
lean_dec(v___y_712_);
lean_dec(v___y_711_);
lean_dec_ref(v___y_710_);
lean_dec(v___y_709_);
lean_dec(v___y_708_);
lean_dec_ref(v___y_707_);
lean_dec_ref(v_opts_702_);
return v_res_724_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__3(void){
_start:
{
lean_object* v___x_732_; 
v___x_732_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_732_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__4(void){
_start:
{
lean_object* v___x_733_; lean_object* v___x_734_; 
v___x_733_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__3, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__3);
v___x_734_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_734_, 0, v___x_733_);
return v___x_734_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5(void){
_start:
{
lean_object* v___x_735_; lean_object* v___x_736_; 
v___x_735_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__4, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__4);
v___x_736_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_736_, 0, v___x_735_);
lean_ctor_set(v___x_736_, 1, v___x_735_);
lean_ctor_set(v___x_736_, 2, v___x_735_);
lean_ctor_set(v___x_736_, 3, v___x_735_);
return v___x_736_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__6(void){
_start:
{
lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; 
v___x_737_ = lean_box(0);
v___x_738_ = lean_unsigned_to_nat(16u);
v___x_739_ = lean_mk_array(v___x_738_, v___x_737_);
return v___x_739_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__7(void){
_start:
{
lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; 
v___x_740_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__6, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__6_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__6);
v___x_741_ = lean_unsigned_to_nat(0u);
v___x_742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_742_, 0, v___x_741_);
lean_ctor_set(v___x_742_, 1, v___x_740_);
return v___x_742_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8(void){
_start:
{
lean_object* v___x_743_; lean_object* v___x_744_; 
v___x_743_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__7, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__7_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__7);
v___x_744_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_744_, 0, v___x_743_);
lean_ctor_set(v___x_744_, 1, v___x_743_);
lean_ctor_set(v___x_744_, 2, v___x_743_);
lean_ctor_set(v___x_744_, 3, v___x_743_);
return v___x_744_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10(void){
_start:
{
lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; 
v___x_747_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__9));
v___x_748_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__7, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__7_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__7);
v___x_749_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_749_, 0, v___x_748_);
lean_ctor_set(v___x_749_, 1, v___x_748_);
lean_ctor_set(v___x_749_, 2, v___x_748_);
lean_ctor_set(v___x_749_, 3, v___x_748_);
lean_ctor_set(v___x_749_, 4, v___x_747_);
lean_ctor_set(v___x_749_, 5, v___x_747_);
lean_ctor_set(v___x_749_, 6, v___x_748_);
return v___x_749_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__19(void){
_start:
{
lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; 
v___x_762_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__15));
v___x_763_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__18));
v___x_764_ = l_Lean_Name_append(v___x_763_, v___x_762_);
return v___x_764_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps(lean_object* v_a_765_, lean_object* v_a_766_, lean_object* v_a_767_, lean_object* v_a_768_, lean_object* v_a_769_, lean_object* v_a_770_, lean_object* v_a_771_, lean_object* v_a_772_, lean_object* v_a_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_, lean_object* v_a_777_, lean_object* v_a_778_){
_start:
{
lean_object* v___y_781_; lean_object* v_a_782_; lean_object* v_hypQueue_803_; lean_object* v___y_804_; lean_object* v___y_805_; lean_object* v___y_806_; lean_object* v___y_807_; lean_object* v___y_808_; lean_object* v___y_809_; lean_object* v___y_810_; lean_object* v___y_811_; lean_object* v___y_812_; lean_object* v___y_813_; lean_object* v___y_814_; lean_object* v___y_815_; lean_object* v___y_816_; lean_object* v___y_817_; lean_object* v_hypQueue_838_; lean_object* v___y_839_; lean_object* v___y_840_; lean_object* v___y_841_; lean_object* v___y_842_; lean_object* v___y_843_; lean_object* v___y_844_; lean_object* v___y_845_; lean_object* v___y_846_; lean_object* v___y_847_; lean_object* v___y_848_; lean_object* v___y_849_; lean_object* v___y_850_; lean_object* v___y_851_; lean_object* v___y_852_; lean_object* v_toCold_990_; lean_object* v_options_991_; uint8_t v_hasTrace_992_; 
v_toCold_990_ = lean_ctor_get(v_a_777_, 0);
v_options_991_ = lean_ctor_get(v_toCold_990_, 2);
v_hasTrace_992_ = lean_ctor_get_uint8(v_options_991_, sizeof(void*)*1);
if (v_hasTrace_992_ == 0)
{
lean_object* v___x_993_; lean_object* v_satExpr_994_; lean_object* v_hypQueue_995_; lean_object* v_usedHyps_996_; uint8_t v_didChange_997_; lean_object* v_theoryState_998_; lean_object* v_solverTimeBudgetMs_999_; lean_object* v_roundBudget_1000_; lean_object* v___x_1002_; uint8_t v_isShared_1003_; uint8_t v_isSharedCheck_1010_; 
v___x_993_ = lean_st_ref_take(v_a_766_);
v_satExpr_994_ = lean_ctor_get(v___x_993_, 0);
v_hypQueue_995_ = lean_ctor_get(v___x_993_, 1);
v_usedHyps_996_ = lean_ctor_get(v___x_993_, 2);
v_didChange_997_ = lean_ctor_get_uint8(v___x_993_, sizeof(void*)*6);
v_theoryState_998_ = lean_ctor_get(v___x_993_, 3);
v_solverTimeBudgetMs_999_ = lean_ctor_get(v___x_993_, 4);
v_roundBudget_1000_ = lean_ctor_get(v___x_993_, 5);
v_isSharedCheck_1010_ = !lean_is_exclusive(v___x_993_);
if (v_isSharedCheck_1010_ == 0)
{
v___x_1002_ = v___x_993_;
v_isShared_1003_ = v_isSharedCheck_1010_;
goto v_resetjp_1001_;
}
else
{
lean_inc(v_roundBudget_1000_);
lean_inc(v_solverTimeBudgetMs_999_);
lean_inc(v_theoryState_998_);
lean_inc(v_usedHyps_996_);
lean_inc(v_hypQueue_995_);
lean_inc(v_satExpr_994_);
lean_dec(v___x_993_);
v___x_1002_ = lean_box(0);
v_isShared_1003_ = v_isSharedCheck_1010_;
goto v_resetjp_1001_;
}
v_resetjp_1001_:
{
lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1007_; 
v___x_1004_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__0));
v___x_1005_ = l_Array_append___redArg(v_usedHyps_996_, v_hypQueue_995_);
if (v_isShared_1003_ == 0)
{
lean_ctor_set(v___x_1002_, 2, v___x_1005_);
lean_ctor_set(v___x_1002_, 1, v___x_1004_);
v___x_1007_ = v___x_1002_;
goto v_reusejp_1006_;
}
else
{
lean_object* v_reuseFailAlloc_1009_; 
v_reuseFailAlloc_1009_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1009_, 0, v_satExpr_994_);
lean_ctor_set(v_reuseFailAlloc_1009_, 1, v___x_1004_);
lean_ctor_set(v_reuseFailAlloc_1009_, 2, v___x_1005_);
lean_ctor_set(v_reuseFailAlloc_1009_, 3, v_theoryState_998_);
lean_ctor_set(v_reuseFailAlloc_1009_, 4, v_solverTimeBudgetMs_999_);
lean_ctor_set(v_reuseFailAlloc_1009_, 5, v_roundBudget_1000_);
lean_ctor_set_uint8(v_reuseFailAlloc_1009_, sizeof(void*)*6, v_didChange_997_);
v___x_1007_ = v_reuseFailAlloc_1009_;
goto v_reusejp_1006_;
}
v_reusejp_1006_:
{
lean_object* v___x_1008_; 
v___x_1008_ = lean_st_ref_put(v_a_766_, v___x_1007_);
v_hypQueue_838_ = v_hypQueue_995_;
v___y_839_ = v_a_765_;
v___y_840_ = v_a_766_;
v___y_841_ = v_a_767_;
v___y_842_ = v_a_768_;
v___y_843_ = v_a_769_;
v___y_844_ = v_a_770_;
v___y_845_ = v_a_771_;
v___y_846_ = v_a_772_;
v___y_847_ = v_a_773_;
v___y_848_ = v_a_774_;
v___y_849_ = v_a_775_;
v___y_850_ = v_a_776_;
v___y_851_ = v_a_777_;
v___y_852_ = v_a_778_;
goto v___jp_837_;
}
}
}
else
{
lean_object* v_inheritedTraceOptions_1011_; lean_object* v___f_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; uint8_t v___x_1016_; lean_object* v___y_1018_; lean_object* v___y_1019_; lean_object* v_a_1020_; lean_object* v___y_1034_; lean_object* v___y_1035_; lean_object* v_a_1036_; lean_object* v___y_1039_; lean_object* v___y_1040_; uint8_t v_a_1041_; lean_object* v___y_1045_; lean_object* v___y_1046_; lean_object* v___y_1047_; lean_object* v___y_1052_; lean_object* v___y_1053_; lean_object* v_a_1054_; lean_object* v___y_1065_; lean_object* v___y_1066_; lean_object* v_a_1067_; lean_object* v___y_1070_; lean_object* v___y_1071_; uint8_t v_a_1072_; lean_object* v___y_1076_; lean_object* v___y_1077_; lean_object* v___y_1078_; 
v_inheritedTraceOptions_1011_ = lean_ctor_get(v_toCold_990_, 11);
v___f_1012_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__11));
v___x_1013_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__15));
v___x_1014_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__16));
v___x_1015_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__19, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__19_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__19);
v___x_1016_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1011_, v_options_991_, v___x_1015_);
if (v___x_1016_ == 0)
{
lean_object* v___x_1397_; uint8_t v___x_1398_; 
v___x_1397_ = l_Lean_trace_profiler;
v___x_1398_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__6(v_options_991_, v___x_1397_);
if (v___x_1398_ == 0)
{
lean_object* v___x_1399_; lean_object* v_satExpr_1400_; lean_object* v_hypQueue_1401_; lean_object* v_usedHyps_1402_; uint8_t v_didChange_1403_; lean_object* v_theoryState_1404_; lean_object* v_solverTimeBudgetMs_1405_; lean_object* v_roundBudget_1406_; lean_object* v___x_1408_; uint8_t v_isShared_1409_; uint8_t v_isSharedCheck_1416_; 
v___x_1399_ = lean_st_ref_take(v_a_766_);
v_satExpr_1400_ = lean_ctor_get(v___x_1399_, 0);
v_hypQueue_1401_ = lean_ctor_get(v___x_1399_, 1);
v_usedHyps_1402_ = lean_ctor_get(v___x_1399_, 2);
v_didChange_1403_ = lean_ctor_get_uint8(v___x_1399_, sizeof(void*)*6);
v_theoryState_1404_ = lean_ctor_get(v___x_1399_, 3);
v_solverTimeBudgetMs_1405_ = lean_ctor_get(v___x_1399_, 4);
v_roundBudget_1406_ = lean_ctor_get(v___x_1399_, 5);
v_isSharedCheck_1416_ = !lean_is_exclusive(v___x_1399_);
if (v_isSharedCheck_1416_ == 0)
{
v___x_1408_ = v___x_1399_;
v_isShared_1409_ = v_isSharedCheck_1416_;
goto v_resetjp_1407_;
}
else
{
lean_inc(v_roundBudget_1406_);
lean_inc(v_solverTimeBudgetMs_1405_);
lean_inc(v_theoryState_1404_);
lean_inc(v_usedHyps_1402_);
lean_inc(v_hypQueue_1401_);
lean_inc(v_satExpr_1400_);
lean_dec(v___x_1399_);
v___x_1408_ = lean_box(0);
v_isShared_1409_ = v_isSharedCheck_1416_;
goto v_resetjp_1407_;
}
v_resetjp_1407_:
{
lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1413_; 
v___x_1410_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__0));
v___x_1411_ = l_Array_append___redArg(v_usedHyps_1402_, v_hypQueue_1401_);
if (v_isShared_1409_ == 0)
{
lean_ctor_set(v___x_1408_, 2, v___x_1411_);
lean_ctor_set(v___x_1408_, 1, v___x_1410_);
v___x_1413_ = v___x_1408_;
goto v_reusejp_1412_;
}
else
{
lean_object* v_reuseFailAlloc_1415_; 
v_reuseFailAlloc_1415_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1415_, 0, v_satExpr_1400_);
lean_ctor_set(v_reuseFailAlloc_1415_, 1, v___x_1410_);
lean_ctor_set(v_reuseFailAlloc_1415_, 2, v___x_1411_);
lean_ctor_set(v_reuseFailAlloc_1415_, 3, v_theoryState_1404_);
lean_ctor_set(v_reuseFailAlloc_1415_, 4, v_solverTimeBudgetMs_1405_);
lean_ctor_set(v_reuseFailAlloc_1415_, 5, v_roundBudget_1406_);
lean_ctor_set_uint8(v_reuseFailAlloc_1415_, sizeof(void*)*6, v_didChange_1403_);
v___x_1413_ = v_reuseFailAlloc_1415_;
goto v_reusejp_1412_;
}
v_reusejp_1412_:
{
lean_object* v___x_1414_; 
v___x_1414_ = lean_st_ref_put(v_a_766_, v___x_1413_);
v_hypQueue_838_ = v_hypQueue_1401_;
v___y_839_ = v_a_765_;
v___y_840_ = v_a_766_;
v___y_841_ = v_a_767_;
v___y_842_ = v_a_768_;
v___y_843_ = v_a_769_;
v___y_844_ = v_a_770_;
v___y_845_ = v_a_771_;
v___y_846_ = v_a_772_;
v___y_847_ = v_a_773_;
v___y_848_ = v_a_774_;
v___y_849_ = v_a_775_;
v___y_850_ = v_a_776_;
v___y_851_ = v_a_777_;
v___y_852_ = v_a_778_;
goto v___jp_837_;
}
}
}
else
{
goto v___jp_1082_;
}
}
else
{
goto v___jp_1082_;
}
v___jp_1017_:
{
lean_object* v___x_1021_; double v___x_1022_; double v___x_1023_; double v___x_1024_; double v___x_1025_; double v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; 
v___x_1021_ = lean_io_mono_nanos_now();
v___x_1022_ = lean_float_of_nat(v___y_1019_);
lean_dec(v___y_1019_);
v___x_1023_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1024_ = lean_float_div(v___x_1022_, v___x_1023_);
v___x_1025_ = lean_float_of_nat(v___x_1021_);
lean_dec(v___x_1021_);
v___x_1026_ = lean_float_div(v___x_1025_, v___x_1023_);
v___x_1027_ = lean_box_float(v___x_1024_);
v___x_1028_ = lean_box_float(v___x_1026_);
v___x_1029_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1029_, 0, v___x_1027_);
lean_ctor_set(v___x_1029_, 1, v___x_1028_);
v___x_1030_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1030_, 0, v_a_1020_);
lean_ctor_set(v___x_1030_, 1, v___x_1029_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7(v___x_1013_, v_hasTrace_992_, v___x_1014_, v_options_991_, v___x_1016_, v___y_1018_, v___f_1012_, v___x_1030_, v_a_765_, v_a_766_, v_a_767_, v_a_768_, v_a_769_, v_a_770_, v_a_771_, v_a_772_, v_a_773_, v_a_774_, v_a_775_, v_a_776_, v_a_777_, v_a_778_);
}
v___jp_1033_:
{
lean_object* v___x_1037_; 
v___x_1037_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1037_, 0, v_a_1036_);
v___y_1018_ = v___y_1034_;
v___y_1019_ = v___y_1035_;
v_a_1020_ = v___x_1037_;
goto v___jp_1017_;
}
v___jp_1038_:
{
lean_object* v___x_1042_; lean_object* v___x_1043_; 
v___x_1042_ = lean_box(v_a_1041_);
v___x_1043_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1043_, 0, v___x_1042_);
v___y_1018_ = v___y_1039_;
v___y_1019_ = v___y_1040_;
v_a_1020_ = v___x_1043_;
goto v___jp_1017_;
}
v___jp_1044_:
{
if (lean_ptr_tag(v___y_1047_) == 0)
{
lean_object* v_a_1048_; uint8_t v___x_1049_; 
v_a_1048_ = lean_ctor_get(v___y_1047_, 0);
lean_inc(v_a_1048_);
lean_dec_ref_known(v___y_1047_, 1);
v___x_1049_ = lean_unbox(v_a_1048_);
lean_dec(v_a_1048_);
v___y_1039_ = v___y_1045_;
v___y_1040_ = v___y_1046_;
v_a_1041_ = v___x_1049_;
goto v___jp_1038_;
}
else
{
lean_object* v_a_1050_; 
v_a_1050_ = lean_ctor_get(v___y_1047_, 0);
lean_inc(v_a_1050_);
lean_dec_ref_known(v___y_1047_, 1);
v___y_1034_ = v___y_1045_;
v___y_1035_ = v___y_1046_;
v_a_1036_ = v_a_1050_;
goto v___jp_1033_;
}
}
v___jp_1051_:
{
lean_object* v___x_1055_; double v___x_1056_; double v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; 
v___x_1055_ = lean_io_get_num_heartbeats();
v___x_1056_ = lean_float_of_nat(v___y_1053_);
lean_dec(v___y_1053_);
v___x_1057_ = lean_float_of_nat(v___x_1055_);
lean_dec(v___x_1055_);
v___x_1058_ = lean_box_float(v___x_1056_);
v___x_1059_ = lean_box_float(v___x_1057_);
v___x_1060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1060_, 0, v___x_1058_);
lean_ctor_set(v___x_1060_, 1, v___x_1059_);
v___x_1061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1061_, 0, v_a_1054_);
lean_ctor_set(v___x_1061_, 1, v___x_1060_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7(v___x_1013_, v_hasTrace_992_, v___x_1014_, v_options_991_, v___x_1016_, v___y_1052_, v___f_1012_, v___x_1061_, v_a_765_, v_a_766_, v_a_767_, v_a_768_, v_a_769_, v_a_770_, v_a_771_, v_a_772_, v_a_773_, v_a_774_, v_a_775_, v_a_776_, v_a_777_, v_a_778_);
}
v___jp_1064_:
{
lean_object* v___x_1068_; 
v___x_1068_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1068_, 0, v_a_1067_);
v___y_1052_ = v___y_1066_;
v___y_1053_ = v___y_1065_;
v_a_1054_ = v___x_1068_;
goto v___jp_1051_;
}
v___jp_1069_:
{
lean_object* v___x_1073_; lean_object* v___x_1074_; 
v___x_1073_ = lean_box(v_a_1072_);
v___x_1074_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1074_, 0, v___x_1073_);
v___y_1052_ = v___y_1071_;
v___y_1053_ = v___y_1070_;
v_a_1054_ = v___x_1074_;
goto v___jp_1051_;
}
v___jp_1075_:
{
if (lean_ptr_tag(v___y_1078_) == 0)
{
lean_object* v_a_1079_; uint8_t v___x_1080_; 
v_a_1079_ = lean_ctor_get(v___y_1078_, 0);
lean_inc(v_a_1079_);
lean_dec_ref_known(v___y_1078_, 1);
v___x_1080_ = lean_unbox(v_a_1079_);
lean_dec(v_a_1079_);
v___y_1070_ = v___y_1077_;
v___y_1071_ = v___y_1076_;
v_a_1072_ = v___x_1080_;
goto v___jp_1069_;
}
else
{
lean_object* v_a_1081_; 
v_a_1081_ = lean_ctor_get(v___y_1078_, 0);
lean_inc(v_a_1081_);
lean_dec_ref_known(v___y_1078_, 1);
v___y_1065_ = v___y_1077_;
v___y_1066_ = v___y_1076_;
v_a_1067_ = v_a_1081_;
goto v___jp_1064_;
}
}
v___jp_1082_:
{
lean_object* v___y_1083_; uint8_t v___y_1084_; lean_object* v___x_1085_; uint8_t v___x_1086_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___redArg(v_a_778_);
v___y_1083_ = _res.v0;
v___y_1084_ = _res.v1;
}
v___x_1085_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1086_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__6(v_options_991_, v___x_1085_);
if (v___x_1086_ == 0)
{
lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v_satExpr_1089_; lean_object* v_hypQueue_1090_; lean_object* v_usedHyps_1091_; uint8_t v_didChange_1092_; lean_object* v_theoryState_1093_; lean_object* v_solverTimeBudgetMs_1094_; lean_object* v_roundBudget_1095_; lean_object* v___x_1097_; uint8_t v_isShared_1098_; uint8_t v_isSharedCheck_1241_; 
v___x_1087_ = lean_io_mono_nanos_now();
v___x_1088_ = lean_st_ref_take(v_a_766_);
v_satExpr_1089_ = lean_ctor_get(v___x_1088_, 0);
v_hypQueue_1090_ = lean_ctor_get(v___x_1088_, 1);
v_usedHyps_1091_ = lean_ctor_get(v___x_1088_, 2);
v_didChange_1092_ = lean_ctor_get_uint8(v___x_1088_, sizeof(void*)*6);
v_theoryState_1093_ = lean_ctor_get(v___x_1088_, 3);
v_solverTimeBudgetMs_1094_ = lean_ctor_get(v___x_1088_, 4);
v_roundBudget_1095_ = lean_ctor_get(v___x_1088_, 5);
v_isSharedCheck_1241_ = !lean_is_exclusive(v___x_1088_);
if (v_isSharedCheck_1241_ == 0)
{
v___x_1097_ = v___x_1088_;
v_isShared_1098_ = v_isSharedCheck_1241_;
goto v_resetjp_1096_;
}
else
{
lean_inc(v_roundBudget_1095_);
lean_inc(v_solverTimeBudgetMs_1094_);
lean_inc(v_theoryState_1093_);
lean_inc(v_usedHyps_1091_);
lean_inc(v_hypQueue_1090_);
lean_inc(v_satExpr_1089_);
lean_dec(v___x_1088_);
v___x_1097_ = lean_box(0);
v_isShared_1098_ = v_isSharedCheck_1241_;
goto v_resetjp_1096_;
}
v_resetjp_1096_:
{
lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1103_; 
v___x_1099_ = lean_unsigned_to_nat(0u);
v___x_1100_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__0));
v___x_1101_ = l_Array_append___redArg(v_usedHyps_1091_, v_hypQueue_1090_);
if (v_isShared_1098_ == 0)
{
lean_ctor_set(v___x_1097_, 2, v___x_1101_);
lean_ctor_set(v___x_1097_, 1, v___x_1100_);
v___x_1103_ = v___x_1097_;
goto v_reusejp_1102_;
}
else
{
lean_object* v_reuseFailAlloc_1240_; 
v_reuseFailAlloc_1240_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1240_, 0, v_satExpr_1089_);
lean_ctor_set(v_reuseFailAlloc_1240_, 1, v___x_1100_);
lean_ctor_set(v_reuseFailAlloc_1240_, 2, v___x_1101_);
lean_ctor_set(v_reuseFailAlloc_1240_, 3, v_theoryState_1093_);
lean_ctor_set(v_reuseFailAlloc_1240_, 4, v_solverTimeBudgetMs_1094_);
lean_ctor_set(v_reuseFailAlloc_1240_, 5, v_roundBudget_1095_);
lean_ctor_set_uint8(v_reuseFailAlloc_1240_, sizeof(void*)*6, v_didChange_1092_);
v___x_1103_ = v_reuseFailAlloc_1240_;
goto v_reusejp_1102_;
}
v_reusejp_1102_:
{
lean_object* v___x_1104_; lean_object* v___x_1105_; uint8_t v___x_1106_; 
v___x_1104_ = lean_st_ref_put(v_a_766_, v___x_1103_);
v___x_1105_ = lean_array_get_size(v_hypQueue_1090_);
v___x_1106_ = lean_nat_dec_eq(v___x_1105_, v___x_1099_);
if (v___x_1106_ == 0)
{
lean_object* v___x_1107_; size_t v_sz_1108_; size_t v___x_1109_; lean_object* v___x_1110_; lean_object* v_fst_1111_; lean_object* v_snd_1112_; size_t v_sz_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; uint8_t v___x_1116_; 
v___x_1107_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__1));
v_sz_1108_ = lean_array_size(v_hypQueue_1090_);
v___x_1109_ = ((size_t)0ULL);
v___x_1110_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__3(v_hypQueue_1090_, v_sz_1108_, v___x_1109_, v___x_1107_);
lean_dec_ref(v_hypQueue_1090_);
v_fst_1111_ = lean_ctor_get(v___x_1110_, 0);
lean_inc(v_fst_1111_);
v_snd_1112_ = lean_ctor_get(v___x_1110_, 1);
lean_inc(v_snd_1112_);
lean_dec_ref(v___x_1110_);
v_sz_1113_ = lean_array_size(v_fst_1111_);
v___x_1114_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__4(v_sz_1113_, v___x_1109_, v_fst_1111_);
v___x_1115_ = lean_array_get_size(v_snd_1112_);
v___x_1116_ = lean_nat_dec_eq(v___x_1115_, v___x_1099_);
if (v___x_1116_ == 0)
{
lean_object* v_goal_1117_; lean_object* v_tacticContext_1118_; lean_object* v___x_1119_; lean_object* v_config_1120_; lean_object* v_mode_1121_; lean_object* v_timeout_1122_; uint8_t v_trimProofs_1123_; uint8_t v_binaryProofs_1124_; uint8_t v_acNf_1125_; uint8_t v_andFlattening_1126_; uint8_t v_embeddedConstraintSubst_1127_; uint8_t v_graphviz_1128_; lean_object* v_maxSteps_1129_; uint8_t v_solverMode_1130_; uint8_t v_uf_1131_; lean_object* v_cegarRounds_1132_; uint8_t v_eprSymBreak_1133_; uint8_t v_eprProjections_1134_; uint8_t v_eprRepairStratification_1135_; lean_object* v___x_1137_; uint8_t v_isShared_1138_; uint8_t v_isSharedCheck_1236_; 
v_goal_1117_ = lean_ctor_get(v_a_765_, 0);
v_tacticContext_1118_ = lean_ctor_get(v_a_765_, 2);
lean_inc_ref(v_tacticContext_1118_);
v___x_1119_ = l_Lean_Meta_Tactic_BVDecide_TacticContext_preProcessContext(v_tacticContext_1118_);
v_config_1120_ = lean_ctor_get(v___x_1119_, 0);
lean_inc_ref(v_config_1120_);
v_mode_1121_ = lean_ctor_get(v___x_1119_, 1);
lean_inc(v_mode_1121_);
lean_dec_ref(v___x_1119_);
v_timeout_1122_ = lean_ctor_get(v_config_1120_, 0);
v_trimProofs_1123_ = lean_ctor_get_uint8(v_config_1120_, sizeof(void*)*3);
v_binaryProofs_1124_ = lean_ctor_get_uint8(v_config_1120_, sizeof(void*)*3 + 1);
v_acNf_1125_ = lean_ctor_get_uint8(v_config_1120_, sizeof(void*)*3 + 2);
v_andFlattening_1126_ = lean_ctor_get_uint8(v_config_1120_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_1127_ = lean_ctor_get_uint8(v_config_1120_, sizeof(void*)*3 + 4);
v_graphviz_1128_ = lean_ctor_get_uint8(v_config_1120_, sizeof(void*)*3 + 8);
v_maxSteps_1129_ = lean_ctor_get(v_config_1120_, 1);
v_solverMode_1130_ = lean_ctor_get_uint8(v_config_1120_, sizeof(void*)*3 + 10);
v_uf_1131_ = lean_ctor_get_uint8(v_config_1120_, sizeof(void*)*3 + 11);
v_cegarRounds_1132_ = lean_ctor_get(v_config_1120_, 2);
v_eprSymBreak_1133_ = lean_ctor_get_uint8(v_config_1120_, sizeof(void*)*3 + 13);
v_eprProjections_1134_ = lean_ctor_get_uint8(v_config_1120_, sizeof(void*)*3 + 14);
v_eprRepairStratification_1135_ = lean_ctor_get_uint8(v_config_1120_, sizeof(void*)*3 + 15);
v_isSharedCheck_1236_ = !lean_is_exclusive(v_config_1120_);
if (v_isSharedCheck_1236_ == 0)
{
v___x_1137_ = v_config_1120_;
v_isShared_1138_ = v_isSharedCheck_1236_;
goto v_resetjp_1136_;
}
else
{
lean_inc(v_cegarRounds_1132_);
lean_inc(v_maxSteps_1129_);
lean_inc(v_timeout_1122_);
lean_dec(v_config_1120_);
v___x_1137_ = lean_box(0);
v_isShared_1138_ = v_isSharedCheck_1236_;
goto v_resetjp_1136_;
}
v_resetjp_1136_:
{
size_t v_sz_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1144_; 
v_sz_1139_ = lean_array_size(v_snd_1112_);
v___x_1140_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__4(v_sz_1139_, v___x_1109_, v_snd_1112_);
v___x_1141_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1141_, 0, v___x_1140_);
lean_inc(v_goal_1117_);
v___x_1142_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1142_, 0, v_goal_1117_);
if (v_isShared_1138_ == 0)
{
v___x_1144_ = v___x_1137_;
goto v_reusejp_1143_;
}
else
{
lean_object* v_reuseFailAlloc_1235_; 
v_reuseFailAlloc_1235_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_1235_, 0, v_timeout_1122_);
lean_ctor_set(v_reuseFailAlloc_1235_, 1, v_maxSteps_1129_);
lean_ctor_set(v_reuseFailAlloc_1235_, 2, v_cegarRounds_1132_);
lean_ctor_set_uint8(v_reuseFailAlloc_1235_, sizeof(void*)*3, v_trimProofs_1123_);
lean_ctor_set_uint8(v_reuseFailAlloc_1235_, sizeof(void*)*3 + 1, v_binaryProofs_1124_);
lean_ctor_set_uint8(v_reuseFailAlloc_1235_, sizeof(void*)*3 + 2, v_acNf_1125_);
lean_ctor_set_uint8(v_reuseFailAlloc_1235_, sizeof(void*)*3 + 3, v_andFlattening_1126_);
lean_ctor_set_uint8(v_reuseFailAlloc_1235_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_1127_);
lean_ctor_set_uint8(v_reuseFailAlloc_1235_, sizeof(void*)*3 + 8, v_graphviz_1128_);
lean_ctor_set_uint8(v_reuseFailAlloc_1235_, sizeof(void*)*3 + 10, v_solverMode_1130_);
lean_ctor_set_uint8(v_reuseFailAlloc_1235_, sizeof(void*)*3 + 11, v_uf_1131_);
lean_ctor_set_uint8(v_reuseFailAlloc_1235_, sizeof(void*)*3 + 13, v_eprSymBreak_1133_);
lean_ctor_set_uint8(v_reuseFailAlloc_1235_, sizeof(void*)*3 + 14, v_eprProjections_1134_);
lean_ctor_set_uint8(v_reuseFailAlloc_1235_, sizeof(void*)*3 + 15, v_eprRepairStratification_1135_);
v___x_1144_ = v_reuseFailAlloc_1235_;
goto v_reusejp_1143_;
}
v_reusejp_1143_:
{
lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v_theoryState_1149_; lean_object* v_satExpr_1150_; lean_object* v_hypQueue_1151_; lean_object* v_usedHyps_1152_; uint8_t v_didChange_1153_; lean_object* v_solverTimeBudgetMs_1154_; lean_object* v_roundBudget_1155_; lean_object* v___x_1157_; uint8_t v_isShared_1158_; uint8_t v_isSharedCheck_1234_; 
lean_ctor_set_uint8(v___x_1144_, sizeof(void*)*3 + 5, v___x_1116_);
lean_ctor_set_uint8(v___x_1144_, sizeof(void*)*3 + 6, v___x_1116_);
lean_ctor_set_uint8(v___x_1144_, sizeof(void*)*3 + 7, v___x_1116_);
lean_ctor_set_uint8(v___x_1144_, sizeof(void*)*3 + 9, v___x_1116_);
lean_ctor_set_uint8(v___x_1144_, sizeof(void*)*3 + 12, v___x_1116_);
v___x_1145_ = lean_box(v_hasTrace_992_);
v___x_1146_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1146_, 0, v___x_1145_);
v___x_1147_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessContext_new(v_mode_1121_, v___x_1144_, v___x_1146_);
lean_dec_ref_known(v___x_1146_, 1);
v___x_1148_ = lean_st_ref_take(v_a_766_);
v_theoryState_1149_ = lean_ctor_get(v___x_1148_, 3);
v_satExpr_1150_ = lean_ctor_get(v___x_1148_, 0);
v_hypQueue_1151_ = lean_ctor_get(v___x_1148_, 1);
v_usedHyps_1152_ = lean_ctor_get(v___x_1148_, 2);
v_didChange_1153_ = lean_ctor_get_uint8(v___x_1148_, sizeof(void*)*6);
v_solverTimeBudgetMs_1154_ = lean_ctor_get(v___x_1148_, 4);
v_roundBudget_1155_ = lean_ctor_get(v___x_1148_, 5);
v_isSharedCheck_1234_ = !lean_is_exclusive(v___x_1148_);
if (v_isSharedCheck_1234_ == 0)
{
v___x_1157_ = v___x_1148_;
v_isShared_1158_ = v_isSharedCheck_1234_;
goto v_resetjp_1156_;
}
else
{
lean_inc(v_roundBudget_1155_);
lean_inc(v_solverTimeBudgetMs_1154_);
lean_inc(v_theoryState_1149_);
lean_inc(v_usedHyps_1152_);
lean_inc(v_hypQueue_1151_);
lean_inc(v_satExpr_1150_);
lean_dec(v___x_1148_);
v___x_1157_ = lean_box(0);
v_isShared_1158_ = v_isSharedCheck_1234_;
goto v_resetjp_1156_;
}
v_resetjp_1156_:
{
lean_object* v_funState_1159_; lean_object* v_bitvecState_1160_; lean_object* v_eprState_1161_; lean_object* v_preprocessCaches_1162_; lean_object* v_satSolver_1163_; lean_object* v___x_1165_; uint8_t v_isShared_1166_; uint8_t v_isSharedCheck_1233_; 
v_funState_1159_ = lean_ctor_get(v_theoryState_1149_, 0);
v_bitvecState_1160_ = lean_ctor_get(v_theoryState_1149_, 1);
v_eprState_1161_ = lean_ctor_get(v_theoryState_1149_, 2);
v_preprocessCaches_1162_ = lean_ctor_get(v_theoryState_1149_, 3);
v_satSolver_1163_ = lean_ctor_get(v_theoryState_1149_, 4);
v_isSharedCheck_1233_ = !lean_is_exclusive(v_theoryState_1149_);
if (v_isSharedCheck_1233_ == 0)
{
v___x_1165_ = v_theoryState_1149_;
v_isShared_1166_ = v_isSharedCheck_1233_;
goto v_resetjp_1164_;
}
else
{
lean_inc(v_satSolver_1163_);
lean_inc(v_preprocessCaches_1162_);
lean_inc(v_eprState_1161_);
lean_inc(v_bitvecState_1160_);
lean_inc(v_funState_1159_);
lean_dec(v_theoryState_1149_);
v___x_1165_ = lean_box(0);
v_isShared_1166_ = v_isSharedCheck_1233_;
goto v_resetjp_1164_;
}
v_resetjp_1164_:
{
lean_object* v___x_1167_; lean_object* v___x_1169_; 
v___x_1167_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5);
if (v_isShared_1166_ == 0)
{
lean_ctor_set(v___x_1165_, 3, v___x_1167_);
v___x_1169_ = v___x_1165_;
goto v_reusejp_1168_;
}
else
{
lean_object* v_reuseFailAlloc_1232_; 
v_reuseFailAlloc_1232_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1232_, 0, v_funState_1159_);
lean_ctor_set(v_reuseFailAlloc_1232_, 1, v_bitvecState_1160_);
lean_ctor_set(v_reuseFailAlloc_1232_, 2, v_eprState_1161_);
lean_ctor_set(v_reuseFailAlloc_1232_, 3, v___x_1167_);
lean_ctor_set(v_reuseFailAlloc_1232_, 4, v_satSolver_1163_);
v___x_1169_ = v_reuseFailAlloc_1232_;
goto v_reusejp_1168_;
}
v_reusejp_1168_:
{
lean_object* v___x_1171_; 
if (v_isShared_1158_ == 0)
{
lean_ctor_set(v___x_1157_, 3, v___x_1169_);
v___x_1171_ = v___x_1157_;
goto v_reusejp_1170_;
}
else
{
lean_object* v_reuseFailAlloc_1231_; 
v_reuseFailAlloc_1231_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1231_, 0, v_satExpr_1150_);
lean_ctor_set(v_reuseFailAlloc_1231_, 1, v_hypQueue_1151_);
lean_ctor_set(v_reuseFailAlloc_1231_, 2, v_usedHyps_1152_);
lean_ctor_set(v_reuseFailAlloc_1231_, 3, v___x_1169_);
lean_ctor_set(v_reuseFailAlloc_1231_, 4, v_solverTimeBudgetMs_1154_);
lean_ctor_set(v_reuseFailAlloc_1231_, 5, v_roundBudget_1155_);
lean_ctor_set_uint8(v_reuseFailAlloc_1231_, sizeof(void*)*6, v_didChange_1153_);
v___x_1171_ = v_reuseFailAlloc_1231_;
goto v_reusejp_1170_;
}
v_reusejp_1170_:
{
lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v_typeAnalysis_1178_; lean_object* v_target_1179_; lean_object* v_hypotheses_1180_; uint8_t v_didChange_1181_; lean_object* v_eprBvProblem_1182_; lean_object* v___x_1184_; uint8_t v_isShared_1185_; uint8_t v_isSharedCheck_1229_; 
v___x_1172_ = lean_st_ref_put(v_a_766_, v___x_1171_);
v___x_1173_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8);
v___x_1174_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10);
v___x_1175_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_1175_, 0, v___x_1167_);
lean_ctor_set(v___x_1175_, 1, v___x_1173_);
lean_ctor_set(v___x_1175_, 2, v___x_1142_);
lean_ctor_set(v___x_1175_, 3, v___x_1100_);
lean_ctor_set(v___x_1175_, 4, v___x_1174_);
lean_ctor_set_uint8(v___x_1175_, sizeof(void*)*5, v___x_1116_);
v___x_1176_ = lean_st_mk_ref(v___x_1175_);
v___x_1177_ = lean_st_ref_take(v___x_1176_);
v_typeAnalysis_1178_ = lean_ctor_get(v___x_1177_, 1);
v_target_1179_ = lean_ctor_get(v___x_1177_, 2);
v_hypotheses_1180_ = lean_ctor_get(v___x_1177_, 3);
v_didChange_1181_ = lean_ctor_get_uint8(v___x_1177_, sizeof(void*)*5);
v_eprBvProblem_1182_ = lean_ctor_get(v___x_1177_, 4);
v_isSharedCheck_1229_ = !lean_is_exclusive(v___x_1177_);
if (v_isSharedCheck_1229_ == 0)
{
lean_object* v_unused_1230_; 
v_unused_1230_ = lean_ctor_get(v___x_1177_, 0);
lean_dec(v_unused_1230_);
v___x_1184_ = v___x_1177_;
v_isShared_1185_ = v_isSharedCheck_1229_;
goto v_resetjp_1183_;
}
else
{
lean_inc(v_eprBvProblem_1182_);
lean_inc(v_hypotheses_1180_);
lean_inc(v_target_1179_);
lean_inc(v_typeAnalysis_1178_);
lean_dec(v___x_1177_);
v___x_1184_ = lean_box(0);
v_isShared_1185_ = v_isSharedCheck_1229_;
goto v_resetjp_1183_;
}
v_resetjp_1183_:
{
lean_object* v___x_1187_; 
if (v_isShared_1185_ == 0)
{
lean_ctor_set(v___x_1184_, 0, v_preprocessCaches_1162_);
v___x_1187_ = v___x_1184_;
goto v_reusejp_1186_;
}
else
{
lean_object* v_reuseFailAlloc_1228_; 
v_reuseFailAlloc_1228_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1228_, 0, v_preprocessCaches_1162_);
lean_ctor_set(v_reuseFailAlloc_1228_, 1, v_typeAnalysis_1178_);
lean_ctor_set(v_reuseFailAlloc_1228_, 2, v_target_1179_);
lean_ctor_set(v_reuseFailAlloc_1228_, 3, v_hypotheses_1180_);
lean_ctor_set(v_reuseFailAlloc_1228_, 4, v_eprBvProblem_1182_);
lean_ctor_set_uint8(v_reuseFailAlloc_1228_, sizeof(void*)*5, v_didChange_1181_);
v___x_1187_ = v_reuseFailAlloc_1228_;
goto v_reusejp_1186_;
}
v_reusejp_1186_:
{
lean_object* v___x_1188_; lean_object* v___y_1189_; uint8_t v___y_1190_; 
v___x_1188_ = lean_st_ref_put(v___x_1176_, v___x_1187_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize(v___x_1141_, v___x_1147_, v___x_1176_, v_a_770_, v_a_771_, v_a_772_, v_a_773_, v_a_774_, v_a_775_, v_a_776_, v_a_777_, v_a_778_);
v___y_1189_ = _res.v0;
v___y_1190_ = _res.v1;
}
lean_dec_ref(v___x_1147_);
lean_dec_ref_known(v___x_1141_, 1);
if (v___y_1190_ == 0)
{
lean_object* v___x_1191_; lean_object* v_hypotheses_1192_; lean_object* v___x_1193_; lean_object* v_caches_1194_; lean_object* v___x_1195_; lean_object* v_theoryState_1196_; lean_object* v_satExpr_1197_; lean_object* v_hypQueue_1198_; lean_object* v_usedHyps_1199_; uint8_t v_didChange_1200_; lean_object* v_solverTimeBudgetMs_1201_; lean_object* v_roundBudget_1202_; lean_object* v___x_1204_; uint8_t v_isShared_1205_; uint8_t v_isSharedCheck_1227_; 
v___x_1191_ = lean_st_ref_get(v___x_1176_);
v_hypotheses_1192_ = lean_ctor_get(v___x_1191_, 3);
lean_inc_ref(v_hypotheses_1192_);
lean_dec(v___x_1191_);
v___x_1193_ = lean_st_ref_get(v___x_1176_);
lean_dec(v___x_1176_);
v_caches_1194_ = lean_ctor_get(v___x_1193_, 0);
lean_inc_ref(v_caches_1194_);
lean_dec(v___x_1193_);
v___x_1195_ = lean_st_ref_take(v_a_766_);
v_theoryState_1196_ = lean_ctor_get(v___x_1195_, 3);
v_satExpr_1197_ = lean_ctor_get(v___x_1195_, 0);
v_hypQueue_1198_ = lean_ctor_get(v___x_1195_, 1);
v_usedHyps_1199_ = lean_ctor_get(v___x_1195_, 2);
v_didChange_1200_ = lean_ctor_get_uint8(v___x_1195_, sizeof(void*)*6);
v_solverTimeBudgetMs_1201_ = lean_ctor_get(v___x_1195_, 4);
v_roundBudget_1202_ = lean_ctor_get(v___x_1195_, 5);
v_isSharedCheck_1227_ = !lean_is_exclusive(v___x_1195_);
if (v_isSharedCheck_1227_ == 0)
{
v___x_1204_ = v___x_1195_;
v_isShared_1205_ = v_isSharedCheck_1227_;
goto v_resetjp_1203_;
}
else
{
lean_inc(v_roundBudget_1202_);
lean_inc(v_solverTimeBudgetMs_1201_);
lean_inc(v_theoryState_1196_);
lean_inc(v_usedHyps_1199_);
lean_inc(v_hypQueue_1198_);
lean_inc(v_satExpr_1197_);
lean_dec(v___x_1195_);
v___x_1204_ = lean_box(0);
v_isShared_1205_ = v_isSharedCheck_1227_;
goto v_resetjp_1203_;
}
v_resetjp_1203_:
{
lean_object* v_funState_1206_; lean_object* v_bitvecState_1207_; lean_object* v_eprState_1208_; lean_object* v_satSolver_1209_; lean_object* v___x_1211_; uint8_t v_isShared_1212_; uint8_t v_isSharedCheck_1225_; 
v_funState_1206_ = lean_ctor_get(v_theoryState_1196_, 0);
v_bitvecState_1207_ = lean_ctor_get(v_theoryState_1196_, 1);
v_eprState_1208_ = lean_ctor_get(v_theoryState_1196_, 2);
v_satSolver_1209_ = lean_ctor_get(v_theoryState_1196_, 4);
v_isSharedCheck_1225_ = !lean_is_exclusive(v_theoryState_1196_);
if (v_isSharedCheck_1225_ == 0)
{
lean_object* v_unused_1226_; 
v_unused_1226_ = lean_ctor_get(v_theoryState_1196_, 3);
lean_dec(v_unused_1226_);
v___x_1211_ = v_theoryState_1196_;
v_isShared_1212_ = v_isSharedCheck_1225_;
goto v_resetjp_1210_;
}
else
{
lean_inc(v_satSolver_1209_);
lean_inc(v_eprState_1208_);
lean_inc(v_bitvecState_1207_);
lean_inc(v_funState_1206_);
lean_dec(v_theoryState_1196_);
v___x_1211_ = lean_box(0);
v_isShared_1212_ = v_isSharedCheck_1225_;
goto v_resetjp_1210_;
}
v_resetjp_1210_:
{
lean_object* v___x_1214_; 
if (v_isShared_1212_ == 0)
{
lean_ctor_set(v___x_1211_, 3, v_caches_1194_);
v___x_1214_ = v___x_1211_;
goto v_reusejp_1213_;
}
else
{
lean_object* v_reuseFailAlloc_1224_; 
v_reuseFailAlloc_1224_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1224_, 0, v_funState_1206_);
lean_ctor_set(v_reuseFailAlloc_1224_, 1, v_bitvecState_1207_);
lean_ctor_set(v_reuseFailAlloc_1224_, 2, v_eprState_1208_);
lean_ctor_set(v_reuseFailAlloc_1224_, 3, v_caches_1194_);
lean_ctor_set(v_reuseFailAlloc_1224_, 4, v_satSolver_1209_);
v___x_1214_ = v_reuseFailAlloc_1224_;
goto v_reusejp_1213_;
}
v_reusejp_1213_:
{
lean_object* v___x_1216_; 
if (v_isShared_1205_ == 0)
{
lean_ctor_set(v___x_1204_, 3, v___x_1214_);
v___x_1216_ = v___x_1204_;
goto v_reusejp_1215_;
}
else
{
lean_object* v_reuseFailAlloc_1223_; 
v_reuseFailAlloc_1223_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1223_, 0, v_satExpr_1197_);
lean_ctor_set(v_reuseFailAlloc_1223_, 1, v_hypQueue_1198_);
lean_ctor_set(v_reuseFailAlloc_1223_, 2, v_usedHyps_1199_);
lean_ctor_set(v_reuseFailAlloc_1223_, 3, v___x_1214_);
lean_ctor_set(v_reuseFailAlloc_1223_, 4, v_solverTimeBudgetMs_1201_);
lean_ctor_set(v_reuseFailAlloc_1223_, 5, v_roundBudget_1202_);
lean_ctor_set_uint8(v_reuseFailAlloc_1223_, sizeof(void*)*6, v_didChange_1200_);
v___x_1216_ = v_reuseFailAlloc_1223_;
goto v_reusejp_1215_;
}
v_reusejp_1215_:
{
lean_object* v___x_1217_; uint8_t v___x_1218_; 
v___x_1217_ = lean_st_ref_put(v_a_766_, v___x_1216_);
v___x_1218_ = lean_unbox(v___y_1189_);
lean_dec(v___y_1189_);
if (v___x_1218_ == 0)
{
lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; 
v___x_1219_ = l_Array_append___redArg(v___x_1114_, v_hypotheses_1192_);
lean_dec_ref(v_hypotheses_1192_);
v___x_1220_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0(v___x_1220_, v___x_1219_, v_a_765_, v_a_766_, v_a_767_, v_a_768_, v_a_769_, v_a_770_, v_a_771_, v_a_772_, v_a_773_, v_a_774_, v_a_775_, v_a_776_, v_a_777_, v_a_778_);
v___x_1221_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1221_, 0, _res.v0);
}
lean_dec_ref(v___x_1219_);
v___y_1045_ = v___y_1083_;
v___y_1046_ = v___x_1087_;
v___y_1047_ = v___x_1221_;
goto v___jp_1044_;
}
else
{
uint8_t v___x_1222_; 
lean_dec_ref(v_hypotheses_1192_);
lean_dec_ref(v___x_1114_);
v___x_1222_ = 0;
v___y_1039_ = v___y_1083_;
v___y_1040_ = v___x_1087_;
v_a_1041_ = v___x_1222_;
goto v___jp_1038_;
}
}
}
}
}
}
else
{
lean_dec(v___x_1176_);
lean_dec_ref(v___x_1114_);
v___y_1034_ = v___y_1083_;
v___y_1035_ = v___x_1087_;
v_a_1036_ = v___y_1189_;
goto v___jp_1033_;
}
}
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
lean_object* v___x_1237_; lean_object* v___x_1238_; 
lean_dec(v_snd_1112_);
v___x_1237_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0(v___x_1237_, v___x_1114_, v_a_765_, v_a_766_, v_a_767_, v_a_768_, v_a_769_, v_a_770_, v_a_771_, v_a_772_, v_a_773_, v_a_774_, v_a_775_, v_a_776_, v_a_777_, v_a_778_);
v___x_1238_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1238_, 0, _res.v0);
}
lean_dec_ref(v___x_1114_);
v___y_1045_ = v___y_1083_;
v___y_1046_ = v___x_1087_;
v___y_1047_ = v___x_1238_;
goto v___jp_1044_;
}
}
else
{
uint8_t v___x_1239_; 
lean_dec_ref(v_hypQueue_1090_);
v___x_1239_ = 2;
v___y_1039_ = v___y_1083_;
v___y_1040_ = v___x_1087_;
v_a_1041_ = v___x_1239_;
goto v___jp_1038_;
}
}
}
}
else
{
lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v_satExpr_1244_; lean_object* v_hypQueue_1245_; lean_object* v_usedHyps_1246_; uint8_t v_didChange_1247_; lean_object* v_theoryState_1248_; lean_object* v_solverTimeBudgetMs_1249_; lean_object* v_roundBudget_1250_; lean_object* v___x_1252_; uint8_t v_isShared_1253_; uint8_t v_isSharedCheck_1396_; 
v___x_1242_ = lean_io_get_num_heartbeats();
v___x_1243_ = lean_st_ref_take(v_a_766_);
v_satExpr_1244_ = lean_ctor_get(v___x_1243_, 0);
v_hypQueue_1245_ = lean_ctor_get(v___x_1243_, 1);
v_usedHyps_1246_ = lean_ctor_get(v___x_1243_, 2);
v_didChange_1247_ = lean_ctor_get_uint8(v___x_1243_, sizeof(void*)*6);
v_theoryState_1248_ = lean_ctor_get(v___x_1243_, 3);
v_solverTimeBudgetMs_1249_ = lean_ctor_get(v___x_1243_, 4);
v_roundBudget_1250_ = lean_ctor_get(v___x_1243_, 5);
v_isSharedCheck_1396_ = !lean_is_exclusive(v___x_1243_);
if (v_isSharedCheck_1396_ == 0)
{
v___x_1252_ = v___x_1243_;
v_isShared_1253_ = v_isSharedCheck_1396_;
goto v_resetjp_1251_;
}
else
{
lean_inc(v_roundBudget_1250_);
lean_inc(v_solverTimeBudgetMs_1249_);
lean_inc(v_theoryState_1248_);
lean_inc(v_usedHyps_1246_);
lean_inc(v_hypQueue_1245_);
lean_inc(v_satExpr_1244_);
lean_dec(v___x_1243_);
v___x_1252_ = lean_box(0);
v_isShared_1253_ = v_isSharedCheck_1396_;
goto v_resetjp_1251_;
}
v_resetjp_1251_:
{
lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1258_; 
v___x_1254_ = lean_unsigned_to_nat(0u);
v___x_1255_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__0));
v___x_1256_ = l_Array_append___redArg(v_usedHyps_1246_, v_hypQueue_1245_);
if (v_isShared_1253_ == 0)
{
lean_ctor_set(v___x_1252_, 2, v___x_1256_);
lean_ctor_set(v___x_1252_, 1, v___x_1255_);
v___x_1258_ = v___x_1252_;
goto v_reusejp_1257_;
}
else
{
lean_object* v_reuseFailAlloc_1395_; 
v_reuseFailAlloc_1395_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1395_, 0, v_satExpr_1244_);
lean_ctor_set(v_reuseFailAlloc_1395_, 1, v___x_1255_);
lean_ctor_set(v_reuseFailAlloc_1395_, 2, v___x_1256_);
lean_ctor_set(v_reuseFailAlloc_1395_, 3, v_theoryState_1248_);
lean_ctor_set(v_reuseFailAlloc_1395_, 4, v_solverTimeBudgetMs_1249_);
lean_ctor_set(v_reuseFailAlloc_1395_, 5, v_roundBudget_1250_);
lean_ctor_set_uint8(v_reuseFailAlloc_1395_, sizeof(void*)*6, v_didChange_1247_);
v___x_1258_ = v_reuseFailAlloc_1395_;
goto v_reusejp_1257_;
}
v_reusejp_1257_:
{
lean_object* v___x_1259_; lean_object* v___x_1260_; uint8_t v___x_1261_; 
v___x_1259_ = lean_st_ref_put(v_a_766_, v___x_1258_);
v___x_1260_ = lean_array_get_size(v_hypQueue_1245_);
v___x_1261_ = lean_nat_dec_eq(v___x_1260_, v___x_1254_);
if (v___x_1261_ == 0)
{
lean_object* v___x_1262_; size_t v_sz_1263_; size_t v___x_1264_; lean_object* v___x_1265_; lean_object* v_fst_1266_; lean_object* v_snd_1267_; size_t v_sz_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; uint8_t v___x_1271_; 
v___x_1262_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__1));
v_sz_1263_ = lean_array_size(v_hypQueue_1245_);
v___x_1264_ = ((size_t)0ULL);
v___x_1265_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__3(v_hypQueue_1245_, v_sz_1263_, v___x_1264_, v___x_1262_);
lean_dec_ref(v_hypQueue_1245_);
v_fst_1266_ = lean_ctor_get(v___x_1265_, 0);
lean_inc(v_fst_1266_);
v_snd_1267_ = lean_ctor_get(v___x_1265_, 1);
lean_inc(v_snd_1267_);
lean_dec_ref(v___x_1265_);
v_sz_1268_ = lean_array_size(v_fst_1266_);
v___x_1269_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__4(v_sz_1268_, v___x_1264_, v_fst_1266_);
v___x_1270_ = lean_array_get_size(v_snd_1267_);
v___x_1271_ = lean_nat_dec_eq(v___x_1270_, v___x_1254_);
if (v___x_1271_ == 0)
{
lean_object* v_goal_1272_; lean_object* v_tacticContext_1273_; lean_object* v___x_1274_; lean_object* v_config_1275_; lean_object* v_mode_1276_; lean_object* v_timeout_1277_; uint8_t v_trimProofs_1278_; uint8_t v_binaryProofs_1279_; uint8_t v_acNf_1280_; uint8_t v_andFlattening_1281_; uint8_t v_embeddedConstraintSubst_1282_; uint8_t v_graphviz_1283_; lean_object* v_maxSteps_1284_; uint8_t v_solverMode_1285_; uint8_t v_uf_1286_; lean_object* v_cegarRounds_1287_; uint8_t v_eprSymBreak_1288_; uint8_t v_eprProjections_1289_; uint8_t v_eprRepairStratification_1290_; lean_object* v___x_1292_; uint8_t v_isShared_1293_; uint8_t v_isSharedCheck_1391_; 
v_goal_1272_ = lean_ctor_get(v_a_765_, 0);
v_tacticContext_1273_ = lean_ctor_get(v_a_765_, 2);
lean_inc_ref(v_tacticContext_1273_);
v___x_1274_ = l_Lean_Meta_Tactic_BVDecide_TacticContext_preProcessContext(v_tacticContext_1273_);
v_config_1275_ = lean_ctor_get(v___x_1274_, 0);
lean_inc_ref(v_config_1275_);
v_mode_1276_ = lean_ctor_get(v___x_1274_, 1);
lean_inc(v_mode_1276_);
lean_dec_ref(v___x_1274_);
v_timeout_1277_ = lean_ctor_get(v_config_1275_, 0);
v_trimProofs_1278_ = lean_ctor_get_uint8(v_config_1275_, sizeof(void*)*3);
v_binaryProofs_1279_ = lean_ctor_get_uint8(v_config_1275_, sizeof(void*)*3 + 1);
v_acNf_1280_ = lean_ctor_get_uint8(v_config_1275_, sizeof(void*)*3 + 2);
v_andFlattening_1281_ = lean_ctor_get_uint8(v_config_1275_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_1282_ = lean_ctor_get_uint8(v_config_1275_, sizeof(void*)*3 + 4);
v_graphviz_1283_ = lean_ctor_get_uint8(v_config_1275_, sizeof(void*)*3 + 8);
v_maxSteps_1284_ = lean_ctor_get(v_config_1275_, 1);
v_solverMode_1285_ = lean_ctor_get_uint8(v_config_1275_, sizeof(void*)*3 + 10);
v_uf_1286_ = lean_ctor_get_uint8(v_config_1275_, sizeof(void*)*3 + 11);
v_cegarRounds_1287_ = lean_ctor_get(v_config_1275_, 2);
v_eprSymBreak_1288_ = lean_ctor_get_uint8(v_config_1275_, sizeof(void*)*3 + 13);
v_eprProjections_1289_ = lean_ctor_get_uint8(v_config_1275_, sizeof(void*)*3 + 14);
v_eprRepairStratification_1290_ = lean_ctor_get_uint8(v_config_1275_, sizeof(void*)*3 + 15);
v_isSharedCheck_1391_ = !lean_is_exclusive(v_config_1275_);
if (v_isSharedCheck_1391_ == 0)
{
v___x_1292_ = v_config_1275_;
v_isShared_1293_ = v_isSharedCheck_1391_;
goto v_resetjp_1291_;
}
else
{
lean_inc(v_cegarRounds_1287_);
lean_inc(v_maxSteps_1284_);
lean_inc(v_timeout_1277_);
lean_dec(v_config_1275_);
v___x_1292_ = lean_box(0);
v_isShared_1293_ = v_isSharedCheck_1391_;
goto v_resetjp_1291_;
}
v_resetjp_1291_:
{
size_t v_sz_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1299_; 
v_sz_1294_ = lean_array_size(v_snd_1267_);
v___x_1295_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__4(v_sz_1294_, v___x_1264_, v_snd_1267_);
v___x_1296_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1296_, 0, v___x_1295_);
lean_inc(v_goal_1272_);
v___x_1297_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1297_, 0, v_goal_1272_);
if (v_isShared_1293_ == 0)
{
v___x_1299_ = v___x_1292_;
goto v_reusejp_1298_;
}
else
{
lean_object* v_reuseFailAlloc_1390_; 
v_reuseFailAlloc_1390_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_1390_, 0, v_timeout_1277_);
lean_ctor_set(v_reuseFailAlloc_1390_, 1, v_maxSteps_1284_);
lean_ctor_set(v_reuseFailAlloc_1390_, 2, v_cegarRounds_1287_);
lean_ctor_set_uint8(v_reuseFailAlloc_1390_, sizeof(void*)*3, v_trimProofs_1278_);
lean_ctor_set_uint8(v_reuseFailAlloc_1390_, sizeof(void*)*3 + 1, v_binaryProofs_1279_);
lean_ctor_set_uint8(v_reuseFailAlloc_1390_, sizeof(void*)*3 + 2, v_acNf_1280_);
lean_ctor_set_uint8(v_reuseFailAlloc_1390_, sizeof(void*)*3 + 3, v_andFlattening_1281_);
lean_ctor_set_uint8(v_reuseFailAlloc_1390_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_1282_);
lean_ctor_set_uint8(v_reuseFailAlloc_1390_, sizeof(void*)*3 + 8, v_graphviz_1283_);
lean_ctor_set_uint8(v_reuseFailAlloc_1390_, sizeof(void*)*3 + 10, v_solverMode_1285_);
lean_ctor_set_uint8(v_reuseFailAlloc_1390_, sizeof(void*)*3 + 11, v_uf_1286_);
lean_ctor_set_uint8(v_reuseFailAlloc_1390_, sizeof(void*)*3 + 13, v_eprSymBreak_1288_);
lean_ctor_set_uint8(v_reuseFailAlloc_1390_, sizeof(void*)*3 + 14, v_eprProjections_1289_);
lean_ctor_set_uint8(v_reuseFailAlloc_1390_, sizeof(void*)*3 + 15, v_eprRepairStratification_1290_);
v___x_1299_ = v_reuseFailAlloc_1390_;
goto v_reusejp_1298_;
}
v_reusejp_1298_:
{
lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v_theoryState_1304_; lean_object* v_satExpr_1305_; lean_object* v_hypQueue_1306_; lean_object* v_usedHyps_1307_; uint8_t v_didChange_1308_; lean_object* v_solverTimeBudgetMs_1309_; lean_object* v_roundBudget_1310_; lean_object* v___x_1312_; uint8_t v_isShared_1313_; uint8_t v_isSharedCheck_1389_; 
lean_ctor_set_uint8(v___x_1299_, sizeof(void*)*3 + 5, v___x_1271_);
lean_ctor_set_uint8(v___x_1299_, sizeof(void*)*3 + 6, v___x_1271_);
lean_ctor_set_uint8(v___x_1299_, sizeof(void*)*3 + 7, v___x_1271_);
lean_ctor_set_uint8(v___x_1299_, sizeof(void*)*3 + 9, v___x_1271_);
lean_ctor_set_uint8(v___x_1299_, sizeof(void*)*3 + 12, v___x_1271_);
v___x_1300_ = lean_box(v___x_1086_);
v___x_1301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1301_, 0, v___x_1300_);
v___x_1302_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessContext_new(v_mode_1276_, v___x_1299_, v___x_1301_);
lean_dec_ref_known(v___x_1301_, 1);
v___x_1303_ = lean_st_ref_take(v_a_766_);
v_theoryState_1304_ = lean_ctor_get(v___x_1303_, 3);
v_satExpr_1305_ = lean_ctor_get(v___x_1303_, 0);
v_hypQueue_1306_ = lean_ctor_get(v___x_1303_, 1);
v_usedHyps_1307_ = lean_ctor_get(v___x_1303_, 2);
v_didChange_1308_ = lean_ctor_get_uint8(v___x_1303_, sizeof(void*)*6);
v_solverTimeBudgetMs_1309_ = lean_ctor_get(v___x_1303_, 4);
v_roundBudget_1310_ = lean_ctor_get(v___x_1303_, 5);
v_isSharedCheck_1389_ = !lean_is_exclusive(v___x_1303_);
if (v_isSharedCheck_1389_ == 0)
{
v___x_1312_ = v___x_1303_;
v_isShared_1313_ = v_isSharedCheck_1389_;
goto v_resetjp_1311_;
}
else
{
lean_inc(v_roundBudget_1310_);
lean_inc(v_solverTimeBudgetMs_1309_);
lean_inc(v_theoryState_1304_);
lean_inc(v_usedHyps_1307_);
lean_inc(v_hypQueue_1306_);
lean_inc(v_satExpr_1305_);
lean_dec(v___x_1303_);
v___x_1312_ = lean_box(0);
v_isShared_1313_ = v_isSharedCheck_1389_;
goto v_resetjp_1311_;
}
v_resetjp_1311_:
{
lean_object* v_funState_1314_; lean_object* v_bitvecState_1315_; lean_object* v_eprState_1316_; lean_object* v_preprocessCaches_1317_; lean_object* v_satSolver_1318_; lean_object* v___x_1320_; uint8_t v_isShared_1321_; uint8_t v_isSharedCheck_1388_; 
v_funState_1314_ = lean_ctor_get(v_theoryState_1304_, 0);
v_bitvecState_1315_ = lean_ctor_get(v_theoryState_1304_, 1);
v_eprState_1316_ = lean_ctor_get(v_theoryState_1304_, 2);
v_preprocessCaches_1317_ = lean_ctor_get(v_theoryState_1304_, 3);
v_satSolver_1318_ = lean_ctor_get(v_theoryState_1304_, 4);
v_isSharedCheck_1388_ = !lean_is_exclusive(v_theoryState_1304_);
if (v_isSharedCheck_1388_ == 0)
{
v___x_1320_ = v_theoryState_1304_;
v_isShared_1321_ = v_isSharedCheck_1388_;
goto v_resetjp_1319_;
}
else
{
lean_inc(v_satSolver_1318_);
lean_inc(v_preprocessCaches_1317_);
lean_inc(v_eprState_1316_);
lean_inc(v_bitvecState_1315_);
lean_inc(v_funState_1314_);
lean_dec(v_theoryState_1304_);
v___x_1320_ = lean_box(0);
v_isShared_1321_ = v_isSharedCheck_1388_;
goto v_resetjp_1319_;
}
v_resetjp_1319_:
{
lean_object* v___x_1322_; lean_object* v___x_1324_; 
v___x_1322_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5);
if (v_isShared_1321_ == 0)
{
lean_ctor_set(v___x_1320_, 3, v___x_1322_);
v___x_1324_ = v___x_1320_;
goto v_reusejp_1323_;
}
else
{
lean_object* v_reuseFailAlloc_1387_; 
v_reuseFailAlloc_1387_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1387_, 0, v_funState_1314_);
lean_ctor_set(v_reuseFailAlloc_1387_, 1, v_bitvecState_1315_);
lean_ctor_set(v_reuseFailAlloc_1387_, 2, v_eprState_1316_);
lean_ctor_set(v_reuseFailAlloc_1387_, 3, v___x_1322_);
lean_ctor_set(v_reuseFailAlloc_1387_, 4, v_satSolver_1318_);
v___x_1324_ = v_reuseFailAlloc_1387_;
goto v_reusejp_1323_;
}
v_reusejp_1323_:
{
lean_object* v___x_1326_; 
if (v_isShared_1313_ == 0)
{
lean_ctor_set(v___x_1312_, 3, v___x_1324_);
v___x_1326_ = v___x_1312_;
goto v_reusejp_1325_;
}
else
{
lean_object* v_reuseFailAlloc_1386_; 
v_reuseFailAlloc_1386_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1386_, 0, v_satExpr_1305_);
lean_ctor_set(v_reuseFailAlloc_1386_, 1, v_hypQueue_1306_);
lean_ctor_set(v_reuseFailAlloc_1386_, 2, v_usedHyps_1307_);
lean_ctor_set(v_reuseFailAlloc_1386_, 3, v___x_1324_);
lean_ctor_set(v_reuseFailAlloc_1386_, 4, v_solverTimeBudgetMs_1309_);
lean_ctor_set(v_reuseFailAlloc_1386_, 5, v_roundBudget_1310_);
lean_ctor_set_uint8(v_reuseFailAlloc_1386_, sizeof(void*)*6, v_didChange_1308_);
v___x_1326_ = v_reuseFailAlloc_1386_;
goto v_reusejp_1325_;
}
v_reusejp_1325_:
{
lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v_typeAnalysis_1333_; lean_object* v_target_1334_; lean_object* v_hypotheses_1335_; uint8_t v_didChange_1336_; lean_object* v_eprBvProblem_1337_; lean_object* v___x_1339_; uint8_t v_isShared_1340_; uint8_t v_isSharedCheck_1384_; 
v___x_1327_ = lean_st_ref_put(v_a_766_, v___x_1326_);
v___x_1328_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8);
v___x_1329_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10);
v___x_1330_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_1330_, 0, v___x_1322_);
lean_ctor_set(v___x_1330_, 1, v___x_1328_);
lean_ctor_set(v___x_1330_, 2, v___x_1297_);
lean_ctor_set(v___x_1330_, 3, v___x_1255_);
lean_ctor_set(v___x_1330_, 4, v___x_1329_);
lean_ctor_set_uint8(v___x_1330_, sizeof(void*)*5, v___x_1271_);
v___x_1331_ = lean_st_mk_ref(v___x_1330_);
v___x_1332_ = lean_st_ref_take(v___x_1331_);
v_typeAnalysis_1333_ = lean_ctor_get(v___x_1332_, 1);
v_target_1334_ = lean_ctor_get(v___x_1332_, 2);
v_hypotheses_1335_ = lean_ctor_get(v___x_1332_, 3);
v_didChange_1336_ = lean_ctor_get_uint8(v___x_1332_, sizeof(void*)*5);
v_eprBvProblem_1337_ = lean_ctor_get(v___x_1332_, 4);
v_isSharedCheck_1384_ = !lean_is_exclusive(v___x_1332_);
if (v_isSharedCheck_1384_ == 0)
{
lean_object* v_unused_1385_; 
v_unused_1385_ = lean_ctor_get(v___x_1332_, 0);
lean_dec(v_unused_1385_);
v___x_1339_ = v___x_1332_;
v_isShared_1340_ = v_isSharedCheck_1384_;
goto v_resetjp_1338_;
}
else
{
lean_inc(v_eprBvProblem_1337_);
lean_inc(v_hypotheses_1335_);
lean_inc(v_target_1334_);
lean_inc(v_typeAnalysis_1333_);
lean_dec(v___x_1332_);
v___x_1339_ = lean_box(0);
v_isShared_1340_ = v_isSharedCheck_1384_;
goto v_resetjp_1338_;
}
v_resetjp_1338_:
{
lean_object* v___x_1342_; 
if (v_isShared_1340_ == 0)
{
lean_ctor_set(v___x_1339_, 0, v_preprocessCaches_1317_);
v___x_1342_ = v___x_1339_;
goto v_reusejp_1341_;
}
else
{
lean_object* v_reuseFailAlloc_1383_; 
v_reuseFailAlloc_1383_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1383_, 0, v_preprocessCaches_1317_);
lean_ctor_set(v_reuseFailAlloc_1383_, 1, v_typeAnalysis_1333_);
lean_ctor_set(v_reuseFailAlloc_1383_, 2, v_target_1334_);
lean_ctor_set(v_reuseFailAlloc_1383_, 3, v_hypotheses_1335_);
lean_ctor_set(v_reuseFailAlloc_1383_, 4, v_eprBvProblem_1337_);
lean_ctor_set_uint8(v_reuseFailAlloc_1383_, sizeof(void*)*5, v_didChange_1336_);
v___x_1342_ = v_reuseFailAlloc_1383_;
goto v_reusejp_1341_;
}
v_reusejp_1341_:
{
lean_object* v___x_1343_; lean_object* v___y_1344_; uint8_t v___y_1345_; 
v___x_1343_ = lean_st_ref_put(v___x_1331_, v___x_1342_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize(v___x_1296_, v___x_1302_, v___x_1331_, v_a_770_, v_a_771_, v_a_772_, v_a_773_, v_a_774_, v_a_775_, v_a_776_, v_a_777_, v_a_778_);
v___y_1344_ = _res.v0;
v___y_1345_ = _res.v1;
}
lean_dec_ref(v___x_1302_);
lean_dec_ref_known(v___x_1296_, 1);
if (v___y_1345_ == 0)
{
lean_object* v___x_1346_; lean_object* v_hypotheses_1347_; lean_object* v___x_1348_; lean_object* v_caches_1349_; lean_object* v___x_1350_; lean_object* v_theoryState_1351_; lean_object* v_satExpr_1352_; lean_object* v_hypQueue_1353_; lean_object* v_usedHyps_1354_; uint8_t v_didChange_1355_; lean_object* v_solverTimeBudgetMs_1356_; lean_object* v_roundBudget_1357_; lean_object* v___x_1359_; uint8_t v_isShared_1360_; uint8_t v_isSharedCheck_1382_; 
v___x_1346_ = lean_st_ref_get(v___x_1331_);
v_hypotheses_1347_ = lean_ctor_get(v___x_1346_, 3);
lean_inc_ref(v_hypotheses_1347_);
lean_dec(v___x_1346_);
v___x_1348_ = lean_st_ref_get(v___x_1331_);
lean_dec(v___x_1331_);
v_caches_1349_ = lean_ctor_get(v___x_1348_, 0);
lean_inc_ref(v_caches_1349_);
lean_dec(v___x_1348_);
v___x_1350_ = lean_st_ref_take(v_a_766_);
v_theoryState_1351_ = lean_ctor_get(v___x_1350_, 3);
v_satExpr_1352_ = lean_ctor_get(v___x_1350_, 0);
v_hypQueue_1353_ = lean_ctor_get(v___x_1350_, 1);
v_usedHyps_1354_ = lean_ctor_get(v___x_1350_, 2);
v_didChange_1355_ = lean_ctor_get_uint8(v___x_1350_, sizeof(void*)*6);
v_solverTimeBudgetMs_1356_ = lean_ctor_get(v___x_1350_, 4);
v_roundBudget_1357_ = lean_ctor_get(v___x_1350_, 5);
v_isSharedCheck_1382_ = !lean_is_exclusive(v___x_1350_);
if (v_isSharedCheck_1382_ == 0)
{
v___x_1359_ = v___x_1350_;
v_isShared_1360_ = v_isSharedCheck_1382_;
goto v_resetjp_1358_;
}
else
{
lean_inc(v_roundBudget_1357_);
lean_inc(v_solverTimeBudgetMs_1356_);
lean_inc(v_theoryState_1351_);
lean_inc(v_usedHyps_1354_);
lean_inc(v_hypQueue_1353_);
lean_inc(v_satExpr_1352_);
lean_dec(v___x_1350_);
v___x_1359_ = lean_box(0);
v_isShared_1360_ = v_isSharedCheck_1382_;
goto v_resetjp_1358_;
}
v_resetjp_1358_:
{
lean_object* v_funState_1361_; lean_object* v_bitvecState_1362_; lean_object* v_eprState_1363_; lean_object* v_satSolver_1364_; lean_object* v___x_1366_; uint8_t v_isShared_1367_; uint8_t v_isSharedCheck_1380_; 
v_funState_1361_ = lean_ctor_get(v_theoryState_1351_, 0);
v_bitvecState_1362_ = lean_ctor_get(v_theoryState_1351_, 1);
v_eprState_1363_ = lean_ctor_get(v_theoryState_1351_, 2);
v_satSolver_1364_ = lean_ctor_get(v_theoryState_1351_, 4);
v_isSharedCheck_1380_ = !lean_is_exclusive(v_theoryState_1351_);
if (v_isSharedCheck_1380_ == 0)
{
lean_object* v_unused_1381_; 
v_unused_1381_ = lean_ctor_get(v_theoryState_1351_, 3);
lean_dec(v_unused_1381_);
v___x_1366_ = v_theoryState_1351_;
v_isShared_1367_ = v_isSharedCheck_1380_;
goto v_resetjp_1365_;
}
else
{
lean_inc(v_satSolver_1364_);
lean_inc(v_eprState_1363_);
lean_inc(v_bitvecState_1362_);
lean_inc(v_funState_1361_);
lean_dec(v_theoryState_1351_);
v___x_1366_ = lean_box(0);
v_isShared_1367_ = v_isSharedCheck_1380_;
goto v_resetjp_1365_;
}
v_resetjp_1365_:
{
lean_object* v___x_1369_; 
if (v_isShared_1367_ == 0)
{
lean_ctor_set(v___x_1366_, 3, v_caches_1349_);
v___x_1369_ = v___x_1366_;
goto v_reusejp_1368_;
}
else
{
lean_object* v_reuseFailAlloc_1379_; 
v_reuseFailAlloc_1379_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1379_, 0, v_funState_1361_);
lean_ctor_set(v_reuseFailAlloc_1379_, 1, v_bitvecState_1362_);
lean_ctor_set(v_reuseFailAlloc_1379_, 2, v_eprState_1363_);
lean_ctor_set(v_reuseFailAlloc_1379_, 3, v_caches_1349_);
lean_ctor_set(v_reuseFailAlloc_1379_, 4, v_satSolver_1364_);
v___x_1369_ = v_reuseFailAlloc_1379_;
goto v_reusejp_1368_;
}
v_reusejp_1368_:
{
lean_object* v___x_1371_; 
if (v_isShared_1360_ == 0)
{
lean_ctor_set(v___x_1359_, 3, v___x_1369_);
v___x_1371_ = v___x_1359_;
goto v_reusejp_1370_;
}
else
{
lean_object* v_reuseFailAlloc_1378_; 
v_reuseFailAlloc_1378_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1378_, 0, v_satExpr_1352_);
lean_ctor_set(v_reuseFailAlloc_1378_, 1, v_hypQueue_1353_);
lean_ctor_set(v_reuseFailAlloc_1378_, 2, v_usedHyps_1354_);
lean_ctor_set(v_reuseFailAlloc_1378_, 3, v___x_1369_);
lean_ctor_set(v_reuseFailAlloc_1378_, 4, v_solverTimeBudgetMs_1356_);
lean_ctor_set(v_reuseFailAlloc_1378_, 5, v_roundBudget_1357_);
lean_ctor_set_uint8(v_reuseFailAlloc_1378_, sizeof(void*)*6, v_didChange_1355_);
v___x_1371_ = v_reuseFailAlloc_1378_;
goto v_reusejp_1370_;
}
v_reusejp_1370_:
{
lean_object* v___x_1372_; uint8_t v___x_1373_; 
v___x_1372_ = lean_st_ref_put(v_a_766_, v___x_1371_);
v___x_1373_ = lean_unbox(v___y_1344_);
lean_dec(v___y_1344_);
if (v___x_1373_ == 0)
{
lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; 
v___x_1374_ = l_Array_append___redArg(v___x_1269_, v_hypotheses_1347_);
lean_dec_ref(v_hypotheses_1347_);
v___x_1375_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0(v___x_1375_, v___x_1374_, v_a_765_, v_a_766_, v_a_767_, v_a_768_, v_a_769_, v_a_770_, v_a_771_, v_a_772_, v_a_773_, v_a_774_, v_a_775_, v_a_776_, v_a_777_, v_a_778_);
v___x_1376_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1376_, 0, _res.v0);
}
lean_dec_ref(v___x_1374_);
v___y_1076_ = v___y_1083_;
v___y_1077_ = v___x_1242_;
v___y_1078_ = v___x_1376_;
goto v___jp_1075_;
}
else
{
uint8_t v___x_1377_; 
lean_dec_ref(v_hypotheses_1347_);
lean_dec_ref(v___x_1269_);
v___x_1377_ = 0;
v___y_1070_ = v___x_1242_;
v___y_1071_ = v___y_1083_;
v_a_1072_ = v___x_1377_;
goto v___jp_1069_;
}
}
}
}
}
}
else
{
lean_dec(v___x_1331_);
lean_dec_ref(v___x_1269_);
v___y_1065_ = v___x_1242_;
v___y_1066_ = v___y_1083_;
v_a_1067_ = v___y_1344_;
goto v___jp_1064_;
}
}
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
lean_object* v___x_1392_; lean_object* v___x_1393_; 
lean_dec(v_snd_1267_);
v___x_1392_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0(v___x_1392_, v___x_1269_, v_a_765_, v_a_766_, v_a_767_, v_a_768_, v_a_769_, v_a_770_, v_a_771_, v_a_772_, v_a_773_, v_a_774_, v_a_775_, v_a_776_, v_a_777_, v_a_778_);
v___x_1393_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1393_, 0, _res.v0);
}
lean_dec_ref(v___x_1269_);
v___y_1076_ = v___y_1083_;
v___y_1077_ = v___x_1242_;
v___y_1078_ = v___x_1393_;
goto v___jp_1075_;
}
}
else
{
uint8_t v___x_1394_; 
lean_dec_ref(v_hypQueue_1245_);
v___x_1394_ = 2;
v___y_1070_ = v___x_1242_;
v___y_1071_ = v___y_1083_;
v_a_1072_ = v___x_1394_;
goto v___jp_1069_;
}
}
}
}
}
}
v___jp_780_:
{
lean_object* v___x_783_; lean_object* v_hypQueue_784_; lean_object* v_usedHyps_785_; uint8_t v_didChange_786_; lean_object* v_theoryState_787_; lean_object* v_solverTimeBudgetMs_788_; lean_object* v_roundBudget_789_; lean_object* v___x_791_; uint8_t v_isShared_792_; uint8_t v_isSharedCheck_800_; 
v___x_783_ = lean_st_ref_take(v___y_781_);
v_hypQueue_784_ = lean_ctor_get(v___x_783_, 1);
v_usedHyps_785_ = lean_ctor_get(v___x_783_, 2);
v_didChange_786_ = lean_ctor_get_uint8(v___x_783_, sizeof(void*)*6);
v_theoryState_787_ = lean_ctor_get(v___x_783_, 3);
v_solverTimeBudgetMs_788_ = lean_ctor_get(v___x_783_, 4);
v_roundBudget_789_ = lean_ctor_get(v___x_783_, 5);
v_isSharedCheck_800_ = !lean_is_exclusive(v___x_783_);
if (v_isSharedCheck_800_ == 0)
{
lean_object* v_unused_801_; 
v_unused_801_ = lean_ctor_get(v___x_783_, 0);
lean_dec(v_unused_801_);
v___x_791_ = v___x_783_;
v_isShared_792_ = v_isSharedCheck_800_;
goto v_resetjp_790_;
}
else
{
lean_inc(v_roundBudget_789_);
lean_inc(v_solverTimeBudgetMs_788_);
lean_inc(v_theoryState_787_);
lean_inc(v_usedHyps_785_);
lean_inc(v_hypQueue_784_);
lean_dec(v___x_783_);
v___x_791_ = lean_box(0);
v_isShared_792_ = v_isSharedCheck_800_;
goto v_resetjp_790_;
}
v_resetjp_790_:
{
lean_object* v___x_794_; 
if (v_isShared_792_ == 0)
{
lean_ctor_set(v___x_791_, 0, v_a_782_);
v___x_794_ = v___x_791_;
goto v_reusejp_793_;
}
else
{
lean_object* v_reuseFailAlloc_799_; 
v_reuseFailAlloc_799_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_799_, 0, v_a_782_);
lean_ctor_set(v_reuseFailAlloc_799_, 1, v_hypQueue_784_);
lean_ctor_set(v_reuseFailAlloc_799_, 2, v_usedHyps_785_);
lean_ctor_set(v_reuseFailAlloc_799_, 3, v_theoryState_787_);
lean_ctor_set(v_reuseFailAlloc_799_, 4, v_solverTimeBudgetMs_788_);
lean_ctor_set(v_reuseFailAlloc_799_, 5, v_roundBudget_789_);
lean_ctor_set_uint8(v_reuseFailAlloc_799_, sizeof(void*)*6, v_didChange_786_);
v___x_794_ = v_reuseFailAlloc_799_;
goto v_reusejp_793_;
}
v_reusejp_793_:
{
lean_object* v___x_795_; uint8_t v___x_796_; uint8_t v_tag_797_; lean_object* v___x_798_; 
v___x_795_ = lean_st_ref_put(v___y_781_, v___x_794_);
v___x_796_ = 1;
v_tag_797_ = 0;
v___x_798_ = lean_box(v___x_796_);
struct lean_results_1 _res = {v___x_798_, v_tag_797_};
return _res;
}
}
}
v___jp_802_:
{
lean_object* v___x_818_; lean_object* v_sats_819_; size_t v_sz_820_; size_t v___x_821_; lean_object* v___y_822_; uint8_t v___y_823_; 
v___x_818_ = lean_unsigned_to_nat(0u);
v_sats_819_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0___closed__0));
v_sz_820_ = lean_array_size(v_hypQueue_803_);
v___x_821_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1(v_hypQueue_803_, v_sz_820_, v___x_821_, v_sats_819_, v___y_804_, v___y_805_, v___y_806_, v___y_807_, v___y_808_, v___y_809_, v___y_810_, v___y_811_, v___y_812_, v___y_813_, v___y_814_, v___y_815_, v___y_816_, v___y_817_);
v___y_822_ = _res.v0;
v___y_823_ = _res.v1;
}
lean_dec_ref(v_hypQueue_803_);
if (v___y_823_ == 0)
{
lean_object* v___x_824_; uint8_t v___x_825_; 
v___x_824_ = lean_array_get_size(v___y_822_);
v___x_825_ = lean_nat_dec_eq(v___x_824_, v___x_818_);
if (v___x_825_ == 0)
{
lean_object* v___x_826_; lean_object* v_satExpr_827_; uint8_t v___x_828_; 
v___x_826_ = lean_st_ref_get(v___y_805_);
v_satExpr_827_ = lean_ctor_get(v___x_826_, 0);
lean_inc_ref(v_satExpr_827_);
lean_dec(v___x_826_);
v___x_828_ = lean_nat_dec_lt(v___x_818_, v___x_824_);
if (v___x_828_ == 0)
{
lean_dec(v___y_822_);
v___y_781_ = v___y_805_;
v_a_782_ = v_satExpr_827_;
goto v___jp_780_;
}
else
{
size_t v___x_829_; lean_object* v___y_830_; uint8_t v___y_831_; 
v___x_829_ = lean_usize_of_nat(v___x_824_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2___redArg(v___y_822_, v___x_821_, v___x_829_, v_satExpr_827_, v___y_812_, v___y_813_, v___y_814_, v___y_815_, v___y_816_, v___y_817_);
v___y_830_ = _res.v0;
v___y_831_ = _res.v1;
}
lean_dec(v___y_822_);
if (v___y_831_ == 0)
{
v___y_781_ = v___y_805_;
v_a_782_ = v___y_830_;
goto v___jp_780_;
}
else
{
uint8_t v_tag_832_; 
v_tag_832_ = 1;
struct lean_results_1 _res = {v___y_830_, v_tag_832_};
return _res;
}
}
}
else
{
uint8_t v___x_833_; uint8_t v_tag_834_; lean_object* v___x_835_; 
lean_dec(v___y_822_);
v___x_833_ = 2;
v_tag_834_ = 0;
v___x_835_ = lean_box(v___x_833_);
struct lean_results_1 _res = {v___x_835_, v_tag_834_};
return _res;
}
}
else
{
uint8_t v_tag_836_; 
v_tag_836_ = 1;
struct lean_results_1 _res = {v___y_822_, v_tag_836_};
return _res;
}
}
v___jp_837_:
{
lean_object* v___x_853_; lean_object* v___x_854_; uint8_t v___x_855_; 
v___x_853_ = lean_array_get_size(v_hypQueue_838_);
v___x_854_ = lean_unsigned_to_nat(0u);
v___x_855_ = lean_nat_dec_eq(v___x_853_, v___x_854_);
if (v___x_855_ == 0)
{
lean_object* v_bs_856_; lean_object* v___x_857_; size_t v_sz_858_; size_t v___x_859_; lean_object* v___x_860_; lean_object* v_fst_861_; lean_object* v_snd_862_; size_t v_sz_863_; lean_object* v_hypQueue_864_; lean_object* v___x_865_; uint8_t v___x_866_; 
v_bs_856_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__0));
v___x_857_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__1));
v_sz_858_ = lean_array_size(v_hypQueue_838_);
v___x_859_ = ((size_t)0ULL);
v___x_860_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__3(v_hypQueue_838_, v_sz_858_, v___x_859_, v___x_857_);
lean_dec_ref(v_hypQueue_838_);
v_fst_861_ = lean_ctor_get(v___x_860_, 0);
lean_inc(v_fst_861_);
v_snd_862_ = lean_ctor_get(v___x_860_, 1);
lean_inc(v_snd_862_);
lean_dec_ref(v___x_860_);
v_sz_863_ = lean_array_size(v_fst_861_);
v_hypQueue_864_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__4(v_sz_863_, v___x_859_, v_fst_861_);
v___x_865_ = lean_array_get_size(v_snd_862_);
v___x_866_ = lean_nat_dec_eq(v___x_865_, v___x_854_);
if (v___x_866_ == 0)
{
lean_object* v_goal_867_; lean_object* v_tacticContext_868_; lean_object* v___x_869_; lean_object* v_config_870_; lean_object* v_mode_871_; lean_object* v_timeout_872_; uint8_t v_trimProofs_873_; uint8_t v_binaryProofs_874_; uint8_t v_acNf_875_; uint8_t v_andFlattening_876_; uint8_t v_embeddedConstraintSubst_877_; uint8_t v_graphviz_878_; lean_object* v_maxSteps_879_; uint8_t v_solverMode_880_; uint8_t v_uf_881_; lean_object* v_cegarRounds_882_; uint8_t v_eprSymBreak_883_; uint8_t v_eprProjections_884_; uint8_t v_eprRepairStratification_885_; lean_object* v___x_887_; uint8_t v_isShared_888_; uint8_t v_isSharedCheck_986_; 
v_goal_867_ = lean_ctor_get(v___y_839_, 0);
v_tacticContext_868_ = lean_ctor_get(v___y_839_, 2);
lean_inc_ref(v_tacticContext_868_);
v___x_869_ = l_Lean_Meta_Tactic_BVDecide_TacticContext_preProcessContext(v_tacticContext_868_);
v_config_870_ = lean_ctor_get(v___x_869_, 0);
lean_inc_ref(v_config_870_);
v_mode_871_ = lean_ctor_get(v___x_869_, 1);
lean_inc(v_mode_871_);
lean_dec_ref(v___x_869_);
v_timeout_872_ = lean_ctor_get(v_config_870_, 0);
v_trimProofs_873_ = lean_ctor_get_uint8(v_config_870_, sizeof(void*)*3);
v_binaryProofs_874_ = lean_ctor_get_uint8(v_config_870_, sizeof(void*)*3 + 1);
v_acNf_875_ = lean_ctor_get_uint8(v_config_870_, sizeof(void*)*3 + 2);
v_andFlattening_876_ = lean_ctor_get_uint8(v_config_870_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_877_ = lean_ctor_get_uint8(v_config_870_, sizeof(void*)*3 + 4);
v_graphviz_878_ = lean_ctor_get_uint8(v_config_870_, sizeof(void*)*3 + 8);
v_maxSteps_879_ = lean_ctor_get(v_config_870_, 1);
v_solverMode_880_ = lean_ctor_get_uint8(v_config_870_, sizeof(void*)*3 + 10);
v_uf_881_ = lean_ctor_get_uint8(v_config_870_, sizeof(void*)*3 + 11);
v_cegarRounds_882_ = lean_ctor_get(v_config_870_, 2);
v_eprSymBreak_883_ = lean_ctor_get_uint8(v_config_870_, sizeof(void*)*3 + 13);
v_eprProjections_884_ = lean_ctor_get_uint8(v_config_870_, sizeof(void*)*3 + 14);
v_eprRepairStratification_885_ = lean_ctor_get_uint8(v_config_870_, sizeof(void*)*3 + 15);
v_isSharedCheck_986_ = !lean_is_exclusive(v_config_870_);
if (v_isSharedCheck_986_ == 0)
{
v___x_887_ = v_config_870_;
v_isShared_888_ = v_isSharedCheck_986_;
goto v_resetjp_886_;
}
else
{
lean_inc(v_cegarRounds_882_);
lean_inc(v_maxSteps_879_);
lean_inc(v_timeout_872_);
lean_dec(v_config_870_);
v___x_887_ = lean_box(0);
v_isShared_888_ = v_isSharedCheck_986_;
goto v_resetjp_886_;
}
v_resetjp_886_:
{
size_t v_sz_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_894_; 
v_sz_889_ = lean_array_size(v_snd_862_);
v___x_890_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__4(v_sz_889_, v___x_859_, v_snd_862_);
v___x_891_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_891_, 0, v___x_890_);
lean_inc(v_goal_867_);
v___x_892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_892_, 0, v_goal_867_);
if (v_isShared_888_ == 0)
{
v___x_894_ = v___x_887_;
goto v_reusejp_893_;
}
else
{
lean_object* v_reuseFailAlloc_985_; 
v_reuseFailAlloc_985_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_985_, 0, v_timeout_872_);
lean_ctor_set(v_reuseFailAlloc_985_, 1, v_maxSteps_879_);
lean_ctor_set(v_reuseFailAlloc_985_, 2, v_cegarRounds_882_);
lean_ctor_set_uint8(v_reuseFailAlloc_985_, sizeof(void*)*3, v_trimProofs_873_);
lean_ctor_set_uint8(v_reuseFailAlloc_985_, sizeof(void*)*3 + 1, v_binaryProofs_874_);
lean_ctor_set_uint8(v_reuseFailAlloc_985_, sizeof(void*)*3 + 2, v_acNf_875_);
lean_ctor_set_uint8(v_reuseFailAlloc_985_, sizeof(void*)*3 + 3, v_andFlattening_876_);
lean_ctor_set_uint8(v_reuseFailAlloc_985_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_877_);
lean_ctor_set_uint8(v_reuseFailAlloc_985_, sizeof(void*)*3 + 8, v_graphviz_878_);
lean_ctor_set_uint8(v_reuseFailAlloc_985_, sizeof(void*)*3 + 10, v_solverMode_880_);
lean_ctor_set_uint8(v_reuseFailAlloc_985_, sizeof(void*)*3 + 11, v_uf_881_);
lean_ctor_set_uint8(v_reuseFailAlloc_985_, sizeof(void*)*3 + 13, v_eprSymBreak_883_);
lean_ctor_set_uint8(v_reuseFailAlloc_985_, sizeof(void*)*3 + 14, v_eprProjections_884_);
lean_ctor_set_uint8(v_reuseFailAlloc_985_, sizeof(void*)*3 + 15, v_eprRepairStratification_885_);
v___x_894_ = v_reuseFailAlloc_985_;
goto v_reusejp_893_;
}
v_reusejp_893_:
{
lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v_theoryState_898_; lean_object* v_satExpr_899_; lean_object* v_hypQueue_900_; lean_object* v_usedHyps_901_; uint8_t v_didChange_902_; lean_object* v_solverTimeBudgetMs_903_; lean_object* v_roundBudget_904_; lean_object* v___x_906_; uint8_t v_isShared_907_; uint8_t v_isSharedCheck_984_; 
lean_ctor_set_uint8(v___x_894_, sizeof(void*)*3 + 5, v___x_866_);
lean_ctor_set_uint8(v___x_894_, sizeof(void*)*3 + 6, v___x_866_);
lean_ctor_set_uint8(v___x_894_, sizeof(void*)*3 + 7, v___x_866_);
lean_ctor_set_uint8(v___x_894_, sizeof(void*)*3 + 9, v___x_866_);
lean_ctor_set_uint8(v___x_894_, sizeof(void*)*3 + 12, v___x_866_);
v___x_895_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__2));
v___x_896_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessContext_new(v_mode_871_, v___x_894_, v___x_895_);
v___x_897_ = lean_st_ref_take(v___y_840_);
v_theoryState_898_ = lean_ctor_get(v___x_897_, 3);
v_satExpr_899_ = lean_ctor_get(v___x_897_, 0);
v_hypQueue_900_ = lean_ctor_get(v___x_897_, 1);
v_usedHyps_901_ = lean_ctor_get(v___x_897_, 2);
v_didChange_902_ = lean_ctor_get_uint8(v___x_897_, sizeof(void*)*6);
v_solverTimeBudgetMs_903_ = lean_ctor_get(v___x_897_, 4);
v_roundBudget_904_ = lean_ctor_get(v___x_897_, 5);
v_isSharedCheck_984_ = !lean_is_exclusive(v___x_897_);
if (v_isSharedCheck_984_ == 0)
{
v___x_906_ = v___x_897_;
v_isShared_907_ = v_isSharedCheck_984_;
goto v_resetjp_905_;
}
else
{
lean_inc(v_roundBudget_904_);
lean_inc(v_solverTimeBudgetMs_903_);
lean_inc(v_theoryState_898_);
lean_inc(v_usedHyps_901_);
lean_inc(v_hypQueue_900_);
lean_inc(v_satExpr_899_);
lean_dec(v___x_897_);
v___x_906_ = lean_box(0);
v_isShared_907_ = v_isSharedCheck_984_;
goto v_resetjp_905_;
}
v_resetjp_905_:
{
lean_object* v_funState_908_; lean_object* v_bitvecState_909_; lean_object* v_eprState_910_; lean_object* v_preprocessCaches_911_; lean_object* v_satSolver_912_; lean_object* v___x_914_; uint8_t v_isShared_915_; uint8_t v_isSharedCheck_983_; 
v_funState_908_ = lean_ctor_get(v_theoryState_898_, 0);
v_bitvecState_909_ = lean_ctor_get(v_theoryState_898_, 1);
v_eprState_910_ = lean_ctor_get(v_theoryState_898_, 2);
v_preprocessCaches_911_ = lean_ctor_get(v_theoryState_898_, 3);
v_satSolver_912_ = lean_ctor_get(v_theoryState_898_, 4);
v_isSharedCheck_983_ = !lean_is_exclusive(v_theoryState_898_);
if (v_isSharedCheck_983_ == 0)
{
v___x_914_ = v_theoryState_898_;
v_isShared_915_ = v_isSharedCheck_983_;
goto v_resetjp_913_;
}
else
{
lean_inc(v_satSolver_912_);
lean_inc(v_preprocessCaches_911_);
lean_inc(v_eprState_910_);
lean_inc(v_bitvecState_909_);
lean_inc(v_funState_908_);
lean_dec(v_theoryState_898_);
v___x_914_ = lean_box(0);
v_isShared_915_ = v_isSharedCheck_983_;
goto v_resetjp_913_;
}
v_resetjp_913_:
{
lean_object* v___x_916_; lean_object* v___x_918_; 
v___x_916_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5);
if (v_isShared_915_ == 0)
{
lean_ctor_set(v___x_914_, 3, v___x_916_);
v___x_918_ = v___x_914_;
goto v_reusejp_917_;
}
else
{
lean_object* v_reuseFailAlloc_982_; 
v_reuseFailAlloc_982_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_982_, 0, v_funState_908_);
lean_ctor_set(v_reuseFailAlloc_982_, 1, v_bitvecState_909_);
lean_ctor_set(v_reuseFailAlloc_982_, 2, v_eprState_910_);
lean_ctor_set(v_reuseFailAlloc_982_, 3, v___x_916_);
lean_ctor_set(v_reuseFailAlloc_982_, 4, v_satSolver_912_);
v___x_918_ = v_reuseFailAlloc_982_;
goto v_reusejp_917_;
}
v_reusejp_917_:
{
lean_object* v___x_920_; 
if (v_isShared_907_ == 0)
{
lean_ctor_set(v___x_906_, 3, v___x_918_);
v___x_920_ = v___x_906_;
goto v_reusejp_919_;
}
else
{
lean_object* v_reuseFailAlloc_981_; 
v_reuseFailAlloc_981_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_981_, 0, v_satExpr_899_);
lean_ctor_set(v_reuseFailAlloc_981_, 1, v_hypQueue_900_);
lean_ctor_set(v_reuseFailAlloc_981_, 2, v_usedHyps_901_);
lean_ctor_set(v_reuseFailAlloc_981_, 3, v___x_918_);
lean_ctor_set(v_reuseFailAlloc_981_, 4, v_solverTimeBudgetMs_903_);
lean_ctor_set(v_reuseFailAlloc_981_, 5, v_roundBudget_904_);
lean_ctor_set_uint8(v_reuseFailAlloc_981_, sizeof(void*)*6, v_didChange_902_);
v___x_920_ = v_reuseFailAlloc_981_;
goto v_reusejp_919_;
}
v_reusejp_919_:
{
lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v_typeAnalysis_927_; lean_object* v_target_928_; lean_object* v_hypotheses_929_; uint8_t v_didChange_930_; lean_object* v_eprBvProblem_931_; lean_object* v___x_933_; uint8_t v_isShared_934_; uint8_t v_isSharedCheck_979_; 
v___x_921_ = lean_st_ref_put(v___y_840_, v___x_920_);
v___x_922_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8);
v___x_923_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10);
v___x_924_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_924_, 0, v___x_916_);
lean_ctor_set(v___x_924_, 1, v___x_922_);
lean_ctor_set(v___x_924_, 2, v___x_892_);
lean_ctor_set(v___x_924_, 3, v_bs_856_);
lean_ctor_set(v___x_924_, 4, v___x_923_);
lean_ctor_set_uint8(v___x_924_, sizeof(void*)*5, v___x_866_);
v___x_925_ = lean_st_mk_ref(v___x_924_);
v___x_926_ = lean_st_ref_take(v___x_925_);
v_typeAnalysis_927_ = lean_ctor_get(v___x_926_, 1);
v_target_928_ = lean_ctor_get(v___x_926_, 2);
v_hypotheses_929_ = lean_ctor_get(v___x_926_, 3);
v_didChange_930_ = lean_ctor_get_uint8(v___x_926_, sizeof(void*)*5);
v_eprBvProblem_931_ = lean_ctor_get(v___x_926_, 4);
v_isSharedCheck_979_ = !lean_is_exclusive(v___x_926_);
if (v_isSharedCheck_979_ == 0)
{
lean_object* v_unused_980_; 
v_unused_980_ = lean_ctor_get(v___x_926_, 0);
lean_dec(v_unused_980_);
v___x_933_ = v___x_926_;
v_isShared_934_ = v_isSharedCheck_979_;
goto v_resetjp_932_;
}
else
{
lean_inc(v_eprBvProblem_931_);
lean_inc(v_hypotheses_929_);
lean_inc(v_target_928_);
lean_inc(v_typeAnalysis_927_);
lean_dec(v___x_926_);
v___x_933_ = lean_box(0);
v_isShared_934_ = v_isSharedCheck_979_;
goto v_resetjp_932_;
}
v_resetjp_932_:
{
lean_object* v___x_936_; 
if (v_isShared_934_ == 0)
{
lean_ctor_set(v___x_933_, 0, v_preprocessCaches_911_);
v___x_936_ = v___x_933_;
goto v_reusejp_935_;
}
else
{
lean_object* v_reuseFailAlloc_978_; 
v_reuseFailAlloc_978_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_978_, 0, v_preprocessCaches_911_);
lean_ctor_set(v_reuseFailAlloc_978_, 1, v_typeAnalysis_927_);
lean_ctor_set(v_reuseFailAlloc_978_, 2, v_target_928_);
lean_ctor_set(v_reuseFailAlloc_978_, 3, v_hypotheses_929_);
lean_ctor_set(v_reuseFailAlloc_978_, 4, v_eprBvProblem_931_);
lean_ctor_set_uint8(v_reuseFailAlloc_978_, sizeof(void*)*5, v_didChange_930_);
v___x_936_ = v_reuseFailAlloc_978_;
goto v_reusejp_935_;
}
v_reusejp_935_:
{
lean_object* v___x_937_; lean_object* v___y_938_; uint8_t v___y_939_; 
v___x_937_ = lean_st_ref_put(v___x_925_, v___x_936_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize(v___x_891_, v___x_896_, v___x_925_, v___y_844_, v___y_845_, v___y_846_, v___y_847_, v___y_848_, v___y_849_, v___y_850_, v___y_851_, v___y_852_);
v___y_938_ = _res.v0;
v___y_939_ = _res.v1;
}
lean_dec_ref(v___x_896_);
lean_dec_ref_known(v___x_891_, 1);
if (v___y_939_ == 0)
{
lean_object* v___x_940_; lean_object* v_hypotheses_941_; lean_object* v___x_942_; lean_object* v_caches_943_; lean_object* v___x_944_; lean_object* v_theoryState_945_; lean_object* v_satExpr_946_; lean_object* v_hypQueue_947_; lean_object* v_usedHyps_948_; uint8_t v_didChange_949_; lean_object* v_solverTimeBudgetMs_950_; lean_object* v_roundBudget_951_; lean_object* v___x_953_; uint8_t v_isShared_954_; uint8_t v_isSharedCheck_976_; 
v___x_940_ = lean_st_ref_get(v___x_925_);
v_hypotheses_941_ = lean_ctor_get(v___x_940_, 3);
lean_inc_ref(v_hypotheses_941_);
lean_dec(v___x_940_);
v___x_942_ = lean_st_ref_get(v___x_925_);
lean_dec(v___x_925_);
v_caches_943_ = lean_ctor_get(v___x_942_, 0);
lean_inc_ref(v_caches_943_);
lean_dec(v___x_942_);
v___x_944_ = lean_st_ref_take(v___y_840_);
v_theoryState_945_ = lean_ctor_get(v___x_944_, 3);
v_satExpr_946_ = lean_ctor_get(v___x_944_, 0);
v_hypQueue_947_ = lean_ctor_get(v___x_944_, 1);
v_usedHyps_948_ = lean_ctor_get(v___x_944_, 2);
v_didChange_949_ = lean_ctor_get_uint8(v___x_944_, sizeof(void*)*6);
v_solverTimeBudgetMs_950_ = lean_ctor_get(v___x_944_, 4);
v_roundBudget_951_ = lean_ctor_get(v___x_944_, 5);
v_isSharedCheck_976_ = !lean_is_exclusive(v___x_944_);
if (v_isSharedCheck_976_ == 0)
{
v___x_953_ = v___x_944_;
v_isShared_954_ = v_isSharedCheck_976_;
goto v_resetjp_952_;
}
else
{
lean_inc(v_roundBudget_951_);
lean_inc(v_solverTimeBudgetMs_950_);
lean_inc(v_theoryState_945_);
lean_inc(v_usedHyps_948_);
lean_inc(v_hypQueue_947_);
lean_inc(v_satExpr_946_);
lean_dec(v___x_944_);
v___x_953_ = lean_box(0);
v_isShared_954_ = v_isSharedCheck_976_;
goto v_resetjp_952_;
}
v_resetjp_952_:
{
lean_object* v_funState_955_; lean_object* v_bitvecState_956_; lean_object* v_eprState_957_; lean_object* v_satSolver_958_; lean_object* v___x_960_; uint8_t v_isShared_961_; uint8_t v_isSharedCheck_974_; 
v_funState_955_ = lean_ctor_get(v_theoryState_945_, 0);
v_bitvecState_956_ = lean_ctor_get(v_theoryState_945_, 1);
v_eprState_957_ = lean_ctor_get(v_theoryState_945_, 2);
v_satSolver_958_ = lean_ctor_get(v_theoryState_945_, 4);
v_isSharedCheck_974_ = !lean_is_exclusive(v_theoryState_945_);
if (v_isSharedCheck_974_ == 0)
{
lean_object* v_unused_975_; 
v_unused_975_ = lean_ctor_get(v_theoryState_945_, 3);
lean_dec(v_unused_975_);
v___x_960_ = v_theoryState_945_;
v_isShared_961_ = v_isSharedCheck_974_;
goto v_resetjp_959_;
}
else
{
lean_inc(v_satSolver_958_);
lean_inc(v_eprState_957_);
lean_inc(v_bitvecState_956_);
lean_inc(v_funState_955_);
lean_dec(v_theoryState_945_);
v___x_960_ = lean_box(0);
v_isShared_961_ = v_isSharedCheck_974_;
goto v_resetjp_959_;
}
v_resetjp_959_:
{
lean_object* v___x_963_; 
if (v_isShared_961_ == 0)
{
lean_ctor_set(v___x_960_, 3, v_caches_943_);
v___x_963_ = v___x_960_;
goto v_reusejp_962_;
}
else
{
lean_object* v_reuseFailAlloc_973_; 
v_reuseFailAlloc_973_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_973_, 0, v_funState_955_);
lean_ctor_set(v_reuseFailAlloc_973_, 1, v_bitvecState_956_);
lean_ctor_set(v_reuseFailAlloc_973_, 2, v_eprState_957_);
lean_ctor_set(v_reuseFailAlloc_973_, 3, v_caches_943_);
lean_ctor_set(v_reuseFailAlloc_973_, 4, v_satSolver_958_);
v___x_963_ = v_reuseFailAlloc_973_;
goto v_reusejp_962_;
}
v_reusejp_962_:
{
lean_object* v___x_965_; 
if (v_isShared_954_ == 0)
{
lean_ctor_set(v___x_953_, 3, v___x_963_);
v___x_965_ = v___x_953_;
goto v_reusejp_964_;
}
else
{
lean_object* v_reuseFailAlloc_972_; 
v_reuseFailAlloc_972_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_972_, 0, v_satExpr_946_);
lean_ctor_set(v_reuseFailAlloc_972_, 1, v_hypQueue_947_);
lean_ctor_set(v_reuseFailAlloc_972_, 2, v_usedHyps_948_);
lean_ctor_set(v_reuseFailAlloc_972_, 3, v___x_963_);
lean_ctor_set(v_reuseFailAlloc_972_, 4, v_solverTimeBudgetMs_950_);
lean_ctor_set(v_reuseFailAlloc_972_, 5, v_roundBudget_951_);
lean_ctor_set_uint8(v_reuseFailAlloc_972_, sizeof(void*)*6, v_didChange_949_);
v___x_965_ = v_reuseFailAlloc_972_;
goto v_reusejp_964_;
}
v_reusejp_964_:
{
lean_object* v___x_966_; uint8_t v___x_967_; 
v___x_966_ = lean_st_ref_put(v___y_840_, v___x_965_);
v___x_967_ = lean_unbox(v___y_938_);
lean_dec(v___y_938_);
if (v___x_967_ == 0)
{
lean_object* v___x_968_; 
v___x_968_ = l_Array_append___redArg(v_hypQueue_864_, v_hypotheses_941_);
lean_dec_ref(v_hypotheses_941_);
v_hypQueue_803_ = v___x_968_;
v___y_804_ = v___y_839_;
v___y_805_ = v___y_840_;
v___y_806_ = v___y_841_;
v___y_807_ = v___y_842_;
v___y_808_ = v___y_843_;
v___y_809_ = v___y_844_;
v___y_810_ = v___y_845_;
v___y_811_ = v___y_846_;
v___y_812_ = v___y_847_;
v___y_813_ = v___y_848_;
v___y_814_ = v___y_849_;
v___y_815_ = v___y_850_;
v___y_816_ = v___y_851_;
v___y_817_ = v___y_852_;
goto v___jp_802_;
}
else
{
uint8_t v___x_969_; uint8_t v_tag_970_; lean_object* v___x_971_; 
lean_dec_ref(v_hypotheses_941_);
lean_dec_ref(v_hypQueue_864_);
v___x_969_ = 0;
v_tag_970_ = 0;
v___x_971_ = lean_box(v___x_969_);
struct lean_results_1 _res = {v___x_971_, v_tag_970_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_977_; 
lean_dec(v___x_925_);
lean_dec_ref(v_hypQueue_864_);
v_tag_977_ = 1;
struct lean_results_1 _res = {v___y_938_, v_tag_977_};
return _res;
}
}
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
lean_dec(v_snd_862_);
v_hypQueue_803_ = v_hypQueue_864_;
v___y_804_ = v___y_839_;
v___y_805_ = v___y_840_;
v___y_806_ = v___y_841_;
v___y_807_ = v___y_842_;
v___y_808_ = v___y_843_;
v___y_809_ = v___y_844_;
v___y_810_ = v___y_845_;
v___y_811_ = v___y_846_;
v___y_812_ = v___y_847_;
v___y_813_ = v___y_848_;
v___y_814_ = v___y_849_;
v___y_815_ = v___y_850_;
v___y_816_ = v___y_851_;
v___y_817_ = v___y_852_;
goto v___jp_802_;
}
}
else
{
uint8_t v___x_987_; uint8_t v_tag_988_; lean_object* v___x_989_; 
lean_dec_ref(v_hypQueue_838_);
v___x_987_ = 2;
v_tag_988_ = 0;
v___x_989_ = lean_box(v___x_987_);
struct lean_results_1 _res = {v___x_989_, v_tag_988_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___boxed(lean_object* v_a_1417_, lean_object* v_a_1418_, lean_object* v_a_1419_, lean_object* v_a_1420_, lean_object* v_a_1421_, lean_object* v_a_1422_, lean_object* v_a_1423_, lean_object* v_a_1424_, lean_object* v_a_1425_, lean_object* v_a_1426_, lean_object* v_a_1427_, lean_object* v_a_1428_, lean_object* v_a_1429_, lean_object* v_a_1430_, lean_object* v_a_1431_){
_start:
{
lean_object* v_res_1432_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps(v_a_1417_, v_a_1418_, v_a_1419_, v_a_1420_, v_a_1421_, v_a_1422_, v_a_1423_, v_a_1424_, v_a_1425_, v_a_1426_, v_a_1427_, v_a_1428_, v_a_1429_, v_a_1430_);
v_res_1432_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1432_, 0, _res.v0);
}
lean_dec(v_a_1430_);
lean_dec_ref(v_a_1429_);
lean_dec(v_a_1428_);
lean_dec_ref(v_a_1427_);
lean_dec(v_a_1426_);
lean_dec_ref(v_a_1425_);
lean_dec(v_a_1424_);
lean_dec_ref(v_a_1423_);
lean_dec(v_a_1422_);
lean_dec(v_a_1421_);
lean_dec_ref(v_a_1420_);
lean_dec(v_a_1419_);
lean_dec(v_a_1418_);
lean_dec_ref(v_a_1417_);
return v_res_1432_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0(lean_object* v_00_u03b1_1433_, lean_object* v_msg_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_, lean_object* v___y_1438_, lean_object* v___y_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0___redArg(v_msg_1434_, v___y_1445_, v___y_1446_, v___y_1447_, v___y_1448_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0___boxed(lean_object** _args){
lean_object* v_00_u03b1_1452_ = _args[0];
lean_object* v_msg_1453_ = _args[1];
lean_object* v___y_1454_ = _args[2];
lean_object* v___y_1455_ = _args[3];
lean_object* v___y_1456_ = _args[4];
lean_object* v___y_1457_ = _args[5];
lean_object* v___y_1458_ = _args[6];
lean_object* v___y_1459_ = _args[7];
lean_object* v___y_1460_ = _args[8];
lean_object* v___y_1461_ = _args[9];
lean_object* v___y_1462_ = _args[10];
lean_object* v___y_1463_ = _args[11];
lean_object* v___y_1464_ = _args[12];
lean_object* v___y_1465_ = _args[13];
lean_object* v___y_1466_ = _args[14];
lean_object* v___y_1467_ = _args[15];
lean_object* v___y_1468_ = _args[16];
_start:
{
lean_object* v_res_1469_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0(v_00_u03b1_1452_, v_msg_1453_, v___y_1454_, v___y_1455_, v___y_1456_, v___y_1457_, v___y_1458_, v___y_1459_, v___y_1460_, v___y_1461_, v___y_1462_, v___y_1463_, v___y_1464_, v___y_1465_, v___y_1466_, v___y_1467_);
v_res_1469_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1469_, 0, _res.v0);
}
lean_dec(v___y_1467_);
lean_dec_ref(v___y_1466_);
lean_dec(v___y_1465_);
lean_dec_ref(v___y_1464_);
lean_dec(v___y_1463_);
lean_dec_ref(v___y_1462_);
lean_dec(v___y_1461_);
lean_dec_ref(v___y_1460_);
lean_dec(v___y_1459_);
lean_dec(v___y_1458_);
lean_dec_ref(v___y_1457_);
lean_dec(v___y_1456_);
lean_dec(v___y_1455_);
lean_dec_ref(v___y_1454_);
return v_res_1469_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2(lean_object* v_as_1470_, size_t v_i_1471_, size_t v_stop_1472_, lean_object* v_b_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2___redArg(v_as_1470_, v_i_1471_, v_stop_1472_, v_b_1473_, v___y_1482_, v___y_1483_, v___y_1484_, v___y_1485_, v___y_1486_, v___y_1487_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2___boxed(lean_object** _args){
lean_object* v_as_1491_ = _args[0];
lean_object* v_i_1492_ = _args[1];
lean_object* v_stop_1493_ = _args[2];
lean_object* v_b_1494_ = _args[3];
lean_object* v___y_1495_ = _args[4];
lean_object* v___y_1496_ = _args[5];
lean_object* v___y_1497_ = _args[6];
lean_object* v___y_1498_ = _args[7];
lean_object* v___y_1499_ = _args[8];
lean_object* v___y_1500_ = _args[9];
lean_object* v___y_1501_ = _args[10];
lean_object* v___y_1502_ = _args[11];
lean_object* v___y_1503_ = _args[12];
lean_object* v___y_1504_ = _args[13];
lean_object* v___y_1505_ = _args[14];
lean_object* v___y_1506_ = _args[15];
lean_object* v___y_1507_ = _args[16];
lean_object* v___y_1508_ = _args[17];
lean_object* v___y_1509_ = _args[18];
_start:
{
size_t v_i_boxed_1510_; size_t v_stop_boxed_1511_; lean_object* v_res_1512_; 
v_i_boxed_1510_ = lean_unbox_usize(v_i_1492_);
lean_dec(v_i_1492_);
v_stop_boxed_1511_ = lean_unbox_usize(v_stop_1493_);
lean_dec(v_stop_1493_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2(v_as_1491_, v_i_boxed_1510_, v_stop_boxed_1511_, v_b_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_, v___y_1499_, v___y_1500_, v___y_1501_, v___y_1502_, v___y_1503_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_, v___y_1508_);
v_res_1512_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1512_, 0, _res.v0);
}
lean_dec(v___y_1508_);
lean_dec_ref(v___y_1507_);
lean_dec(v___y_1506_);
lean_dec_ref(v___y_1505_);
lean_dec(v___y_1504_);
lean_dec_ref(v___y_1503_);
lean_dec(v___y_1502_);
lean_dec_ref(v___y_1501_);
lean_dec(v___y_1500_);
lean_dec(v___y_1499_);
lean_dec_ref(v___y_1498_);
lean_dec(v___y_1497_);
lean_dec(v___y_1496_);
lean_dec_ref(v___y_1495_);
lean_dec_ref(v_as_1491_);
return v_res_1512_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9(lean_object* v_00_u03b1_1513_, lean_object* v_x_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9___redArg(v_x_1514_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9___boxed(lean_object** _args){
lean_object* v_00_u03b1_1532_ = _args[0];
lean_object* v_x_1533_ = _args[1];
lean_object* v___y_1534_ = _args[2];
lean_object* v___y_1535_ = _args[3];
lean_object* v___y_1536_ = _args[4];
lean_object* v___y_1537_ = _args[5];
lean_object* v___y_1538_ = _args[6];
lean_object* v___y_1539_ = _args[7];
lean_object* v___y_1540_ = _args[8];
lean_object* v___y_1541_ = _args[9];
lean_object* v___y_1542_ = _args[10];
lean_object* v___y_1543_ = _args[11];
lean_object* v___y_1544_ = _args[12];
lean_object* v___y_1545_ = _args[13];
lean_object* v___y_1546_ = _args[14];
lean_object* v___y_1547_ = _args[15];
lean_object* v___y_1548_ = _args[16];
_start:
{
lean_object* v_res_1549_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9(v_00_u03b1_1532_, v_x_1533_, v___y_1534_, v___y_1535_, v___y_1536_, v___y_1537_, v___y_1538_, v___y_1539_, v___y_1540_, v___y_1541_, v___y_1542_, v___y_1543_, v___y_1544_, v___y_1545_, v___y_1546_, v___y_1547_);
v_res_1549_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1549_, 0, _res.v0);
}
lean_dec(v___y_1547_);
lean_dec_ref(v___y_1546_);
lean_dec(v___y_1545_);
lean_dec_ref(v___y_1544_);
lean_dec(v___y_1543_);
lean_dec_ref(v___y_1542_);
lean_dec(v___y_1541_);
lean_dec_ref(v___y_1540_);
lean_dec(v___y_1539_);
lean_dec(v___y_1538_);
lean_dec_ref(v___y_1537_);
lean_dec(v___y_1536_);
lean_dec(v___y_1535_);
lean_dec_ref(v___y_1534_);
lean_dec_ref(v_x_1533_);
return v_res_1549_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8(lean_object* v_oldTraces_1550_, lean_object* v_data_1551_, lean_object* v_ref_1552_, lean_object* v_msg_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8___redArg(v_oldTraces_1550_, v_data_1551_, v_ref_1552_, v_msg_1553_, v___y_1564_, v___y_1565_, v___y_1566_, v___y_1567_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8___boxed(lean_object** _args){
lean_object* v_oldTraces_1571_ = _args[0];
lean_object* v_data_1572_ = _args[1];
lean_object* v_ref_1573_ = _args[2];
lean_object* v_msg_1574_ = _args[3];
lean_object* v___y_1575_ = _args[4];
lean_object* v___y_1576_ = _args[5];
lean_object* v___y_1577_ = _args[6];
lean_object* v___y_1578_ = _args[7];
lean_object* v___y_1579_ = _args[8];
lean_object* v___y_1580_ = _args[9];
lean_object* v___y_1581_ = _args[10];
lean_object* v___y_1582_ = _args[11];
lean_object* v___y_1583_ = _args[12];
lean_object* v___y_1584_ = _args[13];
lean_object* v___y_1585_ = _args[14];
lean_object* v___y_1586_ = _args[15];
lean_object* v___y_1587_ = _args[16];
lean_object* v___y_1588_ = _args[17];
lean_object* v___y_1589_ = _args[18];
_start:
{
lean_object* v_res_1590_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8(v_oldTraces_1571_, v_data_1572_, v_ref_1573_, v_msg_1574_, v___y_1575_, v___y_1576_, v___y_1577_, v___y_1578_, v___y_1579_, v___y_1580_, v___y_1581_, v___y_1582_, v___y_1583_, v___y_1584_, v___y_1585_, v___y_1586_, v___y_1587_, v___y_1588_);
v_res_1590_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1590_, 0, _res.v0);
}
lean_dec(v___y_1588_);
lean_dec_ref(v___y_1587_);
lean_dec(v___y_1586_);
lean_dec_ref(v___y_1585_);
lean_dec(v___y_1584_);
lean_dec_ref(v___y_1583_);
lean_dec(v___y_1582_);
lean_dec_ref(v___y_1581_);
lean_dec(v___y_1580_);
lean_dec(v___y_1579_);
lean_dec_ref(v___y_1578_);
lean_dec(v___y_1577_);
lean_dec(v___y_1576_);
lean_dec_ref(v___y_1575_);
return v_res_1590_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Main(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Lemmas(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Normalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Lemmas(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_BVDecide_Normalize(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Main(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Lemmas(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_BVDecide_Normalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_BVDecide_Prover_Cegar_Lemmas(builtin);
}
#ifdef __cplusplus
}
#endif
