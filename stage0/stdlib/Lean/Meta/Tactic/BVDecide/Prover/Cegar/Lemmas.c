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
lean_object* l_Lean_Meta_Tactic_BVDecide_SatAtBVLogical_and___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
double lean_float_of_nat(lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
double lean_float_div(double, double);
lean_object* l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_LemmaM_resetLemmas___redArg(lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_SatAtBVLogical_of(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Tactic_BVDecide_LemmaM_getLemmas___redArg(lean_object*);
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
lean_object* l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__6___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___boxed(lean_object**);
static const lean_array_object l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0___boxed(lean_object**);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Processing new lemmas"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__11(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__11___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8_spec__9(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__10(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__10___boxed(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__0;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__1 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__1_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__2;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static double l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__20;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2___boxed(lean_object**);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___redArg(lean_object* v___y_70_){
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
lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_98_ = lean_st_ref_put(v___y_70_, v___x_97_);
v___x_99_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_99_, 0, v_traces_74_);
return v___x_99_;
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
v_res_107_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___redArg(v___y_105_);
lean_dec(v___y_105_);
return v_res_107_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5(lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_, lean_object* v___y_121_){
_start:
{
lean_object* v___x_123_; 
v___x_123_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___redArg(v___y_121_);
return v___x_123_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___boxed(lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_){
_start:
{
lean_object* v_res_139_; 
v_res_139_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5(v___y_124_, v___y_125_, v___y_126_, v___y_127_, v___y_128_, v___y_129_, v___y_130_, v___y_131_, v___y_132_, v___y_133_, v___y_134_, v___y_135_, v___y_136_, v___y_137_);
lean_dec(v___y_137_);
lean_dec_ref(v___y_136_);
lean_dec(v___y_135_);
lean_dec_ref(v___y_134_);
lean_dec(v___y_133_);
lean_dec_ref(v___y_132_);
lean_dec(v___y_131_);
lean_dec_ref(v___y_130_);
lean_dec(v___y_129_);
lean_dec(v___y_128_);
lean_dec_ref(v___y_127_);
lean_dec(v___y_126_);
lean_dec(v___y_125_);
lean_dec_ref(v___y_124_);
return v_res_139_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__6(lean_object* v_opts_140_, lean_object* v_opt_141_){
_start:
{
lean_object* v_name_142_; lean_object* v_defValue_143_; lean_object* v_map_144_; lean_object* v___x_145_; 
v_name_142_ = lean_ctor_get(v_opt_141_, 0);
v_defValue_143_ = lean_ctor_get(v_opt_141_, 1);
v_map_144_ = lean_ctor_get(v_opts_140_, 0);
v___x_145_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_144_, v_name_142_);
if (lean_obj_tag(v___x_145_) == 0)
{
uint8_t v___x_146_; 
v___x_146_ = lean_unbox(v_defValue_143_);
return v___x_146_;
}
else
{
lean_object* v_val_147_; 
v_val_147_ = lean_ctor_get(v___x_145_, 0);
lean_inc(v_val_147_);
lean_dec_ref_known(v___x_145_, 1);
if (lean_obj_tag(v_val_147_) == 1)
{
uint8_t v_v_148_; 
v_v_148_ = lean_ctor_get_uint8(v_val_147_, 0);
lean_dec_ref_known(v_val_147_, 0);
return v_v_148_;
}
else
{
uint8_t v___x_149_; 
lean_dec(v_val_147_);
v___x_149_ = lean_unbox(v_defValue_143_);
return v___x_149_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__6___boxed(lean_object* v_opts_150_, lean_object* v_opt_151_){
_start:
{
uint8_t v_res_152_; lean_object* v_r_153_; 
v_res_152_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__6(v_opts_150_, v_opt_151_);
lean_dec_ref(v_opt_151_);
lean_dec_ref(v_opts_150_);
v_r_153_ = lean_box(v_res_152_);
return v_r_153_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2___redArg(lean_object* v_as_154_, size_t v_i_155_, size_t v_stop_156_, lean_object* v_b_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_){
_start:
{
uint8_t v___x_165_; 
v___x_165_ = lean_usize_dec_eq(v_i_155_, v_stop_156_);
if (v___x_165_ == 0)
{
lean_object* v___x_166_; lean_object* v___x_167_; 
v___x_166_ = lean_array_uget_borrowed(v_as_154_, v_i_155_);
lean_inc(v___x_166_);
v___x_167_ = l_Lean_Meta_Tactic_BVDecide_SatAtBVLogical_and___redArg(v_b_157_, v___x_166_, v___y_158_, v___y_159_, v___y_160_, v___y_161_, v___y_162_, v___y_163_);
if (lean_obj_tag(v___x_167_) == 0)
{
lean_object* v_a_168_; size_t v___x_169_; size_t v___x_170_; 
v_a_168_ = lean_ctor_get(v___x_167_, 0);
lean_inc(v_a_168_);
lean_dec_ref_known(v___x_167_, 1);
v___x_169_ = ((size_t)1ULL);
v___x_170_ = lean_usize_add(v_i_155_, v___x_169_);
v_i_155_ = v___x_170_;
v_b_157_ = v_a_168_;
goto _start;
}
else
{
return v___x_167_;
}
}
else
{
lean_object* v___x_172_; 
v___x_172_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_172_, 0, v_b_157_);
return v___x_172_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2___redArg___boxed(lean_object* v_as_173_, lean_object* v_i_174_, lean_object* v_stop_175_, lean_object* v_b_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_, lean_object* v___y_183_){
_start:
{
size_t v_i_boxed_184_; size_t v_stop_boxed_185_; lean_object* v_res_186_; 
v_i_boxed_184_ = lean_unbox_usize(v_i_174_);
lean_dec(v_i_174_);
v_stop_boxed_185_ = lean_unbox_usize(v_stop_175_);
lean_dec(v_stop_175_);
v_res_186_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2___redArg(v_as_173_, v_i_boxed_184_, v_stop_boxed_185_, v_b_176_, v___y_177_, v___y_178_, v___y_179_, v___y_180_, v___y_181_, v___y_182_);
lean_dec(v___y_182_);
lean_dec_ref(v___y_181_);
lean_dec(v___y_180_);
lean_dec_ref(v___y_179_);
lean_dec(v___y_178_);
lean_dec_ref(v___y_177_);
lean_dec_ref(v_as_173_);
return v_res_186_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0_spec__0(lean_object* v_msgData_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_){
_start:
{
lean_object* v___x_193_; lean_object* v_env_194_; uint8_t v___x_195_; lean_object* v_env_196_; lean_object* v___x_197_; lean_object* v_toCold_198_; lean_object* v_mctx_199_; lean_object* v_lctx_200_; lean_object* v_options_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; 
v___x_193_ = lean_st_ref_get(v___y_191_);
v_env_194_ = lean_ctor_get(v___x_193_, 0);
lean_inc_ref(v_env_194_);
lean_dec(v___x_193_);
v___x_195_ = 0;
v_env_196_ = l_Lean_Environment_setRecordingDeps(v_env_194_, v___x_195_);
v___x_197_ = lean_st_ref_get(v___y_189_);
v_toCold_198_ = lean_ctor_get(v___y_190_, 0);
v_mctx_199_ = lean_ctor_get(v___x_197_, 0);
lean_inc_ref(v_mctx_199_);
lean_dec(v___x_197_);
v_lctx_200_ = lean_ctor_get(v___y_188_, 2);
v_options_201_ = lean_ctor_get(v_toCold_198_, 2);
lean_inc_ref(v_options_201_);
lean_inc_ref(v_lctx_200_);
v___x_202_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_202_, 0, v_env_196_);
lean_ctor_set(v___x_202_, 1, v_mctx_199_);
lean_ctor_set(v___x_202_, 2, v_lctx_200_);
lean_ctor_set(v___x_202_, 3, v_options_201_);
v___x_203_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_203_, 0, v___x_202_);
lean_ctor_set(v___x_203_, 1, v_msgData_187_);
v___x_204_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_204_, 0, v___x_203_);
return v___x_204_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0_spec__0___boxed(lean_object* v_msgData_205_, lean_object* v___y_206_, lean_object* v___y_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_){
_start:
{
lean_object* v_res_211_; 
v_res_211_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0_spec__0(v_msgData_205_, v___y_206_, v___y_207_, v___y_208_, v___y_209_);
lean_dec(v___y_209_);
lean_dec_ref(v___y_208_);
lean_dec(v___y_207_);
lean_dec_ref(v___y_206_);
return v_res_211_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0___redArg(lean_object* v_msg_212_, lean_object* v___y_213_, lean_object* v___y_214_, lean_object* v___y_215_, lean_object* v___y_216_){
_start:
{
lean_object* v_ref_218_; lean_object* v___x_219_; lean_object* v_a_220_; lean_object* v___x_222_; uint8_t v_isShared_223_; uint8_t v_isSharedCheck_228_; 
v_ref_218_ = lean_ctor_get(v___y_215_, 2);
v___x_219_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0_spec__0(v_msg_212_, v___y_213_, v___y_214_, v___y_215_, v___y_216_);
v_a_220_ = lean_ctor_get(v___x_219_, 0);
v_isSharedCheck_228_ = !lean_is_exclusive(v___x_219_);
if (v_isSharedCheck_228_ == 0)
{
v___x_222_ = v___x_219_;
v_isShared_223_ = v_isSharedCheck_228_;
goto v_resetjp_221_;
}
else
{
lean_inc(v_a_220_);
lean_dec(v___x_219_);
v___x_222_ = lean_box(0);
v_isShared_223_ = v_isSharedCheck_228_;
goto v_resetjp_221_;
}
v_resetjp_221_:
{
lean_object* v___x_224_; lean_object* v___x_226_; 
lean_inc(v_ref_218_);
v___x_224_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_224_, 0, v_ref_218_);
lean_ctor_set(v___x_224_, 1, v_a_220_);
if (v_isShared_223_ == 0)
{
lean_ctor_set_tag(v___x_222_, 1);
lean_ctor_set(v___x_222_, 0, v___x_224_);
v___x_226_ = v___x_222_;
goto v_reusejp_225_;
}
else
{
lean_object* v_reuseFailAlloc_227_; 
v_reuseFailAlloc_227_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_227_, 0, v___x_224_);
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
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0___redArg___boxed(lean_object* v_msg_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_, lean_object* v___y_234_){
_start:
{
lean_object* v_res_235_; 
v_res_235_ = l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0___redArg(v_msg_229_, v___y_230_, v___y_231_, v___y_232_, v___y_233_);
lean_dec(v___y_233_);
lean_dec_ref(v___y_232_);
lean_dec(v___y_231_);
lean_dec_ref(v___y_230_);
return v_res_235_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___closed__4(void){
_start:
{
lean_object* v___x_241_; lean_object* v___x_242_; 
v___x_241_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___closed__3));
v___x_242_ = l_Lean_stringToMessageData(v___x_241_);
return v___x_242_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1(lean_object* v_as_243_, size_t v_sz_244_, size_t v_i_245_, lean_object* v_b_246_, lean_object* v___y_247_, lean_object* v___y_248_, lean_object* v___y_249_, lean_object* v___y_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v___y_259_, lean_object* v___y_260_){
_start:
{
lean_object* v_a_263_; uint8_t v___x_267_; 
v___x_267_ = lean_usize_dec_lt(v_i_245_, v_sz_244_);
if (v___x_267_ == 0)
{
lean_object* v___x_268_; 
v___x_268_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_268_, 0, v_b_246_);
return v___x_268_;
}
else
{
lean_object* v_a_269_; lean_object* v___x_270_; lean_object* v___x_271_; 
v_a_269_ = lean_array_uget_borrowed(v_as_243_, v_i_245_);
v___x_270_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___closed__0));
v___x_271_ = l_Lean_Core_checkSystem(v___x_270_, v___y_259_, v___y_260_);
if (lean_obj_tag(v___x_271_) == 0)
{
lean_object* v_type_272_; lean_object* v___x_273_; uint8_t v___x_274_; 
lean_dec_ref_known(v___x_271_, 1);
v_type_272_ = lean_ctor_get(v_a_269_, 1);
v___x_273_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___closed__2));
v___x_274_ = l_Lean_Expr_isConstOf(v_type_272_, v___x_273_);
if (v___x_274_ == 0)
{
lean_object* v___x_275_; 
v___x_275_ = l_Lean_Meta_Tactic_BVDecide_LemmaM_resetLemmas___redArg(v___y_249_);
if (lean_obj_tag(v___x_275_) == 0)
{
lean_object* v___x_276_; 
lean_dec_ref_known(v___x_275_, 1);
lean_inc(v_a_269_);
v___x_276_ = l_Lean_Meta_Tactic_BVDecide_SatAtBVLogical_of(v_a_269_, v___y_249_, v___y_250_, v___y_251_, v___y_252_, v___y_253_, v___y_254_, v___y_255_, v___y_256_, v___y_257_, v___y_258_, v___y_259_, v___y_260_);
if (lean_obj_tag(v___x_276_) == 0)
{
lean_object* v_a_277_; 
v_a_277_ = lean_ctor_get(v___x_276_, 0);
lean_inc(v_a_277_);
lean_dec_ref_known(v___x_276_, 1);
if (lean_obj_tag(v_a_277_) == 1)
{
lean_object* v_val_278_; lean_object* v___x_279_; 
v_val_278_ = lean_ctor_get(v_a_277_, 0);
lean_inc(v_val_278_);
lean_dec_ref_known(v_a_277_, 1);
v___x_279_ = l_Lean_Meta_Tactic_BVDecide_LemmaM_getLemmas___redArg(v___y_249_);
if (lean_obj_tag(v___x_279_) == 0)
{
lean_object* v_a_280_; lean_object* v___x_281_; lean_object* v___x_282_; 
v_a_280_ = lean_ctor_get(v___x_279_, 0);
lean_inc(v_a_280_);
lean_dec_ref_known(v___x_279_, 1);
v___x_281_ = l_Array_append___redArg(v_b_246_, v_a_280_);
lean_dec(v_a_280_);
v___x_282_ = lean_array_push(v___x_281_, v_val_278_);
v_a_263_ = v___x_282_;
goto v___jp_262_;
}
else
{
lean_dec(v_val_278_);
lean_dec_ref(v_b_246_);
return v___x_279_;
}
}
else
{
lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; 
lean_dec(v_a_277_);
v___x_283_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___closed__4, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___closed__4);
lean_inc_ref(v_type_272_);
v___x_284_ = l_Lean_MessageData_ofExpr(v_type_272_);
v___x_285_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_285_, 0, v___x_283_);
lean_ctor_set(v___x_285_, 1, v___x_284_);
v___x_286_ = l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0___redArg(v___x_285_, v___y_257_, v___y_258_, v___y_259_, v___y_260_);
if (lean_obj_tag(v___x_286_) == 0)
{
lean_dec_ref_known(v___x_286_, 1);
v_a_263_ = v_b_246_;
goto v___jp_262_;
}
else
{
lean_object* v_a_287_; lean_object* v___x_289_; uint8_t v_isShared_290_; uint8_t v_isSharedCheck_294_; 
lean_dec_ref(v_b_246_);
v_a_287_ = lean_ctor_get(v___x_286_, 0);
v_isSharedCheck_294_ = !lean_is_exclusive(v___x_286_);
if (v_isSharedCheck_294_ == 0)
{
v___x_289_ = v___x_286_;
v_isShared_290_ = v_isSharedCheck_294_;
goto v_resetjp_288_;
}
else
{
lean_inc(v_a_287_);
lean_dec(v___x_286_);
v___x_289_ = lean_box(0);
v_isShared_290_ = v_isSharedCheck_294_;
goto v_resetjp_288_;
}
v_resetjp_288_:
{
lean_object* v___x_292_; 
if (v_isShared_290_ == 0)
{
v___x_292_ = v___x_289_;
goto v_reusejp_291_;
}
else
{
lean_object* v_reuseFailAlloc_293_; 
v_reuseFailAlloc_293_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_293_, 0, v_a_287_);
v___x_292_ = v_reuseFailAlloc_293_;
goto v_reusejp_291_;
}
v_reusejp_291_:
{
return v___x_292_;
}
}
}
}
}
else
{
lean_object* v_a_295_; lean_object* v___x_297_; uint8_t v_isShared_298_; uint8_t v_isSharedCheck_302_; 
lean_dec_ref(v_b_246_);
v_a_295_ = lean_ctor_get(v___x_276_, 0);
v_isSharedCheck_302_ = !lean_is_exclusive(v___x_276_);
if (v_isSharedCheck_302_ == 0)
{
v___x_297_ = v___x_276_;
v_isShared_298_ = v_isSharedCheck_302_;
goto v_resetjp_296_;
}
else
{
lean_inc(v_a_295_);
lean_dec(v___x_276_);
v___x_297_ = lean_box(0);
v_isShared_298_ = v_isSharedCheck_302_;
goto v_resetjp_296_;
}
v_resetjp_296_:
{
lean_object* v___x_300_; 
if (v_isShared_298_ == 0)
{
v___x_300_ = v___x_297_;
goto v_reusejp_299_;
}
else
{
lean_object* v_reuseFailAlloc_301_; 
v_reuseFailAlloc_301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_301_, 0, v_a_295_);
v___x_300_ = v_reuseFailAlloc_301_;
goto v_reusejp_299_;
}
v_reusejp_299_:
{
return v___x_300_;
}
}
}
}
else
{
lean_object* v_a_303_; lean_object* v___x_305_; uint8_t v_isShared_306_; uint8_t v_isSharedCheck_310_; 
lean_dec_ref(v_b_246_);
v_a_303_ = lean_ctor_get(v___x_275_, 0);
v_isSharedCheck_310_ = !lean_is_exclusive(v___x_275_);
if (v_isSharedCheck_310_ == 0)
{
v___x_305_ = v___x_275_;
v_isShared_306_ = v_isSharedCheck_310_;
goto v_resetjp_304_;
}
else
{
lean_inc(v_a_303_);
lean_dec(v___x_275_);
v___x_305_ = lean_box(0);
v_isShared_306_ = v_isSharedCheck_310_;
goto v_resetjp_304_;
}
v_resetjp_304_:
{
lean_object* v___x_308_; 
if (v_isShared_306_ == 0)
{
v___x_308_ = v___x_305_;
goto v_reusejp_307_;
}
else
{
lean_object* v_reuseFailAlloc_309_; 
v_reuseFailAlloc_309_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_309_, 0, v_a_303_);
v___x_308_ = v_reuseFailAlloc_309_;
goto v_reusejp_307_;
}
v_reusejp_307_:
{
return v___x_308_;
}
}
}
}
else
{
v_a_263_ = v_b_246_;
goto v___jp_262_;
}
}
else
{
lean_object* v_a_311_; lean_object* v___x_313_; uint8_t v_isShared_314_; uint8_t v_isSharedCheck_318_; 
lean_dec_ref(v_b_246_);
v_a_311_ = lean_ctor_get(v___x_271_, 0);
v_isSharedCheck_318_ = !lean_is_exclusive(v___x_271_);
if (v_isSharedCheck_318_ == 0)
{
v___x_313_ = v___x_271_;
v_isShared_314_ = v_isSharedCheck_318_;
goto v_resetjp_312_;
}
else
{
lean_inc(v_a_311_);
lean_dec(v___x_271_);
v___x_313_ = lean_box(0);
v_isShared_314_ = v_isSharedCheck_318_;
goto v_resetjp_312_;
}
v_resetjp_312_:
{
lean_object* v___x_316_; 
if (v_isShared_314_ == 0)
{
v___x_316_ = v___x_313_;
goto v_reusejp_315_;
}
else
{
lean_object* v_reuseFailAlloc_317_; 
v_reuseFailAlloc_317_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_317_, 0, v_a_311_);
v___x_316_ = v_reuseFailAlloc_317_;
goto v_reusejp_315_;
}
v_reusejp_315_:
{
return v___x_316_;
}
}
}
}
v___jp_262_:
{
size_t v___x_264_; size_t v___x_265_; 
v___x_264_ = ((size_t)1ULL);
v___x_265_ = lean_usize_add(v_i_245_, v___x_264_);
v_i_245_ = v___x_265_;
v_b_246_ = v_a_263_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1___boxed(lean_object** _args){
lean_object* v_as_319_ = _args[0];
lean_object* v_sz_320_ = _args[1];
lean_object* v_i_321_ = _args[2];
lean_object* v_b_322_ = _args[3];
lean_object* v___y_323_ = _args[4];
lean_object* v___y_324_ = _args[5];
lean_object* v___y_325_ = _args[6];
lean_object* v___y_326_ = _args[7];
lean_object* v___y_327_ = _args[8];
lean_object* v___y_328_ = _args[9];
lean_object* v___y_329_ = _args[10];
lean_object* v___y_330_ = _args[11];
lean_object* v___y_331_ = _args[12];
lean_object* v___y_332_ = _args[13];
lean_object* v___y_333_ = _args[14];
lean_object* v___y_334_ = _args[15];
lean_object* v___y_335_ = _args[16];
lean_object* v___y_336_ = _args[17];
lean_object* v___y_337_ = _args[18];
_start:
{
size_t v_sz_boxed_338_; size_t v_i_boxed_339_; lean_object* v_res_340_; 
v_sz_boxed_338_ = lean_unbox_usize(v_sz_320_);
lean_dec(v_sz_320_);
v_i_boxed_339_ = lean_unbox_usize(v_i_321_);
lean_dec(v_i_321_);
v_res_340_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1(v_as_319_, v_sz_boxed_338_, v_i_boxed_339_, v_b_322_, v___y_323_, v___y_324_, v___y_325_, v___y_326_, v___y_327_, v___y_328_, v___y_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_, v___y_334_, v___y_335_, v___y_336_);
lean_dec(v___y_336_);
lean_dec_ref(v___y_335_);
lean_dec(v___y_334_);
lean_dec_ref(v___y_333_);
lean_dec(v___y_332_);
lean_dec_ref(v___y_331_);
lean_dec(v___y_330_);
lean_dec_ref(v___y_329_);
lean_dec(v___y_328_);
lean_dec(v___y_327_);
lean_dec_ref(v___y_326_);
lean_dec(v___y_325_);
lean_dec(v___y_324_);
lean_dec_ref(v___y_323_);
lean_dec_ref(v_as_319_);
return v_res_340_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0(lean_object* v_____r_343_, lean_object* v_hypQueue_344_, lean_object* v___y_345_, lean_object* v___y_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_, lean_object* v___y_356_, lean_object* v___y_357_, lean_object* v___y_358_){
_start:
{
lean_object* v_a_361_; lean_object* v___x_381_; lean_object* v___x_382_; size_t v_sz_383_; size_t v___x_384_; lean_object* v___x_385_; 
v___x_381_ = lean_unsigned_to_nat(0u);
v___x_382_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0___closed__0));
v_sz_383_ = lean_array_size(v_hypQueue_344_);
v___x_384_ = ((size_t)0ULL);
v___x_385_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1(v_hypQueue_344_, v_sz_383_, v___x_384_, v___x_382_, v___y_345_, v___y_346_, v___y_347_, v___y_348_, v___y_349_, v___y_350_, v___y_351_, v___y_352_, v___y_353_, v___y_354_, v___y_355_, v___y_356_, v___y_357_, v___y_358_);
if (lean_obj_tag(v___x_385_) == 0)
{
lean_object* v_a_386_; lean_object* v___x_388_; uint8_t v_isShared_389_; uint8_t v_isSharedCheck_411_; 
v_a_386_ = lean_ctor_get(v___x_385_, 0);
v_isSharedCheck_411_ = !lean_is_exclusive(v___x_385_);
if (v_isSharedCheck_411_ == 0)
{
v___x_388_ = v___x_385_;
v_isShared_389_ = v_isSharedCheck_411_;
goto v_resetjp_387_;
}
else
{
lean_inc(v_a_386_);
lean_dec(v___x_385_);
v___x_388_ = lean_box(0);
v_isShared_389_ = v_isSharedCheck_411_;
goto v_resetjp_387_;
}
v_resetjp_387_:
{
lean_object* v___x_390_; uint8_t v___x_391_; 
v___x_390_ = lean_array_get_size(v_a_386_);
v___x_391_ = lean_nat_dec_eq(v___x_390_, v___x_381_);
if (v___x_391_ == 0)
{
lean_object* v___x_392_; lean_object* v_satExpr_393_; uint8_t v___x_394_; 
lean_del_object(v___x_388_);
v___x_392_ = lean_st_ref_get(v___y_346_);
v_satExpr_393_ = lean_ctor_get(v___x_392_, 0);
lean_inc_ref(v_satExpr_393_);
lean_dec(v___x_392_);
v___x_394_ = lean_nat_dec_lt(v___x_381_, v___x_390_);
if (v___x_394_ == 0)
{
lean_dec(v_a_386_);
v_a_361_ = v_satExpr_393_;
goto v___jp_360_;
}
else
{
size_t v___x_395_; lean_object* v___x_396_; 
v___x_395_ = lean_usize_of_nat(v___x_390_);
v___x_396_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2___redArg(v_a_386_, v___x_384_, v___x_395_, v_satExpr_393_, v___y_353_, v___y_354_, v___y_355_, v___y_356_, v___y_357_, v___y_358_);
lean_dec(v_a_386_);
if (lean_obj_tag(v___x_396_) == 0)
{
lean_object* v_a_397_; 
v_a_397_ = lean_ctor_get(v___x_396_, 0);
lean_inc(v_a_397_);
lean_dec_ref_known(v___x_396_, 1);
v_a_361_ = v_a_397_;
goto v___jp_360_;
}
else
{
lean_object* v_a_398_; lean_object* v___x_400_; uint8_t v_isShared_401_; uint8_t v_isSharedCheck_405_; 
v_a_398_ = lean_ctor_get(v___x_396_, 0);
v_isSharedCheck_405_ = !lean_is_exclusive(v___x_396_);
if (v_isSharedCheck_405_ == 0)
{
v___x_400_ = v___x_396_;
v_isShared_401_ = v_isSharedCheck_405_;
goto v_resetjp_399_;
}
else
{
lean_inc(v_a_398_);
lean_dec(v___x_396_);
v___x_400_ = lean_box(0);
v_isShared_401_ = v_isSharedCheck_405_;
goto v_resetjp_399_;
}
v_resetjp_399_:
{
lean_object* v___x_403_; 
if (v_isShared_401_ == 0)
{
v___x_403_ = v___x_400_;
goto v_reusejp_402_;
}
else
{
lean_object* v_reuseFailAlloc_404_; 
v_reuseFailAlloc_404_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_404_, 0, v_a_398_);
v___x_403_ = v_reuseFailAlloc_404_;
goto v_reusejp_402_;
}
v_reusejp_402_:
{
return v___x_403_;
}
}
}
}
}
else
{
uint8_t v___x_406_; lean_object* v___x_407_; lean_object* v___x_409_; 
lean_dec(v_a_386_);
v___x_406_ = 2;
v___x_407_ = lean_box(v___x_406_);
if (v_isShared_389_ == 0)
{
lean_ctor_set(v___x_388_, 0, v___x_407_);
v___x_409_ = v___x_388_;
goto v_reusejp_408_;
}
else
{
lean_object* v_reuseFailAlloc_410_; 
v_reuseFailAlloc_410_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_410_, 0, v___x_407_);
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
else
{
lean_object* v_a_412_; lean_object* v___x_414_; uint8_t v_isShared_415_; uint8_t v_isSharedCheck_419_; 
v_a_412_ = lean_ctor_get(v___x_385_, 0);
v_isSharedCheck_419_ = !lean_is_exclusive(v___x_385_);
if (v_isSharedCheck_419_ == 0)
{
v___x_414_ = v___x_385_;
v_isShared_415_ = v_isSharedCheck_419_;
goto v_resetjp_413_;
}
else
{
lean_inc(v_a_412_);
lean_dec(v___x_385_);
v___x_414_ = lean_box(0);
v_isShared_415_ = v_isSharedCheck_419_;
goto v_resetjp_413_;
}
v_resetjp_413_:
{
lean_object* v___x_417_; 
if (v_isShared_415_ == 0)
{
v___x_417_ = v___x_414_;
goto v_reusejp_416_;
}
else
{
lean_object* v_reuseFailAlloc_418_; 
v_reuseFailAlloc_418_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_418_, 0, v_a_412_);
v___x_417_ = v_reuseFailAlloc_418_;
goto v_reusejp_416_;
}
v_reusejp_416_:
{
return v___x_417_;
}
}
}
v___jp_360_:
{
lean_object* v___x_362_; lean_object* v_hypQueue_363_; lean_object* v_usedHyps_364_; uint8_t v_didChange_365_; lean_object* v_theoryState_366_; lean_object* v_solverTimeBudgetMs_367_; lean_object* v_roundBudget_368_; lean_object* v___x_370_; uint8_t v_isShared_371_; uint8_t v_isSharedCheck_379_; 
v___x_362_ = lean_st_ref_take(v___y_346_);
v_hypQueue_363_ = lean_ctor_get(v___x_362_, 1);
v_usedHyps_364_ = lean_ctor_get(v___x_362_, 2);
v_didChange_365_ = lean_ctor_get_uint8(v___x_362_, sizeof(void*)*6);
v_theoryState_366_ = lean_ctor_get(v___x_362_, 3);
v_solverTimeBudgetMs_367_ = lean_ctor_get(v___x_362_, 4);
v_roundBudget_368_ = lean_ctor_get(v___x_362_, 5);
v_isSharedCheck_379_ = !lean_is_exclusive(v___x_362_);
if (v_isSharedCheck_379_ == 0)
{
lean_object* v_unused_380_; 
v_unused_380_ = lean_ctor_get(v___x_362_, 0);
lean_dec(v_unused_380_);
v___x_370_ = v___x_362_;
v_isShared_371_ = v_isSharedCheck_379_;
goto v_resetjp_369_;
}
else
{
lean_inc(v_roundBudget_368_);
lean_inc(v_solverTimeBudgetMs_367_);
lean_inc(v_theoryState_366_);
lean_inc(v_usedHyps_364_);
lean_inc(v_hypQueue_363_);
lean_dec(v___x_362_);
v___x_370_ = lean_box(0);
v_isShared_371_ = v_isSharedCheck_379_;
goto v_resetjp_369_;
}
v_resetjp_369_:
{
lean_object* v___x_373_; 
if (v_isShared_371_ == 0)
{
lean_ctor_set(v___x_370_, 0, v_a_361_);
v___x_373_ = v___x_370_;
goto v_reusejp_372_;
}
else
{
lean_object* v_reuseFailAlloc_378_; 
v_reuseFailAlloc_378_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_378_, 0, v_a_361_);
lean_ctor_set(v_reuseFailAlloc_378_, 1, v_hypQueue_363_);
lean_ctor_set(v_reuseFailAlloc_378_, 2, v_usedHyps_364_);
lean_ctor_set(v_reuseFailAlloc_378_, 3, v_theoryState_366_);
lean_ctor_set(v_reuseFailAlloc_378_, 4, v_solverTimeBudgetMs_367_);
lean_ctor_set(v_reuseFailAlloc_378_, 5, v_roundBudget_368_);
lean_ctor_set_uint8(v_reuseFailAlloc_378_, sizeof(void*)*6, v_didChange_365_);
v___x_373_ = v_reuseFailAlloc_378_;
goto v_reusejp_372_;
}
v_reusejp_372_:
{
lean_object* v___x_374_; uint8_t v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; 
v___x_374_ = lean_st_ref_put(v___y_346_, v___x_373_);
v___x_375_ = 1;
v___x_376_ = lean_box(v___x_375_);
v___x_377_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_377_, 0, v___x_376_);
return v___x_377_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0___boxed(lean_object** _args){
lean_object* v_____r_420_ = _args[0];
lean_object* v_hypQueue_421_ = _args[1];
lean_object* v___y_422_ = _args[2];
lean_object* v___y_423_ = _args[3];
lean_object* v___y_424_ = _args[4];
lean_object* v___y_425_ = _args[5];
lean_object* v___y_426_ = _args[6];
lean_object* v___y_427_ = _args[7];
lean_object* v___y_428_ = _args[8];
lean_object* v___y_429_ = _args[9];
lean_object* v___y_430_ = _args[10];
lean_object* v___y_431_ = _args[11];
lean_object* v___y_432_ = _args[12];
lean_object* v___y_433_ = _args[13];
lean_object* v___y_434_ = _args[14];
lean_object* v___y_435_ = _args[15];
lean_object* v___y_436_ = _args[16];
_start:
{
lean_object* v_res_437_; 
v_res_437_ = l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0(v_____r_420_, v_hypQueue_421_, v___y_422_, v___y_423_, v___y_424_, v___y_425_, v___y_426_, v___y_427_, v___y_428_, v___y_429_, v___y_430_, v___y_431_, v___y_432_, v___y_433_, v___y_434_, v___y_435_);
lean_dec(v___y_435_);
lean_dec_ref(v___y_434_);
lean_dec(v___y_433_);
lean_dec_ref(v___y_432_);
lean_dec(v___y_431_);
lean_dec_ref(v___y_430_);
lean_dec(v___y_429_);
lean_dec_ref(v___y_428_);
lean_dec(v___y_427_);
lean_dec(v___y_426_);
lean_dec_ref(v___y_425_);
lean_dec(v___y_424_);
lean_dec(v___y_423_);
lean_dec_ref(v___y_422_);
lean_dec_ref(v_hypQueue_421_);
return v_res_437_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2___closed__1(void){
_start:
{
lean_object* v___x_439_; lean_object* v___x_440_; 
v___x_439_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2___closed__0));
v___x_440_ = l_Lean_stringToMessageData(v___x_439_);
return v___x_440_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2(lean_object* v_x_441_, lean_object* v___y_442_, lean_object* v___y_443_, lean_object* v___y_444_, lean_object* v___y_445_, lean_object* v___y_446_, lean_object* v___y_447_, lean_object* v___y_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_, lean_object* v___y_455_){
_start:
{
lean_object* v___x_457_; lean_object* v___x_458_; 
v___x_457_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2___closed__1, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2___closed__1);
v___x_458_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_458_, 0, v___x_457_);
return v___x_458_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2___boxed(lean_object* v_x_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_, lean_object* v___y_468_, lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_){
_start:
{
lean_object* v_res_475_; 
v_res_475_ = l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__2(v_x_459_, v___y_460_, v___y_461_, v___y_462_, v___y_463_, v___y_464_, v___y_465_, v___y_466_, v___y_467_, v___y_468_, v___y_469_, v___y_470_, v___y_471_, v___y_472_, v___y_473_);
lean_dec(v___y_473_);
lean_dec_ref(v___y_472_);
lean_dec(v___y_471_);
lean_dec_ref(v___y_470_);
lean_dec(v___y_469_);
lean_dec_ref(v___y_468_);
lean_dec(v___y_467_);
lean_dec_ref(v___y_466_);
lean_dec(v___y_465_);
lean_dec(v___y_464_);
lean_dec_ref(v___y_463_);
lean_dec(v___y_462_);
lean_dec(v___y_461_);
lean_dec_ref(v___y_460_);
lean_dec_ref(v_x_459_);
return v_res_475_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__4(size_t v_sz_476_, size_t v_i_477_, lean_object* v_bs_478_){
_start:
{
uint8_t v___x_479_; 
v___x_479_ = lean_usize_dec_lt(v_i_477_, v_sz_476_);
if (v___x_479_ == 0)
{
return v_bs_478_;
}
else
{
lean_object* v_v_480_; lean_object* v_hyp_481_; lean_object* v___x_482_; lean_object* v_bs_x27_483_; size_t v___x_484_; size_t v___x_485_; lean_object* v___x_486_; 
v_v_480_ = lean_array_uget_borrowed(v_bs_478_, v_i_477_);
v_hyp_481_ = lean_ctor_get(v_v_480_, 0);
lean_inc_ref(v_hyp_481_);
v___x_482_ = lean_unsigned_to_nat(0u);
v_bs_x27_483_ = lean_array_uset(v_bs_478_, v_i_477_, v___x_482_);
v___x_484_ = ((size_t)1ULL);
v___x_485_ = lean_usize_add(v_i_477_, v___x_484_);
v___x_486_ = lean_array_uset(v_bs_x27_483_, v_i_477_, v_hyp_481_);
v_i_477_ = v___x_485_;
v_bs_478_ = v___x_486_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__4___boxed(lean_object* v_sz_488_, lean_object* v_i_489_, lean_object* v_bs_490_){
_start:
{
size_t v_sz_boxed_491_; size_t v_i_boxed_492_; lean_object* v_res_493_; 
v_sz_boxed_491_ = lean_unbox_usize(v_sz_488_);
lean_dec(v_sz_488_);
v_i_boxed_492_ = lean_unbox_usize(v_i_489_);
lean_dec(v_i_489_);
v_res_493_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__4(v_sz_boxed_491_, v_i_boxed_492_, v_bs_490_);
return v_res_493_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__3(lean_object* v_as_494_, size_t v_sz_495_, size_t v_i_496_, lean_object* v_b_497_){
_start:
{
lean_object* v_a_499_; uint8_t v___x_503_; 
v___x_503_ = lean_usize_dec_lt(v_i_496_, v_sz_495_);
if (v___x_503_ == 0)
{
return v_b_497_;
}
else
{
lean_object* v_fst_504_; lean_object* v_snd_505_; lean_object* v___x_507_; uint8_t v_isShared_508_; uint8_t v_isSharedCheck_519_; 
v_fst_504_ = lean_ctor_get(v_b_497_, 0);
v_snd_505_ = lean_ctor_get(v_b_497_, 1);
v_isSharedCheck_519_ = !lean_is_exclusive(v_b_497_);
if (v_isSharedCheck_519_ == 0)
{
v___x_507_ = v_b_497_;
v_isShared_508_ = v_isSharedCheck_519_;
goto v_resetjp_506_;
}
else
{
lean_inc(v_snd_505_);
lean_inc(v_fst_504_);
lean_dec(v_b_497_);
v___x_507_ = lean_box(0);
v_isShared_508_ = v_isSharedCheck_519_;
goto v_resetjp_506_;
}
v_resetjp_506_:
{
lean_object* v_a_509_; uint8_t v_isNormalized_510_; 
v_a_509_ = lean_array_uget_borrowed(v_as_494_, v_i_496_);
v_isNormalized_510_ = lean_ctor_get_uint8(v_a_509_, sizeof(void*)*3);
if (v_isNormalized_510_ == 0)
{
lean_object* v___x_511_; lean_object* v___x_513_; 
lean_inc(v_a_509_);
v___x_511_ = lean_array_push(v_snd_505_, v_a_509_);
if (v_isShared_508_ == 0)
{
lean_ctor_set(v___x_507_, 1, v___x_511_);
v___x_513_ = v___x_507_;
goto v_reusejp_512_;
}
else
{
lean_object* v_reuseFailAlloc_514_; 
v_reuseFailAlloc_514_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_514_, 0, v_fst_504_);
lean_ctor_set(v_reuseFailAlloc_514_, 1, v___x_511_);
v___x_513_ = v_reuseFailAlloc_514_;
goto v_reusejp_512_;
}
v_reusejp_512_:
{
v_a_499_ = v___x_513_;
goto v___jp_498_;
}
}
else
{
lean_object* v___x_515_; lean_object* v___x_517_; 
lean_inc(v_a_509_);
v___x_515_ = lean_array_push(v_fst_504_, v_a_509_);
if (v_isShared_508_ == 0)
{
lean_ctor_set(v___x_507_, 0, v___x_515_);
v___x_517_ = v___x_507_;
goto v_reusejp_516_;
}
else
{
lean_object* v_reuseFailAlloc_518_; 
v_reuseFailAlloc_518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_518_, 0, v___x_515_);
lean_ctor_set(v_reuseFailAlloc_518_, 1, v_snd_505_);
v___x_517_ = v_reuseFailAlloc_518_;
goto v_reusejp_516_;
}
v_reusejp_516_:
{
v_a_499_ = v___x_517_;
goto v___jp_498_;
}
}
}
}
v___jp_498_:
{
size_t v___x_500_; size_t v___x_501_; 
v___x_500_ = ((size_t)1ULL);
v___x_501_ = lean_usize_add(v_i_496_, v___x_500_);
v_i_496_ = v___x_501_;
v_b_497_ = v_a_499_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__3___boxed(lean_object* v_as_520_, lean_object* v_sz_521_, lean_object* v_i_522_, lean_object* v_b_523_){
_start:
{
size_t v_sz_boxed_524_; size_t v_i_boxed_525_; lean_object* v_res_526_; 
v_sz_boxed_524_ = lean_unbox_usize(v_sz_521_);
lean_dec(v_sz_521_);
v_i_boxed_525_ = lean_unbox_usize(v_i_522_);
lean_dec(v_i_522_);
v_res_526_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__3(v_as_520_, v_sz_boxed_524_, v_i_boxed_525_, v_b_523_);
lean_dec_ref(v_as_520_);
return v_res_526_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__11(lean_object* v_opts_527_, lean_object* v_opt_528_){
_start:
{
lean_object* v_name_529_; lean_object* v_defValue_530_; lean_object* v_map_531_; lean_object* v___x_532_; 
v_name_529_ = lean_ctor_get(v_opt_528_, 0);
v_defValue_530_ = lean_ctor_get(v_opt_528_, 1);
v_map_531_ = lean_ctor_get(v_opts_527_, 0);
v___x_532_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_531_, v_name_529_);
if (lean_obj_tag(v___x_532_) == 0)
{
lean_inc(v_defValue_530_);
return v_defValue_530_;
}
else
{
lean_object* v_val_533_; 
v_val_533_ = lean_ctor_get(v___x_532_, 0);
lean_inc(v_val_533_);
lean_dec_ref_known(v___x_532_, 1);
if (lean_obj_tag(v_val_533_) == 3)
{
lean_object* v_v_534_; 
v_v_534_ = lean_ctor_get(v_val_533_, 0);
lean_inc(v_v_534_);
lean_dec_ref_known(v_val_533_, 1);
return v_v_534_;
}
else
{
lean_dec(v_val_533_);
lean_inc(v_defValue_530_);
return v_defValue_530_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__11___boxed(lean_object* v_opts_535_, lean_object* v_opt_536_){
_start:
{
lean_object* v_res_537_; 
v_res_537_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__11(v_opts_535_, v_opt_536_);
lean_dec_ref(v_opt_536_);
lean_dec_ref(v_opts_535_);
return v_res_537_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8_spec__9(size_t v_sz_538_, size_t v_i_539_, lean_object* v_bs_540_){
_start:
{
uint8_t v___x_541_; 
v___x_541_ = lean_usize_dec_lt(v_i_539_, v_sz_538_);
if (v___x_541_ == 0)
{
return v_bs_540_;
}
else
{
lean_object* v_v_542_; lean_object* v_msg_543_; lean_object* v___x_544_; lean_object* v_bs_x27_545_; size_t v___x_546_; size_t v___x_547_; lean_object* v___x_548_; 
v_v_542_ = lean_array_uget_borrowed(v_bs_540_, v_i_539_);
v_msg_543_ = lean_ctor_get(v_v_542_, 1);
lean_inc_ref(v_msg_543_);
v___x_544_ = lean_unsigned_to_nat(0u);
v_bs_x27_545_ = lean_array_uset(v_bs_540_, v_i_539_, v___x_544_);
v___x_546_ = ((size_t)1ULL);
v___x_547_ = lean_usize_add(v_i_539_, v___x_546_);
v___x_548_ = lean_array_uset(v_bs_x27_545_, v_i_539_, v_msg_543_);
v_i_539_ = v___x_547_;
v_bs_540_ = v___x_548_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8_spec__9___boxed(lean_object* v_sz_550_, lean_object* v_i_551_, lean_object* v_bs_552_){
_start:
{
size_t v_sz_boxed_553_; size_t v_i_boxed_554_; lean_object* v_res_555_; 
v_sz_boxed_553_ = lean_unbox_usize(v_sz_550_);
lean_dec(v_sz_550_);
v_i_boxed_554_ = lean_unbox_usize(v_i_551_);
lean_dec(v_i_551_);
v_res_555_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8_spec__9(v_sz_boxed_553_, v_i_boxed_554_, v_bs_552_);
return v_res_555_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8___redArg(lean_object* v_oldTraces_556_, lean_object* v_data_557_, lean_object* v_ref_558_, lean_object* v_msg_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_, lean_object* v___y_563_){
_start:
{
lean_object* v_toCold_565_; lean_object* v_currRecDepth_566_; lean_object* v_ref_567_; uint16_t v_optionFlags_568_; uint8_t v_suppressElabErrors_569_; uint8_t v_checkDeprecated_570_; uint8_t v_isRecordingDeps_571_; lean_object* v_ref_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v_traceState_575_; lean_object* v_traces_576_; lean_object* v___x_577_; size_t v_sz_578_; size_t v___x_579_; lean_object* v___x_580_; lean_object* v_msg_581_; lean_object* v___x_582_; lean_object* v_a_583_; lean_object* v___x_585_; uint8_t v_isShared_586_; uint8_t v_isSharedCheck_621_; 
v_toCold_565_ = lean_ctor_get(v___y_562_, 0);
v_currRecDepth_566_ = lean_ctor_get(v___y_562_, 1);
v_ref_567_ = lean_ctor_get(v___y_562_, 2);
v_optionFlags_568_ = lean_ctor_get_uint16(v___y_562_, sizeof(void*)*3);
v_suppressElabErrors_569_ = lean_ctor_get_uint8(v___y_562_, sizeof(void*)*3 + 2);
v_checkDeprecated_570_ = lean_ctor_get_uint8(v___y_562_, sizeof(void*)*3 + 3);
v_isRecordingDeps_571_ = lean_ctor_get_uint8(v___y_562_, sizeof(void*)*3 + 4);
v_ref_572_ = l_Lean_replaceRef(v_ref_558_, v_ref_567_);
lean_inc(v_currRecDepth_566_);
lean_inc_ref(v_toCold_565_);
v___x_573_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_573_, 0, v_toCold_565_);
lean_ctor_set(v___x_573_, 1, v_currRecDepth_566_);
lean_ctor_set(v___x_573_, 2, v_ref_572_);
lean_ctor_set_uint16(v___x_573_, sizeof(void*)*3, v_optionFlags_568_);
lean_ctor_set_uint8(v___x_573_, sizeof(void*)*3 + 2, v_suppressElabErrors_569_);
lean_ctor_set_uint8(v___x_573_, sizeof(void*)*3 + 3, v_checkDeprecated_570_);
lean_ctor_set_uint8(v___x_573_, sizeof(void*)*3 + 4, v_isRecordingDeps_571_);
v___x_574_ = lean_st_ref_get(v___y_563_);
v_traceState_575_ = lean_ctor_get(v___x_574_, 4);
lean_inc_ref(v_traceState_575_);
lean_dec(v___x_574_);
v_traces_576_ = lean_ctor_get(v_traceState_575_, 0);
lean_inc_ref(v_traces_576_);
lean_dec_ref(v_traceState_575_);
v___x_577_ = l_Lean_PersistentArray_toArray___redArg(v_traces_576_);
lean_dec_ref(v_traces_576_);
v_sz_578_ = lean_array_size(v___x_577_);
v___x_579_ = ((size_t)0ULL);
v___x_580_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8_spec__9(v_sz_578_, v___x_579_, v___x_577_);
v_msg_581_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v_msg_581_, 0, v_data_557_);
lean_ctor_set(v_msg_581_, 1, v_msg_559_);
lean_ctor_set(v_msg_581_, 2, v___x_580_);
v___x_582_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0_spec__0(v_msg_581_, v___y_560_, v___y_561_, v___x_573_, v___y_563_);
lean_dec_ref_known(v___x_573_, 3);
v_a_583_ = lean_ctor_get(v___x_582_, 0);
v_isSharedCheck_621_ = !lean_is_exclusive(v___x_582_);
if (v_isSharedCheck_621_ == 0)
{
v___x_585_ = v___x_582_;
v_isShared_586_ = v_isSharedCheck_621_;
goto v_resetjp_584_;
}
else
{
lean_inc(v_a_583_);
lean_dec(v___x_582_);
v___x_585_ = lean_box(0);
v_isShared_586_ = v_isSharedCheck_621_;
goto v_resetjp_584_;
}
v_resetjp_584_:
{
lean_object* v___x_587_; lean_object* v_traceState_588_; lean_object* v_env_589_; lean_object* v_nextMacroScope_590_; lean_object* v_ngen_591_; lean_object* v_auxDeclNGen_592_; lean_object* v_cache_593_; lean_object* v_recordedDeps_594_; lean_object* v_messages_595_; lean_object* v_infoState_596_; lean_object* v_snapshotTasks_597_; lean_object* v___x_599_; uint8_t v_isShared_600_; uint8_t v_isSharedCheck_620_; 
v___x_587_ = lean_st_ref_take(v___y_563_);
v_traceState_588_ = lean_ctor_get(v___x_587_, 4);
v_env_589_ = lean_ctor_get(v___x_587_, 0);
v_nextMacroScope_590_ = lean_ctor_get(v___x_587_, 1);
v_ngen_591_ = lean_ctor_get(v___x_587_, 2);
v_auxDeclNGen_592_ = lean_ctor_get(v___x_587_, 3);
v_cache_593_ = lean_ctor_get(v___x_587_, 5);
v_recordedDeps_594_ = lean_ctor_get(v___x_587_, 6);
v_messages_595_ = lean_ctor_get(v___x_587_, 7);
v_infoState_596_ = lean_ctor_get(v___x_587_, 8);
v_snapshotTasks_597_ = lean_ctor_get(v___x_587_, 9);
v_isSharedCheck_620_ = !lean_is_exclusive(v___x_587_);
if (v_isSharedCheck_620_ == 0)
{
v___x_599_ = v___x_587_;
v_isShared_600_ = v_isSharedCheck_620_;
goto v_resetjp_598_;
}
else
{
lean_inc(v_snapshotTasks_597_);
lean_inc(v_infoState_596_);
lean_inc(v_messages_595_);
lean_inc(v_recordedDeps_594_);
lean_inc(v_cache_593_);
lean_inc(v_traceState_588_);
lean_inc(v_auxDeclNGen_592_);
lean_inc(v_ngen_591_);
lean_inc(v_nextMacroScope_590_);
lean_inc(v_env_589_);
lean_dec(v___x_587_);
v___x_599_ = lean_box(0);
v_isShared_600_ = v_isSharedCheck_620_;
goto v_resetjp_598_;
}
v_resetjp_598_:
{
uint64_t v_tid_601_; lean_object* v___x_603_; uint8_t v_isShared_604_; uint8_t v_isSharedCheck_618_; 
v_tid_601_ = lean_ctor_get_uint64(v_traceState_588_, sizeof(void*)*1);
v_isSharedCheck_618_ = !lean_is_exclusive(v_traceState_588_);
if (v_isSharedCheck_618_ == 0)
{
lean_object* v_unused_619_; 
v_unused_619_ = lean_ctor_get(v_traceState_588_, 0);
lean_dec(v_unused_619_);
v___x_603_ = v_traceState_588_;
v_isShared_604_ = v_isSharedCheck_618_;
goto v_resetjp_602_;
}
else
{
lean_dec(v_traceState_588_);
v___x_603_ = lean_box(0);
v_isShared_604_ = v_isSharedCheck_618_;
goto v_resetjp_602_;
}
v_resetjp_602_:
{
lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_609_; 
v___x_605_ = lean_box(0);
v___x_606_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_606_, 0, v_ref_558_);
lean_ctor_set(v___x_606_, 1, v_a_583_);
v___x_607_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_556_, v___x_606_);
if (v_isShared_604_ == 0)
{
lean_ctor_set(v___x_603_, 0, v___x_607_);
v___x_609_ = v___x_603_;
goto v_reusejp_608_;
}
else
{
lean_object* v_reuseFailAlloc_617_; 
v_reuseFailAlloc_617_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_617_, 0, v___x_607_);
lean_ctor_set_uint64(v_reuseFailAlloc_617_, sizeof(void*)*1, v_tid_601_);
v___x_609_ = v_reuseFailAlloc_617_;
goto v_reusejp_608_;
}
v_reusejp_608_:
{
lean_object* v___x_611_; 
if (v_isShared_600_ == 0)
{
lean_ctor_set(v___x_599_, 4, v___x_609_);
v___x_611_ = v___x_599_;
goto v_reusejp_610_;
}
else
{
lean_object* v_reuseFailAlloc_616_; 
v_reuseFailAlloc_616_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_616_, 0, v_env_589_);
lean_ctor_set(v_reuseFailAlloc_616_, 1, v_nextMacroScope_590_);
lean_ctor_set(v_reuseFailAlloc_616_, 2, v_ngen_591_);
lean_ctor_set(v_reuseFailAlloc_616_, 3, v_auxDeclNGen_592_);
lean_ctor_set(v_reuseFailAlloc_616_, 4, v___x_609_);
lean_ctor_set(v_reuseFailAlloc_616_, 5, v_cache_593_);
lean_ctor_set(v_reuseFailAlloc_616_, 6, v_recordedDeps_594_);
lean_ctor_set(v_reuseFailAlloc_616_, 7, v_messages_595_);
lean_ctor_set(v_reuseFailAlloc_616_, 8, v_infoState_596_);
lean_ctor_set(v_reuseFailAlloc_616_, 9, v_snapshotTasks_597_);
v___x_611_ = v_reuseFailAlloc_616_;
goto v_reusejp_610_;
}
v_reusejp_610_:
{
lean_object* v___x_612_; lean_object* v___x_614_; 
v___x_612_ = lean_st_ref_put(v___y_563_, v___x_611_);
if (v_isShared_586_ == 0)
{
lean_ctor_set(v___x_585_, 0, v___x_605_);
v___x_614_ = v___x_585_;
goto v_reusejp_613_;
}
else
{
lean_object* v_reuseFailAlloc_615_; 
v_reuseFailAlloc_615_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_615_, 0, v___x_605_);
v___x_614_ = v_reuseFailAlloc_615_;
goto v_reusejp_613_;
}
v_reusejp_613_:
{
return v___x_614_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8___redArg___boxed(lean_object* v_oldTraces_622_, lean_object* v_data_623_, lean_object* v_ref_624_, lean_object* v_msg_625_, lean_object* v___y_626_, lean_object* v___y_627_, lean_object* v___y_628_, lean_object* v___y_629_, lean_object* v___y_630_){
_start:
{
lean_object* v_res_631_; 
v_res_631_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8___redArg(v_oldTraces_622_, v_data_623_, v_ref_624_, v_msg_625_, v___y_626_, v___y_627_, v___y_628_, v___y_629_);
lean_dec(v___y_629_);
lean_dec_ref(v___y_628_);
lean_dec(v___y_627_);
lean_dec_ref(v___y_626_);
return v_res_631_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__10(lean_object* v_e_632_){
_start:
{
if (lean_obj_tag(v_e_632_) == 0)
{
uint8_t v___x_633_; 
v___x_633_ = 2;
return v___x_633_;
}
else
{
uint8_t v___x_634_; 
v___x_634_ = 0;
return v___x_634_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__10___boxed(lean_object* v_e_635_){
_start:
{
uint8_t v_res_636_; lean_object* v_r_637_; 
v_res_636_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__10(v_e_635_);
lean_dec_ref(v_e_635_);
v_r_637_ = lean_box(v_res_636_);
return v_r_637_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9___redArg(lean_object* v_x_638_){
_start:
{
if (lean_obj_tag(v_x_638_) == 0)
{
lean_object* v_a_640_; lean_object* v___x_642_; uint8_t v_isShared_643_; uint8_t v_isSharedCheck_647_; 
v_a_640_ = lean_ctor_get(v_x_638_, 0);
v_isSharedCheck_647_ = !lean_is_exclusive(v_x_638_);
if (v_isSharedCheck_647_ == 0)
{
v___x_642_ = v_x_638_;
v_isShared_643_ = v_isSharedCheck_647_;
goto v_resetjp_641_;
}
else
{
lean_inc(v_a_640_);
lean_dec(v_x_638_);
v___x_642_ = lean_box(0);
v_isShared_643_ = v_isSharedCheck_647_;
goto v_resetjp_641_;
}
v_resetjp_641_:
{
lean_object* v___x_645_; 
if (v_isShared_643_ == 0)
{
lean_ctor_set_tag(v___x_642_, 1);
v___x_645_ = v___x_642_;
goto v_reusejp_644_;
}
else
{
lean_object* v_reuseFailAlloc_646_; 
v_reuseFailAlloc_646_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_646_, 0, v_a_640_);
v___x_645_ = v_reuseFailAlloc_646_;
goto v_reusejp_644_;
}
v_reusejp_644_:
{
return v___x_645_;
}
}
}
else
{
lean_object* v_a_648_; lean_object* v___x_650_; uint8_t v_isShared_651_; uint8_t v_isSharedCheck_655_; 
v_a_648_ = lean_ctor_get(v_x_638_, 0);
v_isSharedCheck_655_ = !lean_is_exclusive(v_x_638_);
if (v_isSharedCheck_655_ == 0)
{
v___x_650_ = v_x_638_;
v_isShared_651_ = v_isSharedCheck_655_;
goto v_resetjp_649_;
}
else
{
lean_inc(v_a_648_);
lean_dec(v_x_638_);
v___x_650_ = lean_box(0);
v_isShared_651_ = v_isSharedCheck_655_;
goto v_resetjp_649_;
}
v_resetjp_649_:
{
lean_object* v___x_653_; 
if (v_isShared_651_ == 0)
{
lean_ctor_set_tag(v___x_650_, 0);
v___x_653_ = v___x_650_;
goto v_reusejp_652_;
}
else
{
lean_object* v_reuseFailAlloc_654_; 
v_reuseFailAlloc_654_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_654_, 0, v_a_648_);
v___x_653_ = v_reuseFailAlloc_654_;
goto v_reusejp_652_;
}
v_reusejp_652_:
{
return v___x_653_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9___redArg___boxed(lean_object* v_x_656_, lean_object* v___y_657_){
_start:
{
lean_object* v_res_658_; 
v_res_658_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9___redArg(v_x_656_);
return v_res_658_;
}
}
static double _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__0(void){
_start:
{
lean_object* v___x_659_; double v___x_660_; 
v___x_659_ = lean_unsigned_to_nat(0u);
v___x_660_ = lean_float_of_nat(v___x_659_);
return v___x_660_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__2(void){
_start:
{
lean_object* v___x_662_; lean_object* v___x_663_; 
v___x_662_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__1));
v___x_663_ = l_Lean_stringToMessageData(v___x_662_);
return v___x_663_;
}
}
static double _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__3(void){
_start:
{
lean_object* v___x_664_; double v___x_665_; 
v___x_664_ = lean_unsigned_to_nat(1000u);
v___x_665_ = lean_float_of_nat(v___x_664_);
return v___x_665_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7(lean_object* v_cls_666_, uint8_t v_collapsed_667_, lean_object* v_tag_668_, lean_object* v_opts_669_, uint8_t v_clsEnabled_670_, lean_object* v_oldTraces_671_, lean_object* v_msg_672_, lean_object* v_resStartStop_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_, lean_object* v___y_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_, lean_object* v___y_687_){
_start:
{
lean_object* v_fst_689_; lean_object* v_snd_690_; lean_object* v___y_692_; lean_object* v___y_693_; lean_object* v_data_694_; lean_object* v_fst_705_; lean_object* v_snd_706_; lean_object* v___x_707_; uint8_t v___x_708_; lean_object* v___y_710_; lean_object* v_a_711_; uint8_t v___y_726_; double v___y_758_; 
v_fst_689_ = lean_ctor_get(v_resStartStop_673_, 0);
lean_inc(v_fst_689_);
v_snd_690_ = lean_ctor_get(v_resStartStop_673_, 1);
lean_inc(v_snd_690_);
lean_dec_ref(v_resStartStop_673_);
v_fst_705_ = lean_ctor_get(v_snd_690_, 0);
lean_inc(v_fst_705_);
v_snd_706_ = lean_ctor_get(v_snd_690_, 1);
lean_inc(v_snd_706_);
lean_dec(v_snd_690_);
v___x_707_ = l_Lean_trace_profiler;
v___x_708_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__6(v_opts_669_, v___x_707_);
if (v___x_708_ == 0)
{
v___y_726_ = v___x_708_;
goto v___jp_725_;
}
else
{
lean_object* v___x_763_; uint8_t v___x_764_; 
v___x_763_ = l_Lean_trace_profiler_useHeartbeats;
v___x_764_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__6(v_opts_669_, v___x_763_);
if (v___x_764_ == 0)
{
lean_object* v___x_765_; lean_object* v___x_766_; double v___x_767_; double v___x_768_; double v___x_769_; 
v___x_765_ = l_Lean_trace_profiler_threshold;
v___x_766_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__11(v_opts_669_, v___x_765_);
v___x_767_ = lean_float_of_nat(v___x_766_);
lean_dec(v___x_766_);
v___x_768_ = lean_float_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__3, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__3_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__3);
v___x_769_ = lean_float_div(v___x_767_, v___x_768_);
v___y_758_ = v___x_769_;
goto v___jp_757_;
}
else
{
lean_object* v___x_770_; lean_object* v___x_771_; double v___x_772_; 
v___x_770_ = l_Lean_trace_profiler_threshold;
v___x_771_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__11(v_opts_669_, v___x_770_);
v___x_772_ = lean_float_of_nat(v___x_771_);
lean_dec(v___x_771_);
v___y_758_ = v___x_772_;
goto v___jp_757_;
}
}
v___jp_691_:
{
lean_object* v___x_695_; 
lean_inc(v___y_692_);
v___x_695_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8___redArg(v_oldTraces_671_, v_data_694_, v___y_692_, v___y_693_, v___y_684_, v___y_685_, v___y_686_, v___y_687_);
if (lean_obj_tag(v___x_695_) == 0)
{
lean_object* v___x_696_; 
lean_dec_ref_known(v___x_695_, 1);
v___x_696_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9___redArg(v_fst_689_);
return v___x_696_;
}
else
{
lean_object* v_a_697_; lean_object* v___x_699_; uint8_t v_isShared_700_; uint8_t v_isSharedCheck_704_; 
lean_dec(v_fst_689_);
v_a_697_ = lean_ctor_get(v___x_695_, 0);
v_isSharedCheck_704_ = !lean_is_exclusive(v___x_695_);
if (v_isSharedCheck_704_ == 0)
{
v___x_699_ = v___x_695_;
v_isShared_700_ = v_isSharedCheck_704_;
goto v_resetjp_698_;
}
else
{
lean_inc(v_a_697_);
lean_dec(v___x_695_);
v___x_699_ = lean_box(0);
v_isShared_700_ = v_isSharedCheck_704_;
goto v_resetjp_698_;
}
v_resetjp_698_:
{
lean_object* v___x_702_; 
if (v_isShared_700_ == 0)
{
v___x_702_ = v___x_699_;
goto v_reusejp_701_;
}
else
{
lean_object* v_reuseFailAlloc_703_; 
v_reuseFailAlloc_703_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_703_, 0, v_a_697_);
v___x_702_ = v_reuseFailAlloc_703_;
goto v_reusejp_701_;
}
v_reusejp_701_:
{
return v___x_702_;
}
}
}
}
v___jp_709_:
{
uint8_t v_result_712_; lean_object* v___x_713_; lean_object* v___x_714_; double v___x_715_; lean_object* v_data_716_; 
v_result_712_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__10(v_fst_689_);
v___x_713_ = lean_box(v_result_712_);
v___x_714_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_714_, 0, v___x_713_);
v___x_715_ = lean_float_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__0, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__0);
lean_inc_ref(v_tag_668_);
lean_inc_ref(v___x_714_);
lean_inc(v_cls_666_);
v_data_716_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_716_, 0, v_cls_666_);
lean_ctor_set(v_data_716_, 1, v___x_714_);
lean_ctor_set(v_data_716_, 2, v_tag_668_);
lean_ctor_set_float(v_data_716_, sizeof(void*)*3, v___x_715_);
lean_ctor_set_float(v_data_716_, sizeof(void*)*3 + 8, v___x_715_);
lean_ctor_set_uint8(v_data_716_, sizeof(void*)*3 + 16, v_collapsed_667_);
if (v___x_708_ == 0)
{
lean_dec_ref_known(v___x_714_, 1);
lean_dec(v_snd_706_);
lean_dec(v_fst_705_);
lean_dec_ref(v_tag_668_);
lean_dec(v_cls_666_);
v___y_692_ = v___y_710_;
v___y_693_ = v_a_711_;
v_data_694_ = v_data_716_;
goto v___jp_691_;
}
else
{
lean_object* v_data_717_; double v___x_718_; double v___x_719_; 
lean_dec_ref_known(v_data_716_, 3);
v_data_717_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_717_, 0, v_cls_666_);
lean_ctor_set(v_data_717_, 1, v___x_714_);
lean_ctor_set(v_data_717_, 2, v_tag_668_);
v___x_718_ = lean_unbox_float(v_fst_705_);
lean_dec(v_fst_705_);
lean_ctor_set_float(v_data_717_, sizeof(void*)*3, v___x_718_);
v___x_719_ = lean_unbox_float(v_snd_706_);
lean_dec(v_snd_706_);
lean_ctor_set_float(v_data_717_, sizeof(void*)*3 + 8, v___x_719_);
lean_ctor_set_uint8(v_data_717_, sizeof(void*)*3 + 16, v_collapsed_667_);
v___y_692_ = v___y_710_;
v___y_693_ = v_a_711_;
v_data_694_ = v_data_717_;
goto v___jp_691_;
}
}
v___jp_720_:
{
lean_object* v_ref_721_; lean_object* v___x_722_; 
v_ref_721_ = lean_ctor_get(v___y_686_, 2);
lean_inc(v___y_687_);
lean_inc_ref(v___y_686_);
lean_inc(v___y_685_);
lean_inc_ref(v___y_684_);
lean_inc(v___y_683_);
lean_inc_ref(v___y_682_);
lean_inc(v___y_681_);
lean_inc_ref(v___y_680_);
lean_inc(v___y_679_);
lean_inc(v___y_678_);
lean_inc_ref(v___y_677_);
lean_inc(v___y_676_);
lean_inc(v___y_675_);
lean_inc_ref(v___y_674_);
lean_inc(v_fst_689_);
v___x_722_ = lean_apply_16(v_msg_672_, v_fst_689_, v___y_674_, v___y_675_, v___y_676_, v___y_677_, v___y_678_, v___y_679_, v___y_680_, v___y_681_, v___y_682_, v___y_683_, v___y_684_, v___y_685_, v___y_686_, v___y_687_, lean_box(0));
if (lean_obj_tag(v___x_722_) == 0)
{
lean_object* v_a_723_; 
v_a_723_ = lean_ctor_get(v___x_722_, 0);
lean_inc(v_a_723_);
lean_dec_ref_known(v___x_722_, 1);
v___y_710_ = v_ref_721_;
v_a_711_ = v_a_723_;
goto v___jp_709_;
}
else
{
lean_object* v___x_724_; 
lean_dec_ref_known(v___x_722_, 1);
v___x_724_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__2, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__2_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__2);
v___y_710_ = v_ref_721_;
v_a_711_ = v___x_724_;
goto v___jp_709_;
}
}
v___jp_725_:
{
if (v_clsEnabled_670_ == 0)
{
if (v___y_726_ == 0)
{
lean_object* v___x_727_; lean_object* v_traceState_728_; lean_object* v_env_729_; lean_object* v_nextMacroScope_730_; lean_object* v_ngen_731_; lean_object* v_auxDeclNGen_732_; lean_object* v_cache_733_; lean_object* v_recordedDeps_734_; lean_object* v_messages_735_; lean_object* v_infoState_736_; lean_object* v_snapshotTasks_737_; lean_object* v___x_739_; uint8_t v_isShared_740_; uint8_t v_isSharedCheck_756_; 
lean_dec(v_snd_706_);
lean_dec(v_fst_705_);
lean_dec_ref(v_msg_672_);
lean_dec_ref(v_tag_668_);
lean_dec(v_cls_666_);
v___x_727_ = lean_st_ref_take(v___y_687_);
v_traceState_728_ = lean_ctor_get(v___x_727_, 4);
v_env_729_ = lean_ctor_get(v___x_727_, 0);
v_nextMacroScope_730_ = lean_ctor_get(v___x_727_, 1);
v_ngen_731_ = lean_ctor_get(v___x_727_, 2);
v_auxDeclNGen_732_ = lean_ctor_get(v___x_727_, 3);
v_cache_733_ = lean_ctor_get(v___x_727_, 5);
v_recordedDeps_734_ = lean_ctor_get(v___x_727_, 6);
v_messages_735_ = lean_ctor_get(v___x_727_, 7);
v_infoState_736_ = lean_ctor_get(v___x_727_, 8);
v_snapshotTasks_737_ = lean_ctor_get(v___x_727_, 9);
v_isSharedCheck_756_ = !lean_is_exclusive(v___x_727_);
if (v_isSharedCheck_756_ == 0)
{
v___x_739_ = v___x_727_;
v_isShared_740_ = v_isSharedCheck_756_;
goto v_resetjp_738_;
}
else
{
lean_inc(v_snapshotTasks_737_);
lean_inc(v_infoState_736_);
lean_inc(v_messages_735_);
lean_inc(v_recordedDeps_734_);
lean_inc(v_cache_733_);
lean_inc(v_traceState_728_);
lean_inc(v_auxDeclNGen_732_);
lean_inc(v_ngen_731_);
lean_inc(v_nextMacroScope_730_);
lean_inc(v_env_729_);
lean_dec(v___x_727_);
v___x_739_ = lean_box(0);
v_isShared_740_ = v_isSharedCheck_756_;
goto v_resetjp_738_;
}
v_resetjp_738_:
{
uint64_t v_tid_741_; lean_object* v_traces_742_; lean_object* v___x_744_; uint8_t v_isShared_745_; uint8_t v_isSharedCheck_755_; 
v_tid_741_ = lean_ctor_get_uint64(v_traceState_728_, sizeof(void*)*1);
v_traces_742_ = lean_ctor_get(v_traceState_728_, 0);
v_isSharedCheck_755_ = !lean_is_exclusive(v_traceState_728_);
if (v_isSharedCheck_755_ == 0)
{
v___x_744_ = v_traceState_728_;
v_isShared_745_ = v_isSharedCheck_755_;
goto v_resetjp_743_;
}
else
{
lean_inc(v_traces_742_);
lean_dec(v_traceState_728_);
v___x_744_ = lean_box(0);
v_isShared_745_ = v_isSharedCheck_755_;
goto v_resetjp_743_;
}
v_resetjp_743_:
{
lean_object* v___x_746_; lean_object* v___x_748_; 
v___x_746_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_671_, v_traces_742_);
lean_dec_ref(v_traces_742_);
if (v_isShared_745_ == 0)
{
lean_ctor_set(v___x_744_, 0, v___x_746_);
v___x_748_ = v___x_744_;
goto v_reusejp_747_;
}
else
{
lean_object* v_reuseFailAlloc_754_; 
v_reuseFailAlloc_754_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_754_, 0, v___x_746_);
lean_ctor_set_uint64(v_reuseFailAlloc_754_, sizeof(void*)*1, v_tid_741_);
v___x_748_ = v_reuseFailAlloc_754_;
goto v_reusejp_747_;
}
v_reusejp_747_:
{
lean_object* v___x_750_; 
if (v_isShared_740_ == 0)
{
lean_ctor_set(v___x_739_, 4, v___x_748_);
v___x_750_ = v___x_739_;
goto v_reusejp_749_;
}
else
{
lean_object* v_reuseFailAlloc_753_; 
v_reuseFailAlloc_753_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_753_, 0, v_env_729_);
lean_ctor_set(v_reuseFailAlloc_753_, 1, v_nextMacroScope_730_);
lean_ctor_set(v_reuseFailAlloc_753_, 2, v_ngen_731_);
lean_ctor_set(v_reuseFailAlloc_753_, 3, v_auxDeclNGen_732_);
lean_ctor_set(v_reuseFailAlloc_753_, 4, v___x_748_);
lean_ctor_set(v_reuseFailAlloc_753_, 5, v_cache_733_);
lean_ctor_set(v_reuseFailAlloc_753_, 6, v_recordedDeps_734_);
lean_ctor_set(v_reuseFailAlloc_753_, 7, v_messages_735_);
lean_ctor_set(v_reuseFailAlloc_753_, 8, v_infoState_736_);
lean_ctor_set(v_reuseFailAlloc_753_, 9, v_snapshotTasks_737_);
v___x_750_ = v_reuseFailAlloc_753_;
goto v_reusejp_749_;
}
v_reusejp_749_:
{
lean_object* v___x_751_; lean_object* v___x_752_; 
v___x_751_ = lean_st_ref_put(v___y_687_, v___x_750_);
v___x_752_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9___redArg(v_fst_689_);
return v___x_752_;
}
}
}
}
}
else
{
goto v___jp_720_;
}
}
else
{
goto v___jp_720_;
}
}
v___jp_757_:
{
double v___x_759_; double v___x_760_; double v___x_761_; uint8_t v___x_762_; 
v___x_759_ = lean_unbox_float(v_snd_706_);
v___x_760_ = lean_unbox_float(v_fst_705_);
v___x_761_ = lean_float_sub(v___x_759_, v___x_760_);
v___x_762_ = lean_float_decLt(v___y_758_, v___x_761_);
v___y_726_ = v___x_762_;
goto v___jp_725_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___boxed(lean_object** _args){
lean_object* v_cls_773_ = _args[0];
lean_object* v_collapsed_774_ = _args[1];
lean_object* v_tag_775_ = _args[2];
lean_object* v_opts_776_ = _args[3];
lean_object* v_clsEnabled_777_ = _args[4];
lean_object* v_oldTraces_778_ = _args[5];
lean_object* v_msg_779_ = _args[6];
lean_object* v_resStartStop_780_ = _args[7];
lean_object* v___y_781_ = _args[8];
lean_object* v___y_782_ = _args[9];
lean_object* v___y_783_ = _args[10];
lean_object* v___y_784_ = _args[11];
lean_object* v___y_785_ = _args[12];
lean_object* v___y_786_ = _args[13];
lean_object* v___y_787_ = _args[14];
lean_object* v___y_788_ = _args[15];
lean_object* v___y_789_ = _args[16];
lean_object* v___y_790_ = _args[17];
lean_object* v___y_791_ = _args[18];
lean_object* v___y_792_ = _args[19];
lean_object* v___y_793_ = _args[20];
lean_object* v___y_794_ = _args[21];
lean_object* v___y_795_ = _args[22];
_start:
{
uint8_t v_collapsed_boxed_796_; uint8_t v_clsEnabled_boxed_797_; lean_object* v_res_798_; 
v_collapsed_boxed_796_ = lean_unbox(v_collapsed_774_);
v_clsEnabled_boxed_797_ = lean_unbox(v_clsEnabled_777_);
v_res_798_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7(v_cls_773_, v_collapsed_boxed_796_, v_tag_775_, v_opts_776_, v_clsEnabled_boxed_797_, v_oldTraces_778_, v_msg_779_, v_resStartStop_780_, v___y_781_, v___y_782_, v___y_783_, v___y_784_, v___y_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_, v___y_790_, v___y_791_, v___y_792_, v___y_793_, v___y_794_);
lean_dec(v___y_794_);
lean_dec_ref(v___y_793_);
lean_dec(v___y_792_);
lean_dec_ref(v___y_791_);
lean_dec(v___y_790_);
lean_dec_ref(v___y_789_);
lean_dec(v___y_788_);
lean_dec_ref(v___y_787_);
lean_dec(v___y_786_);
lean_dec(v___y_785_);
lean_dec_ref(v___y_784_);
lean_dec(v___y_783_);
lean_dec(v___y_782_);
lean_dec_ref(v___y_781_);
lean_dec_ref(v_opts_776_);
return v_res_798_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__3(void){
_start:
{
lean_object* v___x_806_; 
v___x_806_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_806_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__4(void){
_start:
{
lean_object* v___x_807_; lean_object* v___x_808_; 
v___x_807_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__3, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__3);
v___x_808_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_808_, 0, v___x_807_);
return v___x_808_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5(void){
_start:
{
lean_object* v___x_809_; lean_object* v___x_810_; 
v___x_809_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__4, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__4);
v___x_810_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_810_, 0, v___x_809_);
lean_ctor_set(v___x_810_, 1, v___x_809_);
lean_ctor_set(v___x_810_, 2, v___x_809_);
lean_ctor_set(v___x_810_, 3, v___x_809_);
return v___x_810_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__6(void){
_start:
{
lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; 
v___x_811_ = lean_box(0);
v___x_812_ = lean_unsigned_to_nat(16u);
v___x_813_ = lean_mk_array(v___x_812_, v___x_811_);
return v___x_813_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__7(void){
_start:
{
lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; 
v___x_814_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__6, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__6_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__6);
v___x_815_ = lean_unsigned_to_nat(0u);
v___x_816_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_816_, 0, v___x_815_);
lean_ctor_set(v___x_816_, 1, v___x_814_);
return v___x_816_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8(void){
_start:
{
lean_object* v___x_817_; lean_object* v___x_818_; 
v___x_817_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__7, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__7_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__7);
v___x_818_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_818_, 0, v___x_817_);
lean_ctor_set(v___x_818_, 1, v___x_817_);
lean_ctor_set(v___x_818_, 2, v___x_817_);
lean_ctor_set(v___x_818_, 3, v___x_817_);
return v___x_818_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10(void){
_start:
{
lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; 
v___x_821_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__9));
v___x_822_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__7, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__7_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__7);
v___x_823_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_823_, 0, v___x_822_);
lean_ctor_set(v___x_823_, 1, v___x_822_);
lean_ctor_set(v___x_823_, 2, v___x_822_);
lean_ctor_set(v___x_823_, 3, v___x_822_);
lean_ctor_set(v___x_823_, 4, v___x_821_);
lean_ctor_set(v___x_823_, 5, v___x_821_);
lean_ctor_set(v___x_823_, 6, v___x_822_);
return v___x_823_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__19(void){
_start:
{
lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; 
v___x_836_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__15));
v___x_837_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__18));
v___x_838_ = l_Lean_Name_append(v___x_837_, v___x_836_);
return v___x_838_;
}
}
static double _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__20(void){
_start:
{
lean_object* v___x_839_; double v___x_840_; 
v___x_839_ = lean_unsigned_to_nat(1000000000u);
v___x_840_ = lean_float_of_nat(v___x_839_);
return v___x_840_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps(lean_object* v_a_841_, lean_object* v_a_842_, lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v_a_845_, lean_object* v_a_846_, lean_object* v_a_847_, lean_object* v_a_848_, lean_object* v_a_849_, lean_object* v_a_850_, lean_object* v_a_851_, lean_object* v_a_852_, lean_object* v_a_853_, lean_object* v_a_854_){
_start:
{
lean_object* v___y_857_; lean_object* v_a_858_; lean_object* v_hypQueue_879_; lean_object* v___y_880_; lean_object* v___y_881_; lean_object* v___y_882_; lean_object* v___y_883_; lean_object* v___y_884_; lean_object* v___y_885_; lean_object* v___y_886_; lean_object* v___y_887_; lean_object* v___y_888_; lean_object* v___y_889_; lean_object* v___y_890_; lean_object* v___y_891_; lean_object* v___y_892_; lean_object* v___y_893_; lean_object* v_hypQueue_934_; lean_object* v___y_935_; lean_object* v___y_936_; lean_object* v___y_937_; lean_object* v___y_938_; lean_object* v___y_939_; lean_object* v___y_940_; lean_object* v___y_941_; lean_object* v___y_942_; lean_object* v___y_943_; lean_object* v___y_944_; lean_object* v___y_945_; lean_object* v___y_946_; lean_object* v___y_947_; lean_object* v___y_948_; lean_object* v_toCold_1099_; lean_object* v_options_1100_; uint8_t v_hasTrace_1101_; 
v_toCold_1099_ = lean_ctor_get(v_a_853_, 0);
v_options_1100_ = lean_ctor_get(v_toCold_1099_, 2);
v_hasTrace_1101_ = lean_ctor_get_uint8(v_options_1100_, sizeof(void*)*1);
if (v_hasTrace_1101_ == 0)
{
lean_object* v___x_1102_; lean_object* v_satExpr_1103_; lean_object* v_hypQueue_1104_; lean_object* v_usedHyps_1105_; uint8_t v_didChange_1106_; lean_object* v_theoryState_1107_; lean_object* v_solverTimeBudgetMs_1108_; lean_object* v_roundBudget_1109_; lean_object* v___x_1111_; uint8_t v_isShared_1112_; uint8_t v_isSharedCheck_1119_; 
v___x_1102_ = lean_st_ref_take(v_a_842_);
v_satExpr_1103_ = lean_ctor_get(v___x_1102_, 0);
v_hypQueue_1104_ = lean_ctor_get(v___x_1102_, 1);
v_usedHyps_1105_ = lean_ctor_get(v___x_1102_, 2);
v_didChange_1106_ = lean_ctor_get_uint8(v___x_1102_, sizeof(void*)*6);
v_theoryState_1107_ = lean_ctor_get(v___x_1102_, 3);
v_solverTimeBudgetMs_1108_ = lean_ctor_get(v___x_1102_, 4);
v_roundBudget_1109_ = lean_ctor_get(v___x_1102_, 5);
v_isSharedCheck_1119_ = !lean_is_exclusive(v___x_1102_);
if (v_isSharedCheck_1119_ == 0)
{
v___x_1111_ = v___x_1102_;
v_isShared_1112_ = v_isSharedCheck_1119_;
goto v_resetjp_1110_;
}
else
{
lean_inc(v_roundBudget_1109_);
lean_inc(v_solverTimeBudgetMs_1108_);
lean_inc(v_theoryState_1107_);
lean_inc(v_usedHyps_1105_);
lean_inc(v_hypQueue_1104_);
lean_inc(v_satExpr_1103_);
lean_dec(v___x_1102_);
v___x_1111_ = lean_box(0);
v_isShared_1112_ = v_isSharedCheck_1119_;
goto v_resetjp_1110_;
}
v_resetjp_1110_:
{
lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1116_; 
v___x_1113_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__0));
v___x_1114_ = l_Array_append___redArg(v_usedHyps_1105_, v_hypQueue_1104_);
if (v_isShared_1112_ == 0)
{
lean_ctor_set(v___x_1111_, 2, v___x_1114_);
lean_ctor_set(v___x_1111_, 1, v___x_1113_);
v___x_1116_ = v___x_1111_;
goto v_reusejp_1115_;
}
else
{
lean_object* v_reuseFailAlloc_1118_; 
v_reuseFailAlloc_1118_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1118_, 0, v_satExpr_1103_);
lean_ctor_set(v_reuseFailAlloc_1118_, 1, v___x_1113_);
lean_ctor_set(v_reuseFailAlloc_1118_, 2, v___x_1114_);
lean_ctor_set(v_reuseFailAlloc_1118_, 3, v_theoryState_1107_);
lean_ctor_set(v_reuseFailAlloc_1118_, 4, v_solverTimeBudgetMs_1108_);
lean_ctor_set(v_reuseFailAlloc_1118_, 5, v_roundBudget_1109_);
lean_ctor_set_uint8(v_reuseFailAlloc_1118_, sizeof(void*)*6, v_didChange_1106_);
v___x_1116_ = v_reuseFailAlloc_1118_;
goto v_reusejp_1115_;
}
v_reusejp_1115_:
{
lean_object* v___x_1117_; 
v___x_1117_ = lean_st_ref_put(v_a_842_, v___x_1116_);
v_hypQueue_934_ = v_hypQueue_1104_;
v___y_935_ = v_a_841_;
v___y_936_ = v_a_842_;
v___y_937_ = v_a_843_;
v___y_938_ = v_a_844_;
v___y_939_ = v_a_845_;
v___y_940_ = v_a_846_;
v___y_941_ = v_a_847_;
v___y_942_ = v_a_848_;
v___y_943_ = v_a_849_;
v___y_944_ = v_a_850_;
v___y_945_ = v_a_851_;
v___y_946_ = v_a_852_;
v___y_947_ = v_a_853_;
v___y_948_ = v_a_854_;
goto v___jp_933_;
}
}
}
else
{
lean_object* v_inheritedTraceOptions_1120_; lean_object* v___f_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; uint8_t v___x_1125_; lean_object* v___y_1127_; lean_object* v___y_1128_; lean_object* v_a_1129_; lean_object* v___y_1142_; lean_object* v___y_1143_; lean_object* v_a_1144_; lean_object* v___y_1147_; lean_object* v___y_1148_; uint8_t v_a_1149_; lean_object* v___y_1153_; lean_object* v___y_1154_; lean_object* v___y_1155_; lean_object* v___y_1160_; lean_object* v___y_1161_; lean_object* v_a_1162_; lean_object* v___y_1172_; lean_object* v___y_1173_; lean_object* v_a_1174_; lean_object* v___y_1177_; lean_object* v___y_1178_; uint8_t v_a_1179_; lean_object* v___y_1183_; lean_object* v___y_1184_; lean_object* v___y_1185_; 
v_inheritedTraceOptions_1120_ = lean_ctor_get(v_toCold_1099_, 11);
v___f_1121_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__11));
v___x_1122_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__15));
v___x_1123_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__16));
v___x_1124_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__19, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__19_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__19);
v___x_1125_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1120_, v_options_1100_, v___x_1124_);
if (v___x_1125_ == 0)
{
lean_object* v___x_1514_; uint8_t v___x_1515_; 
v___x_1514_ = l_Lean_trace_profiler;
v___x_1515_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__6(v_options_1100_, v___x_1514_);
if (v___x_1515_ == 0)
{
lean_object* v___x_1516_; lean_object* v_satExpr_1517_; lean_object* v_hypQueue_1518_; lean_object* v_usedHyps_1519_; uint8_t v_didChange_1520_; lean_object* v_theoryState_1521_; lean_object* v_solverTimeBudgetMs_1522_; lean_object* v_roundBudget_1523_; lean_object* v___x_1525_; uint8_t v_isShared_1526_; uint8_t v_isSharedCheck_1533_; 
v___x_1516_ = lean_st_ref_take(v_a_842_);
v_satExpr_1517_ = lean_ctor_get(v___x_1516_, 0);
v_hypQueue_1518_ = lean_ctor_get(v___x_1516_, 1);
v_usedHyps_1519_ = lean_ctor_get(v___x_1516_, 2);
v_didChange_1520_ = lean_ctor_get_uint8(v___x_1516_, sizeof(void*)*6);
v_theoryState_1521_ = lean_ctor_get(v___x_1516_, 3);
v_solverTimeBudgetMs_1522_ = lean_ctor_get(v___x_1516_, 4);
v_roundBudget_1523_ = lean_ctor_get(v___x_1516_, 5);
v_isSharedCheck_1533_ = !lean_is_exclusive(v___x_1516_);
if (v_isSharedCheck_1533_ == 0)
{
v___x_1525_ = v___x_1516_;
v_isShared_1526_ = v_isSharedCheck_1533_;
goto v_resetjp_1524_;
}
else
{
lean_inc(v_roundBudget_1523_);
lean_inc(v_solverTimeBudgetMs_1522_);
lean_inc(v_theoryState_1521_);
lean_inc(v_usedHyps_1519_);
lean_inc(v_hypQueue_1518_);
lean_inc(v_satExpr_1517_);
lean_dec(v___x_1516_);
v___x_1525_ = lean_box(0);
v_isShared_1526_ = v_isSharedCheck_1533_;
goto v_resetjp_1524_;
}
v_resetjp_1524_:
{
lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1530_; 
v___x_1527_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__0));
v___x_1528_ = l_Array_append___redArg(v_usedHyps_1519_, v_hypQueue_1518_);
if (v_isShared_1526_ == 0)
{
lean_ctor_set(v___x_1525_, 2, v___x_1528_);
lean_ctor_set(v___x_1525_, 1, v___x_1527_);
v___x_1530_ = v___x_1525_;
goto v_reusejp_1529_;
}
else
{
lean_object* v_reuseFailAlloc_1532_; 
v_reuseFailAlloc_1532_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1532_, 0, v_satExpr_1517_);
lean_ctor_set(v_reuseFailAlloc_1532_, 1, v___x_1527_);
lean_ctor_set(v_reuseFailAlloc_1532_, 2, v___x_1528_);
lean_ctor_set(v_reuseFailAlloc_1532_, 3, v_theoryState_1521_);
lean_ctor_set(v_reuseFailAlloc_1532_, 4, v_solverTimeBudgetMs_1522_);
lean_ctor_set(v_reuseFailAlloc_1532_, 5, v_roundBudget_1523_);
lean_ctor_set_uint8(v_reuseFailAlloc_1532_, sizeof(void*)*6, v_didChange_1520_);
v___x_1530_ = v_reuseFailAlloc_1532_;
goto v_reusejp_1529_;
}
v_reusejp_1529_:
{
lean_object* v___x_1531_; 
v___x_1531_ = lean_st_ref_put(v_a_842_, v___x_1530_);
v_hypQueue_934_ = v_hypQueue_1518_;
v___y_935_ = v_a_841_;
v___y_936_ = v_a_842_;
v___y_937_ = v_a_843_;
v___y_938_ = v_a_844_;
v___y_939_ = v_a_845_;
v___y_940_ = v_a_846_;
v___y_941_ = v_a_847_;
v___y_942_ = v_a_848_;
v___y_943_ = v_a_849_;
v___y_944_ = v_a_850_;
v___y_945_ = v_a_851_;
v___y_946_ = v_a_852_;
v___y_947_ = v_a_853_;
v___y_948_ = v_a_854_;
goto v___jp_933_;
}
}
}
else
{
goto v___jp_1189_;
}
}
else
{
goto v___jp_1189_;
}
v___jp_1126_:
{
lean_object* v___x_1130_; double v___x_1131_; double v___x_1132_; double v___x_1133_; double v___x_1134_; double v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; 
v___x_1130_ = lean_io_mono_nanos_now();
v___x_1131_ = lean_float_of_nat(v___y_1127_);
lean_dec(v___y_1127_);
v___x_1132_ = lean_float_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__20, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__20_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__20);
v___x_1133_ = lean_float_div(v___x_1131_, v___x_1132_);
v___x_1134_ = lean_float_of_nat(v___x_1130_);
lean_dec(v___x_1130_);
v___x_1135_ = lean_float_div(v___x_1134_, v___x_1132_);
v___x_1136_ = lean_box_float(v___x_1133_);
v___x_1137_ = lean_box_float(v___x_1135_);
v___x_1138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1138_, 0, v___x_1136_);
lean_ctor_set(v___x_1138_, 1, v___x_1137_);
v___x_1139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1139_, 0, v_a_1129_);
lean_ctor_set(v___x_1139_, 1, v___x_1138_);
v___x_1140_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7(v___x_1122_, v_hasTrace_1101_, v___x_1123_, v_options_1100_, v___x_1125_, v___y_1128_, v___f_1121_, v___x_1139_, v_a_841_, v_a_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_, v_a_849_, v_a_850_, v_a_851_, v_a_852_, v_a_853_, v_a_854_);
return v___x_1140_;
}
v___jp_1141_:
{
lean_object* v___x_1145_; 
v___x_1145_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1145_, 0, v_a_1144_);
v___y_1127_ = v___y_1142_;
v___y_1128_ = v___y_1143_;
v_a_1129_ = v___x_1145_;
goto v___jp_1126_;
}
v___jp_1146_:
{
lean_object* v___x_1150_; lean_object* v___x_1151_; 
v___x_1150_ = lean_box(v_a_1149_);
v___x_1151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1151_, 0, v___x_1150_);
v___y_1127_ = v___y_1147_;
v___y_1128_ = v___y_1148_;
v_a_1129_ = v___x_1151_;
goto v___jp_1126_;
}
v___jp_1152_:
{
if (lean_obj_tag(v___y_1155_) == 0)
{
lean_object* v_a_1156_; uint8_t v___x_1157_; 
v_a_1156_ = lean_ctor_get(v___y_1155_, 0);
lean_inc(v_a_1156_);
lean_dec_ref_known(v___y_1155_, 1);
v___x_1157_ = lean_unbox(v_a_1156_);
lean_dec(v_a_1156_);
v___y_1147_ = v___y_1153_;
v___y_1148_ = v___y_1154_;
v_a_1149_ = v___x_1157_;
goto v___jp_1146_;
}
else
{
lean_object* v_a_1158_; 
v_a_1158_ = lean_ctor_get(v___y_1155_, 0);
lean_inc(v_a_1158_);
lean_dec_ref_known(v___y_1155_, 1);
v___y_1142_ = v___y_1153_;
v___y_1143_ = v___y_1154_;
v_a_1144_ = v_a_1158_;
goto v___jp_1141_;
}
}
v___jp_1159_:
{
lean_object* v___x_1163_; double v___x_1164_; double v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; 
v___x_1163_ = lean_io_get_num_heartbeats();
v___x_1164_ = lean_float_of_nat(v___y_1160_);
lean_dec(v___y_1160_);
v___x_1165_ = lean_float_of_nat(v___x_1163_);
lean_dec(v___x_1163_);
v___x_1166_ = lean_box_float(v___x_1164_);
v___x_1167_ = lean_box_float(v___x_1165_);
v___x_1168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1168_, 0, v___x_1166_);
lean_ctor_set(v___x_1168_, 1, v___x_1167_);
v___x_1169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1169_, 0, v_a_1162_);
lean_ctor_set(v___x_1169_, 1, v___x_1168_);
v___x_1170_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7(v___x_1122_, v_hasTrace_1101_, v___x_1123_, v_options_1100_, v___x_1125_, v___y_1161_, v___f_1121_, v___x_1169_, v_a_841_, v_a_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_, v_a_849_, v_a_850_, v_a_851_, v_a_852_, v_a_853_, v_a_854_);
return v___x_1170_;
}
v___jp_1171_:
{
lean_object* v___x_1175_; 
v___x_1175_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1175_, 0, v_a_1174_);
v___y_1160_ = v___y_1172_;
v___y_1161_ = v___y_1173_;
v_a_1162_ = v___x_1175_;
goto v___jp_1159_;
}
v___jp_1176_:
{
lean_object* v___x_1180_; lean_object* v___x_1181_; 
v___x_1180_ = lean_box(v_a_1179_);
v___x_1181_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1181_, 0, v___x_1180_);
v___y_1160_ = v___y_1177_;
v___y_1161_ = v___y_1178_;
v_a_1162_ = v___x_1181_;
goto v___jp_1159_;
}
v___jp_1182_:
{
if (lean_obj_tag(v___y_1185_) == 0)
{
lean_object* v_a_1186_; uint8_t v___x_1187_; 
v_a_1186_ = lean_ctor_get(v___y_1185_, 0);
lean_inc(v_a_1186_);
lean_dec_ref_known(v___y_1185_, 1);
v___x_1187_ = lean_unbox(v_a_1186_);
lean_dec(v_a_1186_);
v___y_1177_ = v___y_1183_;
v___y_1178_ = v___y_1184_;
v_a_1179_ = v___x_1187_;
goto v___jp_1176_;
}
else
{
lean_object* v_a_1188_; 
v_a_1188_ = lean_ctor_get(v___y_1185_, 0);
lean_inc(v_a_1188_);
lean_dec_ref_known(v___y_1185_, 1);
v___y_1172_ = v___y_1183_;
v___y_1173_ = v___y_1184_;
v_a_1174_ = v_a_1188_;
goto v___jp_1171_;
}
}
v___jp_1189_:
{
lean_object* v___x_1190_; lean_object* v_a_1191_; lean_object* v___x_1193_; uint8_t v_isShared_1194_; uint8_t v_isSharedCheck_1513_; 
v___x_1190_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___redArg(v_a_854_);
v_a_1191_ = lean_ctor_get(v___x_1190_, 0);
v_isSharedCheck_1513_ = !lean_is_exclusive(v___x_1190_);
if (v_isSharedCheck_1513_ == 0)
{
v___x_1193_ = v___x_1190_;
v_isShared_1194_ = v_isSharedCheck_1513_;
goto v_resetjp_1192_;
}
else
{
lean_inc(v_a_1191_);
lean_dec(v___x_1190_);
v___x_1193_ = lean_box(0);
v_isShared_1194_ = v_isSharedCheck_1513_;
goto v_resetjp_1192_;
}
v_resetjp_1192_:
{
lean_object* v___x_1195_; uint8_t v___x_1196_; 
v___x_1195_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1196_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__6(v_options_1100_, v___x_1195_);
if (v___x_1196_ == 0)
{
lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v_satExpr_1199_; lean_object* v_hypQueue_1200_; lean_object* v_usedHyps_1201_; uint8_t v_didChange_1202_; lean_object* v_theoryState_1203_; lean_object* v_solverTimeBudgetMs_1204_; lean_object* v_roundBudget_1205_; lean_object* v___x_1207_; uint8_t v_isShared_1208_; uint8_t v_isSharedCheck_1354_; 
v___x_1197_ = lean_io_mono_nanos_now();
v___x_1198_ = lean_st_ref_take(v_a_842_);
v_satExpr_1199_ = lean_ctor_get(v___x_1198_, 0);
v_hypQueue_1200_ = lean_ctor_get(v___x_1198_, 1);
v_usedHyps_1201_ = lean_ctor_get(v___x_1198_, 2);
v_didChange_1202_ = lean_ctor_get_uint8(v___x_1198_, sizeof(void*)*6);
v_theoryState_1203_ = lean_ctor_get(v___x_1198_, 3);
v_solverTimeBudgetMs_1204_ = lean_ctor_get(v___x_1198_, 4);
v_roundBudget_1205_ = lean_ctor_get(v___x_1198_, 5);
v_isSharedCheck_1354_ = !lean_is_exclusive(v___x_1198_);
if (v_isSharedCheck_1354_ == 0)
{
v___x_1207_ = v___x_1198_;
v_isShared_1208_ = v_isSharedCheck_1354_;
goto v_resetjp_1206_;
}
else
{
lean_inc(v_roundBudget_1205_);
lean_inc(v_solverTimeBudgetMs_1204_);
lean_inc(v_theoryState_1203_);
lean_inc(v_usedHyps_1201_);
lean_inc(v_hypQueue_1200_);
lean_inc(v_satExpr_1199_);
lean_dec(v___x_1198_);
v___x_1207_ = lean_box(0);
v_isShared_1208_ = v_isSharedCheck_1354_;
goto v_resetjp_1206_;
}
v_resetjp_1206_:
{
lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1213_; 
v___x_1209_ = lean_unsigned_to_nat(0u);
v___x_1210_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__0));
v___x_1211_ = l_Array_append___redArg(v_usedHyps_1201_, v_hypQueue_1200_);
if (v_isShared_1208_ == 0)
{
lean_ctor_set(v___x_1207_, 2, v___x_1211_);
lean_ctor_set(v___x_1207_, 1, v___x_1210_);
v___x_1213_ = v___x_1207_;
goto v_reusejp_1212_;
}
else
{
lean_object* v_reuseFailAlloc_1353_; 
v_reuseFailAlloc_1353_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1353_, 0, v_satExpr_1199_);
lean_ctor_set(v_reuseFailAlloc_1353_, 1, v___x_1210_);
lean_ctor_set(v_reuseFailAlloc_1353_, 2, v___x_1211_);
lean_ctor_set(v_reuseFailAlloc_1353_, 3, v_theoryState_1203_);
lean_ctor_set(v_reuseFailAlloc_1353_, 4, v_solverTimeBudgetMs_1204_);
lean_ctor_set(v_reuseFailAlloc_1353_, 5, v_roundBudget_1205_);
lean_ctor_set_uint8(v_reuseFailAlloc_1353_, sizeof(void*)*6, v_didChange_1202_);
v___x_1213_ = v_reuseFailAlloc_1353_;
goto v_reusejp_1212_;
}
v_reusejp_1212_:
{
lean_object* v___x_1214_; lean_object* v___x_1215_; uint8_t v___x_1216_; 
v___x_1214_ = lean_st_ref_put(v_a_842_, v___x_1213_);
v___x_1215_ = lean_array_get_size(v_hypQueue_1200_);
v___x_1216_ = lean_nat_dec_eq(v___x_1215_, v___x_1209_);
if (v___x_1216_ == 0)
{
lean_object* v___x_1217_; size_t v_sz_1218_; size_t v___x_1219_; lean_object* v___x_1220_; lean_object* v_fst_1221_; lean_object* v_snd_1222_; size_t v_sz_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; uint8_t v___x_1226_; 
v___x_1217_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__1));
v_sz_1218_ = lean_array_size(v_hypQueue_1200_);
v___x_1219_ = ((size_t)0ULL);
v___x_1220_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__3(v_hypQueue_1200_, v_sz_1218_, v___x_1219_, v___x_1217_);
lean_dec_ref(v_hypQueue_1200_);
v_fst_1221_ = lean_ctor_get(v___x_1220_, 0);
lean_inc(v_fst_1221_);
v_snd_1222_ = lean_ctor_get(v___x_1220_, 1);
lean_inc(v_snd_1222_);
lean_dec_ref(v___x_1220_);
v_sz_1223_ = lean_array_size(v_fst_1221_);
v___x_1224_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__4(v_sz_1223_, v___x_1219_, v_fst_1221_);
v___x_1225_ = lean_array_get_size(v_snd_1222_);
v___x_1226_ = lean_nat_dec_eq(v___x_1225_, v___x_1209_);
if (v___x_1226_ == 0)
{
lean_object* v_goal_1227_; lean_object* v_tacticContext_1228_; lean_object* v___x_1229_; lean_object* v_config_1230_; lean_object* v_mode_1231_; lean_object* v_timeout_1232_; uint8_t v_trimProofs_1233_; uint8_t v_binaryProofs_1234_; uint8_t v_acNf_1235_; uint8_t v_andFlattening_1236_; uint8_t v_embeddedConstraintSubst_1237_; uint8_t v_graphviz_1238_; lean_object* v_maxSteps_1239_; uint8_t v_solverMode_1240_; uint8_t v_uf_1241_; lean_object* v_cegarRounds_1242_; uint8_t v_eprSymBreak_1243_; uint8_t v_eprProjections_1244_; uint8_t v_eprRepairStratification_1245_; lean_object* v___x_1247_; uint8_t v_isShared_1248_; uint8_t v_isSharedCheck_1349_; 
v_goal_1227_ = lean_ctor_get(v_a_841_, 0);
v_tacticContext_1228_ = lean_ctor_get(v_a_841_, 2);
lean_inc_ref(v_tacticContext_1228_);
v___x_1229_ = l_Lean_Meta_Tactic_BVDecide_TacticContext_preProcessContext(v_tacticContext_1228_);
v_config_1230_ = lean_ctor_get(v___x_1229_, 0);
lean_inc_ref(v_config_1230_);
v_mode_1231_ = lean_ctor_get(v___x_1229_, 1);
lean_inc(v_mode_1231_);
lean_dec_ref(v___x_1229_);
v_timeout_1232_ = lean_ctor_get(v_config_1230_, 0);
v_trimProofs_1233_ = lean_ctor_get_uint8(v_config_1230_, sizeof(void*)*3);
v_binaryProofs_1234_ = lean_ctor_get_uint8(v_config_1230_, sizeof(void*)*3 + 1);
v_acNf_1235_ = lean_ctor_get_uint8(v_config_1230_, sizeof(void*)*3 + 2);
v_andFlattening_1236_ = lean_ctor_get_uint8(v_config_1230_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_1237_ = lean_ctor_get_uint8(v_config_1230_, sizeof(void*)*3 + 4);
v_graphviz_1238_ = lean_ctor_get_uint8(v_config_1230_, sizeof(void*)*3 + 8);
v_maxSteps_1239_ = lean_ctor_get(v_config_1230_, 1);
v_solverMode_1240_ = lean_ctor_get_uint8(v_config_1230_, sizeof(void*)*3 + 10);
v_uf_1241_ = lean_ctor_get_uint8(v_config_1230_, sizeof(void*)*3 + 11);
v_cegarRounds_1242_ = lean_ctor_get(v_config_1230_, 2);
v_eprSymBreak_1243_ = lean_ctor_get_uint8(v_config_1230_, sizeof(void*)*3 + 13);
v_eprProjections_1244_ = lean_ctor_get_uint8(v_config_1230_, sizeof(void*)*3 + 14);
v_eprRepairStratification_1245_ = lean_ctor_get_uint8(v_config_1230_, sizeof(void*)*3 + 15);
v_isSharedCheck_1349_ = !lean_is_exclusive(v_config_1230_);
if (v_isSharedCheck_1349_ == 0)
{
v___x_1247_ = v_config_1230_;
v_isShared_1248_ = v_isSharedCheck_1349_;
goto v_resetjp_1246_;
}
else
{
lean_inc(v_cegarRounds_1242_);
lean_inc(v_maxSteps_1239_);
lean_inc(v_timeout_1232_);
lean_dec(v_config_1230_);
v___x_1247_ = lean_box(0);
v_isShared_1248_ = v_isSharedCheck_1349_;
goto v_resetjp_1246_;
}
v_resetjp_1246_:
{
size_t v_sz_1249_; lean_object* v___x_1250_; lean_object* v___x_1252_; 
v_sz_1249_ = lean_array_size(v_snd_1222_);
v___x_1250_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__4(v_sz_1249_, v___x_1219_, v_snd_1222_);
if (v_isShared_1194_ == 0)
{
lean_ctor_set_tag(v___x_1193_, 1);
lean_ctor_set(v___x_1193_, 0, v___x_1250_);
v___x_1252_ = v___x_1193_;
goto v_reusejp_1251_;
}
else
{
lean_object* v_reuseFailAlloc_1348_; 
v_reuseFailAlloc_1348_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1348_, 0, v___x_1250_);
v___x_1252_ = v_reuseFailAlloc_1348_;
goto v_reusejp_1251_;
}
v_reusejp_1251_:
{
lean_object* v___x_1253_; lean_object* v___x_1255_; 
lean_inc(v_goal_1227_);
v___x_1253_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1253_, 0, v_goal_1227_);
if (v_isShared_1248_ == 0)
{
v___x_1255_ = v___x_1247_;
goto v_reusejp_1254_;
}
else
{
lean_object* v_reuseFailAlloc_1347_; 
v_reuseFailAlloc_1347_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_1347_, 0, v_timeout_1232_);
lean_ctor_set(v_reuseFailAlloc_1347_, 1, v_maxSteps_1239_);
lean_ctor_set(v_reuseFailAlloc_1347_, 2, v_cegarRounds_1242_);
lean_ctor_set_uint8(v_reuseFailAlloc_1347_, sizeof(void*)*3, v_trimProofs_1233_);
lean_ctor_set_uint8(v_reuseFailAlloc_1347_, sizeof(void*)*3 + 1, v_binaryProofs_1234_);
lean_ctor_set_uint8(v_reuseFailAlloc_1347_, sizeof(void*)*3 + 2, v_acNf_1235_);
lean_ctor_set_uint8(v_reuseFailAlloc_1347_, sizeof(void*)*3 + 3, v_andFlattening_1236_);
lean_ctor_set_uint8(v_reuseFailAlloc_1347_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_1237_);
lean_ctor_set_uint8(v_reuseFailAlloc_1347_, sizeof(void*)*3 + 8, v_graphviz_1238_);
lean_ctor_set_uint8(v_reuseFailAlloc_1347_, sizeof(void*)*3 + 10, v_solverMode_1240_);
lean_ctor_set_uint8(v_reuseFailAlloc_1347_, sizeof(void*)*3 + 11, v_uf_1241_);
lean_ctor_set_uint8(v_reuseFailAlloc_1347_, sizeof(void*)*3 + 13, v_eprSymBreak_1243_);
lean_ctor_set_uint8(v_reuseFailAlloc_1347_, sizeof(void*)*3 + 14, v_eprProjections_1244_);
lean_ctor_set_uint8(v_reuseFailAlloc_1347_, sizeof(void*)*3 + 15, v_eprRepairStratification_1245_);
v___x_1255_ = v_reuseFailAlloc_1347_;
goto v_reusejp_1254_;
}
v_reusejp_1254_:
{
lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v_theoryState_1260_; lean_object* v_satExpr_1261_; lean_object* v_hypQueue_1262_; lean_object* v_usedHyps_1263_; uint8_t v_didChange_1264_; lean_object* v_solverTimeBudgetMs_1265_; lean_object* v_roundBudget_1266_; lean_object* v___x_1268_; uint8_t v_isShared_1269_; uint8_t v_isSharedCheck_1346_; 
lean_ctor_set_uint8(v___x_1255_, sizeof(void*)*3 + 5, v___x_1226_);
lean_ctor_set_uint8(v___x_1255_, sizeof(void*)*3 + 6, v___x_1226_);
lean_ctor_set_uint8(v___x_1255_, sizeof(void*)*3 + 7, v___x_1226_);
lean_ctor_set_uint8(v___x_1255_, sizeof(void*)*3 + 9, v___x_1226_);
lean_ctor_set_uint8(v___x_1255_, sizeof(void*)*3 + 12, v___x_1226_);
v___x_1256_ = lean_box(v_hasTrace_1101_);
v___x_1257_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1257_, 0, v___x_1256_);
v___x_1258_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessContext_new(v_mode_1231_, v___x_1255_, v___x_1257_);
lean_dec_ref_known(v___x_1257_, 1);
v___x_1259_ = lean_st_ref_take(v_a_842_);
v_theoryState_1260_ = lean_ctor_get(v___x_1259_, 3);
v_satExpr_1261_ = lean_ctor_get(v___x_1259_, 0);
v_hypQueue_1262_ = lean_ctor_get(v___x_1259_, 1);
v_usedHyps_1263_ = lean_ctor_get(v___x_1259_, 2);
v_didChange_1264_ = lean_ctor_get_uint8(v___x_1259_, sizeof(void*)*6);
v_solverTimeBudgetMs_1265_ = lean_ctor_get(v___x_1259_, 4);
v_roundBudget_1266_ = lean_ctor_get(v___x_1259_, 5);
v_isSharedCheck_1346_ = !lean_is_exclusive(v___x_1259_);
if (v_isSharedCheck_1346_ == 0)
{
v___x_1268_ = v___x_1259_;
v_isShared_1269_ = v_isSharedCheck_1346_;
goto v_resetjp_1267_;
}
else
{
lean_inc(v_roundBudget_1266_);
lean_inc(v_solverTimeBudgetMs_1265_);
lean_inc(v_theoryState_1260_);
lean_inc(v_usedHyps_1263_);
lean_inc(v_hypQueue_1262_);
lean_inc(v_satExpr_1261_);
lean_dec(v___x_1259_);
v___x_1268_ = lean_box(0);
v_isShared_1269_ = v_isSharedCheck_1346_;
goto v_resetjp_1267_;
}
v_resetjp_1267_:
{
lean_object* v_funState_1270_; lean_object* v_bitvecState_1271_; lean_object* v_eprState_1272_; lean_object* v_preprocessCaches_1273_; lean_object* v_satSolver_1274_; lean_object* v___x_1276_; uint8_t v_isShared_1277_; uint8_t v_isSharedCheck_1345_; 
v_funState_1270_ = lean_ctor_get(v_theoryState_1260_, 0);
v_bitvecState_1271_ = lean_ctor_get(v_theoryState_1260_, 1);
v_eprState_1272_ = lean_ctor_get(v_theoryState_1260_, 2);
v_preprocessCaches_1273_ = lean_ctor_get(v_theoryState_1260_, 3);
v_satSolver_1274_ = lean_ctor_get(v_theoryState_1260_, 4);
v_isSharedCheck_1345_ = !lean_is_exclusive(v_theoryState_1260_);
if (v_isSharedCheck_1345_ == 0)
{
v___x_1276_ = v_theoryState_1260_;
v_isShared_1277_ = v_isSharedCheck_1345_;
goto v_resetjp_1275_;
}
else
{
lean_inc(v_satSolver_1274_);
lean_inc(v_preprocessCaches_1273_);
lean_inc(v_eprState_1272_);
lean_inc(v_bitvecState_1271_);
lean_inc(v_funState_1270_);
lean_dec(v_theoryState_1260_);
v___x_1276_ = lean_box(0);
v_isShared_1277_ = v_isSharedCheck_1345_;
goto v_resetjp_1275_;
}
v_resetjp_1275_:
{
lean_object* v___x_1278_; lean_object* v___x_1280_; 
v___x_1278_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5);
if (v_isShared_1277_ == 0)
{
lean_ctor_set(v___x_1276_, 3, v___x_1278_);
v___x_1280_ = v___x_1276_;
goto v_reusejp_1279_;
}
else
{
lean_object* v_reuseFailAlloc_1344_; 
v_reuseFailAlloc_1344_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1344_, 0, v_funState_1270_);
lean_ctor_set(v_reuseFailAlloc_1344_, 1, v_bitvecState_1271_);
lean_ctor_set(v_reuseFailAlloc_1344_, 2, v_eprState_1272_);
lean_ctor_set(v_reuseFailAlloc_1344_, 3, v___x_1278_);
lean_ctor_set(v_reuseFailAlloc_1344_, 4, v_satSolver_1274_);
v___x_1280_ = v_reuseFailAlloc_1344_;
goto v_reusejp_1279_;
}
v_reusejp_1279_:
{
lean_object* v___x_1282_; 
if (v_isShared_1269_ == 0)
{
lean_ctor_set(v___x_1268_, 3, v___x_1280_);
v___x_1282_ = v___x_1268_;
goto v_reusejp_1281_;
}
else
{
lean_object* v_reuseFailAlloc_1343_; 
v_reuseFailAlloc_1343_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1343_, 0, v_satExpr_1261_);
lean_ctor_set(v_reuseFailAlloc_1343_, 1, v_hypQueue_1262_);
lean_ctor_set(v_reuseFailAlloc_1343_, 2, v_usedHyps_1263_);
lean_ctor_set(v_reuseFailAlloc_1343_, 3, v___x_1280_);
lean_ctor_set(v_reuseFailAlloc_1343_, 4, v_solverTimeBudgetMs_1265_);
lean_ctor_set(v_reuseFailAlloc_1343_, 5, v_roundBudget_1266_);
lean_ctor_set_uint8(v_reuseFailAlloc_1343_, sizeof(void*)*6, v_didChange_1264_);
v___x_1282_ = v_reuseFailAlloc_1343_;
goto v_reusejp_1281_;
}
v_reusejp_1281_:
{
lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v_typeAnalysis_1289_; lean_object* v_target_1290_; lean_object* v_hypotheses_1291_; uint8_t v_didChange_1292_; lean_object* v_eprBvProblem_1293_; lean_object* v___x_1295_; uint8_t v_isShared_1296_; uint8_t v_isSharedCheck_1341_; 
v___x_1283_ = lean_st_ref_put(v_a_842_, v___x_1282_);
v___x_1284_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8);
v___x_1285_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10);
v___x_1286_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_1286_, 0, v___x_1278_);
lean_ctor_set(v___x_1286_, 1, v___x_1284_);
lean_ctor_set(v___x_1286_, 2, v___x_1253_);
lean_ctor_set(v___x_1286_, 3, v___x_1210_);
lean_ctor_set(v___x_1286_, 4, v___x_1285_);
lean_ctor_set_uint8(v___x_1286_, sizeof(void*)*5, v___x_1226_);
v___x_1287_ = lean_st_mk_ref(v___x_1286_);
v___x_1288_ = lean_st_ref_take(v___x_1287_);
v_typeAnalysis_1289_ = lean_ctor_get(v___x_1288_, 1);
v_target_1290_ = lean_ctor_get(v___x_1288_, 2);
v_hypotheses_1291_ = lean_ctor_get(v___x_1288_, 3);
v_didChange_1292_ = lean_ctor_get_uint8(v___x_1288_, sizeof(void*)*5);
v_eprBvProblem_1293_ = lean_ctor_get(v___x_1288_, 4);
v_isSharedCheck_1341_ = !lean_is_exclusive(v___x_1288_);
if (v_isSharedCheck_1341_ == 0)
{
lean_object* v_unused_1342_; 
v_unused_1342_ = lean_ctor_get(v___x_1288_, 0);
lean_dec(v_unused_1342_);
v___x_1295_ = v___x_1288_;
v_isShared_1296_ = v_isSharedCheck_1341_;
goto v_resetjp_1294_;
}
else
{
lean_inc(v_eprBvProblem_1293_);
lean_inc(v_hypotheses_1291_);
lean_inc(v_target_1290_);
lean_inc(v_typeAnalysis_1289_);
lean_dec(v___x_1288_);
v___x_1295_ = lean_box(0);
v_isShared_1296_ = v_isSharedCheck_1341_;
goto v_resetjp_1294_;
}
v_resetjp_1294_:
{
lean_object* v___x_1298_; 
if (v_isShared_1296_ == 0)
{
lean_ctor_set(v___x_1295_, 0, v_preprocessCaches_1273_);
v___x_1298_ = v___x_1295_;
goto v_reusejp_1297_;
}
else
{
lean_object* v_reuseFailAlloc_1340_; 
v_reuseFailAlloc_1340_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1340_, 0, v_preprocessCaches_1273_);
lean_ctor_set(v_reuseFailAlloc_1340_, 1, v_typeAnalysis_1289_);
lean_ctor_set(v_reuseFailAlloc_1340_, 2, v_target_1290_);
lean_ctor_set(v_reuseFailAlloc_1340_, 3, v_hypotheses_1291_);
lean_ctor_set(v_reuseFailAlloc_1340_, 4, v_eprBvProblem_1293_);
lean_ctor_set_uint8(v_reuseFailAlloc_1340_, sizeof(void*)*5, v_didChange_1292_);
v___x_1298_ = v_reuseFailAlloc_1340_;
goto v_reusejp_1297_;
}
v_reusejp_1297_:
{
lean_object* v___x_1299_; lean_object* v___x_1300_; 
v___x_1299_ = lean_st_ref_put(v___x_1287_, v___x_1298_);
v___x_1300_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize(v___x_1252_, v___x_1258_, v___x_1287_, v_a_846_, v_a_847_, v_a_848_, v_a_849_, v_a_850_, v_a_851_, v_a_852_, v_a_853_, v_a_854_);
lean_dec_ref(v___x_1258_);
lean_dec_ref(v___x_1252_);
if (lean_obj_tag(v___x_1300_) == 0)
{
lean_object* v_a_1301_; lean_object* v___x_1302_; lean_object* v_hypotheses_1303_; lean_object* v___x_1304_; lean_object* v_caches_1305_; lean_object* v___x_1306_; lean_object* v_theoryState_1307_; lean_object* v_satExpr_1308_; lean_object* v_hypQueue_1309_; lean_object* v_usedHyps_1310_; uint8_t v_didChange_1311_; lean_object* v_solverTimeBudgetMs_1312_; lean_object* v_roundBudget_1313_; lean_object* v___x_1315_; uint8_t v_isShared_1316_; uint8_t v_isSharedCheck_1338_; 
v_a_1301_ = lean_ctor_get(v___x_1300_, 0);
lean_inc(v_a_1301_);
lean_dec_ref_known(v___x_1300_, 1);
v___x_1302_ = lean_st_ref_get(v___x_1287_);
v_hypotheses_1303_ = lean_ctor_get(v___x_1302_, 3);
lean_inc_ref(v_hypotheses_1303_);
lean_dec(v___x_1302_);
v___x_1304_ = lean_st_ref_get(v___x_1287_);
lean_dec(v___x_1287_);
v_caches_1305_ = lean_ctor_get(v___x_1304_, 0);
lean_inc_ref(v_caches_1305_);
lean_dec(v___x_1304_);
v___x_1306_ = lean_st_ref_take(v_a_842_);
v_theoryState_1307_ = lean_ctor_get(v___x_1306_, 3);
v_satExpr_1308_ = lean_ctor_get(v___x_1306_, 0);
v_hypQueue_1309_ = lean_ctor_get(v___x_1306_, 1);
v_usedHyps_1310_ = lean_ctor_get(v___x_1306_, 2);
v_didChange_1311_ = lean_ctor_get_uint8(v___x_1306_, sizeof(void*)*6);
v_solverTimeBudgetMs_1312_ = lean_ctor_get(v___x_1306_, 4);
v_roundBudget_1313_ = lean_ctor_get(v___x_1306_, 5);
v_isSharedCheck_1338_ = !lean_is_exclusive(v___x_1306_);
if (v_isSharedCheck_1338_ == 0)
{
v___x_1315_ = v___x_1306_;
v_isShared_1316_ = v_isSharedCheck_1338_;
goto v_resetjp_1314_;
}
else
{
lean_inc(v_roundBudget_1313_);
lean_inc(v_solverTimeBudgetMs_1312_);
lean_inc(v_theoryState_1307_);
lean_inc(v_usedHyps_1310_);
lean_inc(v_hypQueue_1309_);
lean_inc(v_satExpr_1308_);
lean_dec(v___x_1306_);
v___x_1315_ = lean_box(0);
v_isShared_1316_ = v_isSharedCheck_1338_;
goto v_resetjp_1314_;
}
v_resetjp_1314_:
{
lean_object* v_funState_1317_; lean_object* v_bitvecState_1318_; lean_object* v_eprState_1319_; lean_object* v_satSolver_1320_; lean_object* v___x_1322_; uint8_t v_isShared_1323_; uint8_t v_isSharedCheck_1336_; 
v_funState_1317_ = lean_ctor_get(v_theoryState_1307_, 0);
v_bitvecState_1318_ = lean_ctor_get(v_theoryState_1307_, 1);
v_eprState_1319_ = lean_ctor_get(v_theoryState_1307_, 2);
v_satSolver_1320_ = lean_ctor_get(v_theoryState_1307_, 4);
v_isSharedCheck_1336_ = !lean_is_exclusive(v_theoryState_1307_);
if (v_isSharedCheck_1336_ == 0)
{
lean_object* v_unused_1337_; 
v_unused_1337_ = lean_ctor_get(v_theoryState_1307_, 3);
lean_dec(v_unused_1337_);
v___x_1322_ = v_theoryState_1307_;
v_isShared_1323_ = v_isSharedCheck_1336_;
goto v_resetjp_1321_;
}
else
{
lean_inc(v_satSolver_1320_);
lean_inc(v_eprState_1319_);
lean_inc(v_bitvecState_1318_);
lean_inc(v_funState_1317_);
lean_dec(v_theoryState_1307_);
v___x_1322_ = lean_box(0);
v_isShared_1323_ = v_isSharedCheck_1336_;
goto v_resetjp_1321_;
}
v_resetjp_1321_:
{
lean_object* v___x_1325_; 
if (v_isShared_1323_ == 0)
{
lean_ctor_set(v___x_1322_, 3, v_caches_1305_);
v___x_1325_ = v___x_1322_;
goto v_reusejp_1324_;
}
else
{
lean_object* v_reuseFailAlloc_1335_; 
v_reuseFailAlloc_1335_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1335_, 0, v_funState_1317_);
lean_ctor_set(v_reuseFailAlloc_1335_, 1, v_bitvecState_1318_);
lean_ctor_set(v_reuseFailAlloc_1335_, 2, v_eprState_1319_);
lean_ctor_set(v_reuseFailAlloc_1335_, 3, v_caches_1305_);
lean_ctor_set(v_reuseFailAlloc_1335_, 4, v_satSolver_1320_);
v___x_1325_ = v_reuseFailAlloc_1335_;
goto v_reusejp_1324_;
}
v_reusejp_1324_:
{
lean_object* v___x_1327_; 
if (v_isShared_1316_ == 0)
{
lean_ctor_set(v___x_1315_, 3, v___x_1325_);
v___x_1327_ = v___x_1315_;
goto v_reusejp_1326_;
}
else
{
lean_object* v_reuseFailAlloc_1334_; 
v_reuseFailAlloc_1334_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1334_, 0, v_satExpr_1308_);
lean_ctor_set(v_reuseFailAlloc_1334_, 1, v_hypQueue_1309_);
lean_ctor_set(v_reuseFailAlloc_1334_, 2, v_usedHyps_1310_);
lean_ctor_set(v_reuseFailAlloc_1334_, 3, v___x_1325_);
lean_ctor_set(v_reuseFailAlloc_1334_, 4, v_solverTimeBudgetMs_1312_);
lean_ctor_set(v_reuseFailAlloc_1334_, 5, v_roundBudget_1313_);
lean_ctor_set_uint8(v_reuseFailAlloc_1334_, sizeof(void*)*6, v_didChange_1311_);
v___x_1327_ = v_reuseFailAlloc_1334_;
goto v_reusejp_1326_;
}
v_reusejp_1326_:
{
lean_object* v___x_1328_; uint8_t v___x_1329_; 
v___x_1328_ = lean_st_ref_put(v_a_842_, v___x_1327_);
v___x_1329_ = lean_unbox(v_a_1301_);
lean_dec(v_a_1301_);
if (v___x_1329_ == 0)
{
lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; 
v___x_1330_ = l_Array_append___redArg(v___x_1224_, v_hypotheses_1303_);
lean_dec_ref(v_hypotheses_1303_);
v___x_1331_ = lean_box(0);
v___x_1332_ = l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0(v___x_1331_, v___x_1330_, v_a_841_, v_a_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_, v_a_849_, v_a_850_, v_a_851_, v_a_852_, v_a_853_, v_a_854_);
lean_dec_ref(v___x_1330_);
v___y_1153_ = v___x_1197_;
v___y_1154_ = v_a_1191_;
v___y_1155_ = v___x_1332_;
goto v___jp_1152_;
}
else
{
uint8_t v___x_1333_; 
lean_dec_ref(v_hypotheses_1303_);
lean_dec_ref(v___x_1224_);
v___x_1333_ = 0;
v___y_1147_ = v___x_1197_;
v___y_1148_ = v_a_1191_;
v_a_1149_ = v___x_1333_;
goto v___jp_1146_;
}
}
}
}
}
}
else
{
lean_object* v_a_1339_; 
lean_dec(v___x_1287_);
lean_dec_ref(v___x_1224_);
v_a_1339_ = lean_ctor_get(v___x_1300_, 0);
lean_inc(v_a_1339_);
lean_dec_ref_known(v___x_1300_, 1);
v___y_1142_ = v___x_1197_;
v___y_1143_ = v_a_1191_;
v_a_1144_ = v_a_1339_;
goto v___jp_1141_;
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
}
else
{
lean_object* v___x_1350_; lean_object* v___x_1351_; 
lean_dec(v_snd_1222_);
lean_del_object(v___x_1193_);
v___x_1350_ = lean_box(0);
v___x_1351_ = l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0(v___x_1350_, v___x_1224_, v_a_841_, v_a_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_, v_a_849_, v_a_850_, v_a_851_, v_a_852_, v_a_853_, v_a_854_);
lean_dec_ref(v___x_1224_);
v___y_1153_ = v___x_1197_;
v___y_1154_ = v_a_1191_;
v___y_1155_ = v___x_1351_;
goto v___jp_1152_;
}
}
else
{
uint8_t v___x_1352_; 
lean_dec_ref(v_hypQueue_1200_);
lean_del_object(v___x_1193_);
v___x_1352_ = 2;
v___y_1147_ = v___x_1197_;
v___y_1148_ = v_a_1191_;
v_a_1149_ = v___x_1352_;
goto v___jp_1146_;
}
}
}
}
else
{
lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v_satExpr_1357_; lean_object* v_hypQueue_1358_; lean_object* v_usedHyps_1359_; uint8_t v_didChange_1360_; lean_object* v_theoryState_1361_; lean_object* v_solverTimeBudgetMs_1362_; lean_object* v_roundBudget_1363_; lean_object* v___x_1365_; uint8_t v_isShared_1366_; uint8_t v_isSharedCheck_1512_; 
v___x_1355_ = lean_io_get_num_heartbeats();
v___x_1356_ = lean_st_ref_take(v_a_842_);
v_satExpr_1357_ = lean_ctor_get(v___x_1356_, 0);
v_hypQueue_1358_ = lean_ctor_get(v___x_1356_, 1);
v_usedHyps_1359_ = lean_ctor_get(v___x_1356_, 2);
v_didChange_1360_ = lean_ctor_get_uint8(v___x_1356_, sizeof(void*)*6);
v_theoryState_1361_ = lean_ctor_get(v___x_1356_, 3);
v_solverTimeBudgetMs_1362_ = lean_ctor_get(v___x_1356_, 4);
v_roundBudget_1363_ = lean_ctor_get(v___x_1356_, 5);
v_isSharedCheck_1512_ = !lean_is_exclusive(v___x_1356_);
if (v_isSharedCheck_1512_ == 0)
{
v___x_1365_ = v___x_1356_;
v_isShared_1366_ = v_isSharedCheck_1512_;
goto v_resetjp_1364_;
}
else
{
lean_inc(v_roundBudget_1363_);
lean_inc(v_solverTimeBudgetMs_1362_);
lean_inc(v_theoryState_1361_);
lean_inc(v_usedHyps_1359_);
lean_inc(v_hypQueue_1358_);
lean_inc(v_satExpr_1357_);
lean_dec(v___x_1356_);
v___x_1365_ = lean_box(0);
v_isShared_1366_ = v_isSharedCheck_1512_;
goto v_resetjp_1364_;
}
v_resetjp_1364_:
{
lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1371_; 
v___x_1367_ = lean_unsigned_to_nat(0u);
v___x_1368_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__0));
v___x_1369_ = l_Array_append___redArg(v_usedHyps_1359_, v_hypQueue_1358_);
if (v_isShared_1366_ == 0)
{
lean_ctor_set(v___x_1365_, 2, v___x_1369_);
lean_ctor_set(v___x_1365_, 1, v___x_1368_);
v___x_1371_ = v___x_1365_;
goto v_reusejp_1370_;
}
else
{
lean_object* v_reuseFailAlloc_1511_; 
v_reuseFailAlloc_1511_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1511_, 0, v_satExpr_1357_);
lean_ctor_set(v_reuseFailAlloc_1511_, 1, v___x_1368_);
lean_ctor_set(v_reuseFailAlloc_1511_, 2, v___x_1369_);
lean_ctor_set(v_reuseFailAlloc_1511_, 3, v_theoryState_1361_);
lean_ctor_set(v_reuseFailAlloc_1511_, 4, v_solverTimeBudgetMs_1362_);
lean_ctor_set(v_reuseFailAlloc_1511_, 5, v_roundBudget_1363_);
lean_ctor_set_uint8(v_reuseFailAlloc_1511_, sizeof(void*)*6, v_didChange_1360_);
v___x_1371_ = v_reuseFailAlloc_1511_;
goto v_reusejp_1370_;
}
v_reusejp_1370_:
{
lean_object* v___x_1372_; lean_object* v___x_1373_; uint8_t v___x_1374_; 
v___x_1372_ = lean_st_ref_put(v_a_842_, v___x_1371_);
v___x_1373_ = lean_array_get_size(v_hypQueue_1358_);
v___x_1374_ = lean_nat_dec_eq(v___x_1373_, v___x_1367_);
if (v___x_1374_ == 0)
{
lean_object* v___x_1375_; size_t v_sz_1376_; size_t v___x_1377_; lean_object* v___x_1378_; lean_object* v_fst_1379_; lean_object* v_snd_1380_; size_t v_sz_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; uint8_t v___x_1384_; 
v___x_1375_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__1));
v_sz_1376_ = lean_array_size(v_hypQueue_1358_);
v___x_1377_ = ((size_t)0ULL);
v___x_1378_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__3(v_hypQueue_1358_, v_sz_1376_, v___x_1377_, v___x_1375_);
lean_dec_ref(v_hypQueue_1358_);
v_fst_1379_ = lean_ctor_get(v___x_1378_, 0);
lean_inc(v_fst_1379_);
v_snd_1380_ = lean_ctor_get(v___x_1378_, 1);
lean_inc(v_snd_1380_);
lean_dec_ref(v___x_1378_);
v_sz_1381_ = lean_array_size(v_fst_1379_);
v___x_1382_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__4(v_sz_1381_, v___x_1377_, v_fst_1379_);
v___x_1383_ = lean_array_get_size(v_snd_1380_);
v___x_1384_ = lean_nat_dec_eq(v___x_1383_, v___x_1367_);
if (v___x_1384_ == 0)
{
lean_object* v_goal_1385_; lean_object* v_tacticContext_1386_; lean_object* v___x_1387_; lean_object* v_config_1388_; lean_object* v_mode_1389_; lean_object* v_timeout_1390_; uint8_t v_trimProofs_1391_; uint8_t v_binaryProofs_1392_; uint8_t v_acNf_1393_; uint8_t v_andFlattening_1394_; uint8_t v_embeddedConstraintSubst_1395_; uint8_t v_graphviz_1396_; lean_object* v_maxSteps_1397_; uint8_t v_solverMode_1398_; uint8_t v_uf_1399_; lean_object* v_cegarRounds_1400_; uint8_t v_eprSymBreak_1401_; uint8_t v_eprProjections_1402_; uint8_t v_eprRepairStratification_1403_; lean_object* v___x_1405_; uint8_t v_isShared_1406_; uint8_t v_isSharedCheck_1507_; 
v_goal_1385_ = lean_ctor_get(v_a_841_, 0);
v_tacticContext_1386_ = lean_ctor_get(v_a_841_, 2);
lean_inc_ref(v_tacticContext_1386_);
v___x_1387_ = l_Lean_Meta_Tactic_BVDecide_TacticContext_preProcessContext(v_tacticContext_1386_);
v_config_1388_ = lean_ctor_get(v___x_1387_, 0);
lean_inc_ref(v_config_1388_);
v_mode_1389_ = lean_ctor_get(v___x_1387_, 1);
lean_inc(v_mode_1389_);
lean_dec_ref(v___x_1387_);
v_timeout_1390_ = lean_ctor_get(v_config_1388_, 0);
v_trimProofs_1391_ = lean_ctor_get_uint8(v_config_1388_, sizeof(void*)*3);
v_binaryProofs_1392_ = lean_ctor_get_uint8(v_config_1388_, sizeof(void*)*3 + 1);
v_acNf_1393_ = lean_ctor_get_uint8(v_config_1388_, sizeof(void*)*3 + 2);
v_andFlattening_1394_ = lean_ctor_get_uint8(v_config_1388_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_1395_ = lean_ctor_get_uint8(v_config_1388_, sizeof(void*)*3 + 4);
v_graphviz_1396_ = lean_ctor_get_uint8(v_config_1388_, sizeof(void*)*3 + 8);
v_maxSteps_1397_ = lean_ctor_get(v_config_1388_, 1);
v_solverMode_1398_ = lean_ctor_get_uint8(v_config_1388_, sizeof(void*)*3 + 10);
v_uf_1399_ = lean_ctor_get_uint8(v_config_1388_, sizeof(void*)*3 + 11);
v_cegarRounds_1400_ = lean_ctor_get(v_config_1388_, 2);
v_eprSymBreak_1401_ = lean_ctor_get_uint8(v_config_1388_, sizeof(void*)*3 + 13);
v_eprProjections_1402_ = lean_ctor_get_uint8(v_config_1388_, sizeof(void*)*3 + 14);
v_eprRepairStratification_1403_ = lean_ctor_get_uint8(v_config_1388_, sizeof(void*)*3 + 15);
v_isSharedCheck_1507_ = !lean_is_exclusive(v_config_1388_);
if (v_isSharedCheck_1507_ == 0)
{
v___x_1405_ = v_config_1388_;
v_isShared_1406_ = v_isSharedCheck_1507_;
goto v_resetjp_1404_;
}
else
{
lean_inc(v_cegarRounds_1400_);
lean_inc(v_maxSteps_1397_);
lean_inc(v_timeout_1390_);
lean_dec(v_config_1388_);
v___x_1405_ = lean_box(0);
v_isShared_1406_ = v_isSharedCheck_1507_;
goto v_resetjp_1404_;
}
v_resetjp_1404_:
{
size_t v_sz_1407_; lean_object* v___x_1408_; lean_object* v___x_1410_; 
v_sz_1407_ = lean_array_size(v_snd_1380_);
v___x_1408_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__4(v_sz_1407_, v___x_1377_, v_snd_1380_);
if (v_isShared_1194_ == 0)
{
lean_ctor_set_tag(v___x_1193_, 1);
lean_ctor_set(v___x_1193_, 0, v___x_1408_);
v___x_1410_ = v___x_1193_;
goto v_reusejp_1409_;
}
else
{
lean_object* v_reuseFailAlloc_1506_; 
v_reuseFailAlloc_1506_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1506_, 0, v___x_1408_);
v___x_1410_ = v_reuseFailAlloc_1506_;
goto v_reusejp_1409_;
}
v_reusejp_1409_:
{
lean_object* v___x_1411_; lean_object* v___x_1413_; 
lean_inc(v_goal_1385_);
v___x_1411_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1411_, 0, v_goal_1385_);
if (v_isShared_1406_ == 0)
{
v___x_1413_ = v___x_1405_;
goto v_reusejp_1412_;
}
else
{
lean_object* v_reuseFailAlloc_1505_; 
v_reuseFailAlloc_1505_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_1505_, 0, v_timeout_1390_);
lean_ctor_set(v_reuseFailAlloc_1505_, 1, v_maxSteps_1397_);
lean_ctor_set(v_reuseFailAlloc_1505_, 2, v_cegarRounds_1400_);
lean_ctor_set_uint8(v_reuseFailAlloc_1505_, sizeof(void*)*3, v_trimProofs_1391_);
lean_ctor_set_uint8(v_reuseFailAlloc_1505_, sizeof(void*)*3 + 1, v_binaryProofs_1392_);
lean_ctor_set_uint8(v_reuseFailAlloc_1505_, sizeof(void*)*3 + 2, v_acNf_1393_);
lean_ctor_set_uint8(v_reuseFailAlloc_1505_, sizeof(void*)*3 + 3, v_andFlattening_1394_);
lean_ctor_set_uint8(v_reuseFailAlloc_1505_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_1395_);
lean_ctor_set_uint8(v_reuseFailAlloc_1505_, sizeof(void*)*3 + 8, v_graphviz_1396_);
lean_ctor_set_uint8(v_reuseFailAlloc_1505_, sizeof(void*)*3 + 10, v_solverMode_1398_);
lean_ctor_set_uint8(v_reuseFailAlloc_1505_, sizeof(void*)*3 + 11, v_uf_1399_);
lean_ctor_set_uint8(v_reuseFailAlloc_1505_, sizeof(void*)*3 + 13, v_eprSymBreak_1401_);
lean_ctor_set_uint8(v_reuseFailAlloc_1505_, sizeof(void*)*3 + 14, v_eprProjections_1402_);
lean_ctor_set_uint8(v_reuseFailAlloc_1505_, sizeof(void*)*3 + 15, v_eprRepairStratification_1403_);
v___x_1413_ = v_reuseFailAlloc_1505_;
goto v_reusejp_1412_;
}
v_reusejp_1412_:
{
lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v_theoryState_1418_; lean_object* v_satExpr_1419_; lean_object* v_hypQueue_1420_; lean_object* v_usedHyps_1421_; uint8_t v_didChange_1422_; lean_object* v_solverTimeBudgetMs_1423_; lean_object* v_roundBudget_1424_; lean_object* v___x_1426_; uint8_t v_isShared_1427_; uint8_t v_isSharedCheck_1504_; 
lean_ctor_set_uint8(v___x_1413_, sizeof(void*)*3 + 5, v___x_1384_);
lean_ctor_set_uint8(v___x_1413_, sizeof(void*)*3 + 6, v___x_1384_);
lean_ctor_set_uint8(v___x_1413_, sizeof(void*)*3 + 7, v___x_1384_);
lean_ctor_set_uint8(v___x_1413_, sizeof(void*)*3 + 9, v___x_1384_);
lean_ctor_set_uint8(v___x_1413_, sizeof(void*)*3 + 12, v___x_1384_);
v___x_1414_ = lean_box(v___x_1196_);
v___x_1415_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1415_, 0, v___x_1414_);
v___x_1416_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessContext_new(v_mode_1389_, v___x_1413_, v___x_1415_);
lean_dec_ref_known(v___x_1415_, 1);
v___x_1417_ = lean_st_ref_take(v_a_842_);
v_theoryState_1418_ = lean_ctor_get(v___x_1417_, 3);
v_satExpr_1419_ = lean_ctor_get(v___x_1417_, 0);
v_hypQueue_1420_ = lean_ctor_get(v___x_1417_, 1);
v_usedHyps_1421_ = lean_ctor_get(v___x_1417_, 2);
v_didChange_1422_ = lean_ctor_get_uint8(v___x_1417_, sizeof(void*)*6);
v_solverTimeBudgetMs_1423_ = lean_ctor_get(v___x_1417_, 4);
v_roundBudget_1424_ = lean_ctor_get(v___x_1417_, 5);
v_isSharedCheck_1504_ = !lean_is_exclusive(v___x_1417_);
if (v_isSharedCheck_1504_ == 0)
{
v___x_1426_ = v___x_1417_;
v_isShared_1427_ = v_isSharedCheck_1504_;
goto v_resetjp_1425_;
}
else
{
lean_inc(v_roundBudget_1424_);
lean_inc(v_solverTimeBudgetMs_1423_);
lean_inc(v_theoryState_1418_);
lean_inc(v_usedHyps_1421_);
lean_inc(v_hypQueue_1420_);
lean_inc(v_satExpr_1419_);
lean_dec(v___x_1417_);
v___x_1426_ = lean_box(0);
v_isShared_1427_ = v_isSharedCheck_1504_;
goto v_resetjp_1425_;
}
v_resetjp_1425_:
{
lean_object* v_funState_1428_; lean_object* v_bitvecState_1429_; lean_object* v_eprState_1430_; lean_object* v_preprocessCaches_1431_; lean_object* v_satSolver_1432_; lean_object* v___x_1434_; uint8_t v_isShared_1435_; uint8_t v_isSharedCheck_1503_; 
v_funState_1428_ = lean_ctor_get(v_theoryState_1418_, 0);
v_bitvecState_1429_ = lean_ctor_get(v_theoryState_1418_, 1);
v_eprState_1430_ = lean_ctor_get(v_theoryState_1418_, 2);
v_preprocessCaches_1431_ = lean_ctor_get(v_theoryState_1418_, 3);
v_satSolver_1432_ = lean_ctor_get(v_theoryState_1418_, 4);
v_isSharedCheck_1503_ = !lean_is_exclusive(v_theoryState_1418_);
if (v_isSharedCheck_1503_ == 0)
{
v___x_1434_ = v_theoryState_1418_;
v_isShared_1435_ = v_isSharedCheck_1503_;
goto v_resetjp_1433_;
}
else
{
lean_inc(v_satSolver_1432_);
lean_inc(v_preprocessCaches_1431_);
lean_inc(v_eprState_1430_);
lean_inc(v_bitvecState_1429_);
lean_inc(v_funState_1428_);
lean_dec(v_theoryState_1418_);
v___x_1434_ = lean_box(0);
v_isShared_1435_ = v_isSharedCheck_1503_;
goto v_resetjp_1433_;
}
v_resetjp_1433_:
{
lean_object* v___x_1436_; lean_object* v___x_1438_; 
v___x_1436_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5);
if (v_isShared_1435_ == 0)
{
lean_ctor_set(v___x_1434_, 3, v___x_1436_);
v___x_1438_ = v___x_1434_;
goto v_reusejp_1437_;
}
else
{
lean_object* v_reuseFailAlloc_1502_; 
v_reuseFailAlloc_1502_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1502_, 0, v_funState_1428_);
lean_ctor_set(v_reuseFailAlloc_1502_, 1, v_bitvecState_1429_);
lean_ctor_set(v_reuseFailAlloc_1502_, 2, v_eprState_1430_);
lean_ctor_set(v_reuseFailAlloc_1502_, 3, v___x_1436_);
lean_ctor_set(v_reuseFailAlloc_1502_, 4, v_satSolver_1432_);
v___x_1438_ = v_reuseFailAlloc_1502_;
goto v_reusejp_1437_;
}
v_reusejp_1437_:
{
lean_object* v___x_1440_; 
if (v_isShared_1427_ == 0)
{
lean_ctor_set(v___x_1426_, 3, v___x_1438_);
v___x_1440_ = v___x_1426_;
goto v_reusejp_1439_;
}
else
{
lean_object* v_reuseFailAlloc_1501_; 
v_reuseFailAlloc_1501_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1501_, 0, v_satExpr_1419_);
lean_ctor_set(v_reuseFailAlloc_1501_, 1, v_hypQueue_1420_);
lean_ctor_set(v_reuseFailAlloc_1501_, 2, v_usedHyps_1421_);
lean_ctor_set(v_reuseFailAlloc_1501_, 3, v___x_1438_);
lean_ctor_set(v_reuseFailAlloc_1501_, 4, v_solverTimeBudgetMs_1423_);
lean_ctor_set(v_reuseFailAlloc_1501_, 5, v_roundBudget_1424_);
lean_ctor_set_uint8(v_reuseFailAlloc_1501_, sizeof(void*)*6, v_didChange_1422_);
v___x_1440_ = v_reuseFailAlloc_1501_;
goto v_reusejp_1439_;
}
v_reusejp_1439_:
{
lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v_typeAnalysis_1447_; lean_object* v_target_1448_; lean_object* v_hypotheses_1449_; uint8_t v_didChange_1450_; lean_object* v_eprBvProblem_1451_; lean_object* v___x_1453_; uint8_t v_isShared_1454_; uint8_t v_isSharedCheck_1499_; 
v___x_1441_ = lean_st_ref_put(v_a_842_, v___x_1440_);
v___x_1442_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8);
v___x_1443_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10);
v___x_1444_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_1444_, 0, v___x_1436_);
lean_ctor_set(v___x_1444_, 1, v___x_1442_);
lean_ctor_set(v___x_1444_, 2, v___x_1411_);
lean_ctor_set(v___x_1444_, 3, v___x_1368_);
lean_ctor_set(v___x_1444_, 4, v___x_1443_);
lean_ctor_set_uint8(v___x_1444_, sizeof(void*)*5, v___x_1384_);
v___x_1445_ = lean_st_mk_ref(v___x_1444_);
v___x_1446_ = lean_st_ref_take(v___x_1445_);
v_typeAnalysis_1447_ = lean_ctor_get(v___x_1446_, 1);
v_target_1448_ = lean_ctor_get(v___x_1446_, 2);
v_hypotheses_1449_ = lean_ctor_get(v___x_1446_, 3);
v_didChange_1450_ = lean_ctor_get_uint8(v___x_1446_, sizeof(void*)*5);
v_eprBvProblem_1451_ = lean_ctor_get(v___x_1446_, 4);
v_isSharedCheck_1499_ = !lean_is_exclusive(v___x_1446_);
if (v_isSharedCheck_1499_ == 0)
{
lean_object* v_unused_1500_; 
v_unused_1500_ = lean_ctor_get(v___x_1446_, 0);
lean_dec(v_unused_1500_);
v___x_1453_ = v___x_1446_;
v_isShared_1454_ = v_isSharedCheck_1499_;
goto v_resetjp_1452_;
}
else
{
lean_inc(v_eprBvProblem_1451_);
lean_inc(v_hypotheses_1449_);
lean_inc(v_target_1448_);
lean_inc(v_typeAnalysis_1447_);
lean_dec(v___x_1446_);
v___x_1453_ = lean_box(0);
v_isShared_1454_ = v_isSharedCheck_1499_;
goto v_resetjp_1452_;
}
v_resetjp_1452_:
{
lean_object* v___x_1456_; 
if (v_isShared_1454_ == 0)
{
lean_ctor_set(v___x_1453_, 0, v_preprocessCaches_1431_);
v___x_1456_ = v___x_1453_;
goto v_reusejp_1455_;
}
else
{
lean_object* v_reuseFailAlloc_1498_; 
v_reuseFailAlloc_1498_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1498_, 0, v_preprocessCaches_1431_);
lean_ctor_set(v_reuseFailAlloc_1498_, 1, v_typeAnalysis_1447_);
lean_ctor_set(v_reuseFailAlloc_1498_, 2, v_target_1448_);
lean_ctor_set(v_reuseFailAlloc_1498_, 3, v_hypotheses_1449_);
lean_ctor_set(v_reuseFailAlloc_1498_, 4, v_eprBvProblem_1451_);
lean_ctor_set_uint8(v_reuseFailAlloc_1498_, sizeof(void*)*5, v_didChange_1450_);
v___x_1456_ = v_reuseFailAlloc_1498_;
goto v_reusejp_1455_;
}
v_reusejp_1455_:
{
lean_object* v___x_1457_; lean_object* v___x_1458_; 
v___x_1457_ = lean_st_ref_put(v___x_1445_, v___x_1456_);
v___x_1458_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize(v___x_1410_, v___x_1416_, v___x_1445_, v_a_846_, v_a_847_, v_a_848_, v_a_849_, v_a_850_, v_a_851_, v_a_852_, v_a_853_, v_a_854_);
lean_dec_ref(v___x_1416_);
lean_dec_ref(v___x_1410_);
if (lean_obj_tag(v___x_1458_) == 0)
{
lean_object* v_a_1459_; lean_object* v___x_1460_; lean_object* v_hypotheses_1461_; lean_object* v___x_1462_; lean_object* v_caches_1463_; lean_object* v___x_1464_; lean_object* v_theoryState_1465_; lean_object* v_satExpr_1466_; lean_object* v_hypQueue_1467_; lean_object* v_usedHyps_1468_; uint8_t v_didChange_1469_; lean_object* v_solverTimeBudgetMs_1470_; lean_object* v_roundBudget_1471_; lean_object* v___x_1473_; uint8_t v_isShared_1474_; uint8_t v_isSharedCheck_1496_; 
v_a_1459_ = lean_ctor_get(v___x_1458_, 0);
lean_inc(v_a_1459_);
lean_dec_ref_known(v___x_1458_, 1);
v___x_1460_ = lean_st_ref_get(v___x_1445_);
v_hypotheses_1461_ = lean_ctor_get(v___x_1460_, 3);
lean_inc_ref(v_hypotheses_1461_);
lean_dec(v___x_1460_);
v___x_1462_ = lean_st_ref_get(v___x_1445_);
lean_dec(v___x_1445_);
v_caches_1463_ = lean_ctor_get(v___x_1462_, 0);
lean_inc_ref(v_caches_1463_);
lean_dec(v___x_1462_);
v___x_1464_ = lean_st_ref_take(v_a_842_);
v_theoryState_1465_ = lean_ctor_get(v___x_1464_, 3);
v_satExpr_1466_ = lean_ctor_get(v___x_1464_, 0);
v_hypQueue_1467_ = lean_ctor_get(v___x_1464_, 1);
v_usedHyps_1468_ = lean_ctor_get(v___x_1464_, 2);
v_didChange_1469_ = lean_ctor_get_uint8(v___x_1464_, sizeof(void*)*6);
v_solverTimeBudgetMs_1470_ = lean_ctor_get(v___x_1464_, 4);
v_roundBudget_1471_ = lean_ctor_get(v___x_1464_, 5);
v_isSharedCheck_1496_ = !lean_is_exclusive(v___x_1464_);
if (v_isSharedCheck_1496_ == 0)
{
v___x_1473_ = v___x_1464_;
v_isShared_1474_ = v_isSharedCheck_1496_;
goto v_resetjp_1472_;
}
else
{
lean_inc(v_roundBudget_1471_);
lean_inc(v_solverTimeBudgetMs_1470_);
lean_inc(v_theoryState_1465_);
lean_inc(v_usedHyps_1468_);
lean_inc(v_hypQueue_1467_);
lean_inc(v_satExpr_1466_);
lean_dec(v___x_1464_);
v___x_1473_ = lean_box(0);
v_isShared_1474_ = v_isSharedCheck_1496_;
goto v_resetjp_1472_;
}
v_resetjp_1472_:
{
lean_object* v_funState_1475_; lean_object* v_bitvecState_1476_; lean_object* v_eprState_1477_; lean_object* v_satSolver_1478_; lean_object* v___x_1480_; uint8_t v_isShared_1481_; uint8_t v_isSharedCheck_1494_; 
v_funState_1475_ = lean_ctor_get(v_theoryState_1465_, 0);
v_bitvecState_1476_ = lean_ctor_get(v_theoryState_1465_, 1);
v_eprState_1477_ = lean_ctor_get(v_theoryState_1465_, 2);
v_satSolver_1478_ = lean_ctor_get(v_theoryState_1465_, 4);
v_isSharedCheck_1494_ = !lean_is_exclusive(v_theoryState_1465_);
if (v_isSharedCheck_1494_ == 0)
{
lean_object* v_unused_1495_; 
v_unused_1495_ = lean_ctor_get(v_theoryState_1465_, 3);
lean_dec(v_unused_1495_);
v___x_1480_ = v_theoryState_1465_;
v_isShared_1481_ = v_isSharedCheck_1494_;
goto v_resetjp_1479_;
}
else
{
lean_inc(v_satSolver_1478_);
lean_inc(v_eprState_1477_);
lean_inc(v_bitvecState_1476_);
lean_inc(v_funState_1475_);
lean_dec(v_theoryState_1465_);
v___x_1480_ = lean_box(0);
v_isShared_1481_ = v_isSharedCheck_1494_;
goto v_resetjp_1479_;
}
v_resetjp_1479_:
{
lean_object* v___x_1483_; 
if (v_isShared_1481_ == 0)
{
lean_ctor_set(v___x_1480_, 3, v_caches_1463_);
v___x_1483_ = v___x_1480_;
goto v_reusejp_1482_;
}
else
{
lean_object* v_reuseFailAlloc_1493_; 
v_reuseFailAlloc_1493_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1493_, 0, v_funState_1475_);
lean_ctor_set(v_reuseFailAlloc_1493_, 1, v_bitvecState_1476_);
lean_ctor_set(v_reuseFailAlloc_1493_, 2, v_eprState_1477_);
lean_ctor_set(v_reuseFailAlloc_1493_, 3, v_caches_1463_);
lean_ctor_set(v_reuseFailAlloc_1493_, 4, v_satSolver_1478_);
v___x_1483_ = v_reuseFailAlloc_1493_;
goto v_reusejp_1482_;
}
v_reusejp_1482_:
{
lean_object* v___x_1485_; 
if (v_isShared_1474_ == 0)
{
lean_ctor_set(v___x_1473_, 3, v___x_1483_);
v___x_1485_ = v___x_1473_;
goto v_reusejp_1484_;
}
else
{
lean_object* v_reuseFailAlloc_1492_; 
v_reuseFailAlloc_1492_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1492_, 0, v_satExpr_1466_);
lean_ctor_set(v_reuseFailAlloc_1492_, 1, v_hypQueue_1467_);
lean_ctor_set(v_reuseFailAlloc_1492_, 2, v_usedHyps_1468_);
lean_ctor_set(v_reuseFailAlloc_1492_, 3, v___x_1483_);
lean_ctor_set(v_reuseFailAlloc_1492_, 4, v_solverTimeBudgetMs_1470_);
lean_ctor_set(v_reuseFailAlloc_1492_, 5, v_roundBudget_1471_);
lean_ctor_set_uint8(v_reuseFailAlloc_1492_, sizeof(void*)*6, v_didChange_1469_);
v___x_1485_ = v_reuseFailAlloc_1492_;
goto v_reusejp_1484_;
}
v_reusejp_1484_:
{
lean_object* v___x_1486_; uint8_t v___x_1487_; 
v___x_1486_ = lean_st_ref_put(v_a_842_, v___x_1485_);
v___x_1487_ = lean_unbox(v_a_1459_);
lean_dec(v_a_1459_);
if (v___x_1487_ == 0)
{
lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; 
v___x_1488_ = l_Array_append___redArg(v___x_1382_, v_hypotheses_1461_);
lean_dec_ref(v_hypotheses_1461_);
v___x_1489_ = lean_box(0);
v___x_1490_ = l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0(v___x_1489_, v___x_1488_, v_a_841_, v_a_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_, v_a_849_, v_a_850_, v_a_851_, v_a_852_, v_a_853_, v_a_854_);
lean_dec_ref(v___x_1488_);
v___y_1183_ = v___x_1355_;
v___y_1184_ = v_a_1191_;
v___y_1185_ = v___x_1490_;
goto v___jp_1182_;
}
else
{
uint8_t v___x_1491_; 
lean_dec_ref(v_hypotheses_1461_);
lean_dec_ref(v___x_1382_);
v___x_1491_ = 0;
v___y_1177_ = v___x_1355_;
v___y_1178_ = v_a_1191_;
v_a_1179_ = v___x_1491_;
goto v___jp_1176_;
}
}
}
}
}
}
else
{
lean_object* v_a_1497_; 
lean_dec(v___x_1445_);
lean_dec_ref(v___x_1382_);
v_a_1497_ = lean_ctor_get(v___x_1458_, 0);
lean_inc(v_a_1497_);
lean_dec_ref_known(v___x_1458_, 1);
v___y_1172_ = v___x_1355_;
v___y_1173_ = v_a_1191_;
v_a_1174_ = v_a_1497_;
goto v___jp_1171_;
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
}
else
{
lean_object* v___x_1508_; lean_object* v___x_1509_; 
lean_dec(v_snd_1380_);
lean_del_object(v___x_1193_);
v___x_1508_ = lean_box(0);
v___x_1509_ = l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0(v___x_1508_, v___x_1382_, v_a_841_, v_a_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_, v_a_849_, v_a_850_, v_a_851_, v_a_852_, v_a_853_, v_a_854_);
lean_dec_ref(v___x_1382_);
v___y_1183_ = v___x_1355_;
v___y_1184_ = v_a_1191_;
v___y_1185_ = v___x_1509_;
goto v___jp_1182_;
}
}
else
{
uint8_t v___x_1510_; 
lean_dec_ref(v_hypQueue_1358_);
lean_del_object(v___x_1193_);
v___x_1510_ = 2;
v___y_1177_ = v___x_1355_;
v___y_1178_ = v_a_1191_;
v_a_1179_ = v___x_1510_;
goto v___jp_1176_;
}
}
}
}
}
}
}
v___jp_856_:
{
lean_object* v___x_859_; lean_object* v_hypQueue_860_; lean_object* v_usedHyps_861_; uint8_t v_didChange_862_; lean_object* v_theoryState_863_; lean_object* v_solverTimeBudgetMs_864_; lean_object* v_roundBudget_865_; lean_object* v___x_867_; uint8_t v_isShared_868_; uint8_t v_isSharedCheck_876_; 
v___x_859_ = lean_st_ref_take(v___y_857_);
v_hypQueue_860_ = lean_ctor_get(v___x_859_, 1);
v_usedHyps_861_ = lean_ctor_get(v___x_859_, 2);
v_didChange_862_ = lean_ctor_get_uint8(v___x_859_, sizeof(void*)*6);
v_theoryState_863_ = lean_ctor_get(v___x_859_, 3);
v_solverTimeBudgetMs_864_ = lean_ctor_get(v___x_859_, 4);
v_roundBudget_865_ = lean_ctor_get(v___x_859_, 5);
v_isSharedCheck_876_ = !lean_is_exclusive(v___x_859_);
if (v_isSharedCheck_876_ == 0)
{
lean_object* v_unused_877_; 
v_unused_877_ = lean_ctor_get(v___x_859_, 0);
lean_dec(v_unused_877_);
v___x_867_ = v___x_859_;
v_isShared_868_ = v_isSharedCheck_876_;
goto v_resetjp_866_;
}
else
{
lean_inc(v_roundBudget_865_);
lean_inc(v_solverTimeBudgetMs_864_);
lean_inc(v_theoryState_863_);
lean_inc(v_usedHyps_861_);
lean_inc(v_hypQueue_860_);
lean_dec(v___x_859_);
v___x_867_ = lean_box(0);
v_isShared_868_ = v_isSharedCheck_876_;
goto v_resetjp_866_;
}
v_resetjp_866_:
{
lean_object* v___x_870_; 
if (v_isShared_868_ == 0)
{
lean_ctor_set(v___x_867_, 0, v_a_858_);
v___x_870_ = v___x_867_;
goto v_reusejp_869_;
}
else
{
lean_object* v_reuseFailAlloc_875_; 
v_reuseFailAlloc_875_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_875_, 0, v_a_858_);
lean_ctor_set(v_reuseFailAlloc_875_, 1, v_hypQueue_860_);
lean_ctor_set(v_reuseFailAlloc_875_, 2, v_usedHyps_861_);
lean_ctor_set(v_reuseFailAlloc_875_, 3, v_theoryState_863_);
lean_ctor_set(v_reuseFailAlloc_875_, 4, v_solverTimeBudgetMs_864_);
lean_ctor_set(v_reuseFailAlloc_875_, 5, v_roundBudget_865_);
lean_ctor_set_uint8(v_reuseFailAlloc_875_, sizeof(void*)*6, v_didChange_862_);
v___x_870_ = v_reuseFailAlloc_875_;
goto v_reusejp_869_;
}
v_reusejp_869_:
{
lean_object* v___x_871_; uint8_t v___x_872_; lean_object* v___x_873_; lean_object* v___x_874_; 
v___x_871_ = lean_st_ref_put(v___y_857_, v___x_870_);
v___x_872_ = 1;
v___x_873_ = lean_box(v___x_872_);
v___x_874_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_874_, 0, v___x_873_);
return v___x_874_;
}
}
}
v___jp_878_:
{
lean_object* v___x_894_; lean_object* v_sats_895_; size_t v_sz_896_; size_t v___x_897_; lean_object* v___x_898_; 
v___x_894_ = lean_unsigned_to_nat(0u);
v_sats_895_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0___closed__0));
v_sz_896_ = lean_array_size(v_hypQueue_879_);
v___x_897_ = ((size_t)0ULL);
v___x_898_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1(v_hypQueue_879_, v_sz_896_, v___x_897_, v_sats_895_, v___y_880_, v___y_881_, v___y_882_, v___y_883_, v___y_884_, v___y_885_, v___y_886_, v___y_887_, v___y_888_, v___y_889_, v___y_890_, v___y_891_, v___y_892_, v___y_893_);
lean_dec_ref(v_hypQueue_879_);
if (lean_obj_tag(v___x_898_) == 0)
{
lean_object* v_a_899_; lean_object* v___x_901_; uint8_t v_isShared_902_; uint8_t v_isSharedCheck_924_; 
v_a_899_ = lean_ctor_get(v___x_898_, 0);
v_isSharedCheck_924_ = !lean_is_exclusive(v___x_898_);
if (v_isSharedCheck_924_ == 0)
{
v___x_901_ = v___x_898_;
v_isShared_902_ = v_isSharedCheck_924_;
goto v_resetjp_900_;
}
else
{
lean_inc(v_a_899_);
lean_dec(v___x_898_);
v___x_901_ = lean_box(0);
v_isShared_902_ = v_isSharedCheck_924_;
goto v_resetjp_900_;
}
v_resetjp_900_:
{
lean_object* v___x_903_; uint8_t v___x_904_; 
v___x_903_ = lean_array_get_size(v_a_899_);
v___x_904_ = lean_nat_dec_eq(v___x_903_, v___x_894_);
if (v___x_904_ == 0)
{
lean_object* v___x_905_; lean_object* v_satExpr_906_; uint8_t v___x_907_; 
lean_del_object(v___x_901_);
v___x_905_ = lean_st_ref_get(v___y_881_);
v_satExpr_906_ = lean_ctor_get(v___x_905_, 0);
lean_inc_ref(v_satExpr_906_);
lean_dec(v___x_905_);
v___x_907_ = lean_nat_dec_lt(v___x_894_, v___x_903_);
if (v___x_907_ == 0)
{
lean_dec(v_a_899_);
v___y_857_ = v___y_881_;
v_a_858_ = v_satExpr_906_;
goto v___jp_856_;
}
else
{
size_t v___x_908_; lean_object* v___x_909_; 
v___x_908_ = lean_usize_of_nat(v___x_903_);
v___x_909_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2___redArg(v_a_899_, v___x_897_, v___x_908_, v_satExpr_906_, v___y_888_, v___y_889_, v___y_890_, v___y_891_, v___y_892_, v___y_893_);
lean_dec(v_a_899_);
if (lean_obj_tag(v___x_909_) == 0)
{
lean_object* v_a_910_; 
v_a_910_ = lean_ctor_get(v___x_909_, 0);
lean_inc(v_a_910_);
lean_dec_ref_known(v___x_909_, 1);
v___y_857_ = v___y_881_;
v_a_858_ = v_a_910_;
goto v___jp_856_;
}
else
{
lean_object* v_a_911_; lean_object* v___x_913_; uint8_t v_isShared_914_; uint8_t v_isSharedCheck_918_; 
v_a_911_ = lean_ctor_get(v___x_909_, 0);
v_isSharedCheck_918_ = !lean_is_exclusive(v___x_909_);
if (v_isSharedCheck_918_ == 0)
{
v___x_913_ = v___x_909_;
v_isShared_914_ = v_isSharedCheck_918_;
goto v_resetjp_912_;
}
else
{
lean_inc(v_a_911_);
lean_dec(v___x_909_);
v___x_913_ = lean_box(0);
v_isShared_914_ = v_isSharedCheck_918_;
goto v_resetjp_912_;
}
v_resetjp_912_:
{
lean_object* v___x_916_; 
if (v_isShared_914_ == 0)
{
v___x_916_ = v___x_913_;
goto v_reusejp_915_;
}
else
{
lean_object* v_reuseFailAlloc_917_; 
v_reuseFailAlloc_917_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_917_, 0, v_a_911_);
v___x_916_ = v_reuseFailAlloc_917_;
goto v_reusejp_915_;
}
v_reusejp_915_:
{
return v___x_916_;
}
}
}
}
}
else
{
uint8_t v___x_919_; lean_object* v___x_920_; lean_object* v___x_922_; 
lean_dec(v_a_899_);
v___x_919_ = 2;
v___x_920_ = lean_box(v___x_919_);
if (v_isShared_902_ == 0)
{
lean_ctor_set(v___x_901_, 0, v___x_920_);
v___x_922_ = v___x_901_;
goto v_reusejp_921_;
}
else
{
lean_object* v_reuseFailAlloc_923_; 
v_reuseFailAlloc_923_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_923_, 0, v___x_920_);
v___x_922_ = v_reuseFailAlloc_923_;
goto v_reusejp_921_;
}
v_reusejp_921_:
{
return v___x_922_;
}
}
}
}
else
{
lean_object* v_a_925_; lean_object* v___x_927_; uint8_t v_isShared_928_; uint8_t v_isSharedCheck_932_; 
v_a_925_ = lean_ctor_get(v___x_898_, 0);
v_isSharedCheck_932_ = !lean_is_exclusive(v___x_898_);
if (v_isSharedCheck_932_ == 0)
{
v___x_927_ = v___x_898_;
v_isShared_928_ = v_isSharedCheck_932_;
goto v_resetjp_926_;
}
else
{
lean_inc(v_a_925_);
lean_dec(v___x_898_);
v___x_927_ = lean_box(0);
v_isShared_928_ = v_isSharedCheck_932_;
goto v_resetjp_926_;
}
v_resetjp_926_:
{
lean_object* v___x_930_; 
if (v_isShared_928_ == 0)
{
v___x_930_ = v___x_927_;
goto v_reusejp_929_;
}
else
{
lean_object* v_reuseFailAlloc_931_; 
v_reuseFailAlloc_931_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_931_, 0, v_a_925_);
v___x_930_ = v_reuseFailAlloc_931_;
goto v_reusejp_929_;
}
v_reusejp_929_:
{
return v___x_930_;
}
}
}
}
v___jp_933_:
{
lean_object* v___x_949_; lean_object* v___x_950_; uint8_t v___x_951_; 
v___x_949_ = lean_array_get_size(v_hypQueue_934_);
v___x_950_ = lean_unsigned_to_nat(0u);
v___x_951_ = lean_nat_dec_eq(v___x_949_, v___x_950_);
if (v___x_951_ == 0)
{
lean_object* v_bs_952_; lean_object* v___x_953_; size_t v_sz_954_; size_t v___x_955_; lean_object* v___x_956_; lean_object* v_fst_957_; lean_object* v_snd_958_; size_t v_sz_959_; lean_object* v_hypQueue_960_; lean_object* v___x_961_; uint8_t v___x_962_; 
v_bs_952_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__0));
v___x_953_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__1));
v_sz_954_ = lean_array_size(v_hypQueue_934_);
v___x_955_ = ((size_t)0ULL);
v___x_956_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__3(v_hypQueue_934_, v_sz_954_, v___x_955_, v___x_953_);
lean_dec_ref(v_hypQueue_934_);
v_fst_957_ = lean_ctor_get(v___x_956_, 0);
lean_inc(v_fst_957_);
v_snd_958_ = lean_ctor_get(v___x_956_, 1);
lean_inc(v_snd_958_);
lean_dec_ref(v___x_956_);
v_sz_959_ = lean_array_size(v_fst_957_);
v_hypQueue_960_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__4(v_sz_959_, v___x_955_, v_fst_957_);
v___x_961_ = lean_array_get_size(v_snd_958_);
v___x_962_ = lean_nat_dec_eq(v___x_961_, v___x_950_);
if (v___x_962_ == 0)
{
lean_object* v_goal_963_; lean_object* v_tacticContext_964_; lean_object* v___x_965_; lean_object* v_config_966_; lean_object* v_mode_967_; lean_object* v_timeout_968_; uint8_t v_trimProofs_969_; uint8_t v_binaryProofs_970_; uint8_t v_acNf_971_; uint8_t v_andFlattening_972_; uint8_t v_embeddedConstraintSubst_973_; uint8_t v_graphviz_974_; lean_object* v_maxSteps_975_; uint8_t v_solverMode_976_; uint8_t v_uf_977_; lean_object* v_cegarRounds_978_; uint8_t v_eprSymBreak_979_; uint8_t v_eprProjections_980_; uint8_t v_eprRepairStratification_981_; lean_object* v___x_983_; uint8_t v_isShared_984_; uint8_t v_isSharedCheck_1095_; 
v_goal_963_ = lean_ctor_get(v___y_935_, 0);
v_tacticContext_964_ = lean_ctor_get(v___y_935_, 2);
lean_inc_ref(v_tacticContext_964_);
v___x_965_ = l_Lean_Meta_Tactic_BVDecide_TacticContext_preProcessContext(v_tacticContext_964_);
v_config_966_ = lean_ctor_get(v___x_965_, 0);
lean_inc_ref(v_config_966_);
v_mode_967_ = lean_ctor_get(v___x_965_, 1);
lean_inc(v_mode_967_);
lean_dec_ref(v___x_965_);
v_timeout_968_ = lean_ctor_get(v_config_966_, 0);
v_trimProofs_969_ = lean_ctor_get_uint8(v_config_966_, sizeof(void*)*3);
v_binaryProofs_970_ = lean_ctor_get_uint8(v_config_966_, sizeof(void*)*3 + 1);
v_acNf_971_ = lean_ctor_get_uint8(v_config_966_, sizeof(void*)*3 + 2);
v_andFlattening_972_ = lean_ctor_get_uint8(v_config_966_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_973_ = lean_ctor_get_uint8(v_config_966_, sizeof(void*)*3 + 4);
v_graphviz_974_ = lean_ctor_get_uint8(v_config_966_, sizeof(void*)*3 + 8);
v_maxSteps_975_ = lean_ctor_get(v_config_966_, 1);
v_solverMode_976_ = lean_ctor_get_uint8(v_config_966_, sizeof(void*)*3 + 10);
v_uf_977_ = lean_ctor_get_uint8(v_config_966_, sizeof(void*)*3 + 11);
v_cegarRounds_978_ = lean_ctor_get(v_config_966_, 2);
v_eprSymBreak_979_ = lean_ctor_get_uint8(v_config_966_, sizeof(void*)*3 + 13);
v_eprProjections_980_ = lean_ctor_get_uint8(v_config_966_, sizeof(void*)*3 + 14);
v_eprRepairStratification_981_ = lean_ctor_get_uint8(v_config_966_, sizeof(void*)*3 + 15);
v_isSharedCheck_1095_ = !lean_is_exclusive(v_config_966_);
if (v_isSharedCheck_1095_ == 0)
{
v___x_983_ = v_config_966_;
v_isShared_984_ = v_isSharedCheck_1095_;
goto v_resetjp_982_;
}
else
{
lean_inc(v_cegarRounds_978_);
lean_inc(v_maxSteps_975_);
lean_inc(v_timeout_968_);
lean_dec(v_config_966_);
v___x_983_ = lean_box(0);
v_isShared_984_ = v_isSharedCheck_1095_;
goto v_resetjp_982_;
}
v_resetjp_982_:
{
size_t v_sz_985_; lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_990_; 
v_sz_985_ = lean_array_size(v_snd_958_);
v___x_986_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__4(v_sz_985_, v___x_955_, v_snd_958_);
v___x_987_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_987_, 0, v___x_986_);
lean_inc(v_goal_963_);
v___x_988_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_988_, 0, v_goal_963_);
if (v_isShared_984_ == 0)
{
v___x_990_ = v___x_983_;
goto v_reusejp_989_;
}
else
{
lean_object* v_reuseFailAlloc_1094_; 
v_reuseFailAlloc_1094_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_1094_, 0, v_timeout_968_);
lean_ctor_set(v_reuseFailAlloc_1094_, 1, v_maxSteps_975_);
lean_ctor_set(v_reuseFailAlloc_1094_, 2, v_cegarRounds_978_);
lean_ctor_set_uint8(v_reuseFailAlloc_1094_, sizeof(void*)*3, v_trimProofs_969_);
lean_ctor_set_uint8(v_reuseFailAlloc_1094_, sizeof(void*)*3 + 1, v_binaryProofs_970_);
lean_ctor_set_uint8(v_reuseFailAlloc_1094_, sizeof(void*)*3 + 2, v_acNf_971_);
lean_ctor_set_uint8(v_reuseFailAlloc_1094_, sizeof(void*)*3 + 3, v_andFlattening_972_);
lean_ctor_set_uint8(v_reuseFailAlloc_1094_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_973_);
lean_ctor_set_uint8(v_reuseFailAlloc_1094_, sizeof(void*)*3 + 8, v_graphviz_974_);
lean_ctor_set_uint8(v_reuseFailAlloc_1094_, sizeof(void*)*3 + 10, v_solverMode_976_);
lean_ctor_set_uint8(v_reuseFailAlloc_1094_, sizeof(void*)*3 + 11, v_uf_977_);
lean_ctor_set_uint8(v_reuseFailAlloc_1094_, sizeof(void*)*3 + 13, v_eprSymBreak_979_);
lean_ctor_set_uint8(v_reuseFailAlloc_1094_, sizeof(void*)*3 + 14, v_eprProjections_980_);
lean_ctor_set_uint8(v_reuseFailAlloc_1094_, sizeof(void*)*3 + 15, v_eprRepairStratification_981_);
v___x_990_ = v_reuseFailAlloc_1094_;
goto v_reusejp_989_;
}
v_reusejp_989_:
{
lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v_theoryState_994_; lean_object* v_satExpr_995_; lean_object* v_hypQueue_996_; lean_object* v_usedHyps_997_; uint8_t v_didChange_998_; lean_object* v_solverTimeBudgetMs_999_; lean_object* v_roundBudget_1000_; lean_object* v___x_1002_; uint8_t v_isShared_1003_; uint8_t v_isSharedCheck_1093_; 
lean_ctor_set_uint8(v___x_990_, sizeof(void*)*3 + 5, v___x_962_);
lean_ctor_set_uint8(v___x_990_, sizeof(void*)*3 + 6, v___x_962_);
lean_ctor_set_uint8(v___x_990_, sizeof(void*)*3 + 7, v___x_962_);
lean_ctor_set_uint8(v___x_990_, sizeof(void*)*3 + 9, v___x_962_);
lean_ctor_set_uint8(v___x_990_, sizeof(void*)*3 + 12, v___x_962_);
v___x_991_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__2));
v___x_992_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessContext_new(v_mode_967_, v___x_990_, v___x_991_);
v___x_993_ = lean_st_ref_take(v___y_936_);
v_theoryState_994_ = lean_ctor_get(v___x_993_, 3);
v_satExpr_995_ = lean_ctor_get(v___x_993_, 0);
v_hypQueue_996_ = lean_ctor_get(v___x_993_, 1);
v_usedHyps_997_ = lean_ctor_get(v___x_993_, 2);
v_didChange_998_ = lean_ctor_get_uint8(v___x_993_, sizeof(void*)*6);
v_solverTimeBudgetMs_999_ = lean_ctor_get(v___x_993_, 4);
v_roundBudget_1000_ = lean_ctor_get(v___x_993_, 5);
v_isSharedCheck_1093_ = !lean_is_exclusive(v___x_993_);
if (v_isSharedCheck_1093_ == 0)
{
v___x_1002_ = v___x_993_;
v_isShared_1003_ = v_isSharedCheck_1093_;
goto v_resetjp_1001_;
}
else
{
lean_inc(v_roundBudget_1000_);
lean_inc(v_solverTimeBudgetMs_999_);
lean_inc(v_theoryState_994_);
lean_inc(v_usedHyps_997_);
lean_inc(v_hypQueue_996_);
lean_inc(v_satExpr_995_);
lean_dec(v___x_993_);
v___x_1002_ = lean_box(0);
v_isShared_1003_ = v_isSharedCheck_1093_;
goto v_resetjp_1001_;
}
v_resetjp_1001_:
{
lean_object* v_funState_1004_; lean_object* v_bitvecState_1005_; lean_object* v_eprState_1006_; lean_object* v_preprocessCaches_1007_; lean_object* v_satSolver_1008_; lean_object* v___x_1010_; uint8_t v_isShared_1011_; uint8_t v_isSharedCheck_1092_; 
v_funState_1004_ = lean_ctor_get(v_theoryState_994_, 0);
v_bitvecState_1005_ = lean_ctor_get(v_theoryState_994_, 1);
v_eprState_1006_ = lean_ctor_get(v_theoryState_994_, 2);
v_preprocessCaches_1007_ = lean_ctor_get(v_theoryState_994_, 3);
v_satSolver_1008_ = lean_ctor_get(v_theoryState_994_, 4);
v_isSharedCheck_1092_ = !lean_is_exclusive(v_theoryState_994_);
if (v_isSharedCheck_1092_ == 0)
{
v___x_1010_ = v_theoryState_994_;
v_isShared_1011_ = v_isSharedCheck_1092_;
goto v_resetjp_1009_;
}
else
{
lean_inc(v_satSolver_1008_);
lean_inc(v_preprocessCaches_1007_);
lean_inc(v_eprState_1006_);
lean_inc(v_bitvecState_1005_);
lean_inc(v_funState_1004_);
lean_dec(v_theoryState_994_);
v___x_1010_ = lean_box(0);
v_isShared_1011_ = v_isSharedCheck_1092_;
goto v_resetjp_1009_;
}
v_resetjp_1009_:
{
lean_object* v___x_1012_; lean_object* v___x_1014_; 
v___x_1012_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5);
if (v_isShared_1011_ == 0)
{
lean_ctor_set(v___x_1010_, 3, v___x_1012_);
v___x_1014_ = v___x_1010_;
goto v_reusejp_1013_;
}
else
{
lean_object* v_reuseFailAlloc_1091_; 
v_reuseFailAlloc_1091_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1091_, 0, v_funState_1004_);
lean_ctor_set(v_reuseFailAlloc_1091_, 1, v_bitvecState_1005_);
lean_ctor_set(v_reuseFailAlloc_1091_, 2, v_eprState_1006_);
lean_ctor_set(v_reuseFailAlloc_1091_, 3, v___x_1012_);
lean_ctor_set(v_reuseFailAlloc_1091_, 4, v_satSolver_1008_);
v___x_1014_ = v_reuseFailAlloc_1091_;
goto v_reusejp_1013_;
}
v_reusejp_1013_:
{
lean_object* v___x_1016_; 
if (v_isShared_1003_ == 0)
{
lean_ctor_set(v___x_1002_, 3, v___x_1014_);
v___x_1016_ = v___x_1002_;
goto v_reusejp_1015_;
}
else
{
lean_object* v_reuseFailAlloc_1090_; 
v_reuseFailAlloc_1090_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1090_, 0, v_satExpr_995_);
lean_ctor_set(v_reuseFailAlloc_1090_, 1, v_hypQueue_996_);
lean_ctor_set(v_reuseFailAlloc_1090_, 2, v_usedHyps_997_);
lean_ctor_set(v_reuseFailAlloc_1090_, 3, v___x_1014_);
lean_ctor_set(v_reuseFailAlloc_1090_, 4, v_solverTimeBudgetMs_999_);
lean_ctor_set(v_reuseFailAlloc_1090_, 5, v_roundBudget_1000_);
lean_ctor_set_uint8(v_reuseFailAlloc_1090_, sizeof(void*)*6, v_didChange_998_);
v___x_1016_ = v_reuseFailAlloc_1090_;
goto v_reusejp_1015_;
}
v_reusejp_1015_:
{
lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v_typeAnalysis_1023_; lean_object* v_target_1024_; lean_object* v_hypotheses_1025_; uint8_t v_didChange_1026_; lean_object* v_eprBvProblem_1027_; lean_object* v___x_1029_; uint8_t v_isShared_1030_; uint8_t v_isSharedCheck_1088_; 
v___x_1017_ = lean_st_ref_put(v___y_936_, v___x_1016_);
v___x_1018_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8);
v___x_1019_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10);
v___x_1020_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_1020_, 0, v___x_1012_);
lean_ctor_set(v___x_1020_, 1, v___x_1018_);
lean_ctor_set(v___x_1020_, 2, v___x_988_);
lean_ctor_set(v___x_1020_, 3, v_bs_952_);
lean_ctor_set(v___x_1020_, 4, v___x_1019_);
lean_ctor_set_uint8(v___x_1020_, sizeof(void*)*5, v___x_962_);
v___x_1021_ = lean_st_mk_ref(v___x_1020_);
v___x_1022_ = lean_st_ref_take(v___x_1021_);
v_typeAnalysis_1023_ = lean_ctor_get(v___x_1022_, 1);
v_target_1024_ = lean_ctor_get(v___x_1022_, 2);
v_hypotheses_1025_ = lean_ctor_get(v___x_1022_, 3);
v_didChange_1026_ = lean_ctor_get_uint8(v___x_1022_, sizeof(void*)*5);
v_eprBvProblem_1027_ = lean_ctor_get(v___x_1022_, 4);
v_isSharedCheck_1088_ = !lean_is_exclusive(v___x_1022_);
if (v_isSharedCheck_1088_ == 0)
{
lean_object* v_unused_1089_; 
v_unused_1089_ = lean_ctor_get(v___x_1022_, 0);
lean_dec(v_unused_1089_);
v___x_1029_ = v___x_1022_;
v_isShared_1030_ = v_isSharedCheck_1088_;
goto v_resetjp_1028_;
}
else
{
lean_inc(v_eprBvProblem_1027_);
lean_inc(v_hypotheses_1025_);
lean_inc(v_target_1024_);
lean_inc(v_typeAnalysis_1023_);
lean_dec(v___x_1022_);
v___x_1029_ = lean_box(0);
v_isShared_1030_ = v_isSharedCheck_1088_;
goto v_resetjp_1028_;
}
v_resetjp_1028_:
{
lean_object* v___x_1032_; 
if (v_isShared_1030_ == 0)
{
lean_ctor_set(v___x_1029_, 0, v_preprocessCaches_1007_);
v___x_1032_ = v___x_1029_;
goto v_reusejp_1031_;
}
else
{
lean_object* v_reuseFailAlloc_1087_; 
v_reuseFailAlloc_1087_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1087_, 0, v_preprocessCaches_1007_);
lean_ctor_set(v_reuseFailAlloc_1087_, 1, v_typeAnalysis_1023_);
lean_ctor_set(v_reuseFailAlloc_1087_, 2, v_target_1024_);
lean_ctor_set(v_reuseFailAlloc_1087_, 3, v_hypotheses_1025_);
lean_ctor_set(v_reuseFailAlloc_1087_, 4, v_eprBvProblem_1027_);
lean_ctor_set_uint8(v_reuseFailAlloc_1087_, sizeof(void*)*5, v_didChange_1026_);
v___x_1032_ = v_reuseFailAlloc_1087_;
goto v_reusejp_1031_;
}
v_reusejp_1031_:
{
lean_object* v___x_1033_; lean_object* v___x_1034_; 
v___x_1033_ = lean_st_ref_put(v___x_1021_, v___x_1032_);
v___x_1034_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize(v___x_987_, v___x_992_, v___x_1021_, v___y_940_, v___y_941_, v___y_942_, v___y_943_, v___y_944_, v___y_945_, v___y_946_, v___y_947_, v___y_948_);
lean_dec_ref(v___x_992_);
lean_dec_ref_known(v___x_987_, 1);
if (lean_obj_tag(v___x_1034_) == 0)
{
lean_object* v_a_1035_; lean_object* v___x_1037_; uint8_t v_isShared_1038_; uint8_t v_isSharedCheck_1078_; 
v_a_1035_ = lean_ctor_get(v___x_1034_, 0);
v_isSharedCheck_1078_ = !lean_is_exclusive(v___x_1034_);
if (v_isSharedCheck_1078_ == 0)
{
v___x_1037_ = v___x_1034_;
v_isShared_1038_ = v_isSharedCheck_1078_;
goto v_resetjp_1036_;
}
else
{
lean_inc(v_a_1035_);
lean_dec(v___x_1034_);
v___x_1037_ = lean_box(0);
v_isShared_1038_ = v_isSharedCheck_1078_;
goto v_resetjp_1036_;
}
v_resetjp_1036_:
{
lean_object* v___x_1039_; lean_object* v_hypotheses_1040_; lean_object* v___x_1041_; lean_object* v_caches_1042_; lean_object* v___x_1043_; lean_object* v_theoryState_1044_; lean_object* v_satExpr_1045_; lean_object* v_hypQueue_1046_; lean_object* v_usedHyps_1047_; uint8_t v_didChange_1048_; lean_object* v_solverTimeBudgetMs_1049_; lean_object* v_roundBudget_1050_; lean_object* v___x_1052_; uint8_t v_isShared_1053_; uint8_t v_isSharedCheck_1077_; 
v___x_1039_ = lean_st_ref_get(v___x_1021_);
v_hypotheses_1040_ = lean_ctor_get(v___x_1039_, 3);
lean_inc_ref(v_hypotheses_1040_);
lean_dec(v___x_1039_);
v___x_1041_ = lean_st_ref_get(v___x_1021_);
lean_dec(v___x_1021_);
v_caches_1042_ = lean_ctor_get(v___x_1041_, 0);
lean_inc_ref(v_caches_1042_);
lean_dec(v___x_1041_);
v___x_1043_ = lean_st_ref_take(v___y_936_);
v_theoryState_1044_ = lean_ctor_get(v___x_1043_, 3);
v_satExpr_1045_ = lean_ctor_get(v___x_1043_, 0);
v_hypQueue_1046_ = lean_ctor_get(v___x_1043_, 1);
v_usedHyps_1047_ = lean_ctor_get(v___x_1043_, 2);
v_didChange_1048_ = lean_ctor_get_uint8(v___x_1043_, sizeof(void*)*6);
v_solverTimeBudgetMs_1049_ = lean_ctor_get(v___x_1043_, 4);
v_roundBudget_1050_ = lean_ctor_get(v___x_1043_, 5);
v_isSharedCheck_1077_ = !lean_is_exclusive(v___x_1043_);
if (v_isSharedCheck_1077_ == 0)
{
v___x_1052_ = v___x_1043_;
v_isShared_1053_ = v_isSharedCheck_1077_;
goto v_resetjp_1051_;
}
else
{
lean_inc(v_roundBudget_1050_);
lean_inc(v_solverTimeBudgetMs_1049_);
lean_inc(v_theoryState_1044_);
lean_inc(v_usedHyps_1047_);
lean_inc(v_hypQueue_1046_);
lean_inc(v_satExpr_1045_);
lean_dec(v___x_1043_);
v___x_1052_ = lean_box(0);
v_isShared_1053_ = v_isSharedCheck_1077_;
goto v_resetjp_1051_;
}
v_resetjp_1051_:
{
lean_object* v_funState_1054_; lean_object* v_bitvecState_1055_; lean_object* v_eprState_1056_; lean_object* v_satSolver_1057_; lean_object* v___x_1059_; uint8_t v_isShared_1060_; uint8_t v_isSharedCheck_1075_; 
v_funState_1054_ = lean_ctor_get(v_theoryState_1044_, 0);
v_bitvecState_1055_ = lean_ctor_get(v_theoryState_1044_, 1);
v_eprState_1056_ = lean_ctor_get(v_theoryState_1044_, 2);
v_satSolver_1057_ = lean_ctor_get(v_theoryState_1044_, 4);
v_isSharedCheck_1075_ = !lean_is_exclusive(v_theoryState_1044_);
if (v_isSharedCheck_1075_ == 0)
{
lean_object* v_unused_1076_; 
v_unused_1076_ = lean_ctor_get(v_theoryState_1044_, 3);
lean_dec(v_unused_1076_);
v___x_1059_ = v_theoryState_1044_;
v_isShared_1060_ = v_isSharedCheck_1075_;
goto v_resetjp_1058_;
}
else
{
lean_inc(v_satSolver_1057_);
lean_inc(v_eprState_1056_);
lean_inc(v_bitvecState_1055_);
lean_inc(v_funState_1054_);
lean_dec(v_theoryState_1044_);
v___x_1059_ = lean_box(0);
v_isShared_1060_ = v_isSharedCheck_1075_;
goto v_resetjp_1058_;
}
v_resetjp_1058_:
{
lean_object* v___x_1062_; 
if (v_isShared_1060_ == 0)
{
lean_ctor_set(v___x_1059_, 3, v_caches_1042_);
v___x_1062_ = v___x_1059_;
goto v_reusejp_1061_;
}
else
{
lean_object* v_reuseFailAlloc_1074_; 
v_reuseFailAlloc_1074_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1074_, 0, v_funState_1054_);
lean_ctor_set(v_reuseFailAlloc_1074_, 1, v_bitvecState_1055_);
lean_ctor_set(v_reuseFailAlloc_1074_, 2, v_eprState_1056_);
lean_ctor_set(v_reuseFailAlloc_1074_, 3, v_caches_1042_);
lean_ctor_set(v_reuseFailAlloc_1074_, 4, v_satSolver_1057_);
v___x_1062_ = v_reuseFailAlloc_1074_;
goto v_reusejp_1061_;
}
v_reusejp_1061_:
{
lean_object* v___x_1064_; 
if (v_isShared_1053_ == 0)
{
lean_ctor_set(v___x_1052_, 3, v___x_1062_);
v___x_1064_ = v___x_1052_;
goto v_reusejp_1063_;
}
else
{
lean_object* v_reuseFailAlloc_1073_; 
v_reuseFailAlloc_1073_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1073_, 0, v_satExpr_1045_);
lean_ctor_set(v_reuseFailAlloc_1073_, 1, v_hypQueue_1046_);
lean_ctor_set(v_reuseFailAlloc_1073_, 2, v_usedHyps_1047_);
lean_ctor_set(v_reuseFailAlloc_1073_, 3, v___x_1062_);
lean_ctor_set(v_reuseFailAlloc_1073_, 4, v_solverTimeBudgetMs_1049_);
lean_ctor_set(v_reuseFailAlloc_1073_, 5, v_roundBudget_1050_);
lean_ctor_set_uint8(v_reuseFailAlloc_1073_, sizeof(void*)*6, v_didChange_1048_);
v___x_1064_ = v_reuseFailAlloc_1073_;
goto v_reusejp_1063_;
}
v_reusejp_1063_:
{
lean_object* v___x_1065_; uint8_t v___x_1066_; 
v___x_1065_ = lean_st_ref_put(v___y_936_, v___x_1064_);
v___x_1066_ = lean_unbox(v_a_1035_);
lean_dec(v_a_1035_);
if (v___x_1066_ == 0)
{
lean_object* v___x_1067_; 
lean_del_object(v___x_1037_);
v___x_1067_ = l_Array_append___redArg(v_hypQueue_960_, v_hypotheses_1040_);
lean_dec_ref(v_hypotheses_1040_);
v_hypQueue_879_ = v___x_1067_;
v___y_880_ = v___y_935_;
v___y_881_ = v___y_936_;
v___y_882_ = v___y_937_;
v___y_883_ = v___y_938_;
v___y_884_ = v___y_939_;
v___y_885_ = v___y_940_;
v___y_886_ = v___y_941_;
v___y_887_ = v___y_942_;
v___y_888_ = v___y_943_;
v___y_889_ = v___y_944_;
v___y_890_ = v___y_945_;
v___y_891_ = v___y_946_;
v___y_892_ = v___y_947_;
v___y_893_ = v___y_948_;
goto v___jp_878_;
}
else
{
uint8_t v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1071_; 
lean_dec_ref(v_hypotheses_1040_);
lean_dec_ref(v_hypQueue_960_);
v___x_1068_ = 0;
v___x_1069_ = lean_box(v___x_1068_);
if (v_isShared_1038_ == 0)
{
lean_ctor_set(v___x_1037_, 0, v___x_1069_);
v___x_1071_ = v___x_1037_;
goto v_reusejp_1070_;
}
else
{
lean_object* v_reuseFailAlloc_1072_; 
v_reuseFailAlloc_1072_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1072_, 0, v___x_1069_);
v___x_1071_ = v_reuseFailAlloc_1072_;
goto v_reusejp_1070_;
}
v_reusejp_1070_:
{
return v___x_1071_;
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
lean_object* v_a_1079_; lean_object* v___x_1081_; uint8_t v_isShared_1082_; uint8_t v_isSharedCheck_1086_; 
lean_dec(v___x_1021_);
lean_dec_ref(v_hypQueue_960_);
v_a_1079_ = lean_ctor_get(v___x_1034_, 0);
v_isSharedCheck_1086_ = !lean_is_exclusive(v___x_1034_);
if (v_isSharedCheck_1086_ == 0)
{
v___x_1081_ = v___x_1034_;
v_isShared_1082_ = v_isSharedCheck_1086_;
goto v_resetjp_1080_;
}
else
{
lean_inc(v_a_1079_);
lean_dec(v___x_1034_);
v___x_1081_ = lean_box(0);
v_isShared_1082_ = v_isSharedCheck_1086_;
goto v_resetjp_1080_;
}
v_resetjp_1080_:
{
lean_object* v___x_1084_; 
if (v_isShared_1082_ == 0)
{
v___x_1084_ = v___x_1081_;
goto v_reusejp_1083_;
}
else
{
lean_object* v_reuseFailAlloc_1085_; 
v_reuseFailAlloc_1085_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1085_, 0, v_a_1079_);
v___x_1084_ = v_reuseFailAlloc_1085_;
goto v_reusejp_1083_;
}
v_reusejp_1083_:
{
return v___x_1084_;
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
}
}
else
{
lean_dec(v_snd_958_);
v_hypQueue_879_ = v_hypQueue_960_;
v___y_880_ = v___y_935_;
v___y_881_ = v___y_936_;
v___y_882_ = v___y_937_;
v___y_883_ = v___y_938_;
v___y_884_ = v___y_939_;
v___y_885_ = v___y_940_;
v___y_886_ = v___y_941_;
v___y_887_ = v___y_942_;
v___y_888_ = v___y_943_;
v___y_889_ = v___y_944_;
v___y_890_ = v___y_945_;
v___y_891_ = v___y_946_;
v___y_892_ = v___y_947_;
v___y_893_ = v___y_948_;
goto v___jp_878_;
}
}
else
{
uint8_t v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; 
lean_dec_ref(v_hypQueue_934_);
v___x_1096_ = 2;
v___x_1097_ = lean_box(v___x_1096_);
v___x_1098_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1098_, 0, v___x_1097_);
return v___x_1098_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___boxed(lean_object* v_a_1534_, lean_object* v_a_1535_, lean_object* v_a_1536_, lean_object* v_a_1537_, lean_object* v_a_1538_, lean_object* v_a_1539_, lean_object* v_a_1540_, lean_object* v_a_1541_, lean_object* v_a_1542_, lean_object* v_a_1543_, lean_object* v_a_1544_, lean_object* v_a_1545_, lean_object* v_a_1546_, lean_object* v_a_1547_, lean_object* v_a_1548_){
_start:
{
lean_object* v_res_1549_; 
v_res_1549_ = l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps(v_a_1534_, v_a_1535_, v_a_1536_, v_a_1537_, v_a_1538_, v_a_1539_, v_a_1540_, v_a_1541_, v_a_1542_, v_a_1543_, v_a_1544_, v_a_1545_, v_a_1546_, v_a_1547_);
lean_dec(v_a_1547_);
lean_dec_ref(v_a_1546_);
lean_dec(v_a_1545_);
lean_dec_ref(v_a_1544_);
lean_dec(v_a_1543_);
lean_dec_ref(v_a_1542_);
lean_dec(v_a_1541_);
lean_dec_ref(v_a_1540_);
lean_dec(v_a_1539_);
lean_dec(v_a_1538_);
lean_dec_ref(v_a_1537_);
lean_dec(v_a_1536_);
lean_dec(v_a_1535_);
lean_dec_ref(v_a_1534_);
return v_res_1549_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0(lean_object* v_00_u03b1_1550_, lean_object* v_msg_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_){
_start:
{
lean_object* v___x_1567_; 
v___x_1567_ = l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0___redArg(v_msg_1551_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_);
return v___x_1567_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0___boxed(lean_object** _args){
lean_object* v_00_u03b1_1568_ = _args[0];
lean_object* v_msg_1569_ = _args[1];
lean_object* v___y_1570_ = _args[2];
lean_object* v___y_1571_ = _args[3];
lean_object* v___y_1572_ = _args[4];
lean_object* v___y_1573_ = _args[5];
lean_object* v___y_1574_ = _args[6];
lean_object* v___y_1575_ = _args[7];
lean_object* v___y_1576_ = _args[8];
lean_object* v___y_1577_ = _args[9];
lean_object* v___y_1578_ = _args[10];
lean_object* v___y_1579_ = _args[11];
lean_object* v___y_1580_ = _args[12];
lean_object* v___y_1581_ = _args[13];
lean_object* v___y_1582_ = _args[14];
lean_object* v___y_1583_ = _args[15];
lean_object* v___y_1584_ = _args[16];
_start:
{
lean_object* v_res_1585_; 
v_res_1585_ = l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0(v_00_u03b1_1568_, v_msg_1569_, v___y_1570_, v___y_1571_, v___y_1572_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_, v___y_1577_, v___y_1578_, v___y_1579_, v___y_1580_, v___y_1581_, v___y_1582_, v___y_1583_);
lean_dec(v___y_1583_);
lean_dec_ref(v___y_1582_);
lean_dec(v___y_1581_);
lean_dec_ref(v___y_1580_);
lean_dec(v___y_1579_);
lean_dec_ref(v___y_1578_);
lean_dec(v___y_1577_);
lean_dec_ref(v___y_1576_);
lean_dec(v___y_1575_);
lean_dec(v___y_1574_);
lean_dec_ref(v___y_1573_);
lean_dec(v___y_1572_);
lean_dec(v___y_1571_);
lean_dec_ref(v___y_1570_);
return v_res_1585_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2(lean_object* v_as_1586_, size_t v_i_1587_, size_t v_stop_1588_, lean_object* v_b_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_, lean_object* v___y_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_){
_start:
{
lean_object* v___x_1605_; 
v___x_1605_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2___redArg(v_as_1586_, v_i_1587_, v_stop_1588_, v_b_1589_, v___y_1598_, v___y_1599_, v___y_1600_, v___y_1601_, v___y_1602_, v___y_1603_);
return v___x_1605_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2___boxed(lean_object** _args){
lean_object* v_as_1606_ = _args[0];
lean_object* v_i_1607_ = _args[1];
lean_object* v_stop_1608_ = _args[2];
lean_object* v_b_1609_ = _args[3];
lean_object* v___y_1610_ = _args[4];
lean_object* v___y_1611_ = _args[5];
lean_object* v___y_1612_ = _args[6];
lean_object* v___y_1613_ = _args[7];
lean_object* v___y_1614_ = _args[8];
lean_object* v___y_1615_ = _args[9];
lean_object* v___y_1616_ = _args[10];
lean_object* v___y_1617_ = _args[11];
lean_object* v___y_1618_ = _args[12];
lean_object* v___y_1619_ = _args[13];
lean_object* v___y_1620_ = _args[14];
lean_object* v___y_1621_ = _args[15];
lean_object* v___y_1622_ = _args[16];
lean_object* v___y_1623_ = _args[17];
lean_object* v___y_1624_ = _args[18];
_start:
{
size_t v_i_boxed_1625_; size_t v_stop_boxed_1626_; lean_object* v_res_1627_; 
v_i_boxed_1625_ = lean_unbox_usize(v_i_1607_);
lean_dec(v_i_1607_);
v_stop_boxed_1626_ = lean_unbox_usize(v_stop_1608_);
lean_dec(v_stop_1608_);
v_res_1627_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2(v_as_1606_, v_i_boxed_1625_, v_stop_boxed_1626_, v_b_1609_, v___y_1610_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_, v___y_1615_, v___y_1616_, v___y_1617_, v___y_1618_, v___y_1619_, v___y_1620_, v___y_1621_, v___y_1622_, v___y_1623_);
lean_dec(v___y_1623_);
lean_dec_ref(v___y_1622_);
lean_dec(v___y_1621_);
lean_dec_ref(v___y_1620_);
lean_dec(v___y_1619_);
lean_dec_ref(v___y_1618_);
lean_dec(v___y_1617_);
lean_dec_ref(v___y_1616_);
lean_dec(v___y_1615_);
lean_dec(v___y_1614_);
lean_dec_ref(v___y_1613_);
lean_dec(v___y_1612_);
lean_dec(v___y_1611_);
lean_dec_ref(v___y_1610_);
lean_dec_ref(v_as_1606_);
return v_res_1627_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9(lean_object* v_00_u03b1_1628_, lean_object* v_x_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_, lean_object* v___y_1634_, lean_object* v___y_1635_, lean_object* v___y_1636_, lean_object* v___y_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_, lean_object* v___y_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_){
_start:
{
lean_object* v___x_1645_; 
v___x_1645_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9___redArg(v_x_1629_);
return v___x_1645_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9___boxed(lean_object** _args){
lean_object* v_00_u03b1_1646_ = _args[0];
lean_object* v_x_1647_ = _args[1];
lean_object* v___y_1648_ = _args[2];
lean_object* v___y_1649_ = _args[3];
lean_object* v___y_1650_ = _args[4];
lean_object* v___y_1651_ = _args[5];
lean_object* v___y_1652_ = _args[6];
lean_object* v___y_1653_ = _args[7];
lean_object* v___y_1654_ = _args[8];
lean_object* v___y_1655_ = _args[9];
lean_object* v___y_1656_ = _args[10];
lean_object* v___y_1657_ = _args[11];
lean_object* v___y_1658_ = _args[12];
lean_object* v___y_1659_ = _args[13];
lean_object* v___y_1660_ = _args[14];
lean_object* v___y_1661_ = _args[15];
lean_object* v___y_1662_ = _args[16];
_start:
{
lean_object* v_res_1663_; 
v_res_1663_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9(v_00_u03b1_1646_, v_x_1647_, v___y_1648_, v___y_1649_, v___y_1650_, v___y_1651_, v___y_1652_, v___y_1653_, v___y_1654_, v___y_1655_, v___y_1656_, v___y_1657_, v___y_1658_, v___y_1659_, v___y_1660_, v___y_1661_);
lean_dec(v___y_1661_);
lean_dec_ref(v___y_1660_);
lean_dec(v___y_1659_);
lean_dec_ref(v___y_1658_);
lean_dec(v___y_1657_);
lean_dec_ref(v___y_1656_);
lean_dec(v___y_1655_);
lean_dec_ref(v___y_1654_);
lean_dec(v___y_1653_);
lean_dec(v___y_1652_);
lean_dec_ref(v___y_1651_);
lean_dec(v___y_1650_);
lean_dec(v___y_1649_);
lean_dec_ref(v___y_1648_);
return v_res_1663_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8(lean_object* v_oldTraces_1664_, lean_object* v_data_1665_, lean_object* v_ref_1666_, lean_object* v_msg_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_){
_start:
{
lean_object* v___x_1683_; 
v___x_1683_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8___redArg(v_oldTraces_1664_, v_data_1665_, v_ref_1666_, v_msg_1667_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_);
return v___x_1683_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8___boxed(lean_object** _args){
lean_object* v_oldTraces_1684_ = _args[0];
lean_object* v_data_1685_ = _args[1];
lean_object* v_ref_1686_ = _args[2];
lean_object* v_msg_1687_ = _args[3];
lean_object* v___y_1688_ = _args[4];
lean_object* v___y_1689_ = _args[5];
lean_object* v___y_1690_ = _args[6];
lean_object* v___y_1691_ = _args[7];
lean_object* v___y_1692_ = _args[8];
lean_object* v___y_1693_ = _args[9];
lean_object* v___y_1694_ = _args[10];
lean_object* v___y_1695_ = _args[11];
lean_object* v___y_1696_ = _args[12];
lean_object* v___y_1697_ = _args[13];
lean_object* v___y_1698_ = _args[14];
lean_object* v___y_1699_ = _args[15];
lean_object* v___y_1700_ = _args[16];
lean_object* v___y_1701_ = _args[17];
lean_object* v___y_1702_ = _args[18];
_start:
{
lean_object* v_res_1703_; 
v_res_1703_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8(v_oldTraces_1684_, v_data_1685_, v_ref_1686_, v_msg_1687_, v___y_1688_, v___y_1689_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_, v___y_1694_, v___y_1695_, v___y_1696_, v___y_1697_, v___y_1698_, v___y_1699_, v___y_1700_, v___y_1701_);
lean_dec(v___y_1701_);
lean_dec_ref(v___y_1700_);
lean_dec(v___y_1699_);
lean_dec_ref(v___y_1698_);
lean_dec(v___y_1697_);
lean_dec_ref(v___y_1696_);
lean_dec(v___y_1695_);
lean_dec_ref(v___y_1694_);
lean_dec(v___y_1693_);
lean_dec(v___y_1692_);
lean_dec_ref(v___y_1691_);
lean_dec(v___y_1690_);
lean_dec(v___y_1689_);
lean_dec_ref(v___y_1688_);
return v_res_1703_;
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
