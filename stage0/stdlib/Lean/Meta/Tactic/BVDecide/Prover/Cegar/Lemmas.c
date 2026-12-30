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
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
double lean_float_of_nat(lean_object*);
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
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__1;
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
if (!lean_is_scalar(v___x_145_))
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
else
{
uint8_t v___x_146_; 
v___x_146_ = lean_unbox(v_defValue_143_);
return v___x_146_;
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
if (lean_ptr_tag(v___x_167_) == 0)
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
v___x_203_ = lean_alloc_ctor(4, 2, 0);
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
if (lean_ptr_tag(v___x_271_) == 0)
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
if (lean_ptr_tag(v___x_275_) == 0)
{
lean_object* v___x_276_; 
lean_dec_ref_known(v___x_275_, 1);
lean_inc(v_a_269_);
v___x_276_ = l_Lean_Meta_Tactic_BVDecide_SatAtBVLogical_of(v_a_269_, v___y_249_, v___y_250_, v___y_251_, v___y_252_, v___y_253_, v___y_254_, v___y_255_, v___y_256_, v___y_257_, v___y_258_, v___y_259_, v___y_260_);
if (lean_ptr_tag(v___x_276_) == 0)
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
if (lean_ptr_tag(v___x_279_) == 0)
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
v___x_285_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_285_, 0, v___x_283_);
lean_ctor_set(v___x_285_, 1, v___x_284_);
v___x_286_ = l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0___redArg(v___x_285_, v___y_257_, v___y_258_, v___y_259_, v___y_260_);
if (lean_ptr_tag(v___x_286_) == 0)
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
if (lean_ptr_tag(v___x_385_) == 0)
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
if (lean_ptr_tag(v___x_396_) == 0)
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
if (!lean_is_scalar(v___x_532_))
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
else
{
lean_inc(v_defValue_530_);
return v_defValue_530_;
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
v_msg_581_ = lean_alloc_ctor(10, 3, 0);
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
if (lean_ptr_tag(v_e_632_) == 0)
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
if (lean_ptr_tag(v_x_638_) == 0)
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
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__1(void){
_start:
{
lean_object* v___x_660_; lean_object* v___x_661_; 
v___x_660_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__0));
v___x_661_ = l_Lean_stringToMessageData(v___x_660_);
return v___x_661_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7(lean_object* v_cls_662_, uint8_t v_collapsed_663_, lean_object* v_tag_664_, lean_object* v_opts_665_, uint8_t v_clsEnabled_666_, lean_object* v_oldTraces_667_, lean_object* v_msg_668_, lean_object* v_resStartStop_669_, lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_, lean_object* v___y_682_, lean_object* v___y_683_){
_start:
{
lean_object* v_fst_685_; lean_object* v_snd_686_; lean_object* v___y_688_; lean_object* v___y_689_; lean_object* v_data_690_; lean_object* v_fst_701_; lean_object* v_snd_702_; lean_object* v___x_703_; uint8_t v___x_704_; lean_object* v___y_706_; lean_object* v_a_707_; uint8_t v___y_722_; double v___y_754_; 
v_fst_685_ = lean_ctor_get(v_resStartStop_669_, 0);
lean_inc(v_fst_685_);
v_snd_686_ = lean_ctor_get(v_resStartStop_669_, 1);
lean_inc(v_snd_686_);
lean_dec_ref(v_resStartStop_669_);
v_fst_701_ = lean_ctor_get(v_snd_686_, 0);
lean_inc(v_fst_701_);
v_snd_702_ = lean_ctor_get(v_snd_686_, 1);
lean_inc(v_snd_702_);
lean_dec(v_snd_686_);
v___x_703_ = l_Lean_trace_profiler;
v___x_704_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__6(v_opts_665_, v___x_703_);
if (v___x_704_ == 0)
{
v___y_722_ = v___x_704_;
goto v___jp_721_;
}
else
{
lean_object* v___x_759_; uint8_t v___x_760_; 
v___x_759_ = l_Lean_trace_profiler_useHeartbeats;
v___x_760_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__6(v_opts_665_, v___x_759_);
if (v___x_760_ == 0)
{
lean_object* v___x_761_; lean_object* v___x_762_; double v___x_763_; double v___x_764_; double v___x_765_; 
v___x_761_ = l_Lean_trace_profiler_threshold;
v___x_762_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__11(v_opts_665_, v___x_761_);
v___x_763_ = lean_float_of_nat(v___x_762_);
lean_dec(v___x_762_);
v___x_764_ = lean_float_of_bits(4652007308841189376ULL);
v___x_765_ = lean_float_div(v___x_763_, v___x_764_);
v___y_754_ = v___x_765_;
goto v___jp_753_;
}
else
{
lean_object* v___x_766_; lean_object* v___x_767_; double v___x_768_; 
v___x_766_ = l_Lean_trace_profiler_threshold;
v___x_767_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__11(v_opts_665_, v___x_766_);
v___x_768_ = lean_float_of_nat(v___x_767_);
lean_dec(v___x_767_);
v___y_754_ = v___x_768_;
goto v___jp_753_;
}
}
v___jp_687_:
{
lean_object* v___x_691_; 
lean_inc(v___y_689_);
v___x_691_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8___redArg(v_oldTraces_667_, v_data_690_, v___y_689_, v___y_688_, v___y_680_, v___y_681_, v___y_682_, v___y_683_);
if (lean_ptr_tag(v___x_691_) == 0)
{
lean_object* v___x_692_; 
lean_dec_ref_known(v___x_691_, 1);
v___x_692_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9___redArg(v_fst_685_);
return v___x_692_;
}
else
{
lean_object* v_a_693_; lean_object* v___x_695_; uint8_t v_isShared_696_; uint8_t v_isSharedCheck_700_; 
lean_dec(v_fst_685_);
v_a_693_ = lean_ctor_get(v___x_691_, 0);
v_isSharedCheck_700_ = !lean_is_exclusive(v___x_691_);
if (v_isSharedCheck_700_ == 0)
{
v___x_695_ = v___x_691_;
v_isShared_696_ = v_isSharedCheck_700_;
goto v_resetjp_694_;
}
else
{
lean_inc(v_a_693_);
lean_dec(v___x_691_);
v___x_695_ = lean_box(0);
v_isShared_696_ = v_isSharedCheck_700_;
goto v_resetjp_694_;
}
v_resetjp_694_:
{
lean_object* v___x_698_; 
if (v_isShared_696_ == 0)
{
v___x_698_ = v___x_695_;
goto v_reusejp_697_;
}
else
{
lean_object* v_reuseFailAlloc_699_; 
v_reuseFailAlloc_699_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_699_, 0, v_a_693_);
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
v___jp_705_:
{
uint8_t v_result_708_; lean_object* v___x_709_; lean_object* v___x_710_; double v___x_711_; lean_object* v_data_712_; 
v_result_708_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__10(v_fst_685_);
v___x_709_ = lean_box(v_result_708_);
v___x_710_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_710_, 0, v___x_709_);
v___x_711_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_664_);
lean_inc_ref(v___x_710_);
lean_inc(v_cls_662_);
v_data_712_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_712_, 0, v_cls_662_);
lean_ctor_set(v_data_712_, 1, v___x_710_);
lean_ctor_set(v_data_712_, 2, v_tag_664_);
lean_ctor_set_float(v_data_712_, sizeof(void*)*3, v___x_711_);
lean_ctor_set_float(v_data_712_, sizeof(void*)*3 + 8, v___x_711_);
lean_ctor_set_uint8(v_data_712_, sizeof(void*)*3 + 16, v_collapsed_663_);
if (v___x_704_ == 0)
{
lean_dec_ref_known(v___x_710_, 1);
lean_dec(v_snd_702_);
lean_dec(v_fst_701_);
lean_dec_ref(v_tag_664_);
lean_dec(v_cls_662_);
v___y_688_ = v_a_707_;
v___y_689_ = v___y_706_;
v_data_690_ = v_data_712_;
goto v___jp_687_;
}
else
{
lean_object* v_data_713_; double v___x_714_; double v___x_715_; 
lean_dec_ref_known(v_data_712_, 3);
v_data_713_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_713_, 0, v_cls_662_);
lean_ctor_set(v_data_713_, 1, v___x_710_);
lean_ctor_set(v_data_713_, 2, v_tag_664_);
v___x_714_ = lean_unbox_float(v_fst_701_);
lean_dec(v_fst_701_);
lean_ctor_set_float(v_data_713_, sizeof(void*)*3, v___x_714_);
v___x_715_ = lean_unbox_float(v_snd_702_);
lean_dec(v_snd_702_);
lean_ctor_set_float(v_data_713_, sizeof(void*)*3 + 8, v___x_715_);
lean_ctor_set_uint8(v_data_713_, sizeof(void*)*3 + 16, v_collapsed_663_);
v___y_688_ = v_a_707_;
v___y_689_ = v___y_706_;
v_data_690_ = v_data_713_;
goto v___jp_687_;
}
}
v___jp_716_:
{
lean_object* v_ref_717_; lean_object* v___x_718_; 
v_ref_717_ = lean_ctor_get(v___y_682_, 2);
lean_inc(v___y_683_);
lean_inc_ref(v___y_682_);
lean_inc(v___y_681_);
lean_inc_ref(v___y_680_);
lean_inc(v___y_679_);
lean_inc_ref(v___y_678_);
lean_inc(v___y_677_);
lean_inc_ref(v___y_676_);
lean_inc(v___y_675_);
lean_inc(v___y_674_);
lean_inc_ref(v___y_673_);
lean_inc(v___y_672_);
lean_inc(v___y_671_);
lean_inc_ref(v___y_670_);
lean_inc(v_fst_685_);
v___x_718_ = lean_apply_16(v_msg_668_, v_fst_685_, v___y_670_, v___y_671_, v___y_672_, v___y_673_, v___y_674_, v___y_675_, v___y_676_, v___y_677_, v___y_678_, v___y_679_, v___y_680_, v___y_681_, v___y_682_, v___y_683_, lean_box(0));
if (lean_ptr_tag(v___x_718_) == 0)
{
lean_object* v_a_719_; 
v_a_719_ = lean_ctor_get(v___x_718_, 0);
lean_inc(v_a_719_);
lean_dec_ref_known(v___x_718_, 1);
v___y_706_ = v_ref_717_;
v_a_707_ = v_a_719_;
goto v___jp_705_;
}
else
{
lean_object* v___x_720_; 
lean_dec_ref_known(v___x_718_, 1);
v___x_720_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___closed__1);
v___y_706_ = v_ref_717_;
v_a_707_ = v___x_720_;
goto v___jp_705_;
}
}
v___jp_721_:
{
if (v_clsEnabled_666_ == 0)
{
if (v___y_722_ == 0)
{
lean_object* v___x_723_; lean_object* v_traceState_724_; lean_object* v_env_725_; lean_object* v_nextMacroScope_726_; lean_object* v_ngen_727_; lean_object* v_auxDeclNGen_728_; lean_object* v_cache_729_; lean_object* v_recordedDeps_730_; lean_object* v_messages_731_; lean_object* v_infoState_732_; lean_object* v_snapshotTasks_733_; lean_object* v___x_735_; uint8_t v_isShared_736_; uint8_t v_isSharedCheck_752_; 
lean_dec(v_snd_702_);
lean_dec(v_fst_701_);
lean_dec_ref(v_msg_668_);
lean_dec_ref(v_tag_664_);
lean_dec(v_cls_662_);
v___x_723_ = lean_st_ref_take(v___y_683_);
v_traceState_724_ = lean_ctor_get(v___x_723_, 4);
v_env_725_ = lean_ctor_get(v___x_723_, 0);
v_nextMacroScope_726_ = lean_ctor_get(v___x_723_, 1);
v_ngen_727_ = lean_ctor_get(v___x_723_, 2);
v_auxDeclNGen_728_ = lean_ctor_get(v___x_723_, 3);
v_cache_729_ = lean_ctor_get(v___x_723_, 5);
v_recordedDeps_730_ = lean_ctor_get(v___x_723_, 6);
v_messages_731_ = lean_ctor_get(v___x_723_, 7);
v_infoState_732_ = lean_ctor_get(v___x_723_, 8);
v_snapshotTasks_733_ = lean_ctor_get(v___x_723_, 9);
v_isSharedCheck_752_ = !lean_is_exclusive(v___x_723_);
if (v_isSharedCheck_752_ == 0)
{
v___x_735_ = v___x_723_;
v_isShared_736_ = v_isSharedCheck_752_;
goto v_resetjp_734_;
}
else
{
lean_inc(v_snapshotTasks_733_);
lean_inc(v_infoState_732_);
lean_inc(v_messages_731_);
lean_inc(v_recordedDeps_730_);
lean_inc(v_cache_729_);
lean_inc(v_traceState_724_);
lean_inc(v_auxDeclNGen_728_);
lean_inc(v_ngen_727_);
lean_inc(v_nextMacroScope_726_);
lean_inc(v_env_725_);
lean_dec(v___x_723_);
v___x_735_ = lean_box(0);
v_isShared_736_ = v_isSharedCheck_752_;
goto v_resetjp_734_;
}
v_resetjp_734_:
{
uint64_t v_tid_737_; lean_object* v_traces_738_; lean_object* v___x_740_; uint8_t v_isShared_741_; uint8_t v_isSharedCheck_751_; 
v_tid_737_ = lean_ctor_get_uint64(v_traceState_724_, sizeof(void*)*1);
v_traces_738_ = lean_ctor_get(v_traceState_724_, 0);
v_isSharedCheck_751_ = !lean_is_exclusive(v_traceState_724_);
if (v_isSharedCheck_751_ == 0)
{
v___x_740_ = v_traceState_724_;
v_isShared_741_ = v_isSharedCheck_751_;
goto v_resetjp_739_;
}
else
{
lean_inc(v_traces_738_);
lean_dec(v_traceState_724_);
v___x_740_ = lean_box(0);
v_isShared_741_ = v_isSharedCheck_751_;
goto v_resetjp_739_;
}
v_resetjp_739_:
{
lean_object* v___x_742_; lean_object* v___x_744_; 
v___x_742_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_667_, v_traces_738_);
lean_dec_ref(v_traces_738_);
if (v_isShared_741_ == 0)
{
lean_ctor_set(v___x_740_, 0, v___x_742_);
v___x_744_ = v___x_740_;
goto v_reusejp_743_;
}
else
{
lean_object* v_reuseFailAlloc_750_; 
v_reuseFailAlloc_750_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_750_, 0, v___x_742_);
lean_ctor_set_uint64(v_reuseFailAlloc_750_, sizeof(void*)*1, v_tid_737_);
v___x_744_ = v_reuseFailAlloc_750_;
goto v_reusejp_743_;
}
v_reusejp_743_:
{
lean_object* v___x_746_; 
if (v_isShared_736_ == 0)
{
lean_ctor_set(v___x_735_, 4, v___x_744_);
v___x_746_ = v___x_735_;
goto v_reusejp_745_;
}
else
{
lean_object* v_reuseFailAlloc_749_; 
v_reuseFailAlloc_749_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_749_, 0, v_env_725_);
lean_ctor_set(v_reuseFailAlloc_749_, 1, v_nextMacroScope_726_);
lean_ctor_set(v_reuseFailAlloc_749_, 2, v_ngen_727_);
lean_ctor_set(v_reuseFailAlloc_749_, 3, v_auxDeclNGen_728_);
lean_ctor_set(v_reuseFailAlloc_749_, 4, v___x_744_);
lean_ctor_set(v_reuseFailAlloc_749_, 5, v_cache_729_);
lean_ctor_set(v_reuseFailAlloc_749_, 6, v_recordedDeps_730_);
lean_ctor_set(v_reuseFailAlloc_749_, 7, v_messages_731_);
lean_ctor_set(v_reuseFailAlloc_749_, 8, v_infoState_732_);
lean_ctor_set(v_reuseFailAlloc_749_, 9, v_snapshotTasks_733_);
v___x_746_ = v_reuseFailAlloc_749_;
goto v_reusejp_745_;
}
v_reusejp_745_:
{
lean_object* v___x_747_; lean_object* v___x_748_; 
v___x_747_ = lean_st_ref_put(v___y_683_, v___x_746_);
v___x_748_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9___redArg(v_fst_685_);
return v___x_748_;
}
}
}
}
}
else
{
goto v___jp_716_;
}
}
else
{
goto v___jp_716_;
}
}
v___jp_753_:
{
double v___x_755_; double v___x_756_; double v___x_757_; uint8_t v___x_758_; 
v___x_755_ = lean_unbox_float(v_snd_702_);
v___x_756_ = lean_unbox_float(v_fst_701_);
v___x_757_ = lean_float_sub(v___x_755_, v___x_756_);
v___x_758_ = lean_float_decLt(v___y_754_, v___x_757_);
v___y_722_ = v___x_758_;
goto v___jp_721_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7___boxed(lean_object** _args){
lean_object* v_cls_769_ = _args[0];
lean_object* v_collapsed_770_ = _args[1];
lean_object* v_tag_771_ = _args[2];
lean_object* v_opts_772_ = _args[3];
lean_object* v_clsEnabled_773_ = _args[4];
lean_object* v_oldTraces_774_ = _args[5];
lean_object* v_msg_775_ = _args[6];
lean_object* v_resStartStop_776_ = _args[7];
lean_object* v___y_777_ = _args[8];
lean_object* v___y_778_ = _args[9];
lean_object* v___y_779_ = _args[10];
lean_object* v___y_780_ = _args[11];
lean_object* v___y_781_ = _args[12];
lean_object* v___y_782_ = _args[13];
lean_object* v___y_783_ = _args[14];
lean_object* v___y_784_ = _args[15];
lean_object* v___y_785_ = _args[16];
lean_object* v___y_786_ = _args[17];
lean_object* v___y_787_ = _args[18];
lean_object* v___y_788_ = _args[19];
lean_object* v___y_789_ = _args[20];
lean_object* v___y_790_ = _args[21];
lean_object* v___y_791_ = _args[22];
_start:
{
uint8_t v_collapsed_boxed_792_; uint8_t v_clsEnabled_boxed_793_; lean_object* v_res_794_; 
v_collapsed_boxed_792_ = lean_unbox(v_collapsed_770_);
v_clsEnabled_boxed_793_ = lean_unbox(v_clsEnabled_773_);
v_res_794_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7(v_cls_769_, v_collapsed_boxed_792_, v_tag_771_, v_opts_772_, v_clsEnabled_boxed_793_, v_oldTraces_774_, v_msg_775_, v_resStartStop_776_, v___y_777_, v___y_778_, v___y_779_, v___y_780_, v___y_781_, v___y_782_, v___y_783_, v___y_784_, v___y_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_, v___y_790_);
lean_dec(v___y_790_);
lean_dec_ref(v___y_789_);
lean_dec(v___y_788_);
lean_dec_ref(v___y_787_);
lean_dec(v___y_786_);
lean_dec_ref(v___y_785_);
lean_dec(v___y_784_);
lean_dec_ref(v___y_783_);
lean_dec(v___y_782_);
lean_dec(v___y_781_);
lean_dec_ref(v___y_780_);
lean_dec(v___y_779_);
lean_dec(v___y_778_);
lean_dec_ref(v___y_777_);
lean_dec_ref(v_opts_772_);
return v_res_794_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__3(void){
_start:
{
lean_object* v___x_802_; 
v___x_802_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_802_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__4(void){
_start:
{
lean_object* v___x_803_; lean_object* v___x_804_; 
v___x_803_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__3, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__3);
v___x_804_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_804_, 0, v___x_803_);
return v___x_804_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5(void){
_start:
{
lean_object* v___x_805_; lean_object* v___x_806_; 
v___x_805_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__4, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__4);
v___x_806_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_806_, 0, v___x_805_);
lean_ctor_set(v___x_806_, 1, v___x_805_);
lean_ctor_set(v___x_806_, 2, v___x_805_);
lean_ctor_set(v___x_806_, 3, v___x_805_);
return v___x_806_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__6(void){
_start:
{
lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; 
v___x_807_ = lean_box(0);
v___x_808_ = lean_unsigned_to_nat(16u);
v___x_809_ = lean_mk_array(v___x_808_, v___x_807_);
return v___x_809_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__7(void){
_start:
{
lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; 
v___x_810_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__6, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__6_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__6);
v___x_811_ = lean_unsigned_to_nat(0u);
v___x_812_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_812_, 0, v___x_811_);
lean_ctor_set(v___x_812_, 1, v___x_810_);
return v___x_812_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8(void){
_start:
{
lean_object* v___x_813_; lean_object* v___x_814_; 
v___x_813_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__7, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__7_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__7);
v___x_814_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_814_, 0, v___x_813_);
lean_ctor_set(v___x_814_, 1, v___x_813_);
lean_ctor_set(v___x_814_, 2, v___x_813_);
lean_ctor_set(v___x_814_, 3, v___x_813_);
return v___x_814_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10(void){
_start:
{
lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; 
v___x_817_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__9));
v___x_818_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__7, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__7_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__7);
v___x_819_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_819_, 0, v___x_818_);
lean_ctor_set(v___x_819_, 1, v___x_818_);
lean_ctor_set(v___x_819_, 2, v___x_818_);
lean_ctor_set(v___x_819_, 3, v___x_818_);
lean_ctor_set(v___x_819_, 4, v___x_817_);
lean_ctor_set(v___x_819_, 5, v___x_817_);
lean_ctor_set(v___x_819_, 6, v___x_818_);
return v___x_819_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__19(void){
_start:
{
lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; 
v___x_832_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__15));
v___x_833_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__18));
v___x_834_ = l_Lean_Name_append(v___x_833_, v___x_832_);
return v___x_834_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps(lean_object* v_a_835_, lean_object* v_a_836_, lean_object* v_a_837_, lean_object* v_a_838_, lean_object* v_a_839_, lean_object* v_a_840_, lean_object* v_a_841_, lean_object* v_a_842_, lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v_a_845_, lean_object* v_a_846_, lean_object* v_a_847_, lean_object* v_a_848_){
_start:
{
lean_object* v___y_851_; lean_object* v_a_852_; lean_object* v_hypQueue_873_; lean_object* v___y_874_; lean_object* v___y_875_; lean_object* v___y_876_; lean_object* v___y_877_; lean_object* v___y_878_; lean_object* v___y_879_; lean_object* v___y_880_; lean_object* v___y_881_; lean_object* v___y_882_; lean_object* v___y_883_; lean_object* v___y_884_; lean_object* v___y_885_; lean_object* v___y_886_; lean_object* v___y_887_; lean_object* v_hypQueue_928_; lean_object* v___y_929_; lean_object* v___y_930_; lean_object* v___y_931_; lean_object* v___y_932_; lean_object* v___y_933_; lean_object* v___y_934_; lean_object* v___y_935_; lean_object* v___y_936_; lean_object* v___y_937_; lean_object* v___y_938_; lean_object* v___y_939_; lean_object* v___y_940_; lean_object* v___y_941_; lean_object* v___y_942_; lean_object* v_toCold_1093_; lean_object* v_options_1094_; uint8_t v_hasTrace_1095_; 
v_toCold_1093_ = lean_ctor_get(v_a_847_, 0);
v_options_1094_ = lean_ctor_get(v_toCold_1093_, 2);
v_hasTrace_1095_ = lean_ctor_get_uint8(v_options_1094_, sizeof(void*)*1);
if (v_hasTrace_1095_ == 0)
{
lean_object* v___x_1096_; lean_object* v_satExpr_1097_; lean_object* v_hypQueue_1098_; lean_object* v_usedHyps_1099_; uint8_t v_didChange_1100_; lean_object* v_theoryState_1101_; lean_object* v_solverTimeBudgetMs_1102_; lean_object* v_roundBudget_1103_; lean_object* v___x_1105_; uint8_t v_isShared_1106_; uint8_t v_isSharedCheck_1113_; 
v___x_1096_ = lean_st_ref_take(v_a_836_);
v_satExpr_1097_ = lean_ctor_get(v___x_1096_, 0);
v_hypQueue_1098_ = lean_ctor_get(v___x_1096_, 1);
v_usedHyps_1099_ = lean_ctor_get(v___x_1096_, 2);
v_didChange_1100_ = lean_ctor_get_uint8(v___x_1096_, sizeof(void*)*6);
v_theoryState_1101_ = lean_ctor_get(v___x_1096_, 3);
v_solverTimeBudgetMs_1102_ = lean_ctor_get(v___x_1096_, 4);
v_roundBudget_1103_ = lean_ctor_get(v___x_1096_, 5);
v_isSharedCheck_1113_ = !lean_is_exclusive(v___x_1096_);
if (v_isSharedCheck_1113_ == 0)
{
v___x_1105_ = v___x_1096_;
v_isShared_1106_ = v_isSharedCheck_1113_;
goto v_resetjp_1104_;
}
else
{
lean_inc(v_roundBudget_1103_);
lean_inc(v_solverTimeBudgetMs_1102_);
lean_inc(v_theoryState_1101_);
lean_inc(v_usedHyps_1099_);
lean_inc(v_hypQueue_1098_);
lean_inc(v_satExpr_1097_);
lean_dec(v___x_1096_);
v___x_1105_ = lean_box(0);
v_isShared_1106_ = v_isSharedCheck_1113_;
goto v_resetjp_1104_;
}
v_resetjp_1104_:
{
lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1110_; 
v___x_1107_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__0));
v___x_1108_ = l_Array_append___redArg(v_usedHyps_1099_, v_hypQueue_1098_);
if (v_isShared_1106_ == 0)
{
lean_ctor_set(v___x_1105_, 2, v___x_1108_);
lean_ctor_set(v___x_1105_, 1, v___x_1107_);
v___x_1110_ = v___x_1105_;
goto v_reusejp_1109_;
}
else
{
lean_object* v_reuseFailAlloc_1112_; 
v_reuseFailAlloc_1112_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1112_, 0, v_satExpr_1097_);
lean_ctor_set(v_reuseFailAlloc_1112_, 1, v___x_1107_);
lean_ctor_set(v_reuseFailAlloc_1112_, 2, v___x_1108_);
lean_ctor_set(v_reuseFailAlloc_1112_, 3, v_theoryState_1101_);
lean_ctor_set(v_reuseFailAlloc_1112_, 4, v_solverTimeBudgetMs_1102_);
lean_ctor_set(v_reuseFailAlloc_1112_, 5, v_roundBudget_1103_);
lean_ctor_set_uint8(v_reuseFailAlloc_1112_, sizeof(void*)*6, v_didChange_1100_);
v___x_1110_ = v_reuseFailAlloc_1112_;
goto v_reusejp_1109_;
}
v_reusejp_1109_:
{
lean_object* v___x_1111_; 
v___x_1111_ = lean_st_ref_put(v_a_836_, v___x_1110_);
v_hypQueue_928_ = v_hypQueue_1098_;
v___y_929_ = v_a_835_;
v___y_930_ = v_a_836_;
v___y_931_ = v_a_837_;
v___y_932_ = v_a_838_;
v___y_933_ = v_a_839_;
v___y_934_ = v_a_840_;
v___y_935_ = v_a_841_;
v___y_936_ = v_a_842_;
v___y_937_ = v_a_843_;
v___y_938_ = v_a_844_;
v___y_939_ = v_a_845_;
v___y_940_ = v_a_846_;
v___y_941_ = v_a_847_;
v___y_942_ = v_a_848_;
goto v___jp_927_;
}
}
}
else
{
lean_object* v_inheritedTraceOptions_1114_; lean_object* v___f_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; uint8_t v___x_1119_; lean_object* v___y_1121_; lean_object* v___y_1122_; lean_object* v_a_1123_; lean_object* v___y_1136_; lean_object* v___y_1137_; lean_object* v_a_1138_; lean_object* v___y_1141_; lean_object* v___y_1142_; uint8_t v_a_1143_; lean_object* v___y_1147_; lean_object* v___y_1148_; lean_object* v___y_1149_; lean_object* v___y_1154_; lean_object* v___y_1155_; lean_object* v_a_1156_; lean_object* v___y_1166_; lean_object* v___y_1167_; lean_object* v_a_1168_; lean_object* v___y_1171_; lean_object* v___y_1172_; uint8_t v_a_1173_; lean_object* v___y_1177_; lean_object* v___y_1178_; lean_object* v___y_1179_; 
v_inheritedTraceOptions_1114_ = lean_ctor_get(v_toCold_1093_, 11);
v___f_1115_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__11));
v___x_1116_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__15));
v___x_1117_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__16));
v___x_1118_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__19, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__19_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__19);
v___x_1119_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1114_, v_options_1094_, v___x_1118_);
if (v___x_1119_ == 0)
{
lean_object* v___x_1508_; uint8_t v___x_1509_; 
v___x_1508_ = l_Lean_trace_profiler;
v___x_1509_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__6(v_options_1094_, v___x_1508_);
if (v___x_1509_ == 0)
{
lean_object* v___x_1510_; lean_object* v_satExpr_1511_; lean_object* v_hypQueue_1512_; lean_object* v_usedHyps_1513_; uint8_t v_didChange_1514_; lean_object* v_theoryState_1515_; lean_object* v_solverTimeBudgetMs_1516_; lean_object* v_roundBudget_1517_; lean_object* v___x_1519_; uint8_t v_isShared_1520_; uint8_t v_isSharedCheck_1527_; 
v___x_1510_ = lean_st_ref_take(v_a_836_);
v_satExpr_1511_ = lean_ctor_get(v___x_1510_, 0);
v_hypQueue_1512_ = lean_ctor_get(v___x_1510_, 1);
v_usedHyps_1513_ = lean_ctor_get(v___x_1510_, 2);
v_didChange_1514_ = lean_ctor_get_uint8(v___x_1510_, sizeof(void*)*6);
v_theoryState_1515_ = lean_ctor_get(v___x_1510_, 3);
v_solverTimeBudgetMs_1516_ = lean_ctor_get(v___x_1510_, 4);
v_roundBudget_1517_ = lean_ctor_get(v___x_1510_, 5);
v_isSharedCheck_1527_ = !lean_is_exclusive(v___x_1510_);
if (v_isSharedCheck_1527_ == 0)
{
v___x_1519_ = v___x_1510_;
v_isShared_1520_ = v_isSharedCheck_1527_;
goto v_resetjp_1518_;
}
else
{
lean_inc(v_roundBudget_1517_);
lean_inc(v_solverTimeBudgetMs_1516_);
lean_inc(v_theoryState_1515_);
lean_inc(v_usedHyps_1513_);
lean_inc(v_hypQueue_1512_);
lean_inc(v_satExpr_1511_);
lean_dec(v___x_1510_);
v___x_1519_ = lean_box(0);
v_isShared_1520_ = v_isSharedCheck_1527_;
goto v_resetjp_1518_;
}
v_resetjp_1518_:
{
lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1524_; 
v___x_1521_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__0));
v___x_1522_ = l_Array_append___redArg(v_usedHyps_1513_, v_hypQueue_1512_);
if (v_isShared_1520_ == 0)
{
lean_ctor_set(v___x_1519_, 2, v___x_1522_);
lean_ctor_set(v___x_1519_, 1, v___x_1521_);
v___x_1524_ = v___x_1519_;
goto v_reusejp_1523_;
}
else
{
lean_object* v_reuseFailAlloc_1526_; 
v_reuseFailAlloc_1526_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1526_, 0, v_satExpr_1511_);
lean_ctor_set(v_reuseFailAlloc_1526_, 1, v___x_1521_);
lean_ctor_set(v_reuseFailAlloc_1526_, 2, v___x_1522_);
lean_ctor_set(v_reuseFailAlloc_1526_, 3, v_theoryState_1515_);
lean_ctor_set(v_reuseFailAlloc_1526_, 4, v_solverTimeBudgetMs_1516_);
lean_ctor_set(v_reuseFailAlloc_1526_, 5, v_roundBudget_1517_);
lean_ctor_set_uint8(v_reuseFailAlloc_1526_, sizeof(void*)*6, v_didChange_1514_);
v___x_1524_ = v_reuseFailAlloc_1526_;
goto v_reusejp_1523_;
}
v_reusejp_1523_:
{
lean_object* v___x_1525_; 
v___x_1525_ = lean_st_ref_put(v_a_836_, v___x_1524_);
v_hypQueue_928_ = v_hypQueue_1512_;
v___y_929_ = v_a_835_;
v___y_930_ = v_a_836_;
v___y_931_ = v_a_837_;
v___y_932_ = v_a_838_;
v___y_933_ = v_a_839_;
v___y_934_ = v_a_840_;
v___y_935_ = v_a_841_;
v___y_936_ = v_a_842_;
v___y_937_ = v_a_843_;
v___y_938_ = v_a_844_;
v___y_939_ = v_a_845_;
v___y_940_ = v_a_846_;
v___y_941_ = v_a_847_;
v___y_942_ = v_a_848_;
goto v___jp_927_;
}
}
}
else
{
goto v___jp_1183_;
}
}
else
{
goto v___jp_1183_;
}
v___jp_1120_:
{
lean_object* v___x_1124_; double v___x_1125_; double v___x_1126_; double v___x_1127_; double v___x_1128_; double v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; 
v___x_1124_ = lean_io_mono_nanos_now();
v___x_1125_ = lean_float_of_nat(v___y_1122_);
lean_dec(v___y_1122_);
v___x_1126_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1127_ = lean_float_div(v___x_1125_, v___x_1126_);
v___x_1128_ = lean_float_of_nat(v___x_1124_);
lean_dec(v___x_1124_);
v___x_1129_ = lean_float_div(v___x_1128_, v___x_1126_);
v___x_1130_ = lean_box_float(v___x_1127_);
v___x_1131_ = lean_box_float(v___x_1129_);
v___x_1132_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1132_, 0, v___x_1130_);
lean_ctor_set(v___x_1132_, 1, v___x_1131_);
v___x_1133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1133_, 0, v_a_1123_);
lean_ctor_set(v___x_1133_, 1, v___x_1132_);
v___x_1134_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7(v___x_1116_, v_hasTrace_1095_, v___x_1117_, v_options_1094_, v___x_1119_, v___y_1121_, v___f_1115_, v___x_1133_, v_a_835_, v_a_836_, v_a_837_, v_a_838_, v_a_839_, v_a_840_, v_a_841_, v_a_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_);
return v___x_1134_;
}
v___jp_1135_:
{
lean_object* v___x_1139_; 
v___x_1139_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1139_, 0, v_a_1138_);
v___y_1121_ = v___y_1136_;
v___y_1122_ = v___y_1137_;
v_a_1123_ = v___x_1139_;
goto v___jp_1120_;
}
v___jp_1140_:
{
lean_object* v___x_1144_; lean_object* v___x_1145_; 
v___x_1144_ = lean_box(v_a_1143_);
v___x_1145_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1145_, 0, v___x_1144_);
v___y_1121_ = v___y_1141_;
v___y_1122_ = v___y_1142_;
v_a_1123_ = v___x_1145_;
goto v___jp_1120_;
}
v___jp_1146_:
{
if (lean_ptr_tag(v___y_1149_) == 0)
{
lean_object* v_a_1150_; uint8_t v___x_1151_; 
v_a_1150_ = lean_ctor_get(v___y_1149_, 0);
lean_inc(v_a_1150_);
lean_dec_ref_known(v___y_1149_, 1);
v___x_1151_ = lean_unbox(v_a_1150_);
lean_dec(v_a_1150_);
v___y_1141_ = v___y_1147_;
v___y_1142_ = v___y_1148_;
v_a_1143_ = v___x_1151_;
goto v___jp_1140_;
}
else
{
lean_object* v_a_1152_; 
v_a_1152_ = lean_ctor_get(v___y_1149_, 0);
lean_inc(v_a_1152_);
lean_dec_ref_known(v___y_1149_, 1);
v___y_1136_ = v___y_1147_;
v___y_1137_ = v___y_1148_;
v_a_1138_ = v_a_1152_;
goto v___jp_1135_;
}
}
v___jp_1153_:
{
lean_object* v___x_1157_; double v___x_1158_; double v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; 
v___x_1157_ = lean_io_get_num_heartbeats();
v___x_1158_ = lean_float_of_nat(v___y_1155_);
lean_dec(v___y_1155_);
v___x_1159_ = lean_float_of_nat(v___x_1157_);
lean_dec(v___x_1157_);
v___x_1160_ = lean_box_float(v___x_1158_);
v___x_1161_ = lean_box_float(v___x_1159_);
v___x_1162_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1162_, 0, v___x_1160_);
lean_ctor_set(v___x_1162_, 1, v___x_1161_);
v___x_1163_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1163_, 0, v_a_1156_);
lean_ctor_set(v___x_1163_, 1, v___x_1162_);
v___x_1164_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7(v___x_1116_, v_hasTrace_1095_, v___x_1117_, v_options_1094_, v___x_1119_, v___y_1154_, v___f_1115_, v___x_1163_, v_a_835_, v_a_836_, v_a_837_, v_a_838_, v_a_839_, v_a_840_, v_a_841_, v_a_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_);
return v___x_1164_;
}
v___jp_1165_:
{
lean_object* v___x_1169_; 
v___x_1169_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1169_, 0, v_a_1168_);
v___y_1154_ = v___y_1167_;
v___y_1155_ = v___y_1166_;
v_a_1156_ = v___x_1169_;
goto v___jp_1153_;
}
v___jp_1170_:
{
lean_object* v___x_1174_; lean_object* v___x_1175_; 
v___x_1174_ = lean_box(v_a_1173_);
v___x_1175_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1175_, 0, v___x_1174_);
v___y_1154_ = v___y_1172_;
v___y_1155_ = v___y_1171_;
v_a_1156_ = v___x_1175_;
goto v___jp_1153_;
}
v___jp_1176_:
{
if (lean_ptr_tag(v___y_1179_) == 0)
{
lean_object* v_a_1180_; uint8_t v___x_1181_; 
v_a_1180_ = lean_ctor_get(v___y_1179_, 0);
lean_inc(v_a_1180_);
lean_dec_ref_known(v___y_1179_, 1);
v___x_1181_ = lean_unbox(v_a_1180_);
lean_dec(v_a_1180_);
v___y_1171_ = v___y_1178_;
v___y_1172_ = v___y_1177_;
v_a_1173_ = v___x_1181_;
goto v___jp_1170_;
}
else
{
lean_object* v_a_1182_; 
v_a_1182_ = lean_ctor_get(v___y_1179_, 0);
lean_inc(v_a_1182_);
lean_dec_ref_known(v___y_1179_, 1);
v___y_1166_ = v___y_1178_;
v___y_1167_ = v___y_1177_;
v_a_1168_ = v_a_1182_;
goto v___jp_1165_;
}
}
v___jp_1183_:
{
lean_object* v___x_1184_; lean_object* v_a_1185_; lean_object* v___x_1187_; uint8_t v_isShared_1188_; uint8_t v_isSharedCheck_1507_; 
v___x_1184_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__5___redArg(v_a_848_);
v_a_1185_ = lean_ctor_get(v___x_1184_, 0);
v_isSharedCheck_1507_ = !lean_is_exclusive(v___x_1184_);
if (v_isSharedCheck_1507_ == 0)
{
v___x_1187_ = v___x_1184_;
v_isShared_1188_ = v_isSharedCheck_1507_;
goto v_resetjp_1186_;
}
else
{
lean_inc(v_a_1185_);
lean_dec(v___x_1184_);
v___x_1187_ = lean_box(0);
v_isShared_1188_ = v_isSharedCheck_1507_;
goto v_resetjp_1186_;
}
v_resetjp_1186_:
{
lean_object* v___x_1189_; uint8_t v___x_1190_; 
v___x_1189_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1190_ = l_Lean_Option_get___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__6(v_options_1094_, v___x_1189_);
if (v___x_1190_ == 0)
{
lean_object* v___x_1191_; lean_object* v___x_1192_; lean_object* v_satExpr_1193_; lean_object* v_hypQueue_1194_; lean_object* v_usedHyps_1195_; uint8_t v_didChange_1196_; lean_object* v_theoryState_1197_; lean_object* v_solverTimeBudgetMs_1198_; lean_object* v_roundBudget_1199_; lean_object* v___x_1201_; uint8_t v_isShared_1202_; uint8_t v_isSharedCheck_1348_; 
v___x_1191_ = lean_io_mono_nanos_now();
v___x_1192_ = lean_st_ref_take(v_a_836_);
v_satExpr_1193_ = lean_ctor_get(v___x_1192_, 0);
v_hypQueue_1194_ = lean_ctor_get(v___x_1192_, 1);
v_usedHyps_1195_ = lean_ctor_get(v___x_1192_, 2);
v_didChange_1196_ = lean_ctor_get_uint8(v___x_1192_, sizeof(void*)*6);
v_theoryState_1197_ = lean_ctor_get(v___x_1192_, 3);
v_solverTimeBudgetMs_1198_ = lean_ctor_get(v___x_1192_, 4);
v_roundBudget_1199_ = lean_ctor_get(v___x_1192_, 5);
v_isSharedCheck_1348_ = !lean_is_exclusive(v___x_1192_);
if (v_isSharedCheck_1348_ == 0)
{
v___x_1201_ = v___x_1192_;
v_isShared_1202_ = v_isSharedCheck_1348_;
goto v_resetjp_1200_;
}
else
{
lean_inc(v_roundBudget_1199_);
lean_inc(v_solverTimeBudgetMs_1198_);
lean_inc(v_theoryState_1197_);
lean_inc(v_usedHyps_1195_);
lean_inc(v_hypQueue_1194_);
lean_inc(v_satExpr_1193_);
lean_dec(v___x_1192_);
v___x_1201_ = lean_box(0);
v_isShared_1202_ = v_isSharedCheck_1348_;
goto v_resetjp_1200_;
}
v_resetjp_1200_:
{
lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1207_; 
v___x_1203_ = lean_unsigned_to_nat(0u);
v___x_1204_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__0));
v___x_1205_ = l_Array_append___redArg(v_usedHyps_1195_, v_hypQueue_1194_);
if (v_isShared_1202_ == 0)
{
lean_ctor_set(v___x_1201_, 2, v___x_1205_);
lean_ctor_set(v___x_1201_, 1, v___x_1204_);
v___x_1207_ = v___x_1201_;
goto v_reusejp_1206_;
}
else
{
lean_object* v_reuseFailAlloc_1347_; 
v_reuseFailAlloc_1347_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1347_, 0, v_satExpr_1193_);
lean_ctor_set(v_reuseFailAlloc_1347_, 1, v___x_1204_);
lean_ctor_set(v_reuseFailAlloc_1347_, 2, v___x_1205_);
lean_ctor_set(v_reuseFailAlloc_1347_, 3, v_theoryState_1197_);
lean_ctor_set(v_reuseFailAlloc_1347_, 4, v_solverTimeBudgetMs_1198_);
lean_ctor_set(v_reuseFailAlloc_1347_, 5, v_roundBudget_1199_);
lean_ctor_set_uint8(v_reuseFailAlloc_1347_, sizeof(void*)*6, v_didChange_1196_);
v___x_1207_ = v_reuseFailAlloc_1347_;
goto v_reusejp_1206_;
}
v_reusejp_1206_:
{
lean_object* v___x_1208_; lean_object* v___x_1209_; uint8_t v___x_1210_; 
v___x_1208_ = lean_st_ref_put(v_a_836_, v___x_1207_);
v___x_1209_ = lean_array_get_size(v_hypQueue_1194_);
v___x_1210_ = lean_nat_dec_eq(v___x_1209_, v___x_1203_);
if (v___x_1210_ == 0)
{
lean_object* v___x_1211_; size_t v_sz_1212_; size_t v___x_1213_; lean_object* v___x_1214_; lean_object* v_fst_1215_; lean_object* v_snd_1216_; size_t v_sz_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; uint8_t v___x_1220_; 
v___x_1211_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__1));
v_sz_1212_ = lean_array_size(v_hypQueue_1194_);
v___x_1213_ = ((size_t)0ULL);
v___x_1214_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__3(v_hypQueue_1194_, v_sz_1212_, v___x_1213_, v___x_1211_);
lean_dec_ref(v_hypQueue_1194_);
v_fst_1215_ = lean_ctor_get(v___x_1214_, 0);
lean_inc(v_fst_1215_);
v_snd_1216_ = lean_ctor_get(v___x_1214_, 1);
lean_inc(v_snd_1216_);
lean_dec_ref(v___x_1214_);
v_sz_1217_ = lean_array_size(v_fst_1215_);
v___x_1218_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__4(v_sz_1217_, v___x_1213_, v_fst_1215_);
v___x_1219_ = lean_array_get_size(v_snd_1216_);
v___x_1220_ = lean_nat_dec_eq(v___x_1219_, v___x_1203_);
if (v___x_1220_ == 0)
{
lean_object* v_goal_1221_; lean_object* v_tacticContext_1222_; lean_object* v___x_1223_; lean_object* v_config_1224_; lean_object* v_mode_1225_; lean_object* v_timeout_1226_; uint8_t v_trimProofs_1227_; uint8_t v_binaryProofs_1228_; uint8_t v_acNf_1229_; uint8_t v_andFlattening_1230_; uint8_t v_embeddedConstraintSubst_1231_; uint8_t v_graphviz_1232_; lean_object* v_maxSteps_1233_; uint8_t v_solverMode_1234_; uint8_t v_uf_1235_; lean_object* v_cegarRounds_1236_; uint8_t v_eprSymBreak_1237_; uint8_t v_eprProjections_1238_; uint8_t v_eprRepairStratification_1239_; lean_object* v___x_1241_; uint8_t v_isShared_1242_; uint8_t v_isSharedCheck_1343_; 
v_goal_1221_ = lean_ctor_get(v_a_835_, 0);
v_tacticContext_1222_ = lean_ctor_get(v_a_835_, 2);
lean_inc_ref(v_tacticContext_1222_);
v___x_1223_ = l_Lean_Meta_Tactic_BVDecide_TacticContext_preProcessContext(v_tacticContext_1222_);
v_config_1224_ = lean_ctor_get(v___x_1223_, 0);
lean_inc_ref(v_config_1224_);
v_mode_1225_ = lean_ctor_get(v___x_1223_, 1);
lean_inc(v_mode_1225_);
lean_dec_ref(v___x_1223_);
v_timeout_1226_ = lean_ctor_get(v_config_1224_, 0);
v_trimProofs_1227_ = lean_ctor_get_uint8(v_config_1224_, sizeof(void*)*3);
v_binaryProofs_1228_ = lean_ctor_get_uint8(v_config_1224_, sizeof(void*)*3 + 1);
v_acNf_1229_ = lean_ctor_get_uint8(v_config_1224_, sizeof(void*)*3 + 2);
v_andFlattening_1230_ = lean_ctor_get_uint8(v_config_1224_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_1231_ = lean_ctor_get_uint8(v_config_1224_, sizeof(void*)*3 + 4);
v_graphviz_1232_ = lean_ctor_get_uint8(v_config_1224_, sizeof(void*)*3 + 8);
v_maxSteps_1233_ = lean_ctor_get(v_config_1224_, 1);
v_solverMode_1234_ = lean_ctor_get_uint8(v_config_1224_, sizeof(void*)*3 + 10);
v_uf_1235_ = lean_ctor_get_uint8(v_config_1224_, sizeof(void*)*3 + 11);
v_cegarRounds_1236_ = lean_ctor_get(v_config_1224_, 2);
v_eprSymBreak_1237_ = lean_ctor_get_uint8(v_config_1224_, sizeof(void*)*3 + 13);
v_eprProjections_1238_ = lean_ctor_get_uint8(v_config_1224_, sizeof(void*)*3 + 14);
v_eprRepairStratification_1239_ = lean_ctor_get_uint8(v_config_1224_, sizeof(void*)*3 + 15);
v_isSharedCheck_1343_ = !lean_is_exclusive(v_config_1224_);
if (v_isSharedCheck_1343_ == 0)
{
v___x_1241_ = v_config_1224_;
v_isShared_1242_ = v_isSharedCheck_1343_;
goto v_resetjp_1240_;
}
else
{
lean_inc(v_cegarRounds_1236_);
lean_inc(v_maxSteps_1233_);
lean_inc(v_timeout_1226_);
lean_dec(v_config_1224_);
v___x_1241_ = lean_box(0);
v_isShared_1242_ = v_isSharedCheck_1343_;
goto v_resetjp_1240_;
}
v_resetjp_1240_:
{
size_t v_sz_1243_; lean_object* v___x_1244_; lean_object* v___x_1246_; 
v_sz_1243_ = lean_array_size(v_snd_1216_);
v___x_1244_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__4(v_sz_1243_, v___x_1213_, v_snd_1216_);
if (v_isShared_1188_ == 0)
{
lean_ctor_set_tag(v___x_1187_, 1);
lean_ctor_set(v___x_1187_, 0, v___x_1244_);
v___x_1246_ = v___x_1187_;
goto v_reusejp_1245_;
}
else
{
lean_object* v_reuseFailAlloc_1342_; 
v_reuseFailAlloc_1342_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1342_, 0, v___x_1244_);
v___x_1246_ = v_reuseFailAlloc_1342_;
goto v_reusejp_1245_;
}
v_reusejp_1245_:
{
lean_object* v___x_1247_; lean_object* v___x_1249_; 
lean_inc(v_goal_1221_);
v___x_1247_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1247_, 0, v_goal_1221_);
if (v_isShared_1242_ == 0)
{
v___x_1249_ = v___x_1241_;
goto v_reusejp_1248_;
}
else
{
lean_object* v_reuseFailAlloc_1341_; 
v_reuseFailAlloc_1341_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_1341_, 0, v_timeout_1226_);
lean_ctor_set(v_reuseFailAlloc_1341_, 1, v_maxSteps_1233_);
lean_ctor_set(v_reuseFailAlloc_1341_, 2, v_cegarRounds_1236_);
lean_ctor_set_uint8(v_reuseFailAlloc_1341_, sizeof(void*)*3, v_trimProofs_1227_);
lean_ctor_set_uint8(v_reuseFailAlloc_1341_, sizeof(void*)*3 + 1, v_binaryProofs_1228_);
lean_ctor_set_uint8(v_reuseFailAlloc_1341_, sizeof(void*)*3 + 2, v_acNf_1229_);
lean_ctor_set_uint8(v_reuseFailAlloc_1341_, sizeof(void*)*3 + 3, v_andFlattening_1230_);
lean_ctor_set_uint8(v_reuseFailAlloc_1341_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_1231_);
lean_ctor_set_uint8(v_reuseFailAlloc_1341_, sizeof(void*)*3 + 8, v_graphviz_1232_);
lean_ctor_set_uint8(v_reuseFailAlloc_1341_, sizeof(void*)*3 + 10, v_solverMode_1234_);
lean_ctor_set_uint8(v_reuseFailAlloc_1341_, sizeof(void*)*3 + 11, v_uf_1235_);
lean_ctor_set_uint8(v_reuseFailAlloc_1341_, sizeof(void*)*3 + 13, v_eprSymBreak_1237_);
lean_ctor_set_uint8(v_reuseFailAlloc_1341_, sizeof(void*)*3 + 14, v_eprProjections_1238_);
lean_ctor_set_uint8(v_reuseFailAlloc_1341_, sizeof(void*)*3 + 15, v_eprRepairStratification_1239_);
v___x_1249_ = v_reuseFailAlloc_1341_;
goto v_reusejp_1248_;
}
v_reusejp_1248_:
{
lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v_theoryState_1254_; lean_object* v_satExpr_1255_; lean_object* v_hypQueue_1256_; lean_object* v_usedHyps_1257_; uint8_t v_didChange_1258_; lean_object* v_solverTimeBudgetMs_1259_; lean_object* v_roundBudget_1260_; lean_object* v___x_1262_; uint8_t v_isShared_1263_; uint8_t v_isSharedCheck_1340_; 
lean_ctor_set_uint8(v___x_1249_, sizeof(void*)*3 + 5, v___x_1220_);
lean_ctor_set_uint8(v___x_1249_, sizeof(void*)*3 + 6, v___x_1220_);
lean_ctor_set_uint8(v___x_1249_, sizeof(void*)*3 + 7, v___x_1220_);
lean_ctor_set_uint8(v___x_1249_, sizeof(void*)*3 + 9, v___x_1220_);
lean_ctor_set_uint8(v___x_1249_, sizeof(void*)*3 + 12, v___x_1220_);
v___x_1250_ = lean_box(v_hasTrace_1095_);
v___x_1251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1251_, 0, v___x_1250_);
v___x_1252_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessContext_new(v_mode_1225_, v___x_1249_, v___x_1251_);
lean_dec_ref_known(v___x_1251_, 1);
v___x_1253_ = lean_st_ref_take(v_a_836_);
v_theoryState_1254_ = lean_ctor_get(v___x_1253_, 3);
v_satExpr_1255_ = lean_ctor_get(v___x_1253_, 0);
v_hypQueue_1256_ = lean_ctor_get(v___x_1253_, 1);
v_usedHyps_1257_ = lean_ctor_get(v___x_1253_, 2);
v_didChange_1258_ = lean_ctor_get_uint8(v___x_1253_, sizeof(void*)*6);
v_solverTimeBudgetMs_1259_ = lean_ctor_get(v___x_1253_, 4);
v_roundBudget_1260_ = lean_ctor_get(v___x_1253_, 5);
v_isSharedCheck_1340_ = !lean_is_exclusive(v___x_1253_);
if (v_isSharedCheck_1340_ == 0)
{
v___x_1262_ = v___x_1253_;
v_isShared_1263_ = v_isSharedCheck_1340_;
goto v_resetjp_1261_;
}
else
{
lean_inc(v_roundBudget_1260_);
lean_inc(v_solverTimeBudgetMs_1259_);
lean_inc(v_theoryState_1254_);
lean_inc(v_usedHyps_1257_);
lean_inc(v_hypQueue_1256_);
lean_inc(v_satExpr_1255_);
lean_dec(v___x_1253_);
v___x_1262_ = lean_box(0);
v_isShared_1263_ = v_isSharedCheck_1340_;
goto v_resetjp_1261_;
}
v_resetjp_1261_:
{
lean_object* v_funState_1264_; lean_object* v_bitvecState_1265_; lean_object* v_eprState_1266_; lean_object* v_preprocessCaches_1267_; lean_object* v_satSolver_1268_; lean_object* v___x_1270_; uint8_t v_isShared_1271_; uint8_t v_isSharedCheck_1339_; 
v_funState_1264_ = lean_ctor_get(v_theoryState_1254_, 0);
v_bitvecState_1265_ = lean_ctor_get(v_theoryState_1254_, 1);
v_eprState_1266_ = lean_ctor_get(v_theoryState_1254_, 2);
v_preprocessCaches_1267_ = lean_ctor_get(v_theoryState_1254_, 3);
v_satSolver_1268_ = lean_ctor_get(v_theoryState_1254_, 4);
v_isSharedCheck_1339_ = !lean_is_exclusive(v_theoryState_1254_);
if (v_isSharedCheck_1339_ == 0)
{
v___x_1270_ = v_theoryState_1254_;
v_isShared_1271_ = v_isSharedCheck_1339_;
goto v_resetjp_1269_;
}
else
{
lean_inc(v_satSolver_1268_);
lean_inc(v_preprocessCaches_1267_);
lean_inc(v_eprState_1266_);
lean_inc(v_bitvecState_1265_);
lean_inc(v_funState_1264_);
lean_dec(v_theoryState_1254_);
v___x_1270_ = lean_box(0);
v_isShared_1271_ = v_isSharedCheck_1339_;
goto v_resetjp_1269_;
}
v_resetjp_1269_:
{
lean_object* v___x_1272_; lean_object* v___x_1274_; 
v___x_1272_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5);
if (v_isShared_1271_ == 0)
{
lean_ctor_set(v___x_1270_, 3, v___x_1272_);
v___x_1274_ = v___x_1270_;
goto v_reusejp_1273_;
}
else
{
lean_object* v_reuseFailAlloc_1338_; 
v_reuseFailAlloc_1338_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1338_, 0, v_funState_1264_);
lean_ctor_set(v_reuseFailAlloc_1338_, 1, v_bitvecState_1265_);
lean_ctor_set(v_reuseFailAlloc_1338_, 2, v_eprState_1266_);
lean_ctor_set(v_reuseFailAlloc_1338_, 3, v___x_1272_);
lean_ctor_set(v_reuseFailAlloc_1338_, 4, v_satSolver_1268_);
v___x_1274_ = v_reuseFailAlloc_1338_;
goto v_reusejp_1273_;
}
v_reusejp_1273_:
{
lean_object* v___x_1276_; 
if (v_isShared_1263_ == 0)
{
lean_ctor_set(v___x_1262_, 3, v___x_1274_);
v___x_1276_ = v___x_1262_;
goto v_reusejp_1275_;
}
else
{
lean_object* v_reuseFailAlloc_1337_; 
v_reuseFailAlloc_1337_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1337_, 0, v_satExpr_1255_);
lean_ctor_set(v_reuseFailAlloc_1337_, 1, v_hypQueue_1256_);
lean_ctor_set(v_reuseFailAlloc_1337_, 2, v_usedHyps_1257_);
lean_ctor_set(v_reuseFailAlloc_1337_, 3, v___x_1274_);
lean_ctor_set(v_reuseFailAlloc_1337_, 4, v_solverTimeBudgetMs_1259_);
lean_ctor_set(v_reuseFailAlloc_1337_, 5, v_roundBudget_1260_);
lean_ctor_set_uint8(v_reuseFailAlloc_1337_, sizeof(void*)*6, v_didChange_1258_);
v___x_1276_ = v_reuseFailAlloc_1337_;
goto v_reusejp_1275_;
}
v_reusejp_1275_:
{
lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v_typeAnalysis_1283_; lean_object* v_target_1284_; lean_object* v_hypotheses_1285_; uint8_t v_didChange_1286_; lean_object* v_eprBvProblem_1287_; lean_object* v___x_1289_; uint8_t v_isShared_1290_; uint8_t v_isSharedCheck_1335_; 
v___x_1277_ = lean_st_ref_put(v_a_836_, v___x_1276_);
v___x_1278_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8);
v___x_1279_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10);
v___x_1280_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_1280_, 0, v___x_1272_);
lean_ctor_set(v___x_1280_, 1, v___x_1278_);
lean_ctor_set(v___x_1280_, 2, v___x_1247_);
lean_ctor_set(v___x_1280_, 3, v___x_1204_);
lean_ctor_set(v___x_1280_, 4, v___x_1279_);
lean_ctor_set_uint8(v___x_1280_, sizeof(void*)*5, v___x_1220_);
v___x_1281_ = lean_st_mk_ref(v___x_1280_);
v___x_1282_ = lean_st_ref_take(v___x_1281_);
v_typeAnalysis_1283_ = lean_ctor_get(v___x_1282_, 1);
v_target_1284_ = lean_ctor_get(v___x_1282_, 2);
v_hypotheses_1285_ = lean_ctor_get(v___x_1282_, 3);
v_didChange_1286_ = lean_ctor_get_uint8(v___x_1282_, sizeof(void*)*5);
v_eprBvProblem_1287_ = lean_ctor_get(v___x_1282_, 4);
v_isSharedCheck_1335_ = !lean_is_exclusive(v___x_1282_);
if (v_isSharedCheck_1335_ == 0)
{
lean_object* v_unused_1336_; 
v_unused_1336_ = lean_ctor_get(v___x_1282_, 0);
lean_dec(v_unused_1336_);
v___x_1289_ = v___x_1282_;
v_isShared_1290_ = v_isSharedCheck_1335_;
goto v_resetjp_1288_;
}
else
{
lean_inc(v_eprBvProblem_1287_);
lean_inc(v_hypotheses_1285_);
lean_inc(v_target_1284_);
lean_inc(v_typeAnalysis_1283_);
lean_dec(v___x_1282_);
v___x_1289_ = lean_box(0);
v_isShared_1290_ = v_isSharedCheck_1335_;
goto v_resetjp_1288_;
}
v_resetjp_1288_:
{
lean_object* v___x_1292_; 
if (v_isShared_1290_ == 0)
{
lean_ctor_set(v___x_1289_, 0, v_preprocessCaches_1267_);
v___x_1292_ = v___x_1289_;
goto v_reusejp_1291_;
}
else
{
lean_object* v_reuseFailAlloc_1334_; 
v_reuseFailAlloc_1334_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1334_, 0, v_preprocessCaches_1267_);
lean_ctor_set(v_reuseFailAlloc_1334_, 1, v_typeAnalysis_1283_);
lean_ctor_set(v_reuseFailAlloc_1334_, 2, v_target_1284_);
lean_ctor_set(v_reuseFailAlloc_1334_, 3, v_hypotheses_1285_);
lean_ctor_set(v_reuseFailAlloc_1334_, 4, v_eprBvProblem_1287_);
lean_ctor_set_uint8(v_reuseFailAlloc_1334_, sizeof(void*)*5, v_didChange_1286_);
v___x_1292_ = v_reuseFailAlloc_1334_;
goto v_reusejp_1291_;
}
v_reusejp_1291_:
{
lean_object* v___x_1293_; lean_object* v___x_1294_; 
v___x_1293_ = lean_st_ref_put(v___x_1281_, v___x_1292_);
v___x_1294_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize(v___x_1246_, v___x_1252_, v___x_1281_, v_a_840_, v_a_841_, v_a_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_);
lean_dec_ref(v___x_1252_);
lean_dec_ref(v___x_1246_);
if (lean_ptr_tag(v___x_1294_) == 0)
{
lean_object* v_a_1295_; lean_object* v___x_1296_; lean_object* v_hypotheses_1297_; lean_object* v___x_1298_; lean_object* v_caches_1299_; lean_object* v___x_1300_; lean_object* v_theoryState_1301_; lean_object* v_satExpr_1302_; lean_object* v_hypQueue_1303_; lean_object* v_usedHyps_1304_; uint8_t v_didChange_1305_; lean_object* v_solverTimeBudgetMs_1306_; lean_object* v_roundBudget_1307_; lean_object* v___x_1309_; uint8_t v_isShared_1310_; uint8_t v_isSharedCheck_1332_; 
v_a_1295_ = lean_ctor_get(v___x_1294_, 0);
lean_inc(v_a_1295_);
lean_dec_ref_known(v___x_1294_, 1);
v___x_1296_ = lean_st_ref_get(v___x_1281_);
v_hypotheses_1297_ = lean_ctor_get(v___x_1296_, 3);
lean_inc_ref(v_hypotheses_1297_);
lean_dec(v___x_1296_);
v___x_1298_ = lean_st_ref_get(v___x_1281_);
lean_dec(v___x_1281_);
v_caches_1299_ = lean_ctor_get(v___x_1298_, 0);
lean_inc_ref(v_caches_1299_);
lean_dec(v___x_1298_);
v___x_1300_ = lean_st_ref_take(v_a_836_);
v_theoryState_1301_ = lean_ctor_get(v___x_1300_, 3);
v_satExpr_1302_ = lean_ctor_get(v___x_1300_, 0);
v_hypQueue_1303_ = lean_ctor_get(v___x_1300_, 1);
v_usedHyps_1304_ = lean_ctor_get(v___x_1300_, 2);
v_didChange_1305_ = lean_ctor_get_uint8(v___x_1300_, sizeof(void*)*6);
v_solverTimeBudgetMs_1306_ = lean_ctor_get(v___x_1300_, 4);
v_roundBudget_1307_ = lean_ctor_get(v___x_1300_, 5);
v_isSharedCheck_1332_ = !lean_is_exclusive(v___x_1300_);
if (v_isSharedCheck_1332_ == 0)
{
v___x_1309_ = v___x_1300_;
v_isShared_1310_ = v_isSharedCheck_1332_;
goto v_resetjp_1308_;
}
else
{
lean_inc(v_roundBudget_1307_);
lean_inc(v_solverTimeBudgetMs_1306_);
lean_inc(v_theoryState_1301_);
lean_inc(v_usedHyps_1304_);
lean_inc(v_hypQueue_1303_);
lean_inc(v_satExpr_1302_);
lean_dec(v___x_1300_);
v___x_1309_ = lean_box(0);
v_isShared_1310_ = v_isSharedCheck_1332_;
goto v_resetjp_1308_;
}
v_resetjp_1308_:
{
lean_object* v_funState_1311_; lean_object* v_bitvecState_1312_; lean_object* v_eprState_1313_; lean_object* v_satSolver_1314_; lean_object* v___x_1316_; uint8_t v_isShared_1317_; uint8_t v_isSharedCheck_1330_; 
v_funState_1311_ = lean_ctor_get(v_theoryState_1301_, 0);
v_bitvecState_1312_ = lean_ctor_get(v_theoryState_1301_, 1);
v_eprState_1313_ = lean_ctor_get(v_theoryState_1301_, 2);
v_satSolver_1314_ = lean_ctor_get(v_theoryState_1301_, 4);
v_isSharedCheck_1330_ = !lean_is_exclusive(v_theoryState_1301_);
if (v_isSharedCheck_1330_ == 0)
{
lean_object* v_unused_1331_; 
v_unused_1331_ = lean_ctor_get(v_theoryState_1301_, 3);
lean_dec(v_unused_1331_);
v___x_1316_ = v_theoryState_1301_;
v_isShared_1317_ = v_isSharedCheck_1330_;
goto v_resetjp_1315_;
}
else
{
lean_inc(v_satSolver_1314_);
lean_inc(v_eprState_1313_);
lean_inc(v_bitvecState_1312_);
lean_inc(v_funState_1311_);
lean_dec(v_theoryState_1301_);
v___x_1316_ = lean_box(0);
v_isShared_1317_ = v_isSharedCheck_1330_;
goto v_resetjp_1315_;
}
v_resetjp_1315_:
{
lean_object* v___x_1319_; 
if (v_isShared_1317_ == 0)
{
lean_ctor_set(v___x_1316_, 3, v_caches_1299_);
v___x_1319_ = v___x_1316_;
goto v_reusejp_1318_;
}
else
{
lean_object* v_reuseFailAlloc_1329_; 
v_reuseFailAlloc_1329_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1329_, 0, v_funState_1311_);
lean_ctor_set(v_reuseFailAlloc_1329_, 1, v_bitvecState_1312_);
lean_ctor_set(v_reuseFailAlloc_1329_, 2, v_eprState_1313_);
lean_ctor_set(v_reuseFailAlloc_1329_, 3, v_caches_1299_);
lean_ctor_set(v_reuseFailAlloc_1329_, 4, v_satSolver_1314_);
v___x_1319_ = v_reuseFailAlloc_1329_;
goto v_reusejp_1318_;
}
v_reusejp_1318_:
{
lean_object* v___x_1321_; 
if (v_isShared_1310_ == 0)
{
lean_ctor_set(v___x_1309_, 3, v___x_1319_);
v___x_1321_ = v___x_1309_;
goto v_reusejp_1320_;
}
else
{
lean_object* v_reuseFailAlloc_1328_; 
v_reuseFailAlloc_1328_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1328_, 0, v_satExpr_1302_);
lean_ctor_set(v_reuseFailAlloc_1328_, 1, v_hypQueue_1303_);
lean_ctor_set(v_reuseFailAlloc_1328_, 2, v_usedHyps_1304_);
lean_ctor_set(v_reuseFailAlloc_1328_, 3, v___x_1319_);
lean_ctor_set(v_reuseFailAlloc_1328_, 4, v_solverTimeBudgetMs_1306_);
lean_ctor_set(v_reuseFailAlloc_1328_, 5, v_roundBudget_1307_);
lean_ctor_set_uint8(v_reuseFailAlloc_1328_, sizeof(void*)*6, v_didChange_1305_);
v___x_1321_ = v_reuseFailAlloc_1328_;
goto v_reusejp_1320_;
}
v_reusejp_1320_:
{
lean_object* v___x_1322_; uint8_t v___x_1323_; 
v___x_1322_ = lean_st_ref_put(v_a_836_, v___x_1321_);
v___x_1323_ = lean_unbox(v_a_1295_);
lean_dec(v_a_1295_);
if (v___x_1323_ == 0)
{
lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; 
v___x_1324_ = l_Array_append___redArg(v___x_1218_, v_hypotheses_1297_);
lean_dec_ref(v_hypotheses_1297_);
v___x_1325_ = lean_box(0);
v___x_1326_ = l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0(v___x_1325_, v___x_1324_, v_a_835_, v_a_836_, v_a_837_, v_a_838_, v_a_839_, v_a_840_, v_a_841_, v_a_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_);
lean_dec_ref(v___x_1324_);
v___y_1147_ = v_a_1185_;
v___y_1148_ = v___x_1191_;
v___y_1149_ = v___x_1326_;
goto v___jp_1146_;
}
else
{
uint8_t v___x_1327_; 
lean_dec_ref(v_hypotheses_1297_);
lean_dec_ref(v___x_1218_);
v___x_1327_ = 0;
v___y_1141_ = v_a_1185_;
v___y_1142_ = v___x_1191_;
v_a_1143_ = v___x_1327_;
goto v___jp_1140_;
}
}
}
}
}
}
else
{
lean_object* v_a_1333_; 
lean_dec(v___x_1281_);
lean_dec_ref(v___x_1218_);
v_a_1333_ = lean_ctor_get(v___x_1294_, 0);
lean_inc(v_a_1333_);
lean_dec_ref_known(v___x_1294_, 1);
v___y_1136_ = v_a_1185_;
v___y_1137_ = v___x_1191_;
v_a_1138_ = v_a_1333_;
goto v___jp_1135_;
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
lean_object* v___x_1344_; lean_object* v___x_1345_; 
lean_dec(v_snd_1216_);
lean_del_object(v___x_1187_);
v___x_1344_ = lean_box(0);
v___x_1345_ = l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0(v___x_1344_, v___x_1218_, v_a_835_, v_a_836_, v_a_837_, v_a_838_, v_a_839_, v_a_840_, v_a_841_, v_a_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_);
lean_dec_ref(v___x_1218_);
v___y_1147_ = v_a_1185_;
v___y_1148_ = v___x_1191_;
v___y_1149_ = v___x_1345_;
goto v___jp_1146_;
}
}
else
{
uint8_t v___x_1346_; 
lean_dec_ref(v_hypQueue_1194_);
lean_del_object(v___x_1187_);
v___x_1346_ = 2;
v___y_1141_ = v_a_1185_;
v___y_1142_ = v___x_1191_;
v_a_1143_ = v___x_1346_;
goto v___jp_1140_;
}
}
}
}
else
{
lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v_satExpr_1351_; lean_object* v_hypQueue_1352_; lean_object* v_usedHyps_1353_; uint8_t v_didChange_1354_; lean_object* v_theoryState_1355_; lean_object* v_solverTimeBudgetMs_1356_; lean_object* v_roundBudget_1357_; lean_object* v___x_1359_; uint8_t v_isShared_1360_; uint8_t v_isSharedCheck_1506_; 
v___x_1349_ = lean_io_get_num_heartbeats();
v___x_1350_ = lean_st_ref_take(v_a_836_);
v_satExpr_1351_ = lean_ctor_get(v___x_1350_, 0);
v_hypQueue_1352_ = lean_ctor_get(v___x_1350_, 1);
v_usedHyps_1353_ = lean_ctor_get(v___x_1350_, 2);
v_didChange_1354_ = lean_ctor_get_uint8(v___x_1350_, sizeof(void*)*6);
v_theoryState_1355_ = lean_ctor_get(v___x_1350_, 3);
v_solverTimeBudgetMs_1356_ = lean_ctor_get(v___x_1350_, 4);
v_roundBudget_1357_ = lean_ctor_get(v___x_1350_, 5);
v_isSharedCheck_1506_ = !lean_is_exclusive(v___x_1350_);
if (v_isSharedCheck_1506_ == 0)
{
v___x_1359_ = v___x_1350_;
v_isShared_1360_ = v_isSharedCheck_1506_;
goto v_resetjp_1358_;
}
else
{
lean_inc(v_roundBudget_1357_);
lean_inc(v_solverTimeBudgetMs_1356_);
lean_inc(v_theoryState_1355_);
lean_inc(v_usedHyps_1353_);
lean_inc(v_hypQueue_1352_);
lean_inc(v_satExpr_1351_);
lean_dec(v___x_1350_);
v___x_1359_ = lean_box(0);
v_isShared_1360_ = v_isSharedCheck_1506_;
goto v_resetjp_1358_;
}
v_resetjp_1358_:
{
lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1365_; 
v___x_1361_ = lean_unsigned_to_nat(0u);
v___x_1362_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__0));
v___x_1363_ = l_Array_append___redArg(v_usedHyps_1353_, v_hypQueue_1352_);
if (v_isShared_1360_ == 0)
{
lean_ctor_set(v___x_1359_, 2, v___x_1363_);
lean_ctor_set(v___x_1359_, 1, v___x_1362_);
v___x_1365_ = v___x_1359_;
goto v_reusejp_1364_;
}
else
{
lean_object* v_reuseFailAlloc_1505_; 
v_reuseFailAlloc_1505_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1505_, 0, v_satExpr_1351_);
lean_ctor_set(v_reuseFailAlloc_1505_, 1, v___x_1362_);
lean_ctor_set(v_reuseFailAlloc_1505_, 2, v___x_1363_);
lean_ctor_set(v_reuseFailAlloc_1505_, 3, v_theoryState_1355_);
lean_ctor_set(v_reuseFailAlloc_1505_, 4, v_solverTimeBudgetMs_1356_);
lean_ctor_set(v_reuseFailAlloc_1505_, 5, v_roundBudget_1357_);
lean_ctor_set_uint8(v_reuseFailAlloc_1505_, sizeof(void*)*6, v_didChange_1354_);
v___x_1365_ = v_reuseFailAlloc_1505_;
goto v_reusejp_1364_;
}
v_reusejp_1364_:
{
lean_object* v___x_1366_; lean_object* v___x_1367_; uint8_t v___x_1368_; 
v___x_1366_ = lean_st_ref_put(v_a_836_, v___x_1365_);
v___x_1367_ = lean_array_get_size(v_hypQueue_1352_);
v___x_1368_ = lean_nat_dec_eq(v___x_1367_, v___x_1361_);
if (v___x_1368_ == 0)
{
lean_object* v___x_1369_; size_t v_sz_1370_; size_t v___x_1371_; lean_object* v___x_1372_; lean_object* v_fst_1373_; lean_object* v_snd_1374_; size_t v_sz_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; uint8_t v___x_1378_; 
v___x_1369_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__1));
v_sz_1370_ = lean_array_size(v_hypQueue_1352_);
v___x_1371_ = ((size_t)0ULL);
v___x_1372_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__3(v_hypQueue_1352_, v_sz_1370_, v___x_1371_, v___x_1369_);
lean_dec_ref(v_hypQueue_1352_);
v_fst_1373_ = lean_ctor_get(v___x_1372_, 0);
lean_inc(v_fst_1373_);
v_snd_1374_ = lean_ctor_get(v___x_1372_, 1);
lean_inc(v_snd_1374_);
lean_dec_ref(v___x_1372_);
v_sz_1375_ = lean_array_size(v_fst_1373_);
v___x_1376_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__4(v_sz_1375_, v___x_1371_, v_fst_1373_);
v___x_1377_ = lean_array_get_size(v_snd_1374_);
v___x_1378_ = lean_nat_dec_eq(v___x_1377_, v___x_1361_);
if (v___x_1378_ == 0)
{
lean_object* v_goal_1379_; lean_object* v_tacticContext_1380_; lean_object* v___x_1381_; lean_object* v_config_1382_; lean_object* v_mode_1383_; lean_object* v_timeout_1384_; uint8_t v_trimProofs_1385_; uint8_t v_binaryProofs_1386_; uint8_t v_acNf_1387_; uint8_t v_andFlattening_1388_; uint8_t v_embeddedConstraintSubst_1389_; uint8_t v_graphviz_1390_; lean_object* v_maxSteps_1391_; uint8_t v_solverMode_1392_; uint8_t v_uf_1393_; lean_object* v_cegarRounds_1394_; uint8_t v_eprSymBreak_1395_; uint8_t v_eprProjections_1396_; uint8_t v_eprRepairStratification_1397_; lean_object* v___x_1399_; uint8_t v_isShared_1400_; uint8_t v_isSharedCheck_1501_; 
v_goal_1379_ = lean_ctor_get(v_a_835_, 0);
v_tacticContext_1380_ = lean_ctor_get(v_a_835_, 2);
lean_inc_ref(v_tacticContext_1380_);
v___x_1381_ = l_Lean_Meta_Tactic_BVDecide_TacticContext_preProcessContext(v_tacticContext_1380_);
v_config_1382_ = lean_ctor_get(v___x_1381_, 0);
lean_inc_ref(v_config_1382_);
v_mode_1383_ = lean_ctor_get(v___x_1381_, 1);
lean_inc(v_mode_1383_);
lean_dec_ref(v___x_1381_);
v_timeout_1384_ = lean_ctor_get(v_config_1382_, 0);
v_trimProofs_1385_ = lean_ctor_get_uint8(v_config_1382_, sizeof(void*)*3);
v_binaryProofs_1386_ = lean_ctor_get_uint8(v_config_1382_, sizeof(void*)*3 + 1);
v_acNf_1387_ = lean_ctor_get_uint8(v_config_1382_, sizeof(void*)*3 + 2);
v_andFlattening_1388_ = lean_ctor_get_uint8(v_config_1382_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_1389_ = lean_ctor_get_uint8(v_config_1382_, sizeof(void*)*3 + 4);
v_graphviz_1390_ = lean_ctor_get_uint8(v_config_1382_, sizeof(void*)*3 + 8);
v_maxSteps_1391_ = lean_ctor_get(v_config_1382_, 1);
v_solverMode_1392_ = lean_ctor_get_uint8(v_config_1382_, sizeof(void*)*3 + 10);
v_uf_1393_ = lean_ctor_get_uint8(v_config_1382_, sizeof(void*)*3 + 11);
v_cegarRounds_1394_ = lean_ctor_get(v_config_1382_, 2);
v_eprSymBreak_1395_ = lean_ctor_get_uint8(v_config_1382_, sizeof(void*)*3 + 13);
v_eprProjections_1396_ = lean_ctor_get_uint8(v_config_1382_, sizeof(void*)*3 + 14);
v_eprRepairStratification_1397_ = lean_ctor_get_uint8(v_config_1382_, sizeof(void*)*3 + 15);
v_isSharedCheck_1501_ = !lean_is_exclusive(v_config_1382_);
if (v_isSharedCheck_1501_ == 0)
{
v___x_1399_ = v_config_1382_;
v_isShared_1400_ = v_isSharedCheck_1501_;
goto v_resetjp_1398_;
}
else
{
lean_inc(v_cegarRounds_1394_);
lean_inc(v_maxSteps_1391_);
lean_inc(v_timeout_1384_);
lean_dec(v_config_1382_);
v___x_1399_ = lean_box(0);
v_isShared_1400_ = v_isSharedCheck_1501_;
goto v_resetjp_1398_;
}
v_resetjp_1398_:
{
size_t v_sz_1401_; lean_object* v___x_1402_; lean_object* v___x_1404_; 
v_sz_1401_ = lean_array_size(v_snd_1374_);
v___x_1402_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__4(v_sz_1401_, v___x_1371_, v_snd_1374_);
if (v_isShared_1188_ == 0)
{
lean_ctor_set_tag(v___x_1187_, 1);
lean_ctor_set(v___x_1187_, 0, v___x_1402_);
v___x_1404_ = v___x_1187_;
goto v_reusejp_1403_;
}
else
{
lean_object* v_reuseFailAlloc_1500_; 
v_reuseFailAlloc_1500_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1500_, 0, v___x_1402_);
v___x_1404_ = v_reuseFailAlloc_1500_;
goto v_reusejp_1403_;
}
v_reusejp_1403_:
{
lean_object* v___x_1405_; lean_object* v___x_1407_; 
lean_inc(v_goal_1379_);
v___x_1405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1405_, 0, v_goal_1379_);
if (v_isShared_1400_ == 0)
{
v___x_1407_ = v___x_1399_;
goto v_reusejp_1406_;
}
else
{
lean_object* v_reuseFailAlloc_1499_; 
v_reuseFailAlloc_1499_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_1499_, 0, v_timeout_1384_);
lean_ctor_set(v_reuseFailAlloc_1499_, 1, v_maxSteps_1391_);
lean_ctor_set(v_reuseFailAlloc_1499_, 2, v_cegarRounds_1394_);
lean_ctor_set_uint8(v_reuseFailAlloc_1499_, sizeof(void*)*3, v_trimProofs_1385_);
lean_ctor_set_uint8(v_reuseFailAlloc_1499_, sizeof(void*)*3 + 1, v_binaryProofs_1386_);
lean_ctor_set_uint8(v_reuseFailAlloc_1499_, sizeof(void*)*3 + 2, v_acNf_1387_);
lean_ctor_set_uint8(v_reuseFailAlloc_1499_, sizeof(void*)*3 + 3, v_andFlattening_1388_);
lean_ctor_set_uint8(v_reuseFailAlloc_1499_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_1389_);
lean_ctor_set_uint8(v_reuseFailAlloc_1499_, sizeof(void*)*3 + 8, v_graphviz_1390_);
lean_ctor_set_uint8(v_reuseFailAlloc_1499_, sizeof(void*)*3 + 10, v_solverMode_1392_);
lean_ctor_set_uint8(v_reuseFailAlloc_1499_, sizeof(void*)*3 + 11, v_uf_1393_);
lean_ctor_set_uint8(v_reuseFailAlloc_1499_, sizeof(void*)*3 + 13, v_eprSymBreak_1395_);
lean_ctor_set_uint8(v_reuseFailAlloc_1499_, sizeof(void*)*3 + 14, v_eprProjections_1396_);
lean_ctor_set_uint8(v_reuseFailAlloc_1499_, sizeof(void*)*3 + 15, v_eprRepairStratification_1397_);
v___x_1407_ = v_reuseFailAlloc_1499_;
goto v_reusejp_1406_;
}
v_reusejp_1406_:
{
lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v_theoryState_1412_; lean_object* v_satExpr_1413_; lean_object* v_hypQueue_1414_; lean_object* v_usedHyps_1415_; uint8_t v_didChange_1416_; lean_object* v_solverTimeBudgetMs_1417_; lean_object* v_roundBudget_1418_; lean_object* v___x_1420_; uint8_t v_isShared_1421_; uint8_t v_isSharedCheck_1498_; 
lean_ctor_set_uint8(v___x_1407_, sizeof(void*)*3 + 5, v___x_1378_);
lean_ctor_set_uint8(v___x_1407_, sizeof(void*)*3 + 6, v___x_1378_);
lean_ctor_set_uint8(v___x_1407_, sizeof(void*)*3 + 7, v___x_1378_);
lean_ctor_set_uint8(v___x_1407_, sizeof(void*)*3 + 9, v___x_1378_);
lean_ctor_set_uint8(v___x_1407_, sizeof(void*)*3 + 12, v___x_1378_);
v___x_1408_ = lean_box(v___x_1190_);
v___x_1409_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1409_, 0, v___x_1408_);
v___x_1410_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessContext_new(v_mode_1383_, v___x_1407_, v___x_1409_);
lean_dec_ref_known(v___x_1409_, 1);
v___x_1411_ = lean_st_ref_take(v_a_836_);
v_theoryState_1412_ = lean_ctor_get(v___x_1411_, 3);
v_satExpr_1413_ = lean_ctor_get(v___x_1411_, 0);
v_hypQueue_1414_ = lean_ctor_get(v___x_1411_, 1);
v_usedHyps_1415_ = lean_ctor_get(v___x_1411_, 2);
v_didChange_1416_ = lean_ctor_get_uint8(v___x_1411_, sizeof(void*)*6);
v_solverTimeBudgetMs_1417_ = lean_ctor_get(v___x_1411_, 4);
v_roundBudget_1418_ = lean_ctor_get(v___x_1411_, 5);
v_isSharedCheck_1498_ = !lean_is_exclusive(v___x_1411_);
if (v_isSharedCheck_1498_ == 0)
{
v___x_1420_ = v___x_1411_;
v_isShared_1421_ = v_isSharedCheck_1498_;
goto v_resetjp_1419_;
}
else
{
lean_inc(v_roundBudget_1418_);
lean_inc(v_solverTimeBudgetMs_1417_);
lean_inc(v_theoryState_1412_);
lean_inc(v_usedHyps_1415_);
lean_inc(v_hypQueue_1414_);
lean_inc(v_satExpr_1413_);
lean_dec(v___x_1411_);
v___x_1420_ = lean_box(0);
v_isShared_1421_ = v_isSharedCheck_1498_;
goto v_resetjp_1419_;
}
v_resetjp_1419_:
{
lean_object* v_funState_1422_; lean_object* v_bitvecState_1423_; lean_object* v_eprState_1424_; lean_object* v_preprocessCaches_1425_; lean_object* v_satSolver_1426_; lean_object* v___x_1428_; uint8_t v_isShared_1429_; uint8_t v_isSharedCheck_1497_; 
v_funState_1422_ = lean_ctor_get(v_theoryState_1412_, 0);
v_bitvecState_1423_ = lean_ctor_get(v_theoryState_1412_, 1);
v_eprState_1424_ = lean_ctor_get(v_theoryState_1412_, 2);
v_preprocessCaches_1425_ = lean_ctor_get(v_theoryState_1412_, 3);
v_satSolver_1426_ = lean_ctor_get(v_theoryState_1412_, 4);
v_isSharedCheck_1497_ = !lean_is_exclusive(v_theoryState_1412_);
if (v_isSharedCheck_1497_ == 0)
{
v___x_1428_ = v_theoryState_1412_;
v_isShared_1429_ = v_isSharedCheck_1497_;
goto v_resetjp_1427_;
}
else
{
lean_inc(v_satSolver_1426_);
lean_inc(v_preprocessCaches_1425_);
lean_inc(v_eprState_1424_);
lean_inc(v_bitvecState_1423_);
lean_inc(v_funState_1422_);
lean_dec(v_theoryState_1412_);
v___x_1428_ = lean_box(0);
v_isShared_1429_ = v_isSharedCheck_1497_;
goto v_resetjp_1427_;
}
v_resetjp_1427_:
{
lean_object* v___x_1430_; lean_object* v___x_1432_; 
v___x_1430_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5);
if (v_isShared_1429_ == 0)
{
lean_ctor_set(v___x_1428_, 3, v___x_1430_);
v___x_1432_ = v___x_1428_;
goto v_reusejp_1431_;
}
else
{
lean_object* v_reuseFailAlloc_1496_; 
v_reuseFailAlloc_1496_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1496_, 0, v_funState_1422_);
lean_ctor_set(v_reuseFailAlloc_1496_, 1, v_bitvecState_1423_);
lean_ctor_set(v_reuseFailAlloc_1496_, 2, v_eprState_1424_);
lean_ctor_set(v_reuseFailAlloc_1496_, 3, v___x_1430_);
lean_ctor_set(v_reuseFailAlloc_1496_, 4, v_satSolver_1426_);
v___x_1432_ = v_reuseFailAlloc_1496_;
goto v_reusejp_1431_;
}
v_reusejp_1431_:
{
lean_object* v___x_1434_; 
if (v_isShared_1421_ == 0)
{
lean_ctor_set(v___x_1420_, 3, v___x_1432_);
v___x_1434_ = v___x_1420_;
goto v_reusejp_1433_;
}
else
{
lean_object* v_reuseFailAlloc_1495_; 
v_reuseFailAlloc_1495_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1495_, 0, v_satExpr_1413_);
lean_ctor_set(v_reuseFailAlloc_1495_, 1, v_hypQueue_1414_);
lean_ctor_set(v_reuseFailAlloc_1495_, 2, v_usedHyps_1415_);
lean_ctor_set(v_reuseFailAlloc_1495_, 3, v___x_1432_);
lean_ctor_set(v_reuseFailAlloc_1495_, 4, v_solverTimeBudgetMs_1417_);
lean_ctor_set(v_reuseFailAlloc_1495_, 5, v_roundBudget_1418_);
lean_ctor_set_uint8(v_reuseFailAlloc_1495_, sizeof(void*)*6, v_didChange_1416_);
v___x_1434_ = v_reuseFailAlloc_1495_;
goto v_reusejp_1433_;
}
v_reusejp_1433_:
{
lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v_typeAnalysis_1441_; lean_object* v_target_1442_; lean_object* v_hypotheses_1443_; uint8_t v_didChange_1444_; lean_object* v_eprBvProblem_1445_; lean_object* v___x_1447_; uint8_t v_isShared_1448_; uint8_t v_isSharedCheck_1493_; 
v___x_1435_ = lean_st_ref_put(v_a_836_, v___x_1434_);
v___x_1436_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8);
v___x_1437_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10);
v___x_1438_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_1438_, 0, v___x_1430_);
lean_ctor_set(v___x_1438_, 1, v___x_1436_);
lean_ctor_set(v___x_1438_, 2, v___x_1405_);
lean_ctor_set(v___x_1438_, 3, v___x_1362_);
lean_ctor_set(v___x_1438_, 4, v___x_1437_);
lean_ctor_set_uint8(v___x_1438_, sizeof(void*)*5, v___x_1378_);
v___x_1439_ = lean_st_mk_ref(v___x_1438_);
v___x_1440_ = lean_st_ref_take(v___x_1439_);
v_typeAnalysis_1441_ = lean_ctor_get(v___x_1440_, 1);
v_target_1442_ = lean_ctor_get(v___x_1440_, 2);
v_hypotheses_1443_ = lean_ctor_get(v___x_1440_, 3);
v_didChange_1444_ = lean_ctor_get_uint8(v___x_1440_, sizeof(void*)*5);
v_eprBvProblem_1445_ = lean_ctor_get(v___x_1440_, 4);
v_isSharedCheck_1493_ = !lean_is_exclusive(v___x_1440_);
if (v_isSharedCheck_1493_ == 0)
{
lean_object* v_unused_1494_; 
v_unused_1494_ = lean_ctor_get(v___x_1440_, 0);
lean_dec(v_unused_1494_);
v___x_1447_ = v___x_1440_;
v_isShared_1448_ = v_isSharedCheck_1493_;
goto v_resetjp_1446_;
}
else
{
lean_inc(v_eprBvProblem_1445_);
lean_inc(v_hypotheses_1443_);
lean_inc(v_target_1442_);
lean_inc(v_typeAnalysis_1441_);
lean_dec(v___x_1440_);
v___x_1447_ = lean_box(0);
v_isShared_1448_ = v_isSharedCheck_1493_;
goto v_resetjp_1446_;
}
v_resetjp_1446_:
{
lean_object* v___x_1450_; 
if (v_isShared_1448_ == 0)
{
lean_ctor_set(v___x_1447_, 0, v_preprocessCaches_1425_);
v___x_1450_ = v___x_1447_;
goto v_reusejp_1449_;
}
else
{
lean_object* v_reuseFailAlloc_1492_; 
v_reuseFailAlloc_1492_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1492_, 0, v_preprocessCaches_1425_);
lean_ctor_set(v_reuseFailAlloc_1492_, 1, v_typeAnalysis_1441_);
lean_ctor_set(v_reuseFailAlloc_1492_, 2, v_target_1442_);
lean_ctor_set(v_reuseFailAlloc_1492_, 3, v_hypotheses_1443_);
lean_ctor_set(v_reuseFailAlloc_1492_, 4, v_eprBvProblem_1445_);
lean_ctor_set_uint8(v_reuseFailAlloc_1492_, sizeof(void*)*5, v_didChange_1444_);
v___x_1450_ = v_reuseFailAlloc_1492_;
goto v_reusejp_1449_;
}
v_reusejp_1449_:
{
lean_object* v___x_1451_; lean_object* v___x_1452_; 
v___x_1451_ = lean_st_ref_put(v___x_1439_, v___x_1450_);
v___x_1452_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize(v___x_1404_, v___x_1410_, v___x_1439_, v_a_840_, v_a_841_, v_a_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_);
lean_dec_ref(v___x_1410_);
lean_dec_ref(v___x_1404_);
if (lean_ptr_tag(v___x_1452_) == 0)
{
lean_object* v_a_1453_; lean_object* v___x_1454_; lean_object* v_hypotheses_1455_; lean_object* v___x_1456_; lean_object* v_caches_1457_; lean_object* v___x_1458_; lean_object* v_theoryState_1459_; lean_object* v_satExpr_1460_; lean_object* v_hypQueue_1461_; lean_object* v_usedHyps_1462_; uint8_t v_didChange_1463_; lean_object* v_solverTimeBudgetMs_1464_; lean_object* v_roundBudget_1465_; lean_object* v___x_1467_; uint8_t v_isShared_1468_; uint8_t v_isSharedCheck_1490_; 
v_a_1453_ = lean_ctor_get(v___x_1452_, 0);
lean_inc(v_a_1453_);
lean_dec_ref_known(v___x_1452_, 1);
v___x_1454_ = lean_st_ref_get(v___x_1439_);
v_hypotheses_1455_ = lean_ctor_get(v___x_1454_, 3);
lean_inc_ref(v_hypotheses_1455_);
lean_dec(v___x_1454_);
v___x_1456_ = lean_st_ref_get(v___x_1439_);
lean_dec(v___x_1439_);
v_caches_1457_ = lean_ctor_get(v___x_1456_, 0);
lean_inc_ref(v_caches_1457_);
lean_dec(v___x_1456_);
v___x_1458_ = lean_st_ref_take(v_a_836_);
v_theoryState_1459_ = lean_ctor_get(v___x_1458_, 3);
v_satExpr_1460_ = lean_ctor_get(v___x_1458_, 0);
v_hypQueue_1461_ = lean_ctor_get(v___x_1458_, 1);
v_usedHyps_1462_ = lean_ctor_get(v___x_1458_, 2);
v_didChange_1463_ = lean_ctor_get_uint8(v___x_1458_, sizeof(void*)*6);
v_solverTimeBudgetMs_1464_ = lean_ctor_get(v___x_1458_, 4);
v_roundBudget_1465_ = lean_ctor_get(v___x_1458_, 5);
v_isSharedCheck_1490_ = !lean_is_exclusive(v___x_1458_);
if (v_isSharedCheck_1490_ == 0)
{
v___x_1467_ = v___x_1458_;
v_isShared_1468_ = v_isSharedCheck_1490_;
goto v_resetjp_1466_;
}
else
{
lean_inc(v_roundBudget_1465_);
lean_inc(v_solverTimeBudgetMs_1464_);
lean_inc(v_theoryState_1459_);
lean_inc(v_usedHyps_1462_);
lean_inc(v_hypQueue_1461_);
lean_inc(v_satExpr_1460_);
lean_dec(v___x_1458_);
v___x_1467_ = lean_box(0);
v_isShared_1468_ = v_isSharedCheck_1490_;
goto v_resetjp_1466_;
}
v_resetjp_1466_:
{
lean_object* v_funState_1469_; lean_object* v_bitvecState_1470_; lean_object* v_eprState_1471_; lean_object* v_satSolver_1472_; lean_object* v___x_1474_; uint8_t v_isShared_1475_; uint8_t v_isSharedCheck_1488_; 
v_funState_1469_ = lean_ctor_get(v_theoryState_1459_, 0);
v_bitvecState_1470_ = lean_ctor_get(v_theoryState_1459_, 1);
v_eprState_1471_ = lean_ctor_get(v_theoryState_1459_, 2);
v_satSolver_1472_ = lean_ctor_get(v_theoryState_1459_, 4);
v_isSharedCheck_1488_ = !lean_is_exclusive(v_theoryState_1459_);
if (v_isSharedCheck_1488_ == 0)
{
lean_object* v_unused_1489_; 
v_unused_1489_ = lean_ctor_get(v_theoryState_1459_, 3);
lean_dec(v_unused_1489_);
v___x_1474_ = v_theoryState_1459_;
v_isShared_1475_ = v_isSharedCheck_1488_;
goto v_resetjp_1473_;
}
else
{
lean_inc(v_satSolver_1472_);
lean_inc(v_eprState_1471_);
lean_inc(v_bitvecState_1470_);
lean_inc(v_funState_1469_);
lean_dec(v_theoryState_1459_);
v___x_1474_ = lean_box(0);
v_isShared_1475_ = v_isSharedCheck_1488_;
goto v_resetjp_1473_;
}
v_resetjp_1473_:
{
lean_object* v___x_1477_; 
if (v_isShared_1475_ == 0)
{
lean_ctor_set(v___x_1474_, 3, v_caches_1457_);
v___x_1477_ = v___x_1474_;
goto v_reusejp_1476_;
}
else
{
lean_object* v_reuseFailAlloc_1487_; 
v_reuseFailAlloc_1487_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1487_, 0, v_funState_1469_);
lean_ctor_set(v_reuseFailAlloc_1487_, 1, v_bitvecState_1470_);
lean_ctor_set(v_reuseFailAlloc_1487_, 2, v_eprState_1471_);
lean_ctor_set(v_reuseFailAlloc_1487_, 3, v_caches_1457_);
lean_ctor_set(v_reuseFailAlloc_1487_, 4, v_satSolver_1472_);
v___x_1477_ = v_reuseFailAlloc_1487_;
goto v_reusejp_1476_;
}
v_reusejp_1476_:
{
lean_object* v___x_1479_; 
if (v_isShared_1468_ == 0)
{
lean_ctor_set(v___x_1467_, 3, v___x_1477_);
v___x_1479_ = v___x_1467_;
goto v_reusejp_1478_;
}
else
{
lean_object* v_reuseFailAlloc_1486_; 
v_reuseFailAlloc_1486_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1486_, 0, v_satExpr_1460_);
lean_ctor_set(v_reuseFailAlloc_1486_, 1, v_hypQueue_1461_);
lean_ctor_set(v_reuseFailAlloc_1486_, 2, v_usedHyps_1462_);
lean_ctor_set(v_reuseFailAlloc_1486_, 3, v___x_1477_);
lean_ctor_set(v_reuseFailAlloc_1486_, 4, v_solverTimeBudgetMs_1464_);
lean_ctor_set(v_reuseFailAlloc_1486_, 5, v_roundBudget_1465_);
lean_ctor_set_uint8(v_reuseFailAlloc_1486_, sizeof(void*)*6, v_didChange_1463_);
v___x_1479_ = v_reuseFailAlloc_1486_;
goto v_reusejp_1478_;
}
v_reusejp_1478_:
{
lean_object* v___x_1480_; uint8_t v___x_1481_; 
v___x_1480_ = lean_st_ref_put(v_a_836_, v___x_1479_);
v___x_1481_ = lean_unbox(v_a_1453_);
lean_dec(v_a_1453_);
if (v___x_1481_ == 0)
{
lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; 
v___x_1482_ = l_Array_append___redArg(v___x_1376_, v_hypotheses_1455_);
lean_dec_ref(v_hypotheses_1455_);
v___x_1483_ = lean_box(0);
v___x_1484_ = l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0(v___x_1483_, v___x_1482_, v_a_835_, v_a_836_, v_a_837_, v_a_838_, v_a_839_, v_a_840_, v_a_841_, v_a_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_);
lean_dec_ref(v___x_1482_);
v___y_1177_ = v_a_1185_;
v___y_1178_ = v___x_1349_;
v___y_1179_ = v___x_1484_;
goto v___jp_1176_;
}
else
{
uint8_t v___x_1485_; 
lean_dec_ref(v_hypotheses_1455_);
lean_dec_ref(v___x_1376_);
v___x_1485_ = 0;
v___y_1171_ = v___x_1349_;
v___y_1172_ = v_a_1185_;
v_a_1173_ = v___x_1485_;
goto v___jp_1170_;
}
}
}
}
}
}
else
{
lean_object* v_a_1491_; 
lean_dec(v___x_1439_);
lean_dec_ref(v___x_1376_);
v_a_1491_ = lean_ctor_get(v___x_1452_, 0);
lean_inc(v_a_1491_);
lean_dec_ref_known(v___x_1452_, 1);
v___y_1166_ = v___x_1349_;
v___y_1167_ = v_a_1185_;
v_a_1168_ = v_a_1491_;
goto v___jp_1165_;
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
lean_object* v___x_1502_; lean_object* v___x_1503_; 
lean_dec(v_snd_1374_);
lean_del_object(v___x_1187_);
v___x_1502_ = lean_box(0);
v___x_1503_ = l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0(v___x_1502_, v___x_1376_, v_a_835_, v_a_836_, v_a_837_, v_a_838_, v_a_839_, v_a_840_, v_a_841_, v_a_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_);
lean_dec_ref(v___x_1376_);
v___y_1177_ = v_a_1185_;
v___y_1178_ = v___x_1349_;
v___y_1179_ = v___x_1503_;
goto v___jp_1176_;
}
}
else
{
uint8_t v___x_1504_; 
lean_dec_ref(v_hypQueue_1352_);
lean_del_object(v___x_1187_);
v___x_1504_ = 2;
v___y_1171_ = v___x_1349_;
v___y_1172_ = v_a_1185_;
v_a_1173_ = v___x_1504_;
goto v___jp_1170_;
}
}
}
}
}
}
}
v___jp_850_:
{
lean_object* v___x_853_; lean_object* v_hypQueue_854_; lean_object* v_usedHyps_855_; uint8_t v_didChange_856_; lean_object* v_theoryState_857_; lean_object* v_solverTimeBudgetMs_858_; lean_object* v_roundBudget_859_; lean_object* v___x_861_; uint8_t v_isShared_862_; uint8_t v_isSharedCheck_870_; 
v___x_853_ = lean_st_ref_take(v___y_851_);
v_hypQueue_854_ = lean_ctor_get(v___x_853_, 1);
v_usedHyps_855_ = lean_ctor_get(v___x_853_, 2);
v_didChange_856_ = lean_ctor_get_uint8(v___x_853_, sizeof(void*)*6);
v_theoryState_857_ = lean_ctor_get(v___x_853_, 3);
v_solverTimeBudgetMs_858_ = lean_ctor_get(v___x_853_, 4);
v_roundBudget_859_ = lean_ctor_get(v___x_853_, 5);
v_isSharedCheck_870_ = !lean_is_exclusive(v___x_853_);
if (v_isSharedCheck_870_ == 0)
{
lean_object* v_unused_871_; 
v_unused_871_ = lean_ctor_get(v___x_853_, 0);
lean_dec(v_unused_871_);
v___x_861_ = v___x_853_;
v_isShared_862_ = v_isSharedCheck_870_;
goto v_resetjp_860_;
}
else
{
lean_inc(v_roundBudget_859_);
lean_inc(v_solverTimeBudgetMs_858_);
lean_inc(v_theoryState_857_);
lean_inc(v_usedHyps_855_);
lean_inc(v_hypQueue_854_);
lean_dec(v___x_853_);
v___x_861_ = lean_box(0);
v_isShared_862_ = v_isSharedCheck_870_;
goto v_resetjp_860_;
}
v_resetjp_860_:
{
lean_object* v___x_864_; 
if (v_isShared_862_ == 0)
{
lean_ctor_set(v___x_861_, 0, v_a_852_);
v___x_864_ = v___x_861_;
goto v_reusejp_863_;
}
else
{
lean_object* v_reuseFailAlloc_869_; 
v_reuseFailAlloc_869_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_869_, 0, v_a_852_);
lean_ctor_set(v_reuseFailAlloc_869_, 1, v_hypQueue_854_);
lean_ctor_set(v_reuseFailAlloc_869_, 2, v_usedHyps_855_);
lean_ctor_set(v_reuseFailAlloc_869_, 3, v_theoryState_857_);
lean_ctor_set(v_reuseFailAlloc_869_, 4, v_solverTimeBudgetMs_858_);
lean_ctor_set(v_reuseFailAlloc_869_, 5, v_roundBudget_859_);
lean_ctor_set_uint8(v_reuseFailAlloc_869_, sizeof(void*)*6, v_didChange_856_);
v___x_864_ = v_reuseFailAlloc_869_;
goto v_reusejp_863_;
}
v_reusejp_863_:
{
lean_object* v___x_865_; uint8_t v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; 
v___x_865_ = lean_st_ref_put(v___y_851_, v___x_864_);
v___x_866_ = 1;
v___x_867_ = lean_box(v___x_866_);
v___x_868_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_868_, 0, v___x_867_);
return v___x_868_;
}
}
}
v___jp_872_:
{
lean_object* v___x_888_; lean_object* v_sats_889_; size_t v_sz_890_; size_t v___x_891_; lean_object* v___x_892_; 
v___x_888_ = lean_unsigned_to_nat(0u);
v_sats_889_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___lam__0___closed__0));
v_sz_890_ = lean_array_size(v_hypQueue_873_);
v___x_891_ = ((size_t)0ULL);
v___x_892_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__1(v_hypQueue_873_, v_sz_890_, v___x_891_, v_sats_889_, v___y_874_, v___y_875_, v___y_876_, v___y_877_, v___y_878_, v___y_879_, v___y_880_, v___y_881_, v___y_882_, v___y_883_, v___y_884_, v___y_885_, v___y_886_, v___y_887_);
lean_dec_ref(v_hypQueue_873_);
if (lean_ptr_tag(v___x_892_) == 0)
{
lean_object* v_a_893_; lean_object* v___x_895_; uint8_t v_isShared_896_; uint8_t v_isSharedCheck_918_; 
v_a_893_ = lean_ctor_get(v___x_892_, 0);
v_isSharedCheck_918_ = !lean_is_exclusive(v___x_892_);
if (v_isSharedCheck_918_ == 0)
{
v___x_895_ = v___x_892_;
v_isShared_896_ = v_isSharedCheck_918_;
goto v_resetjp_894_;
}
else
{
lean_inc(v_a_893_);
lean_dec(v___x_892_);
v___x_895_ = lean_box(0);
v_isShared_896_ = v_isSharedCheck_918_;
goto v_resetjp_894_;
}
v_resetjp_894_:
{
lean_object* v___x_897_; uint8_t v___x_898_; 
v___x_897_ = lean_array_get_size(v_a_893_);
v___x_898_ = lean_nat_dec_eq(v___x_897_, v___x_888_);
if (v___x_898_ == 0)
{
lean_object* v___x_899_; lean_object* v_satExpr_900_; uint8_t v___x_901_; 
lean_del_object(v___x_895_);
v___x_899_ = lean_st_ref_get(v___y_875_);
v_satExpr_900_ = lean_ctor_get(v___x_899_, 0);
lean_inc_ref(v_satExpr_900_);
lean_dec(v___x_899_);
v___x_901_ = lean_nat_dec_lt(v___x_888_, v___x_897_);
if (v___x_901_ == 0)
{
lean_dec(v_a_893_);
v___y_851_ = v___y_875_;
v_a_852_ = v_satExpr_900_;
goto v___jp_850_;
}
else
{
size_t v___x_902_; lean_object* v___x_903_; 
v___x_902_ = lean_usize_of_nat(v___x_897_);
v___x_903_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2___redArg(v_a_893_, v___x_891_, v___x_902_, v_satExpr_900_, v___y_882_, v___y_883_, v___y_884_, v___y_885_, v___y_886_, v___y_887_);
lean_dec(v_a_893_);
if (lean_ptr_tag(v___x_903_) == 0)
{
lean_object* v_a_904_; 
v_a_904_ = lean_ctor_get(v___x_903_, 0);
lean_inc(v_a_904_);
lean_dec_ref_known(v___x_903_, 1);
v___y_851_ = v___y_875_;
v_a_852_ = v_a_904_;
goto v___jp_850_;
}
else
{
lean_object* v_a_905_; lean_object* v___x_907_; uint8_t v_isShared_908_; uint8_t v_isSharedCheck_912_; 
v_a_905_ = lean_ctor_get(v___x_903_, 0);
v_isSharedCheck_912_ = !lean_is_exclusive(v___x_903_);
if (v_isSharedCheck_912_ == 0)
{
v___x_907_ = v___x_903_;
v_isShared_908_ = v_isSharedCheck_912_;
goto v_resetjp_906_;
}
else
{
lean_inc(v_a_905_);
lean_dec(v___x_903_);
v___x_907_ = lean_box(0);
v_isShared_908_ = v_isSharedCheck_912_;
goto v_resetjp_906_;
}
v_resetjp_906_:
{
lean_object* v___x_910_; 
if (v_isShared_908_ == 0)
{
v___x_910_ = v___x_907_;
goto v_reusejp_909_;
}
else
{
lean_object* v_reuseFailAlloc_911_; 
v_reuseFailAlloc_911_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_911_, 0, v_a_905_);
v___x_910_ = v_reuseFailAlloc_911_;
goto v_reusejp_909_;
}
v_reusejp_909_:
{
return v___x_910_;
}
}
}
}
}
else
{
uint8_t v___x_913_; lean_object* v___x_914_; lean_object* v___x_916_; 
lean_dec(v_a_893_);
v___x_913_ = 2;
v___x_914_ = lean_box(v___x_913_);
if (v_isShared_896_ == 0)
{
lean_ctor_set(v___x_895_, 0, v___x_914_);
v___x_916_ = v___x_895_;
goto v_reusejp_915_;
}
else
{
lean_object* v_reuseFailAlloc_917_; 
v_reuseFailAlloc_917_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_917_, 0, v___x_914_);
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
else
{
lean_object* v_a_919_; lean_object* v___x_921_; uint8_t v_isShared_922_; uint8_t v_isSharedCheck_926_; 
v_a_919_ = lean_ctor_get(v___x_892_, 0);
v_isSharedCheck_926_ = !lean_is_exclusive(v___x_892_);
if (v_isSharedCheck_926_ == 0)
{
v___x_921_ = v___x_892_;
v_isShared_922_ = v_isSharedCheck_926_;
goto v_resetjp_920_;
}
else
{
lean_inc(v_a_919_);
lean_dec(v___x_892_);
v___x_921_ = lean_box(0);
v_isShared_922_ = v_isSharedCheck_926_;
goto v_resetjp_920_;
}
v_resetjp_920_:
{
lean_object* v___x_924_; 
if (v_isShared_922_ == 0)
{
v___x_924_ = v___x_921_;
goto v_reusejp_923_;
}
else
{
lean_object* v_reuseFailAlloc_925_; 
v_reuseFailAlloc_925_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_925_, 0, v_a_919_);
v___x_924_ = v_reuseFailAlloc_925_;
goto v_reusejp_923_;
}
v_reusejp_923_:
{
return v___x_924_;
}
}
}
}
v___jp_927_:
{
lean_object* v___x_943_; lean_object* v___x_944_; uint8_t v___x_945_; 
v___x_943_ = lean_array_get_size(v_hypQueue_928_);
v___x_944_ = lean_unsigned_to_nat(0u);
v___x_945_ = lean_nat_dec_eq(v___x_943_, v___x_944_);
if (v___x_945_ == 0)
{
lean_object* v_bs_946_; lean_object* v___x_947_; size_t v_sz_948_; size_t v___x_949_; lean_object* v___x_950_; lean_object* v_fst_951_; lean_object* v_snd_952_; size_t v_sz_953_; lean_object* v_hypQueue_954_; lean_object* v___x_955_; uint8_t v___x_956_; 
v_bs_946_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__0));
v___x_947_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__1));
v_sz_948_ = lean_array_size(v_hypQueue_928_);
v___x_949_ = ((size_t)0ULL);
v___x_950_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__3(v_hypQueue_928_, v_sz_948_, v___x_949_, v___x_947_);
lean_dec_ref(v_hypQueue_928_);
v_fst_951_ = lean_ctor_get(v___x_950_, 0);
lean_inc(v_fst_951_);
v_snd_952_ = lean_ctor_get(v___x_950_, 1);
lean_inc(v_snd_952_);
lean_dec_ref(v___x_950_);
v_sz_953_ = lean_array_size(v_fst_951_);
v_hypQueue_954_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__4(v_sz_953_, v___x_949_, v_fst_951_);
v___x_955_ = lean_array_get_size(v_snd_952_);
v___x_956_ = lean_nat_dec_eq(v___x_955_, v___x_944_);
if (v___x_956_ == 0)
{
lean_object* v_goal_957_; lean_object* v_tacticContext_958_; lean_object* v___x_959_; lean_object* v_config_960_; lean_object* v_mode_961_; lean_object* v_timeout_962_; uint8_t v_trimProofs_963_; uint8_t v_binaryProofs_964_; uint8_t v_acNf_965_; uint8_t v_andFlattening_966_; uint8_t v_embeddedConstraintSubst_967_; uint8_t v_graphviz_968_; lean_object* v_maxSteps_969_; uint8_t v_solverMode_970_; uint8_t v_uf_971_; lean_object* v_cegarRounds_972_; uint8_t v_eprSymBreak_973_; uint8_t v_eprProjections_974_; uint8_t v_eprRepairStratification_975_; lean_object* v___x_977_; uint8_t v_isShared_978_; uint8_t v_isSharedCheck_1089_; 
v_goal_957_ = lean_ctor_get(v___y_929_, 0);
v_tacticContext_958_ = lean_ctor_get(v___y_929_, 2);
lean_inc_ref(v_tacticContext_958_);
v___x_959_ = l_Lean_Meta_Tactic_BVDecide_TacticContext_preProcessContext(v_tacticContext_958_);
v_config_960_ = lean_ctor_get(v___x_959_, 0);
lean_inc_ref(v_config_960_);
v_mode_961_ = lean_ctor_get(v___x_959_, 1);
lean_inc(v_mode_961_);
lean_dec_ref(v___x_959_);
v_timeout_962_ = lean_ctor_get(v_config_960_, 0);
v_trimProofs_963_ = lean_ctor_get_uint8(v_config_960_, sizeof(void*)*3);
v_binaryProofs_964_ = lean_ctor_get_uint8(v_config_960_, sizeof(void*)*3 + 1);
v_acNf_965_ = lean_ctor_get_uint8(v_config_960_, sizeof(void*)*3 + 2);
v_andFlattening_966_ = lean_ctor_get_uint8(v_config_960_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_967_ = lean_ctor_get_uint8(v_config_960_, sizeof(void*)*3 + 4);
v_graphviz_968_ = lean_ctor_get_uint8(v_config_960_, sizeof(void*)*3 + 8);
v_maxSteps_969_ = lean_ctor_get(v_config_960_, 1);
v_solverMode_970_ = lean_ctor_get_uint8(v_config_960_, sizeof(void*)*3 + 10);
v_uf_971_ = lean_ctor_get_uint8(v_config_960_, sizeof(void*)*3 + 11);
v_cegarRounds_972_ = lean_ctor_get(v_config_960_, 2);
v_eprSymBreak_973_ = lean_ctor_get_uint8(v_config_960_, sizeof(void*)*3 + 13);
v_eprProjections_974_ = lean_ctor_get_uint8(v_config_960_, sizeof(void*)*3 + 14);
v_eprRepairStratification_975_ = lean_ctor_get_uint8(v_config_960_, sizeof(void*)*3 + 15);
v_isSharedCheck_1089_ = !lean_is_exclusive(v_config_960_);
if (v_isSharedCheck_1089_ == 0)
{
v___x_977_ = v_config_960_;
v_isShared_978_ = v_isSharedCheck_1089_;
goto v_resetjp_976_;
}
else
{
lean_inc(v_cegarRounds_972_);
lean_inc(v_maxSteps_969_);
lean_inc(v_timeout_962_);
lean_dec(v_config_960_);
v___x_977_ = lean_box(0);
v_isShared_978_ = v_isSharedCheck_1089_;
goto v_resetjp_976_;
}
v_resetjp_976_:
{
size_t v_sz_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_984_; 
v_sz_979_ = lean_array_size(v_snd_952_);
v___x_980_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__4(v_sz_979_, v___x_949_, v_snd_952_);
v___x_981_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_981_, 0, v___x_980_);
lean_inc(v_goal_957_);
v___x_982_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_982_, 0, v_goal_957_);
if (v_isShared_978_ == 0)
{
v___x_984_ = v___x_977_;
goto v_reusejp_983_;
}
else
{
lean_object* v_reuseFailAlloc_1088_; 
v_reuseFailAlloc_1088_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_1088_, 0, v_timeout_962_);
lean_ctor_set(v_reuseFailAlloc_1088_, 1, v_maxSteps_969_);
lean_ctor_set(v_reuseFailAlloc_1088_, 2, v_cegarRounds_972_);
lean_ctor_set_uint8(v_reuseFailAlloc_1088_, sizeof(void*)*3, v_trimProofs_963_);
lean_ctor_set_uint8(v_reuseFailAlloc_1088_, sizeof(void*)*3 + 1, v_binaryProofs_964_);
lean_ctor_set_uint8(v_reuseFailAlloc_1088_, sizeof(void*)*3 + 2, v_acNf_965_);
lean_ctor_set_uint8(v_reuseFailAlloc_1088_, sizeof(void*)*3 + 3, v_andFlattening_966_);
lean_ctor_set_uint8(v_reuseFailAlloc_1088_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_967_);
lean_ctor_set_uint8(v_reuseFailAlloc_1088_, sizeof(void*)*3 + 8, v_graphviz_968_);
lean_ctor_set_uint8(v_reuseFailAlloc_1088_, sizeof(void*)*3 + 10, v_solverMode_970_);
lean_ctor_set_uint8(v_reuseFailAlloc_1088_, sizeof(void*)*3 + 11, v_uf_971_);
lean_ctor_set_uint8(v_reuseFailAlloc_1088_, sizeof(void*)*3 + 13, v_eprSymBreak_973_);
lean_ctor_set_uint8(v_reuseFailAlloc_1088_, sizeof(void*)*3 + 14, v_eprProjections_974_);
lean_ctor_set_uint8(v_reuseFailAlloc_1088_, sizeof(void*)*3 + 15, v_eprRepairStratification_975_);
v___x_984_ = v_reuseFailAlloc_1088_;
goto v_reusejp_983_;
}
v_reusejp_983_:
{
lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v_theoryState_988_; lean_object* v_satExpr_989_; lean_object* v_hypQueue_990_; lean_object* v_usedHyps_991_; uint8_t v_didChange_992_; lean_object* v_solverTimeBudgetMs_993_; lean_object* v_roundBudget_994_; lean_object* v___x_996_; uint8_t v_isShared_997_; uint8_t v_isSharedCheck_1087_; 
lean_ctor_set_uint8(v___x_984_, sizeof(void*)*3 + 5, v___x_956_);
lean_ctor_set_uint8(v___x_984_, sizeof(void*)*3 + 6, v___x_956_);
lean_ctor_set_uint8(v___x_984_, sizeof(void*)*3 + 7, v___x_956_);
lean_ctor_set_uint8(v___x_984_, sizeof(void*)*3 + 9, v___x_956_);
lean_ctor_set_uint8(v___x_984_, sizeof(void*)*3 + 12, v___x_956_);
v___x_985_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__2));
v___x_986_ = l_Lean_Meta_Tactic_BVDecide_Normalize_PreProcessContext_new(v_mode_961_, v___x_984_, v___x_985_);
v___x_987_ = lean_st_ref_take(v___y_930_);
v_theoryState_988_ = lean_ctor_get(v___x_987_, 3);
v_satExpr_989_ = lean_ctor_get(v___x_987_, 0);
v_hypQueue_990_ = lean_ctor_get(v___x_987_, 1);
v_usedHyps_991_ = lean_ctor_get(v___x_987_, 2);
v_didChange_992_ = lean_ctor_get_uint8(v___x_987_, sizeof(void*)*6);
v_solverTimeBudgetMs_993_ = lean_ctor_get(v___x_987_, 4);
v_roundBudget_994_ = lean_ctor_get(v___x_987_, 5);
v_isSharedCheck_1087_ = !lean_is_exclusive(v___x_987_);
if (v_isSharedCheck_1087_ == 0)
{
v___x_996_ = v___x_987_;
v_isShared_997_ = v_isSharedCheck_1087_;
goto v_resetjp_995_;
}
else
{
lean_inc(v_roundBudget_994_);
lean_inc(v_solverTimeBudgetMs_993_);
lean_inc(v_theoryState_988_);
lean_inc(v_usedHyps_991_);
lean_inc(v_hypQueue_990_);
lean_inc(v_satExpr_989_);
lean_dec(v___x_987_);
v___x_996_ = lean_box(0);
v_isShared_997_ = v_isSharedCheck_1087_;
goto v_resetjp_995_;
}
v_resetjp_995_:
{
lean_object* v_funState_998_; lean_object* v_bitvecState_999_; lean_object* v_eprState_1000_; lean_object* v_preprocessCaches_1001_; lean_object* v_satSolver_1002_; lean_object* v___x_1004_; uint8_t v_isShared_1005_; uint8_t v_isSharedCheck_1086_; 
v_funState_998_ = lean_ctor_get(v_theoryState_988_, 0);
v_bitvecState_999_ = lean_ctor_get(v_theoryState_988_, 1);
v_eprState_1000_ = lean_ctor_get(v_theoryState_988_, 2);
v_preprocessCaches_1001_ = lean_ctor_get(v_theoryState_988_, 3);
v_satSolver_1002_ = lean_ctor_get(v_theoryState_988_, 4);
v_isSharedCheck_1086_ = !lean_is_exclusive(v_theoryState_988_);
if (v_isSharedCheck_1086_ == 0)
{
v___x_1004_ = v_theoryState_988_;
v_isShared_1005_ = v_isSharedCheck_1086_;
goto v_resetjp_1003_;
}
else
{
lean_inc(v_satSolver_1002_);
lean_inc(v_preprocessCaches_1001_);
lean_inc(v_eprState_1000_);
lean_inc(v_bitvecState_999_);
lean_inc(v_funState_998_);
lean_dec(v_theoryState_988_);
v___x_1004_ = lean_box(0);
v_isShared_1005_ = v_isSharedCheck_1086_;
goto v_resetjp_1003_;
}
v_resetjp_1003_:
{
lean_object* v___x_1006_; lean_object* v___x_1008_; 
v___x_1006_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__5);
if (v_isShared_1005_ == 0)
{
lean_ctor_set(v___x_1004_, 3, v___x_1006_);
v___x_1008_ = v___x_1004_;
goto v_reusejp_1007_;
}
else
{
lean_object* v_reuseFailAlloc_1085_; 
v_reuseFailAlloc_1085_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1085_, 0, v_funState_998_);
lean_ctor_set(v_reuseFailAlloc_1085_, 1, v_bitvecState_999_);
lean_ctor_set(v_reuseFailAlloc_1085_, 2, v_eprState_1000_);
lean_ctor_set(v_reuseFailAlloc_1085_, 3, v___x_1006_);
lean_ctor_set(v_reuseFailAlloc_1085_, 4, v_satSolver_1002_);
v___x_1008_ = v_reuseFailAlloc_1085_;
goto v_reusejp_1007_;
}
v_reusejp_1007_:
{
lean_object* v___x_1010_; 
if (v_isShared_997_ == 0)
{
lean_ctor_set(v___x_996_, 3, v___x_1008_);
v___x_1010_ = v___x_996_;
goto v_reusejp_1009_;
}
else
{
lean_object* v_reuseFailAlloc_1084_; 
v_reuseFailAlloc_1084_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1084_, 0, v_satExpr_989_);
lean_ctor_set(v_reuseFailAlloc_1084_, 1, v_hypQueue_990_);
lean_ctor_set(v_reuseFailAlloc_1084_, 2, v_usedHyps_991_);
lean_ctor_set(v_reuseFailAlloc_1084_, 3, v___x_1008_);
lean_ctor_set(v_reuseFailAlloc_1084_, 4, v_solverTimeBudgetMs_993_);
lean_ctor_set(v_reuseFailAlloc_1084_, 5, v_roundBudget_994_);
lean_ctor_set_uint8(v_reuseFailAlloc_1084_, sizeof(void*)*6, v_didChange_992_);
v___x_1010_ = v_reuseFailAlloc_1084_;
goto v_reusejp_1009_;
}
v_reusejp_1009_:
{
lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v_typeAnalysis_1017_; lean_object* v_target_1018_; lean_object* v_hypotheses_1019_; uint8_t v_didChange_1020_; lean_object* v_eprBvProblem_1021_; lean_object* v___x_1023_; uint8_t v_isShared_1024_; uint8_t v_isSharedCheck_1082_; 
v___x_1011_ = lean_st_ref_put(v___y_930_, v___x_1010_);
v___x_1012_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__8);
v___x_1013_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10, &l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___closed__10);
v___x_1014_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_1014_, 0, v___x_1006_);
lean_ctor_set(v___x_1014_, 1, v___x_1012_);
lean_ctor_set(v___x_1014_, 2, v___x_982_);
lean_ctor_set(v___x_1014_, 3, v_bs_946_);
lean_ctor_set(v___x_1014_, 4, v___x_1013_);
lean_ctor_set_uint8(v___x_1014_, sizeof(void*)*5, v___x_956_);
v___x_1015_ = lean_st_mk_ref(v___x_1014_);
v___x_1016_ = lean_st_ref_take(v___x_1015_);
v_typeAnalysis_1017_ = lean_ctor_get(v___x_1016_, 1);
v_target_1018_ = lean_ctor_get(v___x_1016_, 2);
v_hypotheses_1019_ = lean_ctor_get(v___x_1016_, 3);
v_didChange_1020_ = lean_ctor_get_uint8(v___x_1016_, sizeof(void*)*5);
v_eprBvProblem_1021_ = lean_ctor_get(v___x_1016_, 4);
v_isSharedCheck_1082_ = !lean_is_exclusive(v___x_1016_);
if (v_isSharedCheck_1082_ == 0)
{
lean_object* v_unused_1083_; 
v_unused_1083_ = lean_ctor_get(v___x_1016_, 0);
lean_dec(v_unused_1083_);
v___x_1023_ = v___x_1016_;
v_isShared_1024_ = v_isSharedCheck_1082_;
goto v_resetjp_1022_;
}
else
{
lean_inc(v_eprBvProblem_1021_);
lean_inc(v_hypotheses_1019_);
lean_inc(v_target_1018_);
lean_inc(v_typeAnalysis_1017_);
lean_dec(v___x_1016_);
v___x_1023_ = lean_box(0);
v_isShared_1024_ = v_isSharedCheck_1082_;
goto v_resetjp_1022_;
}
v_resetjp_1022_:
{
lean_object* v___x_1026_; 
if (v_isShared_1024_ == 0)
{
lean_ctor_set(v___x_1023_, 0, v_preprocessCaches_1001_);
v___x_1026_ = v___x_1023_;
goto v_reusejp_1025_;
}
else
{
lean_object* v_reuseFailAlloc_1081_; 
v_reuseFailAlloc_1081_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1081_, 0, v_preprocessCaches_1001_);
lean_ctor_set(v_reuseFailAlloc_1081_, 1, v_typeAnalysis_1017_);
lean_ctor_set(v_reuseFailAlloc_1081_, 2, v_target_1018_);
lean_ctor_set(v_reuseFailAlloc_1081_, 3, v_hypotheses_1019_);
lean_ctor_set(v_reuseFailAlloc_1081_, 4, v_eprBvProblem_1021_);
lean_ctor_set_uint8(v_reuseFailAlloc_1081_, sizeof(void*)*5, v_didChange_1020_);
v___x_1026_ = v_reuseFailAlloc_1081_;
goto v_reusejp_1025_;
}
v_reusejp_1025_:
{
lean_object* v___x_1027_; lean_object* v___x_1028_; 
v___x_1027_ = lean_st_ref_put(v___x_1015_, v___x_1026_);
v___x_1028_ = l_Lean_Meta_Tactic_BVDecide_Normalize_bvNormalize(v___x_981_, v___x_986_, v___x_1015_, v___y_934_, v___y_935_, v___y_936_, v___y_937_, v___y_938_, v___y_939_, v___y_940_, v___y_941_, v___y_942_);
lean_dec_ref(v___x_986_);
lean_dec_ref_known(v___x_981_, 1);
if (lean_ptr_tag(v___x_1028_) == 0)
{
lean_object* v_a_1029_; lean_object* v___x_1031_; uint8_t v_isShared_1032_; uint8_t v_isSharedCheck_1072_; 
v_a_1029_ = lean_ctor_get(v___x_1028_, 0);
v_isSharedCheck_1072_ = !lean_is_exclusive(v___x_1028_);
if (v_isSharedCheck_1072_ == 0)
{
v___x_1031_ = v___x_1028_;
v_isShared_1032_ = v_isSharedCheck_1072_;
goto v_resetjp_1030_;
}
else
{
lean_inc(v_a_1029_);
lean_dec(v___x_1028_);
v___x_1031_ = lean_box(0);
v_isShared_1032_ = v_isSharedCheck_1072_;
goto v_resetjp_1030_;
}
v_resetjp_1030_:
{
lean_object* v___x_1033_; lean_object* v_hypotheses_1034_; lean_object* v___x_1035_; lean_object* v_caches_1036_; lean_object* v___x_1037_; lean_object* v_theoryState_1038_; lean_object* v_satExpr_1039_; lean_object* v_hypQueue_1040_; lean_object* v_usedHyps_1041_; uint8_t v_didChange_1042_; lean_object* v_solverTimeBudgetMs_1043_; lean_object* v_roundBudget_1044_; lean_object* v___x_1046_; uint8_t v_isShared_1047_; uint8_t v_isSharedCheck_1071_; 
v___x_1033_ = lean_st_ref_get(v___x_1015_);
v_hypotheses_1034_ = lean_ctor_get(v___x_1033_, 3);
lean_inc_ref(v_hypotheses_1034_);
lean_dec(v___x_1033_);
v___x_1035_ = lean_st_ref_get(v___x_1015_);
lean_dec(v___x_1015_);
v_caches_1036_ = lean_ctor_get(v___x_1035_, 0);
lean_inc_ref(v_caches_1036_);
lean_dec(v___x_1035_);
v___x_1037_ = lean_st_ref_take(v___y_930_);
v_theoryState_1038_ = lean_ctor_get(v___x_1037_, 3);
v_satExpr_1039_ = lean_ctor_get(v___x_1037_, 0);
v_hypQueue_1040_ = lean_ctor_get(v___x_1037_, 1);
v_usedHyps_1041_ = lean_ctor_get(v___x_1037_, 2);
v_didChange_1042_ = lean_ctor_get_uint8(v___x_1037_, sizeof(void*)*6);
v_solverTimeBudgetMs_1043_ = lean_ctor_get(v___x_1037_, 4);
v_roundBudget_1044_ = lean_ctor_get(v___x_1037_, 5);
v_isSharedCheck_1071_ = !lean_is_exclusive(v___x_1037_);
if (v_isSharedCheck_1071_ == 0)
{
v___x_1046_ = v___x_1037_;
v_isShared_1047_ = v_isSharedCheck_1071_;
goto v_resetjp_1045_;
}
else
{
lean_inc(v_roundBudget_1044_);
lean_inc(v_solverTimeBudgetMs_1043_);
lean_inc(v_theoryState_1038_);
lean_inc(v_usedHyps_1041_);
lean_inc(v_hypQueue_1040_);
lean_inc(v_satExpr_1039_);
lean_dec(v___x_1037_);
v___x_1046_ = lean_box(0);
v_isShared_1047_ = v_isSharedCheck_1071_;
goto v_resetjp_1045_;
}
v_resetjp_1045_:
{
lean_object* v_funState_1048_; lean_object* v_bitvecState_1049_; lean_object* v_eprState_1050_; lean_object* v_satSolver_1051_; lean_object* v___x_1053_; uint8_t v_isShared_1054_; uint8_t v_isSharedCheck_1069_; 
v_funState_1048_ = lean_ctor_get(v_theoryState_1038_, 0);
v_bitvecState_1049_ = lean_ctor_get(v_theoryState_1038_, 1);
v_eprState_1050_ = lean_ctor_get(v_theoryState_1038_, 2);
v_satSolver_1051_ = lean_ctor_get(v_theoryState_1038_, 4);
v_isSharedCheck_1069_ = !lean_is_exclusive(v_theoryState_1038_);
if (v_isSharedCheck_1069_ == 0)
{
lean_object* v_unused_1070_; 
v_unused_1070_ = lean_ctor_get(v_theoryState_1038_, 3);
lean_dec(v_unused_1070_);
v___x_1053_ = v_theoryState_1038_;
v_isShared_1054_ = v_isSharedCheck_1069_;
goto v_resetjp_1052_;
}
else
{
lean_inc(v_satSolver_1051_);
lean_inc(v_eprState_1050_);
lean_inc(v_bitvecState_1049_);
lean_inc(v_funState_1048_);
lean_dec(v_theoryState_1038_);
v___x_1053_ = lean_box(0);
v_isShared_1054_ = v_isSharedCheck_1069_;
goto v_resetjp_1052_;
}
v_resetjp_1052_:
{
lean_object* v___x_1056_; 
if (v_isShared_1054_ == 0)
{
lean_ctor_set(v___x_1053_, 3, v_caches_1036_);
v___x_1056_ = v___x_1053_;
goto v_reusejp_1055_;
}
else
{
lean_object* v_reuseFailAlloc_1068_; 
v_reuseFailAlloc_1068_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1068_, 0, v_funState_1048_);
lean_ctor_set(v_reuseFailAlloc_1068_, 1, v_bitvecState_1049_);
lean_ctor_set(v_reuseFailAlloc_1068_, 2, v_eprState_1050_);
lean_ctor_set(v_reuseFailAlloc_1068_, 3, v_caches_1036_);
lean_ctor_set(v_reuseFailAlloc_1068_, 4, v_satSolver_1051_);
v___x_1056_ = v_reuseFailAlloc_1068_;
goto v_reusejp_1055_;
}
v_reusejp_1055_:
{
lean_object* v___x_1058_; 
if (v_isShared_1047_ == 0)
{
lean_ctor_set(v___x_1046_, 3, v___x_1056_);
v___x_1058_ = v___x_1046_;
goto v_reusejp_1057_;
}
else
{
lean_object* v_reuseFailAlloc_1067_; 
v_reuseFailAlloc_1067_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1067_, 0, v_satExpr_1039_);
lean_ctor_set(v_reuseFailAlloc_1067_, 1, v_hypQueue_1040_);
lean_ctor_set(v_reuseFailAlloc_1067_, 2, v_usedHyps_1041_);
lean_ctor_set(v_reuseFailAlloc_1067_, 3, v___x_1056_);
lean_ctor_set(v_reuseFailAlloc_1067_, 4, v_solverTimeBudgetMs_1043_);
lean_ctor_set(v_reuseFailAlloc_1067_, 5, v_roundBudget_1044_);
lean_ctor_set_uint8(v_reuseFailAlloc_1067_, sizeof(void*)*6, v_didChange_1042_);
v___x_1058_ = v_reuseFailAlloc_1067_;
goto v_reusejp_1057_;
}
v_reusejp_1057_:
{
lean_object* v___x_1059_; uint8_t v___x_1060_; 
v___x_1059_ = lean_st_ref_put(v___y_930_, v___x_1058_);
v___x_1060_ = lean_unbox(v_a_1029_);
lean_dec(v_a_1029_);
if (v___x_1060_ == 0)
{
lean_object* v___x_1061_; 
lean_del_object(v___x_1031_);
v___x_1061_ = l_Array_append___redArg(v_hypQueue_954_, v_hypotheses_1034_);
lean_dec_ref(v_hypotheses_1034_);
v_hypQueue_873_ = v___x_1061_;
v___y_874_ = v___y_929_;
v___y_875_ = v___y_930_;
v___y_876_ = v___y_931_;
v___y_877_ = v___y_932_;
v___y_878_ = v___y_933_;
v___y_879_ = v___y_934_;
v___y_880_ = v___y_935_;
v___y_881_ = v___y_936_;
v___y_882_ = v___y_937_;
v___y_883_ = v___y_938_;
v___y_884_ = v___y_939_;
v___y_885_ = v___y_940_;
v___y_886_ = v___y_941_;
v___y_887_ = v___y_942_;
goto v___jp_872_;
}
else
{
uint8_t v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1065_; 
lean_dec_ref(v_hypotheses_1034_);
lean_dec_ref(v_hypQueue_954_);
v___x_1062_ = 0;
v___x_1063_ = lean_box(v___x_1062_);
if (v_isShared_1032_ == 0)
{
lean_ctor_set(v___x_1031_, 0, v___x_1063_);
v___x_1065_ = v___x_1031_;
goto v_reusejp_1064_;
}
else
{
lean_object* v_reuseFailAlloc_1066_; 
v_reuseFailAlloc_1066_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1066_, 0, v___x_1063_);
v___x_1065_ = v_reuseFailAlloc_1066_;
goto v_reusejp_1064_;
}
v_reusejp_1064_:
{
return v___x_1065_;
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
lean_object* v_a_1073_; lean_object* v___x_1075_; uint8_t v_isShared_1076_; uint8_t v_isSharedCheck_1080_; 
lean_dec(v___x_1015_);
lean_dec_ref(v_hypQueue_954_);
v_a_1073_ = lean_ctor_get(v___x_1028_, 0);
v_isSharedCheck_1080_ = !lean_is_exclusive(v___x_1028_);
if (v_isSharedCheck_1080_ == 0)
{
v___x_1075_ = v___x_1028_;
v_isShared_1076_ = v_isSharedCheck_1080_;
goto v_resetjp_1074_;
}
else
{
lean_inc(v_a_1073_);
lean_dec(v___x_1028_);
v___x_1075_ = lean_box(0);
v_isShared_1076_ = v_isSharedCheck_1080_;
goto v_resetjp_1074_;
}
v_resetjp_1074_:
{
lean_object* v___x_1078_; 
if (v_isShared_1076_ == 0)
{
v___x_1078_ = v___x_1075_;
goto v_reusejp_1077_;
}
else
{
lean_object* v_reuseFailAlloc_1079_; 
v_reuseFailAlloc_1079_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1079_, 0, v_a_1073_);
v___x_1078_ = v_reuseFailAlloc_1079_;
goto v_reusejp_1077_;
}
v_reusejp_1077_:
{
return v___x_1078_;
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
lean_dec(v_snd_952_);
v_hypQueue_873_ = v_hypQueue_954_;
v___y_874_ = v___y_929_;
v___y_875_ = v___y_930_;
v___y_876_ = v___y_931_;
v___y_877_ = v___y_932_;
v___y_878_ = v___y_933_;
v___y_879_ = v___y_934_;
v___y_880_ = v___y_935_;
v___y_881_ = v___y_936_;
v___y_882_ = v___y_937_;
v___y_883_ = v___y_938_;
v___y_884_ = v___y_939_;
v___y_885_ = v___y_940_;
v___y_886_ = v___y_941_;
v___y_887_ = v___y_942_;
goto v___jp_872_;
}
}
else
{
uint8_t v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; 
lean_dec_ref(v_hypQueue_928_);
v___x_1090_ = 2;
v___x_1091_ = lean_box(v___x_1090_);
v___x_1092_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1092_, 0, v___x_1091_);
return v___x_1092_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps___boxed(lean_object* v_a_1528_, lean_object* v_a_1529_, lean_object* v_a_1530_, lean_object* v_a_1531_, lean_object* v_a_1532_, lean_object* v_a_1533_, lean_object* v_a_1534_, lean_object* v_a_1535_, lean_object* v_a_1536_, lean_object* v_a_1537_, lean_object* v_a_1538_, lean_object* v_a_1539_, lean_object* v_a_1540_, lean_object* v_a_1541_, lean_object* v_a_1542_){
_start:
{
lean_object* v_res_1543_; 
v_res_1543_ = l_Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps(v_a_1528_, v_a_1529_, v_a_1530_, v_a_1531_, v_a_1532_, v_a_1533_, v_a_1534_, v_a_1535_, v_a_1536_, v_a_1537_, v_a_1538_, v_a_1539_, v_a_1540_, v_a_1541_);
lean_dec(v_a_1541_);
lean_dec_ref(v_a_1540_);
lean_dec(v_a_1539_);
lean_dec_ref(v_a_1538_);
lean_dec(v_a_1537_);
lean_dec_ref(v_a_1536_);
lean_dec(v_a_1535_);
lean_dec_ref(v_a_1534_);
lean_dec(v_a_1533_);
lean_dec(v_a_1532_);
lean_dec_ref(v_a_1531_);
lean_dec(v_a_1530_);
lean_dec(v_a_1529_);
lean_dec_ref(v_a_1528_);
return v_res_1543_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0(lean_object* v_00_u03b1_1544_, lean_object* v_msg_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_){
_start:
{
lean_object* v___x_1561_; 
v___x_1561_ = l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0___redArg(v_msg_1545_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_);
return v___x_1561_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0___boxed(lean_object** _args){
lean_object* v_00_u03b1_1562_ = _args[0];
lean_object* v_msg_1563_ = _args[1];
lean_object* v___y_1564_ = _args[2];
lean_object* v___y_1565_ = _args[3];
lean_object* v___y_1566_ = _args[4];
lean_object* v___y_1567_ = _args[5];
lean_object* v___y_1568_ = _args[6];
lean_object* v___y_1569_ = _args[7];
lean_object* v___y_1570_ = _args[8];
lean_object* v___y_1571_ = _args[9];
lean_object* v___y_1572_ = _args[10];
lean_object* v___y_1573_ = _args[11];
lean_object* v___y_1574_ = _args[12];
lean_object* v___y_1575_ = _args[13];
lean_object* v___y_1576_ = _args[14];
lean_object* v___y_1577_ = _args[15];
lean_object* v___y_1578_ = _args[16];
_start:
{
lean_object* v_res_1579_; 
v_res_1579_ = l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__0(v_00_u03b1_1562_, v_msg_1563_, v___y_1564_, v___y_1565_, v___y_1566_, v___y_1567_, v___y_1568_, v___y_1569_, v___y_1570_, v___y_1571_, v___y_1572_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_, v___y_1577_);
lean_dec(v___y_1577_);
lean_dec_ref(v___y_1576_);
lean_dec(v___y_1575_);
lean_dec_ref(v___y_1574_);
lean_dec(v___y_1573_);
lean_dec_ref(v___y_1572_);
lean_dec(v___y_1571_);
lean_dec_ref(v___y_1570_);
lean_dec(v___y_1569_);
lean_dec(v___y_1568_);
lean_dec_ref(v___y_1567_);
lean_dec(v___y_1566_);
lean_dec(v___y_1565_);
lean_dec_ref(v___y_1564_);
return v_res_1579_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2(lean_object* v_as_1580_, size_t v_i_1581_, size_t v_stop_1582_, lean_object* v_b_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_){
_start:
{
lean_object* v___x_1599_; 
v___x_1599_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2___redArg(v_as_1580_, v_i_1581_, v_stop_1582_, v_b_1583_, v___y_1592_, v___y_1593_, v___y_1594_, v___y_1595_, v___y_1596_, v___y_1597_);
return v___x_1599_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2___boxed(lean_object** _args){
lean_object* v_as_1600_ = _args[0];
lean_object* v_i_1601_ = _args[1];
lean_object* v_stop_1602_ = _args[2];
lean_object* v_b_1603_ = _args[3];
lean_object* v___y_1604_ = _args[4];
lean_object* v___y_1605_ = _args[5];
lean_object* v___y_1606_ = _args[6];
lean_object* v___y_1607_ = _args[7];
lean_object* v___y_1608_ = _args[8];
lean_object* v___y_1609_ = _args[9];
lean_object* v___y_1610_ = _args[10];
lean_object* v___y_1611_ = _args[11];
lean_object* v___y_1612_ = _args[12];
lean_object* v___y_1613_ = _args[13];
lean_object* v___y_1614_ = _args[14];
lean_object* v___y_1615_ = _args[15];
lean_object* v___y_1616_ = _args[16];
lean_object* v___y_1617_ = _args[17];
lean_object* v___y_1618_ = _args[18];
_start:
{
size_t v_i_boxed_1619_; size_t v_stop_boxed_1620_; lean_object* v_res_1621_; 
v_i_boxed_1619_ = lean_unbox_usize(v_i_1601_);
lean_dec(v_i_1601_);
v_stop_boxed_1620_ = lean_unbox_usize(v_stop_1602_);
lean_dec(v_stop_1602_);
v_res_1621_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__2(v_as_1600_, v_i_boxed_1619_, v_stop_boxed_1620_, v_b_1603_, v___y_1604_, v___y_1605_, v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_, v___y_1610_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_, v___y_1615_, v___y_1616_, v___y_1617_);
lean_dec(v___y_1617_);
lean_dec_ref(v___y_1616_);
lean_dec(v___y_1615_);
lean_dec_ref(v___y_1614_);
lean_dec(v___y_1613_);
lean_dec_ref(v___y_1612_);
lean_dec(v___y_1611_);
lean_dec_ref(v___y_1610_);
lean_dec(v___y_1609_);
lean_dec(v___y_1608_);
lean_dec_ref(v___y_1607_);
lean_dec(v___y_1606_);
lean_dec(v___y_1605_);
lean_dec_ref(v___y_1604_);
lean_dec_ref(v_as_1600_);
return v_res_1621_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9(lean_object* v_00_u03b1_1622_, lean_object* v_x_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_, lean_object* v___y_1627_, lean_object* v___y_1628_, lean_object* v___y_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_, lean_object* v___y_1634_, lean_object* v___y_1635_, lean_object* v___y_1636_, lean_object* v___y_1637_){
_start:
{
lean_object* v___x_1639_; 
v___x_1639_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9___redArg(v_x_1623_);
return v___x_1639_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9___boxed(lean_object** _args){
lean_object* v_00_u03b1_1640_ = _args[0];
lean_object* v_x_1641_ = _args[1];
lean_object* v___y_1642_ = _args[2];
lean_object* v___y_1643_ = _args[3];
lean_object* v___y_1644_ = _args[4];
lean_object* v___y_1645_ = _args[5];
lean_object* v___y_1646_ = _args[6];
lean_object* v___y_1647_ = _args[7];
lean_object* v___y_1648_ = _args[8];
lean_object* v___y_1649_ = _args[9];
lean_object* v___y_1650_ = _args[10];
lean_object* v___y_1651_ = _args[11];
lean_object* v___y_1652_ = _args[12];
lean_object* v___y_1653_ = _args[13];
lean_object* v___y_1654_ = _args[14];
lean_object* v___y_1655_ = _args[15];
lean_object* v___y_1656_ = _args[16];
_start:
{
lean_object* v_res_1657_; 
v_res_1657_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__9(v_00_u03b1_1640_, v_x_1641_, v___y_1642_, v___y_1643_, v___y_1644_, v___y_1645_, v___y_1646_, v___y_1647_, v___y_1648_, v___y_1649_, v___y_1650_, v___y_1651_, v___y_1652_, v___y_1653_, v___y_1654_, v___y_1655_);
lean_dec(v___y_1655_);
lean_dec_ref(v___y_1654_);
lean_dec(v___y_1653_);
lean_dec_ref(v___y_1652_);
lean_dec(v___y_1651_);
lean_dec_ref(v___y_1650_);
lean_dec(v___y_1649_);
lean_dec_ref(v___y_1648_);
lean_dec(v___y_1647_);
lean_dec(v___y_1646_);
lean_dec_ref(v___y_1645_);
lean_dec(v___y_1644_);
lean_dec(v___y_1643_);
lean_dec_ref(v___y_1642_);
return v_res_1657_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8(lean_object* v_oldTraces_1658_, lean_object* v_data_1659_, lean_object* v_ref_1660_, lean_object* v_msg_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_){
_start:
{
lean_object* v___x_1677_; 
v___x_1677_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8___redArg(v_oldTraces_1658_, v_data_1659_, v_ref_1660_, v_msg_1661_, v___y_1672_, v___y_1673_, v___y_1674_, v___y_1675_);
return v___x_1677_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8___boxed(lean_object** _args){
lean_object* v_oldTraces_1678_ = _args[0];
lean_object* v_data_1679_ = _args[1];
lean_object* v_ref_1680_ = _args[2];
lean_object* v_msg_1681_ = _args[3];
lean_object* v___y_1682_ = _args[4];
lean_object* v___y_1683_ = _args[5];
lean_object* v___y_1684_ = _args[6];
lean_object* v___y_1685_ = _args[7];
lean_object* v___y_1686_ = _args[8];
lean_object* v___y_1687_ = _args[9];
lean_object* v___y_1688_ = _args[10];
lean_object* v___y_1689_ = _args[11];
lean_object* v___y_1690_ = _args[12];
lean_object* v___y_1691_ = _args[13];
lean_object* v___y_1692_ = _args[14];
lean_object* v___y_1693_ = _args[15];
lean_object* v___y_1694_ = _args[16];
lean_object* v___y_1695_ = _args[17];
lean_object* v___y_1696_ = _args[18];
_start:
{
lean_object* v_res_1697_; 
v_res_1697_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_Tactic_BVDecide_Cegar_processNewHyps_spec__7_spec__8(v_oldTraces_1678_, v_data_1679_, v_ref_1680_, v_msg_1681_, v___y_1682_, v___y_1683_, v___y_1684_, v___y_1685_, v___y_1686_, v___y_1687_, v___y_1688_, v___y_1689_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_, v___y_1694_, v___y_1695_);
lean_dec(v___y_1695_);
lean_dec_ref(v___y_1694_);
lean_dec(v___y_1693_);
lean_dec_ref(v___y_1692_);
lean_dec(v___y_1691_);
lean_dec_ref(v___y_1690_);
lean_dec(v___y_1689_);
lean_dec_ref(v___y_1688_);
lean_dec(v___y_1687_);
lean_dec(v___y_1686_);
lean_dec_ref(v___y_1685_);
lean_dec(v___y_1684_);
lean_dec(v___y_1683_);
lean_dec_ref(v___y_1682_);
return v_res_1697_;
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
