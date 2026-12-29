// Lean compiler output
// Module: Lean.Meta.Tactic.Backtrack
// Imports: public import Lean.Meta.Iterator public import Lean.Meta.Tactic.IndependentOf import Init.Data.Nat.Internal.Linear import Init.Omega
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
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
lean_object* l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_ppExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_isIndependentOf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_io_get_num_heartbeats();
lean_object* lean_io_mono_nanos_now();
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Iterator_firstM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_List_filterMapTR_go___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_List_mapM_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarId(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarId___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__2(lean_object*);
static const lean_array_object l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__3___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__3___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___closed__0_value;
static const lean_closure_object l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__1, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___closed__1_value;
static const lean_closure_object l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__2, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "success!"};
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 35, .m_data = "⏬ discharger generated new subgoals"};
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 42, .m_data = "⏭️ deemed acceptable, returning as subgoal"};
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 45, .m_data = "⏸️ suspending search and returning as subgoal"};
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "working on: "};
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__6___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7_spec__12(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7_spec__12___boxed(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__3_spec__6(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "BacktrackConfig.proc failed: "};
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__5___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "discarding already assigned goal "};
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "Backtrack exceeded the recursion limit"};
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__1;
static const lean_closure_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__2_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__3_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__4_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__6_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__8_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__1(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "independent goals "};
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__1;
static const lean_string_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__3;
static const lean_string_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = " working on them before "};
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__5;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "failed: "};
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__1;
static const lean_string_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = ", new: "};
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_BasicAux_0__List_partitionM_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_BasicAux_0__List_partitionM_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "failed"};
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_backtrack___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_backtrack___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_backtrack(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_backtrack___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarId(lean_object* v_g_1_, lean_object* v_a_2_, lean_object* v_a_3_, lean_object* v_a_4_, lean_object* v_a_5_){
_start:
{
lean_object* v___x_7_; 
v___x_7_ = l_Lean_MVarId_getType(v_g_1_, v_a_2_, v_a_3_, v_a_4_, v_a_5_);
if (lean_ptr_tag(v___x_7_) == 0)
{
lean_object* v_a_8_; lean_object* v___x_9_; 
v_a_8_ = lean_ctor_get(v___x_7_, 0);
lean_inc(v_a_8_);
lean_dec_ref_known(v___x_7_, 1);
v___x_9_ = l_Lean_Meta_ppExpr(v_a_8_, v_a_2_, v_a_3_, v_a_4_, v_a_5_);
return v___x_9_;
}
else
{
lean_object* v_a_10_; lean_object* v___x_12_; uint8_t v_isShared_13_; uint8_t v_isSharedCheck_17_; 
v_a_10_ = lean_ctor_get(v___x_7_, 0);
v_isSharedCheck_17_ = !lean_is_exclusive(v___x_7_);
if (v_isSharedCheck_17_ == 0)
{
v___x_12_ = v___x_7_;
v_isShared_13_ = v_isSharedCheck_17_;
goto v_resetjp_11_;
}
else
{
lean_inc(v_a_10_);
lean_dec(v___x_7_);
v___x_12_ = lean_box(0);
v_isShared_13_ = v_isSharedCheck_17_;
goto v_resetjp_11_;
}
v_resetjp_11_:
{
lean_object* v___x_15_; 
if (v_isShared_13_ == 0)
{
v___x_15_ = v___x_12_;
goto v_reusejp_14_;
}
else
{
lean_object* v_reuseFailAlloc_16_; 
v_reuseFailAlloc_16_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_16_, 0, v_a_10_);
v___x_15_ = v_reuseFailAlloc_16_;
goto v_reusejp_14_;
}
v_reusejp_14_:
{
return v___x_15_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarId___boxed(lean_object* v_g_18_, lean_object* v_a_19_, lean_object* v_a_20_, lean_object* v_a_21_, lean_object* v_a_22_, lean_object* v_a_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarId(v_g_18_, v_a_19_, v_a_20_, v_a_21_, v_a_22_);
lean_dec(v_a_22_);
lean_dec_ref(v_a_21_);
lean_dec(v_a_20_);
lean_dec_ref(v_a_19_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds_spec__0(lean_object* v_x_25_, lean_object* v_x_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_){
_start:
{
if (!lean_is_scalar(v_x_25_))
{
lean_object* v_head_34_; lean_object* v_tail_35_; lean_object* v___x_37_; uint8_t v_isShared_38_; uint8_t v_isSharedCheck_53_; 
v_head_34_ = lean_ctor_get(v_x_25_, 0);
v_tail_35_ = lean_ctor_get(v_x_25_, 1);
v_isSharedCheck_53_ = !lean_is_exclusive(v_x_25_);
if (v_isSharedCheck_53_ == 0)
{
v___x_37_ = v_x_25_;
v_isShared_38_ = v_isSharedCheck_53_;
goto v_resetjp_36_;
}
else
{
lean_inc(v_tail_35_);
lean_inc(v_head_34_);
lean_dec(v_x_25_);
v___x_37_ = lean_box(0);
v_isShared_38_ = v_isSharedCheck_53_;
goto v_resetjp_36_;
}
v_resetjp_36_:
{
lean_object* v___x_39_; 
v___x_39_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarId(v_head_34_, v___y_27_, v___y_28_, v___y_29_, v___y_30_);
if (lean_ptr_tag(v___x_39_) == 0)
{
lean_object* v_a_40_; lean_object* v___x_42_; 
v_a_40_ = lean_ctor_get(v___x_39_, 0);
lean_inc(v_a_40_);
lean_dec_ref_known(v___x_39_, 1);
if (v_isShared_38_ == 0)
{
lean_ctor_set(v___x_37_, 1, v_x_26_);
lean_ctor_set(v___x_37_, 0, v_a_40_);
v___x_42_ = v___x_37_;
goto v_reusejp_41_;
}
else
{
lean_object* v_reuseFailAlloc_44_; 
v_reuseFailAlloc_44_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_44_, 0, v_a_40_);
lean_ctor_set(v_reuseFailAlloc_44_, 1, v_x_26_);
v___x_42_ = v_reuseFailAlloc_44_;
goto v_reusejp_41_;
}
v_reusejp_41_:
{
v_x_25_ = v_tail_35_;
v_x_26_ = v___x_42_;
goto _start;
}
}
else
{
lean_object* v_a_45_; lean_object* v___x_47_; uint8_t v_isShared_48_; uint8_t v_isSharedCheck_52_; 
lean_del_object(v___x_37_);
lean_dec(v_tail_35_);
lean_dec(v_x_26_);
v_a_45_ = lean_ctor_get(v___x_39_, 0);
v_isSharedCheck_52_ = !lean_is_exclusive(v___x_39_);
if (v_isSharedCheck_52_ == 0)
{
v___x_47_ = v___x_39_;
v_isShared_48_ = v_isSharedCheck_52_;
goto v_resetjp_46_;
}
else
{
lean_inc(v_a_45_);
lean_dec(v___x_39_);
v___x_47_ = lean_box(0);
v_isShared_48_ = v_isSharedCheck_52_;
goto v_resetjp_46_;
}
v_resetjp_46_:
{
lean_object* v___x_50_; 
if (v_isShared_48_ == 0)
{
v___x_50_ = v___x_47_;
goto v_reusejp_49_;
}
else
{
lean_object* v_reuseFailAlloc_51_; 
v_reuseFailAlloc_51_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_51_, 0, v_a_45_);
v___x_50_ = v_reuseFailAlloc_51_;
goto v_reusejp_49_;
}
v_reusejp_49_:
{
return v___x_50_;
}
}
}
}
}
else
{
lean_object* v___x_32_; lean_object* v___x_33_; 
v___x_32_ = l_List_reverse___redArg(v_x_26_);
v___x_33_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_33_, 0, v___x_32_);
return v___x_33_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds_spec__0___boxed(lean_object* v_x_54_, lean_object* v_x_55_, lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_){
_start:
{
lean_object* v_res_61_; 
v_res_61_ = l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds_spec__0(v_x_54_, v_x_55_, v___y_56_, v___y_57_, v___y_58_, v___y_59_);
lean_dec(v___y_59_);
lean_dec_ref(v___y_58_);
lean_dec(v___y_57_);
lean_dec_ref(v___y_56_);
return v_res_61_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds(lean_object* v_gs_62_, lean_object* v_a_63_, lean_object* v_a_64_, lean_object* v_a_65_, lean_object* v_a_66_){
_start:
{
lean_object* v___x_68_; lean_object* v___x_69_; 
v___x_68_ = lean_box(0);
v___x_69_ = l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds_spec__0(v_gs_62_, v___x_68_, v_a_63_, v_a_64_, v_a_65_, v_a_66_);
return v___x_69_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds___boxed(lean_object* v_gs_70_, lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_, lean_object* v_a_74_, lean_object* v_a_75_){
_start:
{
lean_object* v_res_76_; 
v_res_76_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds(v_gs_70_, v_a_71_, v_a_72_, v_a_73_, v_a_74_);
lean_dec(v_a_74_);
lean_dec_ref(v_a_73_);
lean_dec(v_a_72_);
lean_dec_ref(v_a_71_);
return v_res_76_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__0(lean_object* v_s_77_){
_start:
{
if (lean_ptr_tag(v_s_77_) == 1)
{
lean_object* v_val_78_; lean_object* v___x_80_; uint8_t v_isShared_81_; uint8_t v_isSharedCheck_85_; 
v_val_78_ = lean_ctor_get(v_s_77_, 0);
v_isSharedCheck_85_ = !lean_is_exclusive(v_s_77_);
if (v_isSharedCheck_85_ == 0)
{
v___x_80_ = v_s_77_;
v_isShared_81_ = v_isSharedCheck_85_;
goto v_resetjp_79_;
}
else
{
lean_inc(v_val_78_);
lean_dec(v_s_77_);
v___x_80_ = lean_box(0);
v_isShared_81_ = v_isSharedCheck_85_;
goto v_resetjp_79_;
}
v_resetjp_79_:
{
lean_object* v___x_83_; 
if (v_isShared_81_ == 0)
{
v___x_83_ = v___x_80_;
goto v_reusejp_82_;
}
else
{
lean_object* v_reuseFailAlloc_84_; 
v_reuseFailAlloc_84_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_84_, 0, v_val_78_);
v___x_83_ = v_reuseFailAlloc_84_;
goto v_reusejp_82_;
}
v_reusejp_82_:
{
return v___x_83_;
}
}
}
else
{
lean_object* v___x_86_; 
lean_dec_ref(v_s_77_);
v___x_86_ = lean_box(0);
return v___x_86_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__1(lean_object* v_s_87_){
_start:
{
if (lean_ptr_tag(v_s_87_) == 0)
{
lean_object* v_val_88_; lean_object* v___x_90_; uint8_t v_isShared_91_; uint8_t v_isSharedCheck_95_; 
v_val_88_ = lean_ctor_get(v_s_87_, 0);
v_isSharedCheck_95_ = !lean_is_exclusive(v_s_87_);
if (v_isSharedCheck_95_ == 0)
{
v___x_90_ = v_s_87_;
v_isShared_91_ = v_isSharedCheck_95_;
goto v_resetjp_89_;
}
else
{
lean_inc(v_val_88_);
lean_dec(v_s_87_);
v___x_90_ = lean_box(0);
v_isShared_91_ = v_isSharedCheck_95_;
goto v_resetjp_89_;
}
v_resetjp_89_:
{
lean_object* v___x_93_; 
if (v_isShared_91_ == 0)
{
lean_ctor_set_tag(v___x_90_, 1);
v___x_93_ = v___x_90_;
goto v_reusejp_92_;
}
else
{
lean_object* v_reuseFailAlloc_94_; 
v_reuseFailAlloc_94_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_94_, 0, v_val_88_);
v___x_93_ = v_reuseFailAlloc_94_;
goto v_reusejp_92_;
}
v_reusejp_92_:
{
return v___x_93_;
}
}
}
else
{
lean_object* v___x_96_; 
lean_dec_ref(v_s_87_);
v___x_96_ = lean_box(0);
return v___x_96_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__2(lean_object* v_val_97_){
_start:
{
lean_object* v___x_98_; 
v___x_98_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_98_, 0, v_val_97_);
return v___x_98_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__3(lean_object* v___f_101_, lean_object* v___f_102_, lean_object* v_toPure_103_, lean_object* v_R_104_){
_start:
{
lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; 
v___x_105_ = ((lean_object*)(l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__3___closed__0));
lean_inc(v_R_104_);
v___x_106_ = l_List_filterMapTR_go___redArg(v___f_101_, v_R_104_, v___x_105_);
v___x_107_ = l_List_filterMapTR_go___redArg(v___f_102_, v_R_104_, v___x_105_);
v___x_108_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_108_, 0, v___x_106_);
lean_ctor_set(v___x_108_, 1, v___x_107_);
v___x_109_ = lean_apply_2(v_toPure_103_, lean_box(0), v___x_108_);
return v___x_109_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__4(lean_object* v_a_110_, lean_object* v_toPure_111_, lean_object* v_x_112_){
_start:
{
lean_object* v___x_113_; lean_object* v___x_114_; 
v___x_113_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_113_, 0, v_a_110_);
v___x_114_ = lean_apply_2(v_toPure_111_, lean_box(0), v___x_113_);
return v___x_114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__5(lean_object* v_toFunctor_115_, lean_object* v_toPure_116_, lean_object* v_f_117_, lean_object* v___f_118_, lean_object* v_orElse_119_, lean_object* v_a_120_){
_start:
{
lean_object* v_map_121_; lean_object* v___f_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; 
v_map_121_ = lean_ctor_get(v_toFunctor_115_, 0);
lean_inc(v_map_121_);
lean_dec_ref(v_toFunctor_115_);
lean_inc(v_a_120_);
v___f_122_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__4), 3, 2);
lean_closure_set(v___f_122_, 0, v_a_120_);
lean_closure_set(v___f_122_, 1, v_toPure_116_);
v___x_123_ = lean_apply_1(v_f_117_, v_a_120_);
v___x_124_ = lean_apply_4(v_map_121_, lean_box(0), lean_box(0), v___f_118_, v___x_123_);
v___x_125_ = lean_apply_3(v_orElse_119_, lean_box(0), v___x_124_, v___f_122_);
return v___x_125_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg(lean_object* v_inst_129_, lean_object* v_inst_130_, lean_object* v_L_131_, lean_object* v_f_132_){
_start:
{
lean_object* v_toApplicative_133_; lean_object* v_toBind_134_; lean_object* v_orElse_135_; lean_object* v_toFunctor_136_; lean_object* v_toPure_137_; lean_object* v___f_138_; lean_object* v___f_139_; lean_object* v___f_140_; lean_object* v___f_141_; lean_object* v___f_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; 
v_toApplicative_133_ = lean_ctor_get(v_inst_130_, 0);
lean_inc_ref(v_toApplicative_133_);
v_toBind_134_ = lean_ctor_get(v_inst_129_, 1);
lean_inc(v_toBind_134_);
v_orElse_135_ = lean_ctor_get(v_inst_130_, 2);
lean_inc(v_orElse_135_);
lean_dec_ref(v_inst_130_);
v_toFunctor_136_ = lean_ctor_get(v_toApplicative_133_, 0);
lean_inc_ref(v_toFunctor_136_);
v_toPure_137_ = lean_ctor_get(v_toApplicative_133_, 1);
lean_inc_n(v_toPure_137_, 2);
lean_dec_ref(v_toApplicative_133_);
v___f_138_ = ((lean_object*)(l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___closed__0));
v___f_139_ = ((lean_object*)(l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___closed__1));
v___f_140_ = ((lean_object*)(l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___closed__2));
v___f_141_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__3), 4, 3);
lean_closure_set(v___f_141_, 0, v___f_139_);
lean_closure_set(v___f_141_, 1, v___f_138_);
lean_closure_set(v___f_141_, 2, v_toPure_137_);
v___f_142_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__5), 6, 5);
lean_closure_set(v___f_142_, 0, v_toFunctor_136_);
lean_closure_set(v___f_142_, 1, v_toPure_137_);
lean_closure_set(v___f_142_, 2, v_f_132_);
lean_closure_set(v___f_142_, 3, v___f_140_);
lean_closure_set(v___f_142_, 4, v_orElse_135_);
v___x_143_ = lean_box(0);
v___x_144_ = l_List_mapM_loop___redArg(v_inst_129_, v___f_142_, v_L_131_, v___x_143_);
v___x_145_ = lean_apply_4(v_toBind_134_, lean_box(0), lean_box(0), v___x_144_, v___f_141_);
return v___x_145_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM(lean_object* v_m_146_, lean_object* v_00_u03b1_147_, lean_object* v_00_u03b2_148_, lean_object* v_inst_149_, lean_object* v_inst_150_, lean_object* v_L_151_, lean_object* v_f_152_){
_start:
{
lean_object* v___x_153_; 
v___x_153_ = l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg(v_inst_149_, v_inst_150_, v_L_151_, v_f_152_);
return v___x_153_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; 
v___x_154_ = lean_unsigned_to_nat(32u);
v___x_155_ = lean_mk_empty_array_with_capacity(v___x_154_);
v___x_156_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_156_, 0, v___x_155_);
return v___x_156_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg___closed__1(void){
_start:
{
size_t v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; 
v___x_157_ = ((size_t)5ULL);
v___x_158_ = lean_unsigned_to_nat(0u);
v___x_159_ = lean_unsigned_to_nat(32u);
v___x_160_ = lean_mk_empty_array_with_capacity(v___x_159_);
v___x_161_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg___closed__0);
v___x_162_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_162_, 0, v___x_161_);
lean_ctor_set(v___x_162_, 1, v___x_160_);
lean_ctor_set(v___x_162_, 2, v___x_158_);
lean_ctor_set(v___x_162_, 3, v___x_158_);
lean_ctor_set_usize(v___x_162_, 4, v___x_157_);
return v___x_162_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(lean_object* v___y_163_){
_start:
{
lean_object* v___x_165_; lean_object* v_traceState_166_; lean_object* v_traces_167_; lean_object* v___x_168_; lean_object* v_traceState_169_; lean_object* v_env_170_; lean_object* v_nextMacroScope_171_; lean_object* v_ngen_172_; lean_object* v_auxDeclNGen_173_; lean_object* v_cache_174_; lean_object* v_recordedDeps_175_; lean_object* v_messages_176_; lean_object* v_infoState_177_; lean_object* v_snapshotTasks_178_; lean_object* v___x_180_; uint8_t v_isShared_181_; uint8_t v_isSharedCheck_197_; 
v___x_165_ = lean_st_ref_get(v___y_163_);
v_traceState_166_ = lean_ctor_get(v___x_165_, 4);
lean_inc_ref(v_traceState_166_);
lean_dec(v___x_165_);
v_traces_167_ = lean_ctor_get(v_traceState_166_, 0);
lean_inc_ref(v_traces_167_);
lean_dec_ref(v_traceState_166_);
v___x_168_ = lean_st_ref_take(v___y_163_);
v_traceState_169_ = lean_ctor_get(v___x_168_, 4);
v_env_170_ = lean_ctor_get(v___x_168_, 0);
v_nextMacroScope_171_ = lean_ctor_get(v___x_168_, 1);
v_ngen_172_ = lean_ctor_get(v___x_168_, 2);
v_auxDeclNGen_173_ = lean_ctor_get(v___x_168_, 3);
v_cache_174_ = lean_ctor_get(v___x_168_, 5);
v_recordedDeps_175_ = lean_ctor_get(v___x_168_, 6);
v_messages_176_ = lean_ctor_get(v___x_168_, 7);
v_infoState_177_ = lean_ctor_get(v___x_168_, 8);
v_snapshotTasks_178_ = lean_ctor_get(v___x_168_, 9);
v_isSharedCheck_197_ = !lean_is_exclusive(v___x_168_);
if (v_isSharedCheck_197_ == 0)
{
v___x_180_ = v___x_168_;
v_isShared_181_ = v_isSharedCheck_197_;
goto v_resetjp_179_;
}
else
{
lean_inc(v_snapshotTasks_178_);
lean_inc(v_infoState_177_);
lean_inc(v_messages_176_);
lean_inc(v_recordedDeps_175_);
lean_inc(v_cache_174_);
lean_inc(v_traceState_169_);
lean_inc(v_auxDeclNGen_173_);
lean_inc(v_ngen_172_);
lean_inc(v_nextMacroScope_171_);
lean_inc(v_env_170_);
lean_dec(v___x_168_);
v___x_180_ = lean_box(0);
v_isShared_181_ = v_isSharedCheck_197_;
goto v_resetjp_179_;
}
v_resetjp_179_:
{
uint64_t v_tid_182_; lean_object* v___x_184_; uint8_t v_isShared_185_; uint8_t v_isSharedCheck_195_; 
v_tid_182_ = lean_ctor_get_uint64(v_traceState_169_, sizeof(void*)*1);
v_isSharedCheck_195_ = !lean_is_exclusive(v_traceState_169_);
if (v_isSharedCheck_195_ == 0)
{
lean_object* v_unused_196_; 
v_unused_196_ = lean_ctor_get(v_traceState_169_, 0);
lean_dec(v_unused_196_);
v___x_184_ = v_traceState_169_;
v_isShared_185_ = v_isSharedCheck_195_;
goto v_resetjp_183_;
}
else
{
lean_dec(v_traceState_169_);
v___x_184_ = lean_box(0);
v_isShared_185_ = v_isSharedCheck_195_;
goto v_resetjp_183_;
}
v_resetjp_183_:
{
lean_object* v___x_186_; lean_object* v___x_188_; 
v___x_186_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg___closed__1);
if (v_isShared_185_ == 0)
{
lean_ctor_set(v___x_184_, 0, v___x_186_);
v___x_188_ = v___x_184_;
goto v_reusejp_187_;
}
else
{
lean_object* v_reuseFailAlloc_194_; 
v_reuseFailAlloc_194_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_194_, 0, v___x_186_);
lean_ctor_set_uint64(v_reuseFailAlloc_194_, sizeof(void*)*1, v_tid_182_);
v___x_188_ = v_reuseFailAlloc_194_;
goto v_reusejp_187_;
}
v_reusejp_187_:
{
lean_object* v___x_190_; 
if (v_isShared_181_ == 0)
{
lean_ctor_set(v___x_180_, 4, v___x_188_);
v___x_190_ = v___x_180_;
goto v_reusejp_189_;
}
else
{
lean_object* v_reuseFailAlloc_193_; 
v_reuseFailAlloc_193_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_193_, 0, v_env_170_);
lean_ctor_set(v_reuseFailAlloc_193_, 1, v_nextMacroScope_171_);
lean_ctor_set(v_reuseFailAlloc_193_, 2, v_ngen_172_);
lean_ctor_set(v_reuseFailAlloc_193_, 3, v_auxDeclNGen_173_);
lean_ctor_set(v_reuseFailAlloc_193_, 4, v___x_188_);
lean_ctor_set(v_reuseFailAlloc_193_, 5, v_cache_174_);
lean_ctor_set(v_reuseFailAlloc_193_, 6, v_recordedDeps_175_);
lean_ctor_set(v_reuseFailAlloc_193_, 7, v_messages_176_);
lean_ctor_set(v_reuseFailAlloc_193_, 8, v_infoState_177_);
lean_ctor_set(v_reuseFailAlloc_193_, 9, v_snapshotTasks_178_);
v___x_190_ = v_reuseFailAlloc_193_;
goto v_reusejp_189_;
}
v_reusejp_189_:
{
lean_object* v___x_191_; lean_object* v___x_192_; 
v___x_191_ = lean_st_ref_put(v___y_163_, v___x_190_);
v___x_192_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_192_, 0, v_traces_167_);
return v___x_192_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg___boxed(lean_object* v___y_198_, lean_object* v___y_199_){
_start:
{
lean_object* v_res_200_; 
v_res_200_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v___y_198_);
lean_dec(v___y_198_);
return v_res_200_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1(lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_, lean_object* v___y_204_){
_start:
{
lean_object* v___x_206_; 
v___x_206_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v___y_204_);
return v___x_206_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___boxed(lean_object* v___y_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_){
_start:
{
lean_object* v_res_212_; 
v_res_212_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1(v___y_207_, v___y_208_, v___y_209_, v___y_210_);
lean_dec(v___y_210_);
lean_dec_ref(v___y_209_);
lean_dec(v___y_208_);
lean_dec_ref(v___y_207_);
return v_res_212_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(lean_object* v_opts_213_, lean_object* v_opt_214_){
_start:
{
lean_object* v_name_215_; lean_object* v_defValue_216_; lean_object* v_map_217_; lean_object* v___x_218_; 
v_name_215_ = lean_ctor_get(v_opt_214_, 0);
v_defValue_216_ = lean_ctor_get(v_opt_214_, 1);
v_map_217_ = lean_ctor_get(v_opts_213_, 0);
v___x_218_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_217_, v_name_215_);
if (!lean_is_scalar(v___x_218_))
{
lean_object* v_val_220_; 
v_val_220_ = lean_ctor_get(v___x_218_, 0);
lean_inc(v_val_220_);
lean_dec_ref_known(v___x_218_, 1);
if (lean_obj_tag(v_val_220_) == 1)
{
uint8_t v_v_221_; 
v_v_221_ = lean_ctor_get_uint8(v_val_220_, 0);
lean_dec_ref_known(v_val_220_, 0);
return v_v_221_;
}
else
{
uint8_t v___x_222_; 
lean_dec(v_val_220_);
v___x_222_ = lean_unbox(v_defValue_216_);
return v___x_222_;
}
}
else
{
uint8_t v___x_219_; 
v___x_219_ = lean_unbox(v_defValue_216_);
return v___x_219_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2___boxed(lean_object* v_opts_223_, lean_object* v_opt_224_){
_start:
{
uint8_t v_res_225_; lean_object* v_r_226_; 
v_res_225_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_opts_223_, v_opt_224_);
lean_dec_ref(v_opt_224_);
lean_dec_ref(v_opts_223_);
v_r_226_ = lean_box(v_res_225_);
return v_r_226_;
}
}
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__4___redArg(lean_object* v_x_227_, lean_object* v___y_228_, lean_object* v___y_229_, lean_object* v___y_230_, lean_object* v___y_231_){
_start:
{
lean_object* v___x_233_; 
v___x_233_ = l_Lean_Meta_saveState___redArg(v___y_229_, v___y_231_);
if (lean_ptr_tag(v___x_233_) == 0)
{
lean_object* v_a_234_; lean_object* v___x_235_; 
v_a_234_ = lean_ctor_get(v___x_233_, 0);
lean_inc(v_a_234_);
lean_dec_ref_known(v___x_233_, 1);
lean_inc(v___y_231_);
lean_inc_ref(v___y_230_);
lean_inc(v___y_229_);
lean_inc_ref(v___y_228_);
v___x_235_ = lean_apply_5(v_x_227_, v___y_228_, v___y_229_, v___y_230_, v___y_231_, lean_box(0));
if (lean_ptr_tag(v___x_235_) == 0)
{
lean_object* v_a_236_; lean_object* v___x_238_; uint8_t v_isShared_239_; uint8_t v_isSharedCheck_244_; 
lean_dec(v_a_234_);
v_a_236_ = lean_ctor_get(v___x_235_, 0);
v_isSharedCheck_244_ = !lean_is_exclusive(v___x_235_);
if (v_isSharedCheck_244_ == 0)
{
v___x_238_ = v___x_235_;
v_isShared_239_ = v_isSharedCheck_244_;
goto v_resetjp_237_;
}
else
{
lean_inc(v_a_236_);
lean_dec(v___x_235_);
v___x_238_ = lean_box(0);
v_isShared_239_ = v_isSharedCheck_244_;
goto v_resetjp_237_;
}
v_resetjp_237_:
{
lean_object* v___x_240_; lean_object* v___x_242_; 
v___x_240_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_240_, 0, v_a_236_);
if (v_isShared_239_ == 0)
{
lean_ctor_set(v___x_238_, 0, v___x_240_);
v___x_242_ = v___x_238_;
goto v_reusejp_241_;
}
else
{
lean_object* v_reuseFailAlloc_243_; 
v_reuseFailAlloc_243_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_243_, 0, v___x_240_);
v___x_242_ = v_reuseFailAlloc_243_;
goto v_reusejp_241_;
}
v_reusejp_241_:
{
return v___x_242_;
}
}
}
else
{
lean_object* v_a_245_; lean_object* v___x_247_; uint8_t v_isShared_248_; uint8_t v_isSharedCheck_275_; 
v_a_245_ = lean_ctor_get(v___x_235_, 0);
v_isSharedCheck_275_ = !lean_is_exclusive(v___x_235_);
if (v_isSharedCheck_275_ == 0)
{
v___x_247_ = v___x_235_;
v_isShared_248_ = v_isSharedCheck_275_;
goto v_resetjp_246_;
}
else
{
lean_inc(v_a_245_);
lean_dec(v___x_235_);
v___x_247_ = lean_box(0);
v_isShared_248_ = v_isSharedCheck_275_;
goto v_resetjp_246_;
}
v_resetjp_246_:
{
uint8_t v___x_249_; 
v___x_249_ = l_Lean_Exception_isInterrupt(v_a_245_);
if (v___x_249_ == 0)
{
uint8_t v___x_250_; 
lean_inc(v_a_245_);
v___x_250_ = l_Lean_Exception_isRuntime(v_a_245_);
if (v___x_250_ == 0)
{
lean_object* v___x_251_; 
lean_del_object(v___x_247_);
lean_dec(v_a_245_);
v___x_251_ = l_Lean_Meta_SavedState_restore___redArg(v_a_234_, v___y_229_, v___y_231_);
if (lean_ptr_tag(v___x_251_) == 0)
{
lean_object* v___x_253_; uint8_t v_isShared_254_; uint8_t v_isSharedCheck_259_; 
v_isSharedCheck_259_ = !lean_is_exclusive(v___x_251_);
if (v_isSharedCheck_259_ == 0)
{
lean_object* v_unused_260_; 
v_unused_260_ = lean_ctor_get(v___x_251_, 0);
lean_dec(v_unused_260_);
v___x_253_ = v___x_251_;
v_isShared_254_ = v_isSharedCheck_259_;
goto v_resetjp_252_;
}
else
{
lean_dec(v___x_251_);
v___x_253_ = lean_box(0);
v_isShared_254_ = v_isSharedCheck_259_;
goto v_resetjp_252_;
}
v_resetjp_252_:
{
lean_object* v___x_255_; lean_object* v___x_257_; 
v___x_255_ = lean_box(0);
if (v_isShared_254_ == 0)
{
lean_ctor_set(v___x_253_, 0, v___x_255_);
v___x_257_ = v___x_253_;
goto v_reusejp_256_;
}
else
{
lean_object* v_reuseFailAlloc_258_; 
v_reuseFailAlloc_258_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_258_, 0, v___x_255_);
v___x_257_ = v_reuseFailAlloc_258_;
goto v_reusejp_256_;
}
v_reusejp_256_:
{
return v___x_257_;
}
}
}
else
{
lean_object* v_a_261_; lean_object* v___x_263_; uint8_t v_isShared_264_; uint8_t v_isSharedCheck_268_; 
v_a_261_ = lean_ctor_get(v___x_251_, 0);
v_isSharedCheck_268_ = !lean_is_exclusive(v___x_251_);
if (v_isSharedCheck_268_ == 0)
{
v___x_263_ = v___x_251_;
v_isShared_264_ = v_isSharedCheck_268_;
goto v_resetjp_262_;
}
else
{
lean_inc(v_a_261_);
lean_dec(v___x_251_);
v___x_263_ = lean_box(0);
v_isShared_264_ = v_isSharedCheck_268_;
goto v_resetjp_262_;
}
v_resetjp_262_:
{
lean_object* v___x_266_; 
if (v_isShared_264_ == 0)
{
v___x_266_ = v___x_263_;
goto v_reusejp_265_;
}
else
{
lean_object* v_reuseFailAlloc_267_; 
v_reuseFailAlloc_267_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_267_, 0, v_a_261_);
v___x_266_ = v_reuseFailAlloc_267_;
goto v_reusejp_265_;
}
v_reusejp_265_:
{
return v___x_266_;
}
}
}
}
else
{
lean_object* v___x_270_; 
lean_dec(v_a_234_);
if (v_isShared_248_ == 0)
{
v___x_270_ = v___x_247_;
goto v_reusejp_269_;
}
else
{
lean_object* v_reuseFailAlloc_271_; 
v_reuseFailAlloc_271_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_271_, 0, v_a_245_);
v___x_270_ = v_reuseFailAlloc_271_;
goto v_reusejp_269_;
}
v_reusejp_269_:
{
return v___x_270_;
}
}
}
else
{
lean_object* v___x_273_; 
lean_dec(v_a_234_);
if (v_isShared_248_ == 0)
{
v___x_273_ = v___x_247_;
goto v_reusejp_272_;
}
else
{
lean_object* v_reuseFailAlloc_274_; 
v_reuseFailAlloc_274_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_274_, 0, v_a_245_);
v___x_273_ = v_reuseFailAlloc_274_;
goto v_reusejp_272_;
}
v_reusejp_272_:
{
return v___x_273_;
}
}
}
}
}
else
{
lean_object* v_a_276_; lean_object* v___x_278_; uint8_t v_isShared_279_; uint8_t v_isSharedCheck_283_; 
lean_dec_ref(v_x_227_);
v_a_276_ = lean_ctor_get(v___x_233_, 0);
v_isSharedCheck_283_ = !lean_is_exclusive(v___x_233_);
if (v_isSharedCheck_283_ == 0)
{
v___x_278_ = v___x_233_;
v_isShared_279_ = v_isSharedCheck_283_;
goto v_resetjp_277_;
}
else
{
lean_inc(v_a_276_);
lean_dec(v___x_233_);
v___x_278_ = lean_box(0);
v_isShared_279_ = v_isSharedCheck_283_;
goto v_resetjp_277_;
}
v_resetjp_277_:
{
lean_object* v___x_281_; 
if (v_isShared_279_ == 0)
{
v___x_281_ = v___x_278_;
goto v_reusejp_280_;
}
else
{
lean_object* v_reuseFailAlloc_282_; 
v_reuseFailAlloc_282_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_282_, 0, v_a_276_);
v___x_281_ = v_reuseFailAlloc_282_;
goto v_reusejp_280_;
}
v_reusejp_280_:
{
return v___x_281_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__4___redArg___boxed(lean_object* v_x_284_, lean_object* v___y_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_){
_start:
{
lean_object* v_res_290_; 
v_res_290_ = l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__4___redArg(v_x_284_, v___y_285_, v___y_286_, v___y_287_, v___y_288_);
lean_dec(v___y_288_);
lean_dec_ref(v___y_287_);
lean_dec(v___y_286_);
lean_dec_ref(v___y_285_);
return v_res_290_;
}
}
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__4(lean_object* v_00_u03b1_291_, lean_object* v_x_292_, lean_object* v___y_293_, lean_object* v___y_294_, lean_object* v___y_295_, lean_object* v___y_296_){
_start:
{
lean_object* v___x_298_; 
v___x_298_ = l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__4___redArg(v_x_292_, v___y_293_, v___y_294_, v___y_295_, v___y_296_);
return v___x_298_;
}
}
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__4___boxed(lean_object* v_00_u03b1_299_, lean_object* v_x_300_, lean_object* v___y_301_, lean_object* v___y_302_, lean_object* v___y_303_, lean_object* v___y_304_, lean_object* v___y_305_){
_start:
{
lean_object* v_res_306_; 
v_res_306_ = l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__4(v_00_u03b1_299_, v_x_300_, v___y_301_, v___y_302_, v___y_303_, v___y_304_);
lean_dec(v___y_304_);
lean_dec_ref(v___y_303_);
lean_dec(v___y_302_);
lean_dec_ref(v___y_301_);
return v_res_306_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__5(lean_object* v_msgData_307_, lean_object* v___y_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_){
_start:
{
lean_object* v___x_313_; lean_object* v_env_314_; uint8_t v___x_315_; lean_object* v_env_316_; lean_object* v___x_317_; lean_object* v_toCold_318_; lean_object* v_mctx_319_; lean_object* v_lctx_320_; lean_object* v_options_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; 
v___x_313_ = lean_st_ref_get(v___y_311_);
v_env_314_ = lean_ctor_get(v___x_313_, 0);
lean_inc_ref(v_env_314_);
lean_dec(v___x_313_);
v___x_315_ = 0;
v_env_316_ = l_Lean_Environment_setRecordingDeps(v_env_314_, v___x_315_);
v___x_317_ = lean_st_ref_get(v___y_309_);
v_toCold_318_ = lean_ctor_get(v___y_310_, 0);
v_mctx_319_ = lean_ctor_get(v___x_317_, 0);
lean_inc_ref(v_mctx_319_);
lean_dec(v___x_317_);
v_lctx_320_ = lean_ctor_get(v___y_308_, 2);
v_options_321_ = lean_ctor_get(v_toCold_318_, 2);
lean_inc_ref(v_options_321_);
lean_inc_ref(v_lctx_320_);
v___x_322_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_322_, 0, v_env_316_);
lean_ctor_set(v___x_322_, 1, v_mctx_319_);
lean_ctor_set(v___x_322_, 2, v_lctx_320_);
lean_ctor_set(v___x_322_, 3, v_options_321_);
v___x_323_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_323_, 0, v___x_322_);
lean_ctor_set(v___x_323_, 1, v_msgData_307_);
v___x_324_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_324_, 0, v___x_323_);
return v___x_324_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__5___boxed(lean_object* v_msgData_325_, lean_object* v___y_326_, lean_object* v___y_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_){
_start:
{
lean_object* v_res_331_; 
v_res_331_ = l_Lean_addMessageContextFull___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__5(v_msgData_325_, v___y_326_, v___y_327_, v___y_328_, v___y_329_);
lean_dec(v___y_329_);
lean_dec_ref(v___y_328_);
lean_dec(v___y_327_);
lean_dec_ref(v___y_326_);
return v_res_331_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0___closed__1(void){
_start:
{
lean_object* v___x_333_; lean_object* v___x_334_; 
v___x_333_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0___closed__0));
v___x_334_ = l_Lean_stringToMessageData(v___x_333_);
return v___x_334_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0(lean_object* v_x_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_){
_start:
{
lean_object* v___x_341_; lean_object* v___x_342_; 
v___x_341_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0___closed__1, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0___closed__1_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0___closed__1);
v___x_342_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_342_, 0, v___x_341_);
return v___x_342_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0___boxed(lean_object* v_x_343_, lean_object* v___y_344_, lean_object* v___y_345_, lean_object* v___y_346_, lean_object* v___y_347_, lean_object* v___y_348_){
_start:
{
lean_object* v_res_349_; 
v_res_349_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0(v_x_343_, v___y_344_, v___y_345_, v___y_346_, v___y_347_);
lean_dec(v___y_347_);
lean_dec_ref(v___y_346_);
lean_dec(v___y_345_);
lean_dec_ref(v___y_344_);
lean_dec_ref(v_x_343_);
return v_res_349_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1___closed__1(void){
_start:
{
lean_object* v___x_351_; lean_object* v___x_352_; 
v___x_351_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1___closed__0));
v___x_352_ = l_Lean_stringToMessageData(v___x_351_);
return v___x_352_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1(lean_object* v_x_353_, lean_object* v___y_354_, lean_object* v___y_355_, lean_object* v___y_356_, lean_object* v___y_357_){
_start:
{
lean_object* v___x_359_; lean_object* v___x_360_; 
v___x_359_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1___closed__1, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1___closed__1_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1___closed__1);
v___x_360_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_360_, 0, v___x_359_);
return v___x_360_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1___boxed(lean_object* v_x_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_){
_start:
{
lean_object* v_res_367_; 
v_res_367_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1(v_x_361_, v___y_362_, v___y_363_, v___y_364_, v___y_365_);
lean_dec(v___y_365_);
lean_dec_ref(v___y_364_);
lean_dec(v___y_363_);
lean_dec_ref(v___y_362_);
lean_dec_ref(v_x_361_);
return v_res_367_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4___closed__1(void){
_start:
{
lean_object* v___x_369_; lean_object* v___x_370_; 
v___x_369_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4___closed__0));
v___x_370_ = l_Lean_stringToMessageData(v___x_369_);
return v___x_370_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4(lean_object* v_x_371_, lean_object* v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_){
_start:
{
lean_object* v___x_377_; lean_object* v___x_378_; 
v___x_377_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4___closed__1, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4___closed__1_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4___closed__1);
v___x_378_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_378_, 0, v___x_377_);
return v___x_378_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4___boxed(lean_object* v_x_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_){
_start:
{
lean_object* v_res_385_; 
v_res_385_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4(v_x_379_, v___y_380_, v___y_381_, v___y_382_, v___y_383_);
lean_dec(v___y_383_);
lean_dec_ref(v___y_382_);
lean_dec(v___y_381_);
lean_dec_ref(v___y_380_);
lean_dec_ref(v_x_379_);
return v_res_385_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2___closed__1(void){
_start:
{
lean_object* v___x_387_; lean_object* v___x_388_; 
v___x_387_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2___closed__0));
v___x_388_ = l_Lean_stringToMessageData(v___x_387_);
return v___x_388_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2(lean_object* v_x_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_){
_start:
{
lean_object* v___x_395_; lean_object* v___x_396_; 
v___x_395_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2___closed__1, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2___closed__1_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2___closed__1);
v___x_396_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_396_, 0, v___x_395_);
return v___x_396_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2___boxed(lean_object* v_x_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_){
_start:
{
lean_object* v_res_403_; 
v_res_403_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2(v_x_397_, v___y_398_, v___y_399_, v___y_400_, v___y_401_);
lean_dec(v___y_401_);
lean_dec_ref(v___y_400_);
lean_dec(v___y_399_);
lean_dec_ref(v___y_398_);
lean_dec_ref(v_x_397_);
return v_res_403_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3___closed__1(void){
_start:
{
lean_object* v___x_405_; lean_object* v___x_406_; 
v___x_405_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3___closed__0));
v___x_406_ = l_Lean_stringToMessageData(v___x_405_);
return v___x_406_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3(lean_object* v_head_407_, lean_object* v_x_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_, lean_object* v___y_412_){
_start:
{
lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v_a_416_; lean_object* v___x_418_; uint8_t v_isShared_419_; uint8_t v_isSharedCheck_425_; 
v___x_414_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_414_, 0, v_head_407_);
v___x_415_ = l_Lean_addMessageContextFull___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__5(v___x_414_, v___y_409_, v___y_410_, v___y_411_, v___y_412_);
v_a_416_ = lean_ctor_get(v___x_415_, 0);
v_isSharedCheck_425_ = !lean_is_exclusive(v___x_415_);
if (v_isSharedCheck_425_ == 0)
{
v___x_418_ = v___x_415_;
v_isShared_419_ = v_isSharedCheck_425_;
goto v_resetjp_417_;
}
else
{
lean_inc(v_a_416_);
lean_dec(v___x_415_);
v___x_418_ = lean_box(0);
v_isShared_419_ = v_isSharedCheck_425_;
goto v_resetjp_417_;
}
v_resetjp_417_:
{
lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_423_; 
v___x_420_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3___closed__1, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3___closed__1_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3___closed__1);
v___x_421_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_421_, 0, v___x_420_);
lean_ctor_set(v___x_421_, 1, v_a_416_);
if (v_isShared_419_ == 0)
{
lean_ctor_set(v___x_418_, 0, v___x_421_);
v___x_423_ = v___x_418_;
goto v_reusejp_422_;
}
else
{
lean_object* v_reuseFailAlloc_424_; 
v_reuseFailAlloc_424_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_424_, 0, v___x_421_);
v___x_423_ = v_reuseFailAlloc_424_;
goto v_reusejp_422_;
}
v_reusejp_422_:
{
return v___x_423_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3___boxed(lean_object* v_head_426_, lean_object* v_x_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_, lean_object* v___y_432_){
_start:
{
lean_object* v_res_433_; 
v_res_433_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3(v_head_426_, v_x_427_, v___y_428_, v___y_429_, v___y_430_, v___y_431_);
lean_dec(v___y_431_);
lean_dec_ref(v___y_430_);
lean_dec(v___y_429_);
lean_dec_ref(v___y_428_);
lean_dec_ref(v_x_427_);
return v_res_433_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__6(lean_object* v_opts_434_, lean_object* v_opt_435_){
_start:
{
lean_object* v_name_436_; lean_object* v_defValue_437_; lean_object* v_map_438_; lean_object* v___x_439_; 
v_name_436_ = lean_ctor_get(v_opt_435_, 0);
v_defValue_437_ = lean_ctor_get(v_opt_435_, 1);
v_map_438_ = lean_ctor_get(v_opts_434_, 0);
v___x_439_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_438_, v_name_436_);
if (!lean_is_scalar(v___x_439_))
{
lean_object* v_val_440_; 
v_val_440_ = lean_ctor_get(v___x_439_, 0);
lean_inc(v_val_440_);
lean_dec_ref_known(v___x_439_, 1);
if (lean_obj_tag(v_val_440_) == 3)
{
lean_object* v_v_441_; 
v_v_441_ = lean_ctor_get(v_val_440_, 0);
lean_inc(v_v_441_);
lean_dec_ref_known(v_val_440_, 1);
return v_v_441_;
}
else
{
lean_dec(v_val_440_);
lean_inc(v_defValue_437_);
return v_defValue_437_;
}
}
else
{
lean_inc(v_defValue_437_);
return v_defValue_437_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__6___boxed(lean_object* v_opts_442_, lean_object* v_opt_443_){
_start:
{
lean_object* v_res_444_; 
v_res_444_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__6(v_opts_442_, v_opt_443_);
lean_dec_ref(v_opt_443_);
lean_dec_ref(v_opts_442_);
return v_res_444_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7_spec__12(lean_object* v_e_445_){
_start:
{
if (lean_ptr_tag(v_e_445_) == 0)
{
uint8_t v___x_446_; 
v___x_446_ = 2;
return v___x_446_;
}
else
{
lean_object* v_a_447_; 
v_a_447_ = lean_ctor_get(v_e_445_, 0);
if (!lean_is_scalar(v_a_447_))
{
uint8_t v___x_449_; 
v___x_449_ = 0;
return v___x_449_;
}
else
{
uint8_t v___x_448_; 
v___x_448_ = 1;
return v___x_448_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7_spec__12___boxed(lean_object* v_e_450_){
_start:
{
uint8_t v_res_451_; lean_object* v_r_452_; 
v_res_451_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7_spec__12(v_e_450_);
lean_dec_ref(v_e_450_);
v_r_452_ = lean_box(v_res_451_);
return v_r_452_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4___redArg(lean_object* v_x_453_){
_start:
{
if (lean_ptr_tag(v_x_453_) == 0)
{
lean_object* v_a_455_; lean_object* v___x_457_; uint8_t v_isShared_458_; uint8_t v_isSharedCheck_462_; 
v_a_455_ = lean_ctor_get(v_x_453_, 0);
v_isSharedCheck_462_ = !lean_is_exclusive(v_x_453_);
if (v_isSharedCheck_462_ == 0)
{
v___x_457_ = v_x_453_;
v_isShared_458_ = v_isSharedCheck_462_;
goto v_resetjp_456_;
}
else
{
lean_inc(v_a_455_);
lean_dec(v_x_453_);
v___x_457_ = lean_box(0);
v_isShared_458_ = v_isSharedCheck_462_;
goto v_resetjp_456_;
}
v_resetjp_456_:
{
lean_object* v___x_460_; 
if (v_isShared_458_ == 0)
{
lean_ctor_set_tag(v___x_457_, 1);
v___x_460_ = v___x_457_;
goto v_reusejp_459_;
}
else
{
lean_object* v_reuseFailAlloc_461_; 
v_reuseFailAlloc_461_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_461_, 0, v_a_455_);
v___x_460_ = v_reuseFailAlloc_461_;
goto v_reusejp_459_;
}
v_reusejp_459_:
{
return v___x_460_;
}
}
}
else
{
lean_object* v_a_463_; lean_object* v___x_465_; uint8_t v_isShared_466_; uint8_t v_isSharedCheck_470_; 
v_a_463_ = lean_ctor_get(v_x_453_, 0);
v_isSharedCheck_470_ = !lean_is_exclusive(v_x_453_);
if (v_isSharedCheck_470_ == 0)
{
v___x_465_ = v_x_453_;
v_isShared_466_ = v_isSharedCheck_470_;
goto v_resetjp_464_;
}
else
{
lean_inc(v_a_463_);
lean_dec(v_x_453_);
v___x_465_ = lean_box(0);
v_isShared_466_ = v_isSharedCheck_470_;
goto v_resetjp_464_;
}
v_resetjp_464_:
{
lean_object* v___x_468_; 
if (v_isShared_466_ == 0)
{
lean_ctor_set_tag(v___x_465_, 0);
v___x_468_ = v___x_465_;
goto v_reusejp_467_;
}
else
{
lean_object* v_reuseFailAlloc_469_; 
v_reuseFailAlloc_469_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_469_, 0, v_a_463_);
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
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4___redArg___boxed(lean_object* v_x_471_, lean_object* v___y_472_){
_start:
{
lean_object* v_res_473_; 
v_res_473_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4___redArg(v_x_471_);
return v_res_473_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__3_spec__6(size_t v_sz_474_, size_t v_i_475_, lean_object* v_bs_476_){
_start:
{
uint8_t v___x_477_; 
v___x_477_ = lean_usize_dec_lt(v_i_475_, v_sz_474_);
if (v___x_477_ == 0)
{
return v_bs_476_;
}
else
{
lean_object* v_v_478_; lean_object* v_msg_479_; lean_object* v___x_480_; lean_object* v_bs_x27_481_; size_t v___x_482_; size_t v___x_483_; lean_object* v___x_484_; 
v_v_478_ = lean_array_uget_borrowed(v_bs_476_, v_i_475_);
v_msg_479_ = lean_ctor_get(v_v_478_, 1);
lean_inc_ref(v_msg_479_);
v___x_480_ = lean_unsigned_to_nat(0u);
v_bs_x27_481_ = lean_array_uset(v_bs_476_, v_i_475_, v___x_480_);
v___x_482_ = ((size_t)1ULL);
v___x_483_ = lean_usize_add(v_i_475_, v___x_482_);
v___x_484_ = lean_array_uset(v_bs_x27_481_, v_i_475_, v_msg_479_);
v_i_475_ = v___x_483_;
v_bs_476_ = v___x_484_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__3_spec__6___boxed(lean_object* v_sz_486_, lean_object* v_i_487_, lean_object* v_bs_488_){
_start:
{
size_t v_sz_boxed_489_; size_t v_i_boxed_490_; lean_object* v_res_491_; 
v_sz_boxed_489_ = lean_unbox_usize(v_sz_486_);
lean_dec(v_sz_486_);
v_i_boxed_490_ = lean_unbox_usize(v_i_487_);
lean_dec(v_i_487_);
v_res_491_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__3_spec__6(v_sz_boxed_489_, v_i_boxed_490_, v_bs_488_);
return v_res_491_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__3(lean_object* v_oldTraces_492_, lean_object* v_data_493_, lean_object* v_ref_494_, lean_object* v_msg_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_){
_start:
{
lean_object* v_toCold_501_; lean_object* v_currRecDepth_502_; lean_object* v_ref_503_; uint16_t v_optionFlags_504_; uint8_t v_suppressElabErrors_505_; uint8_t v_checkDeprecated_506_; uint8_t v_isRecordingDeps_507_; lean_object* v_ref_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v_traceState_511_; lean_object* v_traces_512_; lean_object* v___x_513_; size_t v_sz_514_; size_t v___x_515_; lean_object* v___x_516_; lean_object* v_msg_517_; lean_object* v___x_518_; lean_object* v_a_519_; lean_object* v___x_521_; uint8_t v_isShared_522_; uint8_t v_isSharedCheck_557_; 
v_toCold_501_ = lean_ctor_get(v___y_498_, 0);
v_currRecDepth_502_ = lean_ctor_get(v___y_498_, 1);
v_ref_503_ = lean_ctor_get(v___y_498_, 2);
v_optionFlags_504_ = lean_ctor_get_uint16(v___y_498_, sizeof(void*)*3);
v_suppressElabErrors_505_ = lean_ctor_get_uint8(v___y_498_, sizeof(void*)*3 + 2);
v_checkDeprecated_506_ = lean_ctor_get_uint8(v___y_498_, sizeof(void*)*3 + 3);
v_isRecordingDeps_507_ = lean_ctor_get_uint8(v___y_498_, sizeof(void*)*3 + 4);
v_ref_508_ = l_Lean_replaceRef(v_ref_494_, v_ref_503_);
lean_inc(v_currRecDepth_502_);
lean_inc_ref(v_toCold_501_);
v___x_509_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_509_, 0, v_toCold_501_);
lean_ctor_set(v___x_509_, 1, v_currRecDepth_502_);
lean_ctor_set(v___x_509_, 2, v_ref_508_);
lean_ctor_set_uint16(v___x_509_, sizeof(void*)*3, v_optionFlags_504_);
lean_ctor_set_uint8(v___x_509_, sizeof(void*)*3 + 2, v_suppressElabErrors_505_);
lean_ctor_set_uint8(v___x_509_, sizeof(void*)*3 + 3, v_checkDeprecated_506_);
lean_ctor_set_uint8(v___x_509_, sizeof(void*)*3 + 4, v_isRecordingDeps_507_);
v___x_510_ = lean_st_ref_get(v___y_499_);
v_traceState_511_ = lean_ctor_get(v___x_510_, 4);
lean_inc_ref(v_traceState_511_);
lean_dec(v___x_510_);
v_traces_512_ = lean_ctor_get(v_traceState_511_, 0);
lean_inc_ref(v_traces_512_);
lean_dec_ref(v_traceState_511_);
v___x_513_ = l_Lean_PersistentArray_toArray___redArg(v_traces_512_);
lean_dec_ref(v_traces_512_);
v_sz_514_ = lean_array_size(v___x_513_);
v___x_515_ = ((size_t)0ULL);
v___x_516_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__3_spec__6(v_sz_514_, v___x_515_, v___x_513_);
v_msg_517_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v_msg_517_, 0, v_data_493_);
lean_ctor_set(v_msg_517_, 1, v_msg_495_);
lean_ctor_set(v_msg_517_, 2, v___x_516_);
v___x_518_ = l_Lean_addMessageContextFull___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__5(v_msg_517_, v___y_496_, v___y_497_, v___x_509_, v___y_499_);
lean_dec_ref_known(v___x_509_, 3);
v_a_519_ = lean_ctor_get(v___x_518_, 0);
v_isSharedCheck_557_ = !lean_is_exclusive(v___x_518_);
if (v_isSharedCheck_557_ == 0)
{
v___x_521_ = v___x_518_;
v_isShared_522_ = v_isSharedCheck_557_;
goto v_resetjp_520_;
}
else
{
lean_inc(v_a_519_);
lean_dec(v___x_518_);
v___x_521_ = lean_box(0);
v_isShared_522_ = v_isSharedCheck_557_;
goto v_resetjp_520_;
}
v_resetjp_520_:
{
lean_object* v___x_523_; lean_object* v_traceState_524_; lean_object* v_env_525_; lean_object* v_nextMacroScope_526_; lean_object* v_ngen_527_; lean_object* v_auxDeclNGen_528_; lean_object* v_cache_529_; lean_object* v_recordedDeps_530_; lean_object* v_messages_531_; lean_object* v_infoState_532_; lean_object* v_snapshotTasks_533_; lean_object* v___x_535_; uint8_t v_isShared_536_; uint8_t v_isSharedCheck_556_; 
v___x_523_ = lean_st_ref_take(v___y_499_);
v_traceState_524_ = lean_ctor_get(v___x_523_, 4);
v_env_525_ = lean_ctor_get(v___x_523_, 0);
v_nextMacroScope_526_ = lean_ctor_get(v___x_523_, 1);
v_ngen_527_ = lean_ctor_get(v___x_523_, 2);
v_auxDeclNGen_528_ = lean_ctor_get(v___x_523_, 3);
v_cache_529_ = lean_ctor_get(v___x_523_, 5);
v_recordedDeps_530_ = lean_ctor_get(v___x_523_, 6);
v_messages_531_ = lean_ctor_get(v___x_523_, 7);
v_infoState_532_ = lean_ctor_get(v___x_523_, 8);
v_snapshotTasks_533_ = lean_ctor_get(v___x_523_, 9);
v_isSharedCheck_556_ = !lean_is_exclusive(v___x_523_);
if (v_isSharedCheck_556_ == 0)
{
v___x_535_ = v___x_523_;
v_isShared_536_ = v_isSharedCheck_556_;
goto v_resetjp_534_;
}
else
{
lean_inc(v_snapshotTasks_533_);
lean_inc(v_infoState_532_);
lean_inc(v_messages_531_);
lean_inc(v_recordedDeps_530_);
lean_inc(v_cache_529_);
lean_inc(v_traceState_524_);
lean_inc(v_auxDeclNGen_528_);
lean_inc(v_ngen_527_);
lean_inc(v_nextMacroScope_526_);
lean_inc(v_env_525_);
lean_dec(v___x_523_);
v___x_535_ = lean_box(0);
v_isShared_536_ = v_isSharedCheck_556_;
goto v_resetjp_534_;
}
v_resetjp_534_:
{
uint64_t v_tid_537_; lean_object* v___x_539_; uint8_t v_isShared_540_; uint8_t v_isSharedCheck_554_; 
v_tid_537_ = lean_ctor_get_uint64(v_traceState_524_, sizeof(void*)*1);
v_isSharedCheck_554_ = !lean_is_exclusive(v_traceState_524_);
if (v_isSharedCheck_554_ == 0)
{
lean_object* v_unused_555_; 
v_unused_555_ = lean_ctor_get(v_traceState_524_, 0);
lean_dec(v_unused_555_);
v___x_539_ = v_traceState_524_;
v_isShared_540_ = v_isSharedCheck_554_;
goto v_resetjp_538_;
}
else
{
lean_dec(v_traceState_524_);
v___x_539_ = lean_box(0);
v_isShared_540_ = v_isSharedCheck_554_;
goto v_resetjp_538_;
}
v_resetjp_538_:
{
lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_545_; 
v___x_541_ = lean_box(0);
v___x_542_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_542_, 0, v_ref_494_);
lean_ctor_set(v___x_542_, 1, v_a_519_);
v___x_543_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_492_, v___x_542_);
if (v_isShared_540_ == 0)
{
lean_ctor_set(v___x_539_, 0, v___x_543_);
v___x_545_ = v___x_539_;
goto v_reusejp_544_;
}
else
{
lean_object* v_reuseFailAlloc_553_; 
v_reuseFailAlloc_553_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_553_, 0, v___x_543_);
lean_ctor_set_uint64(v_reuseFailAlloc_553_, sizeof(void*)*1, v_tid_537_);
v___x_545_ = v_reuseFailAlloc_553_;
goto v_reusejp_544_;
}
v_reusejp_544_:
{
lean_object* v___x_547_; 
if (v_isShared_536_ == 0)
{
lean_ctor_set(v___x_535_, 4, v___x_545_);
v___x_547_ = v___x_535_;
goto v_reusejp_546_;
}
else
{
lean_object* v_reuseFailAlloc_552_; 
v_reuseFailAlloc_552_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_552_, 0, v_env_525_);
lean_ctor_set(v_reuseFailAlloc_552_, 1, v_nextMacroScope_526_);
lean_ctor_set(v_reuseFailAlloc_552_, 2, v_ngen_527_);
lean_ctor_set(v_reuseFailAlloc_552_, 3, v_auxDeclNGen_528_);
lean_ctor_set(v_reuseFailAlloc_552_, 4, v___x_545_);
lean_ctor_set(v_reuseFailAlloc_552_, 5, v_cache_529_);
lean_ctor_set(v_reuseFailAlloc_552_, 6, v_recordedDeps_530_);
lean_ctor_set(v_reuseFailAlloc_552_, 7, v_messages_531_);
lean_ctor_set(v_reuseFailAlloc_552_, 8, v_infoState_532_);
lean_ctor_set(v_reuseFailAlloc_552_, 9, v_snapshotTasks_533_);
v___x_547_ = v_reuseFailAlloc_552_;
goto v_reusejp_546_;
}
v_reusejp_546_:
{
lean_object* v___x_548_; lean_object* v___x_550_; 
v___x_548_ = lean_st_ref_put(v___y_499_, v___x_547_);
if (v_isShared_522_ == 0)
{
lean_ctor_set(v___x_521_, 0, v___x_541_);
v___x_550_ = v___x_521_;
goto v_reusejp_549_;
}
else
{
lean_object* v_reuseFailAlloc_551_; 
v_reuseFailAlloc_551_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_551_, 0, v___x_541_);
v___x_550_ = v_reuseFailAlloc_551_;
goto v_reusejp_549_;
}
v_reusejp_549_:
{
return v___x_550_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__3___boxed(lean_object* v_oldTraces_558_, lean_object* v_data_559_, lean_object* v_ref_560_, lean_object* v_msg_561_, lean_object* v___y_562_, lean_object* v___y_563_, lean_object* v___y_564_, lean_object* v___y_565_, lean_object* v___y_566_){
_start:
{
lean_object* v_res_567_; 
v_res_567_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__3(v_oldTraces_558_, v_data_559_, v_ref_560_, v_msg_561_, v___y_562_, v___y_563_, v___y_564_, v___y_565_);
lean_dec(v___y_565_);
lean_dec_ref(v___y_564_);
lean_dec(v___y_563_);
lean_dec_ref(v___y_562_);
return v_res_567_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___closed__1(void){
_start:
{
lean_object* v___x_569_; lean_object* v___x_570_; 
v___x_569_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___closed__0));
v___x_570_ = l_Lean_stringToMessageData(v___x_569_);
return v___x_570_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7(lean_object* v_cls_571_, uint8_t v_collapsed_572_, lean_object* v_tag_573_, lean_object* v_opts_574_, uint8_t v_clsEnabled_575_, lean_object* v_oldTraces_576_, lean_object* v_msg_577_, lean_object* v_resStartStop_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_){
_start:
{
lean_object* v_fst_584_; lean_object* v_snd_585_; lean_object* v___y_587_; lean_object* v___y_588_; lean_object* v_data_589_; lean_object* v_fst_600_; lean_object* v_snd_601_; lean_object* v___x_602_; uint8_t v___x_603_; lean_object* v___y_605_; lean_object* v_a_606_; uint8_t v___y_621_; double v___y_653_; 
v_fst_584_ = lean_ctor_get(v_resStartStop_578_, 0);
lean_inc(v_fst_584_);
v_snd_585_ = lean_ctor_get(v_resStartStop_578_, 1);
lean_inc(v_snd_585_);
lean_dec_ref(v_resStartStop_578_);
v_fst_600_ = lean_ctor_get(v_snd_585_, 0);
lean_inc(v_fst_600_);
v_snd_601_ = lean_ctor_get(v_snd_585_, 1);
lean_inc(v_snd_601_);
lean_dec(v_snd_585_);
v___x_602_ = l_Lean_trace_profiler;
v___x_603_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_opts_574_, v___x_602_);
if (v___x_603_ == 0)
{
v___y_621_ = v___x_603_;
goto v___jp_620_;
}
else
{
lean_object* v___x_658_; uint8_t v___x_659_; 
v___x_658_ = l_Lean_trace_profiler_useHeartbeats;
v___x_659_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_opts_574_, v___x_658_);
if (v___x_659_ == 0)
{
lean_object* v___x_660_; lean_object* v___x_661_; double v___x_662_; double v___x_663_; double v___x_664_; 
v___x_660_ = l_Lean_trace_profiler_threshold;
v___x_661_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__6(v_opts_574_, v___x_660_);
v___x_662_ = lean_float_of_nat(v___x_661_);
lean_dec(v___x_661_);
v___x_663_ = lean_float_of_bits(4652007308841189376ULL);
v___x_664_ = lean_float_div(v___x_662_, v___x_663_);
v___y_653_ = v___x_664_;
goto v___jp_652_;
}
else
{
lean_object* v___x_665_; lean_object* v___x_666_; double v___x_667_; 
v___x_665_ = l_Lean_trace_profiler_threshold;
v___x_666_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__6(v_opts_574_, v___x_665_);
v___x_667_ = lean_float_of_nat(v___x_666_);
lean_dec(v___x_666_);
v___y_653_ = v___x_667_;
goto v___jp_652_;
}
}
v___jp_586_:
{
lean_object* v___x_590_; 
lean_inc(v___y_588_);
v___x_590_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__3(v_oldTraces_576_, v_data_589_, v___y_588_, v___y_587_, v___y_579_, v___y_580_, v___y_581_, v___y_582_);
if (lean_ptr_tag(v___x_590_) == 0)
{
lean_object* v___x_591_; 
lean_dec_ref_known(v___x_590_, 1);
v___x_591_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4___redArg(v_fst_584_);
return v___x_591_;
}
else
{
lean_object* v_a_592_; lean_object* v___x_594_; uint8_t v_isShared_595_; uint8_t v_isSharedCheck_599_; 
lean_dec(v_fst_584_);
v_a_592_ = lean_ctor_get(v___x_590_, 0);
v_isSharedCheck_599_ = !lean_is_exclusive(v___x_590_);
if (v_isSharedCheck_599_ == 0)
{
v___x_594_ = v___x_590_;
v_isShared_595_ = v_isSharedCheck_599_;
goto v_resetjp_593_;
}
else
{
lean_inc(v_a_592_);
lean_dec(v___x_590_);
v___x_594_ = lean_box(0);
v_isShared_595_ = v_isSharedCheck_599_;
goto v_resetjp_593_;
}
v_resetjp_593_:
{
lean_object* v___x_597_; 
if (v_isShared_595_ == 0)
{
v___x_597_ = v___x_594_;
goto v_reusejp_596_;
}
else
{
lean_object* v_reuseFailAlloc_598_; 
v_reuseFailAlloc_598_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_598_, 0, v_a_592_);
v___x_597_ = v_reuseFailAlloc_598_;
goto v_reusejp_596_;
}
v_reusejp_596_:
{
return v___x_597_;
}
}
}
}
v___jp_604_:
{
uint8_t v_result_607_; lean_object* v___x_608_; lean_object* v___x_609_; double v___x_610_; lean_object* v_data_611_; 
v_result_607_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7_spec__12(v_fst_584_);
v___x_608_ = lean_box(v_result_607_);
v___x_609_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_609_, 0, v___x_608_);
v___x_610_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_573_);
lean_inc_ref(v___x_609_);
lean_inc(v_cls_571_);
v_data_611_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_611_, 0, v_cls_571_);
lean_ctor_set(v_data_611_, 1, v___x_609_);
lean_ctor_set(v_data_611_, 2, v_tag_573_);
lean_ctor_set_float(v_data_611_, sizeof(void*)*3, v___x_610_);
lean_ctor_set_float(v_data_611_, sizeof(void*)*3 + 8, v___x_610_);
lean_ctor_set_uint8(v_data_611_, sizeof(void*)*3 + 16, v_collapsed_572_);
if (v___x_603_ == 0)
{
lean_dec_ref_known(v___x_609_, 1);
lean_dec(v_snd_601_);
lean_dec(v_fst_600_);
lean_dec_ref(v_tag_573_);
lean_dec(v_cls_571_);
v___y_587_ = v_a_606_;
v___y_588_ = v___y_605_;
v_data_589_ = v_data_611_;
goto v___jp_586_;
}
else
{
lean_object* v_data_612_; double v___x_613_; double v___x_614_; 
lean_dec_ref_known(v_data_611_, 3);
v_data_612_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_612_, 0, v_cls_571_);
lean_ctor_set(v_data_612_, 1, v___x_609_);
lean_ctor_set(v_data_612_, 2, v_tag_573_);
v___x_613_ = lean_unbox_float(v_fst_600_);
lean_dec(v_fst_600_);
lean_ctor_set_float(v_data_612_, sizeof(void*)*3, v___x_613_);
v___x_614_ = lean_unbox_float(v_snd_601_);
lean_dec(v_snd_601_);
lean_ctor_set_float(v_data_612_, sizeof(void*)*3 + 8, v___x_614_);
lean_ctor_set_uint8(v_data_612_, sizeof(void*)*3 + 16, v_collapsed_572_);
v___y_587_ = v_a_606_;
v___y_588_ = v___y_605_;
v_data_589_ = v_data_612_;
goto v___jp_586_;
}
}
v___jp_615_:
{
lean_object* v_ref_616_; lean_object* v___x_617_; 
v_ref_616_ = lean_ctor_get(v___y_581_, 2);
lean_inc(v___y_582_);
lean_inc_ref(v___y_581_);
lean_inc(v___y_580_);
lean_inc_ref(v___y_579_);
lean_inc(v_fst_584_);
v___x_617_ = lean_apply_6(v_msg_577_, v_fst_584_, v___y_579_, v___y_580_, v___y_581_, v___y_582_, lean_box(0));
if (lean_ptr_tag(v___x_617_) == 0)
{
lean_object* v_a_618_; 
v_a_618_ = lean_ctor_get(v___x_617_, 0);
lean_inc(v_a_618_);
lean_dec_ref_known(v___x_617_, 1);
v___y_605_ = v_ref_616_;
v_a_606_ = v_a_618_;
goto v___jp_604_;
}
else
{
lean_object* v___x_619_; 
lean_dec_ref_known(v___x_617_, 1);
v___x_619_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___closed__1);
v___y_605_ = v_ref_616_;
v_a_606_ = v___x_619_;
goto v___jp_604_;
}
}
v___jp_620_:
{
if (v_clsEnabled_575_ == 0)
{
if (v___y_621_ == 0)
{
lean_object* v___x_622_; lean_object* v_traceState_623_; lean_object* v_env_624_; lean_object* v_nextMacroScope_625_; lean_object* v_ngen_626_; lean_object* v_auxDeclNGen_627_; lean_object* v_cache_628_; lean_object* v_recordedDeps_629_; lean_object* v_messages_630_; lean_object* v_infoState_631_; lean_object* v_snapshotTasks_632_; lean_object* v___x_634_; uint8_t v_isShared_635_; uint8_t v_isSharedCheck_651_; 
lean_dec(v_snd_601_);
lean_dec(v_fst_600_);
lean_dec_ref(v_msg_577_);
lean_dec_ref(v_tag_573_);
lean_dec(v_cls_571_);
v___x_622_ = lean_st_ref_take(v___y_582_);
v_traceState_623_ = lean_ctor_get(v___x_622_, 4);
v_env_624_ = lean_ctor_get(v___x_622_, 0);
v_nextMacroScope_625_ = lean_ctor_get(v___x_622_, 1);
v_ngen_626_ = lean_ctor_get(v___x_622_, 2);
v_auxDeclNGen_627_ = lean_ctor_get(v___x_622_, 3);
v_cache_628_ = lean_ctor_get(v___x_622_, 5);
v_recordedDeps_629_ = lean_ctor_get(v___x_622_, 6);
v_messages_630_ = lean_ctor_get(v___x_622_, 7);
v_infoState_631_ = lean_ctor_get(v___x_622_, 8);
v_snapshotTasks_632_ = lean_ctor_get(v___x_622_, 9);
v_isSharedCheck_651_ = !lean_is_exclusive(v___x_622_);
if (v_isSharedCheck_651_ == 0)
{
v___x_634_ = v___x_622_;
v_isShared_635_ = v_isSharedCheck_651_;
goto v_resetjp_633_;
}
else
{
lean_inc(v_snapshotTasks_632_);
lean_inc(v_infoState_631_);
lean_inc(v_messages_630_);
lean_inc(v_recordedDeps_629_);
lean_inc(v_cache_628_);
lean_inc(v_traceState_623_);
lean_inc(v_auxDeclNGen_627_);
lean_inc(v_ngen_626_);
lean_inc(v_nextMacroScope_625_);
lean_inc(v_env_624_);
lean_dec(v___x_622_);
v___x_634_ = lean_box(0);
v_isShared_635_ = v_isSharedCheck_651_;
goto v_resetjp_633_;
}
v_resetjp_633_:
{
uint64_t v_tid_636_; lean_object* v_traces_637_; lean_object* v___x_639_; uint8_t v_isShared_640_; uint8_t v_isSharedCheck_650_; 
v_tid_636_ = lean_ctor_get_uint64(v_traceState_623_, sizeof(void*)*1);
v_traces_637_ = lean_ctor_get(v_traceState_623_, 0);
v_isSharedCheck_650_ = !lean_is_exclusive(v_traceState_623_);
if (v_isSharedCheck_650_ == 0)
{
v___x_639_ = v_traceState_623_;
v_isShared_640_ = v_isSharedCheck_650_;
goto v_resetjp_638_;
}
else
{
lean_inc(v_traces_637_);
lean_dec(v_traceState_623_);
v___x_639_ = lean_box(0);
v_isShared_640_ = v_isSharedCheck_650_;
goto v_resetjp_638_;
}
v_resetjp_638_:
{
lean_object* v___x_641_; lean_object* v___x_643_; 
v___x_641_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_576_, v_traces_637_);
lean_dec_ref(v_traces_637_);
if (v_isShared_640_ == 0)
{
lean_ctor_set(v___x_639_, 0, v___x_641_);
v___x_643_ = v___x_639_;
goto v_reusejp_642_;
}
else
{
lean_object* v_reuseFailAlloc_649_; 
v_reuseFailAlloc_649_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_649_, 0, v___x_641_);
lean_ctor_set_uint64(v_reuseFailAlloc_649_, sizeof(void*)*1, v_tid_636_);
v___x_643_ = v_reuseFailAlloc_649_;
goto v_reusejp_642_;
}
v_reusejp_642_:
{
lean_object* v___x_645_; 
if (v_isShared_635_ == 0)
{
lean_ctor_set(v___x_634_, 4, v___x_643_);
v___x_645_ = v___x_634_;
goto v_reusejp_644_;
}
else
{
lean_object* v_reuseFailAlloc_648_; 
v_reuseFailAlloc_648_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_648_, 0, v_env_624_);
lean_ctor_set(v_reuseFailAlloc_648_, 1, v_nextMacroScope_625_);
lean_ctor_set(v_reuseFailAlloc_648_, 2, v_ngen_626_);
lean_ctor_set(v_reuseFailAlloc_648_, 3, v_auxDeclNGen_627_);
lean_ctor_set(v_reuseFailAlloc_648_, 4, v___x_643_);
lean_ctor_set(v_reuseFailAlloc_648_, 5, v_cache_628_);
lean_ctor_set(v_reuseFailAlloc_648_, 6, v_recordedDeps_629_);
lean_ctor_set(v_reuseFailAlloc_648_, 7, v_messages_630_);
lean_ctor_set(v_reuseFailAlloc_648_, 8, v_infoState_631_);
lean_ctor_set(v_reuseFailAlloc_648_, 9, v_snapshotTasks_632_);
v___x_645_ = v_reuseFailAlloc_648_;
goto v_reusejp_644_;
}
v_reusejp_644_:
{
lean_object* v___x_646_; lean_object* v___x_647_; 
v___x_646_ = lean_st_ref_put(v___y_582_, v___x_645_);
v___x_647_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4___redArg(v_fst_584_);
return v___x_647_;
}
}
}
}
}
else
{
goto v___jp_615_;
}
}
else
{
goto v___jp_615_;
}
}
v___jp_652_:
{
double v___x_654_; double v___x_655_; double v___x_656_; uint8_t v___x_657_; 
v___x_654_ = lean_unbox_float(v_snd_601_);
v___x_655_ = lean_unbox_float(v_fst_600_);
v___x_656_ = lean_float_sub(v___x_654_, v___x_655_);
v___x_657_ = lean_float_decLt(v___y_653_, v___x_656_);
v___y_621_ = v___x_657_;
goto v___jp_620_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___boxed(lean_object* v_cls_668_, lean_object* v_collapsed_669_, lean_object* v_tag_670_, lean_object* v_opts_671_, lean_object* v_clsEnabled_672_, lean_object* v_oldTraces_673_, lean_object* v_msg_674_, lean_object* v_resStartStop_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_){
_start:
{
uint8_t v_collapsed_boxed_681_; uint8_t v_clsEnabled_boxed_682_; lean_object* v_res_683_; 
v_collapsed_boxed_681_ = lean_unbox(v_collapsed_669_);
v_clsEnabled_boxed_682_ = lean_unbox(v_clsEnabled_672_);
v_res_683_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7(v_cls_668_, v_collapsed_boxed_681_, v_tag_670_, v_opts_671_, v_clsEnabled_boxed_682_, v_oldTraces_673_, v_msg_674_, v_resStartStop_675_, v___y_676_, v___y_677_, v___y_678_, v___y_679_);
lean_dec(v___y_679_);
lean_dec_ref(v___y_678_);
lean_dec(v___y_677_);
lean_dec_ref(v___y_676_);
lean_dec_ref(v_opts_671_);
return v_res_683_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15___redArg(lean_object* v_keys_684_, lean_object* v_k_685_, uint8_t v_miss_686_, size_t v_i_687_){
_start:
{
size_t v___x_688_; uint8_t v___x_689_; 
v___x_688_ = lean_array_size(v_keys_684_);
v___x_689_ = lean_usize_dec_lt(v_i_687_, v___x_688_);
if (v___x_689_ == 0)
{
return v_miss_686_;
}
else
{
lean_object* v_key_690_; uint8_t v___x_691_; 
v_key_690_ = lean_array_uget_borrowed(v_keys_684_, v_i_687_);
v___x_691_ = l_Lean_instBEqMVarId_beq(v_k_685_, v_key_690_);
if (v___x_691_ == 0)
{
size_t v___x_692_; size_t v___x_693_; 
v___x_692_ = ((size_t)1ULL);
v___x_693_ = lean_usize_add(v_i_687_, v___x_692_);
v_i_687_ = v___x_693_;
goto _start;
}
else
{
return v___x_691_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15___redArg___boxed(lean_object* v_keys_695_, lean_object* v_k_696_, lean_object* v_miss_697_, lean_object* v_i_698_){
_start:
{
uint8_t v_miss_boxed_699_; size_t v_i_boxed_700_; uint8_t v_res_701_; lean_object* v_r_702_; 
v_miss_boxed_699_ = lean_unbox(v_miss_697_);
v_i_boxed_700_ = lean_unbox_usize(v_i_698_);
lean_dec(v_i_698_);
v_res_701_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15___redArg(v_keys_695_, v_k_696_, v_miss_boxed_699_, v_i_boxed_700_);
lean_dec(v_k_696_);
lean_dec_ref(v_keys_695_);
v_r_702_ = lean_box(v_res_701_);
return v_r_702_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12___redArg(lean_object* v_x_703_, size_t v_x_704_, lean_object* v_x_705_){
_start:
{
if (lean_ptr_tag(v_x_703_) == 0)
{
lean_object* v_es_706_; lean_object* v___x_707_; size_t v___x_708_; size_t v___x_709_; lean_object* v_j_710_; lean_object* v___x_711_; 
v_es_706_ = lean_ctor_get(v_x_703_, 0);
v___x_707_ = lean_box(2);
v___x_708_ = ((size_t)31ULL);
v___x_709_ = lean_usize_land(v_x_704_, v___x_708_);
v_j_710_ = lean_usize_to_nat(v___x_709_);
v___x_711_ = lean_array_get_borrowed(v___x_707_, v_es_706_, v_j_710_);
lean_dec(v_j_710_);
switch(lean_obj_tag(v___x_711_))
{
case 0:
{
lean_object* v_key_712_; uint8_t v___x_713_; 
v_key_712_ = lean_ctor_get(v___x_711_, 0);
v___x_713_ = l_Lean_instBEqMVarId_beq(v_x_705_, v_key_712_);
return v___x_713_;
}
case 1:
{
lean_object* v_node_714_; size_t v___x_715_; size_t v___x_716_; 
v_node_714_ = lean_ctor_get(v___x_711_, 0);
v___x_715_ = ((size_t)5ULL);
v___x_716_ = lean_usize_shift_right(v_x_704_, v___x_715_);
v_x_703_ = v_node_714_;
v_x_704_ = v___x_716_;
goto _start;
}
case 2:
{
uint8_t v___x_718_; 
v___x_718_ = 0;
return v___x_718_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_719_; uint8_t v___x_720_; size_t v_i_721_; uint8_t v___x_722_; 
v_ks_719_ = lean_ctor_get(v_x_703_, 0);
v___x_720_ = 0;
v_i_721_ = ((size_t)0ULL);
v___x_722_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15___redArg(v_ks_719_, v_x_705_, v___x_720_, v_i_721_);
return v___x_722_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12___redArg___boxed(lean_object* v_x_723_, lean_object* v_x_724_, lean_object* v_x_725_){
_start:
{
size_t v_x_69903__boxed_726_; uint8_t v_res_727_; lean_object* v_r_728_; 
v_x_69903__boxed_726_ = lean_unbox_usize(v_x_724_);
lean_dec(v_x_724_);
v_res_727_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12___redArg(v_x_723_, v_x_69903__boxed_726_, v_x_725_);
lean_dec(v_x_725_);
lean_dec_ref(v_x_723_);
v_r_728_ = lean_box(v_res_727_);
return v_r_728_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10___redArg(lean_object* v_x_729_, lean_object* v_x_730_){
_start:
{
uint64_t v___x_731_; size_t v___x_732_; uint8_t v___x_733_; 
v___x_731_ = l_Lean_instHashableMVarId_hash(v_x_730_);
v___x_732_ = lean_uint64_to_usize(v___x_731_);
v___x_733_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12___redArg(v_x_729_, v___x_732_, v_x_730_);
return v___x_733_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10___redArg___boxed(lean_object* v_x_734_, lean_object* v_x_735_){
_start:
{
uint8_t v_res_736_; lean_object* v_r_737_; 
v_res_736_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10___redArg(v_x_734_, v_x_735_);
lean_dec(v_x_735_);
lean_dec_ref(v_x_734_);
v_r_737_ = lean_box(v_res_736_);
return v_r_737_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___redArg(lean_object* v_mvarId_738_, lean_object* v___y_739_){
_start:
{
lean_object* v___x_741_; lean_object* v_mctx_742_; lean_object* v_eAssignment_743_; uint8_t v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; 
v___x_741_ = lean_st_ref_get(v___y_739_);
v_mctx_742_ = lean_ctor_get(v___x_741_, 0);
lean_inc_ref(v_mctx_742_);
lean_dec(v___x_741_);
v_eAssignment_743_ = lean_ctor_get(v_mctx_742_, 8);
lean_inc_ref(v_eAssignment_743_);
lean_dec_ref(v_mctx_742_);
v___x_744_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10___redArg(v_eAssignment_743_, v_mvarId_738_);
lean_dec_ref(v_eAssignment_743_);
v___x_745_ = lean_box(v___x_744_);
v___x_746_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_746_, 0, v___x_745_);
return v___x_746_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___redArg___boxed(lean_object* v_mvarId_747_, lean_object* v___y_748_, lean_object* v___y_749_){
_start:
{
lean_object* v_res_750_; 
v_res_750_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___redArg(v_mvarId_747_, v___y_748_);
lean_dec(v___y_748_);
lean_dec(v_mvarId_747_);
return v_res_750_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(lean_object* v_msg_751_, lean_object* v___y_752_, lean_object* v___y_753_, lean_object* v___y_754_, lean_object* v___y_755_){
_start:
{
lean_object* v_ref_757_; lean_object* v___x_758_; lean_object* v_a_759_; lean_object* v___x_761_; uint8_t v_isShared_762_; uint8_t v_isSharedCheck_767_; 
v_ref_757_ = lean_ctor_get(v___y_754_, 2);
v___x_758_ = l_Lean_addMessageContextFull___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__5(v_msg_751_, v___y_752_, v___y_753_, v___y_754_, v___y_755_);
v_a_759_ = lean_ctor_get(v___x_758_, 0);
v_isSharedCheck_767_ = !lean_is_exclusive(v___x_758_);
if (v_isSharedCheck_767_ == 0)
{
v___x_761_ = v___x_758_;
v_isShared_762_ = v_isSharedCheck_767_;
goto v_resetjp_760_;
}
else
{
lean_inc(v_a_759_);
lean_dec(v___x_758_);
v___x_761_ = lean_box(0);
v_isShared_762_ = v_isSharedCheck_767_;
goto v_resetjp_760_;
}
v_resetjp_760_:
{
lean_object* v___x_763_; lean_object* v___x_765_; 
lean_inc(v_ref_757_);
v___x_763_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_763_, 0, v_ref_757_);
lean_ctor_set(v___x_763_, 1, v_a_759_);
if (v_isShared_762_ == 0)
{
lean_ctor_set_tag(v___x_761_, 1);
lean_ctor_set(v___x_761_, 0, v___x_763_);
v___x_765_ = v___x_761_;
goto v_reusejp_764_;
}
else
{
lean_object* v_reuseFailAlloc_766_; 
v_reuseFailAlloc_766_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_766_, 0, v___x_763_);
v___x_765_ = v_reuseFailAlloc_766_;
goto v_reusejp_764_;
}
v_reusejp_764_:
{
return v___x_765_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg___boxed(lean_object* v_msg_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_, lean_object* v___y_773_){
_start:
{
lean_object* v_res_774_; 
v_res_774_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v_msg_768_, v___y_769_, v___y_770_, v___y_771_, v___y_772_);
lean_dec(v___y_772_);
lean_dec_ref(v___y_771_);
lean_dec(v___y_770_);
lean_dec_ref(v___y_769_);
return v_res_774_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___closed__1(void){
_start:
{
lean_object* v___x_776_; lean_object* v___x_777_; 
v___x_776_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___closed__0));
v___x_777_ = l_Lean_stringToMessageData(v___x_776_);
return v___x_777_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5(lean_object* v_a_778_, lean_object* v_x_779_, lean_object* v___y_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_){
_start:
{
lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; 
v___x_785_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___closed__1, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___closed__1_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___closed__1);
v___x_786_ = l_Lean_Exception_toMessageData(v_a_778_);
v___x_787_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_787_, 0, v___x_785_);
lean_ctor_set(v___x_787_, 1, v___x_786_);
v___x_788_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_788_, 0, v___x_787_);
return v___x_788_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___boxed(lean_object* v_a_789_, lean_object* v_x_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_, lean_object* v___y_795_){
_start:
{
lean_object* v_res_796_; 
v_res_796_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5(v_a_789_, v_x_790_, v___y_791_, v___y_792_, v___y_793_, v___y_794_);
lean_dec(v___y_794_);
lean_dec_ref(v___y_793_);
lean_dec(v___y_792_);
lean_dec_ref(v___y_791_);
lean_dec_ref(v_x_790_);
lean_dec_ref(v_a_789_);
return v_res_796_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__5(lean_object* v_e_797_){
_start:
{
if (lean_ptr_tag(v_e_797_) == 0)
{
uint8_t v___x_798_; 
v___x_798_ = 2;
return v___x_798_;
}
else
{
uint8_t v___x_799_; 
v___x_799_ = 0;
return v___x_799_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__5___boxed(lean_object* v_e_800_){
_start:
{
uint8_t v_res_801_; lean_object* v_r_802_; 
v_res_801_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__5(v_e_800_);
lean_dec_ref(v_e_800_);
v_r_802_ = lean_box(v_res_801_);
return v_r_802_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(lean_object* v_cls_803_, uint8_t v_collapsed_804_, lean_object* v_tag_805_, lean_object* v_opts_806_, uint8_t v_clsEnabled_807_, lean_object* v_oldTraces_808_, lean_object* v_msg_809_, lean_object* v_resStartStop_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v___y_813_, lean_object* v___y_814_){
_start:
{
lean_object* v_fst_816_; lean_object* v_snd_817_; lean_object* v___y_819_; lean_object* v___y_820_; lean_object* v_data_821_; lean_object* v_fst_832_; lean_object* v_snd_833_; lean_object* v___x_834_; uint8_t v___x_835_; lean_object* v___y_837_; lean_object* v_a_838_; uint8_t v___y_853_; double v___y_885_; 
v_fst_816_ = lean_ctor_get(v_resStartStop_810_, 0);
lean_inc(v_fst_816_);
v_snd_817_ = lean_ctor_get(v_resStartStop_810_, 1);
lean_inc(v_snd_817_);
lean_dec_ref(v_resStartStop_810_);
v_fst_832_ = lean_ctor_get(v_snd_817_, 0);
lean_inc(v_fst_832_);
v_snd_833_ = lean_ctor_get(v_snd_817_, 1);
lean_inc(v_snd_833_);
lean_dec(v_snd_817_);
v___x_834_ = l_Lean_trace_profiler;
v___x_835_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_opts_806_, v___x_834_);
if (v___x_835_ == 0)
{
v___y_853_ = v___x_835_;
goto v___jp_852_;
}
else
{
lean_object* v___x_890_; uint8_t v___x_891_; 
v___x_890_ = l_Lean_trace_profiler_useHeartbeats;
v___x_891_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_opts_806_, v___x_890_);
if (v___x_891_ == 0)
{
lean_object* v___x_892_; lean_object* v___x_893_; double v___x_894_; double v___x_895_; double v___x_896_; 
v___x_892_ = l_Lean_trace_profiler_threshold;
v___x_893_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__6(v_opts_806_, v___x_892_);
v___x_894_ = lean_float_of_nat(v___x_893_);
lean_dec(v___x_893_);
v___x_895_ = lean_float_of_bits(4652007308841189376ULL);
v___x_896_ = lean_float_div(v___x_894_, v___x_895_);
v___y_885_ = v___x_896_;
goto v___jp_884_;
}
else
{
lean_object* v___x_897_; lean_object* v___x_898_; double v___x_899_; 
v___x_897_ = l_Lean_trace_profiler_threshold;
v___x_898_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__6(v_opts_806_, v___x_897_);
v___x_899_ = lean_float_of_nat(v___x_898_);
lean_dec(v___x_898_);
v___y_885_ = v___x_899_;
goto v___jp_884_;
}
}
v___jp_818_:
{
lean_object* v___x_822_; 
lean_inc(v___y_820_);
v___x_822_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__3(v_oldTraces_808_, v_data_821_, v___y_820_, v___y_819_, v___y_811_, v___y_812_, v___y_813_, v___y_814_);
if (lean_ptr_tag(v___x_822_) == 0)
{
lean_object* v___x_823_; 
lean_dec_ref_known(v___x_822_, 1);
v___x_823_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4___redArg(v_fst_816_);
return v___x_823_;
}
else
{
lean_object* v_a_824_; lean_object* v___x_826_; uint8_t v_isShared_827_; uint8_t v_isSharedCheck_831_; 
lean_dec(v_fst_816_);
v_a_824_ = lean_ctor_get(v___x_822_, 0);
v_isSharedCheck_831_ = !lean_is_exclusive(v___x_822_);
if (v_isSharedCheck_831_ == 0)
{
v___x_826_ = v___x_822_;
v_isShared_827_ = v_isSharedCheck_831_;
goto v_resetjp_825_;
}
else
{
lean_inc(v_a_824_);
lean_dec(v___x_822_);
v___x_826_ = lean_box(0);
v_isShared_827_ = v_isSharedCheck_831_;
goto v_resetjp_825_;
}
v_resetjp_825_:
{
lean_object* v___x_829_; 
if (v_isShared_827_ == 0)
{
v___x_829_ = v___x_826_;
goto v_reusejp_828_;
}
else
{
lean_object* v_reuseFailAlloc_830_; 
v_reuseFailAlloc_830_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_830_, 0, v_a_824_);
v___x_829_ = v_reuseFailAlloc_830_;
goto v_reusejp_828_;
}
v_reusejp_828_:
{
return v___x_829_;
}
}
}
}
v___jp_836_:
{
uint8_t v_result_839_; lean_object* v___x_840_; lean_object* v___x_841_; double v___x_842_; lean_object* v_data_843_; 
v_result_839_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__5(v_fst_816_);
v___x_840_ = lean_box(v_result_839_);
v___x_841_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_841_, 0, v___x_840_);
v___x_842_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_805_);
lean_inc_ref(v___x_841_);
lean_inc(v_cls_803_);
v_data_843_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_843_, 0, v_cls_803_);
lean_ctor_set(v_data_843_, 1, v___x_841_);
lean_ctor_set(v_data_843_, 2, v_tag_805_);
lean_ctor_set_float(v_data_843_, sizeof(void*)*3, v___x_842_);
lean_ctor_set_float(v_data_843_, sizeof(void*)*3 + 8, v___x_842_);
lean_ctor_set_uint8(v_data_843_, sizeof(void*)*3 + 16, v_collapsed_804_);
if (v___x_835_ == 0)
{
lean_dec_ref_known(v___x_841_, 1);
lean_dec(v_snd_833_);
lean_dec(v_fst_832_);
lean_dec_ref(v_tag_805_);
lean_dec(v_cls_803_);
v___y_819_ = v_a_838_;
v___y_820_ = v___y_837_;
v_data_821_ = v_data_843_;
goto v___jp_818_;
}
else
{
lean_object* v_data_844_; double v___x_845_; double v___x_846_; 
lean_dec_ref_known(v_data_843_, 3);
v_data_844_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_844_, 0, v_cls_803_);
lean_ctor_set(v_data_844_, 1, v___x_841_);
lean_ctor_set(v_data_844_, 2, v_tag_805_);
v___x_845_ = lean_unbox_float(v_fst_832_);
lean_dec(v_fst_832_);
lean_ctor_set_float(v_data_844_, sizeof(void*)*3, v___x_845_);
v___x_846_ = lean_unbox_float(v_snd_833_);
lean_dec(v_snd_833_);
lean_ctor_set_float(v_data_844_, sizeof(void*)*3 + 8, v___x_846_);
lean_ctor_set_uint8(v_data_844_, sizeof(void*)*3 + 16, v_collapsed_804_);
v___y_819_ = v_a_838_;
v___y_820_ = v___y_837_;
v_data_821_ = v_data_844_;
goto v___jp_818_;
}
}
v___jp_847_:
{
lean_object* v_ref_848_; lean_object* v___x_849_; 
v_ref_848_ = lean_ctor_get(v___y_813_, 2);
lean_inc(v___y_814_);
lean_inc_ref(v___y_813_);
lean_inc(v___y_812_);
lean_inc_ref(v___y_811_);
lean_inc(v_fst_816_);
v___x_849_ = lean_apply_6(v_msg_809_, v_fst_816_, v___y_811_, v___y_812_, v___y_813_, v___y_814_, lean_box(0));
if (lean_ptr_tag(v___x_849_) == 0)
{
lean_object* v_a_850_; 
v_a_850_ = lean_ctor_get(v___x_849_, 0);
lean_inc(v_a_850_);
lean_dec_ref_known(v___x_849_, 1);
v___y_837_ = v_ref_848_;
v_a_838_ = v_a_850_;
goto v___jp_836_;
}
else
{
lean_object* v___x_851_; 
lean_dec_ref_known(v___x_849_, 1);
v___x_851_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___closed__1);
v___y_837_ = v_ref_848_;
v_a_838_ = v___x_851_;
goto v___jp_836_;
}
}
v___jp_852_:
{
if (v_clsEnabled_807_ == 0)
{
if (v___y_853_ == 0)
{
lean_object* v___x_854_; lean_object* v_traceState_855_; lean_object* v_env_856_; lean_object* v_nextMacroScope_857_; lean_object* v_ngen_858_; lean_object* v_auxDeclNGen_859_; lean_object* v_cache_860_; lean_object* v_recordedDeps_861_; lean_object* v_messages_862_; lean_object* v_infoState_863_; lean_object* v_snapshotTasks_864_; lean_object* v___x_866_; uint8_t v_isShared_867_; uint8_t v_isSharedCheck_883_; 
lean_dec(v_snd_833_);
lean_dec(v_fst_832_);
lean_dec_ref(v_msg_809_);
lean_dec_ref(v_tag_805_);
lean_dec(v_cls_803_);
v___x_854_ = lean_st_ref_take(v___y_814_);
v_traceState_855_ = lean_ctor_get(v___x_854_, 4);
v_env_856_ = lean_ctor_get(v___x_854_, 0);
v_nextMacroScope_857_ = lean_ctor_get(v___x_854_, 1);
v_ngen_858_ = lean_ctor_get(v___x_854_, 2);
v_auxDeclNGen_859_ = lean_ctor_get(v___x_854_, 3);
v_cache_860_ = lean_ctor_get(v___x_854_, 5);
v_recordedDeps_861_ = lean_ctor_get(v___x_854_, 6);
v_messages_862_ = lean_ctor_get(v___x_854_, 7);
v_infoState_863_ = lean_ctor_get(v___x_854_, 8);
v_snapshotTasks_864_ = lean_ctor_get(v___x_854_, 9);
v_isSharedCheck_883_ = !lean_is_exclusive(v___x_854_);
if (v_isSharedCheck_883_ == 0)
{
v___x_866_ = v___x_854_;
v_isShared_867_ = v_isSharedCheck_883_;
goto v_resetjp_865_;
}
else
{
lean_inc(v_snapshotTasks_864_);
lean_inc(v_infoState_863_);
lean_inc(v_messages_862_);
lean_inc(v_recordedDeps_861_);
lean_inc(v_cache_860_);
lean_inc(v_traceState_855_);
lean_inc(v_auxDeclNGen_859_);
lean_inc(v_ngen_858_);
lean_inc(v_nextMacroScope_857_);
lean_inc(v_env_856_);
lean_dec(v___x_854_);
v___x_866_ = lean_box(0);
v_isShared_867_ = v_isSharedCheck_883_;
goto v_resetjp_865_;
}
v_resetjp_865_:
{
uint64_t v_tid_868_; lean_object* v_traces_869_; lean_object* v___x_871_; uint8_t v_isShared_872_; uint8_t v_isSharedCheck_882_; 
v_tid_868_ = lean_ctor_get_uint64(v_traceState_855_, sizeof(void*)*1);
v_traces_869_ = lean_ctor_get(v_traceState_855_, 0);
v_isSharedCheck_882_ = !lean_is_exclusive(v_traceState_855_);
if (v_isSharedCheck_882_ == 0)
{
v___x_871_ = v_traceState_855_;
v_isShared_872_ = v_isSharedCheck_882_;
goto v_resetjp_870_;
}
else
{
lean_inc(v_traces_869_);
lean_dec(v_traceState_855_);
v___x_871_ = lean_box(0);
v_isShared_872_ = v_isSharedCheck_882_;
goto v_resetjp_870_;
}
v_resetjp_870_:
{
lean_object* v___x_873_; lean_object* v___x_875_; 
v___x_873_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_808_, v_traces_869_);
lean_dec_ref(v_traces_869_);
if (v_isShared_872_ == 0)
{
lean_ctor_set(v___x_871_, 0, v___x_873_);
v___x_875_ = v___x_871_;
goto v_reusejp_874_;
}
else
{
lean_object* v_reuseFailAlloc_881_; 
v_reuseFailAlloc_881_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_881_, 0, v___x_873_);
lean_ctor_set_uint64(v_reuseFailAlloc_881_, sizeof(void*)*1, v_tid_868_);
v___x_875_ = v_reuseFailAlloc_881_;
goto v_reusejp_874_;
}
v_reusejp_874_:
{
lean_object* v___x_877_; 
if (v_isShared_867_ == 0)
{
lean_ctor_set(v___x_866_, 4, v___x_875_);
v___x_877_ = v___x_866_;
goto v_reusejp_876_;
}
else
{
lean_object* v_reuseFailAlloc_880_; 
v_reuseFailAlloc_880_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_880_, 0, v_env_856_);
lean_ctor_set(v_reuseFailAlloc_880_, 1, v_nextMacroScope_857_);
lean_ctor_set(v_reuseFailAlloc_880_, 2, v_ngen_858_);
lean_ctor_set(v_reuseFailAlloc_880_, 3, v_auxDeclNGen_859_);
lean_ctor_set(v_reuseFailAlloc_880_, 4, v___x_875_);
lean_ctor_set(v_reuseFailAlloc_880_, 5, v_cache_860_);
lean_ctor_set(v_reuseFailAlloc_880_, 6, v_recordedDeps_861_);
lean_ctor_set(v_reuseFailAlloc_880_, 7, v_messages_862_);
lean_ctor_set(v_reuseFailAlloc_880_, 8, v_infoState_863_);
lean_ctor_set(v_reuseFailAlloc_880_, 9, v_snapshotTasks_864_);
v___x_877_ = v_reuseFailAlloc_880_;
goto v_reusejp_876_;
}
v_reusejp_876_:
{
lean_object* v___x_878_; lean_object* v___x_879_; 
v___x_878_ = lean_st_ref_put(v___y_814_, v___x_877_);
v___x_879_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4___redArg(v_fst_816_);
return v___x_879_;
}
}
}
}
}
else
{
goto v___jp_847_;
}
}
else
{
goto v___jp_847_;
}
}
v___jp_884_:
{
double v___x_886_; double v___x_887_; double v___x_888_; uint8_t v___x_889_; 
v___x_886_ = lean_unbox_float(v_snd_833_);
v___x_887_ = lean_unbox_float(v_fst_832_);
v___x_888_ = lean_float_sub(v___x_886_, v___x_887_);
v___x_889_ = lean_float_decLt(v___y_885_, v___x_888_);
v___y_853_ = v___x_889_;
goto v___jp_852_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3___boxed(lean_object* v_cls_900_, lean_object* v_collapsed_901_, lean_object* v_tag_902_, lean_object* v_opts_903_, lean_object* v_clsEnabled_904_, lean_object* v_oldTraces_905_, lean_object* v_msg_906_, lean_object* v_resStartStop_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_){
_start:
{
uint8_t v_collapsed_boxed_913_; uint8_t v_clsEnabled_boxed_914_; lean_object* v_res_915_; 
v_collapsed_boxed_913_ = lean_unbox(v_collapsed_901_);
v_clsEnabled_boxed_914_ = lean_unbox(v_clsEnabled_904_);
v_res_915_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_cls_900_, v_collapsed_boxed_913_, v_tag_902_, v_opts_903_, v_clsEnabled_boxed_914_, v_oldTraces_905_, v_msg_906_, v_resStartStop_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_);
lean_dec(v___y_911_);
lean_dec_ref(v___y_910_);
lean_dec(v___y_909_);
lean_dec_ref(v___y_908_);
lean_dec_ref(v_opts_903_);
return v_res_915_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___closed__1(void){
_start:
{
lean_object* v___x_917_; lean_object* v___x_918_; 
v___x_917_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___closed__0));
v___x_918_ = l_Lean_stringToMessageData(v___x_917_);
return v___x_918_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7(lean_object* v_head_919_, lean_object* v_x_920_, lean_object* v___y_921_, lean_object* v___y_922_, lean_object* v___y_923_, lean_object* v___y_924_){
_start:
{
lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; 
v___x_926_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___closed__1, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___closed__1_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___closed__1);
v___x_927_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_927_, 0, v_head_919_);
v___x_928_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_928_, 0, v___x_926_);
lean_ctor_set(v___x_928_, 1, v___x_927_);
v___x_929_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_929_, 0, v___x_928_);
return v___x_929_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___boxed(lean_object* v_head_930_, lean_object* v_x_931_, lean_object* v___y_932_, lean_object* v___y_933_, lean_object* v___y_934_, lean_object* v___y_935_, lean_object* v___y_936_){
_start:
{
lean_object* v_res_937_; 
v_res_937_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7(v_head_930_, v_x_931_, v___y_932_, v___y_933_, v___y_934_, v___y_935_);
lean_dec(v___y_935_);
lean_dec_ref(v___y_934_);
lean_dec(v___y_933_);
lean_dec_ref(v___y_932_);
lean_dec_ref(v_x_931_);
return v_res_937_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__1(void){
_start:
{
lean_object* v___x_939_; lean_object* v___x_940_; 
v___x_939_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__0));
v___x_940_ = l_Lean_stringToMessageData(v___x_939_);
return v___x_940_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__8___boxed(lean_object* v_tail_949_, lean_object* v_cfg_950_, lean_object* v_trace_951_, lean_object* v_next_952_, lean_object* v_goals_953_, lean_object* v_n_954_, lean_object* v_acc_955_, lean_object* v_r_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_, lean_object* v___y_960_, lean_object* v___y_961_){
_start:
{
lean_object* v_res_962_; 
v_res_962_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__8(v_tail_949_, v_cfg_950_, v_trace_951_, v_next_952_, v_goals_953_, v_n_954_, v_acc_955_, v_r_956_, v___y_957_, v___y_958_, v___y_959_, v___y_960_);
lean_dec(v___y_960_);
lean_dec_ref(v___y_959_);
lean_dec(v___y_958_);
lean_dec_ref(v___y_957_);
return v_res_962_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(lean_object* v_cfg_963_, lean_object* v_trace_964_, lean_object* v_next_965_, lean_object* v_goals_966_, lean_object* v_n_967_, lean_object* v_curr_968_, lean_object* v_acc_969_, lean_object* v_a_970_, lean_object* v_a_971_, lean_object* v_a_972_, lean_object* v_a_973_){
_start:
{
lean_object* v___y_976_; uint8_t v___y_977_; lean_object* v___y_978_; lean_object* v___y_979_; lean_object* v___y_980_; uint8_t v___y_981_; lean_object* v___y_982_; lean_object* v_a_983_; lean_object* v___y_993_; uint8_t v___y_994_; lean_object* v___y_995_; lean_object* v___y_996_; lean_object* v___y_997_; uint8_t v___y_998_; lean_object* v___y_999_; lean_object* v_a_1000_; uint8_t v___y_1013_; lean_object* v___y_1014_; lean_object* v___y_1015_; lean_object* v___y_1016_; uint8_t v___y_1017_; lean_object* v___y_1018_; lean_object* v___y_1019_; uint8_t v___y_1061_; uint8_t v___y_1062_; lean_object* v___y_1063_; lean_object* v___y_1064_; lean_object* v___y_1065_; lean_object* v___y_1066_; lean_object* v___y_1067_; lean_object* v_a_1068_; uint8_t v___y_1078_; lean_object* v___y_1079_; uint8_t v___y_1080_; lean_object* v___y_1081_; lean_object* v___y_1082_; lean_object* v___y_1083_; lean_object* v___y_1084_; lean_object* v_a_1085_; uint8_t v___y_1088_; lean_object* v___y_1089_; uint8_t v___y_1090_; lean_object* v___y_1091_; lean_object* v___y_1092_; lean_object* v___y_1093_; lean_object* v___y_1094_; lean_object* v_a_1095_; uint8_t v___y_1098_; uint8_t v___y_1099_; lean_object* v___y_1100_; lean_object* v___y_1101_; lean_object* v___y_1102_; lean_object* v___y_1103_; lean_object* v___y_1104_; lean_object* v___y_1105_; uint8_t v___y_1109_; uint8_t v___y_1110_; lean_object* v___y_1111_; lean_object* v___y_1112_; lean_object* v___y_1113_; lean_object* v___y_1114_; lean_object* v___y_1115_; lean_object* v_a_1116_; uint8_t v___y_1129_; uint8_t v___y_1130_; lean_object* v___y_1131_; lean_object* v___y_1132_; lean_object* v___y_1133_; lean_object* v___y_1134_; lean_object* v___y_1135_; lean_object* v_a_1136_; uint8_t v___y_1139_; uint8_t v___y_1140_; lean_object* v___y_1141_; lean_object* v___y_1142_; lean_object* v___y_1143_; lean_object* v___y_1144_; lean_object* v___y_1145_; lean_object* v_a_1146_; uint8_t v___y_1149_; uint8_t v___y_1150_; lean_object* v___y_1151_; lean_object* v___y_1152_; lean_object* v___y_1153_; lean_object* v___y_1154_; lean_object* v___y_1155_; lean_object* v___y_1156_; lean_object* v_zero_1159_; uint8_t v_isZero_1160_; 
v_zero_1159_ = lean_unsigned_to_nat(0u);
v_isZero_1160_ = lean_nat_dec_eq(v_n_967_, v_zero_1159_);
if (v_isZero_1160_ == 1)
{
lean_object* v___x_1161_; lean_object* v___x_1162_; 
lean_dec(v_acc_969_);
lean_dec(v_curr_968_);
lean_dec(v_n_967_);
lean_dec(v_goals_966_);
lean_dec_ref(v_next_965_);
lean_dec(v_trace_964_);
lean_dec_ref(v_cfg_963_);
v___x_1161_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__1, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__1_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__1);
v___x_1162_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v___x_1161_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
return v___x_1162_;
}
else
{
lean_object* v_proc_1163_; lean_object* v_suspend_1164_; lean_object* v_discharge_1165_; lean_object* v___f_1166_; uint8_t v___y_1168_; uint8_t v___y_1169_; lean_object* v___y_1170_; lean_object* v___y_1171_; lean_object* v___y_1172_; lean_object* v___f_1208_; uint8_t v___y_1210_; lean_object* v___y_1211_; lean_object* v___y_1212_; lean_object* v___y_1213_; lean_object* v___y_1214_; uint8_t v___y_1215_; lean_object* v_a_1216_; uint8_t v___y_1229_; lean_object* v___y_1230_; lean_object* v___y_1231_; lean_object* v___y_1232_; uint8_t v___y_1233_; lean_object* v___y_1234_; lean_object* v_a_1235_; uint8_t v___y_1245_; lean_object* v___y_1246_; uint8_t v___y_1247_; lean_object* v___y_1248_; lean_object* v___y_1249_; lean_object* v___y_1250_; lean_object* v___y_1251_; lean_object* v___y_1252_; uint8_t v___y_1253_; lean_object* v___y_1254_; lean_object* v_a_1255_; uint8_t v___y_1265_; lean_object* v___y_1266_; uint8_t v___y_1267_; lean_object* v___y_1268_; lean_object* v___y_1269_; lean_object* v___y_1270_; lean_object* v___y_1271_; uint8_t v___y_1272_; lean_object* v___y_1273_; lean_object* v___y_1274_; lean_object* v_a_1275_; lean_object* v___f_1287_; uint8_t v___y_1289_; uint8_t v___y_1290_; lean_object* v___y_1291_; lean_object* v___y_1292_; lean_object* v___y_1293_; uint8_t v___y_1294_; lean_object* v___y_1295_; lean_object* v___y_1296_; lean_object* v___y_1297_; lean_object* v___y_1298_; lean_object* v_a_1299_; uint8_t v___y_1312_; uint8_t v___y_1313_; lean_object* v___y_1314_; lean_object* v___y_1315_; lean_object* v___y_1316_; uint8_t v___y_1317_; lean_object* v___y_1318_; lean_object* v___y_1319_; lean_object* v___y_1320_; lean_object* v___y_1321_; lean_object* v___y_1322_; lean_object* v___f_1343_; uint8_t v___y_1345_; uint8_t v___y_1346_; uint8_t v___y_1347_; lean_object* v___y_1348_; lean_object* v___y_1349_; lean_object* v___y_1350_; lean_object* v___y_1351_; lean_object* v___y_1352_; lean_object* v___y_1353_; lean_object* v___y_1354_; lean_object* v_a_1355_; uint8_t v___y_1368_; lean_object* v___y_1369_; uint8_t v___y_1370_; uint8_t v___y_1371_; lean_object* v___y_1372_; lean_object* v___y_1373_; lean_object* v___y_1374_; lean_object* v___y_1375_; lean_object* v___y_1376_; lean_object* v___y_1377_; lean_object* v___y_1378_; uint8_t v___y_1400_; lean_object* v___y_1401_; uint8_t v___y_1402_; lean_object* v___y_1403_; lean_object* v___y_1404_; uint8_t v___y_1405_; lean_object* v___y_1406_; lean_object* v___y_1407_; lean_object* v___y_1408_; lean_object* v___y_1409_; lean_object* v_a_1410_; lean_object* v___y_1420_; uint8_t v___y_1421_; lean_object* v___y_1422_; uint8_t v___y_1423_; lean_object* v___y_1424_; lean_object* v___y_1425_; lean_object* v___y_1426_; uint8_t v___y_1427_; lean_object* v___y_1428_; lean_object* v___y_1429_; lean_object* v___y_1430_; uint8_t v___y_1452_; lean_object* v___y_1453_; uint8_t v___y_1454_; lean_object* v___y_1455_; lean_object* v___y_1456_; lean_object* v___y_1457_; lean_object* v___y_1458_; lean_object* v___y_1459_; lean_object* v___y_1460_; uint8_t v___y_1461_; lean_object* v_a_1462_; uint8_t v___y_1472_; lean_object* v___y_1473_; uint8_t v___y_1474_; lean_object* v___y_1475_; lean_object* v___y_1476_; lean_object* v___y_1477_; lean_object* v___y_1478_; lean_object* v___y_1479_; lean_object* v___y_1480_; uint8_t v___y_1481_; lean_object* v___y_1482_; uint8_t v___y_1504_; uint8_t v___y_1505_; lean_object* v___y_1506_; lean_object* v___y_1507_; lean_object* v___y_1508_; lean_object* v___y_1509_; lean_object* v_a_1510_; uint8_t v___y_1520_; uint8_t v___y_1521_; lean_object* v___y_1522_; lean_object* v___y_1523_; lean_object* v___y_1524_; lean_object* v___y_1525_; lean_object* v_a_1526_; uint8_t v___y_1539_; lean_object* v___y_1540_; lean_object* v___y_1541_; lean_object* v___y_1542_; lean_object* v___y_1543_; uint8_t v___y_1544_; lean_object* v_a_1545_; uint8_t v___y_1558_; lean_object* v___y_1559_; lean_object* v___y_1560_; lean_object* v___y_1561_; uint8_t v___y_1562_; lean_object* v___y_1563_; lean_object* v_a_1564_; lean_object* v_one_1573_; lean_object* v_n_1574_; uint8_t v___y_1576_; uint8_t v___y_1577_; lean_object* v___y_1578_; lean_object* v___y_1579_; lean_object* v___y_1580_; lean_object* v___y_1581_; lean_object* v___y_1582_; uint8_t v___y_1583_; lean_object* v___y_1584_; uint8_t v___y_1606_; uint8_t v___y_1607_; lean_object* v___y_1608_; lean_object* v___y_1609_; lean_object* v___y_1610_; lean_object* v___y_1611_; lean_object* v___y_1612_; uint8_t v___y_1613_; lean_object* v___y_1614_; uint8_t v___y_1636_; uint8_t v___y_1637_; lean_object* v___y_1638_; lean_object* v___y_1639_; lean_object* v___y_1640_; lean_object* v___y_1641_; lean_object* v___y_1642_; lean_object* v___y_1643_; lean_object* v___y_1644_; lean_object* v___y_1645_; lean_object* v___y_1646_; lean_object* v___y_1647_; lean_object* v_a_1727_; lean_object* v___y_1976_; lean_object* v___x_1986_; 
v_proc_1163_ = lean_ctor_get(v_cfg_963_, 1);
v_suspend_1164_ = lean_ctor_get(v_cfg_963_, 2);
v_discharge_1165_ = lean_ctor_get(v_cfg_963_, 3);
v___f_1166_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__2));
v___f_1208_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__3));
v___f_1287_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__4));
v___f_1343_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__5));
v_one_1573_ = lean_unsigned_to_nat(1u);
v_n_1574_ = lean_nat_sub(v_n_967_, v_one_1573_);
lean_dec(v_n_967_);
lean_inc_ref(v_proc_1163_);
lean_inc(v_a_973_);
lean_inc_ref(v_a_972_);
lean_inc(v_a_971_);
lean_inc_ref(v_a_970_);
lean_inc(v_curr_968_);
lean_inc(v_goals_966_);
v___x_1986_ = lean_apply_7(v_proc_1163_, v_goals_966_, v_curr_968_, v_a_970_, v_a_971_, v_a_972_, v_a_973_, lean_box(0));
if (lean_ptr_tag(v___x_1986_) == 0)
{
lean_object* v_a_1987_; 
v_a_1987_ = lean_ctor_get(v___x_1986_, 0);
lean_inc(v_a_1987_);
lean_dec_ref_known(v___x_1986_, 1);
v_a_1727_ = v_a_1987_;
goto v___jp_1726_;
}
else
{
lean_object* v_a_1988_; lean_object* v___x_1990_; uint8_t v_isShared_1991_; uint8_t v_isSharedCheck_2053_; 
v_a_1988_ = lean_ctor_get(v___x_1986_, 0);
v_isSharedCheck_2053_ = !lean_is_exclusive(v___x_1986_);
if (v_isSharedCheck_2053_ == 0)
{
v___x_1990_ = v___x_1986_;
v_isShared_1991_ = v_isSharedCheck_2053_;
goto v_resetjp_1989_;
}
else
{
lean_inc(v_a_1988_);
lean_dec(v___x_1986_);
v___x_1990_ = lean_box(0);
v_isShared_1991_ = v_isSharedCheck_2053_;
goto v_resetjp_1989_;
}
v_resetjp_1989_:
{
uint8_t v___x_1992_; 
v___x_1992_ = l_Lean_Exception_isInterrupt(v_a_1988_);
if (v___x_1992_ == 0)
{
uint8_t v___x_1993_; 
lean_inc(v_a_1988_);
v___x_1993_ = l_Lean_Exception_isRuntime(v_a_1988_);
if (v___x_1993_ == 0)
{
lean_object* v_toCold_1994_; lean_object* v_options_1995_; uint8_t v_hasTrace_1996_; 
v_toCold_1994_ = lean_ctor_get(v_a_972_, 0);
v_options_1995_ = lean_ctor_get(v_toCold_1994_, 2);
v_hasTrace_1996_ = lean_ctor_get_uint8(v_options_1995_, sizeof(void*)*1);
if (v_hasTrace_1996_ == 0)
{
lean_object* v___x_1998_; 
lean_dec(v_n_1574_);
lean_dec(v_acc_969_);
lean_dec(v_curr_968_);
lean_dec(v_goals_966_);
lean_dec_ref(v_next_965_);
lean_dec(v_trace_964_);
lean_dec_ref(v_cfg_963_);
if (v_isShared_1991_ == 0)
{
v___x_1998_ = v___x_1990_;
goto v_reusejp_1997_;
}
else
{
lean_object* v_reuseFailAlloc_1999_; 
v_reuseFailAlloc_1999_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1999_, 0, v_a_1988_);
v___x_1998_ = v_reuseFailAlloc_1999_;
goto v_reusejp_1997_;
}
v_reusejp_1997_:
{
return v___x_1998_;
}
}
else
{
lean_object* v_inheritedTraceOptions_2000_; lean_object* v___f_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; uint8_t v___x_2005_; 
v_inheritedTraceOptions_2000_ = lean_ctor_get(v_toCold_1994_, 11);
lean_inc(v_a_1988_);
v___f_2001_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___boxed), 7, 1);
lean_closure_set(v___f_2001_, 0, v_a_1988_);
v___x_2002_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__8));
v___x_2003_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_964_);
v___x_2004_ = l_Lean_Name_append(v___x_2003_, v_trace_964_);
v___x_2005_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2000_, v_options_1995_, v___x_2004_);
lean_dec(v___x_2004_);
if (v___x_2005_ == 0)
{
lean_object* v___x_2042_; uint8_t v___x_2043_; 
v___x_2042_ = l_Lean_trace_profiler;
v___x_2043_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_1995_, v___x_2042_);
if (v___x_2043_ == 0)
{
lean_object* v___x_2045_; 
lean_dec_ref(v___f_2001_);
lean_dec(v_n_1574_);
lean_dec(v_acc_969_);
lean_dec(v_curr_968_);
lean_dec(v_goals_966_);
lean_dec_ref(v_next_965_);
lean_dec(v_trace_964_);
lean_dec_ref(v_cfg_963_);
if (v_isShared_1991_ == 0)
{
v___x_2045_ = v___x_1990_;
goto v_reusejp_2044_;
}
else
{
lean_object* v_reuseFailAlloc_2046_; 
v_reuseFailAlloc_2046_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2046_, 0, v_a_1988_);
v___x_2045_ = v_reuseFailAlloc_2046_;
goto v_reusejp_2044_;
}
v_reusejp_2044_:
{
return v___x_2045_;
}
}
else
{
lean_del_object(v___x_1990_);
goto v___jp_2006_;
}
}
else
{
lean_del_object(v___x_1990_);
goto v___jp_2006_;
}
v___jp_2006_:
{
lean_object* v___x_2007_; lean_object* v_a_2008_; lean_object* v___x_2010_; uint8_t v_isShared_2011_; uint8_t v_isSharedCheck_2041_; 
v___x_2007_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_973_);
v_a_2008_ = lean_ctor_get(v___x_2007_, 0);
v_isSharedCheck_2041_ = !lean_is_exclusive(v___x_2007_);
if (v_isSharedCheck_2041_ == 0)
{
v___x_2010_ = v___x_2007_;
v_isShared_2011_ = v_isSharedCheck_2041_;
goto v_resetjp_2009_;
}
else
{
lean_inc(v_a_2008_);
lean_dec(v___x_2007_);
v___x_2010_ = lean_box(0);
v_isShared_2011_ = v_isSharedCheck_2041_;
goto v_resetjp_2009_;
}
v_resetjp_2009_:
{
lean_object* v___x_2012_; uint8_t v___x_2013_; 
v___x_2012_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2013_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_1995_, v___x_2012_);
if (v___x_2013_ == 0)
{
lean_object* v___x_2014_; lean_object* v___x_2016_; 
v___x_2014_ = lean_io_mono_nanos_now();
if (v_isShared_2011_ == 0)
{
lean_ctor_set(v___x_2010_, 0, v_a_1988_);
v___x_2016_ = v___x_2010_;
goto v_reusejp_2015_;
}
else
{
lean_object* v_reuseFailAlloc_2028_; 
v_reuseFailAlloc_2028_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2028_, 0, v_a_1988_);
v___x_2016_ = v_reuseFailAlloc_2028_;
goto v_reusejp_2015_;
}
v_reusejp_2015_:
{
lean_object* v___x_2017_; double v___x_2018_; double v___x_2019_; double v___x_2020_; double v___x_2021_; double v___x_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; lean_object* v___x_2027_; 
v___x_2017_ = lean_io_mono_nanos_now();
v___x_2018_ = lean_float_of_nat(v___x_2014_);
lean_dec(v___x_2014_);
v___x_2019_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2020_ = lean_float_div(v___x_2018_, v___x_2019_);
v___x_2021_ = lean_float_of_nat(v___x_2017_);
lean_dec(v___x_2017_);
v___x_2022_ = lean_float_div(v___x_2021_, v___x_2019_);
v___x_2023_ = lean_box_float(v___x_2020_);
v___x_2024_ = lean_box_float(v___x_2022_);
v___x_2025_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2025_, 0, v___x_2023_);
lean_ctor_set(v___x_2025_, 1, v___x_2024_);
v___x_2026_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2026_, 0, v___x_2016_);
lean_ctor_set(v___x_2026_, 1, v___x_2025_);
lean_inc(v_trace_964_);
v___x_2027_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7(v_trace_964_, v_hasTrace_1996_, v___x_2002_, v_options_1995_, v___x_2005_, v_a_2008_, v___f_2001_, v___x_2026_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
v___y_1976_ = v___x_2027_;
goto v___jp_1975_;
}
}
else
{
lean_object* v___x_2029_; lean_object* v___x_2031_; 
v___x_2029_ = lean_io_get_num_heartbeats();
if (v_isShared_2011_ == 0)
{
lean_ctor_set(v___x_2010_, 0, v_a_1988_);
v___x_2031_ = v___x_2010_;
goto v_reusejp_2030_;
}
else
{
lean_object* v_reuseFailAlloc_2040_; 
v_reuseFailAlloc_2040_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2040_, 0, v_a_1988_);
v___x_2031_ = v_reuseFailAlloc_2040_;
goto v_reusejp_2030_;
}
v_reusejp_2030_:
{
lean_object* v___x_2032_; double v___x_2033_; double v___x_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; 
v___x_2032_ = lean_io_get_num_heartbeats();
v___x_2033_ = lean_float_of_nat(v___x_2029_);
lean_dec(v___x_2029_);
v___x_2034_ = lean_float_of_nat(v___x_2032_);
lean_dec(v___x_2032_);
v___x_2035_ = lean_box_float(v___x_2033_);
v___x_2036_ = lean_box_float(v___x_2034_);
v___x_2037_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2037_, 0, v___x_2035_);
lean_ctor_set(v___x_2037_, 1, v___x_2036_);
v___x_2038_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2038_, 0, v___x_2031_);
lean_ctor_set(v___x_2038_, 1, v___x_2037_);
lean_inc(v_trace_964_);
v___x_2039_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7(v_trace_964_, v_hasTrace_1996_, v___x_2002_, v_options_1995_, v___x_2005_, v_a_2008_, v___f_2001_, v___x_2038_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
v___y_1976_ = v___x_2039_;
goto v___jp_1975_;
}
}
}
}
}
}
else
{
lean_object* v___x_2048_; 
lean_dec(v_n_1574_);
lean_dec(v_acc_969_);
lean_dec(v_curr_968_);
lean_dec(v_goals_966_);
lean_dec_ref(v_next_965_);
lean_dec(v_trace_964_);
lean_dec_ref(v_cfg_963_);
if (v_isShared_1991_ == 0)
{
v___x_2048_ = v___x_1990_;
goto v_reusejp_2047_;
}
else
{
lean_object* v_reuseFailAlloc_2049_; 
v_reuseFailAlloc_2049_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2049_, 0, v_a_1988_);
v___x_2048_ = v_reuseFailAlloc_2049_;
goto v_reusejp_2047_;
}
v_reusejp_2047_:
{
return v___x_2048_;
}
}
}
else
{
lean_object* v___x_2051_; 
lean_dec(v_n_1574_);
lean_dec(v_acc_969_);
lean_dec(v_curr_968_);
lean_dec(v_goals_966_);
lean_dec_ref(v_next_965_);
lean_dec(v_trace_964_);
lean_dec_ref(v_cfg_963_);
if (v_isShared_1991_ == 0)
{
v___x_2051_ = v___x_1990_;
goto v_reusejp_2050_;
}
else
{
lean_object* v_reuseFailAlloc_2052_; 
v_reuseFailAlloc_2052_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2052_, 0, v_a_1988_);
v___x_2051_ = v_reuseFailAlloc_2052_;
goto v_reusejp_2050_;
}
v_reusejp_2050_:
{
return v___x_2051_;
}
}
}
}
v___jp_1167_:
{
lean_object* v___x_1173_; lean_object* v_a_1174_; lean_object* v___x_1176_; uint8_t v_isShared_1177_; uint8_t v_isSharedCheck_1207_; 
v___x_1173_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_973_);
v_a_1174_ = lean_ctor_get(v___x_1173_, 0);
v_isSharedCheck_1207_ = !lean_is_exclusive(v___x_1173_);
if (v_isSharedCheck_1207_ == 0)
{
v___x_1176_ = v___x_1173_;
v_isShared_1177_ = v_isSharedCheck_1207_;
goto v_resetjp_1175_;
}
else
{
lean_inc(v_a_1174_);
lean_dec(v___x_1173_);
v___x_1176_ = lean_box(0);
v_isShared_1177_ = v_isSharedCheck_1207_;
goto v_resetjp_1175_;
}
v_resetjp_1175_:
{
lean_object* v___x_1178_; uint8_t v___x_1179_; 
v___x_1178_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1179_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v___y_1172_, v___x_1178_);
if (v___x_1179_ == 0)
{
lean_object* v___x_1180_; lean_object* v___x_1182_; 
v___x_1180_ = lean_io_mono_nanos_now();
if (v_isShared_1177_ == 0)
{
lean_ctor_set_tag(v___x_1176_, 1);
lean_ctor_set(v___x_1176_, 0, v___y_1171_);
v___x_1182_ = v___x_1176_;
goto v_reusejp_1181_;
}
else
{
lean_object* v_reuseFailAlloc_1194_; 
v_reuseFailAlloc_1194_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1194_, 0, v___y_1171_);
v___x_1182_ = v_reuseFailAlloc_1194_;
goto v_reusejp_1181_;
}
v_reusejp_1181_:
{
lean_object* v___x_1183_; double v___x_1184_; double v___x_1185_; double v___x_1186_; double v___x_1187_; double v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; lean_object* v___x_1192_; lean_object* v___x_1193_; 
v___x_1183_ = lean_io_mono_nanos_now();
v___x_1184_ = lean_float_of_nat(v___x_1180_);
lean_dec(v___x_1180_);
v___x_1185_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1186_ = lean_float_div(v___x_1184_, v___x_1185_);
v___x_1187_ = lean_float_of_nat(v___x_1183_);
lean_dec(v___x_1183_);
v___x_1188_ = lean_float_div(v___x_1187_, v___x_1185_);
v___x_1189_ = lean_box_float(v___x_1186_);
v___x_1190_ = lean_box_float(v___x_1188_);
v___x_1191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1191_, 0, v___x_1189_);
lean_ctor_set(v___x_1191_, 1, v___x_1190_);
v___x_1192_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1192_, 0, v___x_1182_);
lean_ctor_set(v___x_1192_, 1, v___x_1191_);
lean_inc_ref(v___y_1170_);
v___x_1193_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_964_, v___y_1169_, v___y_1170_, v___y_1172_, v___y_1168_, v_a_1174_, v___f_1166_, v___x_1192_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
return v___x_1193_;
}
}
else
{
lean_object* v___x_1195_; lean_object* v___x_1197_; 
v___x_1195_ = lean_io_get_num_heartbeats();
if (v_isShared_1177_ == 0)
{
lean_ctor_set_tag(v___x_1176_, 1);
lean_ctor_set(v___x_1176_, 0, v___y_1171_);
v___x_1197_ = v___x_1176_;
goto v_reusejp_1196_;
}
else
{
lean_object* v_reuseFailAlloc_1206_; 
v_reuseFailAlloc_1206_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1206_, 0, v___y_1171_);
v___x_1197_ = v_reuseFailAlloc_1206_;
goto v_reusejp_1196_;
}
v_reusejp_1196_:
{
lean_object* v___x_1198_; double v___x_1199_; double v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; 
v___x_1198_ = lean_io_get_num_heartbeats();
v___x_1199_ = lean_float_of_nat(v___x_1195_);
lean_dec(v___x_1195_);
v___x_1200_ = lean_float_of_nat(v___x_1198_);
lean_dec(v___x_1198_);
v___x_1201_ = lean_box_float(v___x_1199_);
v___x_1202_ = lean_box_float(v___x_1200_);
v___x_1203_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1203_, 0, v___x_1201_);
lean_ctor_set(v___x_1203_, 1, v___x_1202_);
v___x_1204_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1204_, 0, v___x_1197_);
lean_ctor_set(v___x_1204_, 1, v___x_1203_);
lean_inc_ref(v___y_1170_);
v___x_1205_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_964_, v___y_1169_, v___y_1170_, v___y_1172_, v___y_1168_, v_a_1174_, v___f_1166_, v___x_1204_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
return v___x_1205_;
}
}
}
}
v___jp_1209_:
{
lean_object* v___x_1217_; double v___x_1218_; double v___x_1219_; double v___x_1220_; double v___x_1221_; double v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; 
v___x_1217_ = lean_io_mono_nanos_now();
v___x_1218_ = lean_float_of_nat(v___y_1213_);
lean_dec(v___y_1213_);
v___x_1219_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1220_ = lean_float_div(v___x_1218_, v___x_1219_);
v___x_1221_ = lean_float_of_nat(v___x_1217_);
lean_dec(v___x_1217_);
v___x_1222_ = lean_float_div(v___x_1221_, v___x_1219_);
v___x_1223_ = lean_box_float(v___x_1220_);
v___x_1224_ = lean_box_float(v___x_1222_);
v___x_1225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1225_, 0, v___x_1223_);
lean_ctor_set(v___x_1225_, 1, v___x_1224_);
v___x_1226_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1226_, 0, v_a_1216_);
lean_ctor_set(v___x_1226_, 1, v___x_1225_);
lean_inc_ref(v___y_1212_);
v___x_1227_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_964_, v___y_1210_, v___y_1212_, v___y_1211_, v___y_1215_, v___y_1214_, v___f_1208_, v___x_1226_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
return v___x_1227_;
}
v___jp_1228_:
{
lean_object* v___x_1236_; double v___x_1237_; double v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; 
v___x_1236_ = lean_io_get_num_heartbeats();
v___x_1237_ = lean_float_of_nat(v___y_1234_);
lean_dec(v___y_1234_);
v___x_1238_ = lean_float_of_nat(v___x_1236_);
lean_dec(v___x_1236_);
v___x_1239_ = lean_box_float(v___x_1237_);
v___x_1240_ = lean_box_float(v___x_1238_);
v___x_1241_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1241_, 0, v___x_1239_);
lean_ctor_set(v___x_1241_, 1, v___x_1240_);
v___x_1242_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1242_, 0, v_a_1235_);
lean_ctor_set(v___x_1242_, 1, v___x_1241_);
lean_inc_ref(v___y_1231_);
v___x_1243_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_964_, v___y_1229_, v___y_1231_, v___y_1230_, v___y_1233_, v___y_1232_, v___f_1208_, v___x_1242_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
return v___x_1243_;
}
v___jp_1244_:
{
lean_object* v___x_1256_; double v___x_1257_; double v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; 
v___x_1256_ = lean_io_get_num_heartbeats();
v___x_1257_ = lean_float_of_nat(v___y_1252_);
lean_dec(v___y_1252_);
v___x_1258_ = lean_float_of_nat(v___x_1256_);
lean_dec(v___x_1256_);
v___x_1259_ = lean_box_float(v___x_1257_);
v___x_1260_ = lean_box_float(v___x_1258_);
v___x_1261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1261_, 0, v___x_1259_);
lean_ctor_set(v___x_1261_, 1, v___x_1260_);
v___x_1262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1262_, 0, v_a_1255_);
lean_ctor_set(v___x_1262_, 1, v___x_1261_);
lean_inc_ref(v___y_1249_);
lean_inc(v_trace_964_);
v___x_1263_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_964_, v___y_1245_, v___y_1249_, v___y_1248_, v___y_1253_, v___y_1250_, v___f_1208_, v___x_1262_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
v___y_1098_ = v___y_1245_;
v___y_1099_ = v___y_1247_;
v___y_1100_ = v___y_1246_;
v___y_1101_ = v___y_1248_;
v___y_1102_ = v___y_1249_;
v___y_1103_ = v___y_1251_;
v___y_1104_ = v___y_1254_;
v___y_1105_ = v___x_1263_;
goto v___jp_1097_;
}
v___jp_1264_:
{
lean_object* v___x_1276_; double v___x_1277_; double v___x_1278_; double v___x_1279_; double v___x_1280_; double v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; 
v___x_1276_ = lean_io_mono_nanos_now();
v___x_1277_ = lean_float_of_nat(v___y_1273_);
lean_dec(v___y_1273_);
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
lean_inc_ref(v___y_1269_);
lean_inc(v_trace_964_);
v___x_1286_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_964_, v___y_1265_, v___y_1269_, v___y_1268_, v___y_1272_, v___y_1266_, v___f_1208_, v___x_1285_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
v___y_1149_ = v___y_1265_;
v___y_1150_ = v___y_1267_;
v___y_1151_ = v___y_1268_;
v___y_1152_ = v___y_1269_;
v___y_1153_ = v___y_1270_;
v___y_1154_ = v___y_1271_;
v___y_1155_ = v___y_1274_;
v___y_1156_ = v___x_1286_;
goto v___jp_1148_;
}
v___jp_1288_:
{
lean_object* v___x_1300_; double v___x_1301_; double v___x_1302_; double v___x_1303_; double v___x_1304_; double v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; 
v___x_1300_ = lean_io_mono_nanos_now();
v___x_1301_ = lean_float_of_nat(v___y_1297_);
lean_dec(v___y_1297_);
v___x_1302_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1303_ = lean_float_div(v___x_1301_, v___x_1302_);
v___x_1304_ = lean_float_of_nat(v___x_1300_);
lean_dec(v___x_1300_);
v___x_1305_ = lean_float_div(v___x_1304_, v___x_1302_);
v___x_1306_ = lean_box_float(v___x_1303_);
v___x_1307_ = lean_box_float(v___x_1305_);
v___x_1308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1308_, 0, v___x_1306_);
lean_ctor_set(v___x_1308_, 1, v___x_1307_);
v___x_1309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1309_, 0, v_a_1299_);
lean_ctor_set(v___x_1309_, 1, v___x_1308_);
lean_inc_ref(v___y_1292_);
lean_inc(v_trace_964_);
v___x_1310_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_964_, v___y_1289_, v___y_1292_, v___y_1291_, v___y_1294_, v___y_1295_, v___f_1287_, v___x_1309_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
v___y_1149_ = v___y_1289_;
v___y_1150_ = v___y_1290_;
v___y_1151_ = v___y_1291_;
v___y_1152_ = v___y_1292_;
v___y_1153_ = v___y_1293_;
v___y_1154_ = v___y_1296_;
v___y_1155_ = v___y_1298_;
v___y_1156_ = v___x_1310_;
goto v___jp_1148_;
}
v___jp_1311_:
{
lean_object* v___x_1323_; lean_object* v_a_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; 
v___x_1323_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_973_);
v_a_1324_ = lean_ctor_get(v___x_1323_, 0);
lean_inc(v_a_1324_);
lean_dec_ref(v___x_1323_);
v___x_1325_ = lean_io_mono_nanos_now();
lean_inc(v_trace_964_);
v___x_1326_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_963_, v_trace_964_, v_next_965_, v_goals_966_, v___y_1321_, v___y_1320_, v___y_1316_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
if (lean_ptr_tag(v___x_1326_) == 0)
{
lean_object* v_a_1327_; lean_object* v___x_1329_; uint8_t v_isShared_1330_; uint8_t v_isSharedCheck_1334_; 
v_a_1327_ = lean_ctor_get(v___x_1326_, 0);
v_isSharedCheck_1334_ = !lean_is_exclusive(v___x_1326_);
if (v_isSharedCheck_1334_ == 0)
{
v___x_1329_ = v___x_1326_;
v_isShared_1330_ = v_isSharedCheck_1334_;
goto v_resetjp_1328_;
}
else
{
lean_inc(v_a_1327_);
lean_dec(v___x_1326_);
v___x_1329_ = lean_box(0);
v_isShared_1330_ = v_isSharedCheck_1334_;
goto v_resetjp_1328_;
}
v_resetjp_1328_:
{
lean_object* v___x_1332_; 
if (v_isShared_1330_ == 0)
{
lean_ctor_set_tag(v___x_1329_, 1);
v___x_1332_ = v___x_1329_;
goto v_reusejp_1331_;
}
else
{
lean_object* v_reuseFailAlloc_1333_; 
v_reuseFailAlloc_1333_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1333_, 0, v_a_1327_);
v___x_1332_ = v_reuseFailAlloc_1333_;
goto v_reusejp_1331_;
}
v_reusejp_1331_:
{
v___y_1289_ = v___y_1312_;
v___y_1290_ = v___y_1313_;
v___y_1291_ = v___y_1315_;
v___y_1292_ = v___y_1314_;
v___y_1293_ = v___y_1318_;
v___y_1294_ = v___y_1317_;
v___y_1295_ = v_a_1324_;
v___y_1296_ = v___y_1319_;
v___y_1297_ = v___x_1325_;
v___y_1298_ = v___y_1322_;
v_a_1299_ = v___x_1332_;
goto v___jp_1288_;
}
}
}
else
{
lean_object* v_a_1335_; lean_object* v___x_1337_; uint8_t v_isShared_1338_; uint8_t v_isSharedCheck_1342_; 
v_a_1335_ = lean_ctor_get(v___x_1326_, 0);
v_isSharedCheck_1342_ = !lean_is_exclusive(v___x_1326_);
if (v_isSharedCheck_1342_ == 0)
{
v___x_1337_ = v___x_1326_;
v_isShared_1338_ = v_isSharedCheck_1342_;
goto v_resetjp_1336_;
}
else
{
lean_inc(v_a_1335_);
lean_dec(v___x_1326_);
v___x_1337_ = lean_box(0);
v_isShared_1338_ = v_isSharedCheck_1342_;
goto v_resetjp_1336_;
}
v_resetjp_1336_:
{
lean_object* v___x_1340_; 
if (v_isShared_1338_ == 0)
{
lean_ctor_set_tag(v___x_1337_, 0);
v___x_1340_ = v___x_1337_;
goto v_reusejp_1339_;
}
else
{
lean_object* v_reuseFailAlloc_1341_; 
v_reuseFailAlloc_1341_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1341_, 0, v_a_1335_);
v___x_1340_ = v_reuseFailAlloc_1341_;
goto v_reusejp_1339_;
}
v_reusejp_1339_:
{
v___y_1289_ = v___y_1312_;
v___y_1290_ = v___y_1313_;
v___y_1291_ = v___y_1315_;
v___y_1292_ = v___y_1314_;
v___y_1293_ = v___y_1318_;
v___y_1294_ = v___y_1317_;
v___y_1295_ = v_a_1324_;
v___y_1296_ = v___y_1319_;
v___y_1297_ = v___x_1325_;
v___y_1298_ = v___y_1322_;
v_a_1299_ = v___x_1340_;
goto v___jp_1288_;
}
}
}
}
v___jp_1344_:
{
lean_object* v___x_1356_; double v___x_1357_; double v___x_1358_; double v___x_1359_; double v___x_1360_; double v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; 
v___x_1356_ = lean_io_mono_nanos_now();
v___x_1357_ = lean_float_of_nat(v___y_1351_);
lean_dec(v___y_1351_);
v___x_1358_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1359_ = lean_float_div(v___x_1357_, v___x_1358_);
v___x_1360_ = lean_float_of_nat(v___x_1356_);
lean_dec(v___x_1356_);
v___x_1361_ = lean_float_div(v___x_1360_, v___x_1358_);
v___x_1362_ = lean_box_float(v___x_1359_);
v___x_1363_ = lean_box_float(v___x_1361_);
v___x_1364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1364_, 0, v___x_1362_);
lean_ctor_set(v___x_1364_, 1, v___x_1363_);
v___x_1365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1365_, 0, v_a_1355_);
lean_ctor_set(v___x_1365_, 1, v___x_1364_);
lean_inc_ref(v___y_1350_);
lean_inc(v_trace_964_);
v___x_1366_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_964_, v___y_1345_, v___y_1350_, v___y_1349_, v___y_1347_, v___y_1348_, v___f_1343_, v___x_1365_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
v___y_1149_ = v___y_1345_;
v___y_1150_ = v___y_1346_;
v___y_1151_ = v___y_1349_;
v___y_1152_ = v___y_1350_;
v___y_1153_ = v___y_1352_;
v___y_1154_ = v___y_1353_;
v___y_1155_ = v___y_1354_;
v___y_1156_ = v___x_1366_;
goto v___jp_1148_;
}
v___jp_1367_:
{
lean_object* v___x_1379_; lean_object* v_a_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; 
v___x_1379_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_973_);
v_a_1380_ = lean_ctor_get(v___x_1379_, 0);
lean_inc(v_a_1380_);
lean_dec_ref(v___x_1379_);
v___x_1381_ = lean_io_mono_nanos_now();
lean_inc(v_trace_964_);
v___x_1382_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_963_, v_trace_964_, v_next_965_, v_goals_966_, v___y_1374_, v___y_1377_, v___y_1369_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
if (lean_ptr_tag(v___x_1382_) == 0)
{
lean_object* v_a_1383_; lean_object* v___x_1385_; uint8_t v_isShared_1386_; uint8_t v_isSharedCheck_1390_; 
v_a_1383_ = lean_ctor_get(v___x_1382_, 0);
v_isSharedCheck_1390_ = !lean_is_exclusive(v___x_1382_);
if (v_isSharedCheck_1390_ == 0)
{
v___x_1385_ = v___x_1382_;
v_isShared_1386_ = v_isSharedCheck_1390_;
goto v_resetjp_1384_;
}
else
{
lean_inc(v_a_1383_);
lean_dec(v___x_1382_);
v___x_1385_ = lean_box(0);
v_isShared_1386_ = v_isSharedCheck_1390_;
goto v_resetjp_1384_;
}
v_resetjp_1384_:
{
lean_object* v___x_1388_; 
if (v_isShared_1386_ == 0)
{
lean_ctor_set_tag(v___x_1385_, 1);
v___x_1388_ = v___x_1385_;
goto v_reusejp_1387_;
}
else
{
lean_object* v_reuseFailAlloc_1389_; 
v_reuseFailAlloc_1389_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1389_, 0, v_a_1383_);
v___x_1388_ = v_reuseFailAlloc_1389_;
goto v_reusejp_1387_;
}
v_reusejp_1387_:
{
v___y_1345_ = v___y_1368_;
v___y_1346_ = v___y_1371_;
v___y_1347_ = v___y_1370_;
v___y_1348_ = v_a_1380_;
v___y_1349_ = v___y_1373_;
v___y_1350_ = v___y_1372_;
v___y_1351_ = v___x_1381_;
v___y_1352_ = v___y_1375_;
v___y_1353_ = v___y_1376_;
v___y_1354_ = v___y_1378_;
v_a_1355_ = v___x_1388_;
goto v___jp_1344_;
}
}
}
else
{
lean_object* v_a_1391_; lean_object* v___x_1393_; uint8_t v_isShared_1394_; uint8_t v_isSharedCheck_1398_; 
v_a_1391_ = lean_ctor_get(v___x_1382_, 0);
v_isSharedCheck_1398_ = !lean_is_exclusive(v___x_1382_);
if (v_isSharedCheck_1398_ == 0)
{
v___x_1393_ = v___x_1382_;
v_isShared_1394_ = v_isSharedCheck_1398_;
goto v_resetjp_1392_;
}
else
{
lean_inc(v_a_1391_);
lean_dec(v___x_1382_);
v___x_1393_ = lean_box(0);
v_isShared_1394_ = v_isSharedCheck_1398_;
goto v_resetjp_1392_;
}
v_resetjp_1392_:
{
lean_object* v___x_1396_; 
if (v_isShared_1394_ == 0)
{
lean_ctor_set_tag(v___x_1393_, 0);
v___x_1396_ = v___x_1393_;
goto v_reusejp_1395_;
}
else
{
lean_object* v_reuseFailAlloc_1397_; 
v_reuseFailAlloc_1397_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1397_, 0, v_a_1391_);
v___x_1396_ = v_reuseFailAlloc_1397_;
goto v_reusejp_1395_;
}
v_reusejp_1395_:
{
v___y_1345_ = v___y_1368_;
v___y_1346_ = v___y_1371_;
v___y_1347_ = v___y_1370_;
v___y_1348_ = v_a_1380_;
v___y_1349_ = v___y_1373_;
v___y_1350_ = v___y_1372_;
v___y_1351_ = v___x_1381_;
v___y_1352_ = v___y_1375_;
v___y_1353_ = v___y_1376_;
v___y_1354_ = v___y_1378_;
v_a_1355_ = v___x_1396_;
goto v___jp_1344_;
}
}
}
}
v___jp_1399_:
{
lean_object* v___x_1411_; double v___x_1412_; double v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; 
v___x_1411_ = lean_io_get_num_heartbeats();
v___x_1412_ = lean_float_of_nat(v___y_1403_);
lean_dec(v___y_1403_);
v___x_1413_ = lean_float_of_nat(v___x_1411_);
lean_dec(v___x_1411_);
v___x_1414_ = lean_box_float(v___x_1412_);
v___x_1415_ = lean_box_float(v___x_1413_);
v___x_1416_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1416_, 0, v___x_1414_);
lean_ctor_set(v___x_1416_, 1, v___x_1415_);
v___x_1417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1417_, 0, v_a_1410_);
lean_ctor_set(v___x_1417_, 1, v___x_1416_);
lean_inc_ref(v___y_1407_);
lean_inc(v_trace_964_);
v___x_1418_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_964_, v___y_1400_, v___y_1407_, v___y_1406_, v___y_1405_, v___y_1404_, v___f_1287_, v___x_1417_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
v___y_1098_ = v___y_1400_;
v___y_1099_ = v___y_1402_;
v___y_1100_ = v___y_1401_;
v___y_1101_ = v___y_1406_;
v___y_1102_ = v___y_1407_;
v___y_1103_ = v___y_1408_;
v___y_1104_ = v___y_1409_;
v___y_1105_ = v___x_1418_;
goto v___jp_1097_;
}
v___jp_1419_:
{
lean_object* v___x_1431_; lean_object* v_a_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; 
v___x_1431_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_973_);
v_a_1432_ = lean_ctor_get(v___x_1431_, 0);
lean_inc(v_a_1432_);
lean_dec_ref(v___x_1431_);
v___x_1433_ = lean_io_get_num_heartbeats();
lean_inc(v_trace_964_);
v___x_1434_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_963_, v_trace_964_, v_next_965_, v_goals_966_, v___y_1420_, v___y_1429_, v___y_1422_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
if (lean_ptr_tag(v___x_1434_) == 0)
{
lean_object* v_a_1435_; lean_object* v___x_1437_; uint8_t v_isShared_1438_; uint8_t v_isSharedCheck_1442_; 
v_a_1435_ = lean_ctor_get(v___x_1434_, 0);
v_isSharedCheck_1442_ = !lean_is_exclusive(v___x_1434_);
if (v_isSharedCheck_1442_ == 0)
{
v___x_1437_ = v___x_1434_;
v_isShared_1438_ = v_isSharedCheck_1442_;
goto v_resetjp_1436_;
}
else
{
lean_inc(v_a_1435_);
lean_dec(v___x_1434_);
v___x_1437_ = lean_box(0);
v_isShared_1438_ = v_isSharedCheck_1442_;
goto v_resetjp_1436_;
}
v_resetjp_1436_:
{
lean_object* v___x_1440_; 
if (v_isShared_1438_ == 0)
{
lean_ctor_set_tag(v___x_1437_, 1);
v___x_1440_ = v___x_1437_;
goto v_reusejp_1439_;
}
else
{
lean_object* v_reuseFailAlloc_1441_; 
v_reuseFailAlloc_1441_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1441_, 0, v_a_1435_);
v___x_1440_ = v_reuseFailAlloc_1441_;
goto v_reusejp_1439_;
}
v_reusejp_1439_:
{
v___y_1400_ = v___y_1421_;
v___y_1401_ = v___y_1424_;
v___y_1402_ = v___y_1423_;
v___y_1403_ = v___x_1433_;
v___y_1404_ = v_a_1432_;
v___y_1405_ = v___y_1427_;
v___y_1406_ = v___y_1426_;
v___y_1407_ = v___y_1425_;
v___y_1408_ = v___y_1428_;
v___y_1409_ = v___y_1430_;
v_a_1410_ = v___x_1440_;
goto v___jp_1399_;
}
}
}
else
{
lean_object* v_a_1443_; lean_object* v___x_1445_; uint8_t v_isShared_1446_; uint8_t v_isSharedCheck_1450_; 
v_a_1443_ = lean_ctor_get(v___x_1434_, 0);
v_isSharedCheck_1450_ = !lean_is_exclusive(v___x_1434_);
if (v_isSharedCheck_1450_ == 0)
{
v___x_1445_ = v___x_1434_;
v_isShared_1446_ = v_isSharedCheck_1450_;
goto v_resetjp_1444_;
}
else
{
lean_inc(v_a_1443_);
lean_dec(v___x_1434_);
v___x_1445_ = lean_box(0);
v_isShared_1446_ = v_isSharedCheck_1450_;
goto v_resetjp_1444_;
}
v_resetjp_1444_:
{
lean_object* v___x_1448_; 
if (v_isShared_1446_ == 0)
{
lean_ctor_set_tag(v___x_1445_, 0);
v___x_1448_ = v___x_1445_;
goto v_reusejp_1447_;
}
else
{
lean_object* v_reuseFailAlloc_1449_; 
v_reuseFailAlloc_1449_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1449_, 0, v_a_1443_);
v___x_1448_ = v_reuseFailAlloc_1449_;
goto v_reusejp_1447_;
}
v_reusejp_1447_:
{
v___y_1400_ = v___y_1421_;
v___y_1401_ = v___y_1424_;
v___y_1402_ = v___y_1423_;
v___y_1403_ = v___x_1433_;
v___y_1404_ = v_a_1432_;
v___y_1405_ = v___y_1427_;
v___y_1406_ = v___y_1426_;
v___y_1407_ = v___y_1425_;
v___y_1408_ = v___y_1428_;
v___y_1409_ = v___y_1430_;
v_a_1410_ = v___x_1448_;
goto v___jp_1399_;
}
}
}
}
v___jp_1451_:
{
lean_object* v___x_1463_; double v___x_1464_; double v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; 
v___x_1463_ = lean_io_get_num_heartbeats();
v___x_1464_ = lean_float_of_nat(v___y_1457_);
lean_dec(v___y_1457_);
v___x_1465_ = lean_float_of_nat(v___x_1463_);
lean_dec(v___x_1463_);
v___x_1466_ = lean_box_float(v___x_1464_);
v___x_1467_ = lean_box_float(v___x_1465_);
v___x_1468_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1468_, 0, v___x_1466_);
lean_ctor_set(v___x_1468_, 1, v___x_1467_);
v___x_1469_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1469_, 0, v_a_1462_);
lean_ctor_set(v___x_1469_, 1, v___x_1468_);
lean_inc_ref(v___y_1456_);
lean_inc(v_trace_964_);
v___x_1470_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_964_, v___y_1452_, v___y_1456_, v___y_1455_, v___y_1461_, v___y_1460_, v___f_1343_, v___x_1469_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
v___y_1098_ = v___y_1452_;
v___y_1099_ = v___y_1454_;
v___y_1100_ = v___y_1453_;
v___y_1101_ = v___y_1455_;
v___y_1102_ = v___y_1456_;
v___y_1103_ = v___y_1458_;
v___y_1104_ = v___y_1459_;
v___y_1105_ = v___x_1470_;
goto v___jp_1097_;
}
v___jp_1471_:
{
lean_object* v___x_1483_; lean_object* v_a_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; 
v___x_1483_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_973_);
v_a_1484_ = lean_ctor_get(v___x_1483_, 0);
lean_inc(v_a_1484_);
lean_dec_ref(v___x_1483_);
v___x_1485_ = lean_io_get_num_heartbeats();
lean_inc(v_trace_964_);
v___x_1486_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_963_, v_trace_964_, v_next_965_, v_goals_966_, v___y_1478_, v___y_1480_, v___y_1473_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
if (lean_ptr_tag(v___x_1486_) == 0)
{
lean_object* v_a_1487_; lean_object* v___x_1489_; uint8_t v_isShared_1490_; uint8_t v_isSharedCheck_1494_; 
v_a_1487_ = lean_ctor_get(v___x_1486_, 0);
v_isSharedCheck_1494_ = !lean_is_exclusive(v___x_1486_);
if (v_isSharedCheck_1494_ == 0)
{
v___x_1489_ = v___x_1486_;
v_isShared_1490_ = v_isSharedCheck_1494_;
goto v_resetjp_1488_;
}
else
{
lean_inc(v_a_1487_);
lean_dec(v___x_1486_);
v___x_1489_ = lean_box(0);
v_isShared_1490_ = v_isSharedCheck_1494_;
goto v_resetjp_1488_;
}
v_resetjp_1488_:
{
lean_object* v___x_1492_; 
if (v_isShared_1490_ == 0)
{
lean_ctor_set_tag(v___x_1489_, 1);
v___x_1492_ = v___x_1489_;
goto v_reusejp_1491_;
}
else
{
lean_object* v_reuseFailAlloc_1493_; 
v_reuseFailAlloc_1493_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1493_, 0, v_a_1487_);
v___x_1492_ = v_reuseFailAlloc_1493_;
goto v_reusejp_1491_;
}
v_reusejp_1491_:
{
v___y_1452_ = v___y_1472_;
v___y_1453_ = v___y_1475_;
v___y_1454_ = v___y_1474_;
v___y_1455_ = v___y_1477_;
v___y_1456_ = v___y_1476_;
v___y_1457_ = v___x_1485_;
v___y_1458_ = v___y_1479_;
v___y_1459_ = v___y_1482_;
v___y_1460_ = v_a_1484_;
v___y_1461_ = v___y_1481_;
v_a_1462_ = v___x_1492_;
goto v___jp_1451_;
}
}
}
else
{
lean_object* v_a_1495_; lean_object* v___x_1497_; uint8_t v_isShared_1498_; uint8_t v_isSharedCheck_1502_; 
v_a_1495_ = lean_ctor_get(v___x_1486_, 0);
v_isSharedCheck_1502_ = !lean_is_exclusive(v___x_1486_);
if (v_isSharedCheck_1502_ == 0)
{
v___x_1497_ = v___x_1486_;
v_isShared_1498_ = v_isSharedCheck_1502_;
goto v_resetjp_1496_;
}
else
{
lean_inc(v_a_1495_);
lean_dec(v___x_1486_);
v___x_1497_ = lean_box(0);
v_isShared_1498_ = v_isSharedCheck_1502_;
goto v_resetjp_1496_;
}
v_resetjp_1496_:
{
lean_object* v___x_1500_; 
if (v_isShared_1498_ == 0)
{
lean_ctor_set_tag(v___x_1497_, 0);
v___x_1500_ = v___x_1497_;
goto v_reusejp_1499_;
}
else
{
lean_object* v_reuseFailAlloc_1501_; 
v_reuseFailAlloc_1501_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1501_, 0, v_a_1495_);
v___x_1500_ = v_reuseFailAlloc_1501_;
goto v_reusejp_1499_;
}
v_reusejp_1499_:
{
v___y_1452_ = v___y_1472_;
v___y_1453_ = v___y_1475_;
v___y_1454_ = v___y_1474_;
v___y_1455_ = v___y_1477_;
v___y_1456_ = v___y_1476_;
v___y_1457_ = v___x_1485_;
v___y_1458_ = v___y_1479_;
v___y_1459_ = v___y_1482_;
v___y_1460_ = v_a_1484_;
v___y_1461_ = v___y_1481_;
v_a_1462_ = v___x_1500_;
goto v___jp_1451_;
}
}
}
}
v___jp_1503_:
{
lean_object* v___x_1511_; double v___x_1512_; double v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; 
v___x_1511_ = lean_io_get_num_heartbeats();
v___x_1512_ = lean_float_of_nat(v___y_1509_);
lean_dec(v___y_1509_);
v___x_1513_ = lean_float_of_nat(v___x_1511_);
lean_dec(v___x_1511_);
v___x_1514_ = lean_box_float(v___x_1512_);
v___x_1515_ = lean_box_float(v___x_1513_);
v___x_1516_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1516_, 0, v___x_1514_);
lean_ctor_set(v___x_1516_, 1, v___x_1515_);
v___x_1517_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1517_, 0, v_a_1510_);
lean_ctor_set(v___x_1517_, 1, v___x_1516_);
lean_inc_ref(v___y_1507_);
v___x_1518_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_964_, v___y_1504_, v___y_1507_, v___y_1506_, v___y_1505_, v___y_1508_, v___f_1287_, v___x_1517_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
return v___x_1518_;
}
v___jp_1519_:
{
lean_object* v___x_1527_; double v___x_1528_; double v___x_1529_; double v___x_1530_; double v___x_1531_; double v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; 
v___x_1527_ = lean_io_mono_nanos_now();
v___x_1528_ = lean_float_of_nat(v___y_1525_);
lean_dec(v___y_1525_);
v___x_1529_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1530_ = lean_float_div(v___x_1528_, v___x_1529_);
v___x_1531_ = lean_float_of_nat(v___x_1527_);
lean_dec(v___x_1527_);
v___x_1532_ = lean_float_div(v___x_1531_, v___x_1529_);
v___x_1533_ = lean_box_float(v___x_1530_);
v___x_1534_ = lean_box_float(v___x_1532_);
v___x_1535_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1535_, 0, v___x_1533_);
lean_ctor_set(v___x_1535_, 1, v___x_1534_);
v___x_1536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1536_, 0, v_a_1526_);
lean_ctor_set(v___x_1536_, 1, v___x_1535_);
lean_inc_ref(v___y_1523_);
v___x_1537_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_964_, v___y_1520_, v___y_1523_, v___y_1522_, v___y_1521_, v___y_1524_, v___f_1287_, v___x_1536_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
return v___x_1537_;
}
v___jp_1538_:
{
lean_object* v___x_1546_; double v___x_1547_; double v___x_1548_; double v___x_1549_; double v___x_1550_; double v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; 
v___x_1546_ = lean_io_mono_nanos_now();
v___x_1547_ = lean_float_of_nat(v___y_1540_);
lean_dec(v___y_1540_);
v___x_1548_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1549_ = lean_float_div(v___x_1547_, v___x_1548_);
v___x_1550_ = lean_float_of_nat(v___x_1546_);
lean_dec(v___x_1546_);
v___x_1551_ = lean_float_div(v___x_1550_, v___x_1548_);
v___x_1552_ = lean_box_float(v___x_1549_);
v___x_1553_ = lean_box_float(v___x_1551_);
v___x_1554_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1554_, 0, v___x_1552_);
lean_ctor_set(v___x_1554_, 1, v___x_1553_);
v___x_1555_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1555_, 0, v_a_1545_);
lean_ctor_set(v___x_1555_, 1, v___x_1554_);
lean_inc_ref(v___y_1543_);
v___x_1556_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_964_, v___y_1539_, v___y_1543_, v___y_1542_, v___y_1544_, v___y_1541_, v___f_1343_, v___x_1555_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
return v___x_1556_;
}
v___jp_1557_:
{
lean_object* v___x_1565_; double v___x_1566_; double v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; 
v___x_1565_ = lean_io_get_num_heartbeats();
v___x_1566_ = lean_float_of_nat(v___y_1563_);
lean_dec(v___y_1563_);
v___x_1567_ = lean_float_of_nat(v___x_1565_);
lean_dec(v___x_1565_);
v___x_1568_ = lean_box_float(v___x_1566_);
v___x_1569_ = lean_box_float(v___x_1567_);
v___x_1570_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1570_, 0, v___x_1568_);
lean_ctor_set(v___x_1570_, 1, v___x_1569_);
v___x_1571_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1571_, 0, v_a_1564_);
lean_ctor_set(v___x_1571_, 1, v___x_1570_);
lean_inc_ref(v___y_1561_);
v___x_1572_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_964_, v___y_1558_, v___y_1561_, v___y_1560_, v___y_1562_, v___y_1559_, v___f_1343_, v___x_1571_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
return v___x_1572_;
}
v___jp_1575_:
{
lean_object* v___x_1585_; lean_object* v_a_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; 
v___x_1585_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_973_);
v_a_1586_ = lean_ctor_get(v___x_1585_, 0);
lean_inc(v_a_1586_);
lean_dec_ref(v___x_1585_);
v___x_1587_ = lean_io_get_num_heartbeats();
lean_inc(v_trace_964_);
v___x_1588_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_963_, v_trace_964_, v_next_965_, v_goals_966_, v_n_1574_, v___y_1581_, v_acc_969_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
if (lean_ptr_tag(v___x_1588_) == 0)
{
lean_object* v_a_1589_; lean_object* v___x_1591_; uint8_t v_isShared_1592_; uint8_t v_isSharedCheck_1596_; 
v_a_1589_ = lean_ctor_get(v___x_1588_, 0);
v_isSharedCheck_1596_ = !lean_is_exclusive(v___x_1588_);
if (v_isSharedCheck_1596_ == 0)
{
v___x_1591_ = v___x_1588_;
v_isShared_1592_ = v_isSharedCheck_1596_;
goto v_resetjp_1590_;
}
else
{
lean_inc(v_a_1589_);
lean_dec(v___x_1588_);
v___x_1591_ = lean_box(0);
v_isShared_1592_ = v_isSharedCheck_1596_;
goto v_resetjp_1590_;
}
v_resetjp_1590_:
{
lean_object* v___x_1594_; 
if (v_isShared_1592_ == 0)
{
lean_ctor_set_tag(v___x_1591_, 1);
v___x_1594_ = v___x_1591_;
goto v_reusejp_1593_;
}
else
{
lean_object* v_reuseFailAlloc_1595_; 
v_reuseFailAlloc_1595_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1595_, 0, v_a_1589_);
v___x_1594_ = v_reuseFailAlloc_1595_;
goto v_reusejp_1593_;
}
v_reusejp_1593_:
{
v___y_1245_ = v___y_1576_;
v___y_1246_ = v___y_1578_;
v___y_1247_ = v___y_1577_;
v___y_1248_ = v___y_1580_;
v___y_1249_ = v___y_1579_;
v___y_1250_ = v_a_1586_;
v___y_1251_ = v___y_1582_;
v___y_1252_ = v___x_1587_;
v___y_1253_ = v___y_1583_;
v___y_1254_ = v___y_1584_;
v_a_1255_ = v___x_1594_;
goto v___jp_1244_;
}
}
}
else
{
lean_object* v_a_1597_; lean_object* v___x_1599_; uint8_t v_isShared_1600_; uint8_t v_isSharedCheck_1604_; 
v_a_1597_ = lean_ctor_get(v___x_1588_, 0);
v_isSharedCheck_1604_ = !lean_is_exclusive(v___x_1588_);
if (v_isSharedCheck_1604_ == 0)
{
v___x_1599_ = v___x_1588_;
v_isShared_1600_ = v_isSharedCheck_1604_;
goto v_resetjp_1598_;
}
else
{
lean_inc(v_a_1597_);
lean_dec(v___x_1588_);
v___x_1599_ = lean_box(0);
v_isShared_1600_ = v_isSharedCheck_1604_;
goto v_resetjp_1598_;
}
v_resetjp_1598_:
{
lean_object* v___x_1602_; 
if (v_isShared_1600_ == 0)
{
lean_ctor_set_tag(v___x_1599_, 0);
v___x_1602_ = v___x_1599_;
goto v_reusejp_1601_;
}
else
{
lean_object* v_reuseFailAlloc_1603_; 
v_reuseFailAlloc_1603_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1603_, 0, v_a_1597_);
v___x_1602_ = v_reuseFailAlloc_1603_;
goto v_reusejp_1601_;
}
v_reusejp_1601_:
{
v___y_1245_ = v___y_1576_;
v___y_1246_ = v___y_1578_;
v___y_1247_ = v___y_1577_;
v___y_1248_ = v___y_1580_;
v___y_1249_ = v___y_1579_;
v___y_1250_ = v_a_1586_;
v___y_1251_ = v___y_1582_;
v___y_1252_ = v___x_1587_;
v___y_1253_ = v___y_1583_;
v___y_1254_ = v___y_1584_;
v_a_1255_ = v___x_1602_;
goto v___jp_1244_;
}
}
}
}
v___jp_1605_:
{
lean_object* v___x_1615_; lean_object* v_a_1616_; lean_object* v___x_1617_; lean_object* v___x_1618_; 
v___x_1615_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_973_);
v_a_1616_ = lean_ctor_get(v___x_1615_, 0);
lean_inc(v_a_1616_);
lean_dec_ref(v___x_1615_);
v___x_1617_ = lean_io_mono_nanos_now();
lean_inc(v_trace_964_);
v___x_1618_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_963_, v_trace_964_, v_next_965_, v_goals_966_, v_n_1574_, v___y_1608_, v_acc_969_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
if (lean_ptr_tag(v___x_1618_) == 0)
{
lean_object* v_a_1619_; lean_object* v___x_1621_; uint8_t v_isShared_1622_; uint8_t v_isSharedCheck_1626_; 
v_a_1619_ = lean_ctor_get(v___x_1618_, 0);
v_isSharedCheck_1626_ = !lean_is_exclusive(v___x_1618_);
if (v_isSharedCheck_1626_ == 0)
{
v___x_1621_ = v___x_1618_;
v_isShared_1622_ = v_isSharedCheck_1626_;
goto v_resetjp_1620_;
}
else
{
lean_inc(v_a_1619_);
lean_dec(v___x_1618_);
v___x_1621_ = lean_box(0);
v_isShared_1622_ = v_isSharedCheck_1626_;
goto v_resetjp_1620_;
}
v_resetjp_1620_:
{
lean_object* v___x_1624_; 
if (v_isShared_1622_ == 0)
{
lean_ctor_set_tag(v___x_1621_, 1);
v___x_1624_ = v___x_1621_;
goto v_reusejp_1623_;
}
else
{
lean_object* v_reuseFailAlloc_1625_; 
v_reuseFailAlloc_1625_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1625_, 0, v_a_1619_);
v___x_1624_ = v_reuseFailAlloc_1625_;
goto v_reusejp_1623_;
}
v_reusejp_1623_:
{
v___y_1265_ = v___y_1606_;
v___y_1266_ = v_a_1616_;
v___y_1267_ = v___y_1607_;
v___y_1268_ = v___y_1610_;
v___y_1269_ = v___y_1609_;
v___y_1270_ = v___y_1611_;
v___y_1271_ = v___y_1612_;
v___y_1272_ = v___y_1613_;
v___y_1273_ = v___x_1617_;
v___y_1274_ = v___y_1614_;
v_a_1275_ = v___x_1624_;
goto v___jp_1264_;
}
}
}
else
{
lean_object* v_a_1627_; lean_object* v___x_1629_; uint8_t v_isShared_1630_; uint8_t v_isSharedCheck_1634_; 
v_a_1627_ = lean_ctor_get(v___x_1618_, 0);
v_isSharedCheck_1634_ = !lean_is_exclusive(v___x_1618_);
if (v_isSharedCheck_1634_ == 0)
{
v___x_1629_ = v___x_1618_;
v_isShared_1630_ = v_isSharedCheck_1634_;
goto v_resetjp_1628_;
}
else
{
lean_inc(v_a_1627_);
lean_dec(v___x_1618_);
v___x_1629_ = lean_box(0);
v_isShared_1630_ = v_isSharedCheck_1634_;
goto v_resetjp_1628_;
}
v_resetjp_1628_:
{
lean_object* v___x_1632_; 
if (v_isShared_1630_ == 0)
{
lean_ctor_set_tag(v___x_1629_, 0);
v___x_1632_ = v___x_1629_;
goto v_reusejp_1631_;
}
else
{
lean_object* v_reuseFailAlloc_1633_; 
v_reuseFailAlloc_1633_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1633_, 0, v_a_1627_);
v___x_1632_ = v_reuseFailAlloc_1633_;
goto v_reusejp_1631_;
}
v_reusejp_1631_:
{
v___y_1265_ = v___y_1606_;
v___y_1266_ = v_a_1616_;
v___y_1267_ = v___y_1607_;
v___y_1268_ = v___y_1610_;
v___y_1269_ = v___y_1609_;
v___y_1270_ = v___y_1611_;
v___y_1271_ = v___y_1612_;
v___y_1272_ = v___y_1613_;
v___y_1273_ = v___x_1617_;
v___y_1274_ = v___y_1614_;
v_a_1275_ = v___x_1632_;
goto v___jp_1264_;
}
}
}
}
v___jp_1635_:
{
lean_object* v___x_1648_; lean_object* v_a_1649_; lean_object* v___x_1650_; uint8_t v___x_1651_; 
v___x_1648_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_973_);
v_a_1649_ = lean_ctor_get(v___x_1648_, 0);
lean_inc(v_a_1649_);
lean_dec_ref(v___x_1648_);
v___x_1650_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1651_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v___y_1647_, v___x_1650_);
if (v___x_1651_ == 0)
{
lean_object* v___x_1652_; lean_object* v___x_1653_; 
lean_dec_ref(v___y_1642_);
v___x_1652_ = lean_io_mono_nanos_now();
lean_inc(v_a_973_);
lean_inc_ref(v_a_972_);
lean_inc(v_a_971_);
lean_inc_ref(v_a_970_);
lean_inc(v___y_1640_);
v___x_1653_ = lean_apply_6(v___y_1641_, v___y_1640_, v_a_970_, v_a_971_, v_a_972_, v_a_973_, lean_box(0));
if (lean_ptr_tag(v___x_1653_) == 0)
{
lean_object* v_a_1654_; uint8_t v___x_1655_; 
v_a_1654_ = lean_ctor_get(v___x_1653_, 0);
lean_inc(v_a_1654_);
lean_dec_ref_known(v___x_1653_, 1);
v___x_1655_ = lean_unbox(v_a_1654_);
lean_dec(v_a_1654_);
if (v___x_1655_ == 0)
{
lean_object* v___x_1656_; 
lean_inc_ref(v_next_965_);
lean_inc(v_a_973_);
lean_inc_ref(v_a_972_);
lean_inc(v_a_971_);
lean_inc_ref(v_a_970_);
lean_inc(v___y_1640_);
v___x_1656_ = lean_apply_7(v_next_965_, v___y_1640_, v___y_1639_, v_a_970_, v_a_971_, v_a_972_, v_a_973_, lean_box(0));
if (lean_ptr_tag(v___x_1656_) == 0)
{
lean_object* v_a_1657_; 
lean_dec_ref(v___y_1646_);
lean_dec(v___y_1644_);
lean_dec(v___y_1640_);
lean_dec(v_n_1574_);
lean_dec(v_acc_969_);
lean_dec(v_goals_966_);
lean_dec_ref(v_next_965_);
lean_dec_ref(v_cfg_963_);
v_a_1657_ = lean_ctor_get(v___x_1656_, 0);
lean_inc(v_a_1657_);
lean_dec_ref_known(v___x_1656_, 1);
v___y_1139_ = v___y_1636_;
v___y_1140_ = v___y_1637_;
v___y_1141_ = v___y_1638_;
v___y_1142_ = v___y_1647_;
v___y_1143_ = v___x_1652_;
v___y_1144_ = v___y_1643_;
v___y_1145_ = v_a_1649_;
v_a_1146_ = v_a_1657_;
goto v___jp_1138_;
}
else
{
lean_object* v_a_1658_; uint8_t v___x_1659_; 
v_a_1658_ = lean_ctor_get(v___x_1656_, 0);
lean_inc(v_a_1658_);
lean_dec_ref_known(v___x_1656_, 1);
v___x_1659_ = l_Lean_Exception_isInterrupt(v_a_1658_);
if (v___x_1659_ == 0)
{
uint8_t v___x_1660_; 
lean_inc(v_a_1658_);
v___x_1660_ = l_Lean_Exception_isRuntime(v_a_1658_);
if (v___x_1660_ == 0)
{
lean_object* v___x_1661_; 
lean_dec(v_a_1658_);
lean_inc(v_a_973_);
lean_inc_ref(v_a_972_);
lean_inc(v_a_971_);
lean_inc_ref(v_a_970_);
lean_inc(v___y_1640_);
v___x_1661_ = lean_apply_6(v___y_1646_, v___y_1640_, v_a_970_, v_a_971_, v_a_972_, v_a_973_, lean_box(0));
if (lean_ptr_tag(v___x_1661_) == 0)
{
lean_object* v_a_1662_; 
v_a_1662_ = lean_ctor_get(v___x_1661_, 0);
lean_inc(v_a_1662_);
lean_dec_ref_known(v___x_1661_, 1);
if (!lean_is_scalar(v_a_1662_))
{
lean_object* v_val_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; uint8_t v___x_1675_; 
lean_dec(v___y_1640_);
v_val_1671_ = lean_ctor_get(v_a_1662_, 0);
lean_inc(v_val_1671_);
lean_dec_ref_known(v_a_1662_, 1);
v___x_1672_ = l_List_appendTR___redArg(v_val_1671_, v___y_1644_);
v___x_1673_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_964_);
v___x_1674_ = l_Lean_Name_append(v___x_1673_, v_trace_964_);
v___x_1675_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_1645_, v___y_1647_, v___x_1674_);
lean_dec(v___x_1674_);
if (v___x_1675_ == 0)
{
lean_object* v___x_1676_; uint8_t v___x_1677_; 
v___x_1676_ = l_Lean_trace_profiler;
v___x_1677_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v___y_1647_, v___x_1676_);
if (v___x_1677_ == 0)
{
lean_object* v___x_1678_; 
lean_inc(v_trace_964_);
v___x_1678_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_963_, v_trace_964_, v_next_965_, v_goals_966_, v_n_1574_, v___x_1672_, v_acc_969_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
v___y_1149_ = v___y_1636_;
v___y_1150_ = v___y_1637_;
v___y_1151_ = v___y_1647_;
v___y_1152_ = v___y_1638_;
v___y_1153_ = v___x_1652_;
v___y_1154_ = v___y_1643_;
v___y_1155_ = v_a_1649_;
v___y_1156_ = v___x_1678_;
goto v___jp_1148_;
}
else
{
v___y_1606_ = v___y_1636_;
v___y_1607_ = v___y_1637_;
v___y_1608_ = v___x_1672_;
v___y_1609_ = v___y_1638_;
v___y_1610_ = v___y_1647_;
v___y_1611_ = v___x_1652_;
v___y_1612_ = v___y_1643_;
v___y_1613_ = v___x_1675_;
v___y_1614_ = v_a_1649_;
goto v___jp_1605_;
}
}
else
{
v___y_1606_ = v___y_1636_;
v___y_1607_ = v___y_1637_;
v___y_1608_ = v___x_1672_;
v___y_1609_ = v___y_1638_;
v___y_1610_ = v___y_1647_;
v___y_1611_ = v___x_1652_;
v___y_1612_ = v___y_1643_;
v___y_1613_ = v___x_1675_;
v___y_1614_ = v_a_1649_;
goto v___jp_1605_;
}
}
else
{
lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; uint8_t v___x_1667_; 
v___x_1663_ = lean_nat_add(v_n_1574_, v_one_1573_);
lean_dec(v_n_1574_);
v___x_1664_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1664_, 0, v___y_1640_);
lean_ctor_set(v___x_1664_, 1, v_acc_969_);
v___x_1665_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_964_);
v___x_1666_ = l_Lean_Name_append(v___x_1665_, v_trace_964_);
v___x_1667_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_1645_, v___y_1647_, v___x_1666_);
lean_dec(v___x_1666_);
if (v___x_1667_ == 0)
{
lean_object* v___x_1668_; uint8_t v___x_1669_; 
v___x_1668_ = l_Lean_trace_profiler;
v___x_1669_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v___y_1647_, v___x_1668_);
if (v___x_1669_ == 0)
{
lean_object* v___x_1670_; 
lean_inc(v_trace_964_);
v___x_1670_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_963_, v_trace_964_, v_next_965_, v_goals_966_, v___x_1663_, v___y_1644_, v___x_1664_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
v___y_1149_ = v___y_1636_;
v___y_1150_ = v___y_1637_;
v___y_1151_ = v___y_1647_;
v___y_1152_ = v___y_1638_;
v___y_1153_ = v___x_1652_;
v___y_1154_ = v___y_1643_;
v___y_1155_ = v_a_1649_;
v___y_1156_ = v___x_1670_;
goto v___jp_1148_;
}
else
{
v___y_1312_ = v___y_1636_;
v___y_1313_ = v___y_1637_;
v___y_1314_ = v___y_1638_;
v___y_1315_ = v___y_1647_;
v___y_1316_ = v___x_1664_;
v___y_1317_ = v___x_1667_;
v___y_1318_ = v___x_1652_;
v___y_1319_ = v___y_1643_;
v___y_1320_ = v___y_1644_;
v___y_1321_ = v___x_1663_;
v___y_1322_ = v_a_1649_;
goto v___jp_1311_;
}
}
else
{
v___y_1312_ = v___y_1636_;
v___y_1313_ = v___y_1637_;
v___y_1314_ = v___y_1638_;
v___y_1315_ = v___y_1647_;
v___y_1316_ = v___x_1664_;
v___y_1317_ = v___x_1667_;
v___y_1318_ = v___x_1652_;
v___y_1319_ = v___y_1643_;
v___y_1320_ = v___y_1644_;
v___y_1321_ = v___x_1663_;
v___y_1322_ = v_a_1649_;
goto v___jp_1311_;
}
}
}
else
{
lean_object* v_a_1679_; 
lean_dec(v___y_1644_);
lean_dec(v___y_1640_);
lean_dec(v_n_1574_);
lean_dec(v_acc_969_);
lean_dec(v_goals_966_);
lean_dec_ref(v_next_965_);
lean_dec_ref(v_cfg_963_);
v_a_1679_ = lean_ctor_get(v___x_1661_, 0);
lean_inc(v_a_1679_);
lean_dec_ref_known(v___x_1661_, 1);
v___y_1129_ = v___y_1636_;
v___y_1130_ = v___y_1637_;
v___y_1131_ = v___y_1638_;
v___y_1132_ = v___y_1647_;
v___y_1133_ = v___x_1652_;
v___y_1134_ = v___y_1643_;
v___y_1135_ = v_a_1649_;
v_a_1136_ = v_a_1679_;
goto v___jp_1128_;
}
}
else
{
lean_dec_ref(v___y_1646_);
lean_dec(v___y_1644_);
lean_dec(v___y_1640_);
lean_dec(v_n_1574_);
lean_dec(v_acc_969_);
lean_dec(v_goals_966_);
lean_dec_ref(v_next_965_);
lean_dec_ref(v_cfg_963_);
v___y_1129_ = v___y_1636_;
v___y_1130_ = v___y_1637_;
v___y_1131_ = v___y_1638_;
v___y_1132_ = v___y_1647_;
v___y_1133_ = v___x_1652_;
v___y_1134_ = v___y_1643_;
v___y_1135_ = v_a_1649_;
v_a_1136_ = v_a_1658_;
goto v___jp_1128_;
}
}
else
{
lean_dec_ref(v___y_1646_);
lean_dec(v___y_1644_);
lean_dec(v___y_1640_);
lean_dec(v_n_1574_);
lean_dec(v_acc_969_);
lean_dec(v_goals_966_);
lean_dec_ref(v_next_965_);
lean_dec_ref(v_cfg_963_);
v___y_1129_ = v___y_1636_;
v___y_1130_ = v___y_1637_;
v___y_1131_ = v___y_1638_;
v___y_1132_ = v___y_1647_;
v___y_1133_ = v___x_1652_;
v___y_1134_ = v___y_1643_;
v___y_1135_ = v_a_1649_;
v_a_1136_ = v_a_1658_;
goto v___jp_1128_;
}
}
}
else
{
lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; uint8_t v___x_1684_; 
lean_dec_ref(v___y_1646_);
lean_dec_ref(v___y_1639_);
v___x_1680_ = lean_nat_add(v_n_1574_, v_one_1573_);
lean_dec(v_n_1574_);
v___x_1681_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1681_, 0, v___y_1640_);
lean_ctor_set(v___x_1681_, 1, v_acc_969_);
v___x_1682_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_964_);
v___x_1683_ = l_Lean_Name_append(v___x_1682_, v_trace_964_);
v___x_1684_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_1645_, v___y_1647_, v___x_1683_);
lean_dec(v___x_1683_);
if (v___x_1684_ == 0)
{
lean_object* v___x_1685_; uint8_t v___x_1686_; 
v___x_1685_ = l_Lean_trace_profiler;
v___x_1686_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v___y_1647_, v___x_1685_);
if (v___x_1686_ == 0)
{
lean_object* v___x_1687_; 
lean_inc(v_trace_964_);
v___x_1687_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_963_, v_trace_964_, v_next_965_, v_goals_966_, v___x_1680_, v___y_1644_, v___x_1681_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
v___y_1149_ = v___y_1636_;
v___y_1150_ = v___y_1637_;
v___y_1151_ = v___y_1647_;
v___y_1152_ = v___y_1638_;
v___y_1153_ = v___x_1652_;
v___y_1154_ = v___y_1643_;
v___y_1155_ = v_a_1649_;
v___y_1156_ = v___x_1687_;
goto v___jp_1148_;
}
else
{
v___y_1368_ = v___y_1636_;
v___y_1369_ = v___x_1681_;
v___y_1370_ = v___x_1684_;
v___y_1371_ = v___y_1637_;
v___y_1372_ = v___y_1638_;
v___y_1373_ = v___y_1647_;
v___y_1374_ = v___x_1680_;
v___y_1375_ = v___x_1652_;
v___y_1376_ = v___y_1643_;
v___y_1377_ = v___y_1644_;
v___y_1378_ = v_a_1649_;
goto v___jp_1367_;
}
}
else
{
v___y_1368_ = v___y_1636_;
v___y_1369_ = v___x_1681_;
v___y_1370_ = v___x_1684_;
v___y_1371_ = v___y_1637_;
v___y_1372_ = v___y_1638_;
v___y_1373_ = v___y_1647_;
v___y_1374_ = v___x_1680_;
v___y_1375_ = v___x_1652_;
v___y_1376_ = v___y_1643_;
v___y_1377_ = v___y_1644_;
v___y_1378_ = v_a_1649_;
goto v___jp_1367_;
}
}
}
else
{
lean_object* v_a_1688_; 
lean_dec_ref(v___y_1646_);
lean_dec(v___y_1644_);
lean_dec(v___y_1640_);
lean_dec_ref(v___y_1639_);
lean_dec(v_n_1574_);
lean_dec(v_acc_969_);
lean_dec(v_goals_966_);
lean_dec_ref(v_next_965_);
lean_dec_ref(v_cfg_963_);
v_a_1688_ = lean_ctor_get(v___x_1653_, 0);
lean_inc(v_a_1688_);
lean_dec_ref_known(v___x_1653_, 1);
v___y_1129_ = v___y_1636_;
v___y_1130_ = v___y_1637_;
v___y_1131_ = v___y_1638_;
v___y_1132_ = v___y_1647_;
v___y_1133_ = v___x_1652_;
v___y_1134_ = v___y_1643_;
v___y_1135_ = v_a_1649_;
v_a_1136_ = v_a_1688_;
goto v___jp_1128_;
}
}
else
{
lean_object* v___x_1689_; lean_object* v___x_1690_; 
lean_dec_ref(v___y_1639_);
v___x_1689_ = lean_io_get_num_heartbeats();
lean_inc(v_a_973_);
lean_inc_ref(v_a_972_);
lean_inc(v_a_971_);
lean_inc_ref(v_a_970_);
lean_inc(v___y_1640_);
v___x_1690_ = lean_apply_6(v___y_1641_, v___y_1640_, v_a_970_, v_a_971_, v_a_972_, v_a_973_, lean_box(0));
if (lean_ptr_tag(v___x_1690_) == 0)
{
lean_object* v_a_1691_; uint8_t v___x_1692_; 
v_a_1691_ = lean_ctor_get(v___x_1690_, 0);
lean_inc(v_a_1691_);
lean_dec_ref_known(v___x_1690_, 1);
v___x_1692_ = lean_unbox(v_a_1691_);
lean_dec(v_a_1691_);
if (v___x_1692_ == 0)
{
lean_object* v___x_1693_; 
lean_inc_ref(v_next_965_);
lean_inc(v_a_973_);
lean_inc_ref(v_a_972_);
lean_inc(v_a_971_);
lean_inc_ref(v_a_970_);
lean_inc(v___y_1640_);
v___x_1693_ = lean_apply_7(v_next_965_, v___y_1640_, v___y_1642_, v_a_970_, v_a_971_, v_a_972_, v_a_973_, lean_box(0));
if (lean_ptr_tag(v___x_1693_) == 0)
{
lean_object* v_a_1694_; 
lean_dec_ref(v___y_1646_);
lean_dec(v___y_1644_);
lean_dec(v___y_1640_);
lean_dec(v_n_1574_);
lean_dec(v_acc_969_);
lean_dec(v_goals_966_);
lean_dec_ref(v_next_965_);
lean_dec_ref(v_cfg_963_);
v_a_1694_ = lean_ctor_get(v___x_1693_, 0);
lean_inc(v_a_1694_);
lean_dec_ref_known(v___x_1693_, 1);
v___y_1088_ = v___y_1636_;
v___y_1089_ = v___x_1689_;
v___y_1090_ = v___y_1637_;
v___y_1091_ = v___y_1638_;
v___y_1092_ = v___y_1647_;
v___y_1093_ = v___y_1643_;
v___y_1094_ = v_a_1649_;
v_a_1095_ = v_a_1694_;
goto v___jp_1087_;
}
else
{
lean_object* v_a_1695_; uint8_t v___x_1696_; 
v_a_1695_ = lean_ctor_get(v___x_1693_, 0);
lean_inc(v_a_1695_);
lean_dec_ref_known(v___x_1693_, 1);
v___x_1696_ = l_Lean_Exception_isInterrupt(v_a_1695_);
if (v___x_1696_ == 0)
{
uint8_t v___x_1697_; 
lean_inc(v_a_1695_);
v___x_1697_ = l_Lean_Exception_isRuntime(v_a_1695_);
if (v___x_1697_ == 0)
{
lean_object* v___x_1698_; 
lean_dec(v_a_1695_);
lean_inc(v_a_973_);
lean_inc_ref(v_a_972_);
lean_inc(v_a_971_);
lean_inc_ref(v_a_970_);
lean_inc(v___y_1640_);
v___x_1698_ = lean_apply_6(v___y_1646_, v___y_1640_, v_a_970_, v_a_971_, v_a_972_, v_a_973_, lean_box(0));
if (lean_ptr_tag(v___x_1698_) == 0)
{
lean_object* v_a_1699_; 
v_a_1699_ = lean_ctor_get(v___x_1698_, 0);
lean_inc(v_a_1699_);
lean_dec_ref_known(v___x_1698_, 1);
if (!lean_is_scalar(v_a_1699_))
{
lean_object* v_val_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; uint8_t v___x_1712_; 
lean_dec(v___y_1640_);
v_val_1708_ = lean_ctor_get(v_a_1699_, 0);
lean_inc(v_val_1708_);
lean_dec_ref_known(v_a_1699_, 1);
v___x_1709_ = l_List_appendTR___redArg(v_val_1708_, v___y_1644_);
v___x_1710_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_964_);
v___x_1711_ = l_Lean_Name_append(v___x_1710_, v_trace_964_);
v___x_1712_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_1645_, v___y_1647_, v___x_1711_);
lean_dec(v___x_1711_);
if (v___x_1712_ == 0)
{
lean_object* v___x_1713_; uint8_t v___x_1714_; 
v___x_1713_ = l_Lean_trace_profiler;
v___x_1714_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v___y_1647_, v___x_1713_);
if (v___x_1714_ == 0)
{
lean_object* v___x_1715_; 
lean_inc(v_trace_964_);
v___x_1715_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_963_, v_trace_964_, v_next_965_, v_goals_966_, v_n_1574_, v___x_1709_, v_acc_969_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
v___y_1098_ = v___y_1636_;
v___y_1099_ = v___y_1637_;
v___y_1100_ = v___x_1689_;
v___y_1101_ = v___y_1647_;
v___y_1102_ = v___y_1638_;
v___y_1103_ = v___y_1643_;
v___y_1104_ = v_a_1649_;
v___y_1105_ = v___x_1715_;
goto v___jp_1097_;
}
else
{
v___y_1576_ = v___y_1636_;
v___y_1577_ = v___y_1637_;
v___y_1578_ = v___x_1689_;
v___y_1579_ = v___y_1638_;
v___y_1580_ = v___y_1647_;
v___y_1581_ = v___x_1709_;
v___y_1582_ = v___y_1643_;
v___y_1583_ = v___x_1712_;
v___y_1584_ = v_a_1649_;
goto v___jp_1575_;
}
}
else
{
v___y_1576_ = v___y_1636_;
v___y_1577_ = v___y_1637_;
v___y_1578_ = v___x_1689_;
v___y_1579_ = v___y_1638_;
v___y_1580_ = v___y_1647_;
v___y_1581_ = v___x_1709_;
v___y_1582_ = v___y_1643_;
v___y_1583_ = v___x_1712_;
v___y_1584_ = v_a_1649_;
goto v___jp_1575_;
}
}
else
{
lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; uint8_t v___x_1704_; 
v___x_1700_ = lean_nat_add(v_n_1574_, v_one_1573_);
lean_dec(v_n_1574_);
v___x_1701_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1701_, 0, v___y_1640_);
lean_ctor_set(v___x_1701_, 1, v_acc_969_);
v___x_1702_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_964_);
v___x_1703_ = l_Lean_Name_append(v___x_1702_, v_trace_964_);
v___x_1704_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_1645_, v___y_1647_, v___x_1703_);
lean_dec(v___x_1703_);
if (v___x_1704_ == 0)
{
lean_object* v___x_1705_; uint8_t v___x_1706_; 
v___x_1705_ = l_Lean_trace_profiler;
v___x_1706_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v___y_1647_, v___x_1705_);
if (v___x_1706_ == 0)
{
lean_object* v___x_1707_; 
lean_inc(v_trace_964_);
v___x_1707_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_963_, v_trace_964_, v_next_965_, v_goals_966_, v___x_1700_, v___y_1644_, v___x_1701_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
v___y_1098_ = v___y_1636_;
v___y_1099_ = v___y_1637_;
v___y_1100_ = v___x_1689_;
v___y_1101_ = v___y_1647_;
v___y_1102_ = v___y_1638_;
v___y_1103_ = v___y_1643_;
v___y_1104_ = v_a_1649_;
v___y_1105_ = v___x_1707_;
goto v___jp_1097_;
}
else
{
v___y_1420_ = v___x_1700_;
v___y_1421_ = v___y_1636_;
v___y_1422_ = v___x_1701_;
v___y_1423_ = v___y_1637_;
v___y_1424_ = v___x_1689_;
v___y_1425_ = v___y_1638_;
v___y_1426_ = v___y_1647_;
v___y_1427_ = v___x_1704_;
v___y_1428_ = v___y_1643_;
v___y_1429_ = v___y_1644_;
v___y_1430_ = v_a_1649_;
goto v___jp_1419_;
}
}
else
{
v___y_1420_ = v___x_1700_;
v___y_1421_ = v___y_1636_;
v___y_1422_ = v___x_1701_;
v___y_1423_ = v___y_1637_;
v___y_1424_ = v___x_1689_;
v___y_1425_ = v___y_1638_;
v___y_1426_ = v___y_1647_;
v___y_1427_ = v___x_1704_;
v___y_1428_ = v___y_1643_;
v___y_1429_ = v___y_1644_;
v___y_1430_ = v_a_1649_;
goto v___jp_1419_;
}
}
}
else
{
lean_object* v_a_1716_; 
lean_dec(v___y_1644_);
lean_dec(v___y_1640_);
lean_dec(v_n_1574_);
lean_dec(v_acc_969_);
lean_dec(v_goals_966_);
lean_dec_ref(v_next_965_);
lean_dec_ref(v_cfg_963_);
v_a_1716_ = lean_ctor_get(v___x_1698_, 0);
lean_inc(v_a_1716_);
lean_dec_ref_known(v___x_1698_, 1);
v___y_1078_ = v___y_1636_;
v___y_1079_ = v___x_1689_;
v___y_1080_ = v___y_1637_;
v___y_1081_ = v___y_1638_;
v___y_1082_ = v___y_1647_;
v___y_1083_ = v___y_1643_;
v___y_1084_ = v_a_1649_;
v_a_1085_ = v_a_1716_;
goto v___jp_1077_;
}
}
else
{
lean_dec_ref(v___y_1646_);
lean_dec(v___y_1644_);
lean_dec(v___y_1640_);
lean_dec(v_n_1574_);
lean_dec(v_acc_969_);
lean_dec(v_goals_966_);
lean_dec_ref(v_next_965_);
lean_dec_ref(v_cfg_963_);
v___y_1078_ = v___y_1636_;
v___y_1079_ = v___x_1689_;
v___y_1080_ = v___y_1637_;
v___y_1081_ = v___y_1638_;
v___y_1082_ = v___y_1647_;
v___y_1083_ = v___y_1643_;
v___y_1084_ = v_a_1649_;
v_a_1085_ = v_a_1695_;
goto v___jp_1077_;
}
}
else
{
lean_dec_ref(v___y_1646_);
lean_dec(v___y_1644_);
lean_dec(v___y_1640_);
lean_dec(v_n_1574_);
lean_dec(v_acc_969_);
lean_dec(v_goals_966_);
lean_dec_ref(v_next_965_);
lean_dec_ref(v_cfg_963_);
v___y_1078_ = v___y_1636_;
v___y_1079_ = v___x_1689_;
v___y_1080_ = v___y_1637_;
v___y_1081_ = v___y_1638_;
v___y_1082_ = v___y_1647_;
v___y_1083_ = v___y_1643_;
v___y_1084_ = v_a_1649_;
v_a_1085_ = v_a_1695_;
goto v___jp_1077_;
}
}
}
else
{
lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; uint8_t v___x_1721_; 
lean_dec_ref(v___y_1646_);
lean_dec_ref(v___y_1642_);
v___x_1717_ = lean_nat_add(v_n_1574_, v_one_1573_);
lean_dec(v_n_1574_);
v___x_1718_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1718_, 0, v___y_1640_);
lean_ctor_set(v___x_1718_, 1, v_acc_969_);
v___x_1719_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_964_);
v___x_1720_ = l_Lean_Name_append(v___x_1719_, v_trace_964_);
v___x_1721_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_1645_, v___y_1647_, v___x_1720_);
lean_dec(v___x_1720_);
if (v___x_1721_ == 0)
{
lean_object* v___x_1722_; uint8_t v___x_1723_; 
v___x_1722_ = l_Lean_trace_profiler;
v___x_1723_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v___y_1647_, v___x_1722_);
if (v___x_1723_ == 0)
{
lean_object* v___x_1724_; 
lean_inc(v_trace_964_);
v___x_1724_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_963_, v_trace_964_, v_next_965_, v_goals_966_, v___x_1717_, v___y_1644_, v___x_1718_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
v___y_1098_ = v___y_1636_;
v___y_1099_ = v___y_1637_;
v___y_1100_ = v___x_1689_;
v___y_1101_ = v___y_1647_;
v___y_1102_ = v___y_1638_;
v___y_1103_ = v___y_1643_;
v___y_1104_ = v_a_1649_;
v___y_1105_ = v___x_1724_;
goto v___jp_1097_;
}
else
{
v___y_1472_ = v___y_1636_;
v___y_1473_ = v___x_1718_;
v___y_1474_ = v___y_1637_;
v___y_1475_ = v___x_1689_;
v___y_1476_ = v___y_1638_;
v___y_1477_ = v___y_1647_;
v___y_1478_ = v___x_1717_;
v___y_1479_ = v___y_1643_;
v___y_1480_ = v___y_1644_;
v___y_1481_ = v___x_1721_;
v___y_1482_ = v_a_1649_;
goto v___jp_1471_;
}
}
else
{
v___y_1472_ = v___y_1636_;
v___y_1473_ = v___x_1718_;
v___y_1474_ = v___y_1637_;
v___y_1475_ = v___x_1689_;
v___y_1476_ = v___y_1638_;
v___y_1477_ = v___y_1647_;
v___y_1478_ = v___x_1717_;
v___y_1479_ = v___y_1643_;
v___y_1480_ = v___y_1644_;
v___y_1481_ = v___x_1721_;
v___y_1482_ = v_a_1649_;
goto v___jp_1471_;
}
}
}
else
{
lean_object* v_a_1725_; 
lean_dec_ref(v___y_1646_);
lean_dec(v___y_1644_);
lean_dec_ref(v___y_1642_);
lean_dec(v___y_1640_);
lean_dec(v_n_1574_);
lean_dec(v_acc_969_);
lean_dec(v_goals_966_);
lean_dec_ref(v_next_965_);
lean_dec_ref(v_cfg_963_);
v_a_1725_ = lean_ctor_get(v___x_1690_, 0);
lean_inc(v_a_1725_);
lean_dec_ref_known(v___x_1690_, 1);
v___y_1078_ = v___y_1636_;
v___y_1079_ = v___x_1689_;
v___y_1080_ = v___y_1637_;
v___y_1081_ = v___y_1638_;
v___y_1082_ = v___y_1647_;
v___y_1083_ = v___y_1643_;
v___y_1084_ = v_a_1649_;
v_a_1085_ = v_a_1725_;
goto v___jp_1077_;
}
}
}
v___jp_1726_:
{
if (!lean_is_scalar(v_a_1727_))
{
lean_object* v_val_1973_; 
lean_dec(v_curr_968_);
v_val_1973_ = lean_ctor_get(v_a_1727_, 0);
lean_inc(v_val_1973_);
lean_dec_ref_known(v_a_1727_, 1);
v_n_967_ = v_n_1574_;
v_curr_968_ = v_val_1973_;
goto _start;
}
else
{
if (!lean_is_scalar(v_curr_968_))
{
lean_object* v_head_1741_; lean_object* v_tail_1742_; lean_object* v___x_1744_; uint8_t v_isShared_1745_; uint8_t v_isSharedCheck_1972_; 
v_head_1741_ = lean_ctor_get(v_curr_968_, 0);
v_tail_1742_ = lean_ctor_get(v_curr_968_, 1);
v_isSharedCheck_1972_ = !lean_is_exclusive(v_curr_968_);
if (v_isSharedCheck_1972_ == 0)
{
v___x_1744_ = v_curr_968_;
v_isShared_1745_ = v_isSharedCheck_1972_;
goto v_resetjp_1743_;
}
else
{
lean_inc(v_tail_1742_);
lean_inc(v_head_1741_);
lean_dec(v_curr_968_);
v___x_1744_ = lean_box(0);
v_isShared_1745_ = v_isSharedCheck_1972_;
goto v_resetjp_1743_;
}
v_resetjp_1743_:
{
lean_object* v___f_1746_; lean_object* v___f_1747_; lean_object* v___f_1748_; lean_object* v___x_1749_; lean_object* v_a_1750_; uint8_t v___x_1751_; uint8_t v___x_1752_; 
lean_inc(v_acc_969_);
lean_inc(v_n_1574_);
lean_inc(v_goals_966_);
lean_inc_ref(v_next_965_);
lean_inc(v_trace_964_);
lean_inc_ref(v_cfg_963_);
lean_inc(v_tail_1742_);
v___f_1746_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__8___boxed), 13, 7);
lean_closure_set(v___f_1746_, 0, v_tail_1742_);
lean_closure_set(v___f_1746_, 1, v_cfg_963_);
lean_closure_set(v___f_1746_, 2, v_trace_964_);
lean_closure_set(v___f_1746_, 3, v_next_965_);
lean_closure_set(v___f_1746_, 4, v_goals_966_);
lean_closure_set(v___f_1746_, 5, v_n_1574_);
lean_closure_set(v___f_1746_, 6, v_acc_969_);
lean_inc_n(v_head_1741_, 2);
v___f_1747_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___boxed), 7, 1);
lean_closure_set(v___f_1747_, 0, v_head_1741_);
v___f_1748_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3___boxed), 7, 1);
lean_closure_set(v___f_1748_, 0, v_head_1741_);
v___x_1749_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___redArg(v_head_1741_, v_a_971_);
v_a_1750_ = lean_ctor_get(v___x_1749_, 0);
lean_inc(v_a_1750_);
lean_dec_ref(v___x_1749_);
v___x_1751_ = 1;
v___x_1752_ = lean_unbox(v_a_1750_);
lean_dec(v_a_1750_);
if (v___x_1752_ == 0)
{
lean_object* v_toCold_1753_; lean_object* v_options_1754_; uint8_t v_hasTrace_1755_; 
lean_dec_ref(v___f_1747_);
v_toCold_1753_ = lean_ctor_get(v_a_972_, 0);
v_options_1754_ = lean_ctor_get(v_toCold_1753_, 2);
v_hasTrace_1755_ = lean_ctor_get_uint8(v_options_1754_, sizeof(void*)*1);
if (v_hasTrace_1755_ == 0)
{
lean_object* v___x_1756_; 
lean_dec_ref(v___f_1748_);
lean_inc_ref(v_suspend_1164_);
lean_inc(v_a_973_);
lean_inc_ref(v_a_972_);
lean_inc(v_a_971_);
lean_inc_ref(v_a_970_);
lean_inc(v_head_1741_);
v___x_1756_ = lean_apply_6(v_suspend_1164_, v_head_1741_, v_a_970_, v_a_971_, v_a_972_, v_a_973_, lean_box(0));
if (lean_ptr_tag(v___x_1756_) == 0)
{
lean_object* v_a_1757_; uint8_t v___x_1758_; 
v_a_1757_ = lean_ctor_get(v___x_1756_, 0);
lean_inc(v_a_1757_);
lean_dec_ref_known(v___x_1756_, 1);
v___x_1758_ = lean_unbox(v_a_1757_);
lean_dec(v_a_1757_);
if (v___x_1758_ == 0)
{
lean_object* v___x_1759_; 
lean_inc_ref(v_next_965_);
lean_inc(v_a_973_);
lean_inc_ref(v_a_972_);
lean_inc(v_a_971_);
lean_inc_ref(v_a_970_);
lean_inc(v_head_1741_);
v___x_1759_ = lean_apply_7(v_next_965_, v_head_1741_, v___f_1746_, v_a_970_, v_a_971_, v_a_972_, v_a_973_, lean_box(0));
if (lean_ptr_tag(v___x_1759_) == 0)
{
lean_del_object(v___x_1744_);
lean_dec(v_tail_1742_);
lean_dec(v_head_1741_);
lean_dec(v_n_1574_);
lean_dec(v_acc_969_);
lean_dec(v_goals_966_);
lean_dec_ref(v_next_965_);
lean_dec(v_trace_964_);
lean_dec_ref(v_cfg_963_);
return v___x_1759_;
}
else
{
lean_object* v_a_1760_; uint8_t v___x_1761_; 
v_a_1760_ = lean_ctor_get(v___x_1759_, 0);
lean_inc(v_a_1760_);
v___x_1761_ = l_Lean_Exception_isInterrupt(v_a_1760_);
if (v___x_1761_ == 0)
{
uint8_t v___x_1762_; 
v___x_1762_ = l_Lean_Exception_isRuntime(v_a_1760_);
if (v___x_1762_ == 0)
{
lean_object* v___x_1763_; 
lean_dec_ref_known(v___x_1759_, 1);
lean_inc_ref(v_discharge_1165_);
lean_inc(v_a_973_);
lean_inc_ref(v_a_972_);
lean_inc(v_a_971_);
lean_inc_ref(v_a_970_);
lean_inc(v_head_1741_);
v___x_1763_ = lean_apply_6(v_discharge_1165_, v_head_1741_, v_a_970_, v_a_971_, v_a_972_, v_a_973_, lean_box(0));
if (lean_ptr_tag(v___x_1763_) == 0)
{
lean_object* v_a_1764_; 
v_a_1764_ = lean_ctor_get(v___x_1763_, 0);
lean_inc(v_a_1764_);
lean_dec_ref_known(v___x_1763_, 1);
if (!lean_is_scalar(v_a_1764_))
{
lean_object* v_val_1770_; lean_object* v___x_1771_; 
lean_del_object(v___x_1744_);
lean_dec(v_head_1741_);
v_val_1770_ = lean_ctor_get(v_a_1764_, 0);
lean_inc(v_val_1770_);
lean_dec_ref_known(v_a_1764_, 1);
v___x_1771_ = l_List_appendTR___redArg(v_val_1770_, v_tail_1742_);
v_n_967_ = v_n_1574_;
v_curr_968_ = v___x_1771_;
goto _start;
}
else
{
lean_object* v___x_1765_; lean_object* v___x_1767_; 
v___x_1765_ = lean_nat_add(v_n_1574_, v_one_1573_);
lean_dec(v_n_1574_);
if (v_isShared_1745_ == 0)
{
lean_ctor_set(v___x_1744_, 1, v_acc_969_);
v___x_1767_ = v___x_1744_;
goto v_reusejp_1766_;
}
else
{
lean_object* v_reuseFailAlloc_1769_; 
v_reuseFailAlloc_1769_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1769_, 0, v_head_1741_);
lean_ctor_set(v_reuseFailAlloc_1769_, 1, v_acc_969_);
v___x_1767_ = v_reuseFailAlloc_1769_;
goto v_reusejp_1766_;
}
v_reusejp_1766_:
{
v_n_967_ = v___x_1765_;
v_curr_968_ = v_tail_1742_;
v_acc_969_ = v___x_1767_;
goto _start;
}
}
}
else
{
lean_object* v_a_1773_; lean_object* v___x_1775_; uint8_t v_isShared_1776_; uint8_t v_isSharedCheck_1780_; 
lean_del_object(v___x_1744_);
lean_dec(v_tail_1742_);
lean_dec(v_head_1741_);
lean_dec(v_n_1574_);
lean_dec(v_acc_969_);
lean_dec(v_goals_966_);
lean_dec_ref(v_next_965_);
lean_dec(v_trace_964_);
lean_dec_ref(v_cfg_963_);
v_a_1773_ = lean_ctor_get(v___x_1763_, 0);
v_isSharedCheck_1780_ = !lean_is_exclusive(v___x_1763_);
if (v_isSharedCheck_1780_ == 0)
{
v___x_1775_ = v___x_1763_;
v_isShared_1776_ = v_isSharedCheck_1780_;
goto v_resetjp_1774_;
}
else
{
lean_inc(v_a_1773_);
lean_dec(v___x_1763_);
v___x_1775_ = lean_box(0);
v_isShared_1776_ = v_isSharedCheck_1780_;
goto v_resetjp_1774_;
}
v_resetjp_1774_:
{
lean_object* v___x_1778_; 
if (v_isShared_1776_ == 0)
{
v___x_1778_ = v___x_1775_;
goto v_reusejp_1777_;
}
else
{
lean_object* v_reuseFailAlloc_1779_; 
v_reuseFailAlloc_1779_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1779_, 0, v_a_1773_);
v___x_1778_ = v_reuseFailAlloc_1779_;
goto v_reusejp_1777_;
}
v_reusejp_1777_:
{
return v___x_1778_;
}
}
}
}
else
{
lean_del_object(v___x_1744_);
lean_dec(v_tail_1742_);
lean_dec(v_head_1741_);
lean_dec(v_n_1574_);
lean_dec(v_acc_969_);
lean_dec(v_goals_966_);
lean_dec_ref(v_next_965_);
lean_dec(v_trace_964_);
lean_dec_ref(v_cfg_963_);
return v___x_1759_;
}
}
else
{
lean_dec(v_a_1760_);
lean_del_object(v___x_1744_);
lean_dec(v_tail_1742_);
lean_dec(v_head_1741_);
lean_dec(v_n_1574_);
lean_dec(v_acc_969_);
lean_dec(v_goals_966_);
lean_dec_ref(v_next_965_);
lean_dec(v_trace_964_);
lean_dec_ref(v_cfg_963_);
return v___x_1759_;
}
}
}
else
{
lean_object* v___x_1781_; lean_object* v___x_1783_; 
lean_dec_ref(v___f_1746_);
v___x_1781_ = lean_nat_add(v_n_1574_, v_one_1573_);
lean_dec(v_n_1574_);
if (v_isShared_1745_ == 0)
{
lean_ctor_set(v___x_1744_, 1, v_acc_969_);
v___x_1783_ = v___x_1744_;
goto v_reusejp_1782_;
}
else
{
lean_object* v_reuseFailAlloc_1785_; 
v_reuseFailAlloc_1785_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1785_, 0, v_head_1741_);
lean_ctor_set(v_reuseFailAlloc_1785_, 1, v_acc_969_);
v___x_1783_ = v_reuseFailAlloc_1785_;
goto v_reusejp_1782_;
}
v_reusejp_1782_:
{
v_n_967_ = v___x_1781_;
v_curr_968_ = v_tail_1742_;
v_acc_969_ = v___x_1783_;
goto _start;
}
}
}
else
{
lean_object* v_a_1786_; lean_object* v___x_1788_; uint8_t v_isShared_1789_; uint8_t v_isSharedCheck_1793_; 
lean_dec_ref(v___f_1746_);
lean_del_object(v___x_1744_);
lean_dec(v_tail_1742_);
lean_dec(v_head_1741_);
lean_dec(v_n_1574_);
lean_dec(v_acc_969_);
lean_dec(v_goals_966_);
lean_dec_ref(v_next_965_);
lean_dec(v_trace_964_);
lean_dec_ref(v_cfg_963_);
v_a_1786_ = lean_ctor_get(v___x_1756_, 0);
v_isSharedCheck_1793_ = !lean_is_exclusive(v___x_1756_);
if (v_isSharedCheck_1793_ == 0)
{
v___x_1788_ = v___x_1756_;
v_isShared_1789_ = v_isSharedCheck_1793_;
goto v_resetjp_1787_;
}
else
{
lean_inc(v_a_1786_);
lean_dec(v___x_1756_);
v___x_1788_ = lean_box(0);
v_isShared_1789_ = v_isSharedCheck_1793_;
goto v_resetjp_1787_;
}
v_resetjp_1787_:
{
lean_object* v___x_1791_; 
if (v_isShared_1789_ == 0)
{
v___x_1791_ = v___x_1788_;
goto v_reusejp_1790_;
}
else
{
lean_object* v_reuseFailAlloc_1792_; 
v_reuseFailAlloc_1792_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1792_, 0, v_a_1786_);
v___x_1791_ = v_reuseFailAlloc_1792_;
goto v_reusejp_1790_;
}
v_reusejp_1790_:
{
return v___x_1791_;
}
}
}
}
else
{
lean_object* v_inheritedTraceOptions_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; uint8_t v___x_1798_; 
v_inheritedTraceOptions_1794_ = lean_ctor_get(v_toCold_1753_, 11);
v___x_1795_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__8));
v___x_1796_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_964_);
v___x_1797_ = l_Lean_Name_append(v___x_1796_, v_trace_964_);
v___x_1798_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1794_, v_options_1754_, v___x_1797_);
lean_dec(v___x_1797_);
if (v___x_1798_ == 0)
{
lean_object* v___x_1799_; uint8_t v___x_1800_; 
v___x_1799_ = l_Lean_trace_profiler;
v___x_1800_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_1754_, v___x_1799_);
if (v___x_1800_ == 0)
{
lean_object* v___x_1801_; 
lean_dec_ref(v___f_1748_);
lean_inc_ref(v_suspend_1164_);
lean_inc(v_a_973_);
lean_inc_ref(v_a_972_);
lean_inc(v_a_971_);
lean_inc_ref(v_a_970_);
lean_inc(v_head_1741_);
v___x_1801_ = lean_apply_6(v_suspend_1164_, v_head_1741_, v_a_970_, v_a_971_, v_a_972_, v_a_973_, lean_box(0));
if (lean_ptr_tag(v___x_1801_) == 0)
{
lean_object* v_a_1802_; uint8_t v___x_1803_; 
v_a_1802_ = lean_ctor_get(v___x_1801_, 0);
lean_inc(v_a_1802_);
lean_dec_ref_known(v___x_1801_, 1);
v___x_1803_ = lean_unbox(v_a_1802_);
lean_dec(v_a_1802_);
if (v___x_1803_ == 0)
{
lean_object* v___x_1804_; 
lean_inc_ref(v_next_965_);
lean_inc(v_a_973_);
lean_inc_ref(v_a_972_);
lean_inc(v_a_971_);
lean_inc_ref(v_a_970_);
lean_inc(v_head_1741_);
v___x_1804_ = lean_apply_7(v_next_965_, v_head_1741_, v___f_1746_, v_a_970_, v_a_971_, v_a_972_, v_a_973_, lean_box(0));
if (lean_ptr_tag(v___x_1804_) == 0)
{
lean_del_object(v___x_1744_);
lean_dec(v_tail_1742_);
lean_dec(v_head_1741_);
lean_dec(v_n_1574_);
lean_dec(v_acc_969_);
lean_dec(v_goals_966_);
lean_dec_ref(v_next_965_);
lean_dec(v_trace_964_);
lean_dec_ref(v_cfg_963_);
return v___x_1804_;
}
else
{
lean_object* v_a_1805_; uint8_t v___x_1806_; 
v_a_1805_ = lean_ctor_get(v___x_1804_, 0);
lean_inc(v_a_1805_);
v___x_1806_ = l_Lean_Exception_isInterrupt(v_a_1805_);
if (v___x_1806_ == 0)
{
uint8_t v___x_1807_; 
v___x_1807_ = l_Lean_Exception_isRuntime(v_a_1805_);
if (v___x_1807_ == 0)
{
lean_object* v___x_1808_; 
lean_dec_ref_known(v___x_1804_, 1);
lean_inc_ref(v_discharge_1165_);
lean_inc(v_a_973_);
lean_inc_ref(v_a_972_);
lean_inc(v_a_971_);
lean_inc_ref(v_a_970_);
lean_inc(v_head_1741_);
v___x_1808_ = lean_apply_6(v_discharge_1165_, v_head_1741_, v_a_970_, v_a_971_, v_a_972_, v_a_973_, lean_box(0));
if (lean_ptr_tag(v___x_1808_) == 0)
{
lean_object* v_a_1809_; 
v_a_1809_ = lean_ctor_get(v___x_1808_, 0);
lean_inc(v_a_1809_);
lean_dec_ref_known(v___x_1808_, 1);
if (!lean_is_scalar(v_a_1809_))
{
lean_object* v_val_1855_; lean_object* v___x_1856_; 
lean_del_object(v___x_1744_);
lean_dec(v_head_1741_);
v_val_1855_ = lean_ctor_get(v_a_1809_, 0);
lean_inc(v_val_1855_);
lean_dec_ref_known(v_a_1809_, 1);
v___x_1856_ = l_List_appendTR___redArg(v_val_1855_, v_tail_1742_);
if (v___x_1798_ == 0)
{
v_n_967_ = v_n_1574_;
v_curr_968_ = v___x_1856_;
goto _start;
}
else
{
lean_object* v___x_1858_; lean_object* v_a_1859_; lean_object* v___x_1860_; uint8_t v___x_1861_; 
v___x_1858_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_973_);
v_a_1859_ = lean_ctor_get(v___x_1858_, 0);
lean_inc(v_a_1859_);
lean_dec_ref(v___x_1858_);
v___x_1860_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1861_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_1754_, v___x_1860_);
if (v___x_1861_ == 0)
{
lean_object* v___x_1862_; lean_object* v___x_1863_; 
v___x_1862_ = lean_io_mono_nanos_now();
lean_inc(v_trace_964_);
v___x_1863_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_963_, v_trace_964_, v_next_965_, v_goals_966_, v_n_1574_, v___x_1856_, v_acc_969_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
if (lean_ptr_tag(v___x_1863_) == 0)
{
lean_object* v_a_1864_; lean_object* v___x_1866_; uint8_t v_isShared_1867_; uint8_t v_isSharedCheck_1871_; 
v_a_1864_ = lean_ctor_get(v___x_1863_, 0);
v_isSharedCheck_1871_ = !lean_is_exclusive(v___x_1863_);
if (v_isSharedCheck_1871_ == 0)
{
v___x_1866_ = v___x_1863_;
v_isShared_1867_ = v_isSharedCheck_1871_;
goto v_resetjp_1865_;
}
else
{
lean_inc(v_a_1864_);
lean_dec(v___x_1863_);
v___x_1866_ = lean_box(0);
v_isShared_1867_ = v_isSharedCheck_1871_;
goto v_resetjp_1865_;
}
v_resetjp_1865_:
{
lean_object* v___x_1869_; 
if (v_isShared_1867_ == 0)
{
lean_ctor_set_tag(v___x_1866_, 1);
v___x_1869_ = v___x_1866_;
goto v_reusejp_1868_;
}
else
{
lean_object* v_reuseFailAlloc_1870_; 
v_reuseFailAlloc_1870_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1870_, 0, v_a_1864_);
v___x_1869_ = v_reuseFailAlloc_1870_;
goto v_reusejp_1868_;
}
v_reusejp_1868_:
{
v___y_1210_ = v___x_1751_;
v___y_1211_ = v_options_1754_;
v___y_1212_ = v___x_1795_;
v___y_1213_ = v___x_1862_;
v___y_1214_ = v_a_1859_;
v___y_1215_ = v___x_1798_;
v_a_1216_ = v___x_1869_;
goto v___jp_1209_;
}
}
}
else
{
lean_object* v_a_1872_; lean_object* v___x_1874_; uint8_t v_isShared_1875_; uint8_t v_isSharedCheck_1879_; 
v_a_1872_ = lean_ctor_get(v___x_1863_, 0);
v_isSharedCheck_1879_ = !lean_is_exclusive(v___x_1863_);
if (v_isSharedCheck_1879_ == 0)
{
v___x_1874_ = v___x_1863_;
v_isShared_1875_ = v_isSharedCheck_1879_;
goto v_resetjp_1873_;
}
else
{
lean_inc(v_a_1872_);
lean_dec(v___x_1863_);
v___x_1874_ = lean_box(0);
v_isShared_1875_ = v_isSharedCheck_1879_;
goto v_resetjp_1873_;
}
v_resetjp_1873_:
{
lean_object* v___x_1877_; 
if (v_isShared_1875_ == 0)
{
lean_ctor_set_tag(v___x_1874_, 0);
v___x_1877_ = v___x_1874_;
goto v_reusejp_1876_;
}
else
{
lean_object* v_reuseFailAlloc_1878_; 
v_reuseFailAlloc_1878_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1878_, 0, v_a_1872_);
v___x_1877_ = v_reuseFailAlloc_1878_;
goto v_reusejp_1876_;
}
v_reusejp_1876_:
{
v___y_1210_ = v___x_1751_;
v___y_1211_ = v_options_1754_;
v___y_1212_ = v___x_1795_;
v___y_1213_ = v___x_1862_;
v___y_1214_ = v_a_1859_;
v___y_1215_ = v___x_1798_;
v_a_1216_ = v___x_1877_;
goto v___jp_1209_;
}
}
}
}
else
{
lean_object* v___x_1880_; lean_object* v___x_1881_; 
v___x_1880_ = lean_io_get_num_heartbeats();
lean_inc(v_trace_964_);
v___x_1881_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_963_, v_trace_964_, v_next_965_, v_goals_966_, v_n_1574_, v___x_1856_, v_acc_969_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
if (lean_ptr_tag(v___x_1881_) == 0)
{
lean_object* v_a_1882_; lean_object* v___x_1884_; uint8_t v_isShared_1885_; uint8_t v_isSharedCheck_1889_; 
v_a_1882_ = lean_ctor_get(v___x_1881_, 0);
v_isSharedCheck_1889_ = !lean_is_exclusive(v___x_1881_);
if (v_isSharedCheck_1889_ == 0)
{
v___x_1884_ = v___x_1881_;
v_isShared_1885_ = v_isSharedCheck_1889_;
goto v_resetjp_1883_;
}
else
{
lean_inc(v_a_1882_);
lean_dec(v___x_1881_);
v___x_1884_ = lean_box(0);
v_isShared_1885_ = v_isSharedCheck_1889_;
goto v_resetjp_1883_;
}
v_resetjp_1883_:
{
lean_object* v___x_1887_; 
if (v_isShared_1885_ == 0)
{
lean_ctor_set_tag(v___x_1884_, 1);
v___x_1887_ = v___x_1884_;
goto v_reusejp_1886_;
}
else
{
lean_object* v_reuseFailAlloc_1888_; 
v_reuseFailAlloc_1888_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1888_, 0, v_a_1882_);
v___x_1887_ = v_reuseFailAlloc_1888_;
goto v_reusejp_1886_;
}
v_reusejp_1886_:
{
v___y_1229_ = v___x_1751_;
v___y_1230_ = v_options_1754_;
v___y_1231_ = v___x_1795_;
v___y_1232_ = v_a_1859_;
v___y_1233_ = v___x_1798_;
v___y_1234_ = v___x_1880_;
v_a_1235_ = v___x_1887_;
goto v___jp_1228_;
}
}
}
else
{
lean_object* v_a_1890_; lean_object* v___x_1892_; uint8_t v_isShared_1893_; uint8_t v_isSharedCheck_1897_; 
v_a_1890_ = lean_ctor_get(v___x_1881_, 0);
v_isSharedCheck_1897_ = !lean_is_exclusive(v___x_1881_);
if (v_isSharedCheck_1897_ == 0)
{
v___x_1892_ = v___x_1881_;
v_isShared_1893_ = v_isSharedCheck_1897_;
goto v_resetjp_1891_;
}
else
{
lean_inc(v_a_1890_);
lean_dec(v___x_1881_);
v___x_1892_ = lean_box(0);
v_isShared_1893_ = v_isSharedCheck_1897_;
goto v_resetjp_1891_;
}
v_resetjp_1891_:
{
lean_object* v___x_1895_; 
if (v_isShared_1893_ == 0)
{
lean_ctor_set_tag(v___x_1892_, 0);
v___x_1895_ = v___x_1892_;
goto v_reusejp_1894_;
}
else
{
lean_object* v_reuseFailAlloc_1896_; 
v_reuseFailAlloc_1896_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1896_, 0, v_a_1890_);
v___x_1895_ = v_reuseFailAlloc_1896_;
goto v_reusejp_1894_;
}
v_reusejp_1894_:
{
v___y_1229_ = v___x_1751_;
v___y_1230_ = v_options_1754_;
v___y_1231_ = v___x_1795_;
v___y_1232_ = v_a_1859_;
v___y_1233_ = v___x_1798_;
v___y_1234_ = v___x_1880_;
v_a_1235_ = v___x_1895_;
goto v___jp_1228_;
}
}
}
}
}
}
else
{
lean_object* v___x_1810_; lean_object* v___x_1812_; 
v___x_1810_ = lean_nat_add(v_n_1574_, v_one_1573_);
lean_dec(v_n_1574_);
if (v_isShared_1745_ == 0)
{
lean_ctor_set(v___x_1744_, 1, v_acc_969_);
v___x_1812_ = v___x_1744_;
goto v_reusejp_1811_;
}
else
{
lean_object* v_reuseFailAlloc_1854_; 
v_reuseFailAlloc_1854_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1854_, 0, v_head_1741_);
lean_ctor_set(v_reuseFailAlloc_1854_, 1, v_acc_969_);
v___x_1812_ = v_reuseFailAlloc_1854_;
goto v_reusejp_1811_;
}
v_reusejp_1811_:
{
if (v___x_1798_ == 0)
{
v_n_967_ = v___x_1810_;
v_curr_968_ = v_tail_1742_;
v_acc_969_ = v___x_1812_;
goto _start;
}
else
{
lean_object* v___x_1814_; lean_object* v_a_1815_; lean_object* v___x_1816_; uint8_t v___x_1817_; 
v___x_1814_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_973_);
v_a_1815_ = lean_ctor_get(v___x_1814_, 0);
lean_inc(v_a_1815_);
lean_dec_ref(v___x_1814_);
v___x_1816_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1817_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_1754_, v___x_1816_);
if (v___x_1817_ == 0)
{
lean_object* v___x_1818_; lean_object* v___x_1819_; 
v___x_1818_ = lean_io_mono_nanos_now();
lean_inc(v_trace_964_);
v___x_1819_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_963_, v_trace_964_, v_next_965_, v_goals_966_, v___x_1810_, v_tail_1742_, v___x_1812_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
if (lean_ptr_tag(v___x_1819_) == 0)
{
lean_object* v_a_1820_; lean_object* v___x_1822_; uint8_t v_isShared_1823_; uint8_t v_isSharedCheck_1827_; 
v_a_1820_ = lean_ctor_get(v___x_1819_, 0);
v_isSharedCheck_1827_ = !lean_is_exclusive(v___x_1819_);
if (v_isSharedCheck_1827_ == 0)
{
v___x_1822_ = v___x_1819_;
v_isShared_1823_ = v_isSharedCheck_1827_;
goto v_resetjp_1821_;
}
else
{
lean_inc(v_a_1820_);
lean_dec(v___x_1819_);
v___x_1822_ = lean_box(0);
v_isShared_1823_ = v_isSharedCheck_1827_;
goto v_resetjp_1821_;
}
v_resetjp_1821_:
{
lean_object* v___x_1825_; 
if (v_isShared_1823_ == 0)
{
lean_ctor_set_tag(v___x_1822_, 1);
v___x_1825_ = v___x_1822_;
goto v_reusejp_1824_;
}
else
{
lean_object* v_reuseFailAlloc_1826_; 
v_reuseFailAlloc_1826_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1826_, 0, v_a_1820_);
v___x_1825_ = v_reuseFailAlloc_1826_;
goto v_reusejp_1824_;
}
v_reusejp_1824_:
{
v___y_1520_ = v___x_1751_;
v___y_1521_ = v___x_1798_;
v___y_1522_ = v_options_1754_;
v___y_1523_ = v___x_1795_;
v___y_1524_ = v_a_1815_;
v___y_1525_ = v___x_1818_;
v_a_1526_ = v___x_1825_;
goto v___jp_1519_;
}
}
}
else
{
lean_object* v_a_1828_; lean_object* v___x_1830_; uint8_t v_isShared_1831_; uint8_t v_isSharedCheck_1835_; 
v_a_1828_ = lean_ctor_get(v___x_1819_, 0);
v_isSharedCheck_1835_ = !lean_is_exclusive(v___x_1819_);
if (v_isSharedCheck_1835_ == 0)
{
v___x_1830_ = v___x_1819_;
v_isShared_1831_ = v_isSharedCheck_1835_;
goto v_resetjp_1829_;
}
else
{
lean_inc(v_a_1828_);
lean_dec(v___x_1819_);
v___x_1830_ = lean_box(0);
v_isShared_1831_ = v_isSharedCheck_1835_;
goto v_resetjp_1829_;
}
v_resetjp_1829_:
{
lean_object* v___x_1833_; 
if (v_isShared_1831_ == 0)
{
lean_ctor_set_tag(v___x_1830_, 0);
v___x_1833_ = v___x_1830_;
goto v_reusejp_1832_;
}
else
{
lean_object* v_reuseFailAlloc_1834_; 
v_reuseFailAlloc_1834_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1834_, 0, v_a_1828_);
v___x_1833_ = v_reuseFailAlloc_1834_;
goto v_reusejp_1832_;
}
v_reusejp_1832_:
{
v___y_1520_ = v___x_1751_;
v___y_1521_ = v___x_1798_;
v___y_1522_ = v_options_1754_;
v___y_1523_ = v___x_1795_;
v___y_1524_ = v_a_1815_;
v___y_1525_ = v___x_1818_;
v_a_1526_ = v___x_1833_;
goto v___jp_1519_;
}
}
}
}
else
{
lean_object* v___x_1836_; lean_object* v___x_1837_; 
v___x_1836_ = lean_io_get_num_heartbeats();
lean_inc(v_trace_964_);
v___x_1837_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_963_, v_trace_964_, v_next_965_, v_goals_966_, v___x_1810_, v_tail_1742_, v___x_1812_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
if (lean_ptr_tag(v___x_1837_) == 0)
{
lean_object* v_a_1838_; lean_object* v___x_1840_; uint8_t v_isShared_1841_; uint8_t v_isSharedCheck_1845_; 
v_a_1838_ = lean_ctor_get(v___x_1837_, 0);
v_isSharedCheck_1845_ = !lean_is_exclusive(v___x_1837_);
if (v_isSharedCheck_1845_ == 0)
{
v___x_1840_ = v___x_1837_;
v_isShared_1841_ = v_isSharedCheck_1845_;
goto v_resetjp_1839_;
}
else
{
lean_inc(v_a_1838_);
lean_dec(v___x_1837_);
v___x_1840_ = lean_box(0);
v_isShared_1841_ = v_isSharedCheck_1845_;
goto v_resetjp_1839_;
}
v_resetjp_1839_:
{
lean_object* v___x_1843_; 
if (v_isShared_1841_ == 0)
{
lean_ctor_set_tag(v___x_1840_, 1);
v___x_1843_ = v___x_1840_;
goto v_reusejp_1842_;
}
else
{
lean_object* v_reuseFailAlloc_1844_; 
v_reuseFailAlloc_1844_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1844_, 0, v_a_1838_);
v___x_1843_ = v_reuseFailAlloc_1844_;
goto v_reusejp_1842_;
}
v_reusejp_1842_:
{
v___y_1504_ = v___x_1751_;
v___y_1505_ = v___x_1798_;
v___y_1506_ = v_options_1754_;
v___y_1507_ = v___x_1795_;
v___y_1508_ = v_a_1815_;
v___y_1509_ = v___x_1836_;
v_a_1510_ = v___x_1843_;
goto v___jp_1503_;
}
}
}
else
{
lean_object* v_a_1846_; lean_object* v___x_1848_; uint8_t v_isShared_1849_; uint8_t v_isSharedCheck_1853_; 
v_a_1846_ = lean_ctor_get(v___x_1837_, 0);
v_isSharedCheck_1853_ = !lean_is_exclusive(v___x_1837_);
if (v_isSharedCheck_1853_ == 0)
{
v___x_1848_ = v___x_1837_;
v_isShared_1849_ = v_isSharedCheck_1853_;
goto v_resetjp_1847_;
}
else
{
lean_inc(v_a_1846_);
lean_dec(v___x_1837_);
v___x_1848_ = lean_box(0);
v_isShared_1849_ = v_isSharedCheck_1853_;
goto v_resetjp_1847_;
}
v_resetjp_1847_:
{
lean_object* v___x_1851_; 
if (v_isShared_1849_ == 0)
{
lean_ctor_set_tag(v___x_1848_, 0);
v___x_1851_ = v___x_1848_;
goto v_reusejp_1850_;
}
else
{
lean_object* v_reuseFailAlloc_1852_; 
v_reuseFailAlloc_1852_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1852_, 0, v_a_1846_);
v___x_1851_ = v_reuseFailAlloc_1852_;
goto v_reusejp_1850_;
}
v_reusejp_1850_:
{
v___y_1504_ = v___x_1751_;
v___y_1505_ = v___x_1798_;
v___y_1506_ = v_options_1754_;
v___y_1507_ = v___x_1795_;
v___y_1508_ = v_a_1815_;
v___y_1509_ = v___x_1836_;
v_a_1510_ = v___x_1851_;
goto v___jp_1503_;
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
lean_object* v_a_1898_; lean_object* v___x_1900_; uint8_t v_isShared_1901_; uint8_t v_isSharedCheck_1905_; 
lean_del_object(v___x_1744_);
lean_dec(v_tail_1742_);
lean_dec(v_head_1741_);
lean_dec(v_n_1574_);
lean_dec(v_acc_969_);
lean_dec(v_goals_966_);
lean_dec_ref(v_next_965_);
lean_dec(v_trace_964_);
lean_dec_ref(v_cfg_963_);
v_a_1898_ = lean_ctor_get(v___x_1808_, 0);
v_isSharedCheck_1905_ = !lean_is_exclusive(v___x_1808_);
if (v_isSharedCheck_1905_ == 0)
{
v___x_1900_ = v___x_1808_;
v_isShared_1901_ = v_isSharedCheck_1905_;
goto v_resetjp_1899_;
}
else
{
lean_inc(v_a_1898_);
lean_dec(v___x_1808_);
v___x_1900_ = lean_box(0);
v_isShared_1901_ = v_isSharedCheck_1905_;
goto v_resetjp_1899_;
}
v_resetjp_1899_:
{
lean_object* v___x_1903_; 
if (v_isShared_1901_ == 0)
{
v___x_1903_ = v___x_1900_;
goto v_reusejp_1902_;
}
else
{
lean_object* v_reuseFailAlloc_1904_; 
v_reuseFailAlloc_1904_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1904_, 0, v_a_1898_);
v___x_1903_ = v_reuseFailAlloc_1904_;
goto v_reusejp_1902_;
}
v_reusejp_1902_:
{
return v___x_1903_;
}
}
}
}
else
{
lean_del_object(v___x_1744_);
lean_dec(v_tail_1742_);
lean_dec(v_head_1741_);
lean_dec(v_n_1574_);
lean_dec(v_acc_969_);
lean_dec(v_goals_966_);
lean_dec_ref(v_next_965_);
lean_dec(v_trace_964_);
lean_dec_ref(v_cfg_963_);
return v___x_1804_;
}
}
else
{
lean_dec(v_a_1805_);
lean_del_object(v___x_1744_);
lean_dec(v_tail_1742_);
lean_dec(v_head_1741_);
lean_dec(v_n_1574_);
lean_dec(v_acc_969_);
lean_dec(v_goals_966_);
lean_dec_ref(v_next_965_);
lean_dec(v_trace_964_);
lean_dec_ref(v_cfg_963_);
return v___x_1804_;
}
}
}
else
{
lean_object* v___x_1906_; lean_object* v___x_1908_; 
lean_dec_ref(v___f_1746_);
v___x_1906_ = lean_nat_add(v_n_1574_, v_one_1573_);
lean_dec(v_n_1574_);
if (v_isShared_1745_ == 0)
{
lean_ctor_set(v___x_1744_, 1, v_acc_969_);
v___x_1908_ = v___x_1744_;
goto v_reusejp_1907_;
}
else
{
lean_object* v_reuseFailAlloc_1950_; 
v_reuseFailAlloc_1950_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1950_, 0, v_head_1741_);
lean_ctor_set(v_reuseFailAlloc_1950_, 1, v_acc_969_);
v___x_1908_ = v_reuseFailAlloc_1950_;
goto v_reusejp_1907_;
}
v_reusejp_1907_:
{
if (v___x_1798_ == 0)
{
v_n_967_ = v___x_1906_;
v_curr_968_ = v_tail_1742_;
v_acc_969_ = v___x_1908_;
goto _start;
}
else
{
lean_object* v___x_1910_; lean_object* v_a_1911_; lean_object* v___x_1912_; uint8_t v___x_1913_; 
v___x_1910_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_973_);
v_a_1911_ = lean_ctor_get(v___x_1910_, 0);
lean_inc(v_a_1911_);
lean_dec_ref(v___x_1910_);
v___x_1912_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1913_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_1754_, v___x_1912_);
if (v___x_1913_ == 0)
{
lean_object* v___x_1914_; lean_object* v___x_1915_; 
v___x_1914_ = lean_io_mono_nanos_now();
lean_inc(v_trace_964_);
v___x_1915_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_963_, v_trace_964_, v_next_965_, v_goals_966_, v___x_1906_, v_tail_1742_, v___x_1908_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
if (lean_ptr_tag(v___x_1915_) == 0)
{
lean_object* v_a_1916_; lean_object* v___x_1918_; uint8_t v_isShared_1919_; uint8_t v_isSharedCheck_1923_; 
v_a_1916_ = lean_ctor_get(v___x_1915_, 0);
v_isSharedCheck_1923_ = !lean_is_exclusive(v___x_1915_);
if (v_isSharedCheck_1923_ == 0)
{
v___x_1918_ = v___x_1915_;
v_isShared_1919_ = v_isSharedCheck_1923_;
goto v_resetjp_1917_;
}
else
{
lean_inc(v_a_1916_);
lean_dec(v___x_1915_);
v___x_1918_ = lean_box(0);
v_isShared_1919_ = v_isSharedCheck_1923_;
goto v_resetjp_1917_;
}
v_resetjp_1917_:
{
lean_object* v___x_1921_; 
if (v_isShared_1919_ == 0)
{
lean_ctor_set_tag(v___x_1918_, 1);
v___x_1921_ = v___x_1918_;
goto v_reusejp_1920_;
}
else
{
lean_object* v_reuseFailAlloc_1922_; 
v_reuseFailAlloc_1922_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1922_, 0, v_a_1916_);
v___x_1921_ = v_reuseFailAlloc_1922_;
goto v_reusejp_1920_;
}
v_reusejp_1920_:
{
v___y_1539_ = v___x_1751_;
v___y_1540_ = v___x_1914_;
v___y_1541_ = v_a_1911_;
v___y_1542_ = v_options_1754_;
v___y_1543_ = v___x_1795_;
v___y_1544_ = v___x_1798_;
v_a_1545_ = v___x_1921_;
goto v___jp_1538_;
}
}
}
else
{
lean_object* v_a_1924_; lean_object* v___x_1926_; uint8_t v_isShared_1927_; uint8_t v_isSharedCheck_1931_; 
v_a_1924_ = lean_ctor_get(v___x_1915_, 0);
v_isSharedCheck_1931_ = !lean_is_exclusive(v___x_1915_);
if (v_isSharedCheck_1931_ == 0)
{
v___x_1926_ = v___x_1915_;
v_isShared_1927_ = v_isSharedCheck_1931_;
goto v_resetjp_1925_;
}
else
{
lean_inc(v_a_1924_);
lean_dec(v___x_1915_);
v___x_1926_ = lean_box(0);
v_isShared_1927_ = v_isSharedCheck_1931_;
goto v_resetjp_1925_;
}
v_resetjp_1925_:
{
lean_object* v___x_1929_; 
if (v_isShared_1927_ == 0)
{
lean_ctor_set_tag(v___x_1926_, 0);
v___x_1929_ = v___x_1926_;
goto v_reusejp_1928_;
}
else
{
lean_object* v_reuseFailAlloc_1930_; 
v_reuseFailAlloc_1930_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1930_, 0, v_a_1924_);
v___x_1929_ = v_reuseFailAlloc_1930_;
goto v_reusejp_1928_;
}
v_reusejp_1928_:
{
v___y_1539_ = v___x_1751_;
v___y_1540_ = v___x_1914_;
v___y_1541_ = v_a_1911_;
v___y_1542_ = v_options_1754_;
v___y_1543_ = v___x_1795_;
v___y_1544_ = v___x_1798_;
v_a_1545_ = v___x_1929_;
goto v___jp_1538_;
}
}
}
}
else
{
lean_object* v___x_1932_; lean_object* v___x_1933_; 
v___x_1932_ = lean_io_get_num_heartbeats();
lean_inc(v_trace_964_);
v___x_1933_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_963_, v_trace_964_, v_next_965_, v_goals_966_, v___x_1906_, v_tail_1742_, v___x_1908_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
if (lean_ptr_tag(v___x_1933_) == 0)
{
lean_object* v_a_1934_; lean_object* v___x_1936_; uint8_t v_isShared_1937_; uint8_t v_isSharedCheck_1941_; 
v_a_1934_ = lean_ctor_get(v___x_1933_, 0);
v_isSharedCheck_1941_ = !lean_is_exclusive(v___x_1933_);
if (v_isSharedCheck_1941_ == 0)
{
v___x_1936_ = v___x_1933_;
v_isShared_1937_ = v_isSharedCheck_1941_;
goto v_resetjp_1935_;
}
else
{
lean_inc(v_a_1934_);
lean_dec(v___x_1933_);
v___x_1936_ = lean_box(0);
v_isShared_1937_ = v_isSharedCheck_1941_;
goto v_resetjp_1935_;
}
v_resetjp_1935_:
{
lean_object* v___x_1939_; 
if (v_isShared_1937_ == 0)
{
lean_ctor_set_tag(v___x_1936_, 1);
v___x_1939_ = v___x_1936_;
goto v_reusejp_1938_;
}
else
{
lean_object* v_reuseFailAlloc_1940_; 
v_reuseFailAlloc_1940_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1940_, 0, v_a_1934_);
v___x_1939_ = v_reuseFailAlloc_1940_;
goto v_reusejp_1938_;
}
v_reusejp_1938_:
{
v___y_1558_ = v___x_1751_;
v___y_1559_ = v_a_1911_;
v___y_1560_ = v_options_1754_;
v___y_1561_ = v___x_1795_;
v___y_1562_ = v___x_1798_;
v___y_1563_ = v___x_1932_;
v_a_1564_ = v___x_1939_;
goto v___jp_1557_;
}
}
}
else
{
lean_object* v_a_1942_; lean_object* v___x_1944_; uint8_t v_isShared_1945_; uint8_t v_isSharedCheck_1949_; 
v_a_1942_ = lean_ctor_get(v___x_1933_, 0);
v_isSharedCheck_1949_ = !lean_is_exclusive(v___x_1933_);
if (v_isSharedCheck_1949_ == 0)
{
v___x_1944_ = v___x_1933_;
v_isShared_1945_ = v_isSharedCheck_1949_;
goto v_resetjp_1943_;
}
else
{
lean_inc(v_a_1942_);
lean_dec(v___x_1933_);
v___x_1944_ = lean_box(0);
v_isShared_1945_ = v_isSharedCheck_1949_;
goto v_resetjp_1943_;
}
v_resetjp_1943_:
{
lean_object* v___x_1947_; 
if (v_isShared_1945_ == 0)
{
lean_ctor_set_tag(v___x_1944_, 0);
v___x_1947_ = v___x_1944_;
goto v_reusejp_1946_;
}
else
{
lean_object* v_reuseFailAlloc_1948_; 
v_reuseFailAlloc_1948_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1948_, 0, v_a_1942_);
v___x_1947_ = v_reuseFailAlloc_1948_;
goto v_reusejp_1946_;
}
v_reusejp_1946_:
{
v___y_1558_ = v___x_1751_;
v___y_1559_ = v_a_1911_;
v___y_1560_ = v_options_1754_;
v___y_1561_ = v___x_1795_;
v___y_1562_ = v___x_1798_;
v___y_1563_ = v___x_1932_;
v_a_1564_ = v___x_1947_;
goto v___jp_1557_;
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
lean_object* v_a_1951_; lean_object* v___x_1953_; uint8_t v_isShared_1954_; uint8_t v_isSharedCheck_1958_; 
lean_dec_ref(v___f_1746_);
lean_del_object(v___x_1744_);
lean_dec(v_tail_1742_);
lean_dec(v_head_1741_);
lean_dec(v_n_1574_);
lean_dec(v_acc_969_);
lean_dec(v_goals_966_);
lean_dec_ref(v_next_965_);
lean_dec(v_trace_964_);
lean_dec_ref(v_cfg_963_);
v_a_1951_ = lean_ctor_get(v___x_1801_, 0);
v_isSharedCheck_1958_ = !lean_is_exclusive(v___x_1801_);
if (v_isSharedCheck_1958_ == 0)
{
v___x_1953_ = v___x_1801_;
v_isShared_1954_ = v_isSharedCheck_1958_;
goto v_resetjp_1952_;
}
else
{
lean_inc(v_a_1951_);
lean_dec(v___x_1801_);
v___x_1953_ = lean_box(0);
v_isShared_1954_ = v_isSharedCheck_1958_;
goto v_resetjp_1952_;
}
v_resetjp_1952_:
{
lean_object* v___x_1956_; 
if (v_isShared_1954_ == 0)
{
v___x_1956_ = v___x_1953_;
goto v_reusejp_1955_;
}
else
{
lean_object* v_reuseFailAlloc_1957_; 
v_reuseFailAlloc_1957_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1957_, 0, v_a_1951_);
v___x_1956_ = v_reuseFailAlloc_1957_;
goto v_reusejp_1955_;
}
v_reusejp_1955_:
{
return v___x_1956_;
}
}
}
}
else
{
lean_del_object(v___x_1744_);
lean_inc_ref(v_discharge_1165_);
lean_inc_ref(v_suspend_1164_);
lean_inc_ref(v___f_1746_);
v___y_1636_ = v___x_1751_;
v___y_1637_ = v___x_1798_;
v___y_1638_ = v___x_1795_;
v___y_1639_ = v___f_1746_;
v___y_1640_ = v_head_1741_;
v___y_1641_ = v_suspend_1164_;
v___y_1642_ = v___f_1746_;
v___y_1643_ = v___f_1748_;
v___y_1644_ = v_tail_1742_;
v___y_1645_ = v_inheritedTraceOptions_1794_;
v___y_1646_ = v_discharge_1165_;
v___y_1647_ = v_options_1754_;
goto v___jp_1635_;
}
}
else
{
lean_del_object(v___x_1744_);
lean_inc_ref(v_discharge_1165_);
lean_inc_ref(v_suspend_1164_);
lean_inc_ref(v___f_1746_);
v___y_1636_ = v___x_1751_;
v___y_1637_ = v___x_1798_;
v___y_1638_ = v___x_1795_;
v___y_1639_ = v___f_1746_;
v___y_1640_ = v_head_1741_;
v___y_1641_ = v_suspend_1164_;
v___y_1642_ = v___f_1746_;
v___y_1643_ = v___f_1748_;
v___y_1644_ = v_tail_1742_;
v___y_1645_ = v_inheritedTraceOptions_1794_;
v___y_1646_ = v_discharge_1165_;
v___y_1647_ = v_options_1754_;
goto v___jp_1635_;
}
}
}
else
{
lean_object* v_toCold_1959_; lean_object* v_options_1960_; lean_object* v_inheritedTraceOptions_1961_; uint8_t v_hasTrace_1962_; lean_object* v___x_1963_; 
lean_dec_ref(v___f_1748_);
lean_dec_ref(v___f_1746_);
lean_del_object(v___x_1744_);
lean_dec(v_head_1741_);
v_toCold_1959_ = lean_ctor_get(v_a_972_, 0);
v_options_1960_ = lean_ctor_get(v_toCold_1959_, 2);
v_inheritedTraceOptions_1961_ = lean_ctor_get(v_toCold_1959_, 11);
v_hasTrace_1962_ = lean_ctor_get_uint8(v_options_1960_, sizeof(void*)*1);
v___x_1963_ = lean_nat_add(v_n_1574_, v_one_1573_);
lean_dec(v_n_1574_);
if (v_hasTrace_1962_ == 0)
{
lean_dec_ref(v___f_1747_);
v_n_967_ = v___x_1963_;
v_curr_968_ = v_tail_1742_;
goto _start;
}
else
{
lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; uint8_t v___x_1968_; 
v___x_1965_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__8));
v___x_1966_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_964_);
v___x_1967_ = l_Lean_Name_append(v___x_1966_, v_trace_964_);
v___x_1968_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1961_, v_options_1960_, v___x_1967_);
lean_dec(v___x_1967_);
if (v___x_1968_ == 0)
{
lean_object* v___x_1969_; uint8_t v___x_1970_; 
v___x_1969_ = l_Lean_trace_profiler;
v___x_1970_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_1960_, v___x_1969_);
if (v___x_1970_ == 0)
{
lean_dec_ref(v___f_1747_);
v_n_967_ = v___x_1963_;
v_curr_968_ = v_tail_1742_;
goto _start;
}
else
{
v___y_1013_ = v___x_1751_;
v___y_1014_ = v___x_1965_;
v___y_1015_ = v___f_1747_;
v___y_1016_ = v_tail_1742_;
v___y_1017_ = v___x_1968_;
v___y_1018_ = v_options_1960_;
v___y_1019_ = v___x_1963_;
goto v___jp_1012_;
}
}
else
{
v___y_1013_ = v___x_1751_;
v___y_1014_ = v___x_1965_;
v___y_1015_ = v___f_1747_;
v___y_1016_ = v_tail_1742_;
v___y_1017_ = v___x_1968_;
v___y_1018_ = v_options_1960_;
v___y_1019_ = v___x_1963_;
goto v___jp_1012_;
}
}
}
}
}
else
{
lean_object* v_toCold_1728_; lean_object* v_options_1729_; lean_object* v_inheritedTraceOptions_1730_; uint8_t v_hasTrace_1731_; lean_object* v___x_1732_; 
lean_dec(v_n_1574_);
lean_dec(v_goals_966_);
lean_dec_ref(v_next_965_);
lean_dec_ref(v_cfg_963_);
v_toCold_1728_ = lean_ctor_get(v_a_972_, 0);
v_options_1729_ = lean_ctor_get(v_toCold_1728_, 2);
v_inheritedTraceOptions_1730_ = lean_ctor_get(v_toCold_1728_, 11);
v_hasTrace_1731_ = lean_ctor_get_uint8(v_options_1729_, sizeof(void*)*1);
v___x_1732_ = l_List_reverse___redArg(v_acc_969_);
if (v_hasTrace_1731_ == 0)
{
lean_object* v___x_1733_; 
lean_dec(v_trace_964_);
v___x_1733_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1733_, 0, v___x_1732_);
return v___x_1733_;
}
else
{
lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; uint8_t v___x_1737_; 
v___x_1734_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__8));
v___x_1735_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_964_);
v___x_1736_ = l_Lean_Name_append(v___x_1735_, v_trace_964_);
v___x_1737_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1730_, v_options_1729_, v___x_1736_);
lean_dec(v___x_1736_);
if (v___x_1737_ == 0)
{
lean_object* v___x_1738_; uint8_t v___x_1739_; 
v___x_1738_ = l_Lean_trace_profiler;
v___x_1739_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_1729_, v___x_1738_);
if (v___x_1739_ == 0)
{
lean_object* v___x_1740_; 
lean_dec(v_trace_964_);
v___x_1740_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1740_, 0, v___x_1732_);
return v___x_1740_;
}
else
{
v___y_1168_ = v___x_1737_;
v___y_1169_ = v_hasTrace_1731_;
v___y_1170_ = v___x_1734_;
v___y_1171_ = v___x_1732_;
v___y_1172_ = v_options_1729_;
goto v___jp_1167_;
}
}
else
{
v___y_1168_ = v___x_1737_;
v___y_1169_ = v_hasTrace_1731_;
v___y_1170_ = v___x_1734_;
v___y_1171_ = v___x_1732_;
v___y_1172_ = v_options_1729_;
goto v___jp_1167_;
}
}
}
}
}
v___jp_1975_:
{
if (lean_ptr_tag(v___y_1976_) == 0)
{
lean_object* v_a_1977_; 
v_a_1977_ = lean_ctor_get(v___y_1976_, 0);
lean_inc(v_a_1977_);
lean_dec_ref_known(v___y_1976_, 1);
v_a_1727_ = v_a_1977_;
goto v___jp_1726_;
}
else
{
lean_object* v_a_1978_; lean_object* v___x_1980_; uint8_t v_isShared_1981_; uint8_t v_isSharedCheck_1985_; 
lean_dec(v_n_1574_);
lean_dec(v_acc_969_);
lean_dec(v_curr_968_);
lean_dec(v_goals_966_);
lean_dec_ref(v_next_965_);
lean_dec(v_trace_964_);
lean_dec_ref(v_cfg_963_);
v_a_1978_ = lean_ctor_get(v___y_1976_, 0);
v_isSharedCheck_1985_ = !lean_is_exclusive(v___y_1976_);
if (v_isSharedCheck_1985_ == 0)
{
v___x_1980_ = v___y_1976_;
v_isShared_1981_ = v_isSharedCheck_1985_;
goto v_resetjp_1979_;
}
else
{
lean_inc(v_a_1978_);
lean_dec(v___y_1976_);
v___x_1980_ = lean_box(0);
v_isShared_1981_ = v_isSharedCheck_1985_;
goto v_resetjp_1979_;
}
v_resetjp_1979_:
{
lean_object* v___x_1983_; 
if (v_isShared_1981_ == 0)
{
v___x_1983_ = v___x_1980_;
goto v_reusejp_1982_;
}
else
{
lean_object* v_reuseFailAlloc_1984_; 
v_reuseFailAlloc_1984_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1984_, 0, v_a_1978_);
v___x_1983_ = v_reuseFailAlloc_1984_;
goto v_reusejp_1982_;
}
v_reusejp_1982_:
{
return v___x_1983_;
}
}
}
}
}
v___jp_975_:
{
lean_object* v___x_984_; double v___x_985_; double v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; 
v___x_984_ = lean_io_get_num_heartbeats();
v___x_985_ = lean_float_of_nat(v___y_978_);
lean_dec(v___y_978_);
v___x_986_ = lean_float_of_nat(v___x_984_);
lean_dec(v___x_984_);
v___x_987_ = lean_box_float(v___x_985_);
v___x_988_ = lean_box_float(v___x_986_);
v___x_989_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_989_, 0, v___x_987_);
lean_ctor_set(v___x_989_, 1, v___x_988_);
v___x_990_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_990_, 0, v_a_983_);
lean_ctor_set(v___x_990_, 1, v___x_989_);
lean_inc_ref(v___y_976_);
v___x_991_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_964_, v___y_977_, v___y_976_, v___y_982_, v___y_981_, v___y_980_, v___y_979_, v___x_990_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
return v___x_991_;
}
v___jp_992_:
{
lean_object* v___x_1001_; double v___x_1002_; double v___x_1003_; double v___x_1004_; double v___x_1005_; double v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; 
v___x_1001_ = lean_io_mono_nanos_now();
v___x_1002_ = lean_float_of_nat(v___y_995_);
lean_dec(v___y_995_);
v___x_1003_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1004_ = lean_float_div(v___x_1002_, v___x_1003_);
v___x_1005_ = lean_float_of_nat(v___x_1001_);
lean_dec(v___x_1001_);
v___x_1006_ = lean_float_div(v___x_1005_, v___x_1003_);
v___x_1007_ = lean_box_float(v___x_1004_);
v___x_1008_ = lean_box_float(v___x_1006_);
v___x_1009_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1009_, 0, v___x_1007_);
lean_ctor_set(v___x_1009_, 1, v___x_1008_);
v___x_1010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1010_, 0, v_a_1000_);
lean_ctor_set(v___x_1010_, 1, v___x_1009_);
lean_inc_ref(v___y_993_);
v___x_1011_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_964_, v___y_994_, v___y_993_, v___y_999_, v___y_998_, v___y_997_, v___y_996_, v___x_1010_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
return v___x_1011_;
}
v___jp_1012_:
{
lean_object* v___x_1020_; lean_object* v_a_1021_; lean_object* v___x_1022_; uint8_t v___x_1023_; 
v___x_1020_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_973_);
v_a_1021_ = lean_ctor_get(v___x_1020_, 0);
lean_inc(v_a_1021_);
lean_dec_ref(v___x_1020_);
v___x_1022_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1023_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v___y_1018_, v___x_1022_);
if (v___x_1023_ == 0)
{
lean_object* v___x_1024_; lean_object* v___x_1025_; 
v___x_1024_ = lean_io_mono_nanos_now();
lean_inc(v_trace_964_);
v___x_1025_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_963_, v_trace_964_, v_next_965_, v_goals_966_, v___y_1019_, v___y_1016_, v_acc_969_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
if (lean_ptr_tag(v___x_1025_) == 0)
{
lean_object* v_a_1026_; lean_object* v___x_1028_; uint8_t v_isShared_1029_; uint8_t v_isSharedCheck_1033_; 
v_a_1026_ = lean_ctor_get(v___x_1025_, 0);
v_isSharedCheck_1033_ = !lean_is_exclusive(v___x_1025_);
if (v_isSharedCheck_1033_ == 0)
{
v___x_1028_ = v___x_1025_;
v_isShared_1029_ = v_isSharedCheck_1033_;
goto v_resetjp_1027_;
}
else
{
lean_inc(v_a_1026_);
lean_dec(v___x_1025_);
v___x_1028_ = lean_box(0);
v_isShared_1029_ = v_isSharedCheck_1033_;
goto v_resetjp_1027_;
}
v_resetjp_1027_:
{
lean_object* v___x_1031_; 
if (v_isShared_1029_ == 0)
{
lean_ctor_set_tag(v___x_1028_, 1);
v___x_1031_ = v___x_1028_;
goto v_reusejp_1030_;
}
else
{
lean_object* v_reuseFailAlloc_1032_; 
v_reuseFailAlloc_1032_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1032_, 0, v_a_1026_);
v___x_1031_ = v_reuseFailAlloc_1032_;
goto v_reusejp_1030_;
}
v_reusejp_1030_:
{
v___y_993_ = v___y_1014_;
v___y_994_ = v___y_1013_;
v___y_995_ = v___x_1024_;
v___y_996_ = v___y_1015_;
v___y_997_ = v_a_1021_;
v___y_998_ = v___y_1017_;
v___y_999_ = v___y_1018_;
v_a_1000_ = v___x_1031_;
goto v___jp_992_;
}
}
}
else
{
lean_object* v_a_1034_; lean_object* v___x_1036_; uint8_t v_isShared_1037_; uint8_t v_isSharedCheck_1041_; 
v_a_1034_ = lean_ctor_get(v___x_1025_, 0);
v_isSharedCheck_1041_ = !lean_is_exclusive(v___x_1025_);
if (v_isSharedCheck_1041_ == 0)
{
v___x_1036_ = v___x_1025_;
v_isShared_1037_ = v_isSharedCheck_1041_;
goto v_resetjp_1035_;
}
else
{
lean_inc(v_a_1034_);
lean_dec(v___x_1025_);
v___x_1036_ = lean_box(0);
v_isShared_1037_ = v_isSharedCheck_1041_;
goto v_resetjp_1035_;
}
v_resetjp_1035_:
{
lean_object* v___x_1039_; 
if (v_isShared_1037_ == 0)
{
lean_ctor_set_tag(v___x_1036_, 0);
v___x_1039_ = v___x_1036_;
goto v_reusejp_1038_;
}
else
{
lean_object* v_reuseFailAlloc_1040_; 
v_reuseFailAlloc_1040_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1040_, 0, v_a_1034_);
v___x_1039_ = v_reuseFailAlloc_1040_;
goto v_reusejp_1038_;
}
v_reusejp_1038_:
{
v___y_993_ = v___y_1014_;
v___y_994_ = v___y_1013_;
v___y_995_ = v___x_1024_;
v___y_996_ = v___y_1015_;
v___y_997_ = v_a_1021_;
v___y_998_ = v___y_1017_;
v___y_999_ = v___y_1018_;
v_a_1000_ = v___x_1039_;
goto v___jp_992_;
}
}
}
}
else
{
lean_object* v___x_1042_; lean_object* v___x_1043_; 
v___x_1042_ = lean_io_get_num_heartbeats();
lean_inc(v_trace_964_);
v___x_1043_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_963_, v_trace_964_, v_next_965_, v_goals_966_, v___y_1019_, v___y_1016_, v_acc_969_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
if (lean_ptr_tag(v___x_1043_) == 0)
{
lean_object* v_a_1044_; lean_object* v___x_1046_; uint8_t v_isShared_1047_; uint8_t v_isSharedCheck_1051_; 
v_a_1044_ = lean_ctor_get(v___x_1043_, 0);
v_isSharedCheck_1051_ = !lean_is_exclusive(v___x_1043_);
if (v_isSharedCheck_1051_ == 0)
{
v___x_1046_ = v___x_1043_;
v_isShared_1047_ = v_isSharedCheck_1051_;
goto v_resetjp_1045_;
}
else
{
lean_inc(v_a_1044_);
lean_dec(v___x_1043_);
v___x_1046_ = lean_box(0);
v_isShared_1047_ = v_isSharedCheck_1051_;
goto v_resetjp_1045_;
}
v_resetjp_1045_:
{
lean_object* v___x_1049_; 
if (v_isShared_1047_ == 0)
{
lean_ctor_set_tag(v___x_1046_, 1);
v___x_1049_ = v___x_1046_;
goto v_reusejp_1048_;
}
else
{
lean_object* v_reuseFailAlloc_1050_; 
v_reuseFailAlloc_1050_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1050_, 0, v_a_1044_);
v___x_1049_ = v_reuseFailAlloc_1050_;
goto v_reusejp_1048_;
}
v_reusejp_1048_:
{
v___y_976_ = v___y_1014_;
v___y_977_ = v___y_1013_;
v___y_978_ = v___x_1042_;
v___y_979_ = v___y_1015_;
v___y_980_ = v_a_1021_;
v___y_981_ = v___y_1017_;
v___y_982_ = v___y_1018_;
v_a_983_ = v___x_1049_;
goto v___jp_975_;
}
}
}
else
{
lean_object* v_a_1052_; lean_object* v___x_1054_; uint8_t v_isShared_1055_; uint8_t v_isSharedCheck_1059_; 
v_a_1052_ = lean_ctor_get(v___x_1043_, 0);
v_isSharedCheck_1059_ = !lean_is_exclusive(v___x_1043_);
if (v_isSharedCheck_1059_ == 0)
{
v___x_1054_ = v___x_1043_;
v_isShared_1055_ = v_isSharedCheck_1059_;
goto v_resetjp_1053_;
}
else
{
lean_inc(v_a_1052_);
lean_dec(v___x_1043_);
v___x_1054_ = lean_box(0);
v_isShared_1055_ = v_isSharedCheck_1059_;
goto v_resetjp_1053_;
}
v_resetjp_1053_:
{
lean_object* v___x_1057_; 
if (v_isShared_1055_ == 0)
{
lean_ctor_set_tag(v___x_1054_, 0);
v___x_1057_ = v___x_1054_;
goto v_reusejp_1056_;
}
else
{
lean_object* v_reuseFailAlloc_1058_; 
v_reuseFailAlloc_1058_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1058_, 0, v_a_1052_);
v___x_1057_ = v_reuseFailAlloc_1058_;
goto v_reusejp_1056_;
}
v_reusejp_1056_:
{
v___y_976_ = v___y_1014_;
v___y_977_ = v___y_1013_;
v___y_978_ = v___x_1042_;
v___y_979_ = v___y_1015_;
v___y_980_ = v_a_1021_;
v___y_981_ = v___y_1017_;
v___y_982_ = v___y_1018_;
v_a_983_ = v___x_1057_;
goto v___jp_975_;
}
}
}
}
}
v___jp_1060_:
{
lean_object* v___x_1069_; double v___x_1070_; double v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; 
v___x_1069_ = lean_io_get_num_heartbeats();
v___x_1070_ = lean_float_of_nat(v___y_1063_);
lean_dec(v___y_1063_);
v___x_1071_ = lean_float_of_nat(v___x_1069_);
lean_dec(v___x_1069_);
v___x_1072_ = lean_box_float(v___x_1070_);
v___x_1073_ = lean_box_float(v___x_1071_);
v___x_1074_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1074_, 0, v___x_1072_);
lean_ctor_set(v___x_1074_, 1, v___x_1073_);
v___x_1075_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1075_, 0, v_a_1068_);
lean_ctor_set(v___x_1075_, 1, v___x_1074_);
lean_inc_ref(v___y_1065_);
v___x_1076_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_964_, v___y_1061_, v___y_1065_, v___y_1064_, v___y_1062_, v___y_1067_, v___y_1066_, v___x_1075_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
return v___x_1076_;
}
v___jp_1077_:
{
lean_object* v___x_1086_; 
v___x_1086_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1086_, 0, v_a_1085_);
v___y_1061_ = v___y_1078_;
v___y_1062_ = v___y_1080_;
v___y_1063_ = v___y_1079_;
v___y_1064_ = v___y_1082_;
v___y_1065_ = v___y_1081_;
v___y_1066_ = v___y_1083_;
v___y_1067_ = v___y_1084_;
v_a_1068_ = v___x_1086_;
goto v___jp_1060_;
}
v___jp_1087_:
{
lean_object* v___x_1096_; 
v___x_1096_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1096_, 0, v_a_1095_);
v___y_1061_ = v___y_1088_;
v___y_1062_ = v___y_1090_;
v___y_1063_ = v___y_1089_;
v___y_1064_ = v___y_1092_;
v___y_1065_ = v___y_1091_;
v___y_1066_ = v___y_1093_;
v___y_1067_ = v___y_1094_;
v_a_1068_ = v___x_1096_;
goto v___jp_1060_;
}
v___jp_1097_:
{
if (lean_ptr_tag(v___y_1105_) == 0)
{
lean_object* v_a_1106_; 
v_a_1106_ = lean_ctor_get(v___y_1105_, 0);
lean_inc(v_a_1106_);
lean_dec_ref_known(v___y_1105_, 1);
v___y_1088_ = v___y_1098_;
v___y_1089_ = v___y_1100_;
v___y_1090_ = v___y_1099_;
v___y_1091_ = v___y_1102_;
v___y_1092_ = v___y_1101_;
v___y_1093_ = v___y_1103_;
v___y_1094_ = v___y_1104_;
v_a_1095_ = v_a_1106_;
goto v___jp_1087_;
}
else
{
lean_object* v_a_1107_; 
v_a_1107_ = lean_ctor_get(v___y_1105_, 0);
lean_inc(v_a_1107_);
lean_dec_ref_known(v___y_1105_, 1);
v___y_1078_ = v___y_1098_;
v___y_1079_ = v___y_1100_;
v___y_1080_ = v___y_1099_;
v___y_1081_ = v___y_1102_;
v___y_1082_ = v___y_1101_;
v___y_1083_ = v___y_1103_;
v___y_1084_ = v___y_1104_;
v_a_1085_ = v_a_1107_;
goto v___jp_1077_;
}
}
v___jp_1108_:
{
lean_object* v___x_1117_; double v___x_1118_; double v___x_1119_; double v___x_1120_; double v___x_1121_; double v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; 
v___x_1117_ = lean_io_mono_nanos_now();
v___x_1118_ = lean_float_of_nat(v___y_1113_);
lean_dec(v___y_1113_);
v___x_1119_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1120_ = lean_float_div(v___x_1118_, v___x_1119_);
v___x_1121_ = lean_float_of_nat(v___x_1117_);
lean_dec(v___x_1117_);
v___x_1122_ = lean_float_div(v___x_1121_, v___x_1119_);
v___x_1123_ = lean_box_float(v___x_1120_);
v___x_1124_ = lean_box_float(v___x_1122_);
v___x_1125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1125_, 0, v___x_1123_);
lean_ctor_set(v___x_1125_, 1, v___x_1124_);
v___x_1126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1126_, 0, v_a_1116_);
lean_ctor_set(v___x_1126_, 1, v___x_1125_);
lean_inc_ref(v___y_1112_);
v___x_1127_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_964_, v___y_1109_, v___y_1112_, v___y_1111_, v___y_1110_, v___y_1115_, v___y_1114_, v___x_1126_, v_a_970_, v_a_971_, v_a_972_, v_a_973_);
return v___x_1127_;
}
v___jp_1128_:
{
lean_object* v___x_1137_; 
v___x_1137_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1137_, 0, v_a_1136_);
v___y_1109_ = v___y_1129_;
v___y_1110_ = v___y_1130_;
v___y_1111_ = v___y_1132_;
v___y_1112_ = v___y_1131_;
v___y_1113_ = v___y_1133_;
v___y_1114_ = v___y_1134_;
v___y_1115_ = v___y_1135_;
v_a_1116_ = v___x_1137_;
goto v___jp_1108_;
}
v___jp_1138_:
{
lean_object* v___x_1147_; 
v___x_1147_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1147_, 0, v_a_1146_);
v___y_1109_ = v___y_1139_;
v___y_1110_ = v___y_1140_;
v___y_1111_ = v___y_1142_;
v___y_1112_ = v___y_1141_;
v___y_1113_ = v___y_1143_;
v___y_1114_ = v___y_1144_;
v___y_1115_ = v___y_1145_;
v_a_1116_ = v___x_1147_;
goto v___jp_1108_;
}
v___jp_1148_:
{
if (lean_ptr_tag(v___y_1156_) == 0)
{
lean_object* v_a_1157_; 
v_a_1157_ = lean_ctor_get(v___y_1156_, 0);
lean_inc(v_a_1157_);
lean_dec_ref_known(v___y_1156_, 1);
v___y_1139_ = v___y_1149_;
v___y_1140_ = v___y_1150_;
v___y_1141_ = v___y_1152_;
v___y_1142_ = v___y_1151_;
v___y_1143_ = v___y_1153_;
v___y_1144_ = v___y_1154_;
v___y_1145_ = v___y_1155_;
v_a_1146_ = v_a_1157_;
goto v___jp_1138_;
}
else
{
lean_object* v_a_1158_; 
v_a_1158_ = lean_ctor_get(v___y_1156_, 0);
lean_inc(v_a_1158_);
lean_dec_ref_known(v___y_1156_, 1);
v___y_1129_ = v___y_1149_;
v___y_1130_ = v___y_1150_;
v___y_1131_ = v___y_1152_;
v___y_1132_ = v___y_1151_;
v___y_1133_ = v___y_1153_;
v___y_1134_ = v___y_1154_;
v___y_1135_ = v___y_1155_;
v_a_1136_ = v_a_1158_;
goto v___jp_1128_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___boxed(lean_object* v_cfg_2054_, lean_object* v_trace_2055_, lean_object* v_next_2056_, lean_object* v_goals_2057_, lean_object* v_n_2058_, lean_object* v_curr_2059_, lean_object* v_acc_2060_, lean_object* v_a_2061_, lean_object* v_a_2062_, lean_object* v_a_2063_, lean_object* v_a_2064_, lean_object* v_a_2065_){
_start:
{
lean_object* v_res_2066_; 
v_res_2066_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_2054_, v_trace_2055_, v_next_2056_, v_goals_2057_, v_n_2058_, v_curr_2059_, v_acc_2060_, v_a_2061_, v_a_2062_, v_a_2063_, v_a_2064_);
lean_dec(v_a_2064_);
lean_dec_ref(v_a_2063_);
lean_dec(v_a_2062_);
lean_dec_ref(v_a_2061_);
return v_res_2066_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__8(lean_object* v_tail_2067_, lean_object* v_cfg_2068_, lean_object* v_trace_2069_, lean_object* v_next_2070_, lean_object* v_goals_2071_, lean_object* v_n_2072_, lean_object* v_acc_2073_, lean_object* v_r_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_, lean_object* v___y_2078_){
_start:
{
lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; 
v___x_2080_ = l_List_appendTR___redArg(v_r_2074_, v_tail_2067_);
v___x_2081_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___boxed), 12, 7);
lean_closure_set(v___x_2081_, 0, v_cfg_2068_);
lean_closure_set(v___x_2081_, 1, v_trace_2069_);
lean_closure_set(v___x_2081_, 2, v_next_2070_);
lean_closure_set(v___x_2081_, 3, v_goals_2071_);
lean_closure_set(v___x_2081_, 4, v_n_2072_);
lean_closure_set(v___x_2081_, 5, v___x_2080_);
lean_closure_set(v___x_2081_, 6, v_acc_2073_);
v___x_2082_ = l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__4___redArg(v___x_2081_, v___y_2075_, v___y_2076_, v___y_2077_, v___y_2078_);
return v___x_2082_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0(lean_object* v_00_u03b1_2083_, lean_object* v_msg_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_, lean_object* v___y_2088_){
_start:
{
lean_object* v___x_2090_; 
v___x_2090_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v_msg_2084_, v___y_2085_, v___y_2086_, v___y_2087_, v___y_2088_);
return v___x_2090_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___boxed(lean_object* v_00_u03b1_2091_, lean_object* v_msg_2092_, lean_object* v___y_2093_, lean_object* v___y_2094_, lean_object* v___y_2095_, lean_object* v___y_2096_, lean_object* v___y_2097_){
_start:
{
lean_object* v_res_2098_; 
v_res_2098_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0(v_00_u03b1_2091_, v_msg_2092_, v___y_2093_, v___y_2094_, v___y_2095_, v___y_2096_);
lean_dec(v___y_2096_);
lean_dec_ref(v___y_2095_);
lean_dec(v___y_2094_);
lean_dec_ref(v___y_2093_);
return v_res_2098_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4(lean_object* v_00_u03b1_2099_, lean_object* v_x_2100_, lean_object* v___y_2101_, lean_object* v___y_2102_, lean_object* v___y_2103_, lean_object* v___y_2104_){
_start:
{
lean_object* v___x_2106_; 
v___x_2106_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4___redArg(v_x_2100_);
return v___x_2106_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4___boxed(lean_object* v_00_u03b1_2107_, lean_object* v_x_2108_, lean_object* v___y_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_){
_start:
{
lean_object* v_res_2114_; 
v_res_2114_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4(v_00_u03b1_2107_, v_x_2108_, v___y_2109_, v___y_2110_, v___y_2111_, v___y_2112_);
lean_dec(v___y_2112_);
lean_dec_ref(v___y_2111_);
lean_dec(v___y_2110_);
lean_dec_ref(v___y_2109_);
return v_res_2114_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6(lean_object* v_mvarId_2115_, lean_object* v___y_2116_, lean_object* v___y_2117_, lean_object* v___y_2118_, lean_object* v___y_2119_){
_start:
{
lean_object* v___x_2121_; 
v___x_2121_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___redArg(v_mvarId_2115_, v___y_2117_);
return v___x_2121_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___boxed(lean_object* v_mvarId_2122_, lean_object* v___y_2123_, lean_object* v___y_2124_, lean_object* v___y_2125_, lean_object* v___y_2126_, lean_object* v___y_2127_){
_start:
{
lean_object* v_res_2128_; 
v_res_2128_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6(v_mvarId_2122_, v___y_2123_, v___y_2124_, v___y_2125_, v___y_2126_);
lean_dec(v___y_2126_);
lean_dec_ref(v___y_2125_);
lean_dec(v___y_2124_);
lean_dec_ref(v___y_2123_);
lean_dec(v_mvarId_2122_);
return v_res_2128_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10(lean_object* v_00_u03b2_2129_, lean_object* v_x_2130_, lean_object* v_x_2131_){
_start:
{
uint8_t v___x_2132_; 
v___x_2132_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10___redArg(v_x_2130_, v_x_2131_);
return v___x_2132_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10___boxed(lean_object* v_00_u03b2_2133_, lean_object* v_x_2134_, lean_object* v_x_2135_){
_start:
{
uint8_t v_res_2136_; lean_object* v_r_2137_; 
v_res_2136_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10(v_00_u03b2_2133_, v_x_2134_, v_x_2135_);
lean_dec(v_x_2135_);
lean_dec_ref(v_x_2134_);
v_r_2137_ = lean_box(v_res_2136_);
return v_r_2137_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12(lean_object* v_00_u03b2_2138_, lean_object* v_x_2139_, size_t v_x_2140_, lean_object* v_x_2141_){
_start:
{
uint8_t v___x_2142_; 
v___x_2142_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12___redArg(v_x_2139_, v_x_2140_, v_x_2141_);
return v___x_2142_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12___boxed(lean_object* v_00_u03b2_2143_, lean_object* v_x_2144_, lean_object* v_x_2145_, lean_object* v_x_2146_){
_start:
{
size_t v_x_72528__boxed_2147_; uint8_t v_res_2148_; lean_object* v_r_2149_; 
v_x_72528__boxed_2147_ = lean_unbox_usize(v_x_2145_);
lean_dec(v_x_2145_);
v_res_2148_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12(v_00_u03b2_2143_, v_x_2144_, v_x_72528__boxed_2147_, v_x_2146_);
lean_dec(v_x_2146_);
lean_dec_ref(v_x_2144_);
v_r_2149_ = lean_box(v_res_2148_);
return v_r_2149_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15(lean_object* v_00_u03b2_2150_, lean_object* v_keys_2151_, lean_object* v_vals_2152_, lean_object* v_heq_2153_, lean_object* v_k_2154_, uint8_t v_miss_2155_, size_t v_i_2156_){
_start:
{
uint8_t v___x_2157_; 
v___x_2157_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15___redArg(v_keys_2151_, v_k_2154_, v_miss_2155_, v_i_2156_);
return v___x_2157_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15___boxed(lean_object* v_00_u03b2_2158_, lean_object* v_keys_2159_, lean_object* v_vals_2160_, lean_object* v_heq_2161_, lean_object* v_k_2162_, lean_object* v_miss_2163_, lean_object* v_i_2164_){
_start:
{
uint8_t v_miss_boxed_2165_; size_t v_i_boxed_2166_; uint8_t v_res_2167_; lean_object* v_r_2168_; 
v_miss_boxed_2165_ = lean_unbox(v_miss_2163_);
v_i_boxed_2166_ = lean_unbox_usize(v_i_2164_);
lean_dec(v_i_2164_);
v_res_2167_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15(v_00_u03b2_2158_, v_keys_2159_, v_vals_2160_, v_heq_2161_, v_k_2162_, v_miss_boxed_2165_, v_i_boxed_2166_);
lean_dec(v_k_2162_);
lean_dec_ref(v_vals_2160_);
lean_dec_ref(v_keys_2159_);
v_r_2168_ = lean_box(v_res_2167_);
return v_r_2168_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__0(lean_object* v_cfg_2169_, lean_object* v_trace_2170_, lean_object* v_next_2171_, lean_object* v_orig_2172_, lean_object* v_g_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_, lean_object* v___y_2177_){
_start:
{
lean_object* v_maxDepth_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; 
v_maxDepth_2179_ = lean_ctor_get(v_cfg_2169_, 0);
lean_inc(v_maxDepth_2179_);
v___x_2180_ = lean_box(0);
v___x_2181_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2181_, 0, v_g_2173_);
lean_ctor_set(v___x_2181_, 1, v___x_2180_);
v___x_2182_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_2169_, v_trace_2170_, v_next_2171_, v_orig_2172_, v_maxDepth_2179_, v___x_2181_, v___x_2180_, v___y_2174_, v___y_2175_, v___y_2176_, v___y_2177_);
return v___x_2182_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__0___boxed(lean_object* v_cfg_2183_, lean_object* v_trace_2184_, lean_object* v_next_2185_, lean_object* v_orig_2186_, lean_object* v_g_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_, lean_object* v___y_2192_){
_start:
{
lean_object* v_res_2193_; 
v_res_2193_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__0(v_cfg_2183_, v_trace_2184_, v_next_2185_, v_orig_2186_, v_g_2187_, v___y_2188_, v___y_2189_, v___y_2190_, v___y_2191_);
lean_dec(v___y_2191_);
lean_dec_ref(v___y_2190_);
lean_dec(v___y_2189_);
lean_dec_ref(v___y_2188_);
return v_res_2193_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__1(lean_object* v_a_2194_, lean_object* v_a_2195_){
_start:
{
if (!lean_is_scalar(v_a_2194_))
{
lean_object* v_head_2197_; lean_object* v_tail_2198_; lean_object* v___x_2200_; uint8_t v_isShared_2201_; uint8_t v_isSharedCheck_2207_; 
v_head_2197_ = lean_ctor_get(v_a_2194_, 0);
v_tail_2198_ = lean_ctor_get(v_a_2194_, 1);
v_isSharedCheck_2207_ = !lean_is_exclusive(v_a_2194_);
if (v_isSharedCheck_2207_ == 0)
{
v___x_2200_ = v_a_2194_;
v_isShared_2201_ = v_isSharedCheck_2207_;
goto v_resetjp_2199_;
}
else
{
lean_inc(v_tail_2198_);
lean_inc(v_head_2197_);
lean_dec(v_a_2194_);
v___x_2200_ = lean_box(0);
v_isShared_2201_ = v_isSharedCheck_2207_;
goto v_resetjp_2199_;
}
v_resetjp_2199_:
{
lean_object* v___x_2202_; lean_object* v___x_2204_; 
v___x_2202_ = l_Lean_MessageData_ofFormat(v_head_2197_);
if (v_isShared_2201_ == 0)
{
lean_ctor_set(v___x_2200_, 1, v_a_2195_);
lean_ctor_set(v___x_2200_, 0, v___x_2202_);
v___x_2204_ = v___x_2200_;
goto v_reusejp_2203_;
}
else
{
lean_object* v_reuseFailAlloc_2206_; 
v_reuseFailAlloc_2206_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2206_, 0, v___x_2202_);
lean_ctor_set(v_reuseFailAlloc_2206_, 1, v_a_2195_);
v___x_2204_ = v_reuseFailAlloc_2206_;
goto v_reusejp_2203_;
}
v_reusejp_2203_:
{
v_a_2194_ = v_tail_2198_;
v_a_2195_ = v___x_2204_;
goto _start;
}
}
}
else
{
lean_object* v___x_2196_; 
v___x_2196_ = l_List_reverse___redArg(v_a_2195_);
return v___x_2196_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__1(void){
_start:
{
lean_object* v___x_2209_; lean_object* v___x_2210_; 
v___x_2209_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__0));
v___x_2210_ = l_Lean_stringToMessageData(v___x_2209_);
return v___x_2210_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__3(void){
_start:
{
lean_object* v___x_2212_; lean_object* v___x_2213_; 
v___x_2212_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__2));
v___x_2213_ = l_Lean_stringToMessageData(v___x_2212_);
return v___x_2213_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__5(void){
_start:
{
lean_object* v___x_2215_; lean_object* v___x_2216_; 
v___x_2215_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__4));
v___x_2216_ = l_Lean_stringToMessageData(v___x_2215_);
return v___x_2216_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1(lean_object* v_fst_2217_, lean_object* v_snd_2218_, lean_object* v_x_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_, lean_object* v___y_2222_, lean_object* v___y_2223_){
_start:
{
lean_object* v___x_2225_; 
v___x_2225_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds(v_fst_2217_, v___y_2220_, v___y_2221_, v___y_2222_, v___y_2223_);
if (lean_ptr_tag(v___x_2225_) == 0)
{
lean_object* v_a_2226_; lean_object* v___x_2227_; 
v_a_2226_ = lean_ctor_get(v___x_2225_, 0);
lean_inc(v_a_2226_);
lean_dec_ref_known(v___x_2225_, 1);
v___x_2227_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds(v_snd_2218_, v___y_2220_, v___y_2221_, v___y_2222_, v___y_2223_);
if (lean_ptr_tag(v___x_2227_) == 0)
{
lean_object* v_a_2228_; lean_object* v___x_2230_; uint8_t v_isShared_2231_; uint8_t v_isSharedCheck_2247_; 
v_a_2228_ = lean_ctor_get(v___x_2227_, 0);
v_isSharedCheck_2247_ = !lean_is_exclusive(v___x_2227_);
if (v_isSharedCheck_2247_ == 0)
{
v___x_2230_ = v___x_2227_;
v_isShared_2231_ = v_isSharedCheck_2247_;
goto v_resetjp_2229_;
}
else
{
lean_inc(v_a_2228_);
lean_dec(v___x_2227_);
v___x_2230_ = lean_box(0);
v_isShared_2231_ = v_isSharedCheck_2247_;
goto v_resetjp_2229_;
}
v_resetjp_2229_:
{
lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; lean_object* v___x_2245_; 
v___x_2232_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__1, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__1_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__1);
v___x_2233_ = lean_box(0);
v___x_2234_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__1(v_a_2226_, v___x_2233_);
v___x_2235_ = l_Lean_MessageData_ofList(v___x_2234_);
v___x_2236_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2236_, 0, v___x_2232_);
lean_ctor_set(v___x_2236_, 1, v___x_2235_);
v___x_2237_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__3, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__3_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__3);
v___x_2238_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2238_, 0, v___x_2236_);
lean_ctor_set(v___x_2238_, 1, v___x_2237_);
v___x_2239_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__5, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__5_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__5);
v___x_2240_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__1(v_a_2228_, v___x_2233_);
v___x_2241_ = l_Lean_MessageData_ofList(v___x_2240_);
v___x_2242_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2242_, 0, v___x_2239_);
lean_ctor_set(v___x_2242_, 1, v___x_2241_);
v___x_2243_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2243_, 0, v___x_2238_);
lean_ctor_set(v___x_2243_, 1, v___x_2242_);
if (v_isShared_2231_ == 0)
{
lean_ctor_set(v___x_2230_, 0, v___x_2243_);
v___x_2245_ = v___x_2230_;
goto v_reusejp_2244_;
}
else
{
lean_object* v_reuseFailAlloc_2246_; 
v_reuseFailAlloc_2246_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2246_, 0, v___x_2243_);
v___x_2245_ = v_reuseFailAlloc_2246_;
goto v_reusejp_2244_;
}
v_reusejp_2244_:
{
return v___x_2245_;
}
}
}
else
{
lean_object* v_a_2248_; lean_object* v___x_2250_; uint8_t v_isShared_2251_; uint8_t v_isSharedCheck_2255_; 
lean_dec(v_a_2226_);
v_a_2248_ = lean_ctor_get(v___x_2227_, 0);
v_isSharedCheck_2255_ = !lean_is_exclusive(v___x_2227_);
if (v_isSharedCheck_2255_ == 0)
{
v___x_2250_ = v___x_2227_;
v_isShared_2251_ = v_isSharedCheck_2255_;
goto v_resetjp_2249_;
}
else
{
lean_inc(v_a_2248_);
lean_dec(v___x_2227_);
v___x_2250_ = lean_box(0);
v_isShared_2251_ = v_isSharedCheck_2255_;
goto v_resetjp_2249_;
}
v_resetjp_2249_:
{
lean_object* v___x_2253_; 
if (v_isShared_2251_ == 0)
{
v___x_2253_ = v___x_2250_;
goto v_reusejp_2252_;
}
else
{
lean_object* v_reuseFailAlloc_2254_; 
v_reuseFailAlloc_2254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2254_, 0, v_a_2248_);
v___x_2253_ = v_reuseFailAlloc_2254_;
goto v_reusejp_2252_;
}
v_reusejp_2252_:
{
return v___x_2253_;
}
}
}
}
else
{
lean_object* v_a_2256_; lean_object* v___x_2258_; uint8_t v_isShared_2259_; uint8_t v_isSharedCheck_2263_; 
lean_dec(v_snd_2218_);
v_a_2256_ = lean_ctor_get(v___x_2225_, 0);
v_isSharedCheck_2263_ = !lean_is_exclusive(v___x_2225_);
if (v_isSharedCheck_2263_ == 0)
{
v___x_2258_ = v___x_2225_;
v_isShared_2259_ = v_isSharedCheck_2263_;
goto v_resetjp_2257_;
}
else
{
lean_inc(v_a_2256_);
lean_dec(v___x_2225_);
v___x_2258_ = lean_box(0);
v_isShared_2259_ = v_isSharedCheck_2263_;
goto v_resetjp_2257_;
}
v_resetjp_2257_:
{
lean_object* v___x_2261_; 
if (v_isShared_2259_ == 0)
{
v___x_2261_ = v___x_2258_;
goto v_reusejp_2260_;
}
else
{
lean_object* v_reuseFailAlloc_2262_; 
v_reuseFailAlloc_2262_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2262_, 0, v_a_2256_);
v___x_2261_ = v_reuseFailAlloc_2262_;
goto v_reusejp_2260_;
}
v_reusejp_2260_:
{
return v___x_2261_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___boxed(lean_object* v_fst_2264_, lean_object* v_snd_2265_, lean_object* v_x_2266_, lean_object* v___y_2267_, lean_object* v___y_2268_, lean_object* v___y_2269_, lean_object* v___y_2270_, lean_object* v___y_2271_){
_start:
{
lean_object* v_res_2272_; 
v_res_2272_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1(v_fst_2264_, v_snd_2265_, v_x_2266_, v___y_2267_, v___y_2268_, v___y_2269_, v___y_2270_);
lean_dec(v___y_2270_);
lean_dec_ref(v___y_2269_);
lean_dec(v___y_2268_);
lean_dec_ref(v___y_2267_);
lean_dec_ref(v_x_2266_);
return v_res_2272_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__1(void){
_start:
{
lean_object* v___x_2274_; lean_object* v___x_2275_; 
v___x_2274_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__0));
v___x_2275_ = l_Lean_stringToMessageData(v___x_2274_);
return v___x_2275_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__3(void){
_start:
{
lean_object* v___x_2277_; lean_object* v___x_2278_; 
v___x_2277_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__2));
v___x_2278_ = l_Lean_stringToMessageData(v___x_2277_);
return v___x_2278_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2(lean_object* v_fst_2279_, lean_object* v___x_2280_, lean_object* v_x_2281_, lean_object* v___y_2282_, lean_object* v___y_2283_, lean_object* v___y_2284_, lean_object* v___y_2285_){
_start:
{
lean_object* v___x_2287_; 
v___x_2287_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds(v_fst_2279_, v___y_2282_, v___y_2283_, v___y_2284_, v___y_2285_);
if (lean_ptr_tag(v___x_2287_) == 0)
{
lean_object* v_a_2288_; lean_object* v___x_2289_; 
v_a_2288_ = lean_ctor_get(v___x_2287_, 0);
lean_inc(v_a_2288_);
lean_dec_ref_known(v___x_2287_, 1);
v___x_2289_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds(v___x_2280_, v___y_2282_, v___y_2283_, v___y_2284_, v___y_2285_);
if (lean_ptr_tag(v___x_2289_) == 0)
{
lean_object* v_a_2290_; lean_object* v___x_2292_; uint8_t v_isShared_2293_; uint8_t v_isSharedCheck_2307_; 
v_a_2290_ = lean_ctor_get(v___x_2289_, 0);
v_isSharedCheck_2307_ = !lean_is_exclusive(v___x_2289_);
if (v_isSharedCheck_2307_ == 0)
{
v___x_2292_ = v___x_2289_;
v_isShared_2293_ = v_isSharedCheck_2307_;
goto v_resetjp_2291_;
}
else
{
lean_inc(v_a_2290_);
lean_dec(v___x_2289_);
v___x_2292_ = lean_box(0);
v_isShared_2293_ = v_isSharedCheck_2307_;
goto v_resetjp_2291_;
}
v_resetjp_2291_:
{
lean_object* v___x_2294_; lean_object* v___x_2295_; lean_object* v___x_2296_; lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; lean_object* v___x_2305_; 
v___x_2294_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__1, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__1_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__1);
v___x_2295_ = lean_box(0);
v___x_2296_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__1(v_a_2288_, v___x_2295_);
v___x_2297_ = l_Lean_MessageData_ofList(v___x_2296_);
v___x_2298_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2298_, 0, v___x_2294_);
lean_ctor_set(v___x_2298_, 1, v___x_2297_);
v___x_2299_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__3, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__3_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__3);
v___x_2300_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2300_, 0, v___x_2298_);
lean_ctor_set(v___x_2300_, 1, v___x_2299_);
v___x_2301_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__1(v_a_2290_, v___x_2295_);
v___x_2302_ = l_Lean_MessageData_ofList(v___x_2301_);
v___x_2303_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2303_, 0, v___x_2300_);
lean_ctor_set(v___x_2303_, 1, v___x_2302_);
if (v_isShared_2293_ == 0)
{
lean_ctor_set(v___x_2292_, 0, v___x_2303_);
v___x_2305_ = v___x_2292_;
goto v_reusejp_2304_;
}
else
{
lean_object* v_reuseFailAlloc_2306_; 
v_reuseFailAlloc_2306_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2306_, 0, v___x_2303_);
v___x_2305_ = v_reuseFailAlloc_2306_;
goto v_reusejp_2304_;
}
v_reusejp_2304_:
{
return v___x_2305_;
}
}
}
else
{
lean_object* v_a_2308_; lean_object* v___x_2310_; uint8_t v_isShared_2311_; uint8_t v_isSharedCheck_2315_; 
lean_dec(v_a_2288_);
v_a_2308_ = lean_ctor_get(v___x_2289_, 0);
v_isSharedCheck_2315_ = !lean_is_exclusive(v___x_2289_);
if (v_isSharedCheck_2315_ == 0)
{
v___x_2310_ = v___x_2289_;
v_isShared_2311_ = v_isSharedCheck_2315_;
goto v_resetjp_2309_;
}
else
{
lean_inc(v_a_2308_);
lean_dec(v___x_2289_);
v___x_2310_ = lean_box(0);
v_isShared_2311_ = v_isSharedCheck_2315_;
goto v_resetjp_2309_;
}
v_resetjp_2309_:
{
lean_object* v___x_2313_; 
if (v_isShared_2311_ == 0)
{
v___x_2313_ = v___x_2310_;
goto v_reusejp_2312_;
}
else
{
lean_object* v_reuseFailAlloc_2314_; 
v_reuseFailAlloc_2314_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2314_, 0, v_a_2308_);
v___x_2313_ = v_reuseFailAlloc_2314_;
goto v_reusejp_2312_;
}
v_reusejp_2312_:
{
return v___x_2313_;
}
}
}
}
else
{
lean_object* v_a_2316_; lean_object* v___x_2318_; uint8_t v_isShared_2319_; uint8_t v_isSharedCheck_2323_; 
lean_dec(v___x_2280_);
v_a_2316_ = lean_ctor_get(v___x_2287_, 0);
v_isSharedCheck_2323_ = !lean_is_exclusive(v___x_2287_);
if (v_isSharedCheck_2323_ == 0)
{
v___x_2318_ = v___x_2287_;
v_isShared_2319_ = v_isSharedCheck_2323_;
goto v_resetjp_2317_;
}
else
{
lean_inc(v_a_2316_);
lean_dec(v___x_2287_);
v___x_2318_ = lean_box(0);
v_isShared_2319_ = v_isSharedCheck_2323_;
goto v_resetjp_2317_;
}
v_resetjp_2317_:
{
lean_object* v___x_2321_; 
if (v_isShared_2319_ == 0)
{
v___x_2321_ = v___x_2318_;
goto v_reusejp_2320_;
}
else
{
lean_object* v_reuseFailAlloc_2322_; 
v_reuseFailAlloc_2322_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2322_, 0, v_a_2316_);
v___x_2321_ = v_reuseFailAlloc_2322_;
goto v_reusejp_2320_;
}
v_reusejp_2320_:
{
return v___x_2321_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___boxed(lean_object* v_fst_2324_, lean_object* v___x_2325_, lean_object* v_x_2326_, lean_object* v___y_2327_, lean_object* v___y_2328_, lean_object* v___y_2329_, lean_object* v___y_2330_, lean_object* v___y_2331_){
_start:
{
lean_object* v_res_2332_; 
v_res_2332_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2(v_fst_2324_, v___x_2325_, v_x_2326_, v___y_2327_, v___y_2328_, v___y_2329_, v___y_2330_);
lean_dec(v___y_2330_);
lean_dec_ref(v___y_2329_);
lean_dec(v___y_2328_);
lean_dec_ref(v___y_2327_);
lean_dec_ref(v_x_2326_);
return v_res_2332_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4___redArg(uint8_t v___x_2333_, lean_object* v_x_2334_, lean_object* v_x_2335_, lean_object* v___y_2336_){
_start:
{
if (!lean_is_scalar(v_x_2334_))
{
lean_object* v_head_2339_; lean_object* v_tail_2340_; lean_object* v___x_2342_; uint8_t v_isShared_2343_; uint8_t v_isSharedCheck_2353_; 
v_head_2339_ = lean_ctor_get(v_x_2334_, 0);
v_tail_2340_ = lean_ctor_get(v_x_2334_, 1);
v_isSharedCheck_2353_ = !lean_is_exclusive(v_x_2334_);
if (v_isSharedCheck_2353_ == 0)
{
v___x_2342_ = v_x_2334_;
v_isShared_2343_ = v_isSharedCheck_2353_;
goto v_resetjp_2341_;
}
else
{
lean_inc(v_tail_2340_);
lean_inc(v_head_2339_);
lean_dec(v_x_2334_);
v___x_2342_ = lean_box(0);
v_isShared_2343_ = v_isSharedCheck_2353_;
goto v_resetjp_2341_;
}
v_resetjp_2341_:
{
lean_object* v___x_2349_; lean_object* v_a_2350_; uint8_t v___x_2351_; 
v___x_2349_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___redArg(v_head_2339_, v___y_2336_);
v_a_2350_ = lean_ctor_get(v___x_2349_, 0);
lean_inc(v_a_2350_);
lean_dec_ref(v___x_2349_);
v___x_2351_ = lean_unbox(v_a_2350_);
lean_dec(v_a_2350_);
if (v___x_2351_ == 0)
{
goto v___jp_2344_;
}
else
{
if (v___x_2333_ == 0)
{
lean_del_object(v___x_2342_);
lean_dec(v_head_2339_);
v_x_2334_ = v_tail_2340_;
goto _start;
}
else
{
goto v___jp_2344_;
}
}
v___jp_2344_:
{
lean_object* v___x_2346_; 
if (v_isShared_2343_ == 0)
{
lean_ctor_set(v___x_2342_, 1, v_x_2335_);
v___x_2346_ = v___x_2342_;
goto v_reusejp_2345_;
}
else
{
lean_object* v_reuseFailAlloc_2348_; 
v_reuseFailAlloc_2348_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2348_, 0, v_head_2339_);
lean_ctor_set(v_reuseFailAlloc_2348_, 1, v_x_2335_);
v___x_2346_ = v_reuseFailAlloc_2348_;
goto v_reusejp_2345_;
}
v_reusejp_2345_:
{
v_x_2334_ = v_tail_2340_;
v_x_2335_ = v___x_2346_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_2338_; 
v___x_2338_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2338_, 0, v_x_2335_);
return v___x_2338_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4___redArg___boxed(lean_object* v___x_2354_, lean_object* v_x_2355_, lean_object* v_x_2356_, lean_object* v___y_2357_, lean_object* v___y_2358_){
_start:
{
uint8_t v___x_44793__boxed_2359_; lean_object* v_res_2360_; 
v___x_44793__boxed_2359_ = lean_unbox(v___x_2354_);
v_res_2360_ = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4___redArg(v___x_44793__boxed_2359_, v_x_2355_, v_x_2356_, v___y_2357_);
lean_dec(v___y_2357_);
return v_res_2360_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__3(lean_object* v_a_2361_, lean_object* v_a_2362_){
_start:
{
if (!lean_is_scalar(v_a_2361_))
{
lean_object* v_head_2364_; lean_object* v_tail_2365_; lean_object* v___x_2366_; 
v_head_2364_ = lean_ctor_get(v_a_2361_, 0);
lean_inc(v_head_2364_);
v_tail_2365_ = lean_ctor_get(v_a_2361_, 1);
lean_inc(v_tail_2365_);
lean_dec_ref_known(v_a_2361_, 2);
v___x_2366_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_2362_, v_head_2364_);
v_a_2361_ = v_tail_2365_;
v_a_2362_ = v___x_2366_;
goto _start;
}
else
{
lean_object* v___x_2363_; 
v___x_2363_ = lean_array_to_list(v_a_2362_);
return v___x_2363_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_BasicAux_0__List_partitionM_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__0(lean_object* v_goals_2368_, lean_object* v_a_2369_, lean_object* v_a_2370_, lean_object* v_a_2371_, lean_object* v___y_2372_, lean_object* v___y_2373_, lean_object* v___y_2374_, lean_object* v___y_2375_){
_start:
{
if (!lean_is_scalar(v_a_2369_))
{
lean_object* v_head_2381_; lean_object* v_tail_2382_; lean_object* v___x_2383_; 
v_head_2381_ = lean_ctor_get(v_a_2369_, 0);
lean_inc_n(v_head_2381_, 2);
v_tail_2382_ = lean_ctor_get(v_a_2369_, 1);
lean_inc(v_tail_2382_);
lean_dec_ref_known(v_a_2369_, 2);
lean_inc(v_goals_2368_);
v___x_2383_ = l_Lean_MVarId_isIndependentOf(v_goals_2368_, v_head_2381_, v___y_2372_, v___y_2373_, v___y_2374_, v___y_2375_);
if (lean_ptr_tag(v___x_2383_) == 0)
{
lean_object* v_a_2384_; uint8_t v___x_2385_; 
v_a_2384_ = lean_ctor_get(v___x_2383_, 0);
lean_inc(v_a_2384_);
lean_dec_ref_known(v___x_2383_, 1);
v___x_2385_ = lean_unbox(v_a_2384_);
lean_dec(v_a_2384_);
if (v___x_2385_ == 0)
{
lean_object* v___x_2386_; 
v___x_2386_ = lean_array_push(v_a_2371_, v_head_2381_);
v_a_2369_ = v_tail_2382_;
v_a_2371_ = v___x_2386_;
goto _start;
}
else
{
lean_object* v___x_2388_; 
v___x_2388_ = lean_array_push(v_a_2370_, v_head_2381_);
v_a_2369_ = v_tail_2382_;
v_a_2370_ = v___x_2388_;
goto _start;
}
}
else
{
lean_object* v_a_2390_; lean_object* v___x_2392_; uint8_t v_isShared_2393_; uint8_t v_isSharedCheck_2397_; 
lean_dec(v_tail_2382_);
lean_dec(v_head_2381_);
lean_dec_ref(v_a_2371_);
lean_dec_ref(v_a_2370_);
lean_dec(v_goals_2368_);
v_a_2390_ = lean_ctor_get(v___x_2383_, 0);
v_isSharedCheck_2397_ = !lean_is_exclusive(v___x_2383_);
if (v_isSharedCheck_2397_ == 0)
{
v___x_2392_ = v___x_2383_;
v_isShared_2393_ = v_isSharedCheck_2397_;
goto v_resetjp_2391_;
}
else
{
lean_inc(v_a_2390_);
lean_dec(v___x_2383_);
v___x_2392_ = lean_box(0);
v_isShared_2393_ = v_isSharedCheck_2397_;
goto v_resetjp_2391_;
}
v_resetjp_2391_:
{
lean_object* v___x_2395_; 
if (v_isShared_2393_ == 0)
{
v___x_2395_ = v___x_2392_;
goto v_reusejp_2394_;
}
else
{
lean_object* v_reuseFailAlloc_2396_; 
v_reuseFailAlloc_2396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2396_, 0, v_a_2390_);
v___x_2395_ = v_reuseFailAlloc_2396_;
goto v_reusejp_2394_;
}
v_reusejp_2394_:
{
return v___x_2395_;
}
}
}
}
else
{
lean_object* v___x_2377_; lean_object* v___x_2378_; lean_object* v___x_2379_; lean_object* v___x_2380_; 
lean_dec(v_goals_2368_);
v___x_2377_ = lean_array_to_list(v_a_2370_);
v___x_2378_ = lean_array_to_list(v_a_2371_);
v___x_2379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2379_, 0, v___x_2377_);
lean_ctor_set(v___x_2379_, 1, v___x_2378_);
v___x_2380_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2380_, 0, v___x_2379_);
return v___x_2380_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_BasicAux_0__List_partitionM_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__0___boxed(lean_object* v_goals_2398_, lean_object* v_a_2399_, lean_object* v_a_2400_, lean_object* v_a_2401_, lean_object* v___y_2402_, lean_object* v___y_2403_, lean_object* v___y_2404_, lean_object* v___y_2405_, lean_object* v___y_2406_){
_start:
{
lean_object* v_res_2407_; 
v_res_2407_ = l___private_Init_Data_List_BasicAux_0__List_partitionM_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__0(v_goals_2398_, v_a_2399_, v_a_2400_, v_a_2401_, v___y_2402_, v___y_2403_, v___y_2404_, v___y_2405_);
lean_dec(v___y_2405_);
lean_dec_ref(v___y_2404_);
lean_dec(v___y_2403_);
lean_dec_ref(v___y_2402_);
return v_res_2407_;
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__3___redArg(lean_object* v_a_2408_, lean_object* v_a_2409_){
_start:
{
if (!lean_is_scalar(v_a_2408_))
{
lean_object* v_head_2411_; 
v_head_2411_ = lean_ctor_get(v_a_2408_, 0);
if (lean_obj_tag(v_head_2411_) == 0)
{
lean_object* v_tail_2412_; lean_object* v_val_2413_; lean_object* v___x_2414_; 
lean_inc_ref(v_head_2411_);
v_tail_2412_ = lean_ctor_get(v_a_2408_, 1);
lean_inc(v_tail_2412_);
lean_dec_ref_known(v_a_2408_, 2);
v_val_2413_ = lean_ctor_get(v_head_2411_, 0);
lean_inc(v_val_2413_);
lean_dec_ref_known(v_head_2411_, 1);
v___x_2414_ = lean_array_push(v_a_2409_, v_val_2413_);
v_a_2408_ = v_tail_2412_;
v_a_2409_ = v___x_2414_;
goto _start;
}
else
{
lean_object* v_tail_2416_; 
v_tail_2416_ = lean_ctor_get(v_a_2408_, 1);
lean_inc(v_tail_2416_);
lean_dec_ref_known(v_a_2408_, 2);
v_a_2408_ = v_tail_2416_;
goto _start;
}
}
else
{
lean_object* v___x_2410_; 
v___x_2410_ = lean_array_to_list(v_a_2409_);
return v___x_2410_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2___redArg(lean_object* v_f_2418_, lean_object* v_x_2419_, lean_object* v_x_2420_, lean_object* v___y_2421_, lean_object* v___y_2422_, lean_object* v___y_2423_, lean_object* v___y_2424_){
_start:
{
if (!lean_is_scalar(v_x_2419_))
{
lean_object* v_head_2428_; lean_object* v_tail_2429_; lean_object* v___x_2431_; uint8_t v_isShared_2432_; uint8_t v_isSharedCheck_2475_; 
v_head_2428_ = lean_ctor_get(v_x_2419_, 0);
v_tail_2429_ = lean_ctor_get(v_x_2419_, 1);
v_isSharedCheck_2475_ = !lean_is_exclusive(v_x_2419_);
if (v_isSharedCheck_2475_ == 0)
{
v___x_2431_ = v_x_2419_;
v_isShared_2432_ = v_isSharedCheck_2475_;
goto v_resetjp_2430_;
}
else
{
lean_inc(v_tail_2429_);
lean_inc(v_head_2428_);
lean_dec(v_x_2419_);
v___x_2431_ = lean_box(0);
v_isShared_2432_ = v_isSharedCheck_2475_;
goto v_resetjp_2430_;
}
v_resetjp_2430_:
{
lean_object* v_a_2434_; lean_object* v___x_2439_; 
v___x_2439_ = l_Lean_Meta_saveState___redArg(v___y_2422_, v___y_2424_);
if (lean_ptr_tag(v___x_2439_) == 0)
{
lean_object* v_a_2440_; lean_object* v___x_2441_; 
v_a_2440_ = lean_ctor_get(v___x_2439_, 0);
lean_inc(v_a_2440_);
lean_dec_ref_known(v___x_2439_, 1);
lean_inc_ref(v_f_2418_);
lean_inc(v___y_2424_);
lean_inc_ref(v___y_2423_);
lean_inc(v___y_2422_);
lean_inc_ref(v___y_2421_);
lean_inc(v_head_2428_);
v___x_2441_ = lean_apply_6(v_f_2418_, v_head_2428_, v___y_2421_, v___y_2422_, v___y_2423_, v___y_2424_, lean_box(0));
if (lean_ptr_tag(v___x_2441_) == 0)
{
lean_object* v_a_2442_; lean_object* v___x_2443_; 
lean_dec(v_a_2440_);
lean_dec(v_head_2428_);
v_a_2442_ = lean_ctor_get(v___x_2441_, 0);
lean_inc(v_a_2442_);
lean_dec_ref_known(v___x_2441_, 1);
v___x_2443_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2443_, 0, v_a_2442_);
v_a_2434_ = v___x_2443_;
goto v___jp_2433_;
}
else
{
lean_object* v_a_2444_; lean_object* v___x_2446_; uint8_t v_isShared_2447_; uint8_t v_isSharedCheck_2466_; 
v_a_2444_ = lean_ctor_get(v___x_2441_, 0);
v_isSharedCheck_2466_ = !lean_is_exclusive(v___x_2441_);
if (v_isSharedCheck_2466_ == 0)
{
v___x_2446_ = v___x_2441_;
v_isShared_2447_ = v_isSharedCheck_2466_;
goto v_resetjp_2445_;
}
else
{
lean_inc(v_a_2444_);
lean_dec(v___x_2441_);
v___x_2446_ = lean_box(0);
v_isShared_2447_ = v_isSharedCheck_2466_;
goto v_resetjp_2445_;
}
v_resetjp_2445_:
{
uint8_t v___x_2448_; 
v___x_2448_ = l_Lean_Exception_isInterrupt(v_a_2444_);
if (v___x_2448_ == 0)
{
uint8_t v___x_2449_; 
lean_inc(v_a_2444_);
v___x_2449_ = l_Lean_Exception_isRuntime(v_a_2444_);
if (v___x_2449_ == 0)
{
lean_object* v___x_2450_; 
lean_del_object(v___x_2446_);
lean_dec(v_a_2444_);
v___x_2450_ = l_Lean_Meta_SavedState_restore___redArg(v_a_2440_, v___y_2422_, v___y_2424_);
if (lean_ptr_tag(v___x_2450_) == 0)
{
lean_object* v___x_2451_; 
lean_dec_ref_known(v___x_2450_, 1);
v___x_2451_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2451_, 0, v_head_2428_);
v_a_2434_ = v___x_2451_;
goto v___jp_2433_;
}
else
{
lean_object* v_a_2452_; lean_object* v___x_2454_; uint8_t v_isShared_2455_; uint8_t v_isSharedCheck_2459_; 
lean_del_object(v___x_2431_);
lean_dec(v_tail_2429_);
lean_dec(v_head_2428_);
lean_dec(v_x_2420_);
lean_dec_ref(v_f_2418_);
v_a_2452_ = lean_ctor_get(v___x_2450_, 0);
v_isSharedCheck_2459_ = !lean_is_exclusive(v___x_2450_);
if (v_isSharedCheck_2459_ == 0)
{
v___x_2454_ = v___x_2450_;
v_isShared_2455_ = v_isSharedCheck_2459_;
goto v_resetjp_2453_;
}
else
{
lean_inc(v_a_2452_);
lean_dec(v___x_2450_);
v___x_2454_ = lean_box(0);
v_isShared_2455_ = v_isSharedCheck_2459_;
goto v_resetjp_2453_;
}
v_resetjp_2453_:
{
lean_object* v___x_2457_; 
if (v_isShared_2455_ == 0)
{
v___x_2457_ = v___x_2454_;
goto v_reusejp_2456_;
}
else
{
lean_object* v_reuseFailAlloc_2458_; 
v_reuseFailAlloc_2458_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2458_, 0, v_a_2452_);
v___x_2457_ = v_reuseFailAlloc_2458_;
goto v_reusejp_2456_;
}
v_reusejp_2456_:
{
return v___x_2457_;
}
}
}
}
else
{
lean_object* v___x_2461_; 
lean_dec(v_a_2440_);
lean_del_object(v___x_2431_);
lean_dec(v_tail_2429_);
lean_dec(v_head_2428_);
lean_dec(v_x_2420_);
lean_dec_ref(v_f_2418_);
if (v_isShared_2447_ == 0)
{
v___x_2461_ = v___x_2446_;
goto v_reusejp_2460_;
}
else
{
lean_object* v_reuseFailAlloc_2462_; 
v_reuseFailAlloc_2462_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2462_, 0, v_a_2444_);
v___x_2461_ = v_reuseFailAlloc_2462_;
goto v_reusejp_2460_;
}
v_reusejp_2460_:
{
return v___x_2461_;
}
}
}
else
{
lean_object* v___x_2464_; 
lean_dec(v_a_2440_);
lean_del_object(v___x_2431_);
lean_dec(v_tail_2429_);
lean_dec(v_head_2428_);
lean_dec(v_x_2420_);
lean_dec_ref(v_f_2418_);
if (v_isShared_2447_ == 0)
{
v___x_2464_ = v___x_2446_;
goto v_reusejp_2463_;
}
else
{
lean_object* v_reuseFailAlloc_2465_; 
v_reuseFailAlloc_2465_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2465_, 0, v_a_2444_);
v___x_2464_ = v_reuseFailAlloc_2465_;
goto v_reusejp_2463_;
}
v_reusejp_2463_:
{
return v___x_2464_;
}
}
}
}
}
else
{
lean_object* v_a_2467_; lean_object* v___x_2469_; uint8_t v_isShared_2470_; uint8_t v_isSharedCheck_2474_; 
lean_del_object(v___x_2431_);
lean_dec(v_tail_2429_);
lean_dec(v_head_2428_);
lean_dec(v_x_2420_);
lean_dec_ref(v_f_2418_);
v_a_2467_ = lean_ctor_get(v___x_2439_, 0);
v_isSharedCheck_2474_ = !lean_is_exclusive(v___x_2439_);
if (v_isSharedCheck_2474_ == 0)
{
v___x_2469_ = v___x_2439_;
v_isShared_2470_ = v_isSharedCheck_2474_;
goto v_resetjp_2468_;
}
else
{
lean_inc(v_a_2467_);
lean_dec(v___x_2439_);
v___x_2469_ = lean_box(0);
v_isShared_2470_ = v_isSharedCheck_2474_;
goto v_resetjp_2468_;
}
v_resetjp_2468_:
{
lean_object* v___x_2472_; 
if (v_isShared_2470_ == 0)
{
v___x_2472_ = v___x_2469_;
goto v_reusejp_2471_;
}
else
{
lean_object* v_reuseFailAlloc_2473_; 
v_reuseFailAlloc_2473_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2473_, 0, v_a_2467_);
v___x_2472_ = v_reuseFailAlloc_2473_;
goto v_reusejp_2471_;
}
v_reusejp_2471_:
{
return v___x_2472_;
}
}
}
v___jp_2433_:
{
lean_object* v___x_2436_; 
if (v_isShared_2432_ == 0)
{
lean_ctor_set(v___x_2431_, 1, v_x_2420_);
lean_ctor_set(v___x_2431_, 0, v_a_2434_);
v___x_2436_ = v___x_2431_;
goto v_reusejp_2435_;
}
else
{
lean_object* v_reuseFailAlloc_2438_; 
v_reuseFailAlloc_2438_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2438_, 0, v_a_2434_);
lean_ctor_set(v_reuseFailAlloc_2438_, 1, v_x_2420_);
v___x_2436_ = v_reuseFailAlloc_2438_;
goto v_reusejp_2435_;
}
v_reusejp_2435_:
{
v_x_2419_ = v_tail_2429_;
v_x_2420_ = v___x_2436_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_2426_; lean_object* v___x_2427_; 
lean_dec_ref(v_f_2418_);
v___x_2426_ = l_List_reverse___redArg(v_x_2420_);
v___x_2427_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2427_, 0, v___x_2426_);
return v___x_2427_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2___redArg___boxed(lean_object* v_f_2476_, lean_object* v_x_2477_, lean_object* v_x_2478_, lean_object* v___y_2479_, lean_object* v___y_2480_, lean_object* v___y_2481_, lean_object* v___y_2482_, lean_object* v___y_2483_){
_start:
{
lean_object* v_res_2484_; 
v_res_2484_ = l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2___redArg(v_f_2476_, v_x_2477_, v_x_2478_, v___y_2479_, v___y_2480_, v___y_2481_, v___y_2482_);
lean_dec(v___y_2482_);
lean_dec_ref(v___y_2481_);
lean_dec(v___y_2480_);
lean_dec_ref(v___y_2479_);
return v_res_2484_;
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__4___redArg(lean_object* v_a_2485_, lean_object* v_a_2486_){
_start:
{
if (!lean_is_scalar(v_a_2485_))
{
lean_object* v_head_2488_; 
v_head_2488_ = lean_ctor_get(v_a_2485_, 0);
if (lean_obj_tag(v_head_2488_) == 1)
{
lean_object* v_tail_2489_; lean_object* v_val_2490_; lean_object* v___x_2491_; 
lean_inc_ref(v_head_2488_);
v_tail_2489_ = lean_ctor_get(v_a_2485_, 1);
lean_inc(v_tail_2489_);
lean_dec_ref_known(v_a_2485_, 2);
v_val_2490_ = lean_ctor_get(v_head_2488_, 0);
lean_inc(v_val_2490_);
lean_dec_ref_known(v_head_2488_, 1);
v___x_2491_ = lean_array_push(v_a_2486_, v_val_2490_);
v_a_2485_ = v_tail_2489_;
v_a_2486_ = v___x_2491_;
goto _start;
}
else
{
lean_object* v_tail_2493_; 
v_tail_2493_ = lean_ctor_get(v_a_2485_, 1);
lean_inc(v_tail_2493_);
lean_dec_ref_known(v_a_2485_, 2);
v_a_2485_ = v_tail_2493_;
goto _start;
}
}
else
{
lean_object* v___x_2487_; 
v___x_2487_ = lean_array_to_list(v_a_2486_);
return v___x_2487_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___redArg(lean_object* v_L_2495_, lean_object* v_f_2496_, lean_object* v___y_2497_, lean_object* v___y_2498_, lean_object* v___y_2499_, lean_object* v___y_2500_){
_start:
{
lean_object* v___x_2502_; lean_object* v___x_2503_; 
v___x_2502_ = lean_box(0);
v___x_2503_ = l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2___redArg(v_f_2496_, v_L_2495_, v___x_2502_, v___y_2497_, v___y_2498_, v___y_2499_, v___y_2500_);
if (lean_ptr_tag(v___x_2503_) == 0)
{
lean_object* v_a_2504_; lean_object* v___x_2506_; uint8_t v_isShared_2507_; uint8_t v_isSharedCheck_2515_; 
v_a_2504_ = lean_ctor_get(v___x_2503_, 0);
v_isSharedCheck_2515_ = !lean_is_exclusive(v___x_2503_);
if (v_isSharedCheck_2515_ == 0)
{
v___x_2506_ = v___x_2503_;
v_isShared_2507_ = v_isSharedCheck_2515_;
goto v_resetjp_2505_;
}
else
{
lean_inc(v_a_2504_);
lean_dec(v___x_2503_);
v___x_2506_ = lean_box(0);
v_isShared_2507_ = v_isSharedCheck_2515_;
goto v_resetjp_2505_;
}
v_resetjp_2505_:
{
lean_object* v___x_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; lean_object* v___x_2511_; lean_object* v___x_2513_; 
v___x_2508_ = ((lean_object*)(l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__3___closed__0));
lean_inc(v_a_2504_);
v___x_2509_ = l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__3___redArg(v_a_2504_, v___x_2508_);
v___x_2510_ = l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__4___redArg(v_a_2504_, v___x_2508_);
v___x_2511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2511_, 0, v___x_2509_);
lean_ctor_set(v___x_2511_, 1, v___x_2510_);
if (v_isShared_2507_ == 0)
{
lean_ctor_set(v___x_2506_, 0, v___x_2511_);
v___x_2513_ = v___x_2506_;
goto v_reusejp_2512_;
}
else
{
lean_object* v_reuseFailAlloc_2514_; 
v_reuseFailAlloc_2514_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2514_, 0, v___x_2511_);
v___x_2513_ = v_reuseFailAlloc_2514_;
goto v_reusejp_2512_;
}
v_reusejp_2512_:
{
return v___x_2513_;
}
}
}
else
{
lean_object* v_a_2516_; lean_object* v___x_2518_; uint8_t v_isShared_2519_; uint8_t v_isSharedCheck_2523_; 
v_a_2516_ = lean_ctor_get(v___x_2503_, 0);
v_isSharedCheck_2523_ = !lean_is_exclusive(v___x_2503_);
if (v_isSharedCheck_2523_ == 0)
{
v___x_2518_ = v___x_2503_;
v_isShared_2519_ = v_isSharedCheck_2523_;
goto v_resetjp_2517_;
}
else
{
lean_inc(v_a_2516_);
lean_dec(v___x_2503_);
v___x_2518_ = lean_box(0);
v_isShared_2519_ = v_isSharedCheck_2523_;
goto v_resetjp_2517_;
}
v_resetjp_2517_:
{
lean_object* v___x_2521_; 
if (v_isShared_2519_ == 0)
{
v___x_2521_ = v___x_2518_;
goto v_reusejp_2520_;
}
else
{
lean_object* v_reuseFailAlloc_2522_; 
v_reuseFailAlloc_2522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2522_, 0, v_a_2516_);
v___x_2521_ = v_reuseFailAlloc_2522_;
goto v_reusejp_2520_;
}
v_reusejp_2520_:
{
return v___x_2521_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___redArg___boxed(lean_object* v_L_2524_, lean_object* v_f_2525_, lean_object* v___y_2526_, lean_object* v___y_2527_, lean_object* v___y_2528_, lean_object* v___y_2529_, lean_object* v___y_2530_){
_start:
{
lean_object* v_res_2531_; 
v_res_2531_ = l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___redArg(v_L_2524_, v_f_2525_, v___y_2526_, v___y_2527_, v___y_2528_, v___y_2529_);
lean_dec(v___y_2529_);
lean_dec_ref(v___y_2528_);
lean_dec(v___y_2527_);
lean_dec_ref(v___y_2526_);
return v_res_2531_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(uint8_t v___x_2532_, uint8_t v___x_2533_, lean_object* v_x_2534_, lean_object* v_x_2535_, lean_object* v___y_2536_){
_start:
{
if (!lean_is_scalar(v_x_2534_))
{
lean_object* v_head_2539_; lean_object* v_tail_2540_; lean_object* v___x_2542_; uint8_t v_isShared_2543_; uint8_t v_isSharedCheck_2554_; 
v_head_2539_ = lean_ctor_get(v_x_2534_, 0);
v_tail_2540_ = lean_ctor_get(v_x_2534_, 1);
v_isSharedCheck_2554_ = !lean_is_exclusive(v_x_2534_);
if (v_isSharedCheck_2554_ == 0)
{
v___x_2542_ = v_x_2534_;
v_isShared_2543_ = v_isSharedCheck_2554_;
goto v_resetjp_2541_;
}
else
{
lean_inc(v_tail_2540_);
lean_inc(v_head_2539_);
lean_dec(v_x_2534_);
v___x_2542_ = lean_box(0);
v_isShared_2543_ = v_isSharedCheck_2554_;
goto v_resetjp_2541_;
}
v_resetjp_2541_:
{
uint8_t v_a_2545_; lean_object* v___x_2551_; lean_object* v_a_2552_; uint8_t v___x_2553_; 
v___x_2551_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___redArg(v_head_2539_, v___y_2536_);
v_a_2552_ = lean_ctor_get(v___x_2551_, 0);
lean_inc(v_a_2552_);
lean_dec_ref(v___x_2551_);
v___x_2553_ = lean_unbox(v_a_2552_);
lean_dec(v_a_2552_);
if (v___x_2553_ == 0)
{
v_a_2545_ = v___x_2532_;
goto v___jp_2544_;
}
else
{
v_a_2545_ = v___x_2533_;
goto v___jp_2544_;
}
v___jp_2544_:
{
if (v_a_2545_ == 0)
{
lean_del_object(v___x_2542_);
lean_dec(v_head_2539_);
v_x_2534_ = v_tail_2540_;
goto _start;
}
else
{
lean_object* v___x_2548_; 
if (v_isShared_2543_ == 0)
{
lean_ctor_set(v___x_2542_, 1, v_x_2535_);
v___x_2548_ = v___x_2542_;
goto v_reusejp_2547_;
}
else
{
lean_object* v_reuseFailAlloc_2550_; 
v_reuseFailAlloc_2550_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2550_, 0, v_head_2539_);
lean_ctor_set(v_reuseFailAlloc_2550_, 1, v_x_2535_);
v___x_2548_ = v_reuseFailAlloc_2550_;
goto v_reusejp_2547_;
}
v_reusejp_2547_:
{
v_x_2534_ = v_tail_2540_;
v_x_2535_ = v___x_2548_;
goto _start;
}
}
}
}
}
else
{
lean_object* v___x_2538_; 
v___x_2538_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2538_, 0, v_x_2535_);
return v___x_2538_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg___boxed(lean_object* v___x_2555_, lean_object* v___x_2556_, lean_object* v_x_2557_, lean_object* v_x_2558_, lean_object* v___y_2559_, lean_object* v___y_2560_){
_start:
{
uint8_t v___x_45145__boxed_2561_; uint8_t v___x_45146__boxed_2562_; lean_object* v_res_2563_; 
v___x_45145__boxed_2561_ = lean_unbox(v___x_2555_);
v___x_45146__boxed_2562_ = lean_unbox(v___x_2556_);
v_res_2563_ = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(v___x_45145__boxed_2561_, v___x_45146__boxed_2562_, v_x_2557_, v_x_2558_, v___y_2559_);
lean_dec(v___y_2559_);
return v_res_2563_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2(void){
_start:
{
lean_object* v___x_2567_; lean_object* v___x_2568_; 
v___x_2567_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__1));
v___x_2568_ = l_Lean_stringToMessageData(v___x_2567_);
return v___x_2568_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(lean_object* v_cfg_2569_, lean_object* v_trace_2570_, lean_object* v_next_2571_, lean_object* v_orig_2572_, lean_object* v_goals_2573_, lean_object* v_remaining_2574_, lean_object* v_a_2575_, lean_object* v_a_2576_, lean_object* v_a_2577_, lean_object* v_a_2578_){
_start:
{
lean_object* v___f_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; 
lean_inc(v_orig_2572_);
lean_inc_ref(v_next_2571_);
lean_inc(v_trace_2570_);
lean_inc_ref(v_cfg_2569_);
v___f_2580_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__0___boxed), 10, 4);
lean_closure_set(v___f_2580_, 0, v_cfg_2569_);
lean_closure_set(v___f_2580_, 1, v_trace_2570_);
lean_closure_set(v___f_2580_, 2, v_next_2571_);
lean_closure_set(v___f_2580_, 3, v_orig_2572_);
v___x_2581_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__0));
lean_inc(v_remaining_2574_);
lean_inc(v_goals_2573_);
v___x_2582_ = l___private_Init_Data_List_BasicAux_0__List_partitionM_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__0(v_goals_2573_, v_remaining_2574_, v___x_2581_, v___x_2581_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
if (lean_ptr_tag(v___x_2582_) == 0)
{
lean_object* v_a_2583_; lean_object* v_fst_2584_; lean_object* v_snd_2585_; lean_object* v___x_2587_; uint8_t v_isShared_2588_; uint8_t v_isSharedCheck_3226_; 
v_a_2583_ = lean_ctor_get(v___x_2582_, 0);
lean_inc(v_a_2583_);
lean_dec_ref_known(v___x_2582_, 1);
v_fst_2584_ = lean_ctor_get(v_a_2583_, 0);
v_snd_2585_ = lean_ctor_get(v_a_2583_, 1);
v_isSharedCheck_3226_ = !lean_is_exclusive(v_a_2583_);
if (v_isSharedCheck_3226_ == 0)
{
v___x_2587_ = v_a_2583_;
v_isShared_2588_ = v_isSharedCheck_3226_;
goto v_resetjp_2586_;
}
else
{
lean_inc(v_snd_2585_);
lean_inc(v_fst_2584_);
lean_dec(v_a_2583_);
v___x_2587_ = lean_box(0);
v_isShared_2588_ = v_isSharedCheck_3226_;
goto v_resetjp_2586_;
}
v_resetjp_2586_:
{
uint8_t v___x_2589_; 
v___x_2589_ = l_List_isEmpty___redArg(v_fst_2584_);
if (v___x_2589_ == 0)
{
lean_object* v_toCold_2590_; lean_object* v_options_2591_; uint8_t v_hasTrace_2592_; 
lean_dec(v_remaining_2574_);
v_toCold_2590_ = lean_ctor_get(v_a_2577_, 0);
v_options_2591_ = lean_ctor_get(v_toCold_2590_, 2);
v_hasTrace_2592_ = lean_ctor_get_uint8(v_options_2591_, sizeof(void*)*1);
if (v_hasTrace_2592_ == 0)
{
lean_object* v___x_2593_; 
lean_del_object(v___x_2587_);
v___x_2593_ = l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___redArg(v_fst_2584_, v___f_2580_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
if (lean_ptr_tag(v___x_2593_) == 0)
{
lean_object* v_a_2594_; lean_object* v___x_2596_; uint8_t v_isShared_2597_; uint8_t v_isSharedCheck_2653_; 
v_a_2594_ = lean_ctor_get(v___x_2593_, 0);
v_isSharedCheck_2653_ = !lean_is_exclusive(v___x_2593_);
if (v_isSharedCheck_2653_ == 0)
{
v___x_2596_ = v___x_2593_;
v_isShared_2597_ = v_isSharedCheck_2653_;
goto v_resetjp_2595_;
}
else
{
lean_inc(v_a_2594_);
lean_dec(v___x_2593_);
v___x_2596_ = lean_box(0);
v_isShared_2597_ = v_isSharedCheck_2653_;
goto v_resetjp_2595_;
}
v_resetjp_2595_:
{
lean_object* v_fst_2598_; lean_object* v_snd_2599_; lean_object* v___x_2600_; lean_object* v_a_2602_; lean_object* v___x_2608_; lean_object* v___x_2609_; 
v_fst_2598_ = lean_ctor_get(v_a_2594_, 0);
lean_inc(v_fst_2598_);
v_snd_2599_ = lean_ctor_get(v_a_2594_, 1);
lean_inc(v_snd_2599_);
lean_dec(v_a_2594_);
v___x_2600_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__3(v_snd_2599_, v___x_2581_);
v___x_2608_ = lean_box(0);
v___x_2609_ = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4___redArg(v___x_2589_, v_goals_2573_, v___x_2608_, v_a_2576_);
if (lean_ptr_tag(v___x_2609_) == 0)
{
lean_object* v_a_2610_; uint8_t v_commitIndependentGoals_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; 
v_a_2610_ = lean_ctor_get(v___x_2609_, 0);
lean_inc(v_a_2610_);
lean_dec_ref_known(v___x_2609_, 1);
v_commitIndependentGoals_2611_ = lean_ctor_get_uint8(v_cfg_2569_, sizeof(void*)*4);
v___x_2612_ = l_List_reverse___redArg(v_a_2610_);
lean_inc(v___x_2600_);
v___x_2613_ = l_List_appendTR___redArg(v___x_2612_, v___x_2600_);
if (v_commitIndependentGoals_2611_ == 0)
{
lean_del_object(v___x_2596_);
goto v___jp_2614_;
}
else
{
uint8_t v___x_2628_; 
v___x_2628_ = l_List_isEmpty___redArg(v___x_2600_);
if (v___x_2628_ == 0)
{
lean_object* v___x_2629_; 
v___x_2629_ = l_Lean_Meta_saveState___redArg(v_a_2576_, v_a_2578_);
if (lean_ptr_tag(v___x_2629_) == 0)
{
lean_object* v_a_2630_; lean_object* v___x_2631_; 
v_a_2630_ = lean_ctor_get(v___x_2629_, 0);
lean_inc(v_a_2630_);
lean_dec_ref_known(v___x_2629_, 1);
lean_inc(v_snd_2585_);
v___x_2631_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2569_, v_trace_2570_, v_next_2571_, v_orig_2572_, v___x_2613_, v_snd_2585_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
if (lean_ptr_tag(v___x_2631_) == 0)
{
lean_object* v_a_2632_; 
lean_dec(v_a_2630_);
lean_dec(v_snd_2585_);
v_a_2632_ = lean_ctor_get(v___x_2631_, 0);
lean_inc(v_a_2632_);
lean_dec_ref_known(v___x_2631_, 1);
v_a_2602_ = v_a_2632_;
goto v___jp_2601_;
}
else
{
lean_object* v_a_2633_; uint8_t v___x_2634_; 
v_a_2633_ = lean_ctor_get(v___x_2631_, 0);
v___x_2634_ = l_Lean_Exception_isInterrupt(v_a_2633_);
if (v___x_2634_ == 0)
{
uint8_t v___x_2635_; 
lean_inc(v_a_2633_);
v___x_2635_ = l_Lean_Exception_isRuntime(v_a_2633_);
if (v___x_2635_ == 0)
{
lean_object* v___x_2636_; 
lean_dec_ref_known(v___x_2631_, 1);
v___x_2636_ = l_Lean_Meta_SavedState_restore___redArg(v_a_2630_, v_a_2576_, v_a_2578_);
if (lean_ptr_tag(v___x_2636_) == 0)
{
lean_dec_ref_known(v___x_2636_, 1);
v_a_2602_ = v_snd_2585_;
goto v___jp_2601_;
}
else
{
lean_object* v_a_2637_; lean_object* v___x_2639_; uint8_t v_isShared_2640_; uint8_t v_isSharedCheck_2644_; 
lean_dec(v___x_2600_);
lean_dec(v_fst_2598_);
lean_del_object(v___x_2596_);
lean_dec(v_snd_2585_);
v_a_2637_ = lean_ctor_get(v___x_2636_, 0);
v_isSharedCheck_2644_ = !lean_is_exclusive(v___x_2636_);
if (v_isSharedCheck_2644_ == 0)
{
v___x_2639_ = v___x_2636_;
v_isShared_2640_ = v_isSharedCheck_2644_;
goto v_resetjp_2638_;
}
else
{
lean_inc(v_a_2637_);
lean_dec(v___x_2636_);
v___x_2639_ = lean_box(0);
v_isShared_2640_ = v_isSharedCheck_2644_;
goto v_resetjp_2638_;
}
v_resetjp_2638_:
{
lean_object* v___x_2642_; 
if (v_isShared_2640_ == 0)
{
v___x_2642_ = v___x_2639_;
goto v_reusejp_2641_;
}
else
{
lean_object* v_reuseFailAlloc_2643_; 
v_reuseFailAlloc_2643_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2643_, 0, v_a_2637_);
v___x_2642_ = v_reuseFailAlloc_2643_;
goto v_reusejp_2641_;
}
v_reusejp_2641_:
{
return v___x_2642_;
}
}
}
}
else
{
lean_dec(v_a_2630_);
lean_dec(v___x_2600_);
lean_dec(v_fst_2598_);
lean_del_object(v___x_2596_);
lean_dec(v_snd_2585_);
return v___x_2631_;
}
}
else
{
lean_dec(v_a_2630_);
lean_dec(v___x_2600_);
lean_dec(v_fst_2598_);
lean_del_object(v___x_2596_);
lean_dec(v_snd_2585_);
return v___x_2631_;
}
}
}
else
{
lean_object* v_a_2645_; lean_object* v___x_2647_; uint8_t v_isShared_2648_; uint8_t v_isSharedCheck_2652_; 
lean_dec(v___x_2613_);
lean_dec(v___x_2600_);
lean_dec(v_fst_2598_);
lean_del_object(v___x_2596_);
lean_dec(v_snd_2585_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec(v_trace_2570_);
lean_dec_ref(v_cfg_2569_);
v_a_2645_ = lean_ctor_get(v___x_2629_, 0);
v_isSharedCheck_2652_ = !lean_is_exclusive(v___x_2629_);
if (v_isSharedCheck_2652_ == 0)
{
v___x_2647_ = v___x_2629_;
v_isShared_2648_ = v_isSharedCheck_2652_;
goto v_resetjp_2646_;
}
else
{
lean_inc(v_a_2645_);
lean_dec(v___x_2629_);
v___x_2647_ = lean_box(0);
v_isShared_2648_ = v_isSharedCheck_2652_;
goto v_resetjp_2646_;
}
v_resetjp_2646_:
{
lean_object* v___x_2650_; 
if (v_isShared_2648_ == 0)
{
v___x_2650_ = v___x_2647_;
goto v_reusejp_2649_;
}
else
{
lean_object* v_reuseFailAlloc_2651_; 
v_reuseFailAlloc_2651_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2651_, 0, v_a_2645_);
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
lean_del_object(v___x_2596_);
goto v___jp_2614_;
}
}
v___jp_2614_:
{
uint8_t v___x_2615_; 
v___x_2615_ = l_List_isEmpty___redArg(v_fst_2598_);
lean_dec(v_fst_2598_);
if (v___x_2615_ == 0)
{
lean_object* v___x_2616_; lean_object* v___x_2617_; 
lean_dec(v___x_2613_);
lean_dec(v___x_2600_);
lean_dec(v_snd_2585_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec(v_trace_2570_);
lean_dec_ref(v_cfg_2569_);
v___x_2616_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2);
v___x_2617_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v___x_2616_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
return v___x_2617_;
}
else
{
lean_object* v___x_2618_; 
v___x_2618_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2569_, v_trace_2570_, v_next_2571_, v_orig_2572_, v___x_2613_, v_snd_2585_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
if (lean_ptr_tag(v___x_2618_) == 0)
{
lean_object* v_a_2619_; lean_object* v___x_2621_; uint8_t v_isShared_2622_; uint8_t v_isSharedCheck_2627_; 
v_a_2619_ = lean_ctor_get(v___x_2618_, 0);
v_isSharedCheck_2627_ = !lean_is_exclusive(v___x_2618_);
if (v_isSharedCheck_2627_ == 0)
{
v___x_2621_ = v___x_2618_;
v_isShared_2622_ = v_isSharedCheck_2627_;
goto v_resetjp_2620_;
}
else
{
lean_inc(v_a_2619_);
lean_dec(v___x_2618_);
v___x_2621_ = lean_box(0);
v_isShared_2622_ = v_isSharedCheck_2627_;
goto v_resetjp_2620_;
}
v_resetjp_2620_:
{
lean_object* v___x_2623_; lean_object* v___x_2625_; 
v___x_2623_ = l_List_appendTR___redArg(v___x_2600_, v_a_2619_);
if (v_isShared_2622_ == 0)
{
lean_ctor_set(v___x_2621_, 0, v___x_2623_);
v___x_2625_ = v___x_2621_;
goto v_reusejp_2624_;
}
else
{
lean_object* v_reuseFailAlloc_2626_; 
v_reuseFailAlloc_2626_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2626_, 0, v___x_2623_);
v___x_2625_ = v_reuseFailAlloc_2626_;
goto v_reusejp_2624_;
}
v_reusejp_2624_:
{
return v___x_2625_;
}
}
}
else
{
lean_dec(v___x_2600_);
return v___x_2618_;
}
}
}
}
else
{
lean_dec(v___x_2600_);
lean_dec(v_fst_2598_);
lean_del_object(v___x_2596_);
lean_dec(v_snd_2585_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec(v_trace_2570_);
lean_dec_ref(v_cfg_2569_);
return v___x_2609_;
}
v___jp_2601_:
{
lean_object* v___x_2603_; lean_object* v___x_2604_; lean_object* v___x_2606_; 
v___x_2603_ = l_List_appendTR___redArg(v___x_2600_, v_fst_2598_);
v___x_2604_ = l_List_appendTR___redArg(v___x_2603_, v_a_2602_);
if (v_isShared_2597_ == 0)
{
lean_ctor_set(v___x_2596_, 0, v___x_2604_);
v___x_2606_ = v___x_2596_;
goto v_reusejp_2605_;
}
else
{
lean_object* v_reuseFailAlloc_2607_; 
v_reuseFailAlloc_2607_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2607_, 0, v___x_2604_);
v___x_2606_ = v_reuseFailAlloc_2607_;
goto v_reusejp_2605_;
}
v_reusejp_2605_:
{
return v___x_2606_;
}
}
}
}
else
{
lean_object* v_a_2654_; lean_object* v___x_2656_; uint8_t v_isShared_2657_; uint8_t v_isSharedCheck_2661_; 
lean_dec(v_snd_2585_);
lean_dec(v_goals_2573_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec(v_trace_2570_);
lean_dec_ref(v_cfg_2569_);
v_a_2654_ = lean_ctor_get(v___x_2593_, 0);
v_isSharedCheck_2661_ = !lean_is_exclusive(v___x_2593_);
if (v_isSharedCheck_2661_ == 0)
{
v___x_2656_ = v___x_2593_;
v_isShared_2657_ = v_isSharedCheck_2661_;
goto v_resetjp_2655_;
}
else
{
lean_inc(v_a_2654_);
lean_dec(v___x_2593_);
v___x_2656_ = lean_box(0);
v_isShared_2657_ = v_isSharedCheck_2661_;
goto v_resetjp_2655_;
}
v_resetjp_2655_:
{
lean_object* v___x_2659_; 
if (v_isShared_2657_ == 0)
{
v___x_2659_ = v___x_2656_;
goto v_reusejp_2658_;
}
else
{
lean_object* v_reuseFailAlloc_2660_; 
v_reuseFailAlloc_2660_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2660_, 0, v_a_2654_);
v___x_2659_ = v_reuseFailAlloc_2660_;
goto v_reusejp_2658_;
}
v_reusejp_2658_:
{
return v___x_2659_;
}
}
}
}
else
{
lean_object* v_inheritedTraceOptions_2662_; lean_object* v___f_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; lean_object* v___x_2666_; uint8_t v___x_2667_; lean_object* v___y_2669_; lean_object* v___y_2670_; lean_object* v_a_2671_; lean_object* v___y_2683_; lean_object* v___y_2684_; lean_object* v_a_2685_; lean_object* v___y_2688_; lean_object* v___y_2689_; lean_object* v___y_2690_; lean_object* v___y_2691_; lean_object* v_a_2692_; lean_object* v___y_2696_; lean_object* v___y_2697_; lean_object* v_a_2698_; lean_object* v___y_2701_; lean_object* v___y_2702_; lean_object* v___y_2703_; lean_object* v___y_2707_; lean_object* v___y_2708_; lean_object* v___y_2709_; uint8_t v___y_2710_; lean_object* v___y_2711_; lean_object* v___y_2712_; lean_object* v_a_2713_; lean_object* v___y_2723_; lean_object* v___y_2724_; lean_object* v___y_2725_; uint8_t v___y_2726_; lean_object* v___y_2727_; lean_object* v___y_2728_; lean_object* v_a_2729_; lean_object* v___y_2732_; lean_object* v___y_2733_; lean_object* v___y_2734_; uint8_t v___y_2735_; lean_object* v___y_2736_; lean_object* v___y_2737_; lean_object* v_a_2738_; lean_object* v___y_2741_; lean_object* v___y_2742_; lean_object* v___y_2743_; lean_object* v___y_2744_; uint8_t v___y_2745_; lean_object* v___y_2746_; lean_object* v___y_2747_; lean_object* v___y_2748_; lean_object* v___y_2749_; lean_object* v___y_2760_; lean_object* v___y_2761_; lean_object* v___y_2762_; uint8_t v___y_2763_; lean_object* v___y_2764_; lean_object* v___y_2765_; lean_object* v___y_2766_; lean_object* v___y_2767_; lean_object* v_a_2768_; lean_object* v___y_2772_; lean_object* v___y_2773_; lean_object* v___y_2774_; uint8_t v___y_2775_; lean_object* v___y_2776_; uint8_t v___y_2777_; lean_object* v___y_2778_; lean_object* v___y_2779_; lean_object* v___y_2802_; lean_object* v___y_2803_; lean_object* v___y_2804_; lean_object* v___y_2805_; lean_object* v___y_2806_; lean_object* v___y_2815_; lean_object* v___y_2816_; lean_object* v_a_2817_; lean_object* v___y_2830_; lean_object* v___y_2831_; lean_object* v_a_2832_; lean_object* v___y_2835_; lean_object* v___y_2836_; lean_object* v_a_2837_; lean_object* v___y_2840_; lean_object* v___y_2841_; lean_object* v___y_2842_; lean_object* v___y_2843_; lean_object* v_a_2844_; lean_object* v___y_2848_; lean_object* v___y_2849_; lean_object* v___y_2850_; lean_object* v___y_2854_; lean_object* v___y_2855_; lean_object* v___y_2856_; lean_object* v___y_2857_; lean_object* v___y_2858_; lean_object* v___y_2867_; lean_object* v___y_2868_; lean_object* v___y_2869_; uint8_t v___y_2870_; lean_object* v___y_2871_; lean_object* v___y_2872_; lean_object* v_a_2873_; lean_object* v___y_2886_; lean_object* v___y_2887_; uint8_t v___y_2888_; lean_object* v___y_2889_; lean_object* v___y_2890_; lean_object* v___y_2891_; lean_object* v_a_2892_; lean_object* v___y_2895_; lean_object* v___y_2896_; uint8_t v___y_2897_; lean_object* v___y_2898_; lean_object* v___y_2899_; lean_object* v___y_2900_; lean_object* v_a_2901_; lean_object* v___y_2904_; lean_object* v___y_2905_; lean_object* v___y_2906_; lean_object* v___y_2907_; uint8_t v___y_2908_; lean_object* v___y_2909_; lean_object* v___y_2910_; lean_object* v___y_2911_; lean_object* v_a_2912_; lean_object* v___y_2916_; lean_object* v___y_2917_; lean_object* v___y_2918_; lean_object* v___y_2919_; uint8_t v___y_2920_; lean_object* v___y_2921_; lean_object* v___y_2922_; lean_object* v___y_2923_; lean_object* v___y_2924_; lean_object* v___y_2935_; uint8_t v___y_2936_; lean_object* v___y_2937_; lean_object* v___y_2938_; lean_object* v___y_2939_; lean_object* v___y_2940_; lean_object* v___y_2941_; 
v_inheritedTraceOptions_2662_ = lean_ctor_get(v_toCold_2590_, 11);
lean_inc(v_snd_2585_);
lean_inc(v_fst_2584_);
v___f_2663_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___boxed), 8, 2);
lean_closure_set(v___f_2663_, 0, v_fst_2584_);
lean_closure_set(v___f_2663_, 1, v_snd_2585_);
v___x_2664_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__8));
v___x_2665_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_2570_);
v___x_2666_ = l_Lean_Name_append(v___x_2665_, v_trace_2570_);
v___x_2667_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2662_, v_options_2591_, v___x_2666_);
lean_dec(v___x_2666_);
if (v___x_2667_ == 0)
{
lean_object* v___x_3032_; uint8_t v___x_3033_; 
v___x_3032_ = l_Lean_trace_profiler;
v___x_3033_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_2591_, v___x_3032_);
if (v___x_3033_ == 0)
{
lean_object* v___x_3034_; 
lean_dec_ref(v___f_2663_);
lean_del_object(v___x_2587_);
v___x_3034_ = l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___redArg(v_fst_2584_, v___f_2580_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
if (lean_ptr_tag(v___x_3034_) == 0)
{
lean_object* v_a_3035_; lean_object* v___x_3037_; uint8_t v_isShared_3038_; uint8_t v_isSharedCheck_3214_; 
v_a_3035_ = lean_ctor_get(v___x_3034_, 0);
v_isSharedCheck_3214_ = !lean_is_exclusive(v___x_3034_);
if (v_isSharedCheck_3214_ == 0)
{
v___x_3037_ = v___x_3034_;
v_isShared_3038_ = v_isSharedCheck_3214_;
goto v_resetjp_3036_;
}
else
{
lean_inc(v_a_3035_);
lean_dec(v___x_3034_);
v___x_3037_ = lean_box(0);
v_isShared_3038_ = v_isSharedCheck_3214_;
goto v_resetjp_3036_;
}
v_resetjp_3036_:
{
lean_object* v_fst_3039_; lean_object* v_snd_3040_; lean_object* v___x_3042_; uint8_t v_isShared_3043_; uint8_t v_isSharedCheck_3213_; 
v_fst_3039_ = lean_ctor_get(v_a_3035_, 0);
v_snd_3040_ = lean_ctor_get(v_a_3035_, 1);
v_isSharedCheck_3213_ = !lean_is_exclusive(v_a_3035_);
if (v_isSharedCheck_3213_ == 0)
{
v___x_3042_ = v_a_3035_;
v_isShared_3043_ = v_isSharedCheck_3213_;
goto v_resetjp_3041_;
}
else
{
lean_inc(v_snd_3040_);
lean_inc(v_fst_3039_);
lean_dec(v_a_3035_);
v___x_3042_ = lean_box(0);
v_isShared_3043_ = v_isSharedCheck_3213_;
goto v_resetjp_3041_;
}
v_resetjp_3041_:
{
lean_object* v___x_3044_; lean_object* v_a_3046_; lean_object* v___x_3052_; 
v___x_3044_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__3(v_snd_3040_, v___x_2581_);
v___x_3052_ = lean_box(0);
if (v___x_2667_ == 0)
{
lean_object* v___x_3053_; 
lean_del_object(v___x_3042_);
v___x_3053_ = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(v_hasTrace_2592_, v___x_2589_, v_goals_2573_, v___x_3052_, v_a_2576_);
if (lean_ptr_tag(v___x_3053_) == 0)
{
lean_object* v_a_3054_; uint8_t v_commitIndependentGoals_3055_; lean_object* v___x_3056_; lean_object* v___x_3057_; 
v_a_3054_ = lean_ctor_get(v___x_3053_, 0);
lean_inc(v_a_3054_);
lean_dec_ref_known(v___x_3053_, 1);
v_commitIndependentGoals_3055_ = lean_ctor_get_uint8(v_cfg_2569_, sizeof(void*)*4);
v___x_3056_ = l_List_reverse___redArg(v_a_3054_);
lean_inc(v___x_3044_);
v___x_3057_ = l_List_appendTR___redArg(v___x_3056_, v___x_3044_);
if (v_commitIndependentGoals_3055_ == 0)
{
lean_del_object(v___x_3037_);
goto v___jp_3058_;
}
else
{
uint8_t v___x_3072_; 
v___x_3072_ = l_List_isEmpty___redArg(v___x_3044_);
if (v___x_3072_ == 0)
{
lean_object* v___x_3073_; 
v___x_3073_ = l_Lean_Meta_saveState___redArg(v_a_2576_, v_a_2578_);
if (lean_ptr_tag(v___x_3073_) == 0)
{
lean_object* v_a_3074_; lean_object* v___x_3075_; 
v_a_3074_ = lean_ctor_get(v___x_3073_, 0);
lean_inc(v_a_3074_);
lean_dec_ref_known(v___x_3073_, 1);
lean_inc(v_snd_2585_);
v___x_3075_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2569_, v_trace_2570_, v_next_2571_, v_orig_2572_, v___x_3057_, v_snd_2585_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
if (lean_ptr_tag(v___x_3075_) == 0)
{
lean_object* v_a_3076_; 
lean_dec(v_a_3074_);
lean_dec(v_snd_2585_);
v_a_3076_ = lean_ctor_get(v___x_3075_, 0);
lean_inc(v_a_3076_);
lean_dec_ref_known(v___x_3075_, 1);
v_a_3046_ = v_a_3076_;
goto v___jp_3045_;
}
else
{
lean_object* v_a_3077_; uint8_t v___x_3078_; 
v_a_3077_ = lean_ctor_get(v___x_3075_, 0);
v___x_3078_ = l_Lean_Exception_isInterrupt(v_a_3077_);
if (v___x_3078_ == 0)
{
uint8_t v___x_3079_; 
lean_inc(v_a_3077_);
v___x_3079_ = l_Lean_Exception_isRuntime(v_a_3077_);
if (v___x_3079_ == 0)
{
lean_object* v___x_3080_; 
lean_dec_ref_known(v___x_3075_, 1);
v___x_3080_ = l_Lean_Meta_SavedState_restore___redArg(v_a_3074_, v_a_2576_, v_a_2578_);
if (lean_ptr_tag(v___x_3080_) == 0)
{
lean_dec_ref_known(v___x_3080_, 1);
v_a_3046_ = v_snd_2585_;
goto v___jp_3045_;
}
else
{
lean_object* v_a_3081_; lean_object* v___x_3083_; uint8_t v_isShared_3084_; uint8_t v_isSharedCheck_3088_; 
lean_dec(v___x_3044_);
lean_dec(v_fst_3039_);
lean_del_object(v___x_3037_);
lean_dec(v_snd_2585_);
v_a_3081_ = lean_ctor_get(v___x_3080_, 0);
v_isSharedCheck_3088_ = !lean_is_exclusive(v___x_3080_);
if (v_isSharedCheck_3088_ == 0)
{
v___x_3083_ = v___x_3080_;
v_isShared_3084_ = v_isSharedCheck_3088_;
goto v_resetjp_3082_;
}
else
{
lean_inc(v_a_3081_);
lean_dec(v___x_3080_);
v___x_3083_ = lean_box(0);
v_isShared_3084_ = v_isSharedCheck_3088_;
goto v_resetjp_3082_;
}
v_resetjp_3082_:
{
lean_object* v___x_3086_; 
if (v_isShared_3084_ == 0)
{
v___x_3086_ = v___x_3083_;
goto v_reusejp_3085_;
}
else
{
lean_object* v_reuseFailAlloc_3087_; 
v_reuseFailAlloc_3087_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3087_, 0, v_a_3081_);
v___x_3086_ = v_reuseFailAlloc_3087_;
goto v_reusejp_3085_;
}
v_reusejp_3085_:
{
return v___x_3086_;
}
}
}
}
else
{
lean_dec(v_a_3074_);
lean_dec(v___x_3044_);
lean_dec(v_fst_3039_);
lean_del_object(v___x_3037_);
lean_dec(v_snd_2585_);
return v___x_3075_;
}
}
else
{
lean_dec(v_a_3074_);
lean_dec(v___x_3044_);
lean_dec(v_fst_3039_);
lean_del_object(v___x_3037_);
lean_dec(v_snd_2585_);
return v___x_3075_;
}
}
}
else
{
lean_object* v_a_3089_; lean_object* v___x_3091_; uint8_t v_isShared_3092_; uint8_t v_isSharedCheck_3096_; 
lean_dec(v___x_3057_);
lean_dec(v___x_3044_);
lean_dec(v_fst_3039_);
lean_del_object(v___x_3037_);
lean_dec(v_snd_2585_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec(v_trace_2570_);
lean_dec_ref(v_cfg_2569_);
v_a_3089_ = lean_ctor_get(v___x_3073_, 0);
v_isSharedCheck_3096_ = !lean_is_exclusive(v___x_3073_);
if (v_isSharedCheck_3096_ == 0)
{
v___x_3091_ = v___x_3073_;
v_isShared_3092_ = v_isSharedCheck_3096_;
goto v_resetjp_3090_;
}
else
{
lean_inc(v_a_3089_);
lean_dec(v___x_3073_);
v___x_3091_ = lean_box(0);
v_isShared_3092_ = v_isSharedCheck_3096_;
goto v_resetjp_3090_;
}
v_resetjp_3090_:
{
lean_object* v___x_3094_; 
if (v_isShared_3092_ == 0)
{
v___x_3094_ = v___x_3091_;
goto v_reusejp_3093_;
}
else
{
lean_object* v_reuseFailAlloc_3095_; 
v_reuseFailAlloc_3095_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3095_, 0, v_a_3089_);
v___x_3094_ = v_reuseFailAlloc_3095_;
goto v_reusejp_3093_;
}
v_reusejp_3093_:
{
return v___x_3094_;
}
}
}
}
else
{
lean_del_object(v___x_3037_);
goto v___jp_3058_;
}
}
v___jp_3058_:
{
uint8_t v___x_3059_; 
v___x_3059_ = l_List_isEmpty___redArg(v_fst_3039_);
lean_dec(v_fst_3039_);
if (v___x_3059_ == 0)
{
lean_object* v___x_3060_; lean_object* v___x_3061_; 
lean_dec(v___x_3057_);
lean_dec(v___x_3044_);
lean_dec(v_snd_2585_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec(v_trace_2570_);
lean_dec_ref(v_cfg_2569_);
v___x_3060_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2);
v___x_3061_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v___x_3060_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
return v___x_3061_;
}
else
{
lean_object* v___x_3062_; 
v___x_3062_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2569_, v_trace_2570_, v_next_2571_, v_orig_2572_, v___x_3057_, v_snd_2585_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
if (lean_ptr_tag(v___x_3062_) == 0)
{
lean_object* v_a_3063_; lean_object* v___x_3065_; uint8_t v_isShared_3066_; uint8_t v_isSharedCheck_3071_; 
v_a_3063_ = lean_ctor_get(v___x_3062_, 0);
v_isSharedCheck_3071_ = !lean_is_exclusive(v___x_3062_);
if (v_isSharedCheck_3071_ == 0)
{
v___x_3065_ = v___x_3062_;
v_isShared_3066_ = v_isSharedCheck_3071_;
goto v_resetjp_3064_;
}
else
{
lean_inc(v_a_3063_);
lean_dec(v___x_3062_);
v___x_3065_ = lean_box(0);
v_isShared_3066_ = v_isSharedCheck_3071_;
goto v_resetjp_3064_;
}
v_resetjp_3064_:
{
lean_object* v___x_3067_; lean_object* v___x_3069_; 
v___x_3067_ = l_List_appendTR___redArg(v___x_3044_, v_a_3063_);
if (v_isShared_3066_ == 0)
{
lean_ctor_set(v___x_3065_, 0, v___x_3067_);
v___x_3069_ = v___x_3065_;
goto v_reusejp_3068_;
}
else
{
lean_object* v_reuseFailAlloc_3070_; 
v_reuseFailAlloc_3070_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3070_, 0, v___x_3067_);
v___x_3069_ = v_reuseFailAlloc_3070_;
goto v_reusejp_3068_;
}
v_reusejp_3068_:
{
return v___x_3069_;
}
}
}
else
{
lean_dec(v___x_3044_);
return v___x_3062_;
}
}
}
}
else
{
lean_dec(v___x_3044_);
lean_dec(v_fst_3039_);
lean_del_object(v___x_3037_);
lean_dec(v_snd_2585_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec(v_trace_2570_);
lean_dec_ref(v_cfg_2569_);
return v___x_3053_;
}
}
else
{
lean_object* v___f_3097_; lean_object* v___x_3098_; 
lean_del_object(v___x_3037_);
lean_inc(v___x_3044_);
lean_inc(v_fst_3039_);
v___f_3097_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___boxed), 8, 2);
lean_closure_set(v___f_3097_, 0, v_fst_3039_);
lean_closure_set(v___f_3097_, 1, v___x_3044_);
v___x_3098_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_2578_);
if (lean_ptr_tag(v___x_3098_) == 0)
{
lean_object* v_a_3099_; lean_object* v___x_3100_; uint8_t v___x_3101_; 
v_a_3099_ = lean_ctor_get(v___x_3098_, 0);
lean_inc(v_a_3099_);
lean_dec_ref_known(v___x_3098_, 1);
v___x_3100_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3101_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_2591_, v___x_3100_);
if (v___x_3101_ == 0)
{
lean_object* v___x_3102_; lean_object* v_a_3104_; lean_object* v_a_3119_; lean_object* v_a_3122_; lean_object* v_a_3126_; lean_object* v___x_3128_; 
v___x_3102_ = lean_io_mono_nanos_now();
v___x_3128_ = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(v_hasTrace_2592_, v___x_2589_, v_goals_2573_, v___x_3052_, v_a_2576_);
if (lean_ptr_tag(v___x_3128_) == 0)
{
lean_object* v_a_3129_; uint8_t v_commitIndependentGoals_3130_; lean_object* v___x_3131_; lean_object* v___x_3132_; 
v_a_3129_ = lean_ctor_get(v___x_3128_, 0);
lean_inc(v_a_3129_);
lean_dec_ref_known(v___x_3128_, 1);
v_commitIndependentGoals_3130_ = lean_ctor_get_uint8(v_cfg_2569_, sizeof(void*)*4);
v___x_3131_ = l_List_reverse___redArg(v_a_3129_);
lean_inc(v___x_3044_);
v___x_3132_ = l_List_appendTR___redArg(v___x_3131_, v___x_3044_);
if (v_commitIndependentGoals_3130_ == 0)
{
goto v___jp_3133_;
}
else
{
uint8_t v___x_3143_; 
v___x_3143_ = l_List_isEmpty___redArg(v___x_3044_);
if (v___x_3143_ == 0)
{
lean_object* v___x_3144_; 
v___x_3144_ = l_Lean_Meta_saveState___redArg(v_a_2576_, v_a_2578_);
if (lean_ptr_tag(v___x_3144_) == 0)
{
lean_object* v_a_3145_; lean_object* v___x_3146_; 
v_a_3145_ = lean_ctor_get(v___x_3144_, 0);
lean_inc(v_a_3145_);
lean_dec_ref_known(v___x_3144_, 1);
lean_inc(v_snd_2585_);
lean_inc(v_trace_2570_);
v___x_3146_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2569_, v_trace_2570_, v_next_2571_, v_orig_2572_, v___x_3132_, v_snd_2585_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
if (lean_ptr_tag(v___x_3146_) == 0)
{
lean_object* v_a_3147_; 
lean_dec(v_a_3145_);
lean_dec(v_snd_2585_);
v_a_3147_ = lean_ctor_get(v___x_3146_, 0);
lean_inc(v_a_3147_);
lean_dec_ref_known(v___x_3146_, 1);
v_a_3122_ = v_a_3147_;
goto v___jp_3121_;
}
else
{
lean_object* v_a_3148_; uint8_t v___x_3149_; 
v_a_3148_ = lean_ctor_get(v___x_3146_, 0);
lean_inc(v_a_3148_);
lean_dec_ref_known(v___x_3146_, 1);
v___x_3149_ = l_Lean_Exception_isInterrupt(v_a_3148_);
if (v___x_3149_ == 0)
{
uint8_t v___x_3150_; 
lean_inc(v_a_3148_);
v___x_3150_ = l_Lean_Exception_isRuntime(v_a_3148_);
if (v___x_3150_ == 0)
{
lean_object* v___x_3151_; 
lean_dec(v_a_3148_);
v___x_3151_ = l_Lean_Meta_SavedState_restore___redArg(v_a_3145_, v_a_2576_, v_a_2578_);
if (lean_ptr_tag(v___x_3151_) == 0)
{
lean_dec_ref_known(v___x_3151_, 1);
v_a_3122_ = v_snd_2585_;
goto v___jp_3121_;
}
else
{
lean_object* v_a_3152_; 
lean_dec(v___x_3044_);
lean_dec(v_fst_3039_);
lean_dec(v_snd_2585_);
v_a_3152_ = lean_ctor_get(v___x_3151_, 0);
lean_inc(v_a_3152_);
lean_dec_ref_known(v___x_3151_, 1);
v_a_3126_ = v_a_3152_;
goto v___jp_3125_;
}
}
else
{
lean_dec(v_a_3145_);
lean_dec(v___x_3044_);
lean_dec(v_fst_3039_);
lean_dec(v_snd_2585_);
v_a_3126_ = v_a_3148_;
goto v___jp_3125_;
}
}
else
{
lean_dec(v_a_3145_);
lean_dec(v___x_3044_);
lean_dec(v_fst_3039_);
lean_dec(v_snd_2585_);
v_a_3126_ = v_a_3148_;
goto v___jp_3125_;
}
}
}
else
{
lean_object* v_a_3153_; 
lean_dec(v___x_3132_);
lean_dec(v___x_3044_);
lean_dec(v_fst_3039_);
lean_dec(v_snd_2585_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec_ref(v_cfg_2569_);
v_a_3153_ = lean_ctor_get(v___x_3144_, 0);
lean_inc(v_a_3153_);
lean_dec_ref_known(v___x_3144_, 1);
v_a_3126_ = v_a_3153_;
goto v___jp_3125_;
}
}
else
{
goto v___jp_3133_;
}
}
v___jp_3133_:
{
uint8_t v___x_3134_; 
v___x_3134_ = l_List_isEmpty___redArg(v_fst_3039_);
lean_dec(v_fst_3039_);
if (v___x_3134_ == 0)
{
lean_object* v___x_3135_; lean_object* v___x_3136_; 
lean_dec(v___x_3132_);
lean_dec(v___x_3044_);
lean_dec(v_snd_2585_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec_ref(v_cfg_2569_);
v___x_3135_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2);
v___x_3136_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v___x_3135_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
if (lean_ptr_tag(v___x_3136_) == 0)
{
lean_object* v_a_3137_; 
v_a_3137_ = lean_ctor_get(v___x_3136_, 0);
lean_inc(v_a_3137_);
lean_dec_ref_known(v___x_3136_, 1);
v_a_3119_ = v_a_3137_;
goto v___jp_3118_;
}
else
{
lean_object* v_a_3138_; 
v_a_3138_ = lean_ctor_get(v___x_3136_, 0);
lean_inc(v_a_3138_);
lean_dec_ref_known(v___x_3136_, 1);
v_a_3126_ = v_a_3138_;
goto v___jp_3125_;
}
}
else
{
lean_object* v___x_3139_; 
lean_inc(v_trace_2570_);
v___x_3139_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2569_, v_trace_2570_, v_next_2571_, v_orig_2572_, v___x_3132_, v_snd_2585_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
if (lean_ptr_tag(v___x_3139_) == 0)
{
lean_object* v_a_3140_; lean_object* v___x_3141_; 
v_a_3140_ = lean_ctor_get(v___x_3139_, 0);
lean_inc(v_a_3140_);
lean_dec_ref_known(v___x_3139_, 1);
v___x_3141_ = l_List_appendTR___redArg(v___x_3044_, v_a_3140_);
v_a_3119_ = v___x_3141_;
goto v___jp_3118_;
}
else
{
lean_object* v_a_3142_; 
lean_dec(v___x_3044_);
v_a_3142_ = lean_ctor_get(v___x_3139_, 0);
lean_inc(v_a_3142_);
lean_dec_ref_known(v___x_3139_, 1);
v_a_3126_ = v_a_3142_;
goto v___jp_3125_;
}
}
}
}
else
{
lean_object* v_a_3154_; 
lean_dec(v___x_3044_);
lean_dec(v_fst_3039_);
lean_dec(v_snd_2585_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec_ref(v_cfg_2569_);
v_a_3154_ = lean_ctor_get(v___x_3128_, 0);
lean_inc(v_a_3154_);
lean_dec_ref_known(v___x_3128_, 1);
v_a_3126_ = v_a_3154_;
goto v___jp_3125_;
}
v___jp_3103_:
{
lean_object* v___x_3105_; double v___x_3106_; double v___x_3107_; double v___x_3108_; double v___x_3109_; double v___x_3110_; lean_object* v___x_3111_; lean_object* v___x_3112_; lean_object* v___x_3114_; 
v___x_3105_ = lean_io_mono_nanos_now();
v___x_3106_ = lean_float_of_nat(v___x_3102_);
lean_dec(v___x_3102_);
v___x_3107_ = lean_float_of_bits(4741671816366391296ULL);
v___x_3108_ = lean_float_div(v___x_3106_, v___x_3107_);
v___x_3109_ = lean_float_of_nat(v___x_3105_);
lean_dec(v___x_3105_);
v___x_3110_ = lean_float_div(v___x_3109_, v___x_3107_);
v___x_3111_ = lean_box_float(v___x_3108_);
v___x_3112_ = lean_box_float(v___x_3110_);
if (v_isShared_3043_ == 0)
{
lean_ctor_set(v___x_3042_, 1, v___x_3112_);
lean_ctor_set(v___x_3042_, 0, v___x_3111_);
v___x_3114_ = v___x_3042_;
goto v_reusejp_3113_;
}
else
{
lean_object* v_reuseFailAlloc_3117_; 
v_reuseFailAlloc_3117_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3117_, 0, v___x_3111_);
lean_ctor_set(v_reuseFailAlloc_3117_, 1, v___x_3112_);
v___x_3114_ = v_reuseFailAlloc_3117_;
goto v_reusejp_3113_;
}
v_reusejp_3113_:
{
lean_object* v___x_3115_; lean_object* v___x_3116_; 
v___x_3115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3115_, 0, v_a_3104_);
lean_ctor_set(v___x_3115_, 1, v___x_3114_);
v___x_3116_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_2570_, v_hasTrace_2592_, v___x_2664_, v_options_2591_, v___x_2667_, v_a_3099_, v___f_3097_, v___x_3115_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
return v___x_3116_;
}
}
v___jp_3118_:
{
lean_object* v___x_3120_; 
v___x_3120_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3120_, 0, v_a_3119_);
v_a_3104_ = v___x_3120_;
goto v___jp_3103_;
}
v___jp_3121_:
{
lean_object* v___x_3123_; lean_object* v___x_3124_; 
v___x_3123_ = l_List_appendTR___redArg(v___x_3044_, v_fst_3039_);
v___x_3124_ = l_List_appendTR___redArg(v___x_3123_, v_a_3122_);
v_a_3119_ = v___x_3124_;
goto v___jp_3118_;
}
v___jp_3125_:
{
lean_object* v___x_3127_; 
v___x_3127_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3127_, 0, v_a_3126_);
v_a_3104_ = v___x_3127_;
goto v___jp_3103_;
}
}
else
{
lean_object* v___x_3155_; lean_object* v_a_3157_; lean_object* v_a_3169_; lean_object* v_a_3172_; lean_object* v_a_3176_; lean_object* v___x_3178_; 
v___x_3155_ = lean_io_get_num_heartbeats();
v___x_3178_ = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(v_hasTrace_2592_, v___x_2589_, v_goals_2573_, v___x_3052_, v_a_2576_);
if (lean_ptr_tag(v___x_3178_) == 0)
{
lean_object* v_a_3179_; uint8_t v_commitIndependentGoals_3180_; lean_object* v___x_3181_; lean_object* v___x_3182_; 
v_a_3179_ = lean_ctor_get(v___x_3178_, 0);
lean_inc(v_a_3179_);
lean_dec_ref_known(v___x_3178_, 1);
v_commitIndependentGoals_3180_ = lean_ctor_get_uint8(v_cfg_2569_, sizeof(void*)*4);
v___x_3181_ = l_List_reverse___redArg(v_a_3179_);
lean_inc(v___x_3044_);
v___x_3182_ = l_List_appendTR___redArg(v___x_3181_, v___x_3044_);
if (v_commitIndependentGoals_3180_ == 0)
{
goto v___jp_3183_;
}
else
{
uint8_t v___x_3193_; 
v___x_3193_ = l_List_isEmpty___redArg(v___x_3044_);
if (v___x_3193_ == 0)
{
lean_object* v___x_3194_; 
v___x_3194_ = l_Lean_Meta_saveState___redArg(v_a_2576_, v_a_2578_);
if (lean_ptr_tag(v___x_3194_) == 0)
{
lean_object* v_a_3195_; lean_object* v___x_3196_; 
v_a_3195_ = lean_ctor_get(v___x_3194_, 0);
lean_inc(v_a_3195_);
lean_dec_ref_known(v___x_3194_, 1);
lean_inc(v_snd_2585_);
lean_inc(v_trace_2570_);
v___x_3196_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2569_, v_trace_2570_, v_next_2571_, v_orig_2572_, v___x_3182_, v_snd_2585_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
if (lean_ptr_tag(v___x_3196_) == 0)
{
lean_object* v_a_3197_; 
lean_dec(v_a_3195_);
lean_dec(v_snd_2585_);
v_a_3197_ = lean_ctor_get(v___x_3196_, 0);
lean_inc(v_a_3197_);
lean_dec_ref_known(v___x_3196_, 1);
v_a_3172_ = v_a_3197_;
goto v___jp_3171_;
}
else
{
lean_object* v_a_3198_; uint8_t v___x_3199_; 
v_a_3198_ = lean_ctor_get(v___x_3196_, 0);
lean_inc(v_a_3198_);
lean_dec_ref_known(v___x_3196_, 1);
v___x_3199_ = l_Lean_Exception_isInterrupt(v_a_3198_);
if (v___x_3199_ == 0)
{
uint8_t v___x_3200_; 
lean_inc(v_a_3198_);
v___x_3200_ = l_Lean_Exception_isRuntime(v_a_3198_);
if (v___x_3200_ == 0)
{
lean_object* v___x_3201_; 
lean_dec(v_a_3198_);
v___x_3201_ = l_Lean_Meta_SavedState_restore___redArg(v_a_3195_, v_a_2576_, v_a_2578_);
if (lean_ptr_tag(v___x_3201_) == 0)
{
lean_dec_ref_known(v___x_3201_, 1);
v_a_3172_ = v_snd_2585_;
goto v___jp_3171_;
}
else
{
lean_object* v_a_3202_; 
lean_dec(v___x_3044_);
lean_dec(v_fst_3039_);
lean_dec(v_snd_2585_);
v_a_3202_ = lean_ctor_get(v___x_3201_, 0);
lean_inc(v_a_3202_);
lean_dec_ref_known(v___x_3201_, 1);
v_a_3176_ = v_a_3202_;
goto v___jp_3175_;
}
}
else
{
lean_dec(v_a_3195_);
lean_dec(v___x_3044_);
lean_dec(v_fst_3039_);
lean_dec(v_snd_2585_);
v_a_3176_ = v_a_3198_;
goto v___jp_3175_;
}
}
else
{
lean_dec(v_a_3195_);
lean_dec(v___x_3044_);
lean_dec(v_fst_3039_);
lean_dec(v_snd_2585_);
v_a_3176_ = v_a_3198_;
goto v___jp_3175_;
}
}
}
else
{
lean_object* v_a_3203_; 
lean_dec(v___x_3182_);
lean_dec(v___x_3044_);
lean_dec(v_fst_3039_);
lean_dec(v_snd_2585_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec_ref(v_cfg_2569_);
v_a_3203_ = lean_ctor_get(v___x_3194_, 0);
lean_inc(v_a_3203_);
lean_dec_ref_known(v___x_3194_, 1);
v_a_3176_ = v_a_3203_;
goto v___jp_3175_;
}
}
else
{
goto v___jp_3183_;
}
}
v___jp_3183_:
{
uint8_t v___x_3184_; 
v___x_3184_ = l_List_isEmpty___redArg(v_fst_3039_);
lean_dec(v_fst_3039_);
if (v___x_3184_ == 0)
{
lean_object* v___x_3185_; lean_object* v___x_3186_; 
lean_dec(v___x_3182_);
lean_dec(v___x_3044_);
lean_dec(v_snd_2585_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec_ref(v_cfg_2569_);
v___x_3185_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2);
v___x_3186_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v___x_3185_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
if (lean_ptr_tag(v___x_3186_) == 0)
{
lean_object* v_a_3187_; 
v_a_3187_ = lean_ctor_get(v___x_3186_, 0);
lean_inc(v_a_3187_);
lean_dec_ref_known(v___x_3186_, 1);
v_a_3169_ = v_a_3187_;
goto v___jp_3168_;
}
else
{
lean_object* v_a_3188_; 
v_a_3188_ = lean_ctor_get(v___x_3186_, 0);
lean_inc(v_a_3188_);
lean_dec_ref_known(v___x_3186_, 1);
v_a_3176_ = v_a_3188_;
goto v___jp_3175_;
}
}
else
{
lean_object* v___x_3189_; 
lean_inc(v_trace_2570_);
v___x_3189_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2569_, v_trace_2570_, v_next_2571_, v_orig_2572_, v___x_3182_, v_snd_2585_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
if (lean_ptr_tag(v___x_3189_) == 0)
{
lean_object* v_a_3190_; lean_object* v___x_3191_; 
v_a_3190_ = lean_ctor_get(v___x_3189_, 0);
lean_inc(v_a_3190_);
lean_dec_ref_known(v___x_3189_, 1);
v___x_3191_ = l_List_appendTR___redArg(v___x_3044_, v_a_3190_);
v_a_3169_ = v___x_3191_;
goto v___jp_3168_;
}
else
{
lean_object* v_a_3192_; 
lean_dec(v___x_3044_);
v_a_3192_ = lean_ctor_get(v___x_3189_, 0);
lean_inc(v_a_3192_);
lean_dec_ref_known(v___x_3189_, 1);
v_a_3176_ = v_a_3192_;
goto v___jp_3175_;
}
}
}
}
else
{
lean_object* v_a_3204_; 
lean_dec(v___x_3044_);
lean_dec(v_fst_3039_);
lean_dec(v_snd_2585_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec_ref(v_cfg_2569_);
v_a_3204_ = lean_ctor_get(v___x_3178_, 0);
lean_inc(v_a_3204_);
lean_dec_ref_known(v___x_3178_, 1);
v_a_3176_ = v_a_3204_;
goto v___jp_3175_;
}
v___jp_3156_:
{
lean_object* v___x_3158_; double v___x_3159_; double v___x_3160_; lean_object* v___x_3161_; lean_object* v___x_3162_; lean_object* v___x_3164_; 
v___x_3158_ = lean_io_get_num_heartbeats();
v___x_3159_ = lean_float_of_nat(v___x_3155_);
lean_dec(v___x_3155_);
v___x_3160_ = lean_float_of_nat(v___x_3158_);
lean_dec(v___x_3158_);
v___x_3161_ = lean_box_float(v___x_3159_);
v___x_3162_ = lean_box_float(v___x_3160_);
if (v_isShared_3043_ == 0)
{
lean_ctor_set(v___x_3042_, 1, v___x_3162_);
lean_ctor_set(v___x_3042_, 0, v___x_3161_);
v___x_3164_ = v___x_3042_;
goto v_reusejp_3163_;
}
else
{
lean_object* v_reuseFailAlloc_3167_; 
v_reuseFailAlloc_3167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3167_, 0, v___x_3161_);
lean_ctor_set(v_reuseFailAlloc_3167_, 1, v___x_3162_);
v___x_3164_ = v_reuseFailAlloc_3167_;
goto v_reusejp_3163_;
}
v_reusejp_3163_:
{
lean_object* v___x_3165_; lean_object* v___x_3166_; 
v___x_3165_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3165_, 0, v_a_3157_);
lean_ctor_set(v___x_3165_, 1, v___x_3164_);
v___x_3166_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_2570_, v_hasTrace_2592_, v___x_2664_, v_options_2591_, v___x_2667_, v_a_3099_, v___f_3097_, v___x_3165_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
return v___x_3166_;
}
}
v___jp_3168_:
{
lean_object* v___x_3170_; 
v___x_3170_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3170_, 0, v_a_3169_);
v_a_3157_ = v___x_3170_;
goto v___jp_3156_;
}
v___jp_3171_:
{
lean_object* v___x_3173_; lean_object* v___x_3174_; 
v___x_3173_ = l_List_appendTR___redArg(v___x_3044_, v_fst_3039_);
v___x_3174_ = l_List_appendTR___redArg(v___x_3173_, v_a_3172_);
v_a_3169_ = v___x_3174_;
goto v___jp_3168_;
}
v___jp_3175_:
{
lean_object* v___x_3177_; 
v___x_3177_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3177_, 0, v_a_3176_);
v_a_3157_ = v___x_3177_;
goto v___jp_3156_;
}
}
}
else
{
lean_object* v_a_3205_; lean_object* v___x_3207_; uint8_t v_isShared_3208_; uint8_t v_isSharedCheck_3212_; 
lean_dec_ref(v___f_3097_);
lean_dec(v___x_3044_);
lean_del_object(v___x_3042_);
lean_dec(v_fst_3039_);
lean_dec(v_snd_2585_);
lean_dec(v_goals_2573_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec(v_trace_2570_);
lean_dec_ref(v_cfg_2569_);
v_a_3205_ = lean_ctor_get(v___x_3098_, 0);
v_isSharedCheck_3212_ = !lean_is_exclusive(v___x_3098_);
if (v_isSharedCheck_3212_ == 0)
{
v___x_3207_ = v___x_3098_;
v_isShared_3208_ = v_isSharedCheck_3212_;
goto v_resetjp_3206_;
}
else
{
lean_inc(v_a_3205_);
lean_dec(v___x_3098_);
v___x_3207_ = lean_box(0);
v_isShared_3208_ = v_isSharedCheck_3212_;
goto v_resetjp_3206_;
}
v_resetjp_3206_:
{
lean_object* v___x_3210_; 
if (v_isShared_3208_ == 0)
{
v___x_3210_ = v___x_3207_;
goto v_reusejp_3209_;
}
else
{
lean_object* v_reuseFailAlloc_3211_; 
v_reuseFailAlloc_3211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3211_, 0, v_a_3205_);
v___x_3210_ = v_reuseFailAlloc_3211_;
goto v_reusejp_3209_;
}
v_reusejp_3209_:
{
return v___x_3210_;
}
}
}
}
v___jp_3045_:
{
lean_object* v___x_3047_; lean_object* v___x_3048_; lean_object* v___x_3050_; 
v___x_3047_ = l_List_appendTR___redArg(v___x_3044_, v_fst_3039_);
v___x_3048_ = l_List_appendTR___redArg(v___x_3047_, v_a_3046_);
if (v_isShared_3038_ == 0)
{
lean_ctor_set(v___x_3037_, 0, v___x_3048_);
v___x_3050_ = v___x_3037_;
goto v_reusejp_3049_;
}
else
{
lean_object* v_reuseFailAlloc_3051_; 
v_reuseFailAlloc_3051_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3051_, 0, v___x_3048_);
v___x_3050_ = v_reuseFailAlloc_3051_;
goto v_reusejp_3049_;
}
v_reusejp_3049_:
{
return v___x_3050_;
}
}
}
}
}
else
{
lean_object* v_a_3215_; lean_object* v___x_3217_; uint8_t v_isShared_3218_; uint8_t v_isSharedCheck_3222_; 
lean_dec(v_snd_2585_);
lean_dec(v_goals_2573_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec(v_trace_2570_);
lean_dec_ref(v_cfg_2569_);
v_a_3215_ = lean_ctor_get(v___x_3034_, 0);
v_isSharedCheck_3222_ = !lean_is_exclusive(v___x_3034_);
if (v_isSharedCheck_3222_ == 0)
{
v___x_3217_ = v___x_3034_;
v_isShared_3218_ = v_isSharedCheck_3222_;
goto v_resetjp_3216_;
}
else
{
lean_inc(v_a_3215_);
lean_dec(v___x_3034_);
v___x_3217_ = lean_box(0);
v_isShared_3218_ = v_isSharedCheck_3222_;
goto v_resetjp_3216_;
}
v_resetjp_3216_:
{
lean_object* v___x_3220_; 
if (v_isShared_3218_ == 0)
{
v___x_3220_ = v___x_3217_;
goto v_reusejp_3219_;
}
else
{
lean_object* v_reuseFailAlloc_3221_; 
v_reuseFailAlloc_3221_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3221_, 0, v_a_3215_);
v___x_3220_ = v_reuseFailAlloc_3221_;
goto v_reusejp_3219_;
}
v_reusejp_3219_:
{
return v___x_3220_;
}
}
}
}
else
{
goto v___jp_2963_;
}
}
else
{
goto v___jp_2963_;
}
v___jp_2668_:
{
lean_object* v___x_2672_; double v___x_2673_; double v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; lean_object* v___x_2678_; 
v___x_2672_ = lean_io_get_num_heartbeats();
v___x_2673_ = lean_float_of_nat(v___y_2669_);
lean_dec(v___y_2669_);
v___x_2674_ = lean_float_of_nat(v___x_2672_);
lean_dec(v___x_2672_);
v___x_2675_ = lean_box_float(v___x_2673_);
v___x_2676_ = lean_box_float(v___x_2674_);
if (v_isShared_2588_ == 0)
{
lean_ctor_set(v___x_2587_, 1, v___x_2676_);
lean_ctor_set(v___x_2587_, 0, v___x_2675_);
v___x_2678_ = v___x_2587_;
goto v_reusejp_2677_;
}
else
{
lean_object* v_reuseFailAlloc_2681_; 
v_reuseFailAlloc_2681_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2681_, 0, v___x_2675_);
lean_ctor_set(v_reuseFailAlloc_2681_, 1, v___x_2676_);
v___x_2678_ = v_reuseFailAlloc_2681_;
goto v_reusejp_2677_;
}
v_reusejp_2677_:
{
lean_object* v___x_2679_; lean_object* v___x_2680_; 
v___x_2679_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2679_, 0, v_a_2671_);
lean_ctor_set(v___x_2679_, 1, v___x_2678_);
v___x_2680_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_2570_, v_hasTrace_2592_, v___x_2664_, v_options_2591_, v___x_2667_, v___y_2670_, v___f_2663_, v___x_2679_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
return v___x_2680_;
}
}
v___jp_2682_:
{
lean_object* v___x_2686_; 
v___x_2686_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2686_, 0, v_a_2685_);
v___y_2669_ = v___y_2683_;
v___y_2670_ = v___y_2684_;
v_a_2671_ = v___x_2686_;
goto v___jp_2668_;
}
v___jp_2687_:
{
lean_object* v___x_2693_; lean_object* v___x_2694_; 
v___x_2693_ = l_List_appendTR___redArg(v___y_2691_, v___y_2690_);
v___x_2694_ = l_List_appendTR___redArg(v___x_2693_, v_a_2692_);
v___y_2683_ = v___y_2688_;
v___y_2684_ = v___y_2689_;
v_a_2685_ = v___x_2694_;
goto v___jp_2682_;
}
v___jp_2695_:
{
lean_object* v___x_2699_; 
v___x_2699_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2699_, 0, v_a_2698_);
v___y_2669_ = v___y_2696_;
v___y_2670_ = v___y_2697_;
v_a_2671_ = v___x_2699_;
goto v___jp_2668_;
}
v___jp_2700_:
{
if (lean_ptr_tag(v___y_2703_) == 0)
{
lean_object* v_a_2704_; 
v_a_2704_ = lean_ctor_get(v___y_2703_, 0);
lean_inc(v_a_2704_);
lean_dec_ref_known(v___y_2703_, 1);
v___y_2683_ = v___y_2701_;
v___y_2684_ = v___y_2702_;
v_a_2685_ = v_a_2704_;
goto v___jp_2682_;
}
else
{
lean_object* v_a_2705_; 
v_a_2705_ = lean_ctor_get(v___y_2703_, 0);
lean_inc(v_a_2705_);
lean_dec_ref_known(v___y_2703_, 1);
v___y_2696_ = v___y_2701_;
v___y_2697_ = v___y_2702_;
v_a_2698_ = v_a_2705_;
goto v___jp_2695_;
}
}
v___jp_2706_:
{
lean_object* v___x_2714_; double v___x_2715_; double v___x_2716_; lean_object* v___x_2717_; lean_object* v___x_2718_; lean_object* v___x_2719_; lean_object* v___x_2720_; lean_object* v___x_2721_; 
v___x_2714_ = lean_io_get_num_heartbeats();
v___x_2715_ = lean_float_of_nat(v___y_2712_);
lean_dec(v___y_2712_);
v___x_2716_ = lean_float_of_nat(v___x_2714_);
lean_dec(v___x_2714_);
v___x_2717_ = lean_box_float(v___x_2715_);
v___x_2718_ = lean_box_float(v___x_2716_);
v___x_2719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2719_, 0, v___x_2717_);
lean_ctor_set(v___x_2719_, 1, v___x_2718_);
v___x_2720_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2720_, 0, v_a_2713_);
lean_ctor_set(v___x_2720_, 1, v___x_2719_);
lean_inc(v_trace_2570_);
v___x_2721_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_2570_, v_hasTrace_2592_, v___x_2664_, v_options_2591_, v___y_2710_, v___y_2711_, v___y_2707_, v___x_2720_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
v___y_2701_ = v___y_2708_;
v___y_2702_ = v___y_2709_;
v___y_2703_ = v___x_2721_;
goto v___jp_2700_;
}
v___jp_2722_:
{
lean_object* v___x_2730_; 
v___x_2730_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2730_, 0, v_a_2729_);
v___y_2707_ = v___y_2723_;
v___y_2708_ = v___y_2724_;
v___y_2709_ = v___y_2725_;
v___y_2710_ = v___y_2726_;
v___y_2711_ = v___y_2727_;
v___y_2712_ = v___y_2728_;
v_a_2713_ = v___x_2730_;
goto v___jp_2706_;
}
v___jp_2731_:
{
lean_object* v___x_2739_; 
v___x_2739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2739_, 0, v_a_2738_);
v___y_2707_ = v___y_2732_;
v___y_2708_ = v___y_2733_;
v___y_2709_ = v___y_2734_;
v___y_2710_ = v___y_2735_;
v___y_2711_ = v___y_2736_;
v___y_2712_ = v___y_2737_;
v_a_2713_ = v___x_2739_;
goto v___jp_2706_;
}
v___jp_2740_:
{
uint8_t v___x_2750_; 
v___x_2750_ = l_List_isEmpty___redArg(v___y_2748_);
lean_dec(v___y_2748_);
if (v___x_2750_ == 0)
{
lean_object* v___x_2751_; lean_object* v___x_2752_; 
lean_dec(v___y_2749_);
lean_dec(v___y_2742_);
lean_dec(v_snd_2585_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec_ref(v_cfg_2569_);
v___x_2751_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2);
v___x_2752_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v___x_2751_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
if (lean_ptr_tag(v___x_2752_) == 0)
{
lean_object* v_a_2753_; 
v_a_2753_ = lean_ctor_get(v___x_2752_, 0);
lean_inc(v_a_2753_);
lean_dec_ref_known(v___x_2752_, 1);
v___y_2732_ = v___y_2741_;
v___y_2733_ = v___y_2743_;
v___y_2734_ = v___y_2744_;
v___y_2735_ = v___y_2745_;
v___y_2736_ = v___y_2746_;
v___y_2737_ = v___y_2747_;
v_a_2738_ = v_a_2753_;
goto v___jp_2731_;
}
else
{
lean_object* v_a_2754_; 
v_a_2754_ = lean_ctor_get(v___x_2752_, 0);
lean_inc(v_a_2754_);
lean_dec_ref_known(v___x_2752_, 1);
v___y_2723_ = v___y_2741_;
v___y_2724_ = v___y_2743_;
v___y_2725_ = v___y_2744_;
v___y_2726_ = v___y_2745_;
v___y_2727_ = v___y_2746_;
v___y_2728_ = v___y_2747_;
v_a_2729_ = v_a_2754_;
goto v___jp_2722_;
}
}
else
{
lean_object* v___x_2755_; 
lean_inc(v_trace_2570_);
v___x_2755_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2569_, v_trace_2570_, v_next_2571_, v_orig_2572_, v___y_2742_, v_snd_2585_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
if (lean_ptr_tag(v___x_2755_) == 0)
{
lean_object* v_a_2756_; lean_object* v___x_2757_; 
v_a_2756_ = lean_ctor_get(v___x_2755_, 0);
lean_inc(v_a_2756_);
lean_dec_ref_known(v___x_2755_, 1);
v___x_2757_ = l_List_appendTR___redArg(v___y_2749_, v_a_2756_);
v___y_2732_ = v___y_2741_;
v___y_2733_ = v___y_2743_;
v___y_2734_ = v___y_2744_;
v___y_2735_ = v___y_2745_;
v___y_2736_ = v___y_2746_;
v___y_2737_ = v___y_2747_;
v_a_2738_ = v___x_2757_;
goto v___jp_2731_;
}
else
{
lean_object* v_a_2758_; 
lean_dec(v___y_2749_);
v_a_2758_ = lean_ctor_get(v___x_2755_, 0);
lean_inc(v_a_2758_);
lean_dec_ref_known(v___x_2755_, 1);
v___y_2723_ = v___y_2741_;
v___y_2724_ = v___y_2743_;
v___y_2725_ = v___y_2744_;
v___y_2726_ = v___y_2745_;
v___y_2727_ = v___y_2746_;
v___y_2728_ = v___y_2747_;
v_a_2729_ = v_a_2758_;
goto v___jp_2722_;
}
}
}
v___jp_2759_:
{
lean_object* v___x_2769_; lean_object* v___x_2770_; 
v___x_2769_ = l_List_appendTR___redArg(v___y_2767_, v___y_2766_);
v___x_2770_ = l_List_appendTR___redArg(v___x_2769_, v_a_2768_);
v___y_2732_ = v___y_2760_;
v___y_2733_ = v___y_2761_;
v___y_2734_ = v___y_2762_;
v___y_2735_ = v___y_2763_;
v___y_2736_ = v___y_2764_;
v___y_2737_ = v___y_2765_;
v_a_2738_ = v___x_2770_;
goto v___jp_2731_;
}
v___jp_2771_:
{
lean_object* v___x_2780_; 
v___x_2780_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_2578_);
if (lean_ptr_tag(v___x_2780_) == 0)
{
lean_object* v_a_2781_; lean_object* v___x_2782_; lean_object* v___x_2783_; 
v_a_2781_ = lean_ctor_get(v___x_2780_, 0);
lean_inc(v_a_2781_);
lean_dec_ref_known(v___x_2780_, 1);
v___x_2782_ = lean_io_get_num_heartbeats();
v___x_2783_ = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(v___y_2775_, v___x_2589_, v_goals_2573_, v___y_2773_, v_a_2576_);
if (lean_ptr_tag(v___x_2783_) == 0)
{
lean_object* v_a_2784_; uint8_t v_commitIndependentGoals_2785_; lean_object* v___x_2786_; lean_object* v___x_2787_; 
v_a_2784_ = lean_ctor_get(v___x_2783_, 0);
lean_inc(v_a_2784_);
lean_dec_ref_known(v___x_2783_, 1);
v_commitIndependentGoals_2785_ = lean_ctor_get_uint8(v_cfg_2569_, sizeof(void*)*4);
v___x_2786_ = l_List_reverse___redArg(v_a_2784_);
lean_inc(v___y_2779_);
v___x_2787_ = l_List_appendTR___redArg(v___x_2786_, v___y_2779_);
if (v_commitIndependentGoals_2785_ == 0)
{
v___y_2741_ = v___y_2772_;
v___y_2742_ = v___x_2787_;
v___y_2743_ = v___y_2774_;
v___y_2744_ = v___y_2776_;
v___y_2745_ = v___y_2777_;
v___y_2746_ = v_a_2781_;
v___y_2747_ = v___x_2782_;
v___y_2748_ = v___y_2778_;
v___y_2749_ = v___y_2779_;
goto v___jp_2740_;
}
else
{
uint8_t v___x_2788_; 
v___x_2788_ = l_List_isEmpty___redArg(v___y_2779_);
if (v___x_2788_ == 0)
{
lean_object* v___x_2789_; 
v___x_2789_ = l_Lean_Meta_saveState___redArg(v_a_2576_, v_a_2578_);
if (lean_ptr_tag(v___x_2789_) == 0)
{
lean_object* v_a_2790_; lean_object* v___x_2791_; 
v_a_2790_ = lean_ctor_get(v___x_2789_, 0);
lean_inc(v_a_2790_);
lean_dec_ref_known(v___x_2789_, 1);
lean_inc(v_snd_2585_);
lean_inc(v_trace_2570_);
v___x_2791_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2569_, v_trace_2570_, v_next_2571_, v_orig_2572_, v___x_2787_, v_snd_2585_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
if (lean_ptr_tag(v___x_2791_) == 0)
{
lean_object* v_a_2792_; 
lean_dec(v_a_2790_);
lean_dec(v_snd_2585_);
v_a_2792_ = lean_ctor_get(v___x_2791_, 0);
lean_inc(v_a_2792_);
lean_dec_ref_known(v___x_2791_, 1);
v___y_2760_ = v___y_2772_;
v___y_2761_ = v___y_2774_;
v___y_2762_ = v___y_2776_;
v___y_2763_ = v___y_2777_;
v___y_2764_ = v_a_2781_;
v___y_2765_ = v___x_2782_;
v___y_2766_ = v___y_2778_;
v___y_2767_ = v___y_2779_;
v_a_2768_ = v_a_2792_;
goto v___jp_2759_;
}
else
{
lean_object* v_a_2793_; uint8_t v___x_2794_; 
v_a_2793_ = lean_ctor_get(v___x_2791_, 0);
lean_inc(v_a_2793_);
lean_dec_ref_known(v___x_2791_, 1);
v___x_2794_ = l_Lean_Exception_isInterrupt(v_a_2793_);
if (v___x_2794_ == 0)
{
uint8_t v___x_2795_; 
lean_inc(v_a_2793_);
v___x_2795_ = l_Lean_Exception_isRuntime(v_a_2793_);
if (v___x_2795_ == 0)
{
lean_object* v___x_2796_; 
lean_dec(v_a_2793_);
v___x_2796_ = l_Lean_Meta_SavedState_restore___redArg(v_a_2790_, v_a_2576_, v_a_2578_);
if (lean_ptr_tag(v___x_2796_) == 0)
{
lean_dec_ref_known(v___x_2796_, 1);
v___y_2760_ = v___y_2772_;
v___y_2761_ = v___y_2774_;
v___y_2762_ = v___y_2776_;
v___y_2763_ = v___y_2777_;
v___y_2764_ = v_a_2781_;
v___y_2765_ = v___x_2782_;
v___y_2766_ = v___y_2778_;
v___y_2767_ = v___y_2779_;
v_a_2768_ = v_snd_2585_;
goto v___jp_2759_;
}
else
{
lean_object* v_a_2797_; 
lean_dec(v___y_2779_);
lean_dec(v___y_2778_);
lean_dec(v_snd_2585_);
v_a_2797_ = lean_ctor_get(v___x_2796_, 0);
lean_inc(v_a_2797_);
lean_dec_ref_known(v___x_2796_, 1);
v___y_2723_ = v___y_2772_;
v___y_2724_ = v___y_2774_;
v___y_2725_ = v___y_2776_;
v___y_2726_ = v___y_2777_;
v___y_2727_ = v_a_2781_;
v___y_2728_ = v___x_2782_;
v_a_2729_ = v_a_2797_;
goto v___jp_2722_;
}
}
else
{
lean_dec(v_a_2790_);
lean_dec(v___y_2779_);
lean_dec(v___y_2778_);
lean_dec(v_snd_2585_);
v___y_2723_ = v___y_2772_;
v___y_2724_ = v___y_2774_;
v___y_2725_ = v___y_2776_;
v___y_2726_ = v___y_2777_;
v___y_2727_ = v_a_2781_;
v___y_2728_ = v___x_2782_;
v_a_2729_ = v_a_2793_;
goto v___jp_2722_;
}
}
else
{
lean_dec(v_a_2790_);
lean_dec(v___y_2779_);
lean_dec(v___y_2778_);
lean_dec(v_snd_2585_);
v___y_2723_ = v___y_2772_;
v___y_2724_ = v___y_2774_;
v___y_2725_ = v___y_2776_;
v___y_2726_ = v___y_2777_;
v___y_2727_ = v_a_2781_;
v___y_2728_ = v___x_2782_;
v_a_2729_ = v_a_2793_;
goto v___jp_2722_;
}
}
}
else
{
lean_object* v_a_2798_; 
lean_dec(v___x_2787_);
lean_dec(v___y_2779_);
lean_dec(v___y_2778_);
lean_dec(v_snd_2585_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec_ref(v_cfg_2569_);
v_a_2798_ = lean_ctor_get(v___x_2789_, 0);
lean_inc(v_a_2798_);
lean_dec_ref_known(v___x_2789_, 1);
v___y_2723_ = v___y_2772_;
v___y_2724_ = v___y_2774_;
v___y_2725_ = v___y_2776_;
v___y_2726_ = v___y_2777_;
v___y_2727_ = v_a_2781_;
v___y_2728_ = v___x_2782_;
v_a_2729_ = v_a_2798_;
goto v___jp_2722_;
}
}
else
{
v___y_2741_ = v___y_2772_;
v___y_2742_ = v___x_2787_;
v___y_2743_ = v___y_2774_;
v___y_2744_ = v___y_2776_;
v___y_2745_ = v___y_2777_;
v___y_2746_ = v_a_2781_;
v___y_2747_ = v___x_2782_;
v___y_2748_ = v___y_2778_;
v___y_2749_ = v___y_2779_;
goto v___jp_2740_;
}
}
}
else
{
lean_object* v_a_2799_; 
lean_dec(v___y_2779_);
lean_dec(v___y_2778_);
lean_dec(v_snd_2585_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec_ref(v_cfg_2569_);
v_a_2799_ = lean_ctor_get(v___x_2783_, 0);
lean_inc(v_a_2799_);
lean_dec_ref_known(v___x_2783_, 1);
v___y_2723_ = v___y_2772_;
v___y_2724_ = v___y_2774_;
v___y_2725_ = v___y_2776_;
v___y_2726_ = v___y_2777_;
v___y_2727_ = v_a_2781_;
v___y_2728_ = v___x_2782_;
v_a_2729_ = v_a_2799_;
goto v___jp_2722_;
}
}
else
{
lean_object* v_a_2800_; 
lean_dec(v___y_2779_);
lean_dec(v___y_2778_);
lean_dec(v___y_2773_);
lean_dec_ref(v___y_2772_);
lean_dec(v_snd_2585_);
lean_dec(v_goals_2573_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec_ref(v_cfg_2569_);
v_a_2800_ = lean_ctor_get(v___x_2780_, 0);
lean_inc(v_a_2800_);
lean_dec_ref_known(v___x_2780_, 1);
v___y_2696_ = v___y_2774_;
v___y_2697_ = v___y_2776_;
v_a_2698_ = v_a_2800_;
goto v___jp_2695_;
}
}
v___jp_2801_:
{
uint8_t v___x_2807_; 
v___x_2807_ = l_List_isEmpty___redArg(v___y_2805_);
lean_dec(v___y_2805_);
if (v___x_2807_ == 0)
{
lean_object* v___x_2808_; lean_object* v___x_2809_; 
lean_dec(v___y_2806_);
lean_dec(v___y_2803_);
lean_dec(v_snd_2585_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec_ref(v_cfg_2569_);
v___x_2808_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2);
v___x_2809_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v___x_2808_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
v___y_2701_ = v___y_2802_;
v___y_2702_ = v___y_2804_;
v___y_2703_ = v___x_2809_;
goto v___jp_2700_;
}
else
{
lean_object* v___x_2810_; 
lean_inc(v_trace_2570_);
v___x_2810_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2569_, v_trace_2570_, v_next_2571_, v_orig_2572_, v___y_2803_, v_snd_2585_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
if (lean_ptr_tag(v___x_2810_) == 0)
{
lean_object* v_a_2811_; lean_object* v___x_2812_; 
v_a_2811_ = lean_ctor_get(v___x_2810_, 0);
lean_inc(v_a_2811_);
lean_dec_ref_known(v___x_2810_, 1);
v___x_2812_ = l_List_appendTR___redArg(v___y_2806_, v_a_2811_);
v___y_2683_ = v___y_2802_;
v___y_2684_ = v___y_2804_;
v_a_2685_ = v___x_2812_;
goto v___jp_2682_;
}
else
{
lean_object* v_a_2813_; 
lean_dec(v___y_2806_);
v_a_2813_ = lean_ctor_get(v___x_2810_, 0);
lean_inc(v_a_2813_);
lean_dec_ref_known(v___x_2810_, 1);
v___y_2696_ = v___y_2802_;
v___y_2697_ = v___y_2804_;
v_a_2698_ = v_a_2813_;
goto v___jp_2695_;
}
}
}
v___jp_2814_:
{
lean_object* v___x_2818_; double v___x_2819_; double v___x_2820_; double v___x_2821_; double v___x_2822_; double v___x_2823_; lean_object* v___x_2824_; lean_object* v___x_2825_; lean_object* v___x_2826_; lean_object* v___x_2827_; lean_object* v___x_2828_; 
v___x_2818_ = lean_io_mono_nanos_now();
v___x_2819_ = lean_float_of_nat(v___y_2815_);
lean_dec(v___y_2815_);
v___x_2820_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2821_ = lean_float_div(v___x_2819_, v___x_2820_);
v___x_2822_ = lean_float_of_nat(v___x_2818_);
lean_dec(v___x_2818_);
v___x_2823_ = lean_float_div(v___x_2822_, v___x_2820_);
v___x_2824_ = lean_box_float(v___x_2821_);
v___x_2825_ = lean_box_float(v___x_2823_);
v___x_2826_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2826_, 0, v___x_2824_);
lean_ctor_set(v___x_2826_, 1, v___x_2825_);
v___x_2827_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2827_, 0, v_a_2817_);
lean_ctor_set(v___x_2827_, 1, v___x_2826_);
v___x_2828_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_2570_, v_hasTrace_2592_, v___x_2664_, v_options_2591_, v___x_2667_, v___y_2816_, v___f_2663_, v___x_2827_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
return v___x_2828_;
}
v___jp_2829_:
{
lean_object* v___x_2833_; 
v___x_2833_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2833_, 0, v_a_2832_);
v___y_2815_ = v___y_2830_;
v___y_2816_ = v___y_2831_;
v_a_2817_ = v___x_2833_;
goto v___jp_2814_;
}
v___jp_2834_:
{
lean_object* v___x_2838_; 
v___x_2838_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2838_, 0, v_a_2837_);
v___y_2815_ = v___y_2835_;
v___y_2816_ = v___y_2836_;
v_a_2817_ = v___x_2838_;
goto v___jp_2814_;
}
v___jp_2839_:
{
lean_object* v___x_2845_; lean_object* v___x_2846_; 
v___x_2845_ = l_List_appendTR___redArg(v___y_2840_, v___y_2843_);
v___x_2846_ = l_List_appendTR___redArg(v___x_2845_, v_a_2844_);
v___y_2835_ = v___y_2841_;
v___y_2836_ = v___y_2842_;
v_a_2837_ = v___x_2846_;
goto v___jp_2834_;
}
v___jp_2847_:
{
if (lean_ptr_tag(v___y_2850_) == 0)
{
lean_object* v_a_2851_; 
v_a_2851_ = lean_ctor_get(v___y_2850_, 0);
lean_inc(v_a_2851_);
lean_dec_ref_known(v___y_2850_, 1);
v___y_2835_ = v___y_2848_;
v___y_2836_ = v___y_2849_;
v_a_2837_ = v_a_2851_;
goto v___jp_2834_;
}
else
{
lean_object* v_a_2852_; 
v_a_2852_ = lean_ctor_get(v___y_2850_, 0);
lean_inc(v_a_2852_);
lean_dec_ref_known(v___y_2850_, 1);
v___y_2830_ = v___y_2848_;
v___y_2831_ = v___y_2849_;
v_a_2832_ = v_a_2852_;
goto v___jp_2829_;
}
}
v___jp_2853_:
{
uint8_t v___x_2859_; 
v___x_2859_ = l_List_isEmpty___redArg(v___y_2858_);
lean_dec(v___y_2858_);
if (v___x_2859_ == 0)
{
lean_object* v___x_2860_; lean_object* v___x_2861_; 
lean_dec(v___y_2855_);
lean_dec(v___y_2854_);
lean_dec(v_snd_2585_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec_ref(v_cfg_2569_);
v___x_2860_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2);
v___x_2861_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v___x_2860_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
v___y_2848_ = v___y_2856_;
v___y_2849_ = v___y_2857_;
v___y_2850_ = v___x_2861_;
goto v___jp_2847_;
}
else
{
lean_object* v___x_2862_; 
lean_inc(v_trace_2570_);
v___x_2862_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2569_, v_trace_2570_, v_next_2571_, v_orig_2572_, v___y_2854_, v_snd_2585_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
if (lean_ptr_tag(v___x_2862_) == 0)
{
lean_object* v_a_2863_; lean_object* v___x_2864_; 
v_a_2863_ = lean_ctor_get(v___x_2862_, 0);
lean_inc(v_a_2863_);
lean_dec_ref_known(v___x_2862_, 1);
v___x_2864_ = l_List_appendTR___redArg(v___y_2855_, v_a_2863_);
v___y_2835_ = v___y_2856_;
v___y_2836_ = v___y_2857_;
v_a_2837_ = v___x_2864_;
goto v___jp_2834_;
}
else
{
lean_object* v_a_2865_; 
lean_dec(v___y_2855_);
v_a_2865_ = lean_ctor_get(v___x_2862_, 0);
lean_inc(v_a_2865_);
lean_dec_ref_known(v___x_2862_, 1);
v___y_2830_ = v___y_2856_;
v___y_2831_ = v___y_2857_;
v_a_2832_ = v_a_2865_;
goto v___jp_2829_;
}
}
}
v___jp_2866_:
{
lean_object* v___x_2874_; double v___x_2875_; double v___x_2876_; double v___x_2877_; double v___x_2878_; double v___x_2879_; lean_object* v___x_2880_; lean_object* v___x_2881_; lean_object* v___x_2882_; lean_object* v___x_2883_; lean_object* v___x_2884_; 
v___x_2874_ = lean_io_mono_nanos_now();
v___x_2875_ = lean_float_of_nat(v___y_2868_);
lean_dec(v___y_2868_);
v___x_2876_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2877_ = lean_float_div(v___x_2875_, v___x_2876_);
v___x_2878_ = lean_float_of_nat(v___x_2874_);
lean_dec(v___x_2874_);
v___x_2879_ = lean_float_div(v___x_2878_, v___x_2876_);
v___x_2880_ = lean_box_float(v___x_2877_);
v___x_2881_ = lean_box_float(v___x_2879_);
v___x_2882_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2882_, 0, v___x_2880_);
lean_ctor_set(v___x_2882_, 1, v___x_2881_);
v___x_2883_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2883_, 0, v_a_2873_);
lean_ctor_set(v___x_2883_, 1, v___x_2882_);
lean_inc(v_trace_2570_);
v___x_2884_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_2570_, v_hasTrace_2592_, v___x_2664_, v_options_2591_, v___y_2870_, v___y_2867_, v___y_2869_, v___x_2883_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
v___y_2848_ = v___y_2871_;
v___y_2849_ = v___y_2872_;
v___y_2850_ = v___x_2884_;
goto v___jp_2847_;
}
v___jp_2885_:
{
lean_object* v___x_2893_; 
v___x_2893_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2893_, 0, v_a_2892_);
v___y_2867_ = v___y_2886_;
v___y_2868_ = v___y_2887_;
v___y_2869_ = v___y_2889_;
v___y_2870_ = v___y_2888_;
v___y_2871_ = v___y_2890_;
v___y_2872_ = v___y_2891_;
v_a_2873_ = v___x_2893_;
goto v___jp_2866_;
}
v___jp_2894_:
{
lean_object* v___x_2902_; 
v___x_2902_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2902_, 0, v_a_2901_);
v___y_2867_ = v___y_2895_;
v___y_2868_ = v___y_2896_;
v___y_2869_ = v___y_2898_;
v___y_2870_ = v___y_2897_;
v___y_2871_ = v___y_2899_;
v___y_2872_ = v___y_2900_;
v_a_2873_ = v___x_2902_;
goto v___jp_2866_;
}
v___jp_2903_:
{
lean_object* v___x_2913_; lean_object* v___x_2914_; 
v___x_2913_ = l_List_appendTR___redArg(v___y_2906_, v___y_2911_);
v___x_2914_ = l_List_appendTR___redArg(v___x_2913_, v_a_2912_);
v___y_2895_ = v___y_2904_;
v___y_2896_ = v___y_2905_;
v___y_2897_ = v___y_2908_;
v___y_2898_ = v___y_2907_;
v___y_2899_ = v___y_2909_;
v___y_2900_ = v___y_2910_;
v_a_2901_ = v___x_2914_;
goto v___jp_2894_;
}
v___jp_2915_:
{
uint8_t v___x_2925_; 
v___x_2925_ = l_List_isEmpty___redArg(v___y_2924_);
lean_dec(v___y_2924_);
if (v___x_2925_ == 0)
{
lean_object* v___x_2926_; lean_object* v___x_2927_; 
lean_dec(v___y_2922_);
lean_dec(v___y_2918_);
lean_dec(v_snd_2585_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec_ref(v_cfg_2569_);
v___x_2926_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2);
v___x_2927_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v___x_2926_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
if (lean_ptr_tag(v___x_2927_) == 0)
{
lean_object* v_a_2928_; 
v_a_2928_ = lean_ctor_get(v___x_2927_, 0);
lean_inc(v_a_2928_);
lean_dec_ref_known(v___x_2927_, 1);
v___y_2895_ = v___y_2916_;
v___y_2896_ = v___y_2917_;
v___y_2897_ = v___y_2920_;
v___y_2898_ = v___y_2919_;
v___y_2899_ = v___y_2921_;
v___y_2900_ = v___y_2923_;
v_a_2901_ = v_a_2928_;
goto v___jp_2894_;
}
else
{
lean_object* v_a_2929_; 
v_a_2929_ = lean_ctor_get(v___x_2927_, 0);
lean_inc(v_a_2929_);
lean_dec_ref_known(v___x_2927_, 1);
v___y_2886_ = v___y_2916_;
v___y_2887_ = v___y_2917_;
v___y_2888_ = v___y_2920_;
v___y_2889_ = v___y_2919_;
v___y_2890_ = v___y_2921_;
v___y_2891_ = v___y_2923_;
v_a_2892_ = v_a_2929_;
goto v___jp_2885_;
}
}
else
{
lean_object* v___x_2930_; 
lean_inc(v_trace_2570_);
v___x_2930_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2569_, v_trace_2570_, v_next_2571_, v_orig_2572_, v___y_2922_, v_snd_2585_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
if (lean_ptr_tag(v___x_2930_) == 0)
{
lean_object* v_a_2931_; lean_object* v___x_2932_; 
v_a_2931_ = lean_ctor_get(v___x_2930_, 0);
lean_inc(v_a_2931_);
lean_dec_ref_known(v___x_2930_, 1);
v___x_2932_ = l_List_appendTR___redArg(v___y_2918_, v_a_2931_);
v___y_2895_ = v___y_2916_;
v___y_2896_ = v___y_2917_;
v___y_2897_ = v___y_2920_;
v___y_2898_ = v___y_2919_;
v___y_2899_ = v___y_2921_;
v___y_2900_ = v___y_2923_;
v_a_2901_ = v___x_2932_;
goto v___jp_2894_;
}
else
{
lean_object* v_a_2933_; 
lean_dec(v___y_2918_);
v_a_2933_ = lean_ctor_get(v___x_2930_, 0);
lean_inc(v_a_2933_);
lean_dec_ref_known(v___x_2930_, 1);
v___y_2886_ = v___y_2916_;
v___y_2887_ = v___y_2917_;
v___y_2888_ = v___y_2920_;
v___y_2889_ = v___y_2919_;
v___y_2890_ = v___y_2921_;
v___y_2891_ = v___y_2923_;
v_a_2892_ = v_a_2933_;
goto v___jp_2885_;
}
}
}
v___jp_2934_:
{
lean_object* v___x_2942_; 
v___x_2942_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_2578_);
if (lean_ptr_tag(v___x_2942_) == 0)
{
lean_object* v_a_2943_; lean_object* v___x_2944_; lean_object* v___x_2945_; 
v_a_2943_ = lean_ctor_get(v___x_2942_, 0);
lean_inc(v_a_2943_);
lean_dec_ref_known(v___x_2942_, 1);
v___x_2944_ = lean_io_mono_nanos_now();
v___x_2945_ = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(v_hasTrace_2592_, v___x_2589_, v_goals_2573_, v___y_2938_, v_a_2576_);
if (lean_ptr_tag(v___x_2945_) == 0)
{
lean_object* v_a_2946_; uint8_t v_commitIndependentGoals_2947_; lean_object* v___x_2948_; lean_object* v___x_2949_; 
v_a_2946_ = lean_ctor_get(v___x_2945_, 0);
lean_inc(v_a_2946_);
lean_dec_ref_known(v___x_2945_, 1);
v_commitIndependentGoals_2947_ = lean_ctor_get_uint8(v_cfg_2569_, sizeof(void*)*4);
v___x_2948_ = l_List_reverse___redArg(v_a_2946_);
lean_inc(v___y_2935_);
v___x_2949_ = l_List_appendTR___redArg(v___x_2948_, v___y_2935_);
if (v_commitIndependentGoals_2947_ == 0)
{
v___y_2916_ = v_a_2943_;
v___y_2917_ = v___x_2944_;
v___y_2918_ = v___y_2935_;
v___y_2919_ = v___y_2937_;
v___y_2920_ = v___y_2936_;
v___y_2921_ = v___y_2939_;
v___y_2922_ = v___x_2949_;
v___y_2923_ = v___y_2940_;
v___y_2924_ = v___y_2941_;
goto v___jp_2915_;
}
else
{
uint8_t v___x_2950_; 
v___x_2950_ = l_List_isEmpty___redArg(v___y_2935_);
if (v___x_2950_ == 0)
{
lean_object* v___x_2951_; 
v___x_2951_ = l_Lean_Meta_saveState___redArg(v_a_2576_, v_a_2578_);
if (lean_ptr_tag(v___x_2951_) == 0)
{
lean_object* v_a_2952_; lean_object* v___x_2953_; 
v_a_2952_ = lean_ctor_get(v___x_2951_, 0);
lean_inc(v_a_2952_);
lean_dec_ref_known(v___x_2951_, 1);
lean_inc(v_snd_2585_);
lean_inc(v_trace_2570_);
v___x_2953_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2569_, v_trace_2570_, v_next_2571_, v_orig_2572_, v___x_2949_, v_snd_2585_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
if (lean_ptr_tag(v___x_2953_) == 0)
{
lean_object* v_a_2954_; 
lean_dec(v_a_2952_);
lean_dec(v_snd_2585_);
v_a_2954_ = lean_ctor_get(v___x_2953_, 0);
lean_inc(v_a_2954_);
lean_dec_ref_known(v___x_2953_, 1);
v___y_2904_ = v_a_2943_;
v___y_2905_ = v___x_2944_;
v___y_2906_ = v___y_2935_;
v___y_2907_ = v___y_2937_;
v___y_2908_ = v___y_2936_;
v___y_2909_ = v___y_2939_;
v___y_2910_ = v___y_2940_;
v___y_2911_ = v___y_2941_;
v_a_2912_ = v_a_2954_;
goto v___jp_2903_;
}
else
{
lean_object* v_a_2955_; uint8_t v___x_2956_; 
v_a_2955_ = lean_ctor_get(v___x_2953_, 0);
lean_inc(v_a_2955_);
lean_dec_ref_known(v___x_2953_, 1);
v___x_2956_ = l_Lean_Exception_isInterrupt(v_a_2955_);
if (v___x_2956_ == 0)
{
uint8_t v___x_2957_; 
lean_inc(v_a_2955_);
v___x_2957_ = l_Lean_Exception_isRuntime(v_a_2955_);
if (v___x_2957_ == 0)
{
lean_object* v___x_2958_; 
lean_dec(v_a_2955_);
v___x_2958_ = l_Lean_Meta_SavedState_restore___redArg(v_a_2952_, v_a_2576_, v_a_2578_);
if (lean_ptr_tag(v___x_2958_) == 0)
{
lean_dec_ref_known(v___x_2958_, 1);
v___y_2904_ = v_a_2943_;
v___y_2905_ = v___x_2944_;
v___y_2906_ = v___y_2935_;
v___y_2907_ = v___y_2937_;
v___y_2908_ = v___y_2936_;
v___y_2909_ = v___y_2939_;
v___y_2910_ = v___y_2940_;
v___y_2911_ = v___y_2941_;
v_a_2912_ = v_snd_2585_;
goto v___jp_2903_;
}
else
{
lean_object* v_a_2959_; 
lean_dec(v___y_2941_);
lean_dec(v___y_2935_);
lean_dec(v_snd_2585_);
v_a_2959_ = lean_ctor_get(v___x_2958_, 0);
lean_inc(v_a_2959_);
lean_dec_ref_known(v___x_2958_, 1);
v___y_2886_ = v_a_2943_;
v___y_2887_ = v___x_2944_;
v___y_2888_ = v___y_2936_;
v___y_2889_ = v___y_2937_;
v___y_2890_ = v___y_2939_;
v___y_2891_ = v___y_2940_;
v_a_2892_ = v_a_2959_;
goto v___jp_2885_;
}
}
else
{
lean_dec(v_a_2952_);
lean_dec(v___y_2941_);
lean_dec(v___y_2935_);
lean_dec(v_snd_2585_);
v___y_2886_ = v_a_2943_;
v___y_2887_ = v___x_2944_;
v___y_2888_ = v___y_2936_;
v___y_2889_ = v___y_2937_;
v___y_2890_ = v___y_2939_;
v___y_2891_ = v___y_2940_;
v_a_2892_ = v_a_2955_;
goto v___jp_2885_;
}
}
else
{
lean_dec(v_a_2952_);
lean_dec(v___y_2941_);
lean_dec(v___y_2935_);
lean_dec(v_snd_2585_);
v___y_2886_ = v_a_2943_;
v___y_2887_ = v___x_2944_;
v___y_2888_ = v___y_2936_;
v___y_2889_ = v___y_2937_;
v___y_2890_ = v___y_2939_;
v___y_2891_ = v___y_2940_;
v_a_2892_ = v_a_2955_;
goto v___jp_2885_;
}
}
}
else
{
lean_object* v_a_2960_; 
lean_dec(v___x_2949_);
lean_dec(v___y_2941_);
lean_dec(v___y_2935_);
lean_dec(v_snd_2585_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec_ref(v_cfg_2569_);
v_a_2960_ = lean_ctor_get(v___x_2951_, 0);
lean_inc(v_a_2960_);
lean_dec_ref_known(v___x_2951_, 1);
v___y_2886_ = v_a_2943_;
v___y_2887_ = v___x_2944_;
v___y_2888_ = v___y_2936_;
v___y_2889_ = v___y_2937_;
v___y_2890_ = v___y_2939_;
v___y_2891_ = v___y_2940_;
v_a_2892_ = v_a_2960_;
goto v___jp_2885_;
}
}
else
{
v___y_2916_ = v_a_2943_;
v___y_2917_ = v___x_2944_;
v___y_2918_ = v___y_2935_;
v___y_2919_ = v___y_2937_;
v___y_2920_ = v___y_2936_;
v___y_2921_ = v___y_2939_;
v___y_2922_ = v___x_2949_;
v___y_2923_ = v___y_2940_;
v___y_2924_ = v___y_2941_;
goto v___jp_2915_;
}
}
}
else
{
lean_object* v_a_2961_; 
lean_dec(v___y_2941_);
lean_dec(v___y_2935_);
lean_dec(v_snd_2585_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec_ref(v_cfg_2569_);
v_a_2961_ = lean_ctor_get(v___x_2945_, 0);
lean_inc(v_a_2961_);
lean_dec_ref_known(v___x_2945_, 1);
v___y_2886_ = v_a_2943_;
v___y_2887_ = v___x_2944_;
v___y_2888_ = v___y_2936_;
v___y_2889_ = v___y_2937_;
v___y_2890_ = v___y_2939_;
v___y_2891_ = v___y_2940_;
v_a_2892_ = v_a_2961_;
goto v___jp_2885_;
}
}
else
{
lean_object* v_a_2962_; 
lean_dec(v___y_2941_);
lean_dec(v___y_2938_);
lean_dec_ref(v___y_2937_);
lean_dec(v___y_2935_);
lean_dec(v_snd_2585_);
lean_dec(v_goals_2573_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec_ref(v_cfg_2569_);
v_a_2962_ = lean_ctor_get(v___x_2942_, 0);
lean_inc(v_a_2962_);
lean_dec_ref_known(v___x_2942_, 1);
v___y_2830_ = v___y_2939_;
v___y_2831_ = v___y_2940_;
v_a_2832_ = v_a_2962_;
goto v___jp_2829_;
}
}
v___jp_2963_:
{
lean_object* v___x_2964_; 
v___x_2964_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_2578_);
if (lean_ptr_tag(v___x_2964_) == 0)
{
lean_object* v_a_2965_; lean_object* v___x_2966_; uint8_t v___x_2967_; 
v_a_2965_ = lean_ctor_get(v___x_2964_, 0);
lean_inc(v_a_2965_);
lean_dec_ref_known(v___x_2964_, 1);
v___x_2966_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2967_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_2591_, v___x_2966_);
if (v___x_2967_ == 0)
{
lean_object* v___x_2968_; lean_object* v___x_2969_; 
lean_del_object(v___x_2587_);
v___x_2968_ = lean_io_mono_nanos_now();
v___x_2969_ = l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___redArg(v_fst_2584_, v___f_2580_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
if (lean_ptr_tag(v___x_2969_) == 0)
{
lean_object* v_a_2970_; lean_object* v_fst_2971_; lean_object* v_snd_2972_; lean_object* v___x_2973_; lean_object* v___f_2974_; lean_object* v___x_2975_; 
v_a_2970_ = lean_ctor_get(v___x_2969_, 0);
lean_inc(v_a_2970_);
lean_dec_ref_known(v___x_2969_, 1);
v_fst_2971_ = lean_ctor_get(v_a_2970_, 0);
lean_inc_n(v_fst_2971_, 2);
v_snd_2972_ = lean_ctor_get(v_a_2970_, 1);
lean_inc(v_snd_2972_);
lean_dec(v_a_2970_);
v___x_2973_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__3(v_snd_2972_, v___x_2581_);
lean_inc(v___x_2973_);
v___f_2974_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___boxed), 8, 2);
lean_closure_set(v___f_2974_, 0, v_fst_2971_);
lean_closure_set(v___f_2974_, 1, v___x_2973_);
v___x_2975_ = lean_box(0);
if (v___x_2667_ == 0)
{
lean_object* v___x_2976_; uint8_t v___x_2977_; 
v___x_2976_ = l_Lean_trace_profiler;
v___x_2977_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_2591_, v___x_2976_);
if (v___x_2977_ == 0)
{
lean_object* v___x_2978_; 
lean_dec_ref(v___f_2974_);
v___x_2978_ = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(v_hasTrace_2592_, v___x_2589_, v_goals_2573_, v___x_2975_, v_a_2576_);
if (lean_ptr_tag(v___x_2978_) == 0)
{
lean_object* v_a_2979_; uint8_t v_commitIndependentGoals_2980_; lean_object* v___x_2981_; lean_object* v___x_2982_; 
v_a_2979_ = lean_ctor_get(v___x_2978_, 0);
lean_inc(v_a_2979_);
lean_dec_ref_known(v___x_2978_, 1);
v_commitIndependentGoals_2980_ = lean_ctor_get_uint8(v_cfg_2569_, sizeof(void*)*4);
v___x_2981_ = l_List_reverse___redArg(v_a_2979_);
lean_inc(v___x_2973_);
v___x_2982_ = l_List_appendTR___redArg(v___x_2981_, v___x_2973_);
if (v_commitIndependentGoals_2980_ == 0)
{
v___y_2854_ = v___x_2982_;
v___y_2855_ = v___x_2973_;
v___y_2856_ = v___x_2968_;
v___y_2857_ = v_a_2965_;
v___y_2858_ = v_fst_2971_;
goto v___jp_2853_;
}
else
{
uint8_t v___x_2983_; 
v___x_2983_ = l_List_isEmpty___redArg(v___x_2973_);
if (v___x_2983_ == 0)
{
lean_object* v___x_2984_; 
v___x_2984_ = l_Lean_Meta_saveState___redArg(v_a_2576_, v_a_2578_);
if (lean_ptr_tag(v___x_2984_) == 0)
{
lean_object* v_a_2985_; lean_object* v___x_2986_; 
v_a_2985_ = lean_ctor_get(v___x_2984_, 0);
lean_inc(v_a_2985_);
lean_dec_ref_known(v___x_2984_, 1);
lean_inc(v_snd_2585_);
lean_inc(v_trace_2570_);
v___x_2986_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2569_, v_trace_2570_, v_next_2571_, v_orig_2572_, v___x_2982_, v_snd_2585_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
if (lean_ptr_tag(v___x_2986_) == 0)
{
lean_object* v_a_2987_; 
lean_dec(v_a_2985_);
lean_dec(v_snd_2585_);
v_a_2987_ = lean_ctor_get(v___x_2986_, 0);
lean_inc(v_a_2987_);
lean_dec_ref_known(v___x_2986_, 1);
v___y_2840_ = v___x_2973_;
v___y_2841_ = v___x_2968_;
v___y_2842_ = v_a_2965_;
v___y_2843_ = v_fst_2971_;
v_a_2844_ = v_a_2987_;
goto v___jp_2839_;
}
else
{
lean_object* v_a_2988_; uint8_t v___x_2989_; 
v_a_2988_ = lean_ctor_get(v___x_2986_, 0);
lean_inc(v_a_2988_);
lean_dec_ref_known(v___x_2986_, 1);
v___x_2989_ = l_Lean_Exception_isInterrupt(v_a_2988_);
if (v___x_2989_ == 0)
{
uint8_t v___x_2990_; 
lean_inc(v_a_2988_);
v___x_2990_ = l_Lean_Exception_isRuntime(v_a_2988_);
if (v___x_2990_ == 0)
{
lean_object* v___x_2991_; 
lean_dec(v_a_2988_);
v___x_2991_ = l_Lean_Meta_SavedState_restore___redArg(v_a_2985_, v_a_2576_, v_a_2578_);
if (lean_ptr_tag(v___x_2991_) == 0)
{
lean_dec_ref_known(v___x_2991_, 1);
v___y_2840_ = v___x_2973_;
v___y_2841_ = v___x_2968_;
v___y_2842_ = v_a_2965_;
v___y_2843_ = v_fst_2971_;
v_a_2844_ = v_snd_2585_;
goto v___jp_2839_;
}
else
{
lean_object* v_a_2992_; 
lean_dec(v___x_2973_);
lean_dec(v_fst_2971_);
lean_dec(v_snd_2585_);
v_a_2992_ = lean_ctor_get(v___x_2991_, 0);
lean_inc(v_a_2992_);
lean_dec_ref_known(v___x_2991_, 1);
v___y_2830_ = v___x_2968_;
v___y_2831_ = v_a_2965_;
v_a_2832_ = v_a_2992_;
goto v___jp_2829_;
}
}
else
{
lean_dec(v_a_2985_);
lean_dec(v___x_2973_);
lean_dec(v_fst_2971_);
lean_dec(v_snd_2585_);
v___y_2830_ = v___x_2968_;
v___y_2831_ = v_a_2965_;
v_a_2832_ = v_a_2988_;
goto v___jp_2829_;
}
}
else
{
lean_dec(v_a_2985_);
lean_dec(v___x_2973_);
lean_dec(v_fst_2971_);
lean_dec(v_snd_2585_);
v___y_2830_ = v___x_2968_;
v___y_2831_ = v_a_2965_;
v_a_2832_ = v_a_2988_;
goto v___jp_2829_;
}
}
}
else
{
lean_object* v_a_2993_; 
lean_dec(v___x_2982_);
lean_dec(v___x_2973_);
lean_dec(v_fst_2971_);
lean_dec(v_snd_2585_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec_ref(v_cfg_2569_);
v_a_2993_ = lean_ctor_get(v___x_2984_, 0);
lean_inc(v_a_2993_);
lean_dec_ref_known(v___x_2984_, 1);
v___y_2830_ = v___x_2968_;
v___y_2831_ = v_a_2965_;
v_a_2832_ = v_a_2993_;
goto v___jp_2829_;
}
}
else
{
v___y_2854_ = v___x_2982_;
v___y_2855_ = v___x_2973_;
v___y_2856_ = v___x_2968_;
v___y_2857_ = v_a_2965_;
v___y_2858_ = v_fst_2971_;
goto v___jp_2853_;
}
}
}
else
{
lean_object* v_a_2994_; 
lean_dec(v___x_2973_);
lean_dec(v_fst_2971_);
lean_dec(v_snd_2585_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec_ref(v_cfg_2569_);
v_a_2994_ = lean_ctor_get(v___x_2978_, 0);
lean_inc(v_a_2994_);
lean_dec_ref_known(v___x_2978_, 1);
v___y_2830_ = v___x_2968_;
v___y_2831_ = v_a_2965_;
v_a_2832_ = v_a_2994_;
goto v___jp_2829_;
}
}
else
{
v___y_2935_ = v___x_2973_;
v___y_2936_ = v___x_2667_;
v___y_2937_ = v___f_2974_;
v___y_2938_ = v___x_2975_;
v___y_2939_ = v___x_2968_;
v___y_2940_ = v_a_2965_;
v___y_2941_ = v_fst_2971_;
goto v___jp_2934_;
}
}
else
{
v___y_2935_ = v___x_2973_;
v___y_2936_ = v___x_2667_;
v___y_2937_ = v___f_2974_;
v___y_2938_ = v___x_2975_;
v___y_2939_ = v___x_2968_;
v___y_2940_ = v_a_2965_;
v___y_2941_ = v_fst_2971_;
goto v___jp_2934_;
}
}
else
{
lean_object* v_a_2995_; 
lean_dec(v_snd_2585_);
lean_dec(v_goals_2573_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec_ref(v_cfg_2569_);
v_a_2995_ = lean_ctor_get(v___x_2969_, 0);
lean_inc(v_a_2995_);
lean_dec_ref_known(v___x_2969_, 1);
v___y_2830_ = v___x_2968_;
v___y_2831_ = v_a_2965_;
v_a_2832_ = v_a_2995_;
goto v___jp_2829_;
}
}
else
{
lean_object* v___x_2996_; lean_object* v___x_2997_; 
v___x_2996_ = lean_io_get_num_heartbeats();
v___x_2997_ = l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___redArg(v_fst_2584_, v___f_2580_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
if (lean_ptr_tag(v___x_2997_) == 0)
{
lean_object* v_a_2998_; lean_object* v_fst_2999_; lean_object* v_snd_3000_; lean_object* v___x_3001_; lean_object* v___f_3002_; lean_object* v___x_3003_; 
v_a_2998_ = lean_ctor_get(v___x_2997_, 0);
lean_inc(v_a_2998_);
lean_dec_ref_known(v___x_2997_, 1);
v_fst_2999_ = lean_ctor_get(v_a_2998_, 0);
lean_inc_n(v_fst_2999_, 2);
v_snd_3000_ = lean_ctor_get(v_a_2998_, 1);
lean_inc(v_snd_3000_);
lean_dec(v_a_2998_);
v___x_3001_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__3(v_snd_3000_, v___x_2581_);
lean_inc(v___x_3001_);
v___f_3002_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___boxed), 8, 2);
lean_closure_set(v___f_3002_, 0, v_fst_2999_);
lean_closure_set(v___f_3002_, 1, v___x_3001_);
v___x_3003_ = lean_box(0);
if (v___x_2667_ == 0)
{
lean_object* v___x_3004_; uint8_t v___x_3005_; 
v___x_3004_ = l_Lean_trace_profiler;
v___x_3005_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_2591_, v___x_3004_);
if (v___x_3005_ == 0)
{
lean_object* v___x_3006_; 
lean_dec_ref(v___f_3002_);
v___x_3006_ = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(v___x_2967_, v___x_2589_, v_goals_2573_, v___x_3003_, v_a_2576_);
if (lean_ptr_tag(v___x_3006_) == 0)
{
lean_object* v_a_3007_; uint8_t v_commitIndependentGoals_3008_; lean_object* v___x_3009_; lean_object* v___x_3010_; 
v_a_3007_ = lean_ctor_get(v___x_3006_, 0);
lean_inc(v_a_3007_);
lean_dec_ref_known(v___x_3006_, 1);
v_commitIndependentGoals_3008_ = lean_ctor_get_uint8(v_cfg_2569_, sizeof(void*)*4);
v___x_3009_ = l_List_reverse___redArg(v_a_3007_);
lean_inc(v___x_3001_);
v___x_3010_ = l_List_appendTR___redArg(v___x_3009_, v___x_3001_);
if (v_commitIndependentGoals_3008_ == 0)
{
v___y_2802_ = v___x_2996_;
v___y_2803_ = v___x_3010_;
v___y_2804_ = v_a_2965_;
v___y_2805_ = v_fst_2999_;
v___y_2806_ = v___x_3001_;
goto v___jp_2801_;
}
else
{
uint8_t v___x_3011_; 
v___x_3011_ = l_List_isEmpty___redArg(v___x_3001_);
if (v___x_3011_ == 0)
{
lean_object* v___x_3012_; 
v___x_3012_ = l_Lean_Meta_saveState___redArg(v_a_2576_, v_a_2578_);
if (lean_ptr_tag(v___x_3012_) == 0)
{
lean_object* v_a_3013_; lean_object* v___x_3014_; 
v_a_3013_ = lean_ctor_get(v___x_3012_, 0);
lean_inc(v_a_3013_);
lean_dec_ref_known(v___x_3012_, 1);
lean_inc(v_snd_2585_);
lean_inc(v_trace_2570_);
v___x_3014_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2569_, v_trace_2570_, v_next_2571_, v_orig_2572_, v___x_3010_, v_snd_2585_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
if (lean_ptr_tag(v___x_3014_) == 0)
{
lean_object* v_a_3015_; 
lean_dec(v_a_3013_);
lean_dec(v_snd_2585_);
v_a_3015_ = lean_ctor_get(v___x_3014_, 0);
lean_inc(v_a_3015_);
lean_dec_ref_known(v___x_3014_, 1);
v___y_2688_ = v___x_2996_;
v___y_2689_ = v_a_2965_;
v___y_2690_ = v_fst_2999_;
v___y_2691_ = v___x_3001_;
v_a_2692_ = v_a_3015_;
goto v___jp_2687_;
}
else
{
lean_object* v_a_3016_; uint8_t v___x_3017_; 
v_a_3016_ = lean_ctor_get(v___x_3014_, 0);
lean_inc(v_a_3016_);
lean_dec_ref_known(v___x_3014_, 1);
v___x_3017_ = l_Lean_Exception_isInterrupt(v_a_3016_);
if (v___x_3017_ == 0)
{
uint8_t v___x_3018_; 
lean_inc(v_a_3016_);
v___x_3018_ = l_Lean_Exception_isRuntime(v_a_3016_);
if (v___x_3018_ == 0)
{
lean_object* v___x_3019_; 
lean_dec(v_a_3016_);
v___x_3019_ = l_Lean_Meta_SavedState_restore___redArg(v_a_3013_, v_a_2576_, v_a_2578_);
if (lean_ptr_tag(v___x_3019_) == 0)
{
lean_dec_ref_known(v___x_3019_, 1);
v___y_2688_ = v___x_2996_;
v___y_2689_ = v_a_2965_;
v___y_2690_ = v_fst_2999_;
v___y_2691_ = v___x_3001_;
v_a_2692_ = v_snd_2585_;
goto v___jp_2687_;
}
else
{
lean_object* v_a_3020_; 
lean_dec(v___x_3001_);
lean_dec(v_fst_2999_);
lean_dec(v_snd_2585_);
v_a_3020_ = lean_ctor_get(v___x_3019_, 0);
lean_inc(v_a_3020_);
lean_dec_ref_known(v___x_3019_, 1);
v___y_2696_ = v___x_2996_;
v___y_2697_ = v_a_2965_;
v_a_2698_ = v_a_3020_;
goto v___jp_2695_;
}
}
else
{
lean_dec(v_a_3013_);
lean_dec(v___x_3001_);
lean_dec(v_fst_2999_);
lean_dec(v_snd_2585_);
v___y_2696_ = v___x_2996_;
v___y_2697_ = v_a_2965_;
v_a_2698_ = v_a_3016_;
goto v___jp_2695_;
}
}
else
{
lean_dec(v_a_3013_);
lean_dec(v___x_3001_);
lean_dec(v_fst_2999_);
lean_dec(v_snd_2585_);
v___y_2696_ = v___x_2996_;
v___y_2697_ = v_a_2965_;
v_a_2698_ = v_a_3016_;
goto v___jp_2695_;
}
}
}
else
{
lean_object* v_a_3021_; 
lean_dec(v___x_3010_);
lean_dec(v___x_3001_);
lean_dec(v_fst_2999_);
lean_dec(v_snd_2585_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec_ref(v_cfg_2569_);
v_a_3021_ = lean_ctor_get(v___x_3012_, 0);
lean_inc(v_a_3021_);
lean_dec_ref_known(v___x_3012_, 1);
v___y_2696_ = v___x_2996_;
v___y_2697_ = v_a_2965_;
v_a_2698_ = v_a_3021_;
goto v___jp_2695_;
}
}
else
{
v___y_2802_ = v___x_2996_;
v___y_2803_ = v___x_3010_;
v___y_2804_ = v_a_2965_;
v___y_2805_ = v_fst_2999_;
v___y_2806_ = v___x_3001_;
goto v___jp_2801_;
}
}
}
else
{
lean_object* v_a_3022_; 
lean_dec(v___x_3001_);
lean_dec(v_fst_2999_);
lean_dec(v_snd_2585_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec_ref(v_cfg_2569_);
v_a_3022_ = lean_ctor_get(v___x_3006_, 0);
lean_inc(v_a_3022_);
lean_dec_ref_known(v___x_3006_, 1);
v___y_2696_ = v___x_2996_;
v___y_2697_ = v_a_2965_;
v_a_2698_ = v_a_3022_;
goto v___jp_2695_;
}
}
else
{
v___y_2772_ = v___f_3002_;
v___y_2773_ = v___x_3003_;
v___y_2774_ = v___x_2996_;
v___y_2775_ = v___x_2967_;
v___y_2776_ = v_a_2965_;
v___y_2777_ = v___x_2667_;
v___y_2778_ = v_fst_2999_;
v___y_2779_ = v___x_3001_;
goto v___jp_2771_;
}
}
else
{
v___y_2772_ = v___f_3002_;
v___y_2773_ = v___x_3003_;
v___y_2774_ = v___x_2996_;
v___y_2775_ = v___x_2967_;
v___y_2776_ = v_a_2965_;
v___y_2777_ = v___x_2667_;
v___y_2778_ = v_fst_2999_;
v___y_2779_ = v___x_3001_;
goto v___jp_2771_;
}
}
else
{
lean_object* v_a_3023_; 
lean_dec(v_snd_2585_);
lean_dec(v_goals_2573_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec_ref(v_cfg_2569_);
v_a_3023_ = lean_ctor_get(v___x_2997_, 0);
lean_inc(v_a_3023_);
lean_dec_ref_known(v___x_2997_, 1);
v___y_2696_ = v___x_2996_;
v___y_2697_ = v_a_2965_;
v_a_2698_ = v_a_3023_;
goto v___jp_2695_;
}
}
}
else
{
lean_object* v_a_3024_; lean_object* v___x_3026_; uint8_t v_isShared_3027_; uint8_t v_isSharedCheck_3031_; 
lean_dec_ref(v___f_2663_);
lean_del_object(v___x_2587_);
lean_dec(v_snd_2585_);
lean_dec(v_fst_2584_);
lean_dec_ref(v___f_2580_);
lean_dec(v_goals_2573_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec(v_trace_2570_);
lean_dec_ref(v_cfg_2569_);
v_a_3024_ = lean_ctor_get(v___x_2964_, 0);
v_isSharedCheck_3031_ = !lean_is_exclusive(v___x_2964_);
if (v_isSharedCheck_3031_ == 0)
{
v___x_3026_ = v___x_2964_;
v_isShared_3027_ = v_isSharedCheck_3031_;
goto v_resetjp_3025_;
}
else
{
lean_inc(v_a_3024_);
lean_dec(v___x_2964_);
v___x_3026_ = lean_box(0);
v_isShared_3027_ = v_isSharedCheck_3031_;
goto v_resetjp_3025_;
}
v_resetjp_3025_:
{
lean_object* v___x_3029_; 
if (v_isShared_3027_ == 0)
{
v___x_3029_ = v___x_3026_;
goto v_reusejp_3028_;
}
else
{
lean_object* v_reuseFailAlloc_3030_; 
v_reuseFailAlloc_3030_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3030_, 0, v_a_3024_);
v___x_3029_ = v_reuseFailAlloc_3030_;
goto v_reusejp_3028_;
}
v_reusejp_3028_:
{
return v___x_3029_;
}
}
}
}
}
}
else
{
lean_object* v_maxDepth_3223_; lean_object* v___x_3224_; lean_object* v___x_3225_; 
lean_del_object(v___x_2587_);
lean_dec(v_snd_2585_);
lean_dec(v_fst_2584_);
lean_dec_ref(v___f_2580_);
lean_dec(v_goals_2573_);
v_maxDepth_3223_ = lean_ctor_get(v_cfg_2569_, 0);
lean_inc(v_maxDepth_3223_);
v___x_3224_ = lean_box(0);
v___x_3225_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_2569_, v_trace_2570_, v_next_2571_, v_orig_2572_, v_maxDepth_3223_, v_remaining_2574_, v___x_3224_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_);
return v___x_3225_;
}
}
}
else
{
lean_object* v_a_3227_; lean_object* v___x_3229_; uint8_t v_isShared_3230_; uint8_t v_isSharedCheck_3234_; 
lean_dec_ref(v___f_2580_);
lean_dec(v_remaining_2574_);
lean_dec(v_goals_2573_);
lean_dec(v_orig_2572_);
lean_dec_ref(v_next_2571_);
lean_dec(v_trace_2570_);
lean_dec_ref(v_cfg_2569_);
v_a_3227_ = lean_ctor_get(v___x_2582_, 0);
v_isSharedCheck_3234_ = !lean_is_exclusive(v___x_2582_);
if (v_isSharedCheck_3234_ == 0)
{
v___x_3229_ = v___x_2582_;
v_isShared_3230_ = v_isSharedCheck_3234_;
goto v_resetjp_3228_;
}
else
{
lean_inc(v_a_3227_);
lean_dec(v___x_2582_);
v___x_3229_ = lean_box(0);
v_isShared_3230_ = v_isSharedCheck_3234_;
goto v_resetjp_3228_;
}
v_resetjp_3228_:
{
lean_object* v___x_3232_; 
if (v_isShared_3230_ == 0)
{
v___x_3232_ = v___x_3229_;
goto v_reusejp_3231_;
}
else
{
lean_object* v_reuseFailAlloc_3233_; 
v_reuseFailAlloc_3233_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3233_, 0, v_a_3227_);
v___x_3232_ = v_reuseFailAlloc_3233_;
goto v_reusejp_3231_;
}
v_reusejp_3231_:
{
return v___x_3232_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___boxed(lean_object* v_cfg_3235_, lean_object* v_trace_3236_, lean_object* v_next_3237_, lean_object* v_orig_3238_, lean_object* v_goals_3239_, lean_object* v_remaining_3240_, lean_object* v_a_3241_, lean_object* v_a_3242_, lean_object* v_a_3243_, lean_object* v_a_3244_, lean_object* v_a_3245_){
_start:
{
lean_object* v_res_3246_; 
v_res_3246_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_3235_, v_trace_3236_, v_next_3237_, v_orig_3238_, v_goals_3239_, v_remaining_3240_, v_a_3241_, v_a_3242_, v_a_3243_, v_a_3244_);
lean_dec(v_a_3244_);
lean_dec_ref(v_a_3243_);
lean_dec(v_a_3242_);
lean_dec_ref(v_a_3241_);
return v_res_3246_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2(lean_object* v_00_u03b1_3247_, lean_object* v_00_u03b2_3248_, lean_object* v_L_3249_, lean_object* v_f_3250_, lean_object* v___y_3251_, lean_object* v___y_3252_, lean_object* v___y_3253_, lean_object* v___y_3254_){
_start:
{
lean_object* v___x_3256_; 
v___x_3256_ = l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___redArg(v_L_3249_, v_f_3250_, v___y_3251_, v___y_3252_, v___y_3253_, v___y_3254_);
return v___x_3256_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___boxed(lean_object* v_00_u03b1_3257_, lean_object* v_00_u03b2_3258_, lean_object* v_L_3259_, lean_object* v_f_3260_, lean_object* v___y_3261_, lean_object* v___y_3262_, lean_object* v___y_3263_, lean_object* v___y_3264_, lean_object* v___y_3265_){
_start:
{
lean_object* v_res_3266_; 
v_res_3266_ = l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2(v_00_u03b1_3257_, v_00_u03b2_3258_, v_L_3259_, v_f_3260_, v___y_3261_, v___y_3262_, v___y_3263_, v___y_3264_);
lean_dec(v___y_3264_);
lean_dec_ref(v___y_3263_);
lean_dec(v___y_3262_);
lean_dec_ref(v___y_3261_);
return v_res_3266_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4(uint8_t v___x_3267_, lean_object* v_x_3268_, lean_object* v_x_3269_, lean_object* v___y_3270_, lean_object* v___y_3271_, lean_object* v___y_3272_, lean_object* v___y_3273_){
_start:
{
lean_object* v___x_3275_; 
v___x_3275_ = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4___redArg(v___x_3267_, v_x_3268_, v_x_3269_, v___y_3271_);
return v___x_3275_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4___boxed(lean_object* v___x_3276_, lean_object* v_x_3277_, lean_object* v_x_3278_, lean_object* v___y_3279_, lean_object* v___y_3280_, lean_object* v___y_3281_, lean_object* v___y_3282_, lean_object* v___y_3283_){
_start:
{
uint8_t v___x_46554__boxed_3284_; lean_object* v_res_3285_; 
v___x_46554__boxed_3284_ = lean_unbox(v___x_3276_);
v_res_3285_ = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4(v___x_46554__boxed_3284_, v_x_3277_, v_x_3278_, v___y_3279_, v___y_3280_, v___y_3281_, v___y_3282_);
lean_dec(v___y_3282_);
lean_dec_ref(v___y_3281_);
lean_dec(v___y_3280_);
lean_dec_ref(v___y_3279_);
return v_res_3285_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5(uint8_t v___x_3286_, uint8_t v___x_3287_, lean_object* v_x_3288_, lean_object* v_x_3289_, lean_object* v___y_3290_, lean_object* v___y_3291_, lean_object* v___y_3292_, lean_object* v___y_3293_){
_start:
{
lean_object* v___x_3295_; 
v___x_3295_ = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(v___x_3286_, v___x_3287_, v_x_3288_, v_x_3289_, v___y_3291_);
return v___x_3295_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___boxed(lean_object* v___x_3296_, lean_object* v___x_3297_, lean_object* v_x_3298_, lean_object* v_x_3299_, lean_object* v___y_3300_, lean_object* v___y_3301_, lean_object* v___y_3302_, lean_object* v___y_3303_, lean_object* v___y_3304_){
_start:
{
uint8_t v___x_46580__boxed_3305_; uint8_t v___x_46581__boxed_3306_; lean_object* v_res_3307_; 
v___x_46580__boxed_3305_ = lean_unbox(v___x_3296_);
v___x_46581__boxed_3306_ = lean_unbox(v___x_3297_);
v_res_3307_ = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5(v___x_46580__boxed_3305_, v___x_46581__boxed_3306_, v_x_3298_, v_x_3299_, v___y_3300_, v___y_3301_, v___y_3302_, v___y_3303_);
lean_dec(v___y_3303_);
lean_dec_ref(v___y_3302_);
lean_dec(v___y_3301_);
lean_dec_ref(v___y_3300_);
return v_res_3307_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2(lean_object* v_00_u03b1_3308_, lean_object* v_00_u03b2_3309_, lean_object* v_f_3310_, lean_object* v_x_3311_, lean_object* v_x_3312_, lean_object* v___y_3313_, lean_object* v___y_3314_, lean_object* v___y_3315_, lean_object* v___y_3316_){
_start:
{
lean_object* v___x_3318_; 
v___x_3318_ = l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2___redArg(v_f_3310_, v_x_3311_, v_x_3312_, v___y_3313_, v___y_3314_, v___y_3315_, v___y_3316_);
return v___x_3318_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2___boxed(lean_object* v_00_u03b1_3319_, lean_object* v_00_u03b2_3320_, lean_object* v_f_3321_, lean_object* v_x_3322_, lean_object* v_x_3323_, lean_object* v___y_3324_, lean_object* v___y_3325_, lean_object* v___y_3326_, lean_object* v___y_3327_, lean_object* v___y_3328_){
_start:
{
lean_object* v_res_3329_; 
v_res_3329_ = l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2(v_00_u03b1_3319_, v_00_u03b2_3320_, v_f_3321_, v_x_3322_, v_x_3323_, v___y_3324_, v___y_3325_, v___y_3326_, v___y_3327_);
lean_dec(v___y_3327_);
lean_dec_ref(v___y_3326_);
lean_dec(v___y_3325_);
lean_dec_ref(v___y_3324_);
return v_res_3329_;
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__3(lean_object* v_00_u03b1_3330_, lean_object* v_00_u03b2_3331_, lean_object* v_a_3332_, lean_object* v_a_3333_){
_start:
{
lean_object* v___x_3334_; 
v___x_3334_ = l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__3___redArg(v_a_3332_, v_a_3333_);
return v___x_3334_;
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__4(lean_object* v_00_u03b1_3335_, lean_object* v_00_u03b2_3336_, lean_object* v_a_3337_, lean_object* v_a_3338_){
_start:
{
lean_object* v___x_3339_; 
v___x_3339_ = l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__4___redArg(v_a_3337_, v_a_3338_);
return v___x_3339_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_backtrack___lam__0(lean_object* v_next_3340_, lean_object* v_g_3341_, lean_object* v_f_3342_, lean_object* v___y_3343_, lean_object* v___y_3344_, lean_object* v___y_3345_, lean_object* v___y_3346_){
_start:
{
lean_object* v___x_3348_; 
lean_inc(v___y_3346_);
lean_inc_ref(v___y_3345_);
lean_inc(v___y_3344_);
lean_inc_ref(v___y_3343_);
v___x_3348_ = lean_apply_6(v_next_3340_, v_g_3341_, v___y_3343_, v___y_3344_, v___y_3345_, v___y_3346_, lean_box(0));
if (lean_ptr_tag(v___x_3348_) == 0)
{
lean_object* v_a_3349_; lean_object* v___x_3350_; 
v_a_3349_ = lean_ctor_get(v___x_3348_, 0);
lean_inc(v_a_3349_);
lean_dec_ref_known(v___x_3348_, 1);
v___x_3350_ = l_Lean_Meta_Iterator_firstM___redArg(v_a_3349_, v_f_3342_, v___y_3343_, v___y_3344_, v___y_3345_, v___y_3346_);
return v___x_3350_;
}
else
{
lean_object* v_a_3351_; lean_object* v___x_3353_; uint8_t v_isShared_3354_; uint8_t v_isSharedCheck_3358_; 
lean_dec_ref(v_f_3342_);
v_a_3351_ = lean_ctor_get(v___x_3348_, 0);
v_isSharedCheck_3358_ = !lean_is_exclusive(v___x_3348_);
if (v_isSharedCheck_3358_ == 0)
{
v___x_3353_ = v___x_3348_;
v_isShared_3354_ = v_isSharedCheck_3358_;
goto v_resetjp_3352_;
}
else
{
lean_inc(v_a_3351_);
lean_dec(v___x_3348_);
v___x_3353_ = lean_box(0);
v_isShared_3354_ = v_isSharedCheck_3358_;
goto v_resetjp_3352_;
}
v_resetjp_3352_:
{
lean_object* v___x_3356_; 
if (v_isShared_3354_ == 0)
{
v___x_3356_ = v___x_3353_;
goto v_reusejp_3355_;
}
else
{
lean_object* v_reuseFailAlloc_3357_; 
v_reuseFailAlloc_3357_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3357_, 0, v_a_3351_);
v___x_3356_ = v_reuseFailAlloc_3357_;
goto v_reusejp_3355_;
}
v_reusejp_3355_:
{
return v___x_3356_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_backtrack___lam__0___boxed(lean_object* v_next_3359_, lean_object* v_g_3360_, lean_object* v_f_3361_, lean_object* v___y_3362_, lean_object* v___y_3363_, lean_object* v___y_3364_, lean_object* v___y_3365_, lean_object* v___y_3366_){
_start:
{
lean_object* v_res_3367_; 
v_res_3367_ = l_Lean_Meta_Tactic_Backtrack_backtrack___lam__0(v_next_3359_, v_g_3360_, v_f_3361_, v___y_3362_, v___y_3363_, v___y_3364_, v___y_3365_);
lean_dec(v___y_3365_);
lean_dec_ref(v___y_3364_);
lean_dec(v___y_3363_);
lean_dec_ref(v___y_3362_);
return v_res_3367_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_backtrack(lean_object* v_cfg_3368_, lean_object* v_trace_3369_, lean_object* v_next_3370_, lean_object* v_goals_3371_, lean_object* v_a_3372_, lean_object* v_a_3373_, lean_object* v_a_3374_, lean_object* v_a_3375_){
_start:
{
lean_object* v_resolve_3377_; lean_object* v___x_3378_; 
v_resolve_3377_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Backtrack_backtrack___lam__0___boxed), 8, 1);
lean_closure_set(v_resolve_3377_, 0, v_next_3370_);
lean_inc_n(v_goals_3371_, 2);
v___x_3378_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_3368_, v_trace_3369_, v_resolve_3377_, v_goals_3371_, v_goals_3371_, v_goals_3371_, v_a_3372_, v_a_3373_, v_a_3374_, v_a_3375_);
return v___x_3378_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_backtrack___boxed(lean_object* v_cfg_3379_, lean_object* v_trace_3380_, lean_object* v_next_3381_, lean_object* v_goals_3382_, lean_object* v_a_3383_, lean_object* v_a_3384_, lean_object* v_a_3385_, lean_object* v_a_3386_, lean_object* v_a_3387_){
_start:
{
lean_object* v_res_3388_; 
v_res_3388_ = l_Lean_Meta_Tactic_Backtrack_backtrack(v_cfg_3379_, v_trace_3380_, v_next_3381_, v_goals_3382_, v_a_3383_, v_a_3384_, v_a_3385_, v_a_3386_);
lean_dec(v_a_3386_);
lean_dec_ref(v_a_3385_);
lean_dec(v_a_3384_);
lean_dec_ref(v_a_3383_);
return v_res_3388_;
}
}
lean_object* runtime_initialize_Lean_Meta_Iterator(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_IndependentOf(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Internal_Linear(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Backtrack(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Iterator(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_IndependentOf(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Internal_Linear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Backtrack(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Iterator(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_IndependentOf(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Internal_Linear(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Backtrack(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Iterator(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_IndependentOf(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Internal_Linear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Backtrack(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Backtrack(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Backtrack(builtin);
}
#ifdef __cplusplus
}
#endif
