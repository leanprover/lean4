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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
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
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_io_get_num_heartbeats();
lean_object* lean_io_mono_nanos_now();
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15___redArg(lean_object* v_keys_684_, lean_object* v_i_685_, lean_object* v_k_686_){
_start:
{
lean_object* v___x_687_; uint8_t v___x_688_; 
v___x_687_ = lean_array_get_size(v_keys_684_);
v___x_688_ = lean_nat_dec_lt(v_i_685_, v___x_687_);
if (v___x_688_ == 0)
{
lean_dec(v_i_685_);
return v___x_688_;
}
else
{
lean_object* v_k_x27_689_; uint8_t v___x_690_; 
v_k_x27_689_ = lean_array_fget_borrowed(v_keys_684_, v_i_685_);
v___x_690_ = l_Lean_instBEqMVarId_beq(v_k_686_, v_k_x27_689_);
if (v___x_690_ == 0)
{
lean_object* v___x_691_; lean_object* v___x_692_; 
v___x_691_ = lean_unsigned_to_nat(1u);
v___x_692_ = lean_nat_add(v_i_685_, v___x_691_);
lean_dec(v_i_685_);
v_i_685_ = v___x_692_;
goto _start;
}
else
{
lean_dec(v_i_685_);
return v___x_688_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15___redArg___boxed(lean_object* v_keys_694_, lean_object* v_i_695_, lean_object* v_k_696_){
_start:
{
uint8_t v_res_697_; lean_object* v_r_698_; 
v_res_697_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15___redArg(v_keys_694_, v_i_695_, v_k_696_);
lean_dec(v_k_696_);
lean_dec_ref(v_keys_694_);
v_r_698_ = lean_box(v_res_697_);
return v_r_698_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12___redArg(lean_object* v_x_699_, size_t v_x_700_, lean_object* v_x_701_){
_start:
{
if (lean_ptr_tag(v_x_699_) == 0)
{
lean_object* v_es_702_; lean_object* v___x_703_; size_t v___x_704_; size_t v___x_705_; lean_object* v_j_706_; lean_object* v___x_707_; 
v_es_702_ = lean_ctor_get(v_x_699_, 0);
v___x_703_ = lean_box(2);
v___x_704_ = ((size_t)31ULL);
v___x_705_ = lean_usize_land(v_x_700_, v___x_704_);
v_j_706_ = lean_usize_to_nat(v___x_705_);
v___x_707_ = lean_array_get_borrowed(v___x_703_, v_es_702_, v_j_706_);
lean_dec(v_j_706_);
switch(lean_obj_tag(v___x_707_))
{
case 0:
{
lean_object* v_key_708_; uint8_t v___x_709_; 
v_key_708_ = lean_ctor_get(v___x_707_, 0);
v___x_709_ = l_Lean_instBEqMVarId_beq(v_x_701_, v_key_708_);
return v___x_709_;
}
case 1:
{
lean_object* v_node_710_; size_t v___x_711_; size_t v___x_712_; 
v_node_710_ = lean_ctor_get(v___x_707_, 0);
v___x_711_ = ((size_t)5ULL);
v___x_712_ = lean_usize_shift_right(v_x_700_, v___x_711_);
v_x_699_ = v_node_710_;
v_x_700_ = v___x_712_;
goto _start;
}
default: 
{
uint8_t v___x_714_; 
v___x_714_ = 0;
return v___x_714_;
}
}
}
else
{
lean_object* v_ks_715_; lean_object* v___x_716_; uint8_t v___x_717_; 
v_ks_715_ = lean_ctor_get(v_x_699_, 0);
v___x_716_ = lean_unsigned_to_nat(0u);
v___x_717_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15___redArg(v_ks_715_, v___x_716_, v_x_701_);
return v___x_717_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12___redArg___boxed(lean_object* v_x_718_, lean_object* v_x_719_, lean_object* v_x_720_){
_start:
{
size_t v_x_69873__boxed_721_; uint8_t v_res_722_; lean_object* v_r_723_; 
v_x_69873__boxed_721_ = lean_unbox_usize(v_x_719_);
lean_dec(v_x_719_);
v_res_722_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12___redArg(v_x_718_, v_x_69873__boxed_721_, v_x_720_);
lean_dec(v_x_720_);
lean_dec_ref(v_x_718_);
v_r_723_ = lean_box(v_res_722_);
return v_r_723_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10___redArg(lean_object* v_x_724_, lean_object* v_x_725_){
_start:
{
uint64_t v___x_726_; size_t v___x_727_; uint8_t v___x_728_; 
v___x_726_ = l_Lean_instHashableMVarId_hash(v_x_725_);
v___x_727_ = lean_uint64_to_usize(v___x_726_);
v___x_728_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12___redArg(v_x_724_, v___x_727_, v_x_725_);
return v___x_728_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10___redArg___boxed(lean_object* v_x_729_, lean_object* v_x_730_){
_start:
{
uint8_t v_res_731_; lean_object* v_r_732_; 
v_res_731_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10___redArg(v_x_729_, v_x_730_);
lean_dec(v_x_730_);
lean_dec_ref(v_x_729_);
v_r_732_ = lean_box(v_res_731_);
return v_r_732_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___redArg(lean_object* v_mvarId_733_, lean_object* v___y_734_){
_start:
{
lean_object* v___x_736_; lean_object* v_mctx_737_; lean_object* v_eAssignment_738_; uint8_t v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; 
v___x_736_ = lean_st_ref_get(v___y_734_);
v_mctx_737_ = lean_ctor_get(v___x_736_, 0);
lean_inc_ref(v_mctx_737_);
lean_dec(v___x_736_);
v_eAssignment_738_ = lean_ctor_get(v_mctx_737_, 8);
lean_inc_ref(v_eAssignment_738_);
lean_dec_ref(v_mctx_737_);
v___x_739_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10___redArg(v_eAssignment_738_, v_mvarId_733_);
lean_dec_ref(v_eAssignment_738_);
v___x_740_ = lean_box(v___x_739_);
v___x_741_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_741_, 0, v___x_740_);
return v___x_741_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___redArg___boxed(lean_object* v_mvarId_742_, lean_object* v___y_743_, lean_object* v___y_744_){
_start:
{
lean_object* v_res_745_; 
v_res_745_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___redArg(v_mvarId_742_, v___y_743_);
lean_dec(v___y_743_);
lean_dec(v_mvarId_742_);
return v_res_745_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(lean_object* v_msg_746_, lean_object* v___y_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_){
_start:
{
lean_object* v_ref_752_; lean_object* v___x_753_; lean_object* v_a_754_; lean_object* v___x_756_; uint8_t v_isShared_757_; uint8_t v_isSharedCheck_762_; 
v_ref_752_ = lean_ctor_get(v___y_749_, 2);
v___x_753_ = l_Lean_addMessageContextFull___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__5(v_msg_746_, v___y_747_, v___y_748_, v___y_749_, v___y_750_);
v_a_754_ = lean_ctor_get(v___x_753_, 0);
v_isSharedCheck_762_ = !lean_is_exclusive(v___x_753_);
if (v_isSharedCheck_762_ == 0)
{
v___x_756_ = v___x_753_;
v_isShared_757_ = v_isSharedCheck_762_;
goto v_resetjp_755_;
}
else
{
lean_inc(v_a_754_);
lean_dec(v___x_753_);
v___x_756_ = lean_box(0);
v_isShared_757_ = v_isSharedCheck_762_;
goto v_resetjp_755_;
}
v_resetjp_755_:
{
lean_object* v___x_758_; lean_object* v___x_760_; 
lean_inc(v_ref_752_);
v___x_758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_758_, 0, v_ref_752_);
lean_ctor_set(v___x_758_, 1, v_a_754_);
if (v_isShared_757_ == 0)
{
lean_ctor_set_tag(v___x_756_, 1);
lean_ctor_set(v___x_756_, 0, v___x_758_);
v___x_760_ = v___x_756_;
goto v_reusejp_759_;
}
else
{
lean_object* v_reuseFailAlloc_761_; 
v_reuseFailAlloc_761_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_761_, 0, v___x_758_);
v___x_760_ = v_reuseFailAlloc_761_;
goto v_reusejp_759_;
}
v_reusejp_759_:
{
return v___x_760_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg___boxed(lean_object* v_msg_763_, lean_object* v___y_764_, lean_object* v___y_765_, lean_object* v___y_766_, lean_object* v___y_767_, lean_object* v___y_768_){
_start:
{
lean_object* v_res_769_; 
v_res_769_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v_msg_763_, v___y_764_, v___y_765_, v___y_766_, v___y_767_);
lean_dec(v___y_767_);
lean_dec_ref(v___y_766_);
lean_dec(v___y_765_);
lean_dec_ref(v___y_764_);
return v_res_769_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___closed__1(void){
_start:
{
lean_object* v___x_771_; lean_object* v___x_772_; 
v___x_771_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___closed__0));
v___x_772_ = l_Lean_stringToMessageData(v___x_771_);
return v___x_772_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5(lean_object* v_a_773_, lean_object* v_x_774_, lean_object* v___y_775_, lean_object* v___y_776_, lean_object* v___y_777_, lean_object* v___y_778_){
_start:
{
lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; 
v___x_780_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___closed__1, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___closed__1_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___closed__1);
v___x_781_ = l_Lean_Exception_toMessageData(v_a_773_);
v___x_782_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_782_, 0, v___x_780_);
lean_ctor_set(v___x_782_, 1, v___x_781_);
v___x_783_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_783_, 0, v___x_782_);
return v___x_783_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___boxed(lean_object* v_a_784_, lean_object* v_x_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_){
_start:
{
lean_object* v_res_791_; 
v_res_791_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5(v_a_784_, v_x_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_);
lean_dec(v___y_789_);
lean_dec_ref(v___y_788_);
lean_dec(v___y_787_);
lean_dec_ref(v___y_786_);
lean_dec_ref(v_x_785_);
lean_dec_ref(v_a_784_);
return v_res_791_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__5(lean_object* v_e_792_){
_start:
{
if (lean_ptr_tag(v_e_792_) == 0)
{
uint8_t v___x_793_; 
v___x_793_ = 2;
return v___x_793_;
}
else
{
uint8_t v___x_794_; 
v___x_794_ = 0;
return v___x_794_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__5___boxed(lean_object* v_e_795_){
_start:
{
uint8_t v_res_796_; lean_object* v_r_797_; 
v_res_796_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__5(v_e_795_);
lean_dec_ref(v_e_795_);
v_r_797_ = lean_box(v_res_796_);
return v_r_797_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(lean_object* v_cls_798_, uint8_t v_collapsed_799_, lean_object* v_tag_800_, lean_object* v_opts_801_, uint8_t v_clsEnabled_802_, lean_object* v_oldTraces_803_, lean_object* v_msg_804_, lean_object* v_resStartStop_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_){
_start:
{
lean_object* v_fst_811_; lean_object* v_snd_812_; lean_object* v___y_814_; lean_object* v___y_815_; lean_object* v_data_816_; lean_object* v_fst_827_; lean_object* v_snd_828_; lean_object* v___x_829_; uint8_t v___x_830_; lean_object* v___y_832_; lean_object* v_a_833_; uint8_t v___y_848_; double v___y_880_; 
v_fst_811_ = lean_ctor_get(v_resStartStop_805_, 0);
lean_inc(v_fst_811_);
v_snd_812_ = lean_ctor_get(v_resStartStop_805_, 1);
lean_inc(v_snd_812_);
lean_dec_ref(v_resStartStop_805_);
v_fst_827_ = lean_ctor_get(v_snd_812_, 0);
lean_inc(v_fst_827_);
v_snd_828_ = lean_ctor_get(v_snd_812_, 1);
lean_inc(v_snd_828_);
lean_dec(v_snd_812_);
v___x_829_ = l_Lean_trace_profiler;
v___x_830_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_opts_801_, v___x_829_);
if (v___x_830_ == 0)
{
v___y_848_ = v___x_830_;
goto v___jp_847_;
}
else
{
lean_object* v___x_885_; uint8_t v___x_886_; 
v___x_885_ = l_Lean_trace_profiler_useHeartbeats;
v___x_886_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_opts_801_, v___x_885_);
if (v___x_886_ == 0)
{
lean_object* v___x_887_; lean_object* v___x_888_; double v___x_889_; double v___x_890_; double v___x_891_; 
v___x_887_ = l_Lean_trace_profiler_threshold;
v___x_888_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__6(v_opts_801_, v___x_887_);
v___x_889_ = lean_float_of_nat(v___x_888_);
lean_dec(v___x_888_);
v___x_890_ = lean_float_of_bits(4652007308841189376ULL);
v___x_891_ = lean_float_div(v___x_889_, v___x_890_);
v___y_880_ = v___x_891_;
goto v___jp_879_;
}
else
{
lean_object* v___x_892_; lean_object* v___x_893_; double v___x_894_; 
v___x_892_ = l_Lean_trace_profiler_threshold;
v___x_893_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__6(v_opts_801_, v___x_892_);
v___x_894_ = lean_float_of_nat(v___x_893_);
lean_dec(v___x_893_);
v___y_880_ = v___x_894_;
goto v___jp_879_;
}
}
v___jp_813_:
{
lean_object* v___x_817_; 
lean_inc(v___y_815_);
v___x_817_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__3(v_oldTraces_803_, v_data_816_, v___y_815_, v___y_814_, v___y_806_, v___y_807_, v___y_808_, v___y_809_);
if (lean_ptr_tag(v___x_817_) == 0)
{
lean_object* v___x_818_; 
lean_dec_ref_known(v___x_817_, 1);
v___x_818_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4___redArg(v_fst_811_);
return v___x_818_;
}
else
{
lean_object* v_a_819_; lean_object* v___x_821_; uint8_t v_isShared_822_; uint8_t v_isSharedCheck_826_; 
lean_dec(v_fst_811_);
v_a_819_ = lean_ctor_get(v___x_817_, 0);
v_isSharedCheck_826_ = !lean_is_exclusive(v___x_817_);
if (v_isSharedCheck_826_ == 0)
{
v___x_821_ = v___x_817_;
v_isShared_822_ = v_isSharedCheck_826_;
goto v_resetjp_820_;
}
else
{
lean_inc(v_a_819_);
lean_dec(v___x_817_);
v___x_821_ = lean_box(0);
v_isShared_822_ = v_isSharedCheck_826_;
goto v_resetjp_820_;
}
v_resetjp_820_:
{
lean_object* v___x_824_; 
if (v_isShared_822_ == 0)
{
v___x_824_ = v___x_821_;
goto v_reusejp_823_;
}
else
{
lean_object* v_reuseFailAlloc_825_; 
v_reuseFailAlloc_825_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_825_, 0, v_a_819_);
v___x_824_ = v_reuseFailAlloc_825_;
goto v_reusejp_823_;
}
v_reusejp_823_:
{
return v___x_824_;
}
}
}
}
v___jp_831_:
{
uint8_t v_result_834_; lean_object* v___x_835_; lean_object* v___x_836_; double v___x_837_; lean_object* v_data_838_; 
v_result_834_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__5(v_fst_811_);
v___x_835_ = lean_box(v_result_834_);
v___x_836_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_836_, 0, v___x_835_);
v___x_837_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_800_);
lean_inc_ref(v___x_836_);
lean_inc(v_cls_798_);
v_data_838_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_838_, 0, v_cls_798_);
lean_ctor_set(v_data_838_, 1, v___x_836_);
lean_ctor_set(v_data_838_, 2, v_tag_800_);
lean_ctor_set_float(v_data_838_, sizeof(void*)*3, v___x_837_);
lean_ctor_set_float(v_data_838_, sizeof(void*)*3 + 8, v___x_837_);
lean_ctor_set_uint8(v_data_838_, sizeof(void*)*3 + 16, v_collapsed_799_);
if (v___x_830_ == 0)
{
lean_dec_ref_known(v___x_836_, 1);
lean_dec(v_snd_828_);
lean_dec(v_fst_827_);
lean_dec_ref(v_tag_800_);
lean_dec(v_cls_798_);
v___y_814_ = v_a_833_;
v___y_815_ = v___y_832_;
v_data_816_ = v_data_838_;
goto v___jp_813_;
}
else
{
lean_object* v_data_839_; double v___x_840_; double v___x_841_; 
lean_dec_ref_known(v_data_838_, 3);
v_data_839_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_839_, 0, v_cls_798_);
lean_ctor_set(v_data_839_, 1, v___x_836_);
lean_ctor_set(v_data_839_, 2, v_tag_800_);
v___x_840_ = lean_unbox_float(v_fst_827_);
lean_dec(v_fst_827_);
lean_ctor_set_float(v_data_839_, sizeof(void*)*3, v___x_840_);
v___x_841_ = lean_unbox_float(v_snd_828_);
lean_dec(v_snd_828_);
lean_ctor_set_float(v_data_839_, sizeof(void*)*3 + 8, v___x_841_);
lean_ctor_set_uint8(v_data_839_, sizeof(void*)*3 + 16, v_collapsed_799_);
v___y_814_ = v_a_833_;
v___y_815_ = v___y_832_;
v_data_816_ = v_data_839_;
goto v___jp_813_;
}
}
v___jp_842_:
{
lean_object* v_ref_843_; lean_object* v___x_844_; 
v_ref_843_ = lean_ctor_get(v___y_808_, 2);
lean_inc(v___y_809_);
lean_inc_ref(v___y_808_);
lean_inc(v___y_807_);
lean_inc_ref(v___y_806_);
lean_inc(v_fst_811_);
v___x_844_ = lean_apply_6(v_msg_804_, v_fst_811_, v___y_806_, v___y_807_, v___y_808_, v___y_809_, lean_box(0));
if (lean_ptr_tag(v___x_844_) == 0)
{
lean_object* v_a_845_; 
v_a_845_ = lean_ctor_get(v___x_844_, 0);
lean_inc(v_a_845_);
lean_dec_ref_known(v___x_844_, 1);
v___y_832_ = v_ref_843_;
v_a_833_ = v_a_845_;
goto v___jp_831_;
}
else
{
lean_object* v___x_846_; 
lean_dec_ref_known(v___x_844_, 1);
v___x_846_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___closed__1);
v___y_832_ = v_ref_843_;
v_a_833_ = v___x_846_;
goto v___jp_831_;
}
}
v___jp_847_:
{
if (v_clsEnabled_802_ == 0)
{
if (v___y_848_ == 0)
{
lean_object* v___x_849_; lean_object* v_traceState_850_; lean_object* v_env_851_; lean_object* v_nextMacroScope_852_; lean_object* v_ngen_853_; lean_object* v_auxDeclNGen_854_; lean_object* v_cache_855_; lean_object* v_recordedDeps_856_; lean_object* v_messages_857_; lean_object* v_infoState_858_; lean_object* v_snapshotTasks_859_; lean_object* v___x_861_; uint8_t v_isShared_862_; uint8_t v_isSharedCheck_878_; 
lean_dec(v_snd_828_);
lean_dec(v_fst_827_);
lean_dec_ref(v_msg_804_);
lean_dec_ref(v_tag_800_);
lean_dec(v_cls_798_);
v___x_849_ = lean_st_ref_take(v___y_809_);
v_traceState_850_ = lean_ctor_get(v___x_849_, 4);
v_env_851_ = lean_ctor_get(v___x_849_, 0);
v_nextMacroScope_852_ = lean_ctor_get(v___x_849_, 1);
v_ngen_853_ = lean_ctor_get(v___x_849_, 2);
v_auxDeclNGen_854_ = lean_ctor_get(v___x_849_, 3);
v_cache_855_ = lean_ctor_get(v___x_849_, 5);
v_recordedDeps_856_ = lean_ctor_get(v___x_849_, 6);
v_messages_857_ = lean_ctor_get(v___x_849_, 7);
v_infoState_858_ = lean_ctor_get(v___x_849_, 8);
v_snapshotTasks_859_ = lean_ctor_get(v___x_849_, 9);
v_isSharedCheck_878_ = !lean_is_exclusive(v___x_849_);
if (v_isSharedCheck_878_ == 0)
{
v___x_861_ = v___x_849_;
v_isShared_862_ = v_isSharedCheck_878_;
goto v_resetjp_860_;
}
else
{
lean_inc(v_snapshotTasks_859_);
lean_inc(v_infoState_858_);
lean_inc(v_messages_857_);
lean_inc(v_recordedDeps_856_);
lean_inc(v_cache_855_);
lean_inc(v_traceState_850_);
lean_inc(v_auxDeclNGen_854_);
lean_inc(v_ngen_853_);
lean_inc(v_nextMacroScope_852_);
lean_inc(v_env_851_);
lean_dec(v___x_849_);
v___x_861_ = lean_box(0);
v_isShared_862_ = v_isSharedCheck_878_;
goto v_resetjp_860_;
}
v_resetjp_860_:
{
uint64_t v_tid_863_; lean_object* v_traces_864_; lean_object* v___x_866_; uint8_t v_isShared_867_; uint8_t v_isSharedCheck_877_; 
v_tid_863_ = lean_ctor_get_uint64(v_traceState_850_, sizeof(void*)*1);
v_traces_864_ = lean_ctor_get(v_traceState_850_, 0);
v_isSharedCheck_877_ = !lean_is_exclusive(v_traceState_850_);
if (v_isSharedCheck_877_ == 0)
{
v___x_866_ = v_traceState_850_;
v_isShared_867_ = v_isSharedCheck_877_;
goto v_resetjp_865_;
}
else
{
lean_inc(v_traces_864_);
lean_dec(v_traceState_850_);
v___x_866_ = lean_box(0);
v_isShared_867_ = v_isSharedCheck_877_;
goto v_resetjp_865_;
}
v_resetjp_865_:
{
lean_object* v___x_868_; lean_object* v___x_870_; 
v___x_868_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_803_, v_traces_864_);
lean_dec_ref(v_traces_864_);
if (v_isShared_867_ == 0)
{
lean_ctor_set(v___x_866_, 0, v___x_868_);
v___x_870_ = v___x_866_;
goto v_reusejp_869_;
}
else
{
lean_object* v_reuseFailAlloc_876_; 
v_reuseFailAlloc_876_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_876_, 0, v___x_868_);
lean_ctor_set_uint64(v_reuseFailAlloc_876_, sizeof(void*)*1, v_tid_863_);
v___x_870_ = v_reuseFailAlloc_876_;
goto v_reusejp_869_;
}
v_reusejp_869_:
{
lean_object* v___x_872_; 
if (v_isShared_862_ == 0)
{
lean_ctor_set(v___x_861_, 4, v___x_870_);
v___x_872_ = v___x_861_;
goto v_reusejp_871_;
}
else
{
lean_object* v_reuseFailAlloc_875_; 
v_reuseFailAlloc_875_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_875_, 0, v_env_851_);
lean_ctor_set(v_reuseFailAlloc_875_, 1, v_nextMacroScope_852_);
lean_ctor_set(v_reuseFailAlloc_875_, 2, v_ngen_853_);
lean_ctor_set(v_reuseFailAlloc_875_, 3, v_auxDeclNGen_854_);
lean_ctor_set(v_reuseFailAlloc_875_, 4, v___x_870_);
lean_ctor_set(v_reuseFailAlloc_875_, 5, v_cache_855_);
lean_ctor_set(v_reuseFailAlloc_875_, 6, v_recordedDeps_856_);
lean_ctor_set(v_reuseFailAlloc_875_, 7, v_messages_857_);
lean_ctor_set(v_reuseFailAlloc_875_, 8, v_infoState_858_);
lean_ctor_set(v_reuseFailAlloc_875_, 9, v_snapshotTasks_859_);
v___x_872_ = v_reuseFailAlloc_875_;
goto v_reusejp_871_;
}
v_reusejp_871_:
{
lean_object* v___x_873_; lean_object* v___x_874_; 
v___x_873_ = lean_st_ref_put(v___y_809_, v___x_872_);
v___x_874_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4___redArg(v_fst_811_);
return v___x_874_;
}
}
}
}
}
else
{
goto v___jp_842_;
}
}
else
{
goto v___jp_842_;
}
}
v___jp_879_:
{
double v___x_881_; double v___x_882_; double v___x_883_; uint8_t v___x_884_; 
v___x_881_ = lean_unbox_float(v_snd_828_);
v___x_882_ = lean_unbox_float(v_fst_827_);
v___x_883_ = lean_float_sub(v___x_881_, v___x_882_);
v___x_884_ = lean_float_decLt(v___y_880_, v___x_883_);
v___y_848_ = v___x_884_;
goto v___jp_847_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3___boxed(lean_object* v_cls_895_, lean_object* v_collapsed_896_, lean_object* v_tag_897_, lean_object* v_opts_898_, lean_object* v_clsEnabled_899_, lean_object* v_oldTraces_900_, lean_object* v_msg_901_, lean_object* v_resStartStop_902_, lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_, lean_object* v___y_906_, lean_object* v___y_907_){
_start:
{
uint8_t v_collapsed_boxed_908_; uint8_t v_clsEnabled_boxed_909_; lean_object* v_res_910_; 
v_collapsed_boxed_908_ = lean_unbox(v_collapsed_896_);
v_clsEnabled_boxed_909_ = lean_unbox(v_clsEnabled_899_);
v_res_910_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_cls_895_, v_collapsed_boxed_908_, v_tag_897_, v_opts_898_, v_clsEnabled_boxed_909_, v_oldTraces_900_, v_msg_901_, v_resStartStop_902_, v___y_903_, v___y_904_, v___y_905_, v___y_906_);
lean_dec(v___y_906_);
lean_dec_ref(v___y_905_);
lean_dec(v___y_904_);
lean_dec_ref(v___y_903_);
lean_dec_ref(v_opts_898_);
return v_res_910_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___closed__1(void){
_start:
{
lean_object* v___x_912_; lean_object* v___x_913_; 
v___x_912_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___closed__0));
v___x_913_ = l_Lean_stringToMessageData(v___x_912_);
return v___x_913_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7(lean_object* v_head_914_, lean_object* v_x_915_, lean_object* v___y_916_, lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_){
_start:
{
lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; 
v___x_921_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___closed__1, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___closed__1_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___closed__1);
v___x_922_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_922_, 0, v_head_914_);
v___x_923_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_923_, 0, v___x_921_);
lean_ctor_set(v___x_923_, 1, v___x_922_);
v___x_924_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_924_, 0, v___x_923_);
return v___x_924_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___boxed(lean_object* v_head_925_, lean_object* v_x_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_, lean_object* v___y_931_){
_start:
{
lean_object* v_res_932_; 
v_res_932_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7(v_head_925_, v_x_926_, v___y_927_, v___y_928_, v___y_929_, v___y_930_);
lean_dec(v___y_930_);
lean_dec_ref(v___y_929_);
lean_dec(v___y_928_);
lean_dec_ref(v___y_927_);
lean_dec_ref(v_x_926_);
return v_res_932_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__1(void){
_start:
{
lean_object* v___x_934_; lean_object* v___x_935_; 
v___x_934_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__0));
v___x_935_ = l_Lean_stringToMessageData(v___x_934_);
return v___x_935_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__8___boxed(lean_object* v_tail_944_, lean_object* v_cfg_945_, lean_object* v_trace_946_, lean_object* v_next_947_, lean_object* v_goals_948_, lean_object* v_n_949_, lean_object* v_acc_950_, lean_object* v_r_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_){
_start:
{
lean_object* v_res_957_; 
v_res_957_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__8(v_tail_944_, v_cfg_945_, v_trace_946_, v_next_947_, v_goals_948_, v_n_949_, v_acc_950_, v_r_951_, v___y_952_, v___y_953_, v___y_954_, v___y_955_);
lean_dec(v___y_955_);
lean_dec_ref(v___y_954_);
lean_dec(v___y_953_);
lean_dec_ref(v___y_952_);
return v_res_957_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(lean_object* v_cfg_958_, lean_object* v_trace_959_, lean_object* v_next_960_, lean_object* v_goals_961_, lean_object* v_n_962_, lean_object* v_curr_963_, lean_object* v_acc_964_, lean_object* v_a_965_, lean_object* v_a_966_, lean_object* v_a_967_, lean_object* v_a_968_){
_start:
{
lean_object* v___y_971_; uint8_t v___y_972_; lean_object* v___y_973_; lean_object* v___y_974_; lean_object* v___y_975_; lean_object* v___y_976_; uint8_t v___y_977_; lean_object* v_a_978_; lean_object* v___y_988_; uint8_t v___y_989_; lean_object* v___y_990_; lean_object* v___y_991_; lean_object* v___y_992_; lean_object* v___y_993_; uint8_t v___y_994_; lean_object* v_a_995_; uint8_t v___y_1008_; lean_object* v___y_1009_; lean_object* v___y_1010_; lean_object* v___y_1011_; lean_object* v___y_1012_; uint8_t v___y_1013_; lean_object* v___y_1014_; uint8_t v___y_1056_; uint8_t v___y_1057_; lean_object* v___y_1058_; lean_object* v___y_1059_; lean_object* v___y_1060_; lean_object* v___y_1061_; lean_object* v___y_1062_; lean_object* v_a_1063_; uint8_t v___y_1073_; uint8_t v___y_1074_; lean_object* v___y_1075_; lean_object* v___y_1076_; lean_object* v___y_1077_; lean_object* v___y_1078_; lean_object* v___y_1079_; lean_object* v_a_1080_; uint8_t v___y_1083_; uint8_t v___y_1084_; lean_object* v___y_1085_; lean_object* v___y_1086_; lean_object* v___y_1087_; lean_object* v___y_1088_; lean_object* v___y_1089_; lean_object* v_a_1090_; uint8_t v___y_1093_; uint8_t v___y_1094_; lean_object* v___y_1095_; lean_object* v___y_1096_; lean_object* v___y_1097_; lean_object* v___y_1098_; lean_object* v___y_1099_; lean_object* v___y_1100_; uint8_t v___y_1104_; lean_object* v___y_1105_; uint8_t v___y_1106_; lean_object* v___y_1107_; lean_object* v___y_1108_; lean_object* v___y_1109_; lean_object* v___y_1110_; lean_object* v_a_1111_; uint8_t v___y_1124_; lean_object* v___y_1125_; uint8_t v___y_1126_; lean_object* v___y_1127_; lean_object* v___y_1128_; lean_object* v___y_1129_; lean_object* v___y_1130_; lean_object* v_a_1131_; uint8_t v___y_1134_; lean_object* v___y_1135_; uint8_t v___y_1136_; lean_object* v___y_1137_; lean_object* v___y_1138_; lean_object* v___y_1139_; lean_object* v___y_1140_; lean_object* v_a_1141_; uint8_t v___y_1144_; lean_object* v___y_1145_; uint8_t v___y_1146_; lean_object* v___y_1147_; lean_object* v___y_1148_; lean_object* v___y_1149_; lean_object* v___y_1150_; lean_object* v___y_1151_; lean_object* v_zero_1154_; uint8_t v_isZero_1155_; 
v_zero_1154_ = lean_unsigned_to_nat(0u);
v_isZero_1155_ = lean_nat_dec_eq(v_n_962_, v_zero_1154_);
if (v_isZero_1155_ == 1)
{
lean_object* v___x_1156_; lean_object* v___x_1157_; 
lean_dec(v_acc_964_);
lean_dec(v_curr_963_);
lean_dec(v_n_962_);
lean_dec(v_goals_961_);
lean_dec_ref(v_next_960_);
lean_dec(v_trace_959_);
lean_dec_ref(v_cfg_958_);
v___x_1156_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__1, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__1_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__1);
v___x_1157_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v___x_1156_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
return v___x_1157_;
}
else
{
lean_object* v_proc_1158_; lean_object* v_suspend_1159_; lean_object* v_discharge_1160_; lean_object* v___f_1161_; lean_object* v___y_1163_; uint8_t v___y_1164_; lean_object* v___y_1165_; lean_object* v___y_1166_; uint8_t v___y_1167_; lean_object* v___f_1203_; lean_object* v___y_1205_; uint8_t v___y_1206_; uint8_t v___y_1207_; lean_object* v___y_1208_; lean_object* v___y_1209_; lean_object* v___y_1210_; lean_object* v_a_1211_; lean_object* v___y_1224_; uint8_t v___y_1225_; uint8_t v___y_1226_; lean_object* v___y_1227_; lean_object* v___y_1228_; lean_object* v___y_1229_; lean_object* v_a_1230_; uint8_t v___y_1240_; uint8_t v___y_1241_; uint8_t v___y_1242_; lean_object* v___y_1243_; lean_object* v___y_1244_; lean_object* v___y_1245_; lean_object* v___y_1246_; lean_object* v___y_1247_; lean_object* v___y_1248_; lean_object* v___y_1249_; lean_object* v_a_1250_; uint8_t v___y_1260_; lean_object* v___y_1261_; uint8_t v___y_1262_; lean_object* v___y_1263_; lean_object* v___y_1264_; lean_object* v___y_1265_; uint8_t v___y_1266_; lean_object* v___y_1267_; lean_object* v___y_1268_; lean_object* v___y_1269_; lean_object* v_a_1270_; lean_object* v___f_1282_; uint8_t v___y_1284_; lean_object* v___y_1285_; uint8_t v___y_1286_; lean_object* v___y_1287_; lean_object* v___y_1288_; lean_object* v___y_1289_; lean_object* v___y_1290_; lean_object* v___y_1291_; uint8_t v___y_1292_; lean_object* v___y_1293_; lean_object* v_a_1294_; uint8_t v___y_1307_; lean_object* v___y_1308_; lean_object* v___y_1309_; uint8_t v___y_1310_; lean_object* v___y_1311_; lean_object* v___y_1312_; lean_object* v___y_1313_; uint8_t v___y_1314_; lean_object* v___y_1315_; lean_object* v___y_1316_; lean_object* v___y_1317_; lean_object* v___f_1338_; uint8_t v___y_1340_; lean_object* v___y_1341_; uint8_t v___y_1342_; lean_object* v___y_1343_; lean_object* v___y_1344_; lean_object* v___y_1345_; uint8_t v___y_1346_; lean_object* v___y_1347_; lean_object* v___y_1348_; lean_object* v___y_1349_; lean_object* v_a_1350_; lean_object* v___y_1363_; uint8_t v___y_1364_; lean_object* v___y_1365_; uint8_t v___y_1366_; lean_object* v___y_1367_; lean_object* v___y_1368_; uint8_t v___y_1369_; lean_object* v___y_1370_; lean_object* v___y_1371_; lean_object* v___y_1372_; lean_object* v___y_1373_; lean_object* v___y_1395_; uint8_t v___y_1396_; uint8_t v___y_1397_; lean_object* v___y_1398_; uint8_t v___y_1399_; lean_object* v___y_1400_; lean_object* v___y_1401_; lean_object* v___y_1402_; lean_object* v___y_1403_; lean_object* v___y_1404_; lean_object* v_a_1405_; uint8_t v___y_1415_; lean_object* v___y_1416_; uint8_t v___y_1417_; lean_object* v___y_1418_; uint8_t v___y_1419_; lean_object* v___y_1420_; lean_object* v___y_1421_; lean_object* v___y_1422_; lean_object* v___y_1423_; lean_object* v___y_1424_; lean_object* v___y_1425_; uint8_t v___y_1447_; uint8_t v___y_1448_; lean_object* v___y_1449_; lean_object* v___y_1450_; lean_object* v___y_1451_; lean_object* v___y_1452_; lean_object* v___y_1453_; uint8_t v___y_1454_; lean_object* v___y_1455_; lean_object* v___y_1456_; lean_object* v_a_1457_; uint8_t v___y_1467_; uint8_t v___y_1468_; lean_object* v___y_1469_; lean_object* v___y_1470_; lean_object* v___y_1471_; lean_object* v___y_1472_; lean_object* v___y_1473_; lean_object* v___y_1474_; lean_object* v___y_1475_; uint8_t v___y_1476_; lean_object* v___y_1477_; uint8_t v___y_1499_; lean_object* v___y_1500_; lean_object* v___y_1501_; lean_object* v___y_1502_; uint8_t v___y_1503_; lean_object* v___y_1504_; lean_object* v_a_1505_; uint8_t v___y_1515_; lean_object* v___y_1516_; lean_object* v___y_1517_; uint8_t v___y_1518_; lean_object* v___y_1519_; lean_object* v___y_1520_; lean_object* v_a_1521_; uint8_t v___y_1534_; lean_object* v___y_1535_; lean_object* v___y_1536_; lean_object* v___y_1537_; uint8_t v___y_1538_; lean_object* v___y_1539_; lean_object* v_a_1540_; uint8_t v___y_1553_; lean_object* v___y_1554_; lean_object* v___y_1555_; uint8_t v___y_1556_; lean_object* v___y_1557_; lean_object* v___y_1558_; lean_object* v_a_1559_; lean_object* v_one_1568_; lean_object* v_n_1569_; uint8_t v___y_1571_; uint8_t v___y_1572_; lean_object* v___y_1573_; uint8_t v___y_1574_; lean_object* v___y_1575_; lean_object* v___y_1576_; lean_object* v___y_1577_; lean_object* v___y_1578_; lean_object* v___y_1579_; uint8_t v___y_1601_; lean_object* v___y_1602_; uint8_t v___y_1603_; lean_object* v___y_1604_; lean_object* v___y_1605_; uint8_t v___y_1606_; lean_object* v___y_1607_; lean_object* v___y_1608_; lean_object* v___y_1609_; uint8_t v___y_1631_; lean_object* v___y_1632_; uint8_t v___y_1633_; lean_object* v___y_1634_; lean_object* v___y_1635_; lean_object* v___y_1636_; lean_object* v___y_1637_; lean_object* v___y_1638_; lean_object* v___y_1639_; lean_object* v___y_1640_; lean_object* v___y_1641_; lean_object* v___y_1642_; lean_object* v_a_1722_; lean_object* v___y_1971_; lean_object* v___x_1981_; 
v_proc_1158_ = lean_ctor_get(v_cfg_958_, 1);
v_suspend_1159_ = lean_ctor_get(v_cfg_958_, 2);
v_discharge_1160_ = lean_ctor_get(v_cfg_958_, 3);
v___f_1161_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__2));
v___f_1203_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__3));
v___f_1282_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__4));
v___f_1338_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__5));
v_one_1568_ = lean_unsigned_to_nat(1u);
v_n_1569_ = lean_nat_sub(v_n_962_, v_one_1568_);
lean_dec(v_n_962_);
lean_inc_ref(v_proc_1158_);
lean_inc(v_a_968_);
lean_inc_ref(v_a_967_);
lean_inc(v_a_966_);
lean_inc_ref(v_a_965_);
lean_inc(v_curr_963_);
lean_inc(v_goals_961_);
v___x_1981_ = lean_apply_7(v_proc_1158_, v_goals_961_, v_curr_963_, v_a_965_, v_a_966_, v_a_967_, v_a_968_, lean_box(0));
if (lean_ptr_tag(v___x_1981_) == 0)
{
lean_object* v_a_1982_; 
v_a_1982_ = lean_ctor_get(v___x_1981_, 0);
lean_inc(v_a_1982_);
lean_dec_ref_known(v___x_1981_, 1);
v_a_1722_ = v_a_1982_;
goto v___jp_1721_;
}
else
{
lean_object* v_a_1983_; lean_object* v___x_1985_; uint8_t v_isShared_1986_; uint8_t v_isSharedCheck_2048_; 
v_a_1983_ = lean_ctor_get(v___x_1981_, 0);
v_isSharedCheck_2048_ = !lean_is_exclusive(v___x_1981_);
if (v_isSharedCheck_2048_ == 0)
{
v___x_1985_ = v___x_1981_;
v_isShared_1986_ = v_isSharedCheck_2048_;
goto v_resetjp_1984_;
}
else
{
lean_inc(v_a_1983_);
lean_dec(v___x_1981_);
v___x_1985_ = lean_box(0);
v_isShared_1986_ = v_isSharedCheck_2048_;
goto v_resetjp_1984_;
}
v_resetjp_1984_:
{
uint8_t v___x_1987_; 
v___x_1987_ = l_Lean_Exception_isInterrupt(v_a_1983_);
if (v___x_1987_ == 0)
{
uint8_t v___x_1988_; 
lean_inc(v_a_1983_);
v___x_1988_ = l_Lean_Exception_isRuntime(v_a_1983_);
if (v___x_1988_ == 0)
{
lean_object* v_toCold_1989_; lean_object* v_options_1990_; uint8_t v_hasTrace_1991_; 
v_toCold_1989_ = lean_ctor_get(v_a_967_, 0);
v_options_1990_ = lean_ctor_get(v_toCold_1989_, 2);
v_hasTrace_1991_ = lean_ctor_get_uint8(v_options_1990_, sizeof(void*)*1);
if (v_hasTrace_1991_ == 0)
{
lean_object* v___x_1993_; 
lean_dec(v_n_1569_);
lean_dec(v_acc_964_);
lean_dec(v_curr_963_);
lean_dec(v_goals_961_);
lean_dec_ref(v_next_960_);
lean_dec(v_trace_959_);
lean_dec_ref(v_cfg_958_);
if (v_isShared_1986_ == 0)
{
v___x_1993_ = v___x_1985_;
goto v_reusejp_1992_;
}
else
{
lean_object* v_reuseFailAlloc_1994_; 
v_reuseFailAlloc_1994_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1994_, 0, v_a_1983_);
v___x_1993_ = v_reuseFailAlloc_1994_;
goto v_reusejp_1992_;
}
v_reusejp_1992_:
{
return v___x_1993_;
}
}
else
{
lean_object* v_inheritedTraceOptions_1995_; lean_object* v___f_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; uint8_t v___x_2000_; 
v_inheritedTraceOptions_1995_ = lean_ctor_get(v_toCold_1989_, 11);
lean_inc(v_a_1983_);
v___f_1996_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___boxed), 7, 1);
lean_closure_set(v___f_1996_, 0, v_a_1983_);
v___x_1997_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__8));
v___x_1998_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_959_);
v___x_1999_ = l_Lean_Name_append(v___x_1998_, v_trace_959_);
v___x_2000_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1995_, v_options_1990_, v___x_1999_);
lean_dec(v___x_1999_);
if (v___x_2000_ == 0)
{
lean_object* v___x_2037_; uint8_t v___x_2038_; 
v___x_2037_ = l_Lean_trace_profiler;
v___x_2038_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_1990_, v___x_2037_);
if (v___x_2038_ == 0)
{
lean_object* v___x_2040_; 
lean_dec_ref(v___f_1996_);
lean_dec(v_n_1569_);
lean_dec(v_acc_964_);
lean_dec(v_curr_963_);
lean_dec(v_goals_961_);
lean_dec_ref(v_next_960_);
lean_dec(v_trace_959_);
lean_dec_ref(v_cfg_958_);
if (v_isShared_1986_ == 0)
{
v___x_2040_ = v___x_1985_;
goto v_reusejp_2039_;
}
else
{
lean_object* v_reuseFailAlloc_2041_; 
v_reuseFailAlloc_2041_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2041_, 0, v_a_1983_);
v___x_2040_ = v_reuseFailAlloc_2041_;
goto v_reusejp_2039_;
}
v_reusejp_2039_:
{
return v___x_2040_;
}
}
else
{
lean_del_object(v___x_1985_);
goto v___jp_2001_;
}
}
else
{
lean_del_object(v___x_1985_);
goto v___jp_2001_;
}
v___jp_2001_:
{
lean_object* v___x_2002_; lean_object* v_a_2003_; lean_object* v___x_2005_; uint8_t v_isShared_2006_; uint8_t v_isSharedCheck_2036_; 
v___x_2002_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_968_);
v_a_2003_ = lean_ctor_get(v___x_2002_, 0);
v_isSharedCheck_2036_ = !lean_is_exclusive(v___x_2002_);
if (v_isSharedCheck_2036_ == 0)
{
v___x_2005_ = v___x_2002_;
v_isShared_2006_ = v_isSharedCheck_2036_;
goto v_resetjp_2004_;
}
else
{
lean_inc(v_a_2003_);
lean_dec(v___x_2002_);
v___x_2005_ = lean_box(0);
v_isShared_2006_ = v_isSharedCheck_2036_;
goto v_resetjp_2004_;
}
v_resetjp_2004_:
{
lean_object* v___x_2007_; uint8_t v___x_2008_; 
v___x_2007_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2008_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_1990_, v___x_2007_);
if (v___x_2008_ == 0)
{
lean_object* v___x_2009_; lean_object* v___x_2011_; 
v___x_2009_ = lean_io_mono_nanos_now();
if (v_isShared_2006_ == 0)
{
lean_ctor_set(v___x_2005_, 0, v_a_1983_);
v___x_2011_ = v___x_2005_;
goto v_reusejp_2010_;
}
else
{
lean_object* v_reuseFailAlloc_2023_; 
v_reuseFailAlloc_2023_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2023_, 0, v_a_1983_);
v___x_2011_ = v_reuseFailAlloc_2023_;
goto v_reusejp_2010_;
}
v_reusejp_2010_:
{
lean_object* v___x_2012_; double v___x_2013_; double v___x_2014_; double v___x_2015_; double v___x_2016_; double v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; 
v___x_2012_ = lean_io_mono_nanos_now();
v___x_2013_ = lean_float_of_nat(v___x_2009_);
lean_dec(v___x_2009_);
v___x_2014_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2015_ = lean_float_div(v___x_2013_, v___x_2014_);
v___x_2016_ = lean_float_of_nat(v___x_2012_);
lean_dec(v___x_2012_);
v___x_2017_ = lean_float_div(v___x_2016_, v___x_2014_);
v___x_2018_ = lean_box_float(v___x_2015_);
v___x_2019_ = lean_box_float(v___x_2017_);
v___x_2020_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2020_, 0, v___x_2018_);
lean_ctor_set(v___x_2020_, 1, v___x_2019_);
v___x_2021_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2021_, 0, v___x_2011_);
lean_ctor_set(v___x_2021_, 1, v___x_2020_);
lean_inc(v_trace_959_);
v___x_2022_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7(v_trace_959_, v_hasTrace_1991_, v___x_1997_, v_options_1990_, v___x_2000_, v_a_2003_, v___f_1996_, v___x_2021_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
v___y_1971_ = v___x_2022_;
goto v___jp_1970_;
}
}
else
{
lean_object* v___x_2024_; lean_object* v___x_2026_; 
v___x_2024_ = lean_io_get_num_heartbeats();
if (v_isShared_2006_ == 0)
{
lean_ctor_set(v___x_2005_, 0, v_a_1983_);
v___x_2026_ = v___x_2005_;
goto v_reusejp_2025_;
}
else
{
lean_object* v_reuseFailAlloc_2035_; 
v_reuseFailAlloc_2035_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2035_, 0, v_a_1983_);
v___x_2026_ = v_reuseFailAlloc_2035_;
goto v_reusejp_2025_;
}
v_reusejp_2025_:
{
lean_object* v___x_2027_; double v___x_2028_; double v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; 
v___x_2027_ = lean_io_get_num_heartbeats();
v___x_2028_ = lean_float_of_nat(v___x_2024_);
lean_dec(v___x_2024_);
v___x_2029_ = lean_float_of_nat(v___x_2027_);
lean_dec(v___x_2027_);
v___x_2030_ = lean_box_float(v___x_2028_);
v___x_2031_ = lean_box_float(v___x_2029_);
v___x_2032_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2032_, 0, v___x_2030_);
lean_ctor_set(v___x_2032_, 1, v___x_2031_);
v___x_2033_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2033_, 0, v___x_2026_);
lean_ctor_set(v___x_2033_, 1, v___x_2032_);
lean_inc(v_trace_959_);
v___x_2034_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7(v_trace_959_, v_hasTrace_1991_, v___x_1997_, v_options_1990_, v___x_2000_, v_a_2003_, v___f_1996_, v___x_2033_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
v___y_1971_ = v___x_2034_;
goto v___jp_1970_;
}
}
}
}
}
}
else
{
lean_object* v___x_2043_; 
lean_dec(v_n_1569_);
lean_dec(v_acc_964_);
lean_dec(v_curr_963_);
lean_dec(v_goals_961_);
lean_dec_ref(v_next_960_);
lean_dec(v_trace_959_);
lean_dec_ref(v_cfg_958_);
if (v_isShared_1986_ == 0)
{
v___x_2043_ = v___x_1985_;
goto v_reusejp_2042_;
}
else
{
lean_object* v_reuseFailAlloc_2044_; 
v_reuseFailAlloc_2044_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2044_, 0, v_a_1983_);
v___x_2043_ = v_reuseFailAlloc_2044_;
goto v_reusejp_2042_;
}
v_reusejp_2042_:
{
return v___x_2043_;
}
}
}
else
{
lean_object* v___x_2046_; 
lean_dec(v_n_1569_);
lean_dec(v_acc_964_);
lean_dec(v_curr_963_);
lean_dec(v_goals_961_);
lean_dec_ref(v_next_960_);
lean_dec(v_trace_959_);
lean_dec_ref(v_cfg_958_);
if (v_isShared_1986_ == 0)
{
v___x_2046_ = v___x_1985_;
goto v_reusejp_2045_;
}
else
{
lean_object* v_reuseFailAlloc_2047_; 
v_reuseFailAlloc_2047_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2047_, 0, v_a_1983_);
v___x_2046_ = v_reuseFailAlloc_2047_;
goto v_reusejp_2045_;
}
v_reusejp_2045_:
{
return v___x_2046_;
}
}
}
}
v___jp_1162_:
{
lean_object* v___x_1168_; lean_object* v_a_1169_; lean_object* v___x_1171_; uint8_t v_isShared_1172_; uint8_t v_isSharedCheck_1202_; 
v___x_1168_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_968_);
v_a_1169_ = lean_ctor_get(v___x_1168_, 0);
v_isSharedCheck_1202_ = !lean_is_exclusive(v___x_1168_);
if (v_isSharedCheck_1202_ == 0)
{
v___x_1171_ = v___x_1168_;
v_isShared_1172_ = v_isSharedCheck_1202_;
goto v_resetjp_1170_;
}
else
{
lean_inc(v_a_1169_);
lean_dec(v___x_1168_);
v___x_1171_ = lean_box(0);
v_isShared_1172_ = v_isSharedCheck_1202_;
goto v_resetjp_1170_;
}
v_resetjp_1170_:
{
lean_object* v___x_1173_; uint8_t v___x_1174_; 
v___x_1173_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1174_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v___y_1163_, v___x_1173_);
if (v___x_1174_ == 0)
{
lean_object* v___x_1175_; lean_object* v___x_1177_; 
v___x_1175_ = lean_io_mono_nanos_now();
if (v_isShared_1172_ == 0)
{
lean_ctor_set_tag(v___x_1171_, 1);
lean_ctor_set(v___x_1171_, 0, v___y_1166_);
v___x_1177_ = v___x_1171_;
goto v_reusejp_1176_;
}
else
{
lean_object* v_reuseFailAlloc_1189_; 
v_reuseFailAlloc_1189_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1189_, 0, v___y_1166_);
v___x_1177_ = v_reuseFailAlloc_1189_;
goto v_reusejp_1176_;
}
v_reusejp_1176_:
{
lean_object* v___x_1178_; double v___x_1179_; double v___x_1180_; double v___x_1181_; double v___x_1182_; double v___x_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; 
v___x_1178_ = lean_io_mono_nanos_now();
v___x_1179_ = lean_float_of_nat(v___x_1175_);
lean_dec(v___x_1175_);
v___x_1180_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1181_ = lean_float_div(v___x_1179_, v___x_1180_);
v___x_1182_ = lean_float_of_nat(v___x_1178_);
lean_dec(v___x_1178_);
v___x_1183_ = lean_float_div(v___x_1182_, v___x_1180_);
v___x_1184_ = lean_box_float(v___x_1181_);
v___x_1185_ = lean_box_float(v___x_1183_);
v___x_1186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1186_, 0, v___x_1184_);
lean_ctor_set(v___x_1186_, 1, v___x_1185_);
v___x_1187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1187_, 0, v___x_1177_);
lean_ctor_set(v___x_1187_, 1, v___x_1186_);
lean_inc_ref(v___y_1165_);
v___x_1188_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_959_, v___y_1167_, v___y_1165_, v___y_1163_, v___y_1164_, v_a_1169_, v___f_1161_, v___x_1187_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
return v___x_1188_;
}
}
else
{
lean_object* v___x_1190_; lean_object* v___x_1192_; 
v___x_1190_ = lean_io_get_num_heartbeats();
if (v_isShared_1172_ == 0)
{
lean_ctor_set_tag(v___x_1171_, 1);
lean_ctor_set(v___x_1171_, 0, v___y_1166_);
v___x_1192_ = v___x_1171_;
goto v_reusejp_1191_;
}
else
{
lean_object* v_reuseFailAlloc_1201_; 
v_reuseFailAlloc_1201_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1201_, 0, v___y_1166_);
v___x_1192_ = v_reuseFailAlloc_1201_;
goto v_reusejp_1191_;
}
v_reusejp_1191_:
{
lean_object* v___x_1193_; double v___x_1194_; double v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; 
v___x_1193_ = lean_io_get_num_heartbeats();
v___x_1194_ = lean_float_of_nat(v___x_1190_);
lean_dec(v___x_1190_);
v___x_1195_ = lean_float_of_nat(v___x_1193_);
lean_dec(v___x_1193_);
v___x_1196_ = lean_box_float(v___x_1194_);
v___x_1197_ = lean_box_float(v___x_1195_);
v___x_1198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1198_, 0, v___x_1196_);
lean_ctor_set(v___x_1198_, 1, v___x_1197_);
v___x_1199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1199_, 0, v___x_1192_);
lean_ctor_set(v___x_1199_, 1, v___x_1198_);
lean_inc_ref(v___y_1165_);
v___x_1200_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_959_, v___y_1167_, v___y_1165_, v___y_1163_, v___y_1164_, v_a_1169_, v___f_1161_, v___x_1199_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
return v___x_1200_;
}
}
}
}
v___jp_1204_:
{
lean_object* v___x_1212_; double v___x_1213_; double v___x_1214_; double v___x_1215_; double v___x_1216_; double v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; lean_object* v___x_1222_; 
v___x_1212_ = lean_io_mono_nanos_now();
v___x_1213_ = lean_float_of_nat(v___y_1209_);
lean_dec(v___y_1209_);
v___x_1214_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1215_ = lean_float_div(v___x_1213_, v___x_1214_);
v___x_1216_ = lean_float_of_nat(v___x_1212_);
lean_dec(v___x_1212_);
v___x_1217_ = lean_float_div(v___x_1216_, v___x_1214_);
v___x_1218_ = lean_box_float(v___x_1215_);
v___x_1219_ = lean_box_float(v___x_1217_);
v___x_1220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1220_, 0, v___x_1218_);
lean_ctor_set(v___x_1220_, 1, v___x_1219_);
v___x_1221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1221_, 0, v_a_1211_);
lean_ctor_set(v___x_1221_, 1, v___x_1220_);
lean_inc_ref(v___y_1208_);
v___x_1222_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_959_, v___y_1206_, v___y_1208_, v___y_1210_, v___y_1207_, v___y_1205_, v___f_1203_, v___x_1221_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
return v___x_1222_;
}
v___jp_1223_:
{
lean_object* v___x_1231_; double v___x_1232_; double v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; 
v___x_1231_ = lean_io_get_num_heartbeats();
v___x_1232_ = lean_float_of_nat(v___y_1228_);
lean_dec(v___y_1228_);
v___x_1233_ = lean_float_of_nat(v___x_1231_);
lean_dec(v___x_1231_);
v___x_1234_ = lean_box_float(v___x_1232_);
v___x_1235_ = lean_box_float(v___x_1233_);
v___x_1236_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1236_, 0, v___x_1234_);
lean_ctor_set(v___x_1236_, 1, v___x_1235_);
v___x_1237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1237_, 0, v_a_1230_);
lean_ctor_set(v___x_1237_, 1, v___x_1236_);
lean_inc_ref(v___y_1227_);
v___x_1238_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_959_, v___y_1225_, v___y_1227_, v___y_1229_, v___y_1226_, v___y_1224_, v___f_1203_, v___x_1237_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
return v___x_1238_;
}
v___jp_1239_:
{
lean_object* v___x_1251_; double v___x_1252_; double v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; 
v___x_1251_ = lean_io_get_num_heartbeats();
v___x_1252_ = lean_float_of_nat(v___y_1247_);
lean_dec(v___y_1247_);
v___x_1253_ = lean_float_of_nat(v___x_1251_);
lean_dec(v___x_1251_);
v___x_1254_ = lean_box_float(v___x_1252_);
v___x_1255_ = lean_box_float(v___x_1253_);
v___x_1256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1256_, 0, v___x_1254_);
lean_ctor_set(v___x_1256_, 1, v___x_1255_);
v___x_1257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1257_, 0, v_a_1250_);
lean_ctor_set(v___x_1257_, 1, v___x_1256_);
lean_inc_ref(v___y_1244_);
lean_inc(v_trace_959_);
v___x_1258_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_959_, v___y_1241_, v___y_1244_, v___y_1248_, v___y_1240_, v___y_1243_, v___f_1203_, v___x_1257_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
v___y_1093_ = v___y_1241_;
v___y_1094_ = v___y_1242_;
v___y_1095_ = v___y_1244_;
v___y_1096_ = v___y_1245_;
v___y_1097_ = v___y_1246_;
v___y_1098_ = v___y_1248_;
v___y_1099_ = v___y_1249_;
v___y_1100_ = v___x_1258_;
goto v___jp_1092_;
}
v___jp_1259_:
{
lean_object* v___x_1271_; double v___x_1272_; double v___x_1273_; double v___x_1274_; double v___x_1275_; double v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; 
v___x_1271_ = lean_io_mono_nanos_now();
v___x_1272_ = lean_float_of_nat(v___y_1267_);
lean_dec(v___y_1267_);
v___x_1273_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1274_ = lean_float_div(v___x_1272_, v___x_1273_);
v___x_1275_ = lean_float_of_nat(v___x_1271_);
lean_dec(v___x_1271_);
v___x_1276_ = lean_float_div(v___x_1275_, v___x_1273_);
v___x_1277_ = lean_box_float(v___x_1274_);
v___x_1278_ = lean_box_float(v___x_1276_);
v___x_1279_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1279_, 0, v___x_1277_);
lean_ctor_set(v___x_1279_, 1, v___x_1278_);
v___x_1280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1280_, 0, v_a_1270_);
lean_ctor_set(v___x_1280_, 1, v___x_1279_);
lean_inc_ref(v___y_1263_);
lean_inc(v_trace_959_);
v___x_1281_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_959_, v___y_1260_, v___y_1263_, v___y_1269_, v___y_1266_, v___y_1264_, v___f_1203_, v___x_1280_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
v___y_1144_ = v___y_1260_;
v___y_1145_ = v___y_1261_;
v___y_1146_ = v___y_1262_;
v___y_1147_ = v___y_1263_;
v___y_1148_ = v___y_1265_;
v___y_1149_ = v___y_1268_;
v___y_1150_ = v___y_1269_;
v___y_1151_ = v___x_1281_;
goto v___jp_1143_;
}
v___jp_1283_:
{
lean_object* v___x_1295_; double v___x_1296_; double v___x_1297_; double v___x_1298_; double v___x_1299_; double v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; 
v___x_1295_ = lean_io_mono_nanos_now();
v___x_1296_ = lean_float_of_nat(v___y_1288_);
lean_dec(v___y_1288_);
v___x_1297_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1298_ = lean_float_div(v___x_1296_, v___x_1297_);
v___x_1299_ = lean_float_of_nat(v___x_1295_);
lean_dec(v___x_1295_);
v___x_1300_ = lean_float_div(v___x_1299_, v___x_1297_);
v___x_1301_ = lean_box_float(v___x_1298_);
v___x_1302_ = lean_box_float(v___x_1300_);
v___x_1303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1303_, 0, v___x_1301_);
lean_ctor_set(v___x_1303_, 1, v___x_1302_);
v___x_1304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1304_, 0, v_a_1294_);
lean_ctor_set(v___x_1304_, 1, v___x_1303_);
lean_inc_ref(v___y_1287_);
lean_inc(v_trace_959_);
v___x_1305_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_959_, v___y_1284_, v___y_1287_, v___y_1293_, v___y_1292_, v___y_1291_, v___f_1282_, v___x_1304_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
v___y_1144_ = v___y_1284_;
v___y_1145_ = v___y_1285_;
v___y_1146_ = v___y_1286_;
v___y_1147_ = v___y_1287_;
v___y_1148_ = v___y_1289_;
v___y_1149_ = v___y_1290_;
v___y_1150_ = v___y_1293_;
v___y_1151_ = v___x_1305_;
goto v___jp_1143_;
}
v___jp_1306_:
{
lean_object* v___x_1318_; lean_object* v_a_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; 
v___x_1318_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_968_);
v_a_1319_ = lean_ctor_get(v___x_1318_, 0);
lean_inc(v_a_1319_);
lean_dec_ref(v___x_1318_);
v___x_1320_ = lean_io_mono_nanos_now();
lean_inc(v_trace_959_);
v___x_1321_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_958_, v_trace_959_, v_next_960_, v_goals_961_, v___y_1308_, v___y_1316_, v___y_1312_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
if (lean_ptr_tag(v___x_1321_) == 0)
{
lean_object* v_a_1322_; lean_object* v___x_1324_; uint8_t v_isShared_1325_; uint8_t v_isSharedCheck_1329_; 
v_a_1322_ = lean_ctor_get(v___x_1321_, 0);
v_isSharedCheck_1329_ = !lean_is_exclusive(v___x_1321_);
if (v_isSharedCheck_1329_ == 0)
{
v___x_1324_ = v___x_1321_;
v_isShared_1325_ = v_isSharedCheck_1329_;
goto v_resetjp_1323_;
}
else
{
lean_inc(v_a_1322_);
lean_dec(v___x_1321_);
v___x_1324_ = lean_box(0);
v_isShared_1325_ = v_isSharedCheck_1329_;
goto v_resetjp_1323_;
}
v_resetjp_1323_:
{
lean_object* v___x_1327_; 
if (v_isShared_1325_ == 0)
{
lean_ctor_set_tag(v___x_1324_, 1);
v___x_1327_ = v___x_1324_;
goto v_reusejp_1326_;
}
else
{
lean_object* v_reuseFailAlloc_1328_; 
v_reuseFailAlloc_1328_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1328_, 0, v_a_1322_);
v___x_1327_ = v_reuseFailAlloc_1328_;
goto v_reusejp_1326_;
}
v_reusejp_1326_:
{
v___y_1284_ = v___y_1307_;
v___y_1285_ = v___y_1309_;
v___y_1286_ = v___y_1310_;
v___y_1287_ = v___y_1311_;
v___y_1288_ = v___x_1320_;
v___y_1289_ = v___y_1313_;
v___y_1290_ = v___y_1315_;
v___y_1291_ = v_a_1319_;
v___y_1292_ = v___y_1314_;
v___y_1293_ = v___y_1317_;
v_a_1294_ = v___x_1327_;
goto v___jp_1283_;
}
}
}
else
{
lean_object* v_a_1330_; lean_object* v___x_1332_; uint8_t v_isShared_1333_; uint8_t v_isSharedCheck_1337_; 
v_a_1330_ = lean_ctor_get(v___x_1321_, 0);
v_isSharedCheck_1337_ = !lean_is_exclusive(v___x_1321_);
if (v_isSharedCheck_1337_ == 0)
{
v___x_1332_ = v___x_1321_;
v_isShared_1333_ = v_isSharedCheck_1337_;
goto v_resetjp_1331_;
}
else
{
lean_inc(v_a_1330_);
lean_dec(v___x_1321_);
v___x_1332_ = lean_box(0);
v_isShared_1333_ = v_isSharedCheck_1337_;
goto v_resetjp_1331_;
}
v_resetjp_1331_:
{
lean_object* v___x_1335_; 
if (v_isShared_1333_ == 0)
{
lean_ctor_set_tag(v___x_1332_, 0);
v___x_1335_ = v___x_1332_;
goto v_reusejp_1334_;
}
else
{
lean_object* v_reuseFailAlloc_1336_; 
v_reuseFailAlloc_1336_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1336_, 0, v_a_1330_);
v___x_1335_ = v_reuseFailAlloc_1336_;
goto v_reusejp_1334_;
}
v_reusejp_1334_:
{
v___y_1284_ = v___y_1307_;
v___y_1285_ = v___y_1309_;
v___y_1286_ = v___y_1310_;
v___y_1287_ = v___y_1311_;
v___y_1288_ = v___x_1320_;
v___y_1289_ = v___y_1313_;
v___y_1290_ = v___y_1315_;
v___y_1291_ = v_a_1319_;
v___y_1292_ = v___y_1314_;
v___y_1293_ = v___y_1317_;
v_a_1294_ = v___x_1335_;
goto v___jp_1283_;
}
}
}
}
v___jp_1339_:
{
lean_object* v___x_1351_; double v___x_1352_; double v___x_1353_; double v___x_1354_; double v___x_1355_; double v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; 
v___x_1351_ = lean_io_mono_nanos_now();
v___x_1352_ = lean_float_of_nat(v___y_1344_);
lean_dec(v___y_1344_);
v___x_1353_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1354_ = lean_float_div(v___x_1352_, v___x_1353_);
v___x_1355_ = lean_float_of_nat(v___x_1351_);
lean_dec(v___x_1351_);
v___x_1356_ = lean_float_div(v___x_1355_, v___x_1353_);
v___x_1357_ = lean_box_float(v___x_1354_);
v___x_1358_ = lean_box_float(v___x_1356_);
v___x_1359_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1359_, 0, v___x_1357_);
lean_ctor_set(v___x_1359_, 1, v___x_1358_);
v___x_1360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1360_, 0, v_a_1350_);
lean_ctor_set(v___x_1360_, 1, v___x_1359_);
lean_inc_ref(v___y_1343_);
lean_inc(v_trace_959_);
v___x_1361_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_959_, v___y_1340_, v___y_1343_, v___y_1349_, v___y_1346_, v___y_1347_, v___f_1338_, v___x_1360_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
v___y_1144_ = v___y_1340_;
v___y_1145_ = v___y_1341_;
v___y_1146_ = v___y_1342_;
v___y_1147_ = v___y_1343_;
v___y_1148_ = v___y_1345_;
v___y_1149_ = v___y_1348_;
v___y_1150_ = v___y_1349_;
v___y_1151_ = v___x_1361_;
goto v___jp_1143_;
}
v___jp_1362_:
{
lean_object* v___x_1374_; lean_object* v_a_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; 
v___x_1374_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_968_);
v_a_1375_ = lean_ctor_get(v___x_1374_, 0);
lean_inc(v_a_1375_);
lean_dec_ref(v___x_1374_);
v___x_1376_ = lean_io_mono_nanos_now();
lean_inc(v_trace_959_);
v___x_1377_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_958_, v_trace_959_, v_next_960_, v_goals_961_, v___y_1368_, v___y_1372_, v___y_1363_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
if (lean_ptr_tag(v___x_1377_) == 0)
{
lean_object* v_a_1378_; lean_object* v___x_1380_; uint8_t v_isShared_1381_; uint8_t v_isSharedCheck_1385_; 
v_a_1378_ = lean_ctor_get(v___x_1377_, 0);
v_isSharedCheck_1385_ = !lean_is_exclusive(v___x_1377_);
if (v_isSharedCheck_1385_ == 0)
{
v___x_1380_ = v___x_1377_;
v_isShared_1381_ = v_isSharedCheck_1385_;
goto v_resetjp_1379_;
}
else
{
lean_inc(v_a_1378_);
lean_dec(v___x_1377_);
v___x_1380_ = lean_box(0);
v_isShared_1381_ = v_isSharedCheck_1385_;
goto v_resetjp_1379_;
}
v_resetjp_1379_:
{
lean_object* v___x_1383_; 
if (v_isShared_1381_ == 0)
{
lean_ctor_set_tag(v___x_1380_, 1);
v___x_1383_ = v___x_1380_;
goto v_reusejp_1382_;
}
else
{
lean_object* v_reuseFailAlloc_1384_; 
v_reuseFailAlloc_1384_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1384_, 0, v_a_1378_);
v___x_1383_ = v_reuseFailAlloc_1384_;
goto v_reusejp_1382_;
}
v_reusejp_1382_:
{
v___y_1340_ = v___y_1364_;
v___y_1341_ = v___y_1365_;
v___y_1342_ = v___y_1366_;
v___y_1343_ = v___y_1367_;
v___y_1344_ = v___x_1376_;
v___y_1345_ = v___y_1370_;
v___y_1346_ = v___y_1369_;
v___y_1347_ = v_a_1375_;
v___y_1348_ = v___y_1371_;
v___y_1349_ = v___y_1373_;
v_a_1350_ = v___x_1383_;
goto v___jp_1339_;
}
}
}
else
{
lean_object* v_a_1386_; lean_object* v___x_1388_; uint8_t v_isShared_1389_; uint8_t v_isSharedCheck_1393_; 
v_a_1386_ = lean_ctor_get(v___x_1377_, 0);
v_isSharedCheck_1393_ = !lean_is_exclusive(v___x_1377_);
if (v_isSharedCheck_1393_ == 0)
{
v___x_1388_ = v___x_1377_;
v_isShared_1389_ = v_isSharedCheck_1393_;
goto v_resetjp_1387_;
}
else
{
lean_inc(v_a_1386_);
lean_dec(v___x_1377_);
v___x_1388_ = lean_box(0);
v_isShared_1389_ = v_isSharedCheck_1393_;
goto v_resetjp_1387_;
}
v_resetjp_1387_:
{
lean_object* v___x_1391_; 
if (v_isShared_1389_ == 0)
{
lean_ctor_set_tag(v___x_1388_, 0);
v___x_1391_ = v___x_1388_;
goto v_reusejp_1390_;
}
else
{
lean_object* v_reuseFailAlloc_1392_; 
v_reuseFailAlloc_1392_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1392_, 0, v_a_1386_);
v___x_1391_ = v_reuseFailAlloc_1392_;
goto v_reusejp_1390_;
}
v_reusejp_1390_:
{
v___y_1340_ = v___y_1364_;
v___y_1341_ = v___y_1365_;
v___y_1342_ = v___y_1366_;
v___y_1343_ = v___y_1367_;
v___y_1344_ = v___x_1376_;
v___y_1345_ = v___y_1370_;
v___y_1346_ = v___y_1369_;
v___y_1347_ = v_a_1375_;
v___y_1348_ = v___y_1371_;
v___y_1349_ = v___y_1373_;
v_a_1350_ = v___x_1391_;
goto v___jp_1339_;
}
}
}
}
v___jp_1394_:
{
lean_object* v___x_1406_; double v___x_1407_; double v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; 
v___x_1406_ = lean_io_get_num_heartbeats();
v___x_1407_ = lean_float_of_nat(v___y_1400_);
lean_dec(v___y_1400_);
v___x_1408_ = lean_float_of_nat(v___x_1406_);
lean_dec(v___x_1406_);
v___x_1409_ = lean_box_float(v___x_1407_);
v___x_1410_ = lean_box_float(v___x_1408_);
v___x_1411_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1411_, 0, v___x_1409_);
lean_ctor_set(v___x_1411_, 1, v___x_1410_);
v___x_1412_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1412_, 0, v_a_1405_);
lean_ctor_set(v___x_1412_, 1, v___x_1411_);
lean_inc_ref(v___y_1398_);
lean_inc(v_trace_959_);
v___x_1413_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_959_, v___y_1396_, v___y_1398_, v___y_1403_, v___y_1399_, v___y_1395_, v___f_1282_, v___x_1412_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
v___y_1093_ = v___y_1396_;
v___y_1094_ = v___y_1397_;
v___y_1095_ = v___y_1398_;
v___y_1096_ = v___y_1401_;
v___y_1097_ = v___y_1402_;
v___y_1098_ = v___y_1403_;
v___y_1099_ = v___y_1404_;
v___y_1100_ = v___x_1413_;
goto v___jp_1092_;
}
v___jp_1414_:
{
lean_object* v___x_1426_; lean_object* v_a_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; 
v___x_1426_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_968_);
v_a_1427_ = lean_ctor_get(v___x_1426_, 0);
lean_inc(v_a_1427_);
lean_dec_ref(v___x_1426_);
v___x_1428_ = lean_io_get_num_heartbeats();
lean_inc(v_trace_959_);
v___x_1429_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_958_, v_trace_959_, v_next_960_, v_goals_961_, v___y_1420_, v___y_1423_, v___y_1416_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
if (lean_ptr_tag(v___x_1429_) == 0)
{
lean_object* v_a_1430_; lean_object* v___x_1432_; uint8_t v_isShared_1433_; uint8_t v_isSharedCheck_1437_; 
v_a_1430_ = lean_ctor_get(v___x_1429_, 0);
v_isSharedCheck_1437_ = !lean_is_exclusive(v___x_1429_);
if (v_isSharedCheck_1437_ == 0)
{
v___x_1432_ = v___x_1429_;
v_isShared_1433_ = v_isSharedCheck_1437_;
goto v_resetjp_1431_;
}
else
{
lean_inc(v_a_1430_);
lean_dec(v___x_1429_);
v___x_1432_ = lean_box(0);
v_isShared_1433_ = v_isSharedCheck_1437_;
goto v_resetjp_1431_;
}
v_resetjp_1431_:
{
lean_object* v___x_1435_; 
if (v_isShared_1433_ == 0)
{
lean_ctor_set_tag(v___x_1432_, 1);
v___x_1435_ = v___x_1432_;
goto v_reusejp_1434_;
}
else
{
lean_object* v_reuseFailAlloc_1436_; 
v_reuseFailAlloc_1436_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1436_, 0, v_a_1430_);
v___x_1435_ = v_reuseFailAlloc_1436_;
goto v_reusejp_1434_;
}
v_reusejp_1434_:
{
v___y_1395_ = v_a_1427_;
v___y_1396_ = v___y_1415_;
v___y_1397_ = v___y_1417_;
v___y_1398_ = v___y_1418_;
v___y_1399_ = v___y_1419_;
v___y_1400_ = v___x_1428_;
v___y_1401_ = v___y_1421_;
v___y_1402_ = v___y_1422_;
v___y_1403_ = v___y_1424_;
v___y_1404_ = v___y_1425_;
v_a_1405_ = v___x_1435_;
goto v___jp_1394_;
}
}
}
else
{
lean_object* v_a_1438_; lean_object* v___x_1440_; uint8_t v_isShared_1441_; uint8_t v_isSharedCheck_1445_; 
v_a_1438_ = lean_ctor_get(v___x_1429_, 0);
v_isSharedCheck_1445_ = !lean_is_exclusive(v___x_1429_);
if (v_isSharedCheck_1445_ == 0)
{
v___x_1440_ = v___x_1429_;
v_isShared_1441_ = v_isSharedCheck_1445_;
goto v_resetjp_1439_;
}
else
{
lean_inc(v_a_1438_);
lean_dec(v___x_1429_);
v___x_1440_ = lean_box(0);
v_isShared_1441_ = v_isSharedCheck_1445_;
goto v_resetjp_1439_;
}
v_resetjp_1439_:
{
lean_object* v___x_1443_; 
if (v_isShared_1441_ == 0)
{
lean_ctor_set_tag(v___x_1440_, 0);
v___x_1443_ = v___x_1440_;
goto v_reusejp_1442_;
}
else
{
lean_object* v_reuseFailAlloc_1444_; 
v_reuseFailAlloc_1444_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1444_, 0, v_a_1438_);
v___x_1443_ = v_reuseFailAlloc_1444_;
goto v_reusejp_1442_;
}
v_reusejp_1442_:
{
v___y_1395_ = v_a_1427_;
v___y_1396_ = v___y_1415_;
v___y_1397_ = v___y_1417_;
v___y_1398_ = v___y_1418_;
v___y_1399_ = v___y_1419_;
v___y_1400_ = v___x_1428_;
v___y_1401_ = v___y_1421_;
v___y_1402_ = v___y_1422_;
v___y_1403_ = v___y_1424_;
v___y_1404_ = v___y_1425_;
v_a_1405_ = v___x_1443_;
goto v___jp_1394_;
}
}
}
}
v___jp_1446_:
{
lean_object* v___x_1458_; double v___x_1459_; double v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; 
v___x_1458_ = lean_io_get_num_heartbeats();
v___x_1459_ = lean_float_of_nat(v___y_1450_);
lean_dec(v___y_1450_);
v___x_1460_ = lean_float_of_nat(v___x_1458_);
lean_dec(v___x_1458_);
v___x_1461_ = lean_box_float(v___x_1459_);
v___x_1462_ = lean_box_float(v___x_1460_);
v___x_1463_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1463_, 0, v___x_1461_);
lean_ctor_set(v___x_1463_, 1, v___x_1462_);
v___x_1464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1464_, 0, v_a_1457_);
lean_ctor_set(v___x_1464_, 1, v___x_1463_);
lean_inc_ref(v___y_1451_);
lean_inc(v_trace_959_);
v___x_1465_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_959_, v___y_1447_, v___y_1451_, v___y_1455_, v___y_1454_, v___y_1449_, v___f_1338_, v___x_1464_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
v___y_1093_ = v___y_1447_;
v___y_1094_ = v___y_1448_;
v___y_1095_ = v___y_1451_;
v___y_1096_ = v___y_1452_;
v___y_1097_ = v___y_1453_;
v___y_1098_ = v___y_1455_;
v___y_1099_ = v___y_1456_;
v___y_1100_ = v___x_1465_;
goto v___jp_1092_;
}
v___jp_1466_:
{
lean_object* v___x_1478_; lean_object* v_a_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; 
v___x_1478_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_968_);
v_a_1479_ = lean_ctor_get(v___x_1478_, 0);
lean_inc(v_a_1479_);
lean_dec_ref(v___x_1478_);
v___x_1480_ = lean_io_get_num_heartbeats();
lean_inc(v_trace_959_);
v___x_1481_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_958_, v_trace_959_, v_next_960_, v_goals_961_, v___y_1472_, v___y_1474_, v___y_1470_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
if (lean_ptr_tag(v___x_1481_) == 0)
{
lean_object* v_a_1482_; lean_object* v___x_1484_; uint8_t v_isShared_1485_; uint8_t v_isSharedCheck_1489_; 
v_a_1482_ = lean_ctor_get(v___x_1481_, 0);
v_isSharedCheck_1489_ = !lean_is_exclusive(v___x_1481_);
if (v_isSharedCheck_1489_ == 0)
{
v___x_1484_ = v___x_1481_;
v_isShared_1485_ = v_isSharedCheck_1489_;
goto v_resetjp_1483_;
}
else
{
lean_inc(v_a_1482_);
lean_dec(v___x_1481_);
v___x_1484_ = lean_box(0);
v_isShared_1485_ = v_isSharedCheck_1489_;
goto v_resetjp_1483_;
}
v_resetjp_1483_:
{
lean_object* v___x_1487_; 
if (v_isShared_1485_ == 0)
{
lean_ctor_set_tag(v___x_1484_, 1);
v___x_1487_ = v___x_1484_;
goto v_reusejp_1486_;
}
else
{
lean_object* v_reuseFailAlloc_1488_; 
v_reuseFailAlloc_1488_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1488_, 0, v_a_1482_);
v___x_1487_ = v_reuseFailAlloc_1488_;
goto v_reusejp_1486_;
}
v_reusejp_1486_:
{
v___y_1447_ = v___y_1467_;
v___y_1448_ = v___y_1468_;
v___y_1449_ = v_a_1479_;
v___y_1450_ = v___x_1480_;
v___y_1451_ = v___y_1469_;
v___y_1452_ = v___y_1471_;
v___y_1453_ = v___y_1473_;
v___y_1454_ = v___y_1476_;
v___y_1455_ = v___y_1475_;
v___y_1456_ = v___y_1477_;
v_a_1457_ = v___x_1487_;
goto v___jp_1446_;
}
}
}
else
{
lean_object* v_a_1490_; lean_object* v___x_1492_; uint8_t v_isShared_1493_; uint8_t v_isSharedCheck_1497_; 
v_a_1490_ = lean_ctor_get(v___x_1481_, 0);
v_isSharedCheck_1497_ = !lean_is_exclusive(v___x_1481_);
if (v_isSharedCheck_1497_ == 0)
{
v___x_1492_ = v___x_1481_;
v_isShared_1493_ = v_isSharedCheck_1497_;
goto v_resetjp_1491_;
}
else
{
lean_inc(v_a_1490_);
lean_dec(v___x_1481_);
v___x_1492_ = lean_box(0);
v_isShared_1493_ = v_isSharedCheck_1497_;
goto v_resetjp_1491_;
}
v_resetjp_1491_:
{
lean_object* v___x_1495_; 
if (v_isShared_1493_ == 0)
{
lean_ctor_set_tag(v___x_1492_, 0);
v___x_1495_ = v___x_1492_;
goto v_reusejp_1494_;
}
else
{
lean_object* v_reuseFailAlloc_1496_; 
v_reuseFailAlloc_1496_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1496_, 0, v_a_1490_);
v___x_1495_ = v_reuseFailAlloc_1496_;
goto v_reusejp_1494_;
}
v_reusejp_1494_:
{
v___y_1447_ = v___y_1467_;
v___y_1448_ = v___y_1468_;
v___y_1449_ = v_a_1479_;
v___y_1450_ = v___x_1480_;
v___y_1451_ = v___y_1469_;
v___y_1452_ = v___y_1471_;
v___y_1453_ = v___y_1473_;
v___y_1454_ = v___y_1476_;
v___y_1455_ = v___y_1475_;
v___y_1456_ = v___y_1477_;
v_a_1457_ = v___x_1495_;
goto v___jp_1446_;
}
}
}
}
v___jp_1498_:
{
lean_object* v___x_1506_; double v___x_1507_; double v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; 
v___x_1506_ = lean_io_get_num_heartbeats();
v___x_1507_ = lean_float_of_nat(v___y_1500_);
lean_dec(v___y_1500_);
v___x_1508_ = lean_float_of_nat(v___x_1506_);
lean_dec(v___x_1506_);
v___x_1509_ = lean_box_float(v___x_1507_);
v___x_1510_ = lean_box_float(v___x_1508_);
v___x_1511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1511_, 0, v___x_1509_);
lean_ctor_set(v___x_1511_, 1, v___x_1510_);
v___x_1512_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1512_, 0, v_a_1505_);
lean_ctor_set(v___x_1512_, 1, v___x_1511_);
lean_inc_ref(v___y_1501_);
v___x_1513_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_959_, v___y_1499_, v___y_1501_, v___y_1504_, v___y_1503_, v___y_1502_, v___f_1282_, v___x_1512_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
return v___x_1513_;
}
v___jp_1514_:
{
lean_object* v___x_1522_; double v___x_1523_; double v___x_1524_; double v___x_1525_; double v___x_1526_; double v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; 
v___x_1522_ = lean_io_mono_nanos_now();
v___x_1523_ = lean_float_of_nat(v___y_1519_);
lean_dec(v___y_1519_);
v___x_1524_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1525_ = lean_float_div(v___x_1523_, v___x_1524_);
v___x_1526_ = lean_float_of_nat(v___x_1522_);
lean_dec(v___x_1522_);
v___x_1527_ = lean_float_div(v___x_1526_, v___x_1524_);
v___x_1528_ = lean_box_float(v___x_1525_);
v___x_1529_ = lean_box_float(v___x_1527_);
v___x_1530_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1530_, 0, v___x_1528_);
lean_ctor_set(v___x_1530_, 1, v___x_1529_);
v___x_1531_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1531_, 0, v_a_1521_);
lean_ctor_set(v___x_1531_, 1, v___x_1530_);
lean_inc_ref(v___y_1516_);
v___x_1532_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_959_, v___y_1515_, v___y_1516_, v___y_1520_, v___y_1518_, v___y_1517_, v___f_1282_, v___x_1531_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
return v___x_1532_;
}
v___jp_1533_:
{
lean_object* v___x_1541_; double v___x_1542_; double v___x_1543_; double v___x_1544_; double v___x_1545_; double v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; 
v___x_1541_ = lean_io_mono_nanos_now();
v___x_1542_ = lean_float_of_nat(v___y_1536_);
lean_dec(v___y_1536_);
v___x_1543_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1544_ = lean_float_div(v___x_1542_, v___x_1543_);
v___x_1545_ = lean_float_of_nat(v___x_1541_);
lean_dec(v___x_1541_);
v___x_1546_ = lean_float_div(v___x_1545_, v___x_1543_);
v___x_1547_ = lean_box_float(v___x_1544_);
v___x_1548_ = lean_box_float(v___x_1546_);
v___x_1549_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1549_, 0, v___x_1547_);
lean_ctor_set(v___x_1549_, 1, v___x_1548_);
v___x_1550_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1550_, 0, v_a_1540_);
lean_ctor_set(v___x_1550_, 1, v___x_1549_);
lean_inc_ref(v___y_1535_);
v___x_1551_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_959_, v___y_1534_, v___y_1535_, v___y_1539_, v___y_1538_, v___y_1537_, v___f_1338_, v___x_1550_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
return v___x_1551_;
}
v___jp_1552_:
{
lean_object* v___x_1560_; double v___x_1561_; double v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; 
v___x_1560_ = lean_io_get_num_heartbeats();
v___x_1561_ = lean_float_of_nat(v___y_1557_);
lean_dec(v___y_1557_);
v___x_1562_ = lean_float_of_nat(v___x_1560_);
lean_dec(v___x_1560_);
v___x_1563_ = lean_box_float(v___x_1561_);
v___x_1564_ = lean_box_float(v___x_1562_);
v___x_1565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1565_, 0, v___x_1563_);
lean_ctor_set(v___x_1565_, 1, v___x_1564_);
v___x_1566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1566_, 0, v_a_1559_);
lean_ctor_set(v___x_1566_, 1, v___x_1565_);
lean_inc_ref(v___y_1554_);
v___x_1567_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_959_, v___y_1553_, v___y_1554_, v___y_1558_, v___y_1556_, v___y_1555_, v___f_1338_, v___x_1566_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
return v___x_1567_;
}
v___jp_1570_:
{
lean_object* v___x_1580_; lean_object* v_a_1581_; lean_object* v___x_1582_; lean_object* v___x_1583_; 
v___x_1580_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_968_);
v_a_1581_ = lean_ctor_get(v___x_1580_, 0);
lean_inc(v_a_1581_);
lean_dec_ref(v___x_1580_);
v___x_1582_ = lean_io_get_num_heartbeats();
lean_inc(v_trace_959_);
v___x_1583_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_958_, v_trace_959_, v_next_960_, v_goals_961_, v_n_1569_, v___y_1573_, v_acc_964_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
if (lean_ptr_tag(v___x_1583_) == 0)
{
lean_object* v_a_1584_; lean_object* v___x_1586_; uint8_t v_isShared_1587_; uint8_t v_isSharedCheck_1591_; 
v_a_1584_ = lean_ctor_get(v___x_1583_, 0);
v_isSharedCheck_1591_ = !lean_is_exclusive(v___x_1583_);
if (v_isSharedCheck_1591_ == 0)
{
v___x_1586_ = v___x_1583_;
v_isShared_1587_ = v_isSharedCheck_1591_;
goto v_resetjp_1585_;
}
else
{
lean_inc(v_a_1584_);
lean_dec(v___x_1583_);
v___x_1586_ = lean_box(0);
v_isShared_1587_ = v_isSharedCheck_1591_;
goto v_resetjp_1585_;
}
v_resetjp_1585_:
{
lean_object* v___x_1589_; 
if (v_isShared_1587_ == 0)
{
lean_ctor_set_tag(v___x_1586_, 1);
v___x_1589_ = v___x_1586_;
goto v_reusejp_1588_;
}
else
{
lean_object* v_reuseFailAlloc_1590_; 
v_reuseFailAlloc_1590_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1590_, 0, v_a_1584_);
v___x_1589_ = v_reuseFailAlloc_1590_;
goto v_reusejp_1588_;
}
v_reusejp_1588_:
{
v___y_1240_ = v___y_1572_;
v___y_1241_ = v___y_1571_;
v___y_1242_ = v___y_1574_;
v___y_1243_ = v_a_1581_;
v___y_1244_ = v___y_1575_;
v___y_1245_ = v___y_1576_;
v___y_1246_ = v___y_1577_;
v___y_1247_ = v___x_1582_;
v___y_1248_ = v___y_1578_;
v___y_1249_ = v___y_1579_;
v_a_1250_ = v___x_1589_;
goto v___jp_1239_;
}
}
}
else
{
lean_object* v_a_1592_; lean_object* v___x_1594_; uint8_t v_isShared_1595_; uint8_t v_isSharedCheck_1599_; 
v_a_1592_ = lean_ctor_get(v___x_1583_, 0);
v_isSharedCheck_1599_ = !lean_is_exclusive(v___x_1583_);
if (v_isSharedCheck_1599_ == 0)
{
v___x_1594_ = v___x_1583_;
v_isShared_1595_ = v_isSharedCheck_1599_;
goto v_resetjp_1593_;
}
else
{
lean_inc(v_a_1592_);
lean_dec(v___x_1583_);
v___x_1594_ = lean_box(0);
v_isShared_1595_ = v_isSharedCheck_1599_;
goto v_resetjp_1593_;
}
v_resetjp_1593_:
{
lean_object* v___x_1597_; 
if (v_isShared_1595_ == 0)
{
lean_ctor_set_tag(v___x_1594_, 0);
v___x_1597_ = v___x_1594_;
goto v_reusejp_1596_;
}
else
{
lean_object* v_reuseFailAlloc_1598_; 
v_reuseFailAlloc_1598_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1598_, 0, v_a_1592_);
v___x_1597_ = v_reuseFailAlloc_1598_;
goto v_reusejp_1596_;
}
v_reusejp_1596_:
{
v___y_1240_ = v___y_1572_;
v___y_1241_ = v___y_1571_;
v___y_1242_ = v___y_1574_;
v___y_1243_ = v_a_1581_;
v___y_1244_ = v___y_1575_;
v___y_1245_ = v___y_1576_;
v___y_1246_ = v___y_1577_;
v___y_1247_ = v___x_1582_;
v___y_1248_ = v___y_1578_;
v___y_1249_ = v___y_1579_;
v_a_1250_ = v___x_1597_;
goto v___jp_1239_;
}
}
}
}
v___jp_1600_:
{
lean_object* v___x_1610_; lean_object* v_a_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; 
v___x_1610_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_968_);
v_a_1611_ = lean_ctor_get(v___x_1610_, 0);
lean_inc(v_a_1611_);
lean_dec_ref(v___x_1610_);
v___x_1612_ = lean_io_mono_nanos_now();
lean_inc(v_trace_959_);
v___x_1613_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_958_, v_trace_959_, v_next_960_, v_goals_961_, v_n_1569_, v___y_1605_, v_acc_964_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
if (lean_ptr_tag(v___x_1613_) == 0)
{
lean_object* v_a_1614_; lean_object* v___x_1616_; uint8_t v_isShared_1617_; uint8_t v_isSharedCheck_1621_; 
v_a_1614_ = lean_ctor_get(v___x_1613_, 0);
v_isSharedCheck_1621_ = !lean_is_exclusive(v___x_1613_);
if (v_isSharedCheck_1621_ == 0)
{
v___x_1616_ = v___x_1613_;
v_isShared_1617_ = v_isSharedCheck_1621_;
goto v_resetjp_1615_;
}
else
{
lean_inc(v_a_1614_);
lean_dec(v___x_1613_);
v___x_1616_ = lean_box(0);
v_isShared_1617_ = v_isSharedCheck_1621_;
goto v_resetjp_1615_;
}
v_resetjp_1615_:
{
lean_object* v___x_1619_; 
if (v_isShared_1617_ == 0)
{
lean_ctor_set_tag(v___x_1616_, 1);
v___x_1619_ = v___x_1616_;
goto v_reusejp_1618_;
}
else
{
lean_object* v_reuseFailAlloc_1620_; 
v_reuseFailAlloc_1620_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1620_, 0, v_a_1614_);
v___x_1619_ = v_reuseFailAlloc_1620_;
goto v_reusejp_1618_;
}
v_reusejp_1618_:
{
v___y_1260_ = v___y_1601_;
v___y_1261_ = v___y_1602_;
v___y_1262_ = v___y_1603_;
v___y_1263_ = v___y_1604_;
v___y_1264_ = v_a_1611_;
v___y_1265_ = v___y_1607_;
v___y_1266_ = v___y_1606_;
v___y_1267_ = v___x_1612_;
v___y_1268_ = v___y_1608_;
v___y_1269_ = v___y_1609_;
v_a_1270_ = v___x_1619_;
goto v___jp_1259_;
}
}
}
else
{
lean_object* v_a_1622_; lean_object* v___x_1624_; uint8_t v_isShared_1625_; uint8_t v_isSharedCheck_1629_; 
v_a_1622_ = lean_ctor_get(v___x_1613_, 0);
v_isSharedCheck_1629_ = !lean_is_exclusive(v___x_1613_);
if (v_isSharedCheck_1629_ == 0)
{
v___x_1624_ = v___x_1613_;
v_isShared_1625_ = v_isSharedCheck_1629_;
goto v_resetjp_1623_;
}
else
{
lean_inc(v_a_1622_);
lean_dec(v___x_1613_);
v___x_1624_ = lean_box(0);
v_isShared_1625_ = v_isSharedCheck_1629_;
goto v_resetjp_1623_;
}
v_resetjp_1623_:
{
lean_object* v___x_1627_; 
if (v_isShared_1625_ == 0)
{
lean_ctor_set_tag(v___x_1624_, 0);
v___x_1627_ = v___x_1624_;
goto v_reusejp_1626_;
}
else
{
lean_object* v_reuseFailAlloc_1628_; 
v_reuseFailAlloc_1628_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1628_, 0, v_a_1622_);
v___x_1627_ = v_reuseFailAlloc_1628_;
goto v_reusejp_1626_;
}
v_reusejp_1626_:
{
v___y_1260_ = v___y_1601_;
v___y_1261_ = v___y_1602_;
v___y_1262_ = v___y_1603_;
v___y_1263_ = v___y_1604_;
v___y_1264_ = v_a_1611_;
v___y_1265_ = v___y_1607_;
v___y_1266_ = v___y_1606_;
v___y_1267_ = v___x_1612_;
v___y_1268_ = v___y_1608_;
v___y_1269_ = v___y_1609_;
v_a_1270_ = v___x_1627_;
goto v___jp_1259_;
}
}
}
}
v___jp_1630_:
{
lean_object* v___x_1643_; lean_object* v_a_1644_; lean_object* v___x_1645_; uint8_t v___x_1646_; 
v___x_1643_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_968_);
v_a_1644_ = lean_ctor_get(v___x_1643_, 0);
lean_inc(v_a_1644_);
lean_dec_ref(v___x_1643_);
v___x_1645_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1646_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v___y_1640_, v___x_1645_);
if (v___x_1646_ == 0)
{
lean_object* v___x_1647_; lean_object* v___x_1648_; 
lean_dec_ref(v___y_1637_);
v___x_1647_ = lean_io_mono_nanos_now();
lean_inc(v_a_968_);
lean_inc_ref(v_a_967_);
lean_inc(v_a_966_);
lean_inc_ref(v_a_965_);
lean_inc(v___y_1636_);
v___x_1648_ = lean_apply_6(v___y_1632_, v___y_1636_, v_a_965_, v_a_966_, v_a_967_, v_a_968_, lean_box(0));
if (lean_ptr_tag(v___x_1648_) == 0)
{
lean_object* v_a_1649_; uint8_t v___x_1650_; 
v_a_1649_ = lean_ctor_get(v___x_1648_, 0);
lean_inc(v_a_1649_);
lean_dec_ref_known(v___x_1648_, 1);
v___x_1650_ = lean_unbox(v_a_1649_);
lean_dec(v_a_1649_);
if (v___x_1650_ == 0)
{
lean_object* v___x_1651_; 
lean_inc_ref(v_next_960_);
lean_inc(v_a_968_);
lean_inc_ref(v_a_967_);
lean_inc(v_a_966_);
lean_inc_ref(v_a_965_);
lean_inc(v___y_1636_);
v___x_1651_ = lean_apply_7(v_next_960_, v___y_1636_, v___y_1635_, v_a_965_, v_a_966_, v_a_967_, v_a_968_, lean_box(0));
if (lean_ptr_tag(v___x_1651_) == 0)
{
lean_object* v_a_1652_; 
lean_dec_ref(v___y_1641_);
lean_dec(v___y_1639_);
lean_dec(v___y_1636_);
lean_dec(v_n_1569_);
lean_dec(v_acc_964_);
lean_dec(v_goals_961_);
lean_dec_ref(v_next_960_);
lean_dec_ref(v_cfg_958_);
v_a_1652_ = lean_ctor_get(v___x_1651_, 0);
lean_inc(v_a_1652_);
lean_dec_ref_known(v___x_1651_, 1);
v___y_1134_ = v___y_1631_;
v___y_1135_ = v___x_1647_;
v___y_1136_ = v___y_1633_;
v___y_1137_ = v___y_1634_;
v___y_1138_ = v_a_1644_;
v___y_1139_ = v___y_1638_;
v___y_1140_ = v___y_1640_;
v_a_1141_ = v_a_1652_;
goto v___jp_1133_;
}
else
{
lean_object* v_a_1653_; uint8_t v___x_1654_; 
v_a_1653_ = lean_ctor_get(v___x_1651_, 0);
lean_inc(v_a_1653_);
lean_dec_ref_known(v___x_1651_, 1);
v___x_1654_ = l_Lean_Exception_isInterrupt(v_a_1653_);
if (v___x_1654_ == 0)
{
uint8_t v___x_1655_; 
lean_inc(v_a_1653_);
v___x_1655_ = l_Lean_Exception_isRuntime(v_a_1653_);
if (v___x_1655_ == 0)
{
lean_object* v___x_1656_; 
lean_dec(v_a_1653_);
lean_inc(v_a_968_);
lean_inc_ref(v_a_967_);
lean_inc(v_a_966_);
lean_inc_ref(v_a_965_);
lean_inc(v___y_1636_);
v___x_1656_ = lean_apply_6(v___y_1641_, v___y_1636_, v_a_965_, v_a_966_, v_a_967_, v_a_968_, lean_box(0));
if (lean_ptr_tag(v___x_1656_) == 0)
{
lean_object* v_a_1657_; 
v_a_1657_ = lean_ctor_get(v___x_1656_, 0);
lean_inc(v_a_1657_);
lean_dec_ref_known(v___x_1656_, 1);
if (!lean_is_scalar(v_a_1657_))
{
lean_object* v_val_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; uint8_t v___x_1670_; 
lean_dec(v___y_1636_);
v_val_1666_ = lean_ctor_get(v_a_1657_, 0);
lean_inc(v_val_1666_);
lean_dec_ref_known(v_a_1657_, 1);
v___x_1667_ = l_List_appendTR___redArg(v_val_1666_, v___y_1639_);
v___x_1668_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_959_);
v___x_1669_ = l_Lean_Name_append(v___x_1668_, v_trace_959_);
v___x_1670_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_1642_, v___y_1640_, v___x_1669_);
lean_dec(v___x_1669_);
if (v___x_1670_ == 0)
{
lean_object* v___x_1671_; uint8_t v___x_1672_; 
v___x_1671_ = l_Lean_trace_profiler;
v___x_1672_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v___y_1640_, v___x_1671_);
if (v___x_1672_ == 0)
{
lean_object* v___x_1673_; 
lean_inc(v_trace_959_);
v___x_1673_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_958_, v_trace_959_, v_next_960_, v_goals_961_, v_n_1569_, v___x_1667_, v_acc_964_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
v___y_1144_ = v___y_1631_;
v___y_1145_ = v___x_1647_;
v___y_1146_ = v___y_1633_;
v___y_1147_ = v___y_1634_;
v___y_1148_ = v_a_1644_;
v___y_1149_ = v___y_1638_;
v___y_1150_ = v___y_1640_;
v___y_1151_ = v___x_1673_;
goto v___jp_1143_;
}
else
{
v___y_1601_ = v___y_1631_;
v___y_1602_ = v___x_1647_;
v___y_1603_ = v___y_1633_;
v___y_1604_ = v___y_1634_;
v___y_1605_ = v___x_1667_;
v___y_1606_ = v___x_1670_;
v___y_1607_ = v_a_1644_;
v___y_1608_ = v___y_1638_;
v___y_1609_ = v___y_1640_;
goto v___jp_1600_;
}
}
else
{
v___y_1601_ = v___y_1631_;
v___y_1602_ = v___x_1647_;
v___y_1603_ = v___y_1633_;
v___y_1604_ = v___y_1634_;
v___y_1605_ = v___x_1667_;
v___y_1606_ = v___x_1670_;
v___y_1607_ = v_a_1644_;
v___y_1608_ = v___y_1638_;
v___y_1609_ = v___y_1640_;
goto v___jp_1600_;
}
}
else
{
lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; uint8_t v___x_1662_; 
v___x_1658_ = lean_nat_add(v_n_1569_, v_one_1568_);
lean_dec(v_n_1569_);
v___x_1659_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1659_, 0, v___y_1636_);
lean_ctor_set(v___x_1659_, 1, v_acc_964_);
v___x_1660_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_959_);
v___x_1661_ = l_Lean_Name_append(v___x_1660_, v_trace_959_);
v___x_1662_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_1642_, v___y_1640_, v___x_1661_);
lean_dec(v___x_1661_);
if (v___x_1662_ == 0)
{
lean_object* v___x_1663_; uint8_t v___x_1664_; 
v___x_1663_ = l_Lean_trace_profiler;
v___x_1664_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v___y_1640_, v___x_1663_);
if (v___x_1664_ == 0)
{
lean_object* v___x_1665_; 
lean_inc(v_trace_959_);
v___x_1665_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_958_, v_trace_959_, v_next_960_, v_goals_961_, v___x_1658_, v___y_1639_, v___x_1659_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
v___y_1144_ = v___y_1631_;
v___y_1145_ = v___x_1647_;
v___y_1146_ = v___y_1633_;
v___y_1147_ = v___y_1634_;
v___y_1148_ = v_a_1644_;
v___y_1149_ = v___y_1638_;
v___y_1150_ = v___y_1640_;
v___y_1151_ = v___x_1665_;
goto v___jp_1143_;
}
else
{
v___y_1307_ = v___y_1631_;
v___y_1308_ = v___x_1658_;
v___y_1309_ = v___x_1647_;
v___y_1310_ = v___y_1633_;
v___y_1311_ = v___y_1634_;
v___y_1312_ = v___x_1659_;
v___y_1313_ = v_a_1644_;
v___y_1314_ = v___x_1662_;
v___y_1315_ = v___y_1638_;
v___y_1316_ = v___y_1639_;
v___y_1317_ = v___y_1640_;
goto v___jp_1306_;
}
}
else
{
v___y_1307_ = v___y_1631_;
v___y_1308_ = v___x_1658_;
v___y_1309_ = v___x_1647_;
v___y_1310_ = v___y_1633_;
v___y_1311_ = v___y_1634_;
v___y_1312_ = v___x_1659_;
v___y_1313_ = v_a_1644_;
v___y_1314_ = v___x_1662_;
v___y_1315_ = v___y_1638_;
v___y_1316_ = v___y_1639_;
v___y_1317_ = v___y_1640_;
goto v___jp_1306_;
}
}
}
else
{
lean_object* v_a_1674_; 
lean_dec(v___y_1639_);
lean_dec(v___y_1636_);
lean_dec(v_n_1569_);
lean_dec(v_acc_964_);
lean_dec(v_goals_961_);
lean_dec_ref(v_next_960_);
lean_dec_ref(v_cfg_958_);
v_a_1674_ = lean_ctor_get(v___x_1656_, 0);
lean_inc(v_a_1674_);
lean_dec_ref_known(v___x_1656_, 1);
v___y_1124_ = v___y_1631_;
v___y_1125_ = v___x_1647_;
v___y_1126_ = v___y_1633_;
v___y_1127_ = v___y_1634_;
v___y_1128_ = v_a_1644_;
v___y_1129_ = v___y_1638_;
v___y_1130_ = v___y_1640_;
v_a_1131_ = v_a_1674_;
goto v___jp_1123_;
}
}
else
{
lean_dec_ref(v___y_1641_);
lean_dec(v___y_1639_);
lean_dec(v___y_1636_);
lean_dec(v_n_1569_);
lean_dec(v_acc_964_);
lean_dec(v_goals_961_);
lean_dec_ref(v_next_960_);
lean_dec_ref(v_cfg_958_);
v___y_1124_ = v___y_1631_;
v___y_1125_ = v___x_1647_;
v___y_1126_ = v___y_1633_;
v___y_1127_ = v___y_1634_;
v___y_1128_ = v_a_1644_;
v___y_1129_ = v___y_1638_;
v___y_1130_ = v___y_1640_;
v_a_1131_ = v_a_1653_;
goto v___jp_1123_;
}
}
else
{
lean_dec_ref(v___y_1641_);
lean_dec(v___y_1639_);
lean_dec(v___y_1636_);
lean_dec(v_n_1569_);
lean_dec(v_acc_964_);
lean_dec(v_goals_961_);
lean_dec_ref(v_next_960_);
lean_dec_ref(v_cfg_958_);
v___y_1124_ = v___y_1631_;
v___y_1125_ = v___x_1647_;
v___y_1126_ = v___y_1633_;
v___y_1127_ = v___y_1634_;
v___y_1128_ = v_a_1644_;
v___y_1129_ = v___y_1638_;
v___y_1130_ = v___y_1640_;
v_a_1131_ = v_a_1653_;
goto v___jp_1123_;
}
}
}
else
{
lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; uint8_t v___x_1679_; 
lean_dec_ref(v___y_1641_);
lean_dec_ref(v___y_1635_);
v___x_1675_ = lean_nat_add(v_n_1569_, v_one_1568_);
lean_dec(v_n_1569_);
v___x_1676_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1676_, 0, v___y_1636_);
lean_ctor_set(v___x_1676_, 1, v_acc_964_);
v___x_1677_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_959_);
v___x_1678_ = l_Lean_Name_append(v___x_1677_, v_trace_959_);
v___x_1679_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_1642_, v___y_1640_, v___x_1678_);
lean_dec(v___x_1678_);
if (v___x_1679_ == 0)
{
lean_object* v___x_1680_; uint8_t v___x_1681_; 
v___x_1680_ = l_Lean_trace_profiler;
v___x_1681_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v___y_1640_, v___x_1680_);
if (v___x_1681_ == 0)
{
lean_object* v___x_1682_; 
lean_inc(v_trace_959_);
v___x_1682_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_958_, v_trace_959_, v_next_960_, v_goals_961_, v___x_1675_, v___y_1639_, v___x_1676_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
v___y_1144_ = v___y_1631_;
v___y_1145_ = v___x_1647_;
v___y_1146_ = v___y_1633_;
v___y_1147_ = v___y_1634_;
v___y_1148_ = v_a_1644_;
v___y_1149_ = v___y_1638_;
v___y_1150_ = v___y_1640_;
v___y_1151_ = v___x_1682_;
goto v___jp_1143_;
}
else
{
v___y_1363_ = v___x_1676_;
v___y_1364_ = v___y_1631_;
v___y_1365_ = v___x_1647_;
v___y_1366_ = v___y_1633_;
v___y_1367_ = v___y_1634_;
v___y_1368_ = v___x_1675_;
v___y_1369_ = v___x_1679_;
v___y_1370_ = v_a_1644_;
v___y_1371_ = v___y_1638_;
v___y_1372_ = v___y_1639_;
v___y_1373_ = v___y_1640_;
goto v___jp_1362_;
}
}
else
{
v___y_1363_ = v___x_1676_;
v___y_1364_ = v___y_1631_;
v___y_1365_ = v___x_1647_;
v___y_1366_ = v___y_1633_;
v___y_1367_ = v___y_1634_;
v___y_1368_ = v___x_1675_;
v___y_1369_ = v___x_1679_;
v___y_1370_ = v_a_1644_;
v___y_1371_ = v___y_1638_;
v___y_1372_ = v___y_1639_;
v___y_1373_ = v___y_1640_;
goto v___jp_1362_;
}
}
}
else
{
lean_object* v_a_1683_; 
lean_dec_ref(v___y_1641_);
lean_dec(v___y_1639_);
lean_dec(v___y_1636_);
lean_dec_ref(v___y_1635_);
lean_dec(v_n_1569_);
lean_dec(v_acc_964_);
lean_dec(v_goals_961_);
lean_dec_ref(v_next_960_);
lean_dec_ref(v_cfg_958_);
v_a_1683_ = lean_ctor_get(v___x_1648_, 0);
lean_inc(v_a_1683_);
lean_dec_ref_known(v___x_1648_, 1);
v___y_1124_ = v___y_1631_;
v___y_1125_ = v___x_1647_;
v___y_1126_ = v___y_1633_;
v___y_1127_ = v___y_1634_;
v___y_1128_ = v_a_1644_;
v___y_1129_ = v___y_1638_;
v___y_1130_ = v___y_1640_;
v_a_1131_ = v_a_1683_;
goto v___jp_1123_;
}
}
else
{
lean_object* v___x_1684_; lean_object* v___x_1685_; 
lean_dec_ref(v___y_1635_);
v___x_1684_ = lean_io_get_num_heartbeats();
lean_inc(v_a_968_);
lean_inc_ref(v_a_967_);
lean_inc(v_a_966_);
lean_inc_ref(v_a_965_);
lean_inc(v___y_1636_);
v___x_1685_ = lean_apply_6(v___y_1632_, v___y_1636_, v_a_965_, v_a_966_, v_a_967_, v_a_968_, lean_box(0));
if (lean_ptr_tag(v___x_1685_) == 0)
{
lean_object* v_a_1686_; uint8_t v___x_1687_; 
v_a_1686_ = lean_ctor_get(v___x_1685_, 0);
lean_inc(v_a_1686_);
lean_dec_ref_known(v___x_1685_, 1);
v___x_1687_ = lean_unbox(v_a_1686_);
lean_dec(v_a_1686_);
if (v___x_1687_ == 0)
{
lean_object* v___x_1688_; 
lean_inc_ref(v_next_960_);
lean_inc(v_a_968_);
lean_inc_ref(v_a_967_);
lean_inc(v_a_966_);
lean_inc_ref(v_a_965_);
lean_inc(v___y_1636_);
v___x_1688_ = lean_apply_7(v_next_960_, v___y_1636_, v___y_1637_, v_a_965_, v_a_966_, v_a_967_, v_a_968_, lean_box(0));
if (lean_ptr_tag(v___x_1688_) == 0)
{
lean_object* v_a_1689_; 
lean_dec_ref(v___y_1641_);
lean_dec(v___y_1639_);
lean_dec(v___y_1636_);
lean_dec(v_n_1569_);
lean_dec(v_acc_964_);
lean_dec(v_goals_961_);
lean_dec_ref(v_next_960_);
lean_dec_ref(v_cfg_958_);
v_a_1689_ = lean_ctor_get(v___x_1688_, 0);
lean_inc(v_a_1689_);
lean_dec_ref_known(v___x_1688_, 1);
v___y_1083_ = v___y_1631_;
v___y_1084_ = v___y_1633_;
v___y_1085_ = v___y_1634_;
v___y_1086_ = v_a_1644_;
v___y_1087_ = v___y_1638_;
v___y_1088_ = v___y_1640_;
v___y_1089_ = v___x_1684_;
v_a_1090_ = v_a_1689_;
goto v___jp_1082_;
}
else
{
lean_object* v_a_1690_; uint8_t v___x_1691_; 
v_a_1690_ = lean_ctor_get(v___x_1688_, 0);
lean_inc(v_a_1690_);
lean_dec_ref_known(v___x_1688_, 1);
v___x_1691_ = l_Lean_Exception_isInterrupt(v_a_1690_);
if (v___x_1691_ == 0)
{
uint8_t v___x_1692_; 
lean_inc(v_a_1690_);
v___x_1692_ = l_Lean_Exception_isRuntime(v_a_1690_);
if (v___x_1692_ == 0)
{
lean_object* v___x_1693_; 
lean_dec(v_a_1690_);
lean_inc(v_a_968_);
lean_inc_ref(v_a_967_);
lean_inc(v_a_966_);
lean_inc_ref(v_a_965_);
lean_inc(v___y_1636_);
v___x_1693_ = lean_apply_6(v___y_1641_, v___y_1636_, v_a_965_, v_a_966_, v_a_967_, v_a_968_, lean_box(0));
if (lean_ptr_tag(v___x_1693_) == 0)
{
lean_object* v_a_1694_; 
v_a_1694_ = lean_ctor_get(v___x_1693_, 0);
lean_inc(v_a_1694_);
lean_dec_ref_known(v___x_1693_, 1);
if (!lean_is_scalar(v_a_1694_))
{
lean_object* v_val_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; uint8_t v___x_1707_; 
lean_dec(v___y_1636_);
v_val_1703_ = lean_ctor_get(v_a_1694_, 0);
lean_inc(v_val_1703_);
lean_dec_ref_known(v_a_1694_, 1);
v___x_1704_ = l_List_appendTR___redArg(v_val_1703_, v___y_1639_);
v___x_1705_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_959_);
v___x_1706_ = l_Lean_Name_append(v___x_1705_, v_trace_959_);
v___x_1707_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_1642_, v___y_1640_, v___x_1706_);
lean_dec(v___x_1706_);
if (v___x_1707_ == 0)
{
lean_object* v___x_1708_; uint8_t v___x_1709_; 
v___x_1708_ = l_Lean_trace_profiler;
v___x_1709_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v___y_1640_, v___x_1708_);
if (v___x_1709_ == 0)
{
lean_object* v___x_1710_; 
lean_inc(v_trace_959_);
v___x_1710_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_958_, v_trace_959_, v_next_960_, v_goals_961_, v_n_1569_, v___x_1704_, v_acc_964_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
v___y_1093_ = v___y_1631_;
v___y_1094_ = v___y_1633_;
v___y_1095_ = v___y_1634_;
v___y_1096_ = v_a_1644_;
v___y_1097_ = v___y_1638_;
v___y_1098_ = v___y_1640_;
v___y_1099_ = v___x_1684_;
v___y_1100_ = v___x_1710_;
goto v___jp_1092_;
}
else
{
v___y_1571_ = v___y_1631_;
v___y_1572_ = v___x_1707_;
v___y_1573_ = v___x_1704_;
v___y_1574_ = v___y_1633_;
v___y_1575_ = v___y_1634_;
v___y_1576_ = v_a_1644_;
v___y_1577_ = v___y_1638_;
v___y_1578_ = v___y_1640_;
v___y_1579_ = v___x_1684_;
goto v___jp_1570_;
}
}
else
{
v___y_1571_ = v___y_1631_;
v___y_1572_ = v___x_1707_;
v___y_1573_ = v___x_1704_;
v___y_1574_ = v___y_1633_;
v___y_1575_ = v___y_1634_;
v___y_1576_ = v_a_1644_;
v___y_1577_ = v___y_1638_;
v___y_1578_ = v___y_1640_;
v___y_1579_ = v___x_1684_;
goto v___jp_1570_;
}
}
else
{
lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; uint8_t v___x_1699_; 
v___x_1695_ = lean_nat_add(v_n_1569_, v_one_1568_);
lean_dec(v_n_1569_);
v___x_1696_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1696_, 0, v___y_1636_);
lean_ctor_set(v___x_1696_, 1, v_acc_964_);
v___x_1697_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_959_);
v___x_1698_ = l_Lean_Name_append(v___x_1697_, v_trace_959_);
v___x_1699_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_1642_, v___y_1640_, v___x_1698_);
lean_dec(v___x_1698_);
if (v___x_1699_ == 0)
{
lean_object* v___x_1700_; uint8_t v___x_1701_; 
v___x_1700_ = l_Lean_trace_profiler;
v___x_1701_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v___y_1640_, v___x_1700_);
if (v___x_1701_ == 0)
{
lean_object* v___x_1702_; 
lean_inc(v_trace_959_);
v___x_1702_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_958_, v_trace_959_, v_next_960_, v_goals_961_, v___x_1695_, v___y_1639_, v___x_1696_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
v___y_1093_ = v___y_1631_;
v___y_1094_ = v___y_1633_;
v___y_1095_ = v___y_1634_;
v___y_1096_ = v_a_1644_;
v___y_1097_ = v___y_1638_;
v___y_1098_ = v___y_1640_;
v___y_1099_ = v___x_1684_;
v___y_1100_ = v___x_1702_;
goto v___jp_1092_;
}
else
{
v___y_1415_ = v___y_1631_;
v___y_1416_ = v___x_1696_;
v___y_1417_ = v___y_1633_;
v___y_1418_ = v___y_1634_;
v___y_1419_ = v___x_1699_;
v___y_1420_ = v___x_1695_;
v___y_1421_ = v_a_1644_;
v___y_1422_ = v___y_1638_;
v___y_1423_ = v___y_1639_;
v___y_1424_ = v___y_1640_;
v___y_1425_ = v___x_1684_;
goto v___jp_1414_;
}
}
else
{
v___y_1415_ = v___y_1631_;
v___y_1416_ = v___x_1696_;
v___y_1417_ = v___y_1633_;
v___y_1418_ = v___y_1634_;
v___y_1419_ = v___x_1699_;
v___y_1420_ = v___x_1695_;
v___y_1421_ = v_a_1644_;
v___y_1422_ = v___y_1638_;
v___y_1423_ = v___y_1639_;
v___y_1424_ = v___y_1640_;
v___y_1425_ = v___x_1684_;
goto v___jp_1414_;
}
}
}
else
{
lean_object* v_a_1711_; 
lean_dec(v___y_1639_);
lean_dec(v___y_1636_);
lean_dec(v_n_1569_);
lean_dec(v_acc_964_);
lean_dec(v_goals_961_);
lean_dec_ref(v_next_960_);
lean_dec_ref(v_cfg_958_);
v_a_1711_ = lean_ctor_get(v___x_1693_, 0);
lean_inc(v_a_1711_);
lean_dec_ref_known(v___x_1693_, 1);
v___y_1073_ = v___y_1631_;
v___y_1074_ = v___y_1633_;
v___y_1075_ = v___y_1634_;
v___y_1076_ = v_a_1644_;
v___y_1077_ = v___y_1638_;
v___y_1078_ = v___y_1640_;
v___y_1079_ = v___x_1684_;
v_a_1080_ = v_a_1711_;
goto v___jp_1072_;
}
}
else
{
lean_dec_ref(v___y_1641_);
lean_dec(v___y_1639_);
lean_dec(v___y_1636_);
lean_dec(v_n_1569_);
lean_dec(v_acc_964_);
lean_dec(v_goals_961_);
lean_dec_ref(v_next_960_);
lean_dec_ref(v_cfg_958_);
v___y_1073_ = v___y_1631_;
v___y_1074_ = v___y_1633_;
v___y_1075_ = v___y_1634_;
v___y_1076_ = v_a_1644_;
v___y_1077_ = v___y_1638_;
v___y_1078_ = v___y_1640_;
v___y_1079_ = v___x_1684_;
v_a_1080_ = v_a_1690_;
goto v___jp_1072_;
}
}
else
{
lean_dec_ref(v___y_1641_);
lean_dec(v___y_1639_);
lean_dec(v___y_1636_);
lean_dec(v_n_1569_);
lean_dec(v_acc_964_);
lean_dec(v_goals_961_);
lean_dec_ref(v_next_960_);
lean_dec_ref(v_cfg_958_);
v___y_1073_ = v___y_1631_;
v___y_1074_ = v___y_1633_;
v___y_1075_ = v___y_1634_;
v___y_1076_ = v_a_1644_;
v___y_1077_ = v___y_1638_;
v___y_1078_ = v___y_1640_;
v___y_1079_ = v___x_1684_;
v_a_1080_ = v_a_1690_;
goto v___jp_1072_;
}
}
}
else
{
lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; uint8_t v___x_1716_; 
lean_dec_ref(v___y_1641_);
lean_dec_ref(v___y_1637_);
v___x_1712_ = lean_nat_add(v_n_1569_, v_one_1568_);
lean_dec(v_n_1569_);
v___x_1713_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1713_, 0, v___y_1636_);
lean_ctor_set(v___x_1713_, 1, v_acc_964_);
v___x_1714_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_959_);
v___x_1715_ = l_Lean_Name_append(v___x_1714_, v_trace_959_);
v___x_1716_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_1642_, v___y_1640_, v___x_1715_);
lean_dec(v___x_1715_);
if (v___x_1716_ == 0)
{
lean_object* v___x_1717_; uint8_t v___x_1718_; 
v___x_1717_ = l_Lean_trace_profiler;
v___x_1718_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v___y_1640_, v___x_1717_);
if (v___x_1718_ == 0)
{
lean_object* v___x_1719_; 
lean_inc(v_trace_959_);
v___x_1719_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_958_, v_trace_959_, v_next_960_, v_goals_961_, v___x_1712_, v___y_1639_, v___x_1713_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
v___y_1093_ = v___y_1631_;
v___y_1094_ = v___y_1633_;
v___y_1095_ = v___y_1634_;
v___y_1096_ = v_a_1644_;
v___y_1097_ = v___y_1638_;
v___y_1098_ = v___y_1640_;
v___y_1099_ = v___x_1684_;
v___y_1100_ = v___x_1719_;
goto v___jp_1092_;
}
else
{
v___y_1467_ = v___y_1631_;
v___y_1468_ = v___y_1633_;
v___y_1469_ = v___y_1634_;
v___y_1470_ = v___x_1713_;
v___y_1471_ = v_a_1644_;
v___y_1472_ = v___x_1712_;
v___y_1473_ = v___y_1638_;
v___y_1474_ = v___y_1639_;
v___y_1475_ = v___y_1640_;
v___y_1476_ = v___x_1716_;
v___y_1477_ = v___x_1684_;
goto v___jp_1466_;
}
}
else
{
v___y_1467_ = v___y_1631_;
v___y_1468_ = v___y_1633_;
v___y_1469_ = v___y_1634_;
v___y_1470_ = v___x_1713_;
v___y_1471_ = v_a_1644_;
v___y_1472_ = v___x_1712_;
v___y_1473_ = v___y_1638_;
v___y_1474_ = v___y_1639_;
v___y_1475_ = v___y_1640_;
v___y_1476_ = v___x_1716_;
v___y_1477_ = v___x_1684_;
goto v___jp_1466_;
}
}
}
else
{
lean_object* v_a_1720_; 
lean_dec_ref(v___y_1641_);
lean_dec(v___y_1639_);
lean_dec_ref(v___y_1637_);
lean_dec(v___y_1636_);
lean_dec(v_n_1569_);
lean_dec(v_acc_964_);
lean_dec(v_goals_961_);
lean_dec_ref(v_next_960_);
lean_dec_ref(v_cfg_958_);
v_a_1720_ = lean_ctor_get(v___x_1685_, 0);
lean_inc(v_a_1720_);
lean_dec_ref_known(v___x_1685_, 1);
v___y_1073_ = v___y_1631_;
v___y_1074_ = v___y_1633_;
v___y_1075_ = v___y_1634_;
v___y_1076_ = v_a_1644_;
v___y_1077_ = v___y_1638_;
v___y_1078_ = v___y_1640_;
v___y_1079_ = v___x_1684_;
v_a_1080_ = v_a_1720_;
goto v___jp_1072_;
}
}
}
v___jp_1721_:
{
if (!lean_is_scalar(v_a_1722_))
{
lean_object* v_val_1968_; 
lean_dec(v_curr_963_);
v_val_1968_ = lean_ctor_get(v_a_1722_, 0);
lean_inc(v_val_1968_);
lean_dec_ref_known(v_a_1722_, 1);
v_n_962_ = v_n_1569_;
v_curr_963_ = v_val_1968_;
goto _start;
}
else
{
if (!lean_is_scalar(v_curr_963_))
{
lean_object* v_head_1736_; lean_object* v_tail_1737_; lean_object* v___x_1739_; uint8_t v_isShared_1740_; uint8_t v_isSharedCheck_1967_; 
v_head_1736_ = lean_ctor_get(v_curr_963_, 0);
v_tail_1737_ = lean_ctor_get(v_curr_963_, 1);
v_isSharedCheck_1967_ = !lean_is_exclusive(v_curr_963_);
if (v_isSharedCheck_1967_ == 0)
{
v___x_1739_ = v_curr_963_;
v_isShared_1740_ = v_isSharedCheck_1967_;
goto v_resetjp_1738_;
}
else
{
lean_inc(v_tail_1737_);
lean_inc(v_head_1736_);
lean_dec(v_curr_963_);
v___x_1739_ = lean_box(0);
v_isShared_1740_ = v_isSharedCheck_1967_;
goto v_resetjp_1738_;
}
v_resetjp_1738_:
{
lean_object* v___f_1741_; lean_object* v___f_1742_; lean_object* v___f_1743_; lean_object* v___x_1744_; lean_object* v_a_1745_; uint8_t v___x_1746_; uint8_t v___x_1747_; 
lean_inc(v_acc_964_);
lean_inc(v_n_1569_);
lean_inc(v_goals_961_);
lean_inc_ref(v_next_960_);
lean_inc(v_trace_959_);
lean_inc_ref(v_cfg_958_);
lean_inc(v_tail_1737_);
v___f_1741_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__8___boxed), 13, 7);
lean_closure_set(v___f_1741_, 0, v_tail_1737_);
lean_closure_set(v___f_1741_, 1, v_cfg_958_);
lean_closure_set(v___f_1741_, 2, v_trace_959_);
lean_closure_set(v___f_1741_, 3, v_next_960_);
lean_closure_set(v___f_1741_, 4, v_goals_961_);
lean_closure_set(v___f_1741_, 5, v_n_1569_);
lean_closure_set(v___f_1741_, 6, v_acc_964_);
lean_inc_n(v_head_1736_, 2);
v___f_1742_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___boxed), 7, 1);
lean_closure_set(v___f_1742_, 0, v_head_1736_);
v___f_1743_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3___boxed), 7, 1);
lean_closure_set(v___f_1743_, 0, v_head_1736_);
v___x_1744_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___redArg(v_head_1736_, v_a_966_);
v_a_1745_ = lean_ctor_get(v___x_1744_, 0);
lean_inc(v_a_1745_);
lean_dec_ref(v___x_1744_);
v___x_1746_ = 1;
v___x_1747_ = lean_unbox(v_a_1745_);
lean_dec(v_a_1745_);
if (v___x_1747_ == 0)
{
lean_object* v_toCold_1748_; lean_object* v_options_1749_; uint8_t v_hasTrace_1750_; 
lean_dec_ref(v___f_1742_);
v_toCold_1748_ = lean_ctor_get(v_a_967_, 0);
v_options_1749_ = lean_ctor_get(v_toCold_1748_, 2);
v_hasTrace_1750_ = lean_ctor_get_uint8(v_options_1749_, sizeof(void*)*1);
if (v_hasTrace_1750_ == 0)
{
lean_object* v___x_1751_; 
lean_dec_ref(v___f_1743_);
lean_inc_ref(v_suspend_1159_);
lean_inc(v_a_968_);
lean_inc_ref(v_a_967_);
lean_inc(v_a_966_);
lean_inc_ref(v_a_965_);
lean_inc(v_head_1736_);
v___x_1751_ = lean_apply_6(v_suspend_1159_, v_head_1736_, v_a_965_, v_a_966_, v_a_967_, v_a_968_, lean_box(0));
if (lean_ptr_tag(v___x_1751_) == 0)
{
lean_object* v_a_1752_; uint8_t v___x_1753_; 
v_a_1752_ = lean_ctor_get(v___x_1751_, 0);
lean_inc(v_a_1752_);
lean_dec_ref_known(v___x_1751_, 1);
v___x_1753_ = lean_unbox(v_a_1752_);
lean_dec(v_a_1752_);
if (v___x_1753_ == 0)
{
lean_object* v___x_1754_; 
lean_inc_ref(v_next_960_);
lean_inc(v_a_968_);
lean_inc_ref(v_a_967_);
lean_inc(v_a_966_);
lean_inc_ref(v_a_965_);
lean_inc(v_head_1736_);
v___x_1754_ = lean_apply_7(v_next_960_, v_head_1736_, v___f_1741_, v_a_965_, v_a_966_, v_a_967_, v_a_968_, lean_box(0));
if (lean_ptr_tag(v___x_1754_) == 0)
{
lean_del_object(v___x_1739_);
lean_dec(v_tail_1737_);
lean_dec(v_head_1736_);
lean_dec(v_n_1569_);
lean_dec(v_acc_964_);
lean_dec(v_goals_961_);
lean_dec_ref(v_next_960_);
lean_dec(v_trace_959_);
lean_dec_ref(v_cfg_958_);
return v___x_1754_;
}
else
{
lean_object* v_a_1755_; uint8_t v___x_1756_; 
v_a_1755_ = lean_ctor_get(v___x_1754_, 0);
lean_inc(v_a_1755_);
v___x_1756_ = l_Lean_Exception_isInterrupt(v_a_1755_);
if (v___x_1756_ == 0)
{
uint8_t v___x_1757_; 
v___x_1757_ = l_Lean_Exception_isRuntime(v_a_1755_);
if (v___x_1757_ == 0)
{
lean_object* v___x_1758_; 
lean_dec_ref_known(v___x_1754_, 1);
lean_inc_ref(v_discharge_1160_);
lean_inc(v_a_968_);
lean_inc_ref(v_a_967_);
lean_inc(v_a_966_);
lean_inc_ref(v_a_965_);
lean_inc(v_head_1736_);
v___x_1758_ = lean_apply_6(v_discharge_1160_, v_head_1736_, v_a_965_, v_a_966_, v_a_967_, v_a_968_, lean_box(0));
if (lean_ptr_tag(v___x_1758_) == 0)
{
lean_object* v_a_1759_; 
v_a_1759_ = lean_ctor_get(v___x_1758_, 0);
lean_inc(v_a_1759_);
lean_dec_ref_known(v___x_1758_, 1);
if (!lean_is_scalar(v_a_1759_))
{
lean_object* v_val_1765_; lean_object* v___x_1766_; 
lean_del_object(v___x_1739_);
lean_dec(v_head_1736_);
v_val_1765_ = lean_ctor_get(v_a_1759_, 0);
lean_inc(v_val_1765_);
lean_dec_ref_known(v_a_1759_, 1);
v___x_1766_ = l_List_appendTR___redArg(v_val_1765_, v_tail_1737_);
v_n_962_ = v_n_1569_;
v_curr_963_ = v___x_1766_;
goto _start;
}
else
{
lean_object* v___x_1760_; lean_object* v___x_1762_; 
v___x_1760_ = lean_nat_add(v_n_1569_, v_one_1568_);
lean_dec(v_n_1569_);
if (v_isShared_1740_ == 0)
{
lean_ctor_set(v___x_1739_, 1, v_acc_964_);
v___x_1762_ = v___x_1739_;
goto v_reusejp_1761_;
}
else
{
lean_object* v_reuseFailAlloc_1764_; 
v_reuseFailAlloc_1764_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1764_, 0, v_head_1736_);
lean_ctor_set(v_reuseFailAlloc_1764_, 1, v_acc_964_);
v___x_1762_ = v_reuseFailAlloc_1764_;
goto v_reusejp_1761_;
}
v_reusejp_1761_:
{
v_n_962_ = v___x_1760_;
v_curr_963_ = v_tail_1737_;
v_acc_964_ = v___x_1762_;
goto _start;
}
}
}
else
{
lean_object* v_a_1768_; lean_object* v___x_1770_; uint8_t v_isShared_1771_; uint8_t v_isSharedCheck_1775_; 
lean_del_object(v___x_1739_);
lean_dec(v_tail_1737_);
lean_dec(v_head_1736_);
lean_dec(v_n_1569_);
lean_dec(v_acc_964_);
lean_dec(v_goals_961_);
lean_dec_ref(v_next_960_);
lean_dec(v_trace_959_);
lean_dec_ref(v_cfg_958_);
v_a_1768_ = lean_ctor_get(v___x_1758_, 0);
v_isSharedCheck_1775_ = !lean_is_exclusive(v___x_1758_);
if (v_isSharedCheck_1775_ == 0)
{
v___x_1770_ = v___x_1758_;
v_isShared_1771_ = v_isSharedCheck_1775_;
goto v_resetjp_1769_;
}
else
{
lean_inc(v_a_1768_);
lean_dec(v___x_1758_);
v___x_1770_ = lean_box(0);
v_isShared_1771_ = v_isSharedCheck_1775_;
goto v_resetjp_1769_;
}
v_resetjp_1769_:
{
lean_object* v___x_1773_; 
if (v_isShared_1771_ == 0)
{
v___x_1773_ = v___x_1770_;
goto v_reusejp_1772_;
}
else
{
lean_object* v_reuseFailAlloc_1774_; 
v_reuseFailAlloc_1774_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1774_, 0, v_a_1768_);
v___x_1773_ = v_reuseFailAlloc_1774_;
goto v_reusejp_1772_;
}
v_reusejp_1772_:
{
return v___x_1773_;
}
}
}
}
else
{
lean_del_object(v___x_1739_);
lean_dec(v_tail_1737_);
lean_dec(v_head_1736_);
lean_dec(v_n_1569_);
lean_dec(v_acc_964_);
lean_dec(v_goals_961_);
lean_dec_ref(v_next_960_);
lean_dec(v_trace_959_);
lean_dec_ref(v_cfg_958_);
return v___x_1754_;
}
}
else
{
lean_dec(v_a_1755_);
lean_del_object(v___x_1739_);
lean_dec(v_tail_1737_);
lean_dec(v_head_1736_);
lean_dec(v_n_1569_);
lean_dec(v_acc_964_);
lean_dec(v_goals_961_);
lean_dec_ref(v_next_960_);
lean_dec(v_trace_959_);
lean_dec_ref(v_cfg_958_);
return v___x_1754_;
}
}
}
else
{
lean_object* v___x_1776_; lean_object* v___x_1778_; 
lean_dec_ref(v___f_1741_);
v___x_1776_ = lean_nat_add(v_n_1569_, v_one_1568_);
lean_dec(v_n_1569_);
if (v_isShared_1740_ == 0)
{
lean_ctor_set(v___x_1739_, 1, v_acc_964_);
v___x_1778_ = v___x_1739_;
goto v_reusejp_1777_;
}
else
{
lean_object* v_reuseFailAlloc_1780_; 
v_reuseFailAlloc_1780_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1780_, 0, v_head_1736_);
lean_ctor_set(v_reuseFailAlloc_1780_, 1, v_acc_964_);
v___x_1778_ = v_reuseFailAlloc_1780_;
goto v_reusejp_1777_;
}
v_reusejp_1777_:
{
v_n_962_ = v___x_1776_;
v_curr_963_ = v_tail_1737_;
v_acc_964_ = v___x_1778_;
goto _start;
}
}
}
else
{
lean_object* v_a_1781_; lean_object* v___x_1783_; uint8_t v_isShared_1784_; uint8_t v_isSharedCheck_1788_; 
lean_dec_ref(v___f_1741_);
lean_del_object(v___x_1739_);
lean_dec(v_tail_1737_);
lean_dec(v_head_1736_);
lean_dec(v_n_1569_);
lean_dec(v_acc_964_);
lean_dec(v_goals_961_);
lean_dec_ref(v_next_960_);
lean_dec(v_trace_959_);
lean_dec_ref(v_cfg_958_);
v_a_1781_ = lean_ctor_get(v___x_1751_, 0);
v_isSharedCheck_1788_ = !lean_is_exclusive(v___x_1751_);
if (v_isSharedCheck_1788_ == 0)
{
v___x_1783_ = v___x_1751_;
v_isShared_1784_ = v_isSharedCheck_1788_;
goto v_resetjp_1782_;
}
else
{
lean_inc(v_a_1781_);
lean_dec(v___x_1751_);
v___x_1783_ = lean_box(0);
v_isShared_1784_ = v_isSharedCheck_1788_;
goto v_resetjp_1782_;
}
v_resetjp_1782_:
{
lean_object* v___x_1786_; 
if (v_isShared_1784_ == 0)
{
v___x_1786_ = v___x_1783_;
goto v_reusejp_1785_;
}
else
{
lean_object* v_reuseFailAlloc_1787_; 
v_reuseFailAlloc_1787_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1787_, 0, v_a_1781_);
v___x_1786_ = v_reuseFailAlloc_1787_;
goto v_reusejp_1785_;
}
v_reusejp_1785_:
{
return v___x_1786_;
}
}
}
}
else
{
lean_object* v_inheritedTraceOptions_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; uint8_t v___x_1793_; 
v_inheritedTraceOptions_1789_ = lean_ctor_get(v_toCold_1748_, 11);
v___x_1790_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__8));
v___x_1791_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_959_);
v___x_1792_ = l_Lean_Name_append(v___x_1791_, v_trace_959_);
v___x_1793_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1789_, v_options_1749_, v___x_1792_);
lean_dec(v___x_1792_);
if (v___x_1793_ == 0)
{
lean_object* v___x_1794_; uint8_t v___x_1795_; 
v___x_1794_ = l_Lean_trace_profiler;
v___x_1795_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_1749_, v___x_1794_);
if (v___x_1795_ == 0)
{
lean_object* v___x_1796_; 
lean_dec_ref(v___f_1743_);
lean_inc_ref(v_suspend_1159_);
lean_inc(v_a_968_);
lean_inc_ref(v_a_967_);
lean_inc(v_a_966_);
lean_inc_ref(v_a_965_);
lean_inc(v_head_1736_);
v___x_1796_ = lean_apply_6(v_suspend_1159_, v_head_1736_, v_a_965_, v_a_966_, v_a_967_, v_a_968_, lean_box(0));
if (lean_ptr_tag(v___x_1796_) == 0)
{
lean_object* v_a_1797_; uint8_t v___x_1798_; 
v_a_1797_ = lean_ctor_get(v___x_1796_, 0);
lean_inc(v_a_1797_);
lean_dec_ref_known(v___x_1796_, 1);
v___x_1798_ = lean_unbox(v_a_1797_);
lean_dec(v_a_1797_);
if (v___x_1798_ == 0)
{
lean_object* v___x_1799_; 
lean_inc_ref(v_next_960_);
lean_inc(v_a_968_);
lean_inc_ref(v_a_967_);
lean_inc(v_a_966_);
lean_inc_ref(v_a_965_);
lean_inc(v_head_1736_);
v___x_1799_ = lean_apply_7(v_next_960_, v_head_1736_, v___f_1741_, v_a_965_, v_a_966_, v_a_967_, v_a_968_, lean_box(0));
if (lean_ptr_tag(v___x_1799_) == 0)
{
lean_del_object(v___x_1739_);
lean_dec(v_tail_1737_);
lean_dec(v_head_1736_);
lean_dec(v_n_1569_);
lean_dec(v_acc_964_);
lean_dec(v_goals_961_);
lean_dec_ref(v_next_960_);
lean_dec(v_trace_959_);
lean_dec_ref(v_cfg_958_);
return v___x_1799_;
}
else
{
lean_object* v_a_1800_; uint8_t v___x_1801_; 
v_a_1800_ = lean_ctor_get(v___x_1799_, 0);
lean_inc(v_a_1800_);
v___x_1801_ = l_Lean_Exception_isInterrupt(v_a_1800_);
if (v___x_1801_ == 0)
{
uint8_t v___x_1802_; 
v___x_1802_ = l_Lean_Exception_isRuntime(v_a_1800_);
if (v___x_1802_ == 0)
{
lean_object* v___x_1803_; 
lean_dec_ref_known(v___x_1799_, 1);
lean_inc_ref(v_discharge_1160_);
lean_inc(v_a_968_);
lean_inc_ref(v_a_967_);
lean_inc(v_a_966_);
lean_inc_ref(v_a_965_);
lean_inc(v_head_1736_);
v___x_1803_ = lean_apply_6(v_discharge_1160_, v_head_1736_, v_a_965_, v_a_966_, v_a_967_, v_a_968_, lean_box(0));
if (lean_ptr_tag(v___x_1803_) == 0)
{
lean_object* v_a_1804_; 
v_a_1804_ = lean_ctor_get(v___x_1803_, 0);
lean_inc(v_a_1804_);
lean_dec_ref_known(v___x_1803_, 1);
if (!lean_is_scalar(v_a_1804_))
{
lean_object* v_val_1850_; lean_object* v___x_1851_; 
lean_del_object(v___x_1739_);
lean_dec(v_head_1736_);
v_val_1850_ = lean_ctor_get(v_a_1804_, 0);
lean_inc(v_val_1850_);
lean_dec_ref_known(v_a_1804_, 1);
v___x_1851_ = l_List_appendTR___redArg(v_val_1850_, v_tail_1737_);
if (v___x_1793_ == 0)
{
v_n_962_ = v_n_1569_;
v_curr_963_ = v___x_1851_;
goto _start;
}
else
{
lean_object* v___x_1853_; lean_object* v_a_1854_; lean_object* v___x_1855_; uint8_t v___x_1856_; 
v___x_1853_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_968_);
v_a_1854_ = lean_ctor_get(v___x_1853_, 0);
lean_inc(v_a_1854_);
lean_dec_ref(v___x_1853_);
v___x_1855_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1856_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_1749_, v___x_1855_);
if (v___x_1856_ == 0)
{
lean_object* v___x_1857_; lean_object* v___x_1858_; 
v___x_1857_ = lean_io_mono_nanos_now();
lean_inc(v_trace_959_);
v___x_1858_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_958_, v_trace_959_, v_next_960_, v_goals_961_, v_n_1569_, v___x_1851_, v_acc_964_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
if (lean_ptr_tag(v___x_1858_) == 0)
{
lean_object* v_a_1859_; lean_object* v___x_1861_; uint8_t v_isShared_1862_; uint8_t v_isSharedCheck_1866_; 
v_a_1859_ = lean_ctor_get(v___x_1858_, 0);
v_isSharedCheck_1866_ = !lean_is_exclusive(v___x_1858_);
if (v_isSharedCheck_1866_ == 0)
{
v___x_1861_ = v___x_1858_;
v_isShared_1862_ = v_isSharedCheck_1866_;
goto v_resetjp_1860_;
}
else
{
lean_inc(v_a_1859_);
lean_dec(v___x_1858_);
v___x_1861_ = lean_box(0);
v_isShared_1862_ = v_isSharedCheck_1866_;
goto v_resetjp_1860_;
}
v_resetjp_1860_:
{
lean_object* v___x_1864_; 
if (v_isShared_1862_ == 0)
{
lean_ctor_set_tag(v___x_1861_, 1);
v___x_1864_ = v___x_1861_;
goto v_reusejp_1863_;
}
else
{
lean_object* v_reuseFailAlloc_1865_; 
v_reuseFailAlloc_1865_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1865_, 0, v_a_1859_);
v___x_1864_ = v_reuseFailAlloc_1865_;
goto v_reusejp_1863_;
}
v_reusejp_1863_:
{
v___y_1205_ = v_a_1854_;
v___y_1206_ = v___x_1746_;
v___y_1207_ = v___x_1793_;
v___y_1208_ = v___x_1790_;
v___y_1209_ = v___x_1857_;
v___y_1210_ = v_options_1749_;
v_a_1211_ = v___x_1864_;
goto v___jp_1204_;
}
}
}
else
{
lean_object* v_a_1867_; lean_object* v___x_1869_; uint8_t v_isShared_1870_; uint8_t v_isSharedCheck_1874_; 
v_a_1867_ = lean_ctor_get(v___x_1858_, 0);
v_isSharedCheck_1874_ = !lean_is_exclusive(v___x_1858_);
if (v_isSharedCheck_1874_ == 0)
{
v___x_1869_ = v___x_1858_;
v_isShared_1870_ = v_isSharedCheck_1874_;
goto v_resetjp_1868_;
}
else
{
lean_inc(v_a_1867_);
lean_dec(v___x_1858_);
v___x_1869_ = lean_box(0);
v_isShared_1870_ = v_isSharedCheck_1874_;
goto v_resetjp_1868_;
}
v_resetjp_1868_:
{
lean_object* v___x_1872_; 
if (v_isShared_1870_ == 0)
{
lean_ctor_set_tag(v___x_1869_, 0);
v___x_1872_ = v___x_1869_;
goto v_reusejp_1871_;
}
else
{
lean_object* v_reuseFailAlloc_1873_; 
v_reuseFailAlloc_1873_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1873_, 0, v_a_1867_);
v___x_1872_ = v_reuseFailAlloc_1873_;
goto v_reusejp_1871_;
}
v_reusejp_1871_:
{
v___y_1205_ = v_a_1854_;
v___y_1206_ = v___x_1746_;
v___y_1207_ = v___x_1793_;
v___y_1208_ = v___x_1790_;
v___y_1209_ = v___x_1857_;
v___y_1210_ = v_options_1749_;
v_a_1211_ = v___x_1872_;
goto v___jp_1204_;
}
}
}
}
else
{
lean_object* v___x_1875_; lean_object* v___x_1876_; 
v___x_1875_ = lean_io_get_num_heartbeats();
lean_inc(v_trace_959_);
v___x_1876_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_958_, v_trace_959_, v_next_960_, v_goals_961_, v_n_1569_, v___x_1851_, v_acc_964_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
if (lean_ptr_tag(v___x_1876_) == 0)
{
lean_object* v_a_1877_; lean_object* v___x_1879_; uint8_t v_isShared_1880_; uint8_t v_isSharedCheck_1884_; 
v_a_1877_ = lean_ctor_get(v___x_1876_, 0);
v_isSharedCheck_1884_ = !lean_is_exclusive(v___x_1876_);
if (v_isSharedCheck_1884_ == 0)
{
v___x_1879_ = v___x_1876_;
v_isShared_1880_ = v_isSharedCheck_1884_;
goto v_resetjp_1878_;
}
else
{
lean_inc(v_a_1877_);
lean_dec(v___x_1876_);
v___x_1879_ = lean_box(0);
v_isShared_1880_ = v_isSharedCheck_1884_;
goto v_resetjp_1878_;
}
v_resetjp_1878_:
{
lean_object* v___x_1882_; 
if (v_isShared_1880_ == 0)
{
lean_ctor_set_tag(v___x_1879_, 1);
v___x_1882_ = v___x_1879_;
goto v_reusejp_1881_;
}
else
{
lean_object* v_reuseFailAlloc_1883_; 
v_reuseFailAlloc_1883_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1883_, 0, v_a_1877_);
v___x_1882_ = v_reuseFailAlloc_1883_;
goto v_reusejp_1881_;
}
v_reusejp_1881_:
{
v___y_1224_ = v_a_1854_;
v___y_1225_ = v___x_1746_;
v___y_1226_ = v___x_1793_;
v___y_1227_ = v___x_1790_;
v___y_1228_ = v___x_1875_;
v___y_1229_ = v_options_1749_;
v_a_1230_ = v___x_1882_;
goto v___jp_1223_;
}
}
}
else
{
lean_object* v_a_1885_; lean_object* v___x_1887_; uint8_t v_isShared_1888_; uint8_t v_isSharedCheck_1892_; 
v_a_1885_ = lean_ctor_get(v___x_1876_, 0);
v_isSharedCheck_1892_ = !lean_is_exclusive(v___x_1876_);
if (v_isSharedCheck_1892_ == 0)
{
v___x_1887_ = v___x_1876_;
v_isShared_1888_ = v_isSharedCheck_1892_;
goto v_resetjp_1886_;
}
else
{
lean_inc(v_a_1885_);
lean_dec(v___x_1876_);
v___x_1887_ = lean_box(0);
v_isShared_1888_ = v_isSharedCheck_1892_;
goto v_resetjp_1886_;
}
v_resetjp_1886_:
{
lean_object* v___x_1890_; 
if (v_isShared_1888_ == 0)
{
lean_ctor_set_tag(v___x_1887_, 0);
v___x_1890_ = v___x_1887_;
goto v_reusejp_1889_;
}
else
{
lean_object* v_reuseFailAlloc_1891_; 
v_reuseFailAlloc_1891_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1891_, 0, v_a_1885_);
v___x_1890_ = v_reuseFailAlloc_1891_;
goto v_reusejp_1889_;
}
v_reusejp_1889_:
{
v___y_1224_ = v_a_1854_;
v___y_1225_ = v___x_1746_;
v___y_1226_ = v___x_1793_;
v___y_1227_ = v___x_1790_;
v___y_1228_ = v___x_1875_;
v___y_1229_ = v_options_1749_;
v_a_1230_ = v___x_1890_;
goto v___jp_1223_;
}
}
}
}
}
}
else
{
lean_object* v___x_1805_; lean_object* v___x_1807_; 
v___x_1805_ = lean_nat_add(v_n_1569_, v_one_1568_);
lean_dec(v_n_1569_);
if (v_isShared_1740_ == 0)
{
lean_ctor_set(v___x_1739_, 1, v_acc_964_);
v___x_1807_ = v___x_1739_;
goto v_reusejp_1806_;
}
else
{
lean_object* v_reuseFailAlloc_1849_; 
v_reuseFailAlloc_1849_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1849_, 0, v_head_1736_);
lean_ctor_set(v_reuseFailAlloc_1849_, 1, v_acc_964_);
v___x_1807_ = v_reuseFailAlloc_1849_;
goto v_reusejp_1806_;
}
v_reusejp_1806_:
{
if (v___x_1793_ == 0)
{
v_n_962_ = v___x_1805_;
v_curr_963_ = v_tail_1737_;
v_acc_964_ = v___x_1807_;
goto _start;
}
else
{
lean_object* v___x_1809_; lean_object* v_a_1810_; lean_object* v___x_1811_; uint8_t v___x_1812_; 
v___x_1809_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_968_);
v_a_1810_ = lean_ctor_get(v___x_1809_, 0);
lean_inc(v_a_1810_);
lean_dec_ref(v___x_1809_);
v___x_1811_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1812_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_1749_, v___x_1811_);
if (v___x_1812_ == 0)
{
lean_object* v___x_1813_; lean_object* v___x_1814_; 
v___x_1813_ = lean_io_mono_nanos_now();
lean_inc(v_trace_959_);
v___x_1814_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_958_, v_trace_959_, v_next_960_, v_goals_961_, v___x_1805_, v_tail_1737_, v___x_1807_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
if (lean_ptr_tag(v___x_1814_) == 0)
{
lean_object* v_a_1815_; lean_object* v___x_1817_; uint8_t v_isShared_1818_; uint8_t v_isSharedCheck_1822_; 
v_a_1815_ = lean_ctor_get(v___x_1814_, 0);
v_isSharedCheck_1822_ = !lean_is_exclusive(v___x_1814_);
if (v_isSharedCheck_1822_ == 0)
{
v___x_1817_ = v___x_1814_;
v_isShared_1818_ = v_isSharedCheck_1822_;
goto v_resetjp_1816_;
}
else
{
lean_inc(v_a_1815_);
lean_dec(v___x_1814_);
v___x_1817_ = lean_box(0);
v_isShared_1818_ = v_isSharedCheck_1822_;
goto v_resetjp_1816_;
}
v_resetjp_1816_:
{
lean_object* v___x_1820_; 
if (v_isShared_1818_ == 0)
{
lean_ctor_set_tag(v___x_1817_, 1);
v___x_1820_ = v___x_1817_;
goto v_reusejp_1819_;
}
else
{
lean_object* v_reuseFailAlloc_1821_; 
v_reuseFailAlloc_1821_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1821_, 0, v_a_1815_);
v___x_1820_ = v_reuseFailAlloc_1821_;
goto v_reusejp_1819_;
}
v_reusejp_1819_:
{
v___y_1515_ = v___x_1746_;
v___y_1516_ = v___x_1790_;
v___y_1517_ = v_a_1810_;
v___y_1518_ = v___x_1793_;
v___y_1519_ = v___x_1813_;
v___y_1520_ = v_options_1749_;
v_a_1521_ = v___x_1820_;
goto v___jp_1514_;
}
}
}
else
{
lean_object* v_a_1823_; lean_object* v___x_1825_; uint8_t v_isShared_1826_; uint8_t v_isSharedCheck_1830_; 
v_a_1823_ = lean_ctor_get(v___x_1814_, 0);
v_isSharedCheck_1830_ = !lean_is_exclusive(v___x_1814_);
if (v_isSharedCheck_1830_ == 0)
{
v___x_1825_ = v___x_1814_;
v_isShared_1826_ = v_isSharedCheck_1830_;
goto v_resetjp_1824_;
}
else
{
lean_inc(v_a_1823_);
lean_dec(v___x_1814_);
v___x_1825_ = lean_box(0);
v_isShared_1826_ = v_isSharedCheck_1830_;
goto v_resetjp_1824_;
}
v_resetjp_1824_:
{
lean_object* v___x_1828_; 
if (v_isShared_1826_ == 0)
{
lean_ctor_set_tag(v___x_1825_, 0);
v___x_1828_ = v___x_1825_;
goto v_reusejp_1827_;
}
else
{
lean_object* v_reuseFailAlloc_1829_; 
v_reuseFailAlloc_1829_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1829_, 0, v_a_1823_);
v___x_1828_ = v_reuseFailAlloc_1829_;
goto v_reusejp_1827_;
}
v_reusejp_1827_:
{
v___y_1515_ = v___x_1746_;
v___y_1516_ = v___x_1790_;
v___y_1517_ = v_a_1810_;
v___y_1518_ = v___x_1793_;
v___y_1519_ = v___x_1813_;
v___y_1520_ = v_options_1749_;
v_a_1521_ = v___x_1828_;
goto v___jp_1514_;
}
}
}
}
else
{
lean_object* v___x_1831_; lean_object* v___x_1832_; 
v___x_1831_ = lean_io_get_num_heartbeats();
lean_inc(v_trace_959_);
v___x_1832_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_958_, v_trace_959_, v_next_960_, v_goals_961_, v___x_1805_, v_tail_1737_, v___x_1807_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
if (lean_ptr_tag(v___x_1832_) == 0)
{
lean_object* v_a_1833_; lean_object* v___x_1835_; uint8_t v_isShared_1836_; uint8_t v_isSharedCheck_1840_; 
v_a_1833_ = lean_ctor_get(v___x_1832_, 0);
v_isSharedCheck_1840_ = !lean_is_exclusive(v___x_1832_);
if (v_isSharedCheck_1840_ == 0)
{
v___x_1835_ = v___x_1832_;
v_isShared_1836_ = v_isSharedCheck_1840_;
goto v_resetjp_1834_;
}
else
{
lean_inc(v_a_1833_);
lean_dec(v___x_1832_);
v___x_1835_ = lean_box(0);
v_isShared_1836_ = v_isSharedCheck_1840_;
goto v_resetjp_1834_;
}
v_resetjp_1834_:
{
lean_object* v___x_1838_; 
if (v_isShared_1836_ == 0)
{
lean_ctor_set_tag(v___x_1835_, 1);
v___x_1838_ = v___x_1835_;
goto v_reusejp_1837_;
}
else
{
lean_object* v_reuseFailAlloc_1839_; 
v_reuseFailAlloc_1839_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1839_, 0, v_a_1833_);
v___x_1838_ = v_reuseFailAlloc_1839_;
goto v_reusejp_1837_;
}
v_reusejp_1837_:
{
v___y_1499_ = v___x_1746_;
v___y_1500_ = v___x_1831_;
v___y_1501_ = v___x_1790_;
v___y_1502_ = v_a_1810_;
v___y_1503_ = v___x_1793_;
v___y_1504_ = v_options_1749_;
v_a_1505_ = v___x_1838_;
goto v___jp_1498_;
}
}
}
else
{
lean_object* v_a_1841_; lean_object* v___x_1843_; uint8_t v_isShared_1844_; uint8_t v_isSharedCheck_1848_; 
v_a_1841_ = lean_ctor_get(v___x_1832_, 0);
v_isSharedCheck_1848_ = !lean_is_exclusive(v___x_1832_);
if (v_isSharedCheck_1848_ == 0)
{
v___x_1843_ = v___x_1832_;
v_isShared_1844_ = v_isSharedCheck_1848_;
goto v_resetjp_1842_;
}
else
{
lean_inc(v_a_1841_);
lean_dec(v___x_1832_);
v___x_1843_ = lean_box(0);
v_isShared_1844_ = v_isSharedCheck_1848_;
goto v_resetjp_1842_;
}
v_resetjp_1842_:
{
lean_object* v___x_1846_; 
if (v_isShared_1844_ == 0)
{
lean_ctor_set_tag(v___x_1843_, 0);
v___x_1846_ = v___x_1843_;
goto v_reusejp_1845_;
}
else
{
lean_object* v_reuseFailAlloc_1847_; 
v_reuseFailAlloc_1847_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1847_, 0, v_a_1841_);
v___x_1846_ = v_reuseFailAlloc_1847_;
goto v_reusejp_1845_;
}
v_reusejp_1845_:
{
v___y_1499_ = v___x_1746_;
v___y_1500_ = v___x_1831_;
v___y_1501_ = v___x_1790_;
v___y_1502_ = v_a_1810_;
v___y_1503_ = v___x_1793_;
v___y_1504_ = v_options_1749_;
v_a_1505_ = v___x_1846_;
goto v___jp_1498_;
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
lean_object* v_a_1893_; lean_object* v___x_1895_; uint8_t v_isShared_1896_; uint8_t v_isSharedCheck_1900_; 
lean_del_object(v___x_1739_);
lean_dec(v_tail_1737_);
lean_dec(v_head_1736_);
lean_dec(v_n_1569_);
lean_dec(v_acc_964_);
lean_dec(v_goals_961_);
lean_dec_ref(v_next_960_);
lean_dec(v_trace_959_);
lean_dec_ref(v_cfg_958_);
v_a_1893_ = lean_ctor_get(v___x_1803_, 0);
v_isSharedCheck_1900_ = !lean_is_exclusive(v___x_1803_);
if (v_isSharedCheck_1900_ == 0)
{
v___x_1895_ = v___x_1803_;
v_isShared_1896_ = v_isSharedCheck_1900_;
goto v_resetjp_1894_;
}
else
{
lean_inc(v_a_1893_);
lean_dec(v___x_1803_);
v___x_1895_ = lean_box(0);
v_isShared_1896_ = v_isSharedCheck_1900_;
goto v_resetjp_1894_;
}
v_resetjp_1894_:
{
lean_object* v___x_1898_; 
if (v_isShared_1896_ == 0)
{
v___x_1898_ = v___x_1895_;
goto v_reusejp_1897_;
}
else
{
lean_object* v_reuseFailAlloc_1899_; 
v_reuseFailAlloc_1899_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1899_, 0, v_a_1893_);
v___x_1898_ = v_reuseFailAlloc_1899_;
goto v_reusejp_1897_;
}
v_reusejp_1897_:
{
return v___x_1898_;
}
}
}
}
else
{
lean_del_object(v___x_1739_);
lean_dec(v_tail_1737_);
lean_dec(v_head_1736_);
lean_dec(v_n_1569_);
lean_dec(v_acc_964_);
lean_dec(v_goals_961_);
lean_dec_ref(v_next_960_);
lean_dec(v_trace_959_);
lean_dec_ref(v_cfg_958_);
return v___x_1799_;
}
}
else
{
lean_dec(v_a_1800_);
lean_del_object(v___x_1739_);
lean_dec(v_tail_1737_);
lean_dec(v_head_1736_);
lean_dec(v_n_1569_);
lean_dec(v_acc_964_);
lean_dec(v_goals_961_);
lean_dec_ref(v_next_960_);
lean_dec(v_trace_959_);
lean_dec_ref(v_cfg_958_);
return v___x_1799_;
}
}
}
else
{
lean_object* v___x_1901_; lean_object* v___x_1903_; 
lean_dec_ref(v___f_1741_);
v___x_1901_ = lean_nat_add(v_n_1569_, v_one_1568_);
lean_dec(v_n_1569_);
if (v_isShared_1740_ == 0)
{
lean_ctor_set(v___x_1739_, 1, v_acc_964_);
v___x_1903_ = v___x_1739_;
goto v_reusejp_1902_;
}
else
{
lean_object* v_reuseFailAlloc_1945_; 
v_reuseFailAlloc_1945_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1945_, 0, v_head_1736_);
lean_ctor_set(v_reuseFailAlloc_1945_, 1, v_acc_964_);
v___x_1903_ = v_reuseFailAlloc_1945_;
goto v_reusejp_1902_;
}
v_reusejp_1902_:
{
if (v___x_1793_ == 0)
{
v_n_962_ = v___x_1901_;
v_curr_963_ = v_tail_1737_;
v_acc_964_ = v___x_1903_;
goto _start;
}
else
{
lean_object* v___x_1905_; lean_object* v_a_1906_; lean_object* v___x_1907_; uint8_t v___x_1908_; 
v___x_1905_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_968_);
v_a_1906_ = lean_ctor_get(v___x_1905_, 0);
lean_inc(v_a_1906_);
lean_dec_ref(v___x_1905_);
v___x_1907_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1908_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_1749_, v___x_1907_);
if (v___x_1908_ == 0)
{
lean_object* v___x_1909_; lean_object* v___x_1910_; 
v___x_1909_ = lean_io_mono_nanos_now();
lean_inc(v_trace_959_);
v___x_1910_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_958_, v_trace_959_, v_next_960_, v_goals_961_, v___x_1901_, v_tail_1737_, v___x_1903_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
if (lean_ptr_tag(v___x_1910_) == 0)
{
lean_object* v_a_1911_; lean_object* v___x_1913_; uint8_t v_isShared_1914_; uint8_t v_isSharedCheck_1918_; 
v_a_1911_ = lean_ctor_get(v___x_1910_, 0);
v_isSharedCheck_1918_ = !lean_is_exclusive(v___x_1910_);
if (v_isSharedCheck_1918_ == 0)
{
v___x_1913_ = v___x_1910_;
v_isShared_1914_ = v_isSharedCheck_1918_;
goto v_resetjp_1912_;
}
else
{
lean_inc(v_a_1911_);
lean_dec(v___x_1910_);
v___x_1913_ = lean_box(0);
v_isShared_1914_ = v_isSharedCheck_1918_;
goto v_resetjp_1912_;
}
v_resetjp_1912_:
{
lean_object* v___x_1916_; 
if (v_isShared_1914_ == 0)
{
lean_ctor_set_tag(v___x_1913_, 1);
v___x_1916_ = v___x_1913_;
goto v_reusejp_1915_;
}
else
{
lean_object* v_reuseFailAlloc_1917_; 
v_reuseFailAlloc_1917_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1917_, 0, v_a_1911_);
v___x_1916_ = v_reuseFailAlloc_1917_;
goto v_reusejp_1915_;
}
v_reusejp_1915_:
{
v___y_1534_ = v___x_1746_;
v___y_1535_ = v___x_1790_;
v___y_1536_ = v___x_1909_;
v___y_1537_ = v_a_1906_;
v___y_1538_ = v___x_1793_;
v___y_1539_ = v_options_1749_;
v_a_1540_ = v___x_1916_;
goto v___jp_1533_;
}
}
}
else
{
lean_object* v_a_1919_; lean_object* v___x_1921_; uint8_t v_isShared_1922_; uint8_t v_isSharedCheck_1926_; 
v_a_1919_ = lean_ctor_get(v___x_1910_, 0);
v_isSharedCheck_1926_ = !lean_is_exclusive(v___x_1910_);
if (v_isSharedCheck_1926_ == 0)
{
v___x_1921_ = v___x_1910_;
v_isShared_1922_ = v_isSharedCheck_1926_;
goto v_resetjp_1920_;
}
else
{
lean_inc(v_a_1919_);
lean_dec(v___x_1910_);
v___x_1921_ = lean_box(0);
v_isShared_1922_ = v_isSharedCheck_1926_;
goto v_resetjp_1920_;
}
v_resetjp_1920_:
{
lean_object* v___x_1924_; 
if (v_isShared_1922_ == 0)
{
lean_ctor_set_tag(v___x_1921_, 0);
v___x_1924_ = v___x_1921_;
goto v_reusejp_1923_;
}
else
{
lean_object* v_reuseFailAlloc_1925_; 
v_reuseFailAlloc_1925_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1925_, 0, v_a_1919_);
v___x_1924_ = v_reuseFailAlloc_1925_;
goto v_reusejp_1923_;
}
v_reusejp_1923_:
{
v___y_1534_ = v___x_1746_;
v___y_1535_ = v___x_1790_;
v___y_1536_ = v___x_1909_;
v___y_1537_ = v_a_1906_;
v___y_1538_ = v___x_1793_;
v___y_1539_ = v_options_1749_;
v_a_1540_ = v___x_1924_;
goto v___jp_1533_;
}
}
}
}
else
{
lean_object* v___x_1927_; lean_object* v___x_1928_; 
v___x_1927_ = lean_io_get_num_heartbeats();
lean_inc(v_trace_959_);
v___x_1928_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_958_, v_trace_959_, v_next_960_, v_goals_961_, v___x_1901_, v_tail_1737_, v___x_1903_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
if (lean_ptr_tag(v___x_1928_) == 0)
{
lean_object* v_a_1929_; lean_object* v___x_1931_; uint8_t v_isShared_1932_; uint8_t v_isSharedCheck_1936_; 
v_a_1929_ = lean_ctor_get(v___x_1928_, 0);
v_isSharedCheck_1936_ = !lean_is_exclusive(v___x_1928_);
if (v_isSharedCheck_1936_ == 0)
{
v___x_1931_ = v___x_1928_;
v_isShared_1932_ = v_isSharedCheck_1936_;
goto v_resetjp_1930_;
}
else
{
lean_inc(v_a_1929_);
lean_dec(v___x_1928_);
v___x_1931_ = lean_box(0);
v_isShared_1932_ = v_isSharedCheck_1936_;
goto v_resetjp_1930_;
}
v_resetjp_1930_:
{
lean_object* v___x_1934_; 
if (v_isShared_1932_ == 0)
{
lean_ctor_set_tag(v___x_1931_, 1);
v___x_1934_ = v___x_1931_;
goto v_reusejp_1933_;
}
else
{
lean_object* v_reuseFailAlloc_1935_; 
v_reuseFailAlloc_1935_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1935_, 0, v_a_1929_);
v___x_1934_ = v_reuseFailAlloc_1935_;
goto v_reusejp_1933_;
}
v_reusejp_1933_:
{
v___y_1553_ = v___x_1746_;
v___y_1554_ = v___x_1790_;
v___y_1555_ = v_a_1906_;
v___y_1556_ = v___x_1793_;
v___y_1557_ = v___x_1927_;
v___y_1558_ = v_options_1749_;
v_a_1559_ = v___x_1934_;
goto v___jp_1552_;
}
}
}
else
{
lean_object* v_a_1937_; lean_object* v___x_1939_; uint8_t v_isShared_1940_; uint8_t v_isSharedCheck_1944_; 
v_a_1937_ = lean_ctor_get(v___x_1928_, 0);
v_isSharedCheck_1944_ = !lean_is_exclusive(v___x_1928_);
if (v_isSharedCheck_1944_ == 0)
{
v___x_1939_ = v___x_1928_;
v_isShared_1940_ = v_isSharedCheck_1944_;
goto v_resetjp_1938_;
}
else
{
lean_inc(v_a_1937_);
lean_dec(v___x_1928_);
v___x_1939_ = lean_box(0);
v_isShared_1940_ = v_isSharedCheck_1944_;
goto v_resetjp_1938_;
}
v_resetjp_1938_:
{
lean_object* v___x_1942_; 
if (v_isShared_1940_ == 0)
{
lean_ctor_set_tag(v___x_1939_, 0);
v___x_1942_ = v___x_1939_;
goto v_reusejp_1941_;
}
else
{
lean_object* v_reuseFailAlloc_1943_; 
v_reuseFailAlloc_1943_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1943_, 0, v_a_1937_);
v___x_1942_ = v_reuseFailAlloc_1943_;
goto v_reusejp_1941_;
}
v_reusejp_1941_:
{
v___y_1553_ = v___x_1746_;
v___y_1554_ = v___x_1790_;
v___y_1555_ = v_a_1906_;
v___y_1556_ = v___x_1793_;
v___y_1557_ = v___x_1927_;
v___y_1558_ = v_options_1749_;
v_a_1559_ = v___x_1942_;
goto v___jp_1552_;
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
lean_object* v_a_1946_; lean_object* v___x_1948_; uint8_t v_isShared_1949_; uint8_t v_isSharedCheck_1953_; 
lean_dec_ref(v___f_1741_);
lean_del_object(v___x_1739_);
lean_dec(v_tail_1737_);
lean_dec(v_head_1736_);
lean_dec(v_n_1569_);
lean_dec(v_acc_964_);
lean_dec(v_goals_961_);
lean_dec_ref(v_next_960_);
lean_dec(v_trace_959_);
lean_dec_ref(v_cfg_958_);
v_a_1946_ = lean_ctor_get(v___x_1796_, 0);
v_isSharedCheck_1953_ = !lean_is_exclusive(v___x_1796_);
if (v_isSharedCheck_1953_ == 0)
{
v___x_1948_ = v___x_1796_;
v_isShared_1949_ = v_isSharedCheck_1953_;
goto v_resetjp_1947_;
}
else
{
lean_inc(v_a_1946_);
lean_dec(v___x_1796_);
v___x_1948_ = lean_box(0);
v_isShared_1949_ = v_isSharedCheck_1953_;
goto v_resetjp_1947_;
}
v_resetjp_1947_:
{
lean_object* v___x_1951_; 
if (v_isShared_1949_ == 0)
{
v___x_1951_ = v___x_1948_;
goto v_reusejp_1950_;
}
else
{
lean_object* v_reuseFailAlloc_1952_; 
v_reuseFailAlloc_1952_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1952_, 0, v_a_1946_);
v___x_1951_ = v_reuseFailAlloc_1952_;
goto v_reusejp_1950_;
}
v_reusejp_1950_:
{
return v___x_1951_;
}
}
}
}
else
{
lean_del_object(v___x_1739_);
lean_inc_ref(v_discharge_1160_);
lean_inc_ref(v___f_1741_);
lean_inc_ref(v_suspend_1159_);
v___y_1631_ = v___x_1746_;
v___y_1632_ = v_suspend_1159_;
v___y_1633_ = v___x_1793_;
v___y_1634_ = v___x_1790_;
v___y_1635_ = v___f_1741_;
v___y_1636_ = v_head_1736_;
v___y_1637_ = v___f_1741_;
v___y_1638_ = v___f_1743_;
v___y_1639_ = v_tail_1737_;
v___y_1640_ = v_options_1749_;
v___y_1641_ = v_discharge_1160_;
v___y_1642_ = v_inheritedTraceOptions_1789_;
goto v___jp_1630_;
}
}
else
{
lean_del_object(v___x_1739_);
lean_inc_ref(v_discharge_1160_);
lean_inc_ref(v___f_1741_);
lean_inc_ref(v_suspend_1159_);
v___y_1631_ = v___x_1746_;
v___y_1632_ = v_suspend_1159_;
v___y_1633_ = v___x_1793_;
v___y_1634_ = v___x_1790_;
v___y_1635_ = v___f_1741_;
v___y_1636_ = v_head_1736_;
v___y_1637_ = v___f_1741_;
v___y_1638_ = v___f_1743_;
v___y_1639_ = v_tail_1737_;
v___y_1640_ = v_options_1749_;
v___y_1641_ = v_discharge_1160_;
v___y_1642_ = v_inheritedTraceOptions_1789_;
goto v___jp_1630_;
}
}
}
else
{
lean_object* v_toCold_1954_; lean_object* v_options_1955_; lean_object* v_inheritedTraceOptions_1956_; uint8_t v_hasTrace_1957_; lean_object* v___x_1958_; 
lean_dec_ref(v___f_1743_);
lean_dec_ref(v___f_1741_);
lean_del_object(v___x_1739_);
lean_dec(v_head_1736_);
v_toCold_1954_ = lean_ctor_get(v_a_967_, 0);
v_options_1955_ = lean_ctor_get(v_toCold_1954_, 2);
v_inheritedTraceOptions_1956_ = lean_ctor_get(v_toCold_1954_, 11);
v_hasTrace_1957_ = lean_ctor_get_uint8(v_options_1955_, sizeof(void*)*1);
v___x_1958_ = lean_nat_add(v_n_1569_, v_one_1568_);
lean_dec(v_n_1569_);
if (v_hasTrace_1957_ == 0)
{
lean_dec_ref(v___f_1742_);
v_n_962_ = v___x_1958_;
v_curr_963_ = v_tail_1737_;
goto _start;
}
else
{
lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; uint8_t v___x_1963_; 
v___x_1960_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__8));
v___x_1961_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_959_);
v___x_1962_ = l_Lean_Name_append(v___x_1961_, v_trace_959_);
v___x_1963_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1956_, v_options_1955_, v___x_1962_);
lean_dec(v___x_1962_);
if (v___x_1963_ == 0)
{
lean_object* v___x_1964_; uint8_t v___x_1965_; 
v___x_1964_ = l_Lean_trace_profiler;
v___x_1965_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_1955_, v___x_1964_);
if (v___x_1965_ == 0)
{
lean_dec_ref(v___f_1742_);
v_n_962_ = v___x_1958_;
v_curr_963_ = v_tail_1737_;
goto _start;
}
else
{
v___y_1008_ = v___x_1746_;
v___y_1009_ = v___x_1960_;
v___y_1010_ = v___f_1742_;
v___y_1011_ = v_options_1955_;
v___y_1012_ = v_tail_1737_;
v___y_1013_ = v___x_1963_;
v___y_1014_ = v___x_1958_;
goto v___jp_1007_;
}
}
else
{
v___y_1008_ = v___x_1746_;
v___y_1009_ = v___x_1960_;
v___y_1010_ = v___f_1742_;
v___y_1011_ = v_options_1955_;
v___y_1012_ = v_tail_1737_;
v___y_1013_ = v___x_1963_;
v___y_1014_ = v___x_1958_;
goto v___jp_1007_;
}
}
}
}
}
else
{
lean_object* v_toCold_1723_; lean_object* v_options_1724_; lean_object* v_inheritedTraceOptions_1725_; uint8_t v_hasTrace_1726_; lean_object* v___x_1727_; 
lean_dec(v_n_1569_);
lean_dec(v_goals_961_);
lean_dec_ref(v_next_960_);
lean_dec_ref(v_cfg_958_);
v_toCold_1723_ = lean_ctor_get(v_a_967_, 0);
v_options_1724_ = lean_ctor_get(v_toCold_1723_, 2);
v_inheritedTraceOptions_1725_ = lean_ctor_get(v_toCold_1723_, 11);
v_hasTrace_1726_ = lean_ctor_get_uint8(v_options_1724_, sizeof(void*)*1);
v___x_1727_ = l_List_reverse___redArg(v_acc_964_);
if (v_hasTrace_1726_ == 0)
{
lean_object* v___x_1728_; 
lean_dec(v_trace_959_);
v___x_1728_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1728_, 0, v___x_1727_);
return v___x_1728_;
}
else
{
lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; uint8_t v___x_1732_; 
v___x_1729_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__8));
v___x_1730_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_959_);
v___x_1731_ = l_Lean_Name_append(v___x_1730_, v_trace_959_);
v___x_1732_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1725_, v_options_1724_, v___x_1731_);
lean_dec(v___x_1731_);
if (v___x_1732_ == 0)
{
lean_object* v___x_1733_; uint8_t v___x_1734_; 
v___x_1733_ = l_Lean_trace_profiler;
v___x_1734_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_1724_, v___x_1733_);
if (v___x_1734_ == 0)
{
lean_object* v___x_1735_; 
lean_dec(v_trace_959_);
v___x_1735_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1735_, 0, v___x_1727_);
return v___x_1735_;
}
else
{
v___y_1163_ = v_options_1724_;
v___y_1164_ = v___x_1732_;
v___y_1165_ = v___x_1729_;
v___y_1166_ = v___x_1727_;
v___y_1167_ = v_hasTrace_1726_;
goto v___jp_1162_;
}
}
else
{
v___y_1163_ = v_options_1724_;
v___y_1164_ = v___x_1732_;
v___y_1165_ = v___x_1729_;
v___y_1166_ = v___x_1727_;
v___y_1167_ = v_hasTrace_1726_;
goto v___jp_1162_;
}
}
}
}
}
v___jp_1970_:
{
if (lean_ptr_tag(v___y_1971_) == 0)
{
lean_object* v_a_1972_; 
v_a_1972_ = lean_ctor_get(v___y_1971_, 0);
lean_inc(v_a_1972_);
lean_dec_ref_known(v___y_1971_, 1);
v_a_1722_ = v_a_1972_;
goto v___jp_1721_;
}
else
{
lean_object* v_a_1973_; lean_object* v___x_1975_; uint8_t v_isShared_1976_; uint8_t v_isSharedCheck_1980_; 
lean_dec(v_n_1569_);
lean_dec(v_acc_964_);
lean_dec(v_curr_963_);
lean_dec(v_goals_961_);
lean_dec_ref(v_next_960_);
lean_dec(v_trace_959_);
lean_dec_ref(v_cfg_958_);
v_a_1973_ = lean_ctor_get(v___y_1971_, 0);
v_isSharedCheck_1980_ = !lean_is_exclusive(v___y_1971_);
if (v_isSharedCheck_1980_ == 0)
{
v___x_1975_ = v___y_1971_;
v_isShared_1976_ = v_isSharedCheck_1980_;
goto v_resetjp_1974_;
}
else
{
lean_inc(v_a_1973_);
lean_dec(v___y_1971_);
v___x_1975_ = lean_box(0);
v_isShared_1976_ = v_isSharedCheck_1980_;
goto v_resetjp_1974_;
}
v_resetjp_1974_:
{
lean_object* v___x_1978_; 
if (v_isShared_1976_ == 0)
{
v___x_1978_ = v___x_1975_;
goto v_reusejp_1977_;
}
else
{
lean_object* v_reuseFailAlloc_1979_; 
v_reuseFailAlloc_1979_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1979_, 0, v_a_1973_);
v___x_1978_ = v_reuseFailAlloc_1979_;
goto v_reusejp_1977_;
}
v_reusejp_1977_:
{
return v___x_1978_;
}
}
}
}
}
v___jp_970_:
{
lean_object* v___x_979_; double v___x_980_; double v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; 
v___x_979_ = lean_io_get_num_heartbeats();
v___x_980_ = lean_float_of_nat(v___y_973_);
lean_dec(v___y_973_);
v___x_981_ = lean_float_of_nat(v___x_979_);
lean_dec(v___x_979_);
v___x_982_ = lean_box_float(v___x_980_);
v___x_983_ = lean_box_float(v___x_981_);
v___x_984_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_984_, 0, v___x_982_);
lean_ctor_set(v___x_984_, 1, v___x_983_);
v___x_985_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_985_, 0, v_a_978_);
lean_ctor_set(v___x_985_, 1, v___x_984_);
lean_inc_ref(v___y_971_);
v___x_986_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_959_, v___y_972_, v___y_971_, v___y_975_, v___y_977_, v___y_976_, v___y_974_, v___x_985_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
return v___x_986_;
}
v___jp_987_:
{
lean_object* v___x_996_; double v___x_997_; double v___x_998_; double v___x_999_; double v___x_1000_; double v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; 
v___x_996_ = lean_io_mono_nanos_now();
v___x_997_ = lean_float_of_nat(v___y_990_);
lean_dec(v___y_990_);
v___x_998_ = lean_float_of_bits(4741671816366391296ULL);
v___x_999_ = lean_float_div(v___x_997_, v___x_998_);
v___x_1000_ = lean_float_of_nat(v___x_996_);
lean_dec(v___x_996_);
v___x_1001_ = lean_float_div(v___x_1000_, v___x_998_);
v___x_1002_ = lean_box_float(v___x_999_);
v___x_1003_ = lean_box_float(v___x_1001_);
v___x_1004_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1004_, 0, v___x_1002_);
lean_ctor_set(v___x_1004_, 1, v___x_1003_);
v___x_1005_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1005_, 0, v_a_995_);
lean_ctor_set(v___x_1005_, 1, v___x_1004_);
lean_inc_ref(v___y_988_);
v___x_1006_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_959_, v___y_989_, v___y_988_, v___y_992_, v___y_994_, v___y_993_, v___y_991_, v___x_1005_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
return v___x_1006_;
}
v___jp_1007_:
{
lean_object* v___x_1015_; lean_object* v_a_1016_; lean_object* v___x_1017_; uint8_t v___x_1018_; 
v___x_1015_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_968_);
v_a_1016_ = lean_ctor_get(v___x_1015_, 0);
lean_inc(v_a_1016_);
lean_dec_ref(v___x_1015_);
v___x_1017_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1018_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v___y_1011_, v___x_1017_);
if (v___x_1018_ == 0)
{
lean_object* v___x_1019_; lean_object* v___x_1020_; 
v___x_1019_ = lean_io_mono_nanos_now();
lean_inc(v_trace_959_);
v___x_1020_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_958_, v_trace_959_, v_next_960_, v_goals_961_, v___y_1014_, v___y_1012_, v_acc_964_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
if (lean_ptr_tag(v___x_1020_) == 0)
{
lean_object* v_a_1021_; lean_object* v___x_1023_; uint8_t v_isShared_1024_; uint8_t v_isSharedCheck_1028_; 
v_a_1021_ = lean_ctor_get(v___x_1020_, 0);
v_isSharedCheck_1028_ = !lean_is_exclusive(v___x_1020_);
if (v_isSharedCheck_1028_ == 0)
{
v___x_1023_ = v___x_1020_;
v_isShared_1024_ = v_isSharedCheck_1028_;
goto v_resetjp_1022_;
}
else
{
lean_inc(v_a_1021_);
lean_dec(v___x_1020_);
v___x_1023_ = lean_box(0);
v_isShared_1024_ = v_isSharedCheck_1028_;
goto v_resetjp_1022_;
}
v_resetjp_1022_:
{
lean_object* v___x_1026_; 
if (v_isShared_1024_ == 0)
{
lean_ctor_set_tag(v___x_1023_, 1);
v___x_1026_ = v___x_1023_;
goto v_reusejp_1025_;
}
else
{
lean_object* v_reuseFailAlloc_1027_; 
v_reuseFailAlloc_1027_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1027_, 0, v_a_1021_);
v___x_1026_ = v_reuseFailAlloc_1027_;
goto v_reusejp_1025_;
}
v_reusejp_1025_:
{
v___y_988_ = v___y_1009_;
v___y_989_ = v___y_1008_;
v___y_990_ = v___x_1019_;
v___y_991_ = v___y_1010_;
v___y_992_ = v___y_1011_;
v___y_993_ = v_a_1016_;
v___y_994_ = v___y_1013_;
v_a_995_ = v___x_1026_;
goto v___jp_987_;
}
}
}
else
{
lean_object* v_a_1029_; lean_object* v___x_1031_; uint8_t v_isShared_1032_; uint8_t v_isSharedCheck_1036_; 
v_a_1029_ = lean_ctor_get(v___x_1020_, 0);
v_isSharedCheck_1036_ = !lean_is_exclusive(v___x_1020_);
if (v_isSharedCheck_1036_ == 0)
{
v___x_1031_ = v___x_1020_;
v_isShared_1032_ = v_isSharedCheck_1036_;
goto v_resetjp_1030_;
}
else
{
lean_inc(v_a_1029_);
lean_dec(v___x_1020_);
v___x_1031_ = lean_box(0);
v_isShared_1032_ = v_isSharedCheck_1036_;
goto v_resetjp_1030_;
}
v_resetjp_1030_:
{
lean_object* v___x_1034_; 
if (v_isShared_1032_ == 0)
{
lean_ctor_set_tag(v___x_1031_, 0);
v___x_1034_ = v___x_1031_;
goto v_reusejp_1033_;
}
else
{
lean_object* v_reuseFailAlloc_1035_; 
v_reuseFailAlloc_1035_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1035_, 0, v_a_1029_);
v___x_1034_ = v_reuseFailAlloc_1035_;
goto v_reusejp_1033_;
}
v_reusejp_1033_:
{
v___y_988_ = v___y_1009_;
v___y_989_ = v___y_1008_;
v___y_990_ = v___x_1019_;
v___y_991_ = v___y_1010_;
v___y_992_ = v___y_1011_;
v___y_993_ = v_a_1016_;
v___y_994_ = v___y_1013_;
v_a_995_ = v___x_1034_;
goto v___jp_987_;
}
}
}
}
else
{
lean_object* v___x_1037_; lean_object* v___x_1038_; 
v___x_1037_ = lean_io_get_num_heartbeats();
lean_inc(v_trace_959_);
v___x_1038_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_958_, v_trace_959_, v_next_960_, v_goals_961_, v___y_1014_, v___y_1012_, v_acc_964_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
if (lean_ptr_tag(v___x_1038_) == 0)
{
lean_object* v_a_1039_; lean_object* v___x_1041_; uint8_t v_isShared_1042_; uint8_t v_isSharedCheck_1046_; 
v_a_1039_ = lean_ctor_get(v___x_1038_, 0);
v_isSharedCheck_1046_ = !lean_is_exclusive(v___x_1038_);
if (v_isSharedCheck_1046_ == 0)
{
v___x_1041_ = v___x_1038_;
v_isShared_1042_ = v_isSharedCheck_1046_;
goto v_resetjp_1040_;
}
else
{
lean_inc(v_a_1039_);
lean_dec(v___x_1038_);
v___x_1041_ = lean_box(0);
v_isShared_1042_ = v_isSharedCheck_1046_;
goto v_resetjp_1040_;
}
v_resetjp_1040_:
{
lean_object* v___x_1044_; 
if (v_isShared_1042_ == 0)
{
lean_ctor_set_tag(v___x_1041_, 1);
v___x_1044_ = v___x_1041_;
goto v_reusejp_1043_;
}
else
{
lean_object* v_reuseFailAlloc_1045_; 
v_reuseFailAlloc_1045_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1045_, 0, v_a_1039_);
v___x_1044_ = v_reuseFailAlloc_1045_;
goto v_reusejp_1043_;
}
v_reusejp_1043_:
{
v___y_971_ = v___y_1009_;
v___y_972_ = v___y_1008_;
v___y_973_ = v___x_1037_;
v___y_974_ = v___y_1010_;
v___y_975_ = v___y_1011_;
v___y_976_ = v_a_1016_;
v___y_977_ = v___y_1013_;
v_a_978_ = v___x_1044_;
goto v___jp_970_;
}
}
}
else
{
lean_object* v_a_1047_; lean_object* v___x_1049_; uint8_t v_isShared_1050_; uint8_t v_isSharedCheck_1054_; 
v_a_1047_ = lean_ctor_get(v___x_1038_, 0);
v_isSharedCheck_1054_ = !lean_is_exclusive(v___x_1038_);
if (v_isSharedCheck_1054_ == 0)
{
v___x_1049_ = v___x_1038_;
v_isShared_1050_ = v_isSharedCheck_1054_;
goto v_resetjp_1048_;
}
else
{
lean_inc(v_a_1047_);
lean_dec(v___x_1038_);
v___x_1049_ = lean_box(0);
v_isShared_1050_ = v_isSharedCheck_1054_;
goto v_resetjp_1048_;
}
v_resetjp_1048_:
{
lean_object* v___x_1052_; 
if (v_isShared_1050_ == 0)
{
lean_ctor_set_tag(v___x_1049_, 0);
v___x_1052_ = v___x_1049_;
goto v_reusejp_1051_;
}
else
{
lean_object* v_reuseFailAlloc_1053_; 
v_reuseFailAlloc_1053_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1053_, 0, v_a_1047_);
v___x_1052_ = v_reuseFailAlloc_1053_;
goto v_reusejp_1051_;
}
v_reusejp_1051_:
{
v___y_971_ = v___y_1009_;
v___y_972_ = v___y_1008_;
v___y_973_ = v___x_1037_;
v___y_974_ = v___y_1010_;
v___y_975_ = v___y_1011_;
v___y_976_ = v_a_1016_;
v___y_977_ = v___y_1013_;
v_a_978_ = v___x_1052_;
goto v___jp_970_;
}
}
}
}
}
v___jp_1055_:
{
lean_object* v___x_1064_; double v___x_1065_; double v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; 
v___x_1064_ = lean_io_get_num_heartbeats();
v___x_1065_ = lean_float_of_nat(v___y_1062_);
lean_dec(v___y_1062_);
v___x_1066_ = lean_float_of_nat(v___x_1064_);
lean_dec(v___x_1064_);
v___x_1067_ = lean_box_float(v___x_1065_);
v___x_1068_ = lean_box_float(v___x_1066_);
v___x_1069_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1069_, 0, v___x_1067_);
lean_ctor_set(v___x_1069_, 1, v___x_1068_);
v___x_1070_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1070_, 0, v_a_1063_);
lean_ctor_set(v___x_1070_, 1, v___x_1069_);
lean_inc_ref(v___y_1058_);
v___x_1071_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_959_, v___y_1056_, v___y_1058_, v___y_1061_, v___y_1057_, v___y_1059_, v___y_1060_, v___x_1070_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
return v___x_1071_;
}
v___jp_1072_:
{
lean_object* v___x_1081_; 
v___x_1081_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1081_, 0, v_a_1080_);
v___y_1056_ = v___y_1073_;
v___y_1057_ = v___y_1074_;
v___y_1058_ = v___y_1075_;
v___y_1059_ = v___y_1076_;
v___y_1060_ = v___y_1077_;
v___y_1061_ = v___y_1078_;
v___y_1062_ = v___y_1079_;
v_a_1063_ = v___x_1081_;
goto v___jp_1055_;
}
v___jp_1082_:
{
lean_object* v___x_1091_; 
v___x_1091_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1091_, 0, v_a_1090_);
v___y_1056_ = v___y_1083_;
v___y_1057_ = v___y_1084_;
v___y_1058_ = v___y_1085_;
v___y_1059_ = v___y_1086_;
v___y_1060_ = v___y_1087_;
v___y_1061_ = v___y_1088_;
v___y_1062_ = v___y_1089_;
v_a_1063_ = v___x_1091_;
goto v___jp_1055_;
}
v___jp_1092_:
{
if (lean_ptr_tag(v___y_1100_) == 0)
{
lean_object* v_a_1101_; 
v_a_1101_ = lean_ctor_get(v___y_1100_, 0);
lean_inc(v_a_1101_);
lean_dec_ref_known(v___y_1100_, 1);
v___y_1083_ = v___y_1093_;
v___y_1084_ = v___y_1094_;
v___y_1085_ = v___y_1095_;
v___y_1086_ = v___y_1096_;
v___y_1087_ = v___y_1097_;
v___y_1088_ = v___y_1098_;
v___y_1089_ = v___y_1099_;
v_a_1090_ = v_a_1101_;
goto v___jp_1082_;
}
else
{
lean_object* v_a_1102_; 
v_a_1102_ = lean_ctor_get(v___y_1100_, 0);
lean_inc(v_a_1102_);
lean_dec_ref_known(v___y_1100_, 1);
v___y_1073_ = v___y_1093_;
v___y_1074_ = v___y_1094_;
v___y_1075_ = v___y_1095_;
v___y_1076_ = v___y_1096_;
v___y_1077_ = v___y_1097_;
v___y_1078_ = v___y_1098_;
v___y_1079_ = v___y_1099_;
v_a_1080_ = v_a_1102_;
goto v___jp_1072_;
}
}
v___jp_1103_:
{
lean_object* v___x_1112_; double v___x_1113_; double v___x_1114_; double v___x_1115_; double v___x_1116_; double v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; 
v___x_1112_ = lean_io_mono_nanos_now();
v___x_1113_ = lean_float_of_nat(v___y_1105_);
lean_dec(v___y_1105_);
v___x_1114_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1115_ = lean_float_div(v___x_1113_, v___x_1114_);
v___x_1116_ = lean_float_of_nat(v___x_1112_);
lean_dec(v___x_1112_);
v___x_1117_ = lean_float_div(v___x_1116_, v___x_1114_);
v___x_1118_ = lean_box_float(v___x_1115_);
v___x_1119_ = lean_box_float(v___x_1117_);
v___x_1120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1120_, 0, v___x_1118_);
lean_ctor_set(v___x_1120_, 1, v___x_1119_);
v___x_1121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1121_, 0, v_a_1111_);
lean_ctor_set(v___x_1121_, 1, v___x_1120_);
lean_inc_ref(v___y_1107_);
v___x_1122_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_959_, v___y_1104_, v___y_1107_, v___y_1110_, v___y_1106_, v___y_1108_, v___y_1109_, v___x_1121_, v_a_965_, v_a_966_, v_a_967_, v_a_968_);
return v___x_1122_;
}
v___jp_1123_:
{
lean_object* v___x_1132_; 
v___x_1132_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1132_, 0, v_a_1131_);
v___y_1104_ = v___y_1124_;
v___y_1105_ = v___y_1125_;
v___y_1106_ = v___y_1126_;
v___y_1107_ = v___y_1127_;
v___y_1108_ = v___y_1128_;
v___y_1109_ = v___y_1129_;
v___y_1110_ = v___y_1130_;
v_a_1111_ = v___x_1132_;
goto v___jp_1103_;
}
v___jp_1133_:
{
lean_object* v___x_1142_; 
v___x_1142_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1142_, 0, v_a_1141_);
v___y_1104_ = v___y_1134_;
v___y_1105_ = v___y_1135_;
v___y_1106_ = v___y_1136_;
v___y_1107_ = v___y_1137_;
v___y_1108_ = v___y_1138_;
v___y_1109_ = v___y_1139_;
v___y_1110_ = v___y_1140_;
v_a_1111_ = v___x_1142_;
goto v___jp_1103_;
}
v___jp_1143_:
{
if (lean_ptr_tag(v___y_1151_) == 0)
{
lean_object* v_a_1152_; 
v_a_1152_ = lean_ctor_get(v___y_1151_, 0);
lean_inc(v_a_1152_);
lean_dec_ref_known(v___y_1151_, 1);
v___y_1134_ = v___y_1144_;
v___y_1135_ = v___y_1145_;
v___y_1136_ = v___y_1146_;
v___y_1137_ = v___y_1147_;
v___y_1138_ = v___y_1148_;
v___y_1139_ = v___y_1149_;
v___y_1140_ = v___y_1150_;
v_a_1141_ = v_a_1152_;
goto v___jp_1133_;
}
else
{
lean_object* v_a_1153_; 
v_a_1153_ = lean_ctor_get(v___y_1151_, 0);
lean_inc(v_a_1153_);
lean_dec_ref_known(v___y_1151_, 1);
v___y_1124_ = v___y_1144_;
v___y_1125_ = v___y_1145_;
v___y_1126_ = v___y_1146_;
v___y_1127_ = v___y_1147_;
v___y_1128_ = v___y_1148_;
v___y_1129_ = v___y_1149_;
v___y_1130_ = v___y_1150_;
v_a_1131_ = v_a_1153_;
goto v___jp_1123_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___boxed(lean_object* v_cfg_2049_, lean_object* v_trace_2050_, lean_object* v_next_2051_, lean_object* v_goals_2052_, lean_object* v_n_2053_, lean_object* v_curr_2054_, lean_object* v_acc_2055_, lean_object* v_a_2056_, lean_object* v_a_2057_, lean_object* v_a_2058_, lean_object* v_a_2059_, lean_object* v_a_2060_){
_start:
{
lean_object* v_res_2061_; 
v_res_2061_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_2049_, v_trace_2050_, v_next_2051_, v_goals_2052_, v_n_2053_, v_curr_2054_, v_acc_2055_, v_a_2056_, v_a_2057_, v_a_2058_, v_a_2059_);
lean_dec(v_a_2059_);
lean_dec_ref(v_a_2058_);
lean_dec(v_a_2057_);
lean_dec_ref(v_a_2056_);
return v_res_2061_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__8(lean_object* v_tail_2062_, lean_object* v_cfg_2063_, lean_object* v_trace_2064_, lean_object* v_next_2065_, lean_object* v_goals_2066_, lean_object* v_n_2067_, lean_object* v_acc_2068_, lean_object* v_r_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_){
_start:
{
lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; 
v___x_2075_ = l_List_appendTR___redArg(v_r_2069_, v_tail_2062_);
v___x_2076_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___boxed), 12, 7);
lean_closure_set(v___x_2076_, 0, v_cfg_2063_);
lean_closure_set(v___x_2076_, 1, v_trace_2064_);
lean_closure_set(v___x_2076_, 2, v_next_2065_);
lean_closure_set(v___x_2076_, 3, v_goals_2066_);
lean_closure_set(v___x_2076_, 4, v_n_2067_);
lean_closure_set(v___x_2076_, 5, v___x_2075_);
lean_closure_set(v___x_2076_, 6, v_acc_2068_);
v___x_2077_ = l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__4___redArg(v___x_2076_, v___y_2070_, v___y_2071_, v___y_2072_, v___y_2073_);
return v___x_2077_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0(lean_object* v_00_u03b1_2078_, lean_object* v_msg_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_){
_start:
{
lean_object* v___x_2085_; 
v___x_2085_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v_msg_2079_, v___y_2080_, v___y_2081_, v___y_2082_, v___y_2083_);
return v___x_2085_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___boxed(lean_object* v_00_u03b1_2086_, lean_object* v_msg_2087_, lean_object* v___y_2088_, lean_object* v___y_2089_, lean_object* v___y_2090_, lean_object* v___y_2091_, lean_object* v___y_2092_){
_start:
{
lean_object* v_res_2093_; 
v_res_2093_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0(v_00_u03b1_2086_, v_msg_2087_, v___y_2088_, v___y_2089_, v___y_2090_, v___y_2091_);
lean_dec(v___y_2091_);
lean_dec_ref(v___y_2090_);
lean_dec(v___y_2089_);
lean_dec_ref(v___y_2088_);
return v_res_2093_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4(lean_object* v_00_u03b1_2094_, lean_object* v_x_2095_, lean_object* v___y_2096_, lean_object* v___y_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_){
_start:
{
lean_object* v___x_2101_; 
v___x_2101_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4___redArg(v_x_2095_);
return v___x_2101_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4___boxed(lean_object* v_00_u03b1_2102_, lean_object* v_x_2103_, lean_object* v___y_2104_, lean_object* v___y_2105_, lean_object* v___y_2106_, lean_object* v___y_2107_, lean_object* v___y_2108_){
_start:
{
lean_object* v_res_2109_; 
v_res_2109_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4(v_00_u03b1_2102_, v_x_2103_, v___y_2104_, v___y_2105_, v___y_2106_, v___y_2107_);
lean_dec(v___y_2107_);
lean_dec_ref(v___y_2106_);
lean_dec(v___y_2105_);
lean_dec_ref(v___y_2104_);
return v_res_2109_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6(lean_object* v_mvarId_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_){
_start:
{
lean_object* v___x_2116_; 
v___x_2116_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___redArg(v_mvarId_2110_, v___y_2112_);
return v___x_2116_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___boxed(lean_object* v_mvarId_2117_, lean_object* v___y_2118_, lean_object* v___y_2119_, lean_object* v___y_2120_, lean_object* v___y_2121_, lean_object* v___y_2122_){
_start:
{
lean_object* v_res_2123_; 
v_res_2123_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6(v_mvarId_2117_, v___y_2118_, v___y_2119_, v___y_2120_, v___y_2121_);
lean_dec(v___y_2121_);
lean_dec_ref(v___y_2120_);
lean_dec(v___y_2119_);
lean_dec_ref(v___y_2118_);
lean_dec(v_mvarId_2117_);
return v_res_2123_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10(lean_object* v_00_u03b2_2124_, lean_object* v_x_2125_, lean_object* v_x_2126_){
_start:
{
uint8_t v___x_2127_; 
v___x_2127_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10___redArg(v_x_2125_, v_x_2126_);
return v___x_2127_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10___boxed(lean_object* v_00_u03b2_2128_, lean_object* v_x_2129_, lean_object* v_x_2130_){
_start:
{
uint8_t v_res_2131_; lean_object* v_r_2132_; 
v_res_2131_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10(v_00_u03b2_2128_, v_x_2129_, v_x_2130_);
lean_dec(v_x_2130_);
lean_dec_ref(v_x_2129_);
v_r_2132_ = lean_box(v_res_2131_);
return v_r_2132_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12(lean_object* v_00_u03b2_2133_, lean_object* v_x_2134_, size_t v_x_2135_, lean_object* v_x_2136_){
_start:
{
uint8_t v___x_2137_; 
v___x_2137_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12___redArg(v_x_2134_, v_x_2135_, v_x_2136_);
return v___x_2137_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12___boxed(lean_object* v_00_u03b2_2138_, lean_object* v_x_2139_, lean_object* v_x_2140_, lean_object* v_x_2141_){
_start:
{
size_t v_x_72498__boxed_2142_; uint8_t v_res_2143_; lean_object* v_r_2144_; 
v_x_72498__boxed_2142_ = lean_unbox_usize(v_x_2140_);
lean_dec(v_x_2140_);
v_res_2143_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12(v_00_u03b2_2138_, v_x_2139_, v_x_72498__boxed_2142_, v_x_2141_);
lean_dec(v_x_2141_);
lean_dec_ref(v_x_2139_);
v_r_2144_ = lean_box(v_res_2143_);
return v_r_2144_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15(lean_object* v_00_u03b2_2145_, lean_object* v_keys_2146_, lean_object* v_vals_2147_, lean_object* v_heq_2148_, lean_object* v_i_2149_, lean_object* v_k_2150_){
_start:
{
uint8_t v___x_2151_; 
v___x_2151_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15___redArg(v_keys_2146_, v_i_2149_, v_k_2150_);
return v___x_2151_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15___boxed(lean_object* v_00_u03b2_2152_, lean_object* v_keys_2153_, lean_object* v_vals_2154_, lean_object* v_heq_2155_, lean_object* v_i_2156_, lean_object* v_k_2157_){
_start:
{
uint8_t v_res_2158_; lean_object* v_r_2159_; 
v_res_2158_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15(v_00_u03b2_2152_, v_keys_2153_, v_vals_2154_, v_heq_2155_, v_i_2156_, v_k_2157_);
lean_dec(v_k_2157_);
lean_dec_ref(v_vals_2154_);
lean_dec_ref(v_keys_2153_);
v_r_2159_ = lean_box(v_res_2158_);
return v_r_2159_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__0(lean_object* v_cfg_2160_, lean_object* v_trace_2161_, lean_object* v_next_2162_, lean_object* v_orig_2163_, lean_object* v_g_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_){
_start:
{
lean_object* v_maxDepth_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v___x_2173_; 
v_maxDepth_2170_ = lean_ctor_get(v_cfg_2160_, 0);
lean_inc(v_maxDepth_2170_);
v___x_2171_ = lean_box(0);
v___x_2172_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2172_, 0, v_g_2164_);
lean_ctor_set(v___x_2172_, 1, v___x_2171_);
v___x_2173_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_2160_, v_trace_2161_, v_next_2162_, v_orig_2163_, v_maxDepth_2170_, v___x_2172_, v___x_2171_, v___y_2165_, v___y_2166_, v___y_2167_, v___y_2168_);
return v___x_2173_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__0___boxed(lean_object* v_cfg_2174_, lean_object* v_trace_2175_, lean_object* v_next_2176_, lean_object* v_orig_2177_, lean_object* v_g_2178_, lean_object* v___y_2179_, lean_object* v___y_2180_, lean_object* v___y_2181_, lean_object* v___y_2182_, lean_object* v___y_2183_){
_start:
{
lean_object* v_res_2184_; 
v_res_2184_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__0(v_cfg_2174_, v_trace_2175_, v_next_2176_, v_orig_2177_, v_g_2178_, v___y_2179_, v___y_2180_, v___y_2181_, v___y_2182_);
lean_dec(v___y_2182_);
lean_dec_ref(v___y_2181_);
lean_dec(v___y_2180_);
lean_dec_ref(v___y_2179_);
return v_res_2184_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__1(lean_object* v_a_2185_, lean_object* v_a_2186_){
_start:
{
if (!lean_is_scalar(v_a_2185_))
{
lean_object* v_head_2188_; lean_object* v_tail_2189_; lean_object* v___x_2191_; uint8_t v_isShared_2192_; uint8_t v_isSharedCheck_2198_; 
v_head_2188_ = lean_ctor_get(v_a_2185_, 0);
v_tail_2189_ = lean_ctor_get(v_a_2185_, 1);
v_isSharedCheck_2198_ = !lean_is_exclusive(v_a_2185_);
if (v_isSharedCheck_2198_ == 0)
{
v___x_2191_ = v_a_2185_;
v_isShared_2192_ = v_isSharedCheck_2198_;
goto v_resetjp_2190_;
}
else
{
lean_inc(v_tail_2189_);
lean_inc(v_head_2188_);
lean_dec(v_a_2185_);
v___x_2191_ = lean_box(0);
v_isShared_2192_ = v_isSharedCheck_2198_;
goto v_resetjp_2190_;
}
v_resetjp_2190_:
{
lean_object* v___x_2193_; lean_object* v___x_2195_; 
v___x_2193_ = l_Lean_MessageData_ofFormat(v_head_2188_);
if (v_isShared_2192_ == 0)
{
lean_ctor_set(v___x_2191_, 1, v_a_2186_);
lean_ctor_set(v___x_2191_, 0, v___x_2193_);
v___x_2195_ = v___x_2191_;
goto v_reusejp_2194_;
}
else
{
lean_object* v_reuseFailAlloc_2197_; 
v_reuseFailAlloc_2197_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2197_, 0, v___x_2193_);
lean_ctor_set(v_reuseFailAlloc_2197_, 1, v_a_2186_);
v___x_2195_ = v_reuseFailAlloc_2197_;
goto v_reusejp_2194_;
}
v_reusejp_2194_:
{
v_a_2185_ = v_tail_2189_;
v_a_2186_ = v___x_2195_;
goto _start;
}
}
}
else
{
lean_object* v___x_2187_; 
v___x_2187_ = l_List_reverse___redArg(v_a_2186_);
return v___x_2187_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__1(void){
_start:
{
lean_object* v___x_2200_; lean_object* v___x_2201_; 
v___x_2200_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__0));
v___x_2201_ = l_Lean_stringToMessageData(v___x_2200_);
return v___x_2201_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__3(void){
_start:
{
lean_object* v___x_2203_; lean_object* v___x_2204_; 
v___x_2203_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__2));
v___x_2204_ = l_Lean_stringToMessageData(v___x_2203_);
return v___x_2204_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__5(void){
_start:
{
lean_object* v___x_2206_; lean_object* v___x_2207_; 
v___x_2206_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__4));
v___x_2207_ = l_Lean_stringToMessageData(v___x_2206_);
return v___x_2207_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1(lean_object* v_fst_2208_, lean_object* v_snd_2209_, lean_object* v_x_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_, lean_object* v___y_2213_, lean_object* v___y_2214_){
_start:
{
lean_object* v___x_2216_; 
v___x_2216_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds(v_fst_2208_, v___y_2211_, v___y_2212_, v___y_2213_, v___y_2214_);
if (lean_ptr_tag(v___x_2216_) == 0)
{
lean_object* v_a_2217_; lean_object* v___x_2218_; 
v_a_2217_ = lean_ctor_get(v___x_2216_, 0);
lean_inc(v_a_2217_);
lean_dec_ref_known(v___x_2216_, 1);
v___x_2218_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds(v_snd_2209_, v___y_2211_, v___y_2212_, v___y_2213_, v___y_2214_);
if (lean_ptr_tag(v___x_2218_) == 0)
{
lean_object* v_a_2219_; lean_object* v___x_2221_; uint8_t v_isShared_2222_; uint8_t v_isSharedCheck_2238_; 
v_a_2219_ = lean_ctor_get(v___x_2218_, 0);
v_isSharedCheck_2238_ = !lean_is_exclusive(v___x_2218_);
if (v_isSharedCheck_2238_ == 0)
{
v___x_2221_ = v___x_2218_;
v_isShared_2222_ = v_isSharedCheck_2238_;
goto v_resetjp_2220_;
}
else
{
lean_inc(v_a_2219_);
lean_dec(v___x_2218_);
v___x_2221_ = lean_box(0);
v_isShared_2222_ = v_isSharedCheck_2238_;
goto v_resetjp_2220_;
}
v_resetjp_2220_:
{
lean_object* v___x_2223_; lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2236_; 
v___x_2223_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__1, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__1_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__1);
v___x_2224_ = lean_box(0);
v___x_2225_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__1(v_a_2217_, v___x_2224_);
v___x_2226_ = l_Lean_MessageData_ofList(v___x_2225_);
v___x_2227_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2227_, 0, v___x_2223_);
lean_ctor_set(v___x_2227_, 1, v___x_2226_);
v___x_2228_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__3, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__3_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__3);
v___x_2229_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2229_, 0, v___x_2227_);
lean_ctor_set(v___x_2229_, 1, v___x_2228_);
v___x_2230_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__5, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__5_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__5);
v___x_2231_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__1(v_a_2219_, v___x_2224_);
v___x_2232_ = l_Lean_MessageData_ofList(v___x_2231_);
v___x_2233_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2233_, 0, v___x_2230_);
lean_ctor_set(v___x_2233_, 1, v___x_2232_);
v___x_2234_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2234_, 0, v___x_2229_);
lean_ctor_set(v___x_2234_, 1, v___x_2233_);
if (v_isShared_2222_ == 0)
{
lean_ctor_set(v___x_2221_, 0, v___x_2234_);
v___x_2236_ = v___x_2221_;
goto v_reusejp_2235_;
}
else
{
lean_object* v_reuseFailAlloc_2237_; 
v_reuseFailAlloc_2237_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2237_, 0, v___x_2234_);
v___x_2236_ = v_reuseFailAlloc_2237_;
goto v_reusejp_2235_;
}
v_reusejp_2235_:
{
return v___x_2236_;
}
}
}
else
{
lean_object* v_a_2239_; lean_object* v___x_2241_; uint8_t v_isShared_2242_; uint8_t v_isSharedCheck_2246_; 
lean_dec(v_a_2217_);
v_a_2239_ = lean_ctor_get(v___x_2218_, 0);
v_isSharedCheck_2246_ = !lean_is_exclusive(v___x_2218_);
if (v_isSharedCheck_2246_ == 0)
{
v___x_2241_ = v___x_2218_;
v_isShared_2242_ = v_isSharedCheck_2246_;
goto v_resetjp_2240_;
}
else
{
lean_inc(v_a_2239_);
lean_dec(v___x_2218_);
v___x_2241_ = lean_box(0);
v_isShared_2242_ = v_isSharedCheck_2246_;
goto v_resetjp_2240_;
}
v_resetjp_2240_:
{
lean_object* v___x_2244_; 
if (v_isShared_2242_ == 0)
{
v___x_2244_ = v___x_2241_;
goto v_reusejp_2243_;
}
else
{
lean_object* v_reuseFailAlloc_2245_; 
v_reuseFailAlloc_2245_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2245_, 0, v_a_2239_);
v___x_2244_ = v_reuseFailAlloc_2245_;
goto v_reusejp_2243_;
}
v_reusejp_2243_:
{
return v___x_2244_;
}
}
}
}
else
{
lean_object* v_a_2247_; lean_object* v___x_2249_; uint8_t v_isShared_2250_; uint8_t v_isSharedCheck_2254_; 
lean_dec(v_snd_2209_);
v_a_2247_ = lean_ctor_get(v___x_2216_, 0);
v_isSharedCheck_2254_ = !lean_is_exclusive(v___x_2216_);
if (v_isSharedCheck_2254_ == 0)
{
v___x_2249_ = v___x_2216_;
v_isShared_2250_ = v_isSharedCheck_2254_;
goto v_resetjp_2248_;
}
else
{
lean_inc(v_a_2247_);
lean_dec(v___x_2216_);
v___x_2249_ = lean_box(0);
v_isShared_2250_ = v_isSharedCheck_2254_;
goto v_resetjp_2248_;
}
v_resetjp_2248_:
{
lean_object* v___x_2252_; 
if (v_isShared_2250_ == 0)
{
v___x_2252_ = v___x_2249_;
goto v_reusejp_2251_;
}
else
{
lean_object* v_reuseFailAlloc_2253_; 
v_reuseFailAlloc_2253_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2253_, 0, v_a_2247_);
v___x_2252_ = v_reuseFailAlloc_2253_;
goto v_reusejp_2251_;
}
v_reusejp_2251_:
{
return v___x_2252_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___boxed(lean_object* v_fst_2255_, lean_object* v_snd_2256_, lean_object* v_x_2257_, lean_object* v___y_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_, lean_object* v___y_2261_, lean_object* v___y_2262_){
_start:
{
lean_object* v_res_2263_; 
v_res_2263_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1(v_fst_2255_, v_snd_2256_, v_x_2257_, v___y_2258_, v___y_2259_, v___y_2260_, v___y_2261_);
lean_dec(v___y_2261_);
lean_dec_ref(v___y_2260_);
lean_dec(v___y_2259_);
lean_dec_ref(v___y_2258_);
lean_dec_ref(v_x_2257_);
return v_res_2263_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__1(void){
_start:
{
lean_object* v___x_2265_; lean_object* v___x_2266_; 
v___x_2265_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__0));
v___x_2266_ = l_Lean_stringToMessageData(v___x_2265_);
return v___x_2266_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__3(void){
_start:
{
lean_object* v___x_2268_; lean_object* v___x_2269_; 
v___x_2268_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__2));
v___x_2269_ = l_Lean_stringToMessageData(v___x_2268_);
return v___x_2269_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2(lean_object* v_fst_2270_, lean_object* v___x_2271_, lean_object* v_x_2272_, lean_object* v___y_2273_, lean_object* v___y_2274_, lean_object* v___y_2275_, lean_object* v___y_2276_){
_start:
{
lean_object* v___x_2278_; 
v___x_2278_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds(v_fst_2270_, v___y_2273_, v___y_2274_, v___y_2275_, v___y_2276_);
if (lean_ptr_tag(v___x_2278_) == 0)
{
lean_object* v_a_2279_; lean_object* v___x_2280_; 
v_a_2279_ = lean_ctor_get(v___x_2278_, 0);
lean_inc(v_a_2279_);
lean_dec_ref_known(v___x_2278_, 1);
v___x_2280_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds(v___x_2271_, v___y_2273_, v___y_2274_, v___y_2275_, v___y_2276_);
if (lean_ptr_tag(v___x_2280_) == 0)
{
lean_object* v_a_2281_; lean_object* v___x_2283_; uint8_t v_isShared_2284_; uint8_t v_isSharedCheck_2298_; 
v_a_2281_ = lean_ctor_get(v___x_2280_, 0);
v_isSharedCheck_2298_ = !lean_is_exclusive(v___x_2280_);
if (v_isSharedCheck_2298_ == 0)
{
v___x_2283_ = v___x_2280_;
v_isShared_2284_ = v_isSharedCheck_2298_;
goto v_resetjp_2282_;
}
else
{
lean_inc(v_a_2281_);
lean_dec(v___x_2280_);
v___x_2283_ = lean_box(0);
v_isShared_2284_ = v_isSharedCheck_2298_;
goto v_resetjp_2282_;
}
v_resetjp_2282_:
{
lean_object* v___x_2285_; lean_object* v___x_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; lean_object* v___x_2290_; lean_object* v___x_2291_; lean_object* v___x_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; lean_object* v___x_2296_; 
v___x_2285_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__1, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__1_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__1);
v___x_2286_ = lean_box(0);
v___x_2287_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__1(v_a_2279_, v___x_2286_);
v___x_2288_ = l_Lean_MessageData_ofList(v___x_2287_);
v___x_2289_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2289_, 0, v___x_2285_);
lean_ctor_set(v___x_2289_, 1, v___x_2288_);
v___x_2290_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__3, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__3_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__3);
v___x_2291_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2291_, 0, v___x_2289_);
lean_ctor_set(v___x_2291_, 1, v___x_2290_);
v___x_2292_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__1(v_a_2281_, v___x_2286_);
v___x_2293_ = l_Lean_MessageData_ofList(v___x_2292_);
v___x_2294_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2294_, 0, v___x_2291_);
lean_ctor_set(v___x_2294_, 1, v___x_2293_);
if (v_isShared_2284_ == 0)
{
lean_ctor_set(v___x_2283_, 0, v___x_2294_);
v___x_2296_ = v___x_2283_;
goto v_reusejp_2295_;
}
else
{
lean_object* v_reuseFailAlloc_2297_; 
v_reuseFailAlloc_2297_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2297_, 0, v___x_2294_);
v___x_2296_ = v_reuseFailAlloc_2297_;
goto v_reusejp_2295_;
}
v_reusejp_2295_:
{
return v___x_2296_;
}
}
}
else
{
lean_object* v_a_2299_; lean_object* v___x_2301_; uint8_t v_isShared_2302_; uint8_t v_isSharedCheck_2306_; 
lean_dec(v_a_2279_);
v_a_2299_ = lean_ctor_get(v___x_2280_, 0);
v_isSharedCheck_2306_ = !lean_is_exclusive(v___x_2280_);
if (v_isSharedCheck_2306_ == 0)
{
v___x_2301_ = v___x_2280_;
v_isShared_2302_ = v_isSharedCheck_2306_;
goto v_resetjp_2300_;
}
else
{
lean_inc(v_a_2299_);
lean_dec(v___x_2280_);
v___x_2301_ = lean_box(0);
v_isShared_2302_ = v_isSharedCheck_2306_;
goto v_resetjp_2300_;
}
v_resetjp_2300_:
{
lean_object* v___x_2304_; 
if (v_isShared_2302_ == 0)
{
v___x_2304_ = v___x_2301_;
goto v_reusejp_2303_;
}
else
{
lean_object* v_reuseFailAlloc_2305_; 
v_reuseFailAlloc_2305_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2305_, 0, v_a_2299_);
v___x_2304_ = v_reuseFailAlloc_2305_;
goto v_reusejp_2303_;
}
v_reusejp_2303_:
{
return v___x_2304_;
}
}
}
}
else
{
lean_object* v_a_2307_; lean_object* v___x_2309_; uint8_t v_isShared_2310_; uint8_t v_isSharedCheck_2314_; 
lean_dec(v___x_2271_);
v_a_2307_ = lean_ctor_get(v___x_2278_, 0);
v_isSharedCheck_2314_ = !lean_is_exclusive(v___x_2278_);
if (v_isSharedCheck_2314_ == 0)
{
v___x_2309_ = v___x_2278_;
v_isShared_2310_ = v_isSharedCheck_2314_;
goto v_resetjp_2308_;
}
else
{
lean_inc(v_a_2307_);
lean_dec(v___x_2278_);
v___x_2309_ = lean_box(0);
v_isShared_2310_ = v_isSharedCheck_2314_;
goto v_resetjp_2308_;
}
v_resetjp_2308_:
{
lean_object* v___x_2312_; 
if (v_isShared_2310_ == 0)
{
v___x_2312_ = v___x_2309_;
goto v_reusejp_2311_;
}
else
{
lean_object* v_reuseFailAlloc_2313_; 
v_reuseFailAlloc_2313_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2313_, 0, v_a_2307_);
v___x_2312_ = v_reuseFailAlloc_2313_;
goto v_reusejp_2311_;
}
v_reusejp_2311_:
{
return v___x_2312_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___boxed(lean_object* v_fst_2315_, lean_object* v___x_2316_, lean_object* v_x_2317_, lean_object* v___y_2318_, lean_object* v___y_2319_, lean_object* v___y_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_){
_start:
{
lean_object* v_res_2323_; 
v_res_2323_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2(v_fst_2315_, v___x_2316_, v_x_2317_, v___y_2318_, v___y_2319_, v___y_2320_, v___y_2321_);
lean_dec(v___y_2321_);
lean_dec_ref(v___y_2320_);
lean_dec(v___y_2319_);
lean_dec_ref(v___y_2318_);
lean_dec_ref(v_x_2317_);
return v_res_2323_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4___redArg(uint8_t v___x_2324_, lean_object* v_x_2325_, lean_object* v_x_2326_, lean_object* v___y_2327_){
_start:
{
if (!lean_is_scalar(v_x_2325_))
{
lean_object* v_head_2330_; lean_object* v_tail_2331_; lean_object* v___x_2333_; uint8_t v_isShared_2334_; uint8_t v_isSharedCheck_2344_; 
v_head_2330_ = lean_ctor_get(v_x_2325_, 0);
v_tail_2331_ = lean_ctor_get(v_x_2325_, 1);
v_isSharedCheck_2344_ = !lean_is_exclusive(v_x_2325_);
if (v_isSharedCheck_2344_ == 0)
{
v___x_2333_ = v_x_2325_;
v_isShared_2334_ = v_isSharedCheck_2344_;
goto v_resetjp_2332_;
}
else
{
lean_inc(v_tail_2331_);
lean_inc(v_head_2330_);
lean_dec(v_x_2325_);
v___x_2333_ = lean_box(0);
v_isShared_2334_ = v_isSharedCheck_2344_;
goto v_resetjp_2332_;
}
v_resetjp_2332_:
{
lean_object* v___x_2340_; lean_object* v_a_2341_; uint8_t v___x_2342_; 
v___x_2340_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___redArg(v_head_2330_, v___y_2327_);
v_a_2341_ = lean_ctor_get(v___x_2340_, 0);
lean_inc(v_a_2341_);
lean_dec_ref(v___x_2340_);
v___x_2342_ = lean_unbox(v_a_2341_);
lean_dec(v_a_2341_);
if (v___x_2342_ == 0)
{
goto v___jp_2335_;
}
else
{
if (v___x_2324_ == 0)
{
lean_del_object(v___x_2333_);
lean_dec(v_head_2330_);
v_x_2325_ = v_tail_2331_;
goto _start;
}
else
{
goto v___jp_2335_;
}
}
v___jp_2335_:
{
lean_object* v___x_2337_; 
if (v_isShared_2334_ == 0)
{
lean_ctor_set(v___x_2333_, 1, v_x_2326_);
v___x_2337_ = v___x_2333_;
goto v_reusejp_2336_;
}
else
{
lean_object* v_reuseFailAlloc_2339_; 
v_reuseFailAlloc_2339_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2339_, 0, v_head_2330_);
lean_ctor_set(v_reuseFailAlloc_2339_, 1, v_x_2326_);
v___x_2337_ = v_reuseFailAlloc_2339_;
goto v_reusejp_2336_;
}
v_reusejp_2336_:
{
v_x_2325_ = v_tail_2331_;
v_x_2326_ = v___x_2337_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_2329_; 
v___x_2329_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2329_, 0, v_x_2326_);
return v___x_2329_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4___redArg___boxed(lean_object* v___x_2345_, lean_object* v_x_2346_, lean_object* v_x_2347_, lean_object* v___y_2348_, lean_object* v___y_2349_){
_start:
{
uint8_t v___x_44793__boxed_2350_; lean_object* v_res_2351_; 
v___x_44793__boxed_2350_ = lean_unbox(v___x_2345_);
v_res_2351_ = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4___redArg(v___x_44793__boxed_2350_, v_x_2346_, v_x_2347_, v___y_2348_);
lean_dec(v___y_2348_);
return v_res_2351_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__3(lean_object* v_a_2352_, lean_object* v_a_2353_){
_start:
{
if (!lean_is_scalar(v_a_2352_))
{
lean_object* v_head_2355_; lean_object* v_tail_2356_; lean_object* v___x_2357_; 
v_head_2355_ = lean_ctor_get(v_a_2352_, 0);
lean_inc(v_head_2355_);
v_tail_2356_ = lean_ctor_get(v_a_2352_, 1);
lean_inc(v_tail_2356_);
lean_dec_ref_known(v_a_2352_, 2);
v___x_2357_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_2353_, v_head_2355_);
v_a_2352_ = v_tail_2356_;
v_a_2353_ = v___x_2357_;
goto _start;
}
else
{
lean_object* v___x_2354_; 
v___x_2354_ = lean_array_to_list(v_a_2353_);
return v___x_2354_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_BasicAux_0__List_partitionM_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__0(lean_object* v_goals_2359_, lean_object* v_a_2360_, lean_object* v_a_2361_, lean_object* v_a_2362_, lean_object* v___y_2363_, lean_object* v___y_2364_, lean_object* v___y_2365_, lean_object* v___y_2366_){
_start:
{
if (!lean_is_scalar(v_a_2360_))
{
lean_object* v_head_2372_; lean_object* v_tail_2373_; lean_object* v___x_2374_; 
v_head_2372_ = lean_ctor_get(v_a_2360_, 0);
lean_inc_n(v_head_2372_, 2);
v_tail_2373_ = lean_ctor_get(v_a_2360_, 1);
lean_inc(v_tail_2373_);
lean_dec_ref_known(v_a_2360_, 2);
lean_inc(v_goals_2359_);
v___x_2374_ = l_Lean_MVarId_isIndependentOf(v_goals_2359_, v_head_2372_, v___y_2363_, v___y_2364_, v___y_2365_, v___y_2366_);
if (lean_ptr_tag(v___x_2374_) == 0)
{
lean_object* v_a_2375_; uint8_t v___x_2376_; 
v_a_2375_ = lean_ctor_get(v___x_2374_, 0);
lean_inc(v_a_2375_);
lean_dec_ref_known(v___x_2374_, 1);
v___x_2376_ = lean_unbox(v_a_2375_);
lean_dec(v_a_2375_);
if (v___x_2376_ == 0)
{
lean_object* v___x_2377_; 
v___x_2377_ = lean_array_push(v_a_2362_, v_head_2372_);
v_a_2360_ = v_tail_2373_;
v_a_2362_ = v___x_2377_;
goto _start;
}
else
{
lean_object* v___x_2379_; 
v___x_2379_ = lean_array_push(v_a_2361_, v_head_2372_);
v_a_2360_ = v_tail_2373_;
v_a_2361_ = v___x_2379_;
goto _start;
}
}
else
{
lean_object* v_a_2381_; lean_object* v___x_2383_; uint8_t v_isShared_2384_; uint8_t v_isSharedCheck_2388_; 
lean_dec(v_tail_2373_);
lean_dec(v_head_2372_);
lean_dec_ref(v_a_2362_);
lean_dec_ref(v_a_2361_);
lean_dec(v_goals_2359_);
v_a_2381_ = lean_ctor_get(v___x_2374_, 0);
v_isSharedCheck_2388_ = !lean_is_exclusive(v___x_2374_);
if (v_isSharedCheck_2388_ == 0)
{
v___x_2383_ = v___x_2374_;
v_isShared_2384_ = v_isSharedCheck_2388_;
goto v_resetjp_2382_;
}
else
{
lean_inc(v_a_2381_);
lean_dec(v___x_2374_);
v___x_2383_ = lean_box(0);
v_isShared_2384_ = v_isSharedCheck_2388_;
goto v_resetjp_2382_;
}
v_resetjp_2382_:
{
lean_object* v___x_2386_; 
if (v_isShared_2384_ == 0)
{
v___x_2386_ = v___x_2383_;
goto v_reusejp_2385_;
}
else
{
lean_object* v_reuseFailAlloc_2387_; 
v_reuseFailAlloc_2387_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2387_, 0, v_a_2381_);
v___x_2386_ = v_reuseFailAlloc_2387_;
goto v_reusejp_2385_;
}
v_reusejp_2385_:
{
return v___x_2386_;
}
}
}
}
else
{
lean_object* v___x_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; lean_object* v___x_2371_; 
lean_dec(v_goals_2359_);
v___x_2368_ = lean_array_to_list(v_a_2361_);
v___x_2369_ = lean_array_to_list(v_a_2362_);
v___x_2370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2370_, 0, v___x_2368_);
lean_ctor_set(v___x_2370_, 1, v___x_2369_);
v___x_2371_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2371_, 0, v___x_2370_);
return v___x_2371_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_BasicAux_0__List_partitionM_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__0___boxed(lean_object* v_goals_2389_, lean_object* v_a_2390_, lean_object* v_a_2391_, lean_object* v_a_2392_, lean_object* v___y_2393_, lean_object* v___y_2394_, lean_object* v___y_2395_, lean_object* v___y_2396_, lean_object* v___y_2397_){
_start:
{
lean_object* v_res_2398_; 
v_res_2398_ = l___private_Init_Data_List_BasicAux_0__List_partitionM_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__0(v_goals_2389_, v_a_2390_, v_a_2391_, v_a_2392_, v___y_2393_, v___y_2394_, v___y_2395_, v___y_2396_);
lean_dec(v___y_2396_);
lean_dec_ref(v___y_2395_);
lean_dec(v___y_2394_);
lean_dec_ref(v___y_2393_);
return v_res_2398_;
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__3___redArg(lean_object* v_a_2399_, lean_object* v_a_2400_){
_start:
{
if (!lean_is_scalar(v_a_2399_))
{
lean_object* v_head_2402_; 
v_head_2402_ = lean_ctor_get(v_a_2399_, 0);
if (lean_obj_tag(v_head_2402_) == 0)
{
lean_object* v_tail_2403_; lean_object* v_val_2404_; lean_object* v___x_2405_; 
lean_inc_ref(v_head_2402_);
v_tail_2403_ = lean_ctor_get(v_a_2399_, 1);
lean_inc(v_tail_2403_);
lean_dec_ref_known(v_a_2399_, 2);
v_val_2404_ = lean_ctor_get(v_head_2402_, 0);
lean_inc(v_val_2404_);
lean_dec_ref_known(v_head_2402_, 1);
v___x_2405_ = lean_array_push(v_a_2400_, v_val_2404_);
v_a_2399_ = v_tail_2403_;
v_a_2400_ = v___x_2405_;
goto _start;
}
else
{
lean_object* v_tail_2407_; 
v_tail_2407_ = lean_ctor_get(v_a_2399_, 1);
lean_inc(v_tail_2407_);
lean_dec_ref_known(v_a_2399_, 2);
v_a_2399_ = v_tail_2407_;
goto _start;
}
}
else
{
lean_object* v___x_2401_; 
v___x_2401_ = lean_array_to_list(v_a_2400_);
return v___x_2401_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2___redArg(lean_object* v_f_2409_, lean_object* v_x_2410_, lean_object* v_x_2411_, lean_object* v___y_2412_, lean_object* v___y_2413_, lean_object* v___y_2414_, lean_object* v___y_2415_){
_start:
{
if (!lean_is_scalar(v_x_2410_))
{
lean_object* v_head_2419_; lean_object* v_tail_2420_; lean_object* v___x_2422_; uint8_t v_isShared_2423_; uint8_t v_isSharedCheck_2466_; 
v_head_2419_ = lean_ctor_get(v_x_2410_, 0);
v_tail_2420_ = lean_ctor_get(v_x_2410_, 1);
v_isSharedCheck_2466_ = !lean_is_exclusive(v_x_2410_);
if (v_isSharedCheck_2466_ == 0)
{
v___x_2422_ = v_x_2410_;
v_isShared_2423_ = v_isSharedCheck_2466_;
goto v_resetjp_2421_;
}
else
{
lean_inc(v_tail_2420_);
lean_inc(v_head_2419_);
lean_dec(v_x_2410_);
v___x_2422_ = lean_box(0);
v_isShared_2423_ = v_isSharedCheck_2466_;
goto v_resetjp_2421_;
}
v_resetjp_2421_:
{
lean_object* v_a_2425_; lean_object* v___x_2430_; 
v___x_2430_ = l_Lean_Meta_saveState___redArg(v___y_2413_, v___y_2415_);
if (lean_ptr_tag(v___x_2430_) == 0)
{
lean_object* v_a_2431_; lean_object* v___x_2432_; 
v_a_2431_ = lean_ctor_get(v___x_2430_, 0);
lean_inc(v_a_2431_);
lean_dec_ref_known(v___x_2430_, 1);
lean_inc_ref(v_f_2409_);
lean_inc(v___y_2415_);
lean_inc_ref(v___y_2414_);
lean_inc(v___y_2413_);
lean_inc_ref(v___y_2412_);
lean_inc(v_head_2419_);
v___x_2432_ = lean_apply_6(v_f_2409_, v_head_2419_, v___y_2412_, v___y_2413_, v___y_2414_, v___y_2415_, lean_box(0));
if (lean_ptr_tag(v___x_2432_) == 0)
{
lean_object* v_a_2433_; lean_object* v___x_2434_; 
lean_dec(v_a_2431_);
lean_dec(v_head_2419_);
v_a_2433_ = lean_ctor_get(v___x_2432_, 0);
lean_inc(v_a_2433_);
lean_dec_ref_known(v___x_2432_, 1);
v___x_2434_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2434_, 0, v_a_2433_);
v_a_2425_ = v___x_2434_;
goto v___jp_2424_;
}
else
{
lean_object* v_a_2435_; lean_object* v___x_2437_; uint8_t v_isShared_2438_; uint8_t v_isSharedCheck_2457_; 
v_a_2435_ = lean_ctor_get(v___x_2432_, 0);
v_isSharedCheck_2457_ = !lean_is_exclusive(v___x_2432_);
if (v_isSharedCheck_2457_ == 0)
{
v___x_2437_ = v___x_2432_;
v_isShared_2438_ = v_isSharedCheck_2457_;
goto v_resetjp_2436_;
}
else
{
lean_inc(v_a_2435_);
lean_dec(v___x_2432_);
v___x_2437_ = lean_box(0);
v_isShared_2438_ = v_isSharedCheck_2457_;
goto v_resetjp_2436_;
}
v_resetjp_2436_:
{
uint8_t v___x_2439_; 
v___x_2439_ = l_Lean_Exception_isInterrupt(v_a_2435_);
if (v___x_2439_ == 0)
{
uint8_t v___x_2440_; 
lean_inc(v_a_2435_);
v___x_2440_ = l_Lean_Exception_isRuntime(v_a_2435_);
if (v___x_2440_ == 0)
{
lean_object* v___x_2441_; 
lean_del_object(v___x_2437_);
lean_dec(v_a_2435_);
v___x_2441_ = l_Lean_Meta_SavedState_restore___redArg(v_a_2431_, v___y_2413_, v___y_2415_);
if (lean_ptr_tag(v___x_2441_) == 0)
{
lean_object* v___x_2442_; 
lean_dec_ref_known(v___x_2441_, 1);
v___x_2442_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2442_, 0, v_head_2419_);
v_a_2425_ = v___x_2442_;
goto v___jp_2424_;
}
else
{
lean_object* v_a_2443_; lean_object* v___x_2445_; uint8_t v_isShared_2446_; uint8_t v_isSharedCheck_2450_; 
lean_del_object(v___x_2422_);
lean_dec(v_tail_2420_);
lean_dec(v_head_2419_);
lean_dec(v_x_2411_);
lean_dec_ref(v_f_2409_);
v_a_2443_ = lean_ctor_get(v___x_2441_, 0);
v_isSharedCheck_2450_ = !lean_is_exclusive(v___x_2441_);
if (v_isSharedCheck_2450_ == 0)
{
v___x_2445_ = v___x_2441_;
v_isShared_2446_ = v_isSharedCheck_2450_;
goto v_resetjp_2444_;
}
else
{
lean_inc(v_a_2443_);
lean_dec(v___x_2441_);
v___x_2445_ = lean_box(0);
v_isShared_2446_ = v_isSharedCheck_2450_;
goto v_resetjp_2444_;
}
v_resetjp_2444_:
{
lean_object* v___x_2448_; 
if (v_isShared_2446_ == 0)
{
v___x_2448_ = v___x_2445_;
goto v_reusejp_2447_;
}
else
{
lean_object* v_reuseFailAlloc_2449_; 
v_reuseFailAlloc_2449_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2449_, 0, v_a_2443_);
v___x_2448_ = v_reuseFailAlloc_2449_;
goto v_reusejp_2447_;
}
v_reusejp_2447_:
{
return v___x_2448_;
}
}
}
}
else
{
lean_object* v___x_2452_; 
lean_dec(v_a_2431_);
lean_del_object(v___x_2422_);
lean_dec(v_tail_2420_);
lean_dec(v_head_2419_);
lean_dec(v_x_2411_);
lean_dec_ref(v_f_2409_);
if (v_isShared_2438_ == 0)
{
v___x_2452_ = v___x_2437_;
goto v_reusejp_2451_;
}
else
{
lean_object* v_reuseFailAlloc_2453_; 
v_reuseFailAlloc_2453_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2453_, 0, v_a_2435_);
v___x_2452_ = v_reuseFailAlloc_2453_;
goto v_reusejp_2451_;
}
v_reusejp_2451_:
{
return v___x_2452_;
}
}
}
else
{
lean_object* v___x_2455_; 
lean_dec(v_a_2431_);
lean_del_object(v___x_2422_);
lean_dec(v_tail_2420_);
lean_dec(v_head_2419_);
lean_dec(v_x_2411_);
lean_dec_ref(v_f_2409_);
if (v_isShared_2438_ == 0)
{
v___x_2455_ = v___x_2437_;
goto v_reusejp_2454_;
}
else
{
lean_object* v_reuseFailAlloc_2456_; 
v_reuseFailAlloc_2456_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2456_, 0, v_a_2435_);
v___x_2455_ = v_reuseFailAlloc_2456_;
goto v_reusejp_2454_;
}
v_reusejp_2454_:
{
return v___x_2455_;
}
}
}
}
}
else
{
lean_object* v_a_2458_; lean_object* v___x_2460_; uint8_t v_isShared_2461_; uint8_t v_isSharedCheck_2465_; 
lean_del_object(v___x_2422_);
lean_dec(v_tail_2420_);
lean_dec(v_head_2419_);
lean_dec(v_x_2411_);
lean_dec_ref(v_f_2409_);
v_a_2458_ = lean_ctor_get(v___x_2430_, 0);
v_isSharedCheck_2465_ = !lean_is_exclusive(v___x_2430_);
if (v_isSharedCheck_2465_ == 0)
{
v___x_2460_ = v___x_2430_;
v_isShared_2461_ = v_isSharedCheck_2465_;
goto v_resetjp_2459_;
}
else
{
lean_inc(v_a_2458_);
lean_dec(v___x_2430_);
v___x_2460_ = lean_box(0);
v_isShared_2461_ = v_isSharedCheck_2465_;
goto v_resetjp_2459_;
}
v_resetjp_2459_:
{
lean_object* v___x_2463_; 
if (v_isShared_2461_ == 0)
{
v___x_2463_ = v___x_2460_;
goto v_reusejp_2462_;
}
else
{
lean_object* v_reuseFailAlloc_2464_; 
v_reuseFailAlloc_2464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2464_, 0, v_a_2458_);
v___x_2463_ = v_reuseFailAlloc_2464_;
goto v_reusejp_2462_;
}
v_reusejp_2462_:
{
return v___x_2463_;
}
}
}
v___jp_2424_:
{
lean_object* v___x_2427_; 
if (v_isShared_2423_ == 0)
{
lean_ctor_set(v___x_2422_, 1, v_x_2411_);
lean_ctor_set(v___x_2422_, 0, v_a_2425_);
v___x_2427_ = v___x_2422_;
goto v_reusejp_2426_;
}
else
{
lean_object* v_reuseFailAlloc_2429_; 
v_reuseFailAlloc_2429_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2429_, 0, v_a_2425_);
lean_ctor_set(v_reuseFailAlloc_2429_, 1, v_x_2411_);
v___x_2427_ = v_reuseFailAlloc_2429_;
goto v_reusejp_2426_;
}
v_reusejp_2426_:
{
v_x_2410_ = v_tail_2420_;
v_x_2411_ = v___x_2427_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_2417_; lean_object* v___x_2418_; 
lean_dec_ref(v_f_2409_);
v___x_2417_ = l_List_reverse___redArg(v_x_2411_);
v___x_2418_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2418_, 0, v___x_2417_);
return v___x_2418_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2___redArg___boxed(lean_object* v_f_2467_, lean_object* v_x_2468_, lean_object* v_x_2469_, lean_object* v___y_2470_, lean_object* v___y_2471_, lean_object* v___y_2472_, lean_object* v___y_2473_, lean_object* v___y_2474_){
_start:
{
lean_object* v_res_2475_; 
v_res_2475_ = l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2___redArg(v_f_2467_, v_x_2468_, v_x_2469_, v___y_2470_, v___y_2471_, v___y_2472_, v___y_2473_);
lean_dec(v___y_2473_);
lean_dec_ref(v___y_2472_);
lean_dec(v___y_2471_);
lean_dec_ref(v___y_2470_);
return v_res_2475_;
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__4___redArg(lean_object* v_a_2476_, lean_object* v_a_2477_){
_start:
{
if (!lean_is_scalar(v_a_2476_))
{
lean_object* v_head_2479_; 
v_head_2479_ = lean_ctor_get(v_a_2476_, 0);
if (lean_obj_tag(v_head_2479_) == 1)
{
lean_object* v_tail_2480_; lean_object* v_val_2481_; lean_object* v___x_2482_; 
lean_inc_ref(v_head_2479_);
v_tail_2480_ = lean_ctor_get(v_a_2476_, 1);
lean_inc(v_tail_2480_);
lean_dec_ref_known(v_a_2476_, 2);
v_val_2481_ = lean_ctor_get(v_head_2479_, 0);
lean_inc(v_val_2481_);
lean_dec_ref_known(v_head_2479_, 1);
v___x_2482_ = lean_array_push(v_a_2477_, v_val_2481_);
v_a_2476_ = v_tail_2480_;
v_a_2477_ = v___x_2482_;
goto _start;
}
else
{
lean_object* v_tail_2484_; 
v_tail_2484_ = lean_ctor_get(v_a_2476_, 1);
lean_inc(v_tail_2484_);
lean_dec_ref_known(v_a_2476_, 2);
v_a_2476_ = v_tail_2484_;
goto _start;
}
}
else
{
lean_object* v___x_2478_; 
v___x_2478_ = lean_array_to_list(v_a_2477_);
return v___x_2478_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___redArg(lean_object* v_L_2486_, lean_object* v_f_2487_, lean_object* v___y_2488_, lean_object* v___y_2489_, lean_object* v___y_2490_, lean_object* v___y_2491_){
_start:
{
lean_object* v___x_2493_; lean_object* v___x_2494_; 
v___x_2493_ = lean_box(0);
v___x_2494_ = l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2___redArg(v_f_2487_, v_L_2486_, v___x_2493_, v___y_2488_, v___y_2489_, v___y_2490_, v___y_2491_);
if (lean_ptr_tag(v___x_2494_) == 0)
{
lean_object* v_a_2495_; lean_object* v___x_2497_; uint8_t v_isShared_2498_; uint8_t v_isSharedCheck_2506_; 
v_a_2495_ = lean_ctor_get(v___x_2494_, 0);
v_isSharedCheck_2506_ = !lean_is_exclusive(v___x_2494_);
if (v_isSharedCheck_2506_ == 0)
{
v___x_2497_ = v___x_2494_;
v_isShared_2498_ = v_isSharedCheck_2506_;
goto v_resetjp_2496_;
}
else
{
lean_inc(v_a_2495_);
lean_dec(v___x_2494_);
v___x_2497_ = lean_box(0);
v_isShared_2498_ = v_isSharedCheck_2506_;
goto v_resetjp_2496_;
}
v_resetjp_2496_:
{
lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2504_; 
v___x_2499_ = ((lean_object*)(l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__3___closed__0));
lean_inc(v_a_2495_);
v___x_2500_ = l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__3___redArg(v_a_2495_, v___x_2499_);
v___x_2501_ = l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__4___redArg(v_a_2495_, v___x_2499_);
v___x_2502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2502_, 0, v___x_2500_);
lean_ctor_set(v___x_2502_, 1, v___x_2501_);
if (v_isShared_2498_ == 0)
{
lean_ctor_set(v___x_2497_, 0, v___x_2502_);
v___x_2504_ = v___x_2497_;
goto v_reusejp_2503_;
}
else
{
lean_object* v_reuseFailAlloc_2505_; 
v_reuseFailAlloc_2505_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2505_, 0, v___x_2502_);
v___x_2504_ = v_reuseFailAlloc_2505_;
goto v_reusejp_2503_;
}
v_reusejp_2503_:
{
return v___x_2504_;
}
}
}
else
{
lean_object* v_a_2507_; lean_object* v___x_2509_; uint8_t v_isShared_2510_; uint8_t v_isSharedCheck_2514_; 
v_a_2507_ = lean_ctor_get(v___x_2494_, 0);
v_isSharedCheck_2514_ = !lean_is_exclusive(v___x_2494_);
if (v_isSharedCheck_2514_ == 0)
{
v___x_2509_ = v___x_2494_;
v_isShared_2510_ = v_isSharedCheck_2514_;
goto v_resetjp_2508_;
}
else
{
lean_inc(v_a_2507_);
lean_dec(v___x_2494_);
v___x_2509_ = lean_box(0);
v_isShared_2510_ = v_isSharedCheck_2514_;
goto v_resetjp_2508_;
}
v_resetjp_2508_:
{
lean_object* v___x_2512_; 
if (v_isShared_2510_ == 0)
{
v___x_2512_ = v___x_2509_;
goto v_reusejp_2511_;
}
else
{
lean_object* v_reuseFailAlloc_2513_; 
v_reuseFailAlloc_2513_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2513_, 0, v_a_2507_);
v___x_2512_ = v_reuseFailAlloc_2513_;
goto v_reusejp_2511_;
}
v_reusejp_2511_:
{
return v___x_2512_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___redArg___boxed(lean_object* v_L_2515_, lean_object* v_f_2516_, lean_object* v___y_2517_, lean_object* v___y_2518_, lean_object* v___y_2519_, lean_object* v___y_2520_, lean_object* v___y_2521_){
_start:
{
lean_object* v_res_2522_; 
v_res_2522_ = l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___redArg(v_L_2515_, v_f_2516_, v___y_2517_, v___y_2518_, v___y_2519_, v___y_2520_);
lean_dec(v___y_2520_);
lean_dec_ref(v___y_2519_);
lean_dec(v___y_2518_);
lean_dec_ref(v___y_2517_);
return v_res_2522_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(uint8_t v___x_2523_, uint8_t v___x_2524_, lean_object* v_x_2525_, lean_object* v_x_2526_, lean_object* v___y_2527_){
_start:
{
if (!lean_is_scalar(v_x_2525_))
{
lean_object* v_head_2530_; lean_object* v_tail_2531_; lean_object* v___x_2533_; uint8_t v_isShared_2534_; uint8_t v_isSharedCheck_2545_; 
v_head_2530_ = lean_ctor_get(v_x_2525_, 0);
v_tail_2531_ = lean_ctor_get(v_x_2525_, 1);
v_isSharedCheck_2545_ = !lean_is_exclusive(v_x_2525_);
if (v_isSharedCheck_2545_ == 0)
{
v___x_2533_ = v_x_2525_;
v_isShared_2534_ = v_isSharedCheck_2545_;
goto v_resetjp_2532_;
}
else
{
lean_inc(v_tail_2531_);
lean_inc(v_head_2530_);
lean_dec(v_x_2525_);
v___x_2533_ = lean_box(0);
v_isShared_2534_ = v_isSharedCheck_2545_;
goto v_resetjp_2532_;
}
v_resetjp_2532_:
{
uint8_t v_a_2536_; lean_object* v___x_2542_; lean_object* v_a_2543_; uint8_t v___x_2544_; 
v___x_2542_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___redArg(v_head_2530_, v___y_2527_);
v_a_2543_ = lean_ctor_get(v___x_2542_, 0);
lean_inc(v_a_2543_);
lean_dec_ref(v___x_2542_);
v___x_2544_ = lean_unbox(v_a_2543_);
lean_dec(v_a_2543_);
if (v___x_2544_ == 0)
{
v_a_2536_ = v___x_2523_;
goto v___jp_2535_;
}
else
{
v_a_2536_ = v___x_2524_;
goto v___jp_2535_;
}
v___jp_2535_:
{
if (v_a_2536_ == 0)
{
lean_del_object(v___x_2533_);
lean_dec(v_head_2530_);
v_x_2525_ = v_tail_2531_;
goto _start;
}
else
{
lean_object* v___x_2539_; 
if (v_isShared_2534_ == 0)
{
lean_ctor_set(v___x_2533_, 1, v_x_2526_);
v___x_2539_ = v___x_2533_;
goto v_reusejp_2538_;
}
else
{
lean_object* v_reuseFailAlloc_2541_; 
v_reuseFailAlloc_2541_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2541_, 0, v_head_2530_);
lean_ctor_set(v_reuseFailAlloc_2541_, 1, v_x_2526_);
v___x_2539_ = v_reuseFailAlloc_2541_;
goto v_reusejp_2538_;
}
v_reusejp_2538_:
{
v_x_2525_ = v_tail_2531_;
v_x_2526_ = v___x_2539_;
goto _start;
}
}
}
}
}
else
{
lean_object* v___x_2529_; 
v___x_2529_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2529_, 0, v_x_2526_);
return v___x_2529_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg___boxed(lean_object* v___x_2546_, lean_object* v___x_2547_, lean_object* v_x_2548_, lean_object* v_x_2549_, lean_object* v___y_2550_, lean_object* v___y_2551_){
_start:
{
uint8_t v___x_45145__boxed_2552_; uint8_t v___x_45146__boxed_2553_; lean_object* v_res_2554_; 
v___x_45145__boxed_2552_ = lean_unbox(v___x_2546_);
v___x_45146__boxed_2553_ = lean_unbox(v___x_2547_);
v_res_2554_ = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(v___x_45145__boxed_2552_, v___x_45146__boxed_2553_, v_x_2548_, v_x_2549_, v___y_2550_);
lean_dec(v___y_2550_);
return v_res_2554_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2(void){
_start:
{
lean_object* v___x_2558_; lean_object* v___x_2559_; 
v___x_2558_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__1));
v___x_2559_ = l_Lean_stringToMessageData(v___x_2558_);
return v___x_2559_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(lean_object* v_cfg_2560_, lean_object* v_trace_2561_, lean_object* v_next_2562_, lean_object* v_orig_2563_, lean_object* v_goals_2564_, lean_object* v_remaining_2565_, lean_object* v_a_2566_, lean_object* v_a_2567_, lean_object* v_a_2568_, lean_object* v_a_2569_){
_start:
{
lean_object* v___f_2571_; lean_object* v___x_2572_; lean_object* v___x_2573_; 
lean_inc(v_orig_2563_);
lean_inc_ref(v_next_2562_);
lean_inc(v_trace_2561_);
lean_inc_ref(v_cfg_2560_);
v___f_2571_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__0___boxed), 10, 4);
lean_closure_set(v___f_2571_, 0, v_cfg_2560_);
lean_closure_set(v___f_2571_, 1, v_trace_2561_);
lean_closure_set(v___f_2571_, 2, v_next_2562_);
lean_closure_set(v___f_2571_, 3, v_orig_2563_);
v___x_2572_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__0));
lean_inc(v_remaining_2565_);
lean_inc(v_goals_2564_);
v___x_2573_ = l___private_Init_Data_List_BasicAux_0__List_partitionM_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__0(v_goals_2564_, v_remaining_2565_, v___x_2572_, v___x_2572_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
if (lean_ptr_tag(v___x_2573_) == 0)
{
lean_object* v_a_2574_; lean_object* v_fst_2575_; lean_object* v_snd_2576_; lean_object* v___x_2578_; uint8_t v_isShared_2579_; uint8_t v_isSharedCheck_3217_; 
v_a_2574_ = lean_ctor_get(v___x_2573_, 0);
lean_inc(v_a_2574_);
lean_dec_ref_known(v___x_2573_, 1);
v_fst_2575_ = lean_ctor_get(v_a_2574_, 0);
v_snd_2576_ = lean_ctor_get(v_a_2574_, 1);
v_isSharedCheck_3217_ = !lean_is_exclusive(v_a_2574_);
if (v_isSharedCheck_3217_ == 0)
{
v___x_2578_ = v_a_2574_;
v_isShared_2579_ = v_isSharedCheck_3217_;
goto v_resetjp_2577_;
}
else
{
lean_inc(v_snd_2576_);
lean_inc(v_fst_2575_);
lean_dec(v_a_2574_);
v___x_2578_ = lean_box(0);
v_isShared_2579_ = v_isSharedCheck_3217_;
goto v_resetjp_2577_;
}
v_resetjp_2577_:
{
uint8_t v___x_2580_; 
v___x_2580_ = l_List_isEmpty___redArg(v_fst_2575_);
if (v___x_2580_ == 0)
{
lean_object* v_toCold_2581_; lean_object* v_options_2582_; uint8_t v_hasTrace_2583_; 
lean_dec(v_remaining_2565_);
v_toCold_2581_ = lean_ctor_get(v_a_2568_, 0);
v_options_2582_ = lean_ctor_get(v_toCold_2581_, 2);
v_hasTrace_2583_ = lean_ctor_get_uint8(v_options_2582_, sizeof(void*)*1);
if (v_hasTrace_2583_ == 0)
{
lean_object* v___x_2584_; 
lean_del_object(v___x_2578_);
v___x_2584_ = l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___redArg(v_fst_2575_, v___f_2571_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
if (lean_ptr_tag(v___x_2584_) == 0)
{
lean_object* v_a_2585_; lean_object* v___x_2587_; uint8_t v_isShared_2588_; uint8_t v_isSharedCheck_2644_; 
v_a_2585_ = lean_ctor_get(v___x_2584_, 0);
v_isSharedCheck_2644_ = !lean_is_exclusive(v___x_2584_);
if (v_isSharedCheck_2644_ == 0)
{
v___x_2587_ = v___x_2584_;
v_isShared_2588_ = v_isSharedCheck_2644_;
goto v_resetjp_2586_;
}
else
{
lean_inc(v_a_2585_);
lean_dec(v___x_2584_);
v___x_2587_ = lean_box(0);
v_isShared_2588_ = v_isSharedCheck_2644_;
goto v_resetjp_2586_;
}
v_resetjp_2586_:
{
lean_object* v_fst_2589_; lean_object* v_snd_2590_; lean_object* v___x_2591_; lean_object* v_a_2593_; lean_object* v___x_2599_; lean_object* v___x_2600_; 
v_fst_2589_ = lean_ctor_get(v_a_2585_, 0);
lean_inc(v_fst_2589_);
v_snd_2590_ = lean_ctor_get(v_a_2585_, 1);
lean_inc(v_snd_2590_);
lean_dec(v_a_2585_);
v___x_2591_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__3(v_snd_2590_, v___x_2572_);
v___x_2599_ = lean_box(0);
v___x_2600_ = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4___redArg(v___x_2580_, v_goals_2564_, v___x_2599_, v_a_2567_);
if (lean_ptr_tag(v___x_2600_) == 0)
{
lean_object* v_a_2601_; uint8_t v_commitIndependentGoals_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; 
v_a_2601_ = lean_ctor_get(v___x_2600_, 0);
lean_inc(v_a_2601_);
lean_dec_ref_known(v___x_2600_, 1);
v_commitIndependentGoals_2602_ = lean_ctor_get_uint8(v_cfg_2560_, sizeof(void*)*4);
v___x_2603_ = l_List_reverse___redArg(v_a_2601_);
lean_inc(v___x_2591_);
v___x_2604_ = l_List_appendTR___redArg(v___x_2603_, v___x_2591_);
if (v_commitIndependentGoals_2602_ == 0)
{
lean_del_object(v___x_2587_);
goto v___jp_2605_;
}
else
{
uint8_t v___x_2619_; 
v___x_2619_ = l_List_isEmpty___redArg(v___x_2591_);
if (v___x_2619_ == 0)
{
lean_object* v___x_2620_; 
v___x_2620_ = l_Lean_Meta_saveState___redArg(v_a_2567_, v_a_2569_);
if (lean_ptr_tag(v___x_2620_) == 0)
{
lean_object* v_a_2621_; lean_object* v___x_2622_; 
v_a_2621_ = lean_ctor_get(v___x_2620_, 0);
lean_inc(v_a_2621_);
lean_dec_ref_known(v___x_2620_, 1);
lean_inc(v_snd_2576_);
v___x_2622_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2560_, v_trace_2561_, v_next_2562_, v_orig_2563_, v___x_2604_, v_snd_2576_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
if (lean_ptr_tag(v___x_2622_) == 0)
{
lean_object* v_a_2623_; 
lean_dec(v_a_2621_);
lean_dec(v_snd_2576_);
v_a_2623_ = lean_ctor_get(v___x_2622_, 0);
lean_inc(v_a_2623_);
lean_dec_ref_known(v___x_2622_, 1);
v_a_2593_ = v_a_2623_;
goto v___jp_2592_;
}
else
{
lean_object* v_a_2624_; uint8_t v___x_2625_; 
v_a_2624_ = lean_ctor_get(v___x_2622_, 0);
v___x_2625_ = l_Lean_Exception_isInterrupt(v_a_2624_);
if (v___x_2625_ == 0)
{
uint8_t v___x_2626_; 
lean_inc(v_a_2624_);
v___x_2626_ = l_Lean_Exception_isRuntime(v_a_2624_);
if (v___x_2626_ == 0)
{
lean_object* v___x_2627_; 
lean_dec_ref_known(v___x_2622_, 1);
v___x_2627_ = l_Lean_Meta_SavedState_restore___redArg(v_a_2621_, v_a_2567_, v_a_2569_);
if (lean_ptr_tag(v___x_2627_) == 0)
{
lean_dec_ref_known(v___x_2627_, 1);
v_a_2593_ = v_snd_2576_;
goto v___jp_2592_;
}
else
{
lean_object* v_a_2628_; lean_object* v___x_2630_; uint8_t v_isShared_2631_; uint8_t v_isSharedCheck_2635_; 
lean_dec(v___x_2591_);
lean_dec(v_fst_2589_);
lean_del_object(v___x_2587_);
lean_dec(v_snd_2576_);
v_a_2628_ = lean_ctor_get(v___x_2627_, 0);
v_isSharedCheck_2635_ = !lean_is_exclusive(v___x_2627_);
if (v_isSharedCheck_2635_ == 0)
{
v___x_2630_ = v___x_2627_;
v_isShared_2631_ = v_isSharedCheck_2635_;
goto v_resetjp_2629_;
}
else
{
lean_inc(v_a_2628_);
lean_dec(v___x_2627_);
v___x_2630_ = lean_box(0);
v_isShared_2631_ = v_isSharedCheck_2635_;
goto v_resetjp_2629_;
}
v_resetjp_2629_:
{
lean_object* v___x_2633_; 
if (v_isShared_2631_ == 0)
{
v___x_2633_ = v___x_2630_;
goto v_reusejp_2632_;
}
else
{
lean_object* v_reuseFailAlloc_2634_; 
v_reuseFailAlloc_2634_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2634_, 0, v_a_2628_);
v___x_2633_ = v_reuseFailAlloc_2634_;
goto v_reusejp_2632_;
}
v_reusejp_2632_:
{
return v___x_2633_;
}
}
}
}
else
{
lean_dec(v_a_2621_);
lean_dec(v___x_2591_);
lean_dec(v_fst_2589_);
lean_del_object(v___x_2587_);
lean_dec(v_snd_2576_);
return v___x_2622_;
}
}
else
{
lean_dec(v_a_2621_);
lean_dec(v___x_2591_);
lean_dec(v_fst_2589_);
lean_del_object(v___x_2587_);
lean_dec(v_snd_2576_);
return v___x_2622_;
}
}
}
else
{
lean_object* v_a_2636_; lean_object* v___x_2638_; uint8_t v_isShared_2639_; uint8_t v_isSharedCheck_2643_; 
lean_dec(v___x_2604_);
lean_dec(v___x_2591_);
lean_dec(v_fst_2589_);
lean_del_object(v___x_2587_);
lean_dec(v_snd_2576_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec(v_trace_2561_);
lean_dec_ref(v_cfg_2560_);
v_a_2636_ = lean_ctor_get(v___x_2620_, 0);
v_isSharedCheck_2643_ = !lean_is_exclusive(v___x_2620_);
if (v_isSharedCheck_2643_ == 0)
{
v___x_2638_ = v___x_2620_;
v_isShared_2639_ = v_isSharedCheck_2643_;
goto v_resetjp_2637_;
}
else
{
lean_inc(v_a_2636_);
lean_dec(v___x_2620_);
v___x_2638_ = lean_box(0);
v_isShared_2639_ = v_isSharedCheck_2643_;
goto v_resetjp_2637_;
}
v_resetjp_2637_:
{
lean_object* v___x_2641_; 
if (v_isShared_2639_ == 0)
{
v___x_2641_ = v___x_2638_;
goto v_reusejp_2640_;
}
else
{
lean_object* v_reuseFailAlloc_2642_; 
v_reuseFailAlloc_2642_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2642_, 0, v_a_2636_);
v___x_2641_ = v_reuseFailAlloc_2642_;
goto v_reusejp_2640_;
}
v_reusejp_2640_:
{
return v___x_2641_;
}
}
}
}
else
{
lean_del_object(v___x_2587_);
goto v___jp_2605_;
}
}
v___jp_2605_:
{
uint8_t v___x_2606_; 
v___x_2606_ = l_List_isEmpty___redArg(v_fst_2589_);
lean_dec(v_fst_2589_);
if (v___x_2606_ == 0)
{
lean_object* v___x_2607_; lean_object* v___x_2608_; 
lean_dec(v___x_2604_);
lean_dec(v___x_2591_);
lean_dec(v_snd_2576_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec(v_trace_2561_);
lean_dec_ref(v_cfg_2560_);
v___x_2607_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2);
v___x_2608_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v___x_2607_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
return v___x_2608_;
}
else
{
lean_object* v___x_2609_; 
v___x_2609_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2560_, v_trace_2561_, v_next_2562_, v_orig_2563_, v___x_2604_, v_snd_2576_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
if (lean_ptr_tag(v___x_2609_) == 0)
{
lean_object* v_a_2610_; lean_object* v___x_2612_; uint8_t v_isShared_2613_; uint8_t v_isSharedCheck_2618_; 
v_a_2610_ = lean_ctor_get(v___x_2609_, 0);
v_isSharedCheck_2618_ = !lean_is_exclusive(v___x_2609_);
if (v_isSharedCheck_2618_ == 0)
{
v___x_2612_ = v___x_2609_;
v_isShared_2613_ = v_isSharedCheck_2618_;
goto v_resetjp_2611_;
}
else
{
lean_inc(v_a_2610_);
lean_dec(v___x_2609_);
v___x_2612_ = lean_box(0);
v_isShared_2613_ = v_isSharedCheck_2618_;
goto v_resetjp_2611_;
}
v_resetjp_2611_:
{
lean_object* v___x_2614_; lean_object* v___x_2616_; 
v___x_2614_ = l_List_appendTR___redArg(v___x_2591_, v_a_2610_);
if (v_isShared_2613_ == 0)
{
lean_ctor_set(v___x_2612_, 0, v___x_2614_);
v___x_2616_ = v___x_2612_;
goto v_reusejp_2615_;
}
else
{
lean_object* v_reuseFailAlloc_2617_; 
v_reuseFailAlloc_2617_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2617_, 0, v___x_2614_);
v___x_2616_ = v_reuseFailAlloc_2617_;
goto v_reusejp_2615_;
}
v_reusejp_2615_:
{
return v___x_2616_;
}
}
}
else
{
lean_dec(v___x_2591_);
return v___x_2609_;
}
}
}
}
else
{
lean_dec(v___x_2591_);
lean_dec(v_fst_2589_);
lean_del_object(v___x_2587_);
lean_dec(v_snd_2576_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec(v_trace_2561_);
lean_dec_ref(v_cfg_2560_);
return v___x_2600_;
}
v___jp_2592_:
{
lean_object* v___x_2594_; lean_object* v___x_2595_; lean_object* v___x_2597_; 
v___x_2594_ = l_List_appendTR___redArg(v___x_2591_, v_fst_2589_);
v___x_2595_ = l_List_appendTR___redArg(v___x_2594_, v_a_2593_);
if (v_isShared_2588_ == 0)
{
lean_ctor_set(v___x_2587_, 0, v___x_2595_);
v___x_2597_ = v___x_2587_;
goto v_reusejp_2596_;
}
else
{
lean_object* v_reuseFailAlloc_2598_; 
v_reuseFailAlloc_2598_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2598_, 0, v___x_2595_);
v___x_2597_ = v_reuseFailAlloc_2598_;
goto v_reusejp_2596_;
}
v_reusejp_2596_:
{
return v___x_2597_;
}
}
}
}
else
{
lean_object* v_a_2645_; lean_object* v___x_2647_; uint8_t v_isShared_2648_; uint8_t v_isSharedCheck_2652_; 
lean_dec(v_snd_2576_);
lean_dec(v_goals_2564_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec(v_trace_2561_);
lean_dec_ref(v_cfg_2560_);
v_a_2645_ = lean_ctor_get(v___x_2584_, 0);
v_isSharedCheck_2652_ = !lean_is_exclusive(v___x_2584_);
if (v_isSharedCheck_2652_ == 0)
{
v___x_2647_ = v___x_2584_;
v_isShared_2648_ = v_isSharedCheck_2652_;
goto v_resetjp_2646_;
}
else
{
lean_inc(v_a_2645_);
lean_dec(v___x_2584_);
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
lean_object* v_inheritedTraceOptions_2653_; lean_object* v___f_2654_; lean_object* v___x_2655_; lean_object* v___x_2656_; lean_object* v___x_2657_; uint8_t v___x_2658_; lean_object* v___y_2660_; lean_object* v___y_2661_; lean_object* v_a_2662_; lean_object* v___y_2674_; lean_object* v___y_2675_; lean_object* v_a_2676_; lean_object* v___y_2679_; lean_object* v___y_2680_; lean_object* v___y_2681_; lean_object* v___y_2682_; lean_object* v_a_2683_; lean_object* v___y_2687_; lean_object* v___y_2688_; lean_object* v_a_2689_; lean_object* v___y_2692_; lean_object* v___y_2693_; lean_object* v___y_2694_; lean_object* v___y_2698_; lean_object* v___y_2699_; lean_object* v___y_2700_; uint8_t v___y_2701_; lean_object* v___y_2702_; lean_object* v___y_2703_; lean_object* v_a_2704_; lean_object* v___y_2714_; lean_object* v___y_2715_; lean_object* v___y_2716_; uint8_t v___y_2717_; lean_object* v___y_2718_; lean_object* v___y_2719_; lean_object* v_a_2720_; lean_object* v___y_2723_; lean_object* v___y_2724_; lean_object* v___y_2725_; uint8_t v___y_2726_; lean_object* v___y_2727_; lean_object* v___y_2728_; lean_object* v_a_2729_; lean_object* v___y_2732_; lean_object* v___y_2733_; lean_object* v___y_2734_; lean_object* v___y_2735_; lean_object* v___y_2736_; lean_object* v___y_2737_; uint8_t v___y_2738_; lean_object* v___y_2739_; lean_object* v___y_2740_; lean_object* v___y_2751_; lean_object* v___y_2752_; lean_object* v___y_2753_; lean_object* v___y_2754_; lean_object* v___y_2755_; uint8_t v___y_2756_; lean_object* v___y_2757_; lean_object* v___y_2758_; lean_object* v_a_2759_; lean_object* v___y_2763_; lean_object* v___y_2764_; lean_object* v___y_2765_; lean_object* v___y_2766_; lean_object* v___y_2767_; uint8_t v___y_2768_; uint8_t v___y_2769_; lean_object* v___y_2770_; lean_object* v___y_2793_; lean_object* v___y_2794_; lean_object* v___y_2795_; lean_object* v___y_2796_; lean_object* v___y_2797_; lean_object* v___y_2806_; lean_object* v___y_2807_; lean_object* v_a_2808_; lean_object* v___y_2821_; lean_object* v___y_2822_; lean_object* v_a_2823_; lean_object* v___y_2826_; lean_object* v___y_2827_; lean_object* v_a_2828_; lean_object* v___y_2831_; lean_object* v___y_2832_; lean_object* v___y_2833_; lean_object* v___y_2834_; lean_object* v_a_2835_; lean_object* v___y_2839_; lean_object* v___y_2840_; lean_object* v___y_2841_; lean_object* v___y_2845_; lean_object* v___y_2846_; lean_object* v___y_2847_; lean_object* v___y_2848_; lean_object* v___y_2849_; lean_object* v___y_2858_; lean_object* v___y_2859_; lean_object* v___y_2860_; lean_object* v___y_2861_; uint8_t v___y_2862_; lean_object* v___y_2863_; lean_object* v_a_2864_; lean_object* v___y_2877_; lean_object* v___y_2878_; lean_object* v___y_2879_; uint8_t v___y_2880_; lean_object* v___y_2881_; lean_object* v___y_2882_; lean_object* v_a_2883_; lean_object* v___y_2886_; lean_object* v___y_2887_; lean_object* v___y_2888_; uint8_t v___y_2889_; lean_object* v___y_2890_; lean_object* v___y_2891_; lean_object* v_a_2892_; lean_object* v___y_2895_; lean_object* v___y_2896_; lean_object* v___y_2897_; lean_object* v___y_2898_; lean_object* v___y_2899_; uint8_t v___y_2900_; lean_object* v___y_2901_; lean_object* v___y_2902_; lean_object* v_a_2903_; lean_object* v___y_2907_; lean_object* v___y_2908_; lean_object* v___y_2909_; lean_object* v___y_2910_; lean_object* v___y_2911_; lean_object* v___y_2912_; uint8_t v___y_2913_; lean_object* v___y_2914_; lean_object* v___y_2915_; lean_object* v___y_2926_; lean_object* v___y_2927_; lean_object* v___y_2928_; lean_object* v___y_2929_; uint8_t v___y_2930_; lean_object* v___y_2931_; lean_object* v___y_2932_; 
v_inheritedTraceOptions_2653_ = lean_ctor_get(v_toCold_2581_, 11);
lean_inc(v_snd_2576_);
lean_inc(v_fst_2575_);
v___f_2654_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___boxed), 8, 2);
lean_closure_set(v___f_2654_, 0, v_fst_2575_);
lean_closure_set(v___f_2654_, 1, v_snd_2576_);
v___x_2655_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__8));
v___x_2656_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_2561_);
v___x_2657_ = l_Lean_Name_append(v___x_2656_, v_trace_2561_);
v___x_2658_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2653_, v_options_2582_, v___x_2657_);
lean_dec(v___x_2657_);
if (v___x_2658_ == 0)
{
lean_object* v___x_3023_; uint8_t v___x_3024_; 
v___x_3023_ = l_Lean_trace_profiler;
v___x_3024_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_2582_, v___x_3023_);
if (v___x_3024_ == 0)
{
lean_object* v___x_3025_; 
lean_dec_ref(v___f_2654_);
lean_del_object(v___x_2578_);
v___x_3025_ = l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___redArg(v_fst_2575_, v___f_2571_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
if (lean_ptr_tag(v___x_3025_) == 0)
{
lean_object* v_a_3026_; lean_object* v___x_3028_; uint8_t v_isShared_3029_; uint8_t v_isSharedCheck_3205_; 
v_a_3026_ = lean_ctor_get(v___x_3025_, 0);
v_isSharedCheck_3205_ = !lean_is_exclusive(v___x_3025_);
if (v_isSharedCheck_3205_ == 0)
{
v___x_3028_ = v___x_3025_;
v_isShared_3029_ = v_isSharedCheck_3205_;
goto v_resetjp_3027_;
}
else
{
lean_inc(v_a_3026_);
lean_dec(v___x_3025_);
v___x_3028_ = lean_box(0);
v_isShared_3029_ = v_isSharedCheck_3205_;
goto v_resetjp_3027_;
}
v_resetjp_3027_:
{
lean_object* v_fst_3030_; lean_object* v_snd_3031_; lean_object* v___x_3033_; uint8_t v_isShared_3034_; uint8_t v_isSharedCheck_3204_; 
v_fst_3030_ = lean_ctor_get(v_a_3026_, 0);
v_snd_3031_ = lean_ctor_get(v_a_3026_, 1);
v_isSharedCheck_3204_ = !lean_is_exclusive(v_a_3026_);
if (v_isSharedCheck_3204_ == 0)
{
v___x_3033_ = v_a_3026_;
v_isShared_3034_ = v_isSharedCheck_3204_;
goto v_resetjp_3032_;
}
else
{
lean_inc(v_snd_3031_);
lean_inc(v_fst_3030_);
lean_dec(v_a_3026_);
v___x_3033_ = lean_box(0);
v_isShared_3034_ = v_isSharedCheck_3204_;
goto v_resetjp_3032_;
}
v_resetjp_3032_:
{
lean_object* v___x_3035_; lean_object* v_a_3037_; lean_object* v___x_3043_; 
v___x_3035_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__3(v_snd_3031_, v___x_2572_);
v___x_3043_ = lean_box(0);
if (v___x_2658_ == 0)
{
lean_object* v___x_3044_; 
lean_del_object(v___x_3033_);
v___x_3044_ = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(v_hasTrace_2583_, v___x_2580_, v_goals_2564_, v___x_3043_, v_a_2567_);
if (lean_ptr_tag(v___x_3044_) == 0)
{
lean_object* v_a_3045_; uint8_t v_commitIndependentGoals_3046_; lean_object* v___x_3047_; lean_object* v___x_3048_; 
v_a_3045_ = lean_ctor_get(v___x_3044_, 0);
lean_inc(v_a_3045_);
lean_dec_ref_known(v___x_3044_, 1);
v_commitIndependentGoals_3046_ = lean_ctor_get_uint8(v_cfg_2560_, sizeof(void*)*4);
v___x_3047_ = l_List_reverse___redArg(v_a_3045_);
lean_inc(v___x_3035_);
v___x_3048_ = l_List_appendTR___redArg(v___x_3047_, v___x_3035_);
if (v_commitIndependentGoals_3046_ == 0)
{
lean_del_object(v___x_3028_);
goto v___jp_3049_;
}
else
{
uint8_t v___x_3063_; 
v___x_3063_ = l_List_isEmpty___redArg(v___x_3035_);
if (v___x_3063_ == 0)
{
lean_object* v___x_3064_; 
v___x_3064_ = l_Lean_Meta_saveState___redArg(v_a_2567_, v_a_2569_);
if (lean_ptr_tag(v___x_3064_) == 0)
{
lean_object* v_a_3065_; lean_object* v___x_3066_; 
v_a_3065_ = lean_ctor_get(v___x_3064_, 0);
lean_inc(v_a_3065_);
lean_dec_ref_known(v___x_3064_, 1);
lean_inc(v_snd_2576_);
v___x_3066_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2560_, v_trace_2561_, v_next_2562_, v_orig_2563_, v___x_3048_, v_snd_2576_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
if (lean_ptr_tag(v___x_3066_) == 0)
{
lean_object* v_a_3067_; 
lean_dec(v_a_3065_);
lean_dec(v_snd_2576_);
v_a_3067_ = lean_ctor_get(v___x_3066_, 0);
lean_inc(v_a_3067_);
lean_dec_ref_known(v___x_3066_, 1);
v_a_3037_ = v_a_3067_;
goto v___jp_3036_;
}
else
{
lean_object* v_a_3068_; uint8_t v___x_3069_; 
v_a_3068_ = lean_ctor_get(v___x_3066_, 0);
v___x_3069_ = l_Lean_Exception_isInterrupt(v_a_3068_);
if (v___x_3069_ == 0)
{
uint8_t v___x_3070_; 
lean_inc(v_a_3068_);
v___x_3070_ = l_Lean_Exception_isRuntime(v_a_3068_);
if (v___x_3070_ == 0)
{
lean_object* v___x_3071_; 
lean_dec_ref_known(v___x_3066_, 1);
v___x_3071_ = l_Lean_Meta_SavedState_restore___redArg(v_a_3065_, v_a_2567_, v_a_2569_);
if (lean_ptr_tag(v___x_3071_) == 0)
{
lean_dec_ref_known(v___x_3071_, 1);
v_a_3037_ = v_snd_2576_;
goto v___jp_3036_;
}
else
{
lean_object* v_a_3072_; lean_object* v___x_3074_; uint8_t v_isShared_3075_; uint8_t v_isSharedCheck_3079_; 
lean_dec(v___x_3035_);
lean_dec(v_fst_3030_);
lean_del_object(v___x_3028_);
lean_dec(v_snd_2576_);
v_a_3072_ = lean_ctor_get(v___x_3071_, 0);
v_isSharedCheck_3079_ = !lean_is_exclusive(v___x_3071_);
if (v_isSharedCheck_3079_ == 0)
{
v___x_3074_ = v___x_3071_;
v_isShared_3075_ = v_isSharedCheck_3079_;
goto v_resetjp_3073_;
}
else
{
lean_inc(v_a_3072_);
lean_dec(v___x_3071_);
v___x_3074_ = lean_box(0);
v_isShared_3075_ = v_isSharedCheck_3079_;
goto v_resetjp_3073_;
}
v_resetjp_3073_:
{
lean_object* v___x_3077_; 
if (v_isShared_3075_ == 0)
{
v___x_3077_ = v___x_3074_;
goto v_reusejp_3076_;
}
else
{
lean_object* v_reuseFailAlloc_3078_; 
v_reuseFailAlloc_3078_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3078_, 0, v_a_3072_);
v___x_3077_ = v_reuseFailAlloc_3078_;
goto v_reusejp_3076_;
}
v_reusejp_3076_:
{
return v___x_3077_;
}
}
}
}
else
{
lean_dec(v_a_3065_);
lean_dec(v___x_3035_);
lean_dec(v_fst_3030_);
lean_del_object(v___x_3028_);
lean_dec(v_snd_2576_);
return v___x_3066_;
}
}
else
{
lean_dec(v_a_3065_);
lean_dec(v___x_3035_);
lean_dec(v_fst_3030_);
lean_del_object(v___x_3028_);
lean_dec(v_snd_2576_);
return v___x_3066_;
}
}
}
else
{
lean_object* v_a_3080_; lean_object* v___x_3082_; uint8_t v_isShared_3083_; uint8_t v_isSharedCheck_3087_; 
lean_dec(v___x_3048_);
lean_dec(v___x_3035_);
lean_dec(v_fst_3030_);
lean_del_object(v___x_3028_);
lean_dec(v_snd_2576_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec(v_trace_2561_);
lean_dec_ref(v_cfg_2560_);
v_a_3080_ = lean_ctor_get(v___x_3064_, 0);
v_isSharedCheck_3087_ = !lean_is_exclusive(v___x_3064_);
if (v_isSharedCheck_3087_ == 0)
{
v___x_3082_ = v___x_3064_;
v_isShared_3083_ = v_isSharedCheck_3087_;
goto v_resetjp_3081_;
}
else
{
lean_inc(v_a_3080_);
lean_dec(v___x_3064_);
v___x_3082_ = lean_box(0);
v_isShared_3083_ = v_isSharedCheck_3087_;
goto v_resetjp_3081_;
}
v_resetjp_3081_:
{
lean_object* v___x_3085_; 
if (v_isShared_3083_ == 0)
{
v___x_3085_ = v___x_3082_;
goto v_reusejp_3084_;
}
else
{
lean_object* v_reuseFailAlloc_3086_; 
v_reuseFailAlloc_3086_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3086_, 0, v_a_3080_);
v___x_3085_ = v_reuseFailAlloc_3086_;
goto v_reusejp_3084_;
}
v_reusejp_3084_:
{
return v___x_3085_;
}
}
}
}
else
{
lean_del_object(v___x_3028_);
goto v___jp_3049_;
}
}
v___jp_3049_:
{
uint8_t v___x_3050_; 
v___x_3050_ = l_List_isEmpty___redArg(v_fst_3030_);
lean_dec(v_fst_3030_);
if (v___x_3050_ == 0)
{
lean_object* v___x_3051_; lean_object* v___x_3052_; 
lean_dec(v___x_3048_);
lean_dec(v___x_3035_);
lean_dec(v_snd_2576_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec(v_trace_2561_);
lean_dec_ref(v_cfg_2560_);
v___x_3051_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2);
v___x_3052_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v___x_3051_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
return v___x_3052_;
}
else
{
lean_object* v___x_3053_; 
v___x_3053_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2560_, v_trace_2561_, v_next_2562_, v_orig_2563_, v___x_3048_, v_snd_2576_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
if (lean_ptr_tag(v___x_3053_) == 0)
{
lean_object* v_a_3054_; lean_object* v___x_3056_; uint8_t v_isShared_3057_; uint8_t v_isSharedCheck_3062_; 
v_a_3054_ = lean_ctor_get(v___x_3053_, 0);
v_isSharedCheck_3062_ = !lean_is_exclusive(v___x_3053_);
if (v_isSharedCheck_3062_ == 0)
{
v___x_3056_ = v___x_3053_;
v_isShared_3057_ = v_isSharedCheck_3062_;
goto v_resetjp_3055_;
}
else
{
lean_inc(v_a_3054_);
lean_dec(v___x_3053_);
v___x_3056_ = lean_box(0);
v_isShared_3057_ = v_isSharedCheck_3062_;
goto v_resetjp_3055_;
}
v_resetjp_3055_:
{
lean_object* v___x_3058_; lean_object* v___x_3060_; 
v___x_3058_ = l_List_appendTR___redArg(v___x_3035_, v_a_3054_);
if (v_isShared_3057_ == 0)
{
lean_ctor_set(v___x_3056_, 0, v___x_3058_);
v___x_3060_ = v___x_3056_;
goto v_reusejp_3059_;
}
else
{
lean_object* v_reuseFailAlloc_3061_; 
v_reuseFailAlloc_3061_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3061_, 0, v___x_3058_);
v___x_3060_ = v_reuseFailAlloc_3061_;
goto v_reusejp_3059_;
}
v_reusejp_3059_:
{
return v___x_3060_;
}
}
}
else
{
lean_dec(v___x_3035_);
return v___x_3053_;
}
}
}
}
else
{
lean_dec(v___x_3035_);
lean_dec(v_fst_3030_);
lean_del_object(v___x_3028_);
lean_dec(v_snd_2576_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec(v_trace_2561_);
lean_dec_ref(v_cfg_2560_);
return v___x_3044_;
}
}
else
{
lean_object* v___f_3088_; lean_object* v___x_3089_; 
lean_del_object(v___x_3028_);
lean_inc(v___x_3035_);
lean_inc(v_fst_3030_);
v___f_3088_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___boxed), 8, 2);
lean_closure_set(v___f_3088_, 0, v_fst_3030_);
lean_closure_set(v___f_3088_, 1, v___x_3035_);
v___x_3089_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_2569_);
if (lean_ptr_tag(v___x_3089_) == 0)
{
lean_object* v_a_3090_; lean_object* v___x_3091_; uint8_t v___x_3092_; 
v_a_3090_ = lean_ctor_get(v___x_3089_, 0);
lean_inc(v_a_3090_);
lean_dec_ref_known(v___x_3089_, 1);
v___x_3091_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3092_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_2582_, v___x_3091_);
if (v___x_3092_ == 0)
{
lean_object* v___x_3093_; lean_object* v_a_3095_; lean_object* v_a_3110_; lean_object* v_a_3113_; lean_object* v_a_3117_; lean_object* v___x_3119_; 
v___x_3093_ = lean_io_mono_nanos_now();
v___x_3119_ = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(v_hasTrace_2583_, v___x_2580_, v_goals_2564_, v___x_3043_, v_a_2567_);
if (lean_ptr_tag(v___x_3119_) == 0)
{
lean_object* v_a_3120_; uint8_t v_commitIndependentGoals_3121_; lean_object* v___x_3122_; lean_object* v___x_3123_; 
v_a_3120_ = lean_ctor_get(v___x_3119_, 0);
lean_inc(v_a_3120_);
lean_dec_ref_known(v___x_3119_, 1);
v_commitIndependentGoals_3121_ = lean_ctor_get_uint8(v_cfg_2560_, sizeof(void*)*4);
v___x_3122_ = l_List_reverse___redArg(v_a_3120_);
lean_inc(v___x_3035_);
v___x_3123_ = l_List_appendTR___redArg(v___x_3122_, v___x_3035_);
if (v_commitIndependentGoals_3121_ == 0)
{
goto v___jp_3124_;
}
else
{
uint8_t v___x_3134_; 
v___x_3134_ = l_List_isEmpty___redArg(v___x_3035_);
if (v___x_3134_ == 0)
{
lean_object* v___x_3135_; 
v___x_3135_ = l_Lean_Meta_saveState___redArg(v_a_2567_, v_a_2569_);
if (lean_ptr_tag(v___x_3135_) == 0)
{
lean_object* v_a_3136_; lean_object* v___x_3137_; 
v_a_3136_ = lean_ctor_get(v___x_3135_, 0);
lean_inc(v_a_3136_);
lean_dec_ref_known(v___x_3135_, 1);
lean_inc(v_snd_2576_);
lean_inc(v_trace_2561_);
v___x_3137_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2560_, v_trace_2561_, v_next_2562_, v_orig_2563_, v___x_3123_, v_snd_2576_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
if (lean_ptr_tag(v___x_3137_) == 0)
{
lean_object* v_a_3138_; 
lean_dec(v_a_3136_);
lean_dec(v_snd_2576_);
v_a_3138_ = lean_ctor_get(v___x_3137_, 0);
lean_inc(v_a_3138_);
lean_dec_ref_known(v___x_3137_, 1);
v_a_3113_ = v_a_3138_;
goto v___jp_3112_;
}
else
{
lean_object* v_a_3139_; uint8_t v___x_3140_; 
v_a_3139_ = lean_ctor_get(v___x_3137_, 0);
lean_inc(v_a_3139_);
lean_dec_ref_known(v___x_3137_, 1);
v___x_3140_ = l_Lean_Exception_isInterrupt(v_a_3139_);
if (v___x_3140_ == 0)
{
uint8_t v___x_3141_; 
lean_inc(v_a_3139_);
v___x_3141_ = l_Lean_Exception_isRuntime(v_a_3139_);
if (v___x_3141_ == 0)
{
lean_object* v___x_3142_; 
lean_dec(v_a_3139_);
v___x_3142_ = l_Lean_Meta_SavedState_restore___redArg(v_a_3136_, v_a_2567_, v_a_2569_);
if (lean_ptr_tag(v___x_3142_) == 0)
{
lean_dec_ref_known(v___x_3142_, 1);
v_a_3113_ = v_snd_2576_;
goto v___jp_3112_;
}
else
{
lean_object* v_a_3143_; 
lean_dec(v___x_3035_);
lean_dec(v_fst_3030_);
lean_dec(v_snd_2576_);
v_a_3143_ = lean_ctor_get(v___x_3142_, 0);
lean_inc(v_a_3143_);
lean_dec_ref_known(v___x_3142_, 1);
v_a_3117_ = v_a_3143_;
goto v___jp_3116_;
}
}
else
{
lean_dec(v_a_3136_);
lean_dec(v___x_3035_);
lean_dec(v_fst_3030_);
lean_dec(v_snd_2576_);
v_a_3117_ = v_a_3139_;
goto v___jp_3116_;
}
}
else
{
lean_dec(v_a_3136_);
lean_dec(v___x_3035_);
lean_dec(v_fst_3030_);
lean_dec(v_snd_2576_);
v_a_3117_ = v_a_3139_;
goto v___jp_3116_;
}
}
}
else
{
lean_object* v_a_3144_; 
lean_dec(v___x_3123_);
lean_dec(v___x_3035_);
lean_dec(v_fst_3030_);
lean_dec(v_snd_2576_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec_ref(v_cfg_2560_);
v_a_3144_ = lean_ctor_get(v___x_3135_, 0);
lean_inc(v_a_3144_);
lean_dec_ref_known(v___x_3135_, 1);
v_a_3117_ = v_a_3144_;
goto v___jp_3116_;
}
}
else
{
goto v___jp_3124_;
}
}
v___jp_3124_:
{
uint8_t v___x_3125_; 
v___x_3125_ = l_List_isEmpty___redArg(v_fst_3030_);
lean_dec(v_fst_3030_);
if (v___x_3125_ == 0)
{
lean_object* v___x_3126_; lean_object* v___x_3127_; 
lean_dec(v___x_3123_);
lean_dec(v___x_3035_);
lean_dec(v_snd_2576_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec_ref(v_cfg_2560_);
v___x_3126_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2);
v___x_3127_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v___x_3126_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
if (lean_ptr_tag(v___x_3127_) == 0)
{
lean_object* v_a_3128_; 
v_a_3128_ = lean_ctor_get(v___x_3127_, 0);
lean_inc(v_a_3128_);
lean_dec_ref_known(v___x_3127_, 1);
v_a_3110_ = v_a_3128_;
goto v___jp_3109_;
}
else
{
lean_object* v_a_3129_; 
v_a_3129_ = lean_ctor_get(v___x_3127_, 0);
lean_inc(v_a_3129_);
lean_dec_ref_known(v___x_3127_, 1);
v_a_3117_ = v_a_3129_;
goto v___jp_3116_;
}
}
else
{
lean_object* v___x_3130_; 
lean_inc(v_trace_2561_);
v___x_3130_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2560_, v_trace_2561_, v_next_2562_, v_orig_2563_, v___x_3123_, v_snd_2576_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
if (lean_ptr_tag(v___x_3130_) == 0)
{
lean_object* v_a_3131_; lean_object* v___x_3132_; 
v_a_3131_ = lean_ctor_get(v___x_3130_, 0);
lean_inc(v_a_3131_);
lean_dec_ref_known(v___x_3130_, 1);
v___x_3132_ = l_List_appendTR___redArg(v___x_3035_, v_a_3131_);
v_a_3110_ = v___x_3132_;
goto v___jp_3109_;
}
else
{
lean_object* v_a_3133_; 
lean_dec(v___x_3035_);
v_a_3133_ = lean_ctor_get(v___x_3130_, 0);
lean_inc(v_a_3133_);
lean_dec_ref_known(v___x_3130_, 1);
v_a_3117_ = v_a_3133_;
goto v___jp_3116_;
}
}
}
}
else
{
lean_object* v_a_3145_; 
lean_dec(v___x_3035_);
lean_dec(v_fst_3030_);
lean_dec(v_snd_2576_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec_ref(v_cfg_2560_);
v_a_3145_ = lean_ctor_get(v___x_3119_, 0);
lean_inc(v_a_3145_);
lean_dec_ref_known(v___x_3119_, 1);
v_a_3117_ = v_a_3145_;
goto v___jp_3116_;
}
v___jp_3094_:
{
lean_object* v___x_3096_; double v___x_3097_; double v___x_3098_; double v___x_3099_; double v___x_3100_; double v___x_3101_; lean_object* v___x_3102_; lean_object* v___x_3103_; lean_object* v___x_3105_; 
v___x_3096_ = lean_io_mono_nanos_now();
v___x_3097_ = lean_float_of_nat(v___x_3093_);
lean_dec(v___x_3093_);
v___x_3098_ = lean_float_of_bits(4741671816366391296ULL);
v___x_3099_ = lean_float_div(v___x_3097_, v___x_3098_);
v___x_3100_ = lean_float_of_nat(v___x_3096_);
lean_dec(v___x_3096_);
v___x_3101_ = lean_float_div(v___x_3100_, v___x_3098_);
v___x_3102_ = lean_box_float(v___x_3099_);
v___x_3103_ = lean_box_float(v___x_3101_);
if (v_isShared_3034_ == 0)
{
lean_ctor_set(v___x_3033_, 1, v___x_3103_);
lean_ctor_set(v___x_3033_, 0, v___x_3102_);
v___x_3105_ = v___x_3033_;
goto v_reusejp_3104_;
}
else
{
lean_object* v_reuseFailAlloc_3108_; 
v_reuseFailAlloc_3108_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3108_, 0, v___x_3102_);
lean_ctor_set(v_reuseFailAlloc_3108_, 1, v___x_3103_);
v___x_3105_ = v_reuseFailAlloc_3108_;
goto v_reusejp_3104_;
}
v_reusejp_3104_:
{
lean_object* v___x_3106_; lean_object* v___x_3107_; 
v___x_3106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3106_, 0, v_a_3095_);
lean_ctor_set(v___x_3106_, 1, v___x_3105_);
v___x_3107_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_2561_, v_hasTrace_2583_, v___x_2655_, v_options_2582_, v___x_2658_, v_a_3090_, v___f_3088_, v___x_3106_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
return v___x_3107_;
}
}
v___jp_3109_:
{
lean_object* v___x_3111_; 
v___x_3111_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3111_, 0, v_a_3110_);
v_a_3095_ = v___x_3111_;
goto v___jp_3094_;
}
v___jp_3112_:
{
lean_object* v___x_3114_; lean_object* v___x_3115_; 
v___x_3114_ = l_List_appendTR___redArg(v___x_3035_, v_fst_3030_);
v___x_3115_ = l_List_appendTR___redArg(v___x_3114_, v_a_3113_);
v_a_3110_ = v___x_3115_;
goto v___jp_3109_;
}
v___jp_3116_:
{
lean_object* v___x_3118_; 
v___x_3118_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3118_, 0, v_a_3117_);
v_a_3095_ = v___x_3118_;
goto v___jp_3094_;
}
}
else
{
lean_object* v___x_3146_; lean_object* v_a_3148_; lean_object* v_a_3160_; lean_object* v_a_3163_; lean_object* v_a_3167_; lean_object* v___x_3169_; 
v___x_3146_ = lean_io_get_num_heartbeats();
v___x_3169_ = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(v_hasTrace_2583_, v___x_2580_, v_goals_2564_, v___x_3043_, v_a_2567_);
if (lean_ptr_tag(v___x_3169_) == 0)
{
lean_object* v_a_3170_; uint8_t v_commitIndependentGoals_3171_; lean_object* v___x_3172_; lean_object* v___x_3173_; 
v_a_3170_ = lean_ctor_get(v___x_3169_, 0);
lean_inc(v_a_3170_);
lean_dec_ref_known(v___x_3169_, 1);
v_commitIndependentGoals_3171_ = lean_ctor_get_uint8(v_cfg_2560_, sizeof(void*)*4);
v___x_3172_ = l_List_reverse___redArg(v_a_3170_);
lean_inc(v___x_3035_);
v___x_3173_ = l_List_appendTR___redArg(v___x_3172_, v___x_3035_);
if (v_commitIndependentGoals_3171_ == 0)
{
goto v___jp_3174_;
}
else
{
uint8_t v___x_3184_; 
v___x_3184_ = l_List_isEmpty___redArg(v___x_3035_);
if (v___x_3184_ == 0)
{
lean_object* v___x_3185_; 
v___x_3185_ = l_Lean_Meta_saveState___redArg(v_a_2567_, v_a_2569_);
if (lean_ptr_tag(v___x_3185_) == 0)
{
lean_object* v_a_3186_; lean_object* v___x_3187_; 
v_a_3186_ = lean_ctor_get(v___x_3185_, 0);
lean_inc(v_a_3186_);
lean_dec_ref_known(v___x_3185_, 1);
lean_inc(v_snd_2576_);
lean_inc(v_trace_2561_);
v___x_3187_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2560_, v_trace_2561_, v_next_2562_, v_orig_2563_, v___x_3173_, v_snd_2576_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
if (lean_ptr_tag(v___x_3187_) == 0)
{
lean_object* v_a_3188_; 
lean_dec(v_a_3186_);
lean_dec(v_snd_2576_);
v_a_3188_ = lean_ctor_get(v___x_3187_, 0);
lean_inc(v_a_3188_);
lean_dec_ref_known(v___x_3187_, 1);
v_a_3163_ = v_a_3188_;
goto v___jp_3162_;
}
else
{
lean_object* v_a_3189_; uint8_t v___x_3190_; 
v_a_3189_ = lean_ctor_get(v___x_3187_, 0);
lean_inc(v_a_3189_);
lean_dec_ref_known(v___x_3187_, 1);
v___x_3190_ = l_Lean_Exception_isInterrupt(v_a_3189_);
if (v___x_3190_ == 0)
{
uint8_t v___x_3191_; 
lean_inc(v_a_3189_);
v___x_3191_ = l_Lean_Exception_isRuntime(v_a_3189_);
if (v___x_3191_ == 0)
{
lean_object* v___x_3192_; 
lean_dec(v_a_3189_);
v___x_3192_ = l_Lean_Meta_SavedState_restore___redArg(v_a_3186_, v_a_2567_, v_a_2569_);
if (lean_ptr_tag(v___x_3192_) == 0)
{
lean_dec_ref_known(v___x_3192_, 1);
v_a_3163_ = v_snd_2576_;
goto v___jp_3162_;
}
else
{
lean_object* v_a_3193_; 
lean_dec(v___x_3035_);
lean_dec(v_fst_3030_);
lean_dec(v_snd_2576_);
v_a_3193_ = lean_ctor_get(v___x_3192_, 0);
lean_inc(v_a_3193_);
lean_dec_ref_known(v___x_3192_, 1);
v_a_3167_ = v_a_3193_;
goto v___jp_3166_;
}
}
else
{
lean_dec(v_a_3186_);
lean_dec(v___x_3035_);
lean_dec(v_fst_3030_);
lean_dec(v_snd_2576_);
v_a_3167_ = v_a_3189_;
goto v___jp_3166_;
}
}
else
{
lean_dec(v_a_3186_);
lean_dec(v___x_3035_);
lean_dec(v_fst_3030_);
lean_dec(v_snd_2576_);
v_a_3167_ = v_a_3189_;
goto v___jp_3166_;
}
}
}
else
{
lean_object* v_a_3194_; 
lean_dec(v___x_3173_);
lean_dec(v___x_3035_);
lean_dec(v_fst_3030_);
lean_dec(v_snd_2576_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec_ref(v_cfg_2560_);
v_a_3194_ = lean_ctor_get(v___x_3185_, 0);
lean_inc(v_a_3194_);
lean_dec_ref_known(v___x_3185_, 1);
v_a_3167_ = v_a_3194_;
goto v___jp_3166_;
}
}
else
{
goto v___jp_3174_;
}
}
v___jp_3174_:
{
uint8_t v___x_3175_; 
v___x_3175_ = l_List_isEmpty___redArg(v_fst_3030_);
lean_dec(v_fst_3030_);
if (v___x_3175_ == 0)
{
lean_object* v___x_3176_; lean_object* v___x_3177_; 
lean_dec(v___x_3173_);
lean_dec(v___x_3035_);
lean_dec(v_snd_2576_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec_ref(v_cfg_2560_);
v___x_3176_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2);
v___x_3177_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v___x_3176_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
if (lean_ptr_tag(v___x_3177_) == 0)
{
lean_object* v_a_3178_; 
v_a_3178_ = lean_ctor_get(v___x_3177_, 0);
lean_inc(v_a_3178_);
lean_dec_ref_known(v___x_3177_, 1);
v_a_3160_ = v_a_3178_;
goto v___jp_3159_;
}
else
{
lean_object* v_a_3179_; 
v_a_3179_ = lean_ctor_get(v___x_3177_, 0);
lean_inc(v_a_3179_);
lean_dec_ref_known(v___x_3177_, 1);
v_a_3167_ = v_a_3179_;
goto v___jp_3166_;
}
}
else
{
lean_object* v___x_3180_; 
lean_inc(v_trace_2561_);
v___x_3180_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2560_, v_trace_2561_, v_next_2562_, v_orig_2563_, v___x_3173_, v_snd_2576_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
if (lean_ptr_tag(v___x_3180_) == 0)
{
lean_object* v_a_3181_; lean_object* v___x_3182_; 
v_a_3181_ = lean_ctor_get(v___x_3180_, 0);
lean_inc(v_a_3181_);
lean_dec_ref_known(v___x_3180_, 1);
v___x_3182_ = l_List_appendTR___redArg(v___x_3035_, v_a_3181_);
v_a_3160_ = v___x_3182_;
goto v___jp_3159_;
}
else
{
lean_object* v_a_3183_; 
lean_dec(v___x_3035_);
v_a_3183_ = lean_ctor_get(v___x_3180_, 0);
lean_inc(v_a_3183_);
lean_dec_ref_known(v___x_3180_, 1);
v_a_3167_ = v_a_3183_;
goto v___jp_3166_;
}
}
}
}
else
{
lean_object* v_a_3195_; 
lean_dec(v___x_3035_);
lean_dec(v_fst_3030_);
lean_dec(v_snd_2576_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec_ref(v_cfg_2560_);
v_a_3195_ = lean_ctor_get(v___x_3169_, 0);
lean_inc(v_a_3195_);
lean_dec_ref_known(v___x_3169_, 1);
v_a_3167_ = v_a_3195_;
goto v___jp_3166_;
}
v___jp_3147_:
{
lean_object* v___x_3149_; double v___x_3150_; double v___x_3151_; lean_object* v___x_3152_; lean_object* v___x_3153_; lean_object* v___x_3155_; 
v___x_3149_ = lean_io_get_num_heartbeats();
v___x_3150_ = lean_float_of_nat(v___x_3146_);
lean_dec(v___x_3146_);
v___x_3151_ = lean_float_of_nat(v___x_3149_);
lean_dec(v___x_3149_);
v___x_3152_ = lean_box_float(v___x_3150_);
v___x_3153_ = lean_box_float(v___x_3151_);
if (v_isShared_3034_ == 0)
{
lean_ctor_set(v___x_3033_, 1, v___x_3153_);
lean_ctor_set(v___x_3033_, 0, v___x_3152_);
v___x_3155_ = v___x_3033_;
goto v_reusejp_3154_;
}
else
{
lean_object* v_reuseFailAlloc_3158_; 
v_reuseFailAlloc_3158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3158_, 0, v___x_3152_);
lean_ctor_set(v_reuseFailAlloc_3158_, 1, v___x_3153_);
v___x_3155_ = v_reuseFailAlloc_3158_;
goto v_reusejp_3154_;
}
v_reusejp_3154_:
{
lean_object* v___x_3156_; lean_object* v___x_3157_; 
v___x_3156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3156_, 0, v_a_3148_);
lean_ctor_set(v___x_3156_, 1, v___x_3155_);
v___x_3157_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_2561_, v_hasTrace_2583_, v___x_2655_, v_options_2582_, v___x_2658_, v_a_3090_, v___f_3088_, v___x_3156_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
return v___x_3157_;
}
}
v___jp_3159_:
{
lean_object* v___x_3161_; 
v___x_3161_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3161_, 0, v_a_3160_);
v_a_3148_ = v___x_3161_;
goto v___jp_3147_;
}
v___jp_3162_:
{
lean_object* v___x_3164_; lean_object* v___x_3165_; 
v___x_3164_ = l_List_appendTR___redArg(v___x_3035_, v_fst_3030_);
v___x_3165_ = l_List_appendTR___redArg(v___x_3164_, v_a_3163_);
v_a_3160_ = v___x_3165_;
goto v___jp_3159_;
}
v___jp_3166_:
{
lean_object* v___x_3168_; 
v___x_3168_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3168_, 0, v_a_3167_);
v_a_3148_ = v___x_3168_;
goto v___jp_3147_;
}
}
}
else
{
lean_object* v_a_3196_; lean_object* v___x_3198_; uint8_t v_isShared_3199_; uint8_t v_isSharedCheck_3203_; 
lean_dec_ref(v___f_3088_);
lean_dec(v___x_3035_);
lean_del_object(v___x_3033_);
lean_dec(v_fst_3030_);
lean_dec(v_snd_2576_);
lean_dec(v_goals_2564_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec(v_trace_2561_);
lean_dec_ref(v_cfg_2560_);
v_a_3196_ = lean_ctor_get(v___x_3089_, 0);
v_isSharedCheck_3203_ = !lean_is_exclusive(v___x_3089_);
if (v_isSharedCheck_3203_ == 0)
{
v___x_3198_ = v___x_3089_;
v_isShared_3199_ = v_isSharedCheck_3203_;
goto v_resetjp_3197_;
}
else
{
lean_inc(v_a_3196_);
lean_dec(v___x_3089_);
v___x_3198_ = lean_box(0);
v_isShared_3199_ = v_isSharedCheck_3203_;
goto v_resetjp_3197_;
}
v_resetjp_3197_:
{
lean_object* v___x_3201_; 
if (v_isShared_3199_ == 0)
{
v___x_3201_ = v___x_3198_;
goto v_reusejp_3200_;
}
else
{
lean_object* v_reuseFailAlloc_3202_; 
v_reuseFailAlloc_3202_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3202_, 0, v_a_3196_);
v___x_3201_ = v_reuseFailAlloc_3202_;
goto v_reusejp_3200_;
}
v_reusejp_3200_:
{
return v___x_3201_;
}
}
}
}
v___jp_3036_:
{
lean_object* v___x_3038_; lean_object* v___x_3039_; lean_object* v___x_3041_; 
v___x_3038_ = l_List_appendTR___redArg(v___x_3035_, v_fst_3030_);
v___x_3039_ = l_List_appendTR___redArg(v___x_3038_, v_a_3037_);
if (v_isShared_3029_ == 0)
{
lean_ctor_set(v___x_3028_, 0, v___x_3039_);
v___x_3041_ = v___x_3028_;
goto v_reusejp_3040_;
}
else
{
lean_object* v_reuseFailAlloc_3042_; 
v_reuseFailAlloc_3042_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3042_, 0, v___x_3039_);
v___x_3041_ = v_reuseFailAlloc_3042_;
goto v_reusejp_3040_;
}
v_reusejp_3040_:
{
return v___x_3041_;
}
}
}
}
}
else
{
lean_object* v_a_3206_; lean_object* v___x_3208_; uint8_t v_isShared_3209_; uint8_t v_isSharedCheck_3213_; 
lean_dec(v_snd_2576_);
lean_dec(v_goals_2564_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec(v_trace_2561_);
lean_dec_ref(v_cfg_2560_);
v_a_3206_ = lean_ctor_get(v___x_3025_, 0);
v_isSharedCheck_3213_ = !lean_is_exclusive(v___x_3025_);
if (v_isSharedCheck_3213_ == 0)
{
v___x_3208_ = v___x_3025_;
v_isShared_3209_ = v_isSharedCheck_3213_;
goto v_resetjp_3207_;
}
else
{
lean_inc(v_a_3206_);
lean_dec(v___x_3025_);
v___x_3208_ = lean_box(0);
v_isShared_3209_ = v_isSharedCheck_3213_;
goto v_resetjp_3207_;
}
v_resetjp_3207_:
{
lean_object* v___x_3211_; 
if (v_isShared_3209_ == 0)
{
v___x_3211_ = v___x_3208_;
goto v_reusejp_3210_;
}
else
{
lean_object* v_reuseFailAlloc_3212_; 
v_reuseFailAlloc_3212_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3212_, 0, v_a_3206_);
v___x_3211_ = v_reuseFailAlloc_3212_;
goto v_reusejp_3210_;
}
v_reusejp_3210_:
{
return v___x_3211_;
}
}
}
}
else
{
goto v___jp_2954_;
}
}
else
{
goto v___jp_2954_;
}
v___jp_2659_:
{
lean_object* v___x_2663_; double v___x_2664_; double v___x_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; lean_object* v___x_2669_; 
v___x_2663_ = lean_io_get_num_heartbeats();
v___x_2664_ = lean_float_of_nat(v___y_2661_);
lean_dec(v___y_2661_);
v___x_2665_ = lean_float_of_nat(v___x_2663_);
lean_dec(v___x_2663_);
v___x_2666_ = lean_box_float(v___x_2664_);
v___x_2667_ = lean_box_float(v___x_2665_);
if (v_isShared_2579_ == 0)
{
lean_ctor_set(v___x_2578_, 1, v___x_2667_);
lean_ctor_set(v___x_2578_, 0, v___x_2666_);
v___x_2669_ = v___x_2578_;
goto v_reusejp_2668_;
}
else
{
lean_object* v_reuseFailAlloc_2672_; 
v_reuseFailAlloc_2672_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2672_, 0, v___x_2666_);
lean_ctor_set(v_reuseFailAlloc_2672_, 1, v___x_2667_);
v___x_2669_ = v_reuseFailAlloc_2672_;
goto v_reusejp_2668_;
}
v_reusejp_2668_:
{
lean_object* v___x_2670_; lean_object* v___x_2671_; 
v___x_2670_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2670_, 0, v_a_2662_);
lean_ctor_set(v___x_2670_, 1, v___x_2669_);
v___x_2671_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_2561_, v_hasTrace_2583_, v___x_2655_, v_options_2582_, v___x_2658_, v___y_2660_, v___f_2654_, v___x_2670_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
return v___x_2671_;
}
}
v___jp_2673_:
{
lean_object* v___x_2677_; 
v___x_2677_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2677_, 0, v_a_2676_);
v___y_2660_ = v___y_2674_;
v___y_2661_ = v___y_2675_;
v_a_2662_ = v___x_2677_;
goto v___jp_2659_;
}
v___jp_2678_:
{
lean_object* v___x_2684_; lean_object* v___x_2685_; 
v___x_2684_ = l_List_appendTR___redArg(v___y_2679_, v___y_2681_);
v___x_2685_ = l_List_appendTR___redArg(v___x_2684_, v_a_2683_);
v___y_2674_ = v___y_2680_;
v___y_2675_ = v___y_2682_;
v_a_2676_ = v___x_2685_;
goto v___jp_2673_;
}
v___jp_2686_:
{
lean_object* v___x_2690_; 
v___x_2690_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2690_, 0, v_a_2689_);
v___y_2660_ = v___y_2687_;
v___y_2661_ = v___y_2688_;
v_a_2662_ = v___x_2690_;
goto v___jp_2659_;
}
v___jp_2691_:
{
if (lean_ptr_tag(v___y_2694_) == 0)
{
lean_object* v_a_2695_; 
v_a_2695_ = lean_ctor_get(v___y_2694_, 0);
lean_inc(v_a_2695_);
lean_dec_ref_known(v___y_2694_, 1);
v___y_2674_ = v___y_2692_;
v___y_2675_ = v___y_2693_;
v_a_2676_ = v_a_2695_;
goto v___jp_2673_;
}
else
{
lean_object* v_a_2696_; 
v_a_2696_ = lean_ctor_get(v___y_2694_, 0);
lean_inc(v_a_2696_);
lean_dec_ref_known(v___y_2694_, 1);
v___y_2687_ = v___y_2692_;
v___y_2688_ = v___y_2693_;
v_a_2689_ = v_a_2696_;
goto v___jp_2686_;
}
}
v___jp_2697_:
{
lean_object* v___x_2705_; double v___x_2706_; double v___x_2707_; lean_object* v___x_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; 
v___x_2705_ = lean_io_get_num_heartbeats();
v___x_2706_ = lean_float_of_nat(v___y_2702_);
lean_dec(v___y_2702_);
v___x_2707_ = lean_float_of_nat(v___x_2705_);
lean_dec(v___x_2705_);
v___x_2708_ = lean_box_float(v___x_2706_);
v___x_2709_ = lean_box_float(v___x_2707_);
v___x_2710_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2710_, 0, v___x_2708_);
lean_ctor_set(v___x_2710_, 1, v___x_2709_);
v___x_2711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2711_, 0, v_a_2704_);
lean_ctor_set(v___x_2711_, 1, v___x_2710_);
lean_inc(v_trace_2561_);
v___x_2712_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_2561_, v_hasTrace_2583_, v___x_2655_, v_options_2582_, v___y_2701_, v___y_2700_, v___y_2703_, v___x_2711_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
v___y_2692_ = v___y_2698_;
v___y_2693_ = v___y_2699_;
v___y_2694_ = v___x_2712_;
goto v___jp_2691_;
}
v___jp_2713_:
{
lean_object* v___x_2721_; 
v___x_2721_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2721_, 0, v_a_2720_);
v___y_2698_ = v___y_2714_;
v___y_2699_ = v___y_2716_;
v___y_2700_ = v___y_2715_;
v___y_2701_ = v___y_2717_;
v___y_2702_ = v___y_2718_;
v___y_2703_ = v___y_2719_;
v_a_2704_ = v___x_2721_;
goto v___jp_2697_;
}
v___jp_2722_:
{
lean_object* v___x_2730_; 
v___x_2730_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2730_, 0, v_a_2729_);
v___y_2698_ = v___y_2723_;
v___y_2699_ = v___y_2725_;
v___y_2700_ = v___y_2724_;
v___y_2701_ = v___y_2726_;
v___y_2702_ = v___y_2727_;
v___y_2703_ = v___y_2728_;
v_a_2704_ = v___x_2730_;
goto v___jp_2697_;
}
v___jp_2731_:
{
uint8_t v___x_2741_; 
v___x_2741_ = l_List_isEmpty___redArg(v___y_2734_);
lean_dec(v___y_2734_);
if (v___x_2741_ == 0)
{
lean_object* v___x_2742_; lean_object* v___x_2743_; 
lean_dec(v___y_2735_);
lean_dec(v___y_2732_);
lean_dec(v_snd_2576_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec_ref(v_cfg_2560_);
v___x_2742_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2);
v___x_2743_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v___x_2742_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
if (lean_ptr_tag(v___x_2743_) == 0)
{
lean_object* v_a_2744_; 
v_a_2744_ = lean_ctor_get(v___x_2743_, 0);
lean_inc(v_a_2744_);
lean_dec_ref_known(v___x_2743_, 1);
v___y_2723_ = v___y_2733_;
v___y_2724_ = v___y_2737_;
v___y_2725_ = v___y_2736_;
v___y_2726_ = v___y_2738_;
v___y_2727_ = v___y_2739_;
v___y_2728_ = v___y_2740_;
v_a_2729_ = v_a_2744_;
goto v___jp_2722_;
}
else
{
lean_object* v_a_2745_; 
v_a_2745_ = lean_ctor_get(v___x_2743_, 0);
lean_inc(v_a_2745_);
lean_dec_ref_known(v___x_2743_, 1);
v___y_2714_ = v___y_2733_;
v___y_2715_ = v___y_2737_;
v___y_2716_ = v___y_2736_;
v___y_2717_ = v___y_2738_;
v___y_2718_ = v___y_2739_;
v___y_2719_ = v___y_2740_;
v_a_2720_ = v_a_2745_;
goto v___jp_2713_;
}
}
else
{
lean_object* v___x_2746_; 
lean_inc(v_trace_2561_);
v___x_2746_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2560_, v_trace_2561_, v_next_2562_, v_orig_2563_, v___y_2735_, v_snd_2576_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
if (lean_ptr_tag(v___x_2746_) == 0)
{
lean_object* v_a_2747_; lean_object* v___x_2748_; 
v_a_2747_ = lean_ctor_get(v___x_2746_, 0);
lean_inc(v_a_2747_);
lean_dec_ref_known(v___x_2746_, 1);
v___x_2748_ = l_List_appendTR___redArg(v___y_2732_, v_a_2747_);
v___y_2723_ = v___y_2733_;
v___y_2724_ = v___y_2737_;
v___y_2725_ = v___y_2736_;
v___y_2726_ = v___y_2738_;
v___y_2727_ = v___y_2739_;
v___y_2728_ = v___y_2740_;
v_a_2729_ = v___x_2748_;
goto v___jp_2722_;
}
else
{
lean_object* v_a_2749_; 
lean_dec(v___y_2732_);
v_a_2749_ = lean_ctor_get(v___x_2746_, 0);
lean_inc(v_a_2749_);
lean_dec_ref_known(v___x_2746_, 1);
v___y_2714_ = v___y_2733_;
v___y_2715_ = v___y_2737_;
v___y_2716_ = v___y_2736_;
v___y_2717_ = v___y_2738_;
v___y_2718_ = v___y_2739_;
v___y_2719_ = v___y_2740_;
v_a_2720_ = v_a_2749_;
goto v___jp_2713_;
}
}
}
v___jp_2750_:
{
lean_object* v___x_2760_; lean_object* v___x_2761_; 
v___x_2760_ = l_List_appendTR___redArg(v___y_2751_, v___y_2753_);
v___x_2761_ = l_List_appendTR___redArg(v___x_2760_, v_a_2759_);
v___y_2723_ = v___y_2752_;
v___y_2724_ = v___y_2755_;
v___y_2725_ = v___y_2754_;
v___y_2726_ = v___y_2756_;
v___y_2727_ = v___y_2757_;
v___y_2728_ = v___y_2758_;
v_a_2729_ = v___x_2761_;
goto v___jp_2722_;
}
v___jp_2762_:
{
lean_object* v___x_2771_; 
v___x_2771_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_2569_);
if (lean_ptr_tag(v___x_2771_) == 0)
{
lean_object* v_a_2772_; lean_object* v___x_2773_; lean_object* v___x_2774_; 
v_a_2772_ = lean_ctor_get(v___x_2771_, 0);
lean_inc(v_a_2772_);
lean_dec_ref_known(v___x_2771_, 1);
v___x_2773_ = lean_io_get_num_heartbeats();
v___x_2774_ = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(v___y_2769_, v___x_2580_, v_goals_2564_, v___y_2764_, v_a_2567_);
if (lean_ptr_tag(v___x_2774_) == 0)
{
lean_object* v_a_2775_; uint8_t v_commitIndependentGoals_2776_; lean_object* v___x_2777_; lean_object* v___x_2778_; 
v_a_2775_ = lean_ctor_get(v___x_2774_, 0);
lean_inc(v_a_2775_);
lean_dec_ref_known(v___x_2774_, 1);
v_commitIndependentGoals_2776_ = lean_ctor_get_uint8(v_cfg_2560_, sizeof(void*)*4);
v___x_2777_ = l_List_reverse___redArg(v_a_2775_);
lean_inc(v___y_2763_);
v___x_2778_ = l_List_appendTR___redArg(v___x_2777_, v___y_2763_);
if (v_commitIndependentGoals_2776_ == 0)
{
v___y_2732_ = v___y_2763_;
v___y_2733_ = v___y_2766_;
v___y_2734_ = v___y_2765_;
v___y_2735_ = v___x_2778_;
v___y_2736_ = v___y_2767_;
v___y_2737_ = v_a_2772_;
v___y_2738_ = v___y_2768_;
v___y_2739_ = v___x_2773_;
v___y_2740_ = v___y_2770_;
goto v___jp_2731_;
}
else
{
uint8_t v___x_2779_; 
v___x_2779_ = l_List_isEmpty___redArg(v___y_2763_);
if (v___x_2779_ == 0)
{
lean_object* v___x_2780_; 
v___x_2780_ = l_Lean_Meta_saveState___redArg(v_a_2567_, v_a_2569_);
if (lean_ptr_tag(v___x_2780_) == 0)
{
lean_object* v_a_2781_; lean_object* v___x_2782_; 
v_a_2781_ = lean_ctor_get(v___x_2780_, 0);
lean_inc(v_a_2781_);
lean_dec_ref_known(v___x_2780_, 1);
lean_inc(v_snd_2576_);
lean_inc(v_trace_2561_);
v___x_2782_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2560_, v_trace_2561_, v_next_2562_, v_orig_2563_, v___x_2778_, v_snd_2576_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
if (lean_ptr_tag(v___x_2782_) == 0)
{
lean_object* v_a_2783_; 
lean_dec(v_a_2781_);
lean_dec(v_snd_2576_);
v_a_2783_ = lean_ctor_get(v___x_2782_, 0);
lean_inc(v_a_2783_);
lean_dec_ref_known(v___x_2782_, 1);
v___y_2751_ = v___y_2763_;
v___y_2752_ = v___y_2766_;
v___y_2753_ = v___y_2765_;
v___y_2754_ = v___y_2767_;
v___y_2755_ = v_a_2772_;
v___y_2756_ = v___y_2768_;
v___y_2757_ = v___x_2773_;
v___y_2758_ = v___y_2770_;
v_a_2759_ = v_a_2783_;
goto v___jp_2750_;
}
else
{
lean_object* v_a_2784_; uint8_t v___x_2785_; 
v_a_2784_ = lean_ctor_get(v___x_2782_, 0);
lean_inc(v_a_2784_);
lean_dec_ref_known(v___x_2782_, 1);
v___x_2785_ = l_Lean_Exception_isInterrupt(v_a_2784_);
if (v___x_2785_ == 0)
{
uint8_t v___x_2786_; 
lean_inc(v_a_2784_);
v___x_2786_ = l_Lean_Exception_isRuntime(v_a_2784_);
if (v___x_2786_ == 0)
{
lean_object* v___x_2787_; 
lean_dec(v_a_2784_);
v___x_2787_ = l_Lean_Meta_SavedState_restore___redArg(v_a_2781_, v_a_2567_, v_a_2569_);
if (lean_ptr_tag(v___x_2787_) == 0)
{
lean_dec_ref_known(v___x_2787_, 1);
v___y_2751_ = v___y_2763_;
v___y_2752_ = v___y_2766_;
v___y_2753_ = v___y_2765_;
v___y_2754_ = v___y_2767_;
v___y_2755_ = v_a_2772_;
v___y_2756_ = v___y_2768_;
v___y_2757_ = v___x_2773_;
v___y_2758_ = v___y_2770_;
v_a_2759_ = v_snd_2576_;
goto v___jp_2750_;
}
else
{
lean_object* v_a_2788_; 
lean_dec(v___y_2765_);
lean_dec(v___y_2763_);
lean_dec(v_snd_2576_);
v_a_2788_ = lean_ctor_get(v___x_2787_, 0);
lean_inc(v_a_2788_);
lean_dec_ref_known(v___x_2787_, 1);
v___y_2714_ = v___y_2766_;
v___y_2715_ = v_a_2772_;
v___y_2716_ = v___y_2767_;
v___y_2717_ = v___y_2768_;
v___y_2718_ = v___x_2773_;
v___y_2719_ = v___y_2770_;
v_a_2720_ = v_a_2788_;
goto v___jp_2713_;
}
}
else
{
lean_dec(v_a_2781_);
lean_dec(v___y_2765_);
lean_dec(v___y_2763_);
lean_dec(v_snd_2576_);
v___y_2714_ = v___y_2766_;
v___y_2715_ = v_a_2772_;
v___y_2716_ = v___y_2767_;
v___y_2717_ = v___y_2768_;
v___y_2718_ = v___x_2773_;
v___y_2719_ = v___y_2770_;
v_a_2720_ = v_a_2784_;
goto v___jp_2713_;
}
}
else
{
lean_dec(v_a_2781_);
lean_dec(v___y_2765_);
lean_dec(v___y_2763_);
lean_dec(v_snd_2576_);
v___y_2714_ = v___y_2766_;
v___y_2715_ = v_a_2772_;
v___y_2716_ = v___y_2767_;
v___y_2717_ = v___y_2768_;
v___y_2718_ = v___x_2773_;
v___y_2719_ = v___y_2770_;
v_a_2720_ = v_a_2784_;
goto v___jp_2713_;
}
}
}
else
{
lean_object* v_a_2789_; 
lean_dec(v___x_2778_);
lean_dec(v___y_2765_);
lean_dec(v___y_2763_);
lean_dec(v_snd_2576_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec_ref(v_cfg_2560_);
v_a_2789_ = lean_ctor_get(v___x_2780_, 0);
lean_inc(v_a_2789_);
lean_dec_ref_known(v___x_2780_, 1);
v___y_2714_ = v___y_2766_;
v___y_2715_ = v_a_2772_;
v___y_2716_ = v___y_2767_;
v___y_2717_ = v___y_2768_;
v___y_2718_ = v___x_2773_;
v___y_2719_ = v___y_2770_;
v_a_2720_ = v_a_2789_;
goto v___jp_2713_;
}
}
else
{
v___y_2732_ = v___y_2763_;
v___y_2733_ = v___y_2766_;
v___y_2734_ = v___y_2765_;
v___y_2735_ = v___x_2778_;
v___y_2736_ = v___y_2767_;
v___y_2737_ = v_a_2772_;
v___y_2738_ = v___y_2768_;
v___y_2739_ = v___x_2773_;
v___y_2740_ = v___y_2770_;
goto v___jp_2731_;
}
}
}
else
{
lean_object* v_a_2790_; 
lean_dec(v___y_2765_);
lean_dec(v___y_2763_);
lean_dec(v_snd_2576_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec_ref(v_cfg_2560_);
v_a_2790_ = lean_ctor_get(v___x_2774_, 0);
lean_inc(v_a_2790_);
lean_dec_ref_known(v___x_2774_, 1);
v___y_2714_ = v___y_2766_;
v___y_2715_ = v_a_2772_;
v___y_2716_ = v___y_2767_;
v___y_2717_ = v___y_2768_;
v___y_2718_ = v___x_2773_;
v___y_2719_ = v___y_2770_;
v_a_2720_ = v_a_2790_;
goto v___jp_2713_;
}
}
else
{
lean_object* v_a_2791_; 
lean_dec_ref(v___y_2770_);
lean_dec(v___y_2765_);
lean_dec(v___y_2764_);
lean_dec(v___y_2763_);
lean_dec(v_snd_2576_);
lean_dec(v_goals_2564_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec_ref(v_cfg_2560_);
v_a_2791_ = lean_ctor_get(v___x_2771_, 0);
lean_inc(v_a_2791_);
lean_dec_ref_known(v___x_2771_, 1);
v___y_2687_ = v___y_2766_;
v___y_2688_ = v___y_2767_;
v_a_2689_ = v_a_2791_;
goto v___jp_2686_;
}
}
v___jp_2792_:
{
uint8_t v___x_2798_; 
v___x_2798_ = l_List_isEmpty___redArg(v___y_2795_);
lean_dec(v___y_2795_);
if (v___x_2798_ == 0)
{
lean_object* v___x_2799_; lean_object* v___x_2800_; 
lean_dec(v___y_2797_);
lean_dec(v___y_2793_);
lean_dec(v_snd_2576_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec_ref(v_cfg_2560_);
v___x_2799_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2);
v___x_2800_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v___x_2799_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
v___y_2692_ = v___y_2794_;
v___y_2693_ = v___y_2796_;
v___y_2694_ = v___x_2800_;
goto v___jp_2691_;
}
else
{
lean_object* v___x_2801_; 
lean_inc(v_trace_2561_);
v___x_2801_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2560_, v_trace_2561_, v_next_2562_, v_orig_2563_, v___y_2797_, v_snd_2576_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
if (lean_ptr_tag(v___x_2801_) == 0)
{
lean_object* v_a_2802_; lean_object* v___x_2803_; 
v_a_2802_ = lean_ctor_get(v___x_2801_, 0);
lean_inc(v_a_2802_);
lean_dec_ref_known(v___x_2801_, 1);
v___x_2803_ = l_List_appendTR___redArg(v___y_2793_, v_a_2802_);
v___y_2674_ = v___y_2794_;
v___y_2675_ = v___y_2796_;
v_a_2676_ = v___x_2803_;
goto v___jp_2673_;
}
else
{
lean_object* v_a_2804_; 
lean_dec(v___y_2793_);
v_a_2804_ = lean_ctor_get(v___x_2801_, 0);
lean_inc(v_a_2804_);
lean_dec_ref_known(v___x_2801_, 1);
v___y_2687_ = v___y_2794_;
v___y_2688_ = v___y_2796_;
v_a_2689_ = v_a_2804_;
goto v___jp_2686_;
}
}
}
v___jp_2805_:
{
lean_object* v___x_2809_; double v___x_2810_; double v___x_2811_; double v___x_2812_; double v___x_2813_; double v___x_2814_; lean_object* v___x_2815_; lean_object* v___x_2816_; lean_object* v___x_2817_; lean_object* v___x_2818_; lean_object* v___x_2819_; 
v___x_2809_ = lean_io_mono_nanos_now();
v___x_2810_ = lean_float_of_nat(v___y_2807_);
lean_dec(v___y_2807_);
v___x_2811_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2812_ = lean_float_div(v___x_2810_, v___x_2811_);
v___x_2813_ = lean_float_of_nat(v___x_2809_);
lean_dec(v___x_2809_);
v___x_2814_ = lean_float_div(v___x_2813_, v___x_2811_);
v___x_2815_ = lean_box_float(v___x_2812_);
v___x_2816_ = lean_box_float(v___x_2814_);
v___x_2817_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2817_, 0, v___x_2815_);
lean_ctor_set(v___x_2817_, 1, v___x_2816_);
v___x_2818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2818_, 0, v_a_2808_);
lean_ctor_set(v___x_2818_, 1, v___x_2817_);
v___x_2819_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_2561_, v_hasTrace_2583_, v___x_2655_, v_options_2582_, v___x_2658_, v___y_2806_, v___f_2654_, v___x_2818_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
return v___x_2819_;
}
v___jp_2820_:
{
lean_object* v___x_2824_; 
v___x_2824_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2824_, 0, v_a_2823_);
v___y_2806_ = v___y_2821_;
v___y_2807_ = v___y_2822_;
v_a_2808_ = v___x_2824_;
goto v___jp_2805_;
}
v___jp_2825_:
{
lean_object* v___x_2829_; 
v___x_2829_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2829_, 0, v_a_2828_);
v___y_2806_ = v___y_2826_;
v___y_2807_ = v___y_2827_;
v_a_2808_ = v___x_2829_;
goto v___jp_2805_;
}
v___jp_2830_:
{
lean_object* v___x_2836_; lean_object* v___x_2837_; 
v___x_2836_ = l_List_appendTR___redArg(v___y_2832_, v___y_2834_);
v___x_2837_ = l_List_appendTR___redArg(v___x_2836_, v_a_2835_);
v___y_2826_ = v___y_2831_;
v___y_2827_ = v___y_2833_;
v_a_2828_ = v___x_2837_;
goto v___jp_2825_;
}
v___jp_2838_:
{
if (lean_ptr_tag(v___y_2841_) == 0)
{
lean_object* v_a_2842_; 
v_a_2842_ = lean_ctor_get(v___y_2841_, 0);
lean_inc(v_a_2842_);
lean_dec_ref_known(v___y_2841_, 1);
v___y_2826_ = v___y_2839_;
v___y_2827_ = v___y_2840_;
v_a_2828_ = v_a_2842_;
goto v___jp_2825_;
}
else
{
lean_object* v_a_2843_; 
v_a_2843_ = lean_ctor_get(v___y_2841_, 0);
lean_inc(v_a_2843_);
lean_dec_ref_known(v___y_2841_, 1);
v___y_2821_ = v___y_2839_;
v___y_2822_ = v___y_2840_;
v_a_2823_ = v_a_2843_;
goto v___jp_2820_;
}
}
v___jp_2844_:
{
uint8_t v___x_2850_; 
v___x_2850_ = l_List_isEmpty___redArg(v___y_2849_);
lean_dec(v___y_2849_);
if (v___x_2850_ == 0)
{
lean_object* v___x_2851_; lean_object* v___x_2852_; 
lean_dec(v___y_2848_);
lean_dec(v___y_2846_);
lean_dec(v_snd_2576_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec_ref(v_cfg_2560_);
v___x_2851_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2);
v___x_2852_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v___x_2851_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
v___y_2839_ = v___y_2845_;
v___y_2840_ = v___y_2847_;
v___y_2841_ = v___x_2852_;
goto v___jp_2838_;
}
else
{
lean_object* v___x_2853_; 
lean_inc(v_trace_2561_);
v___x_2853_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2560_, v_trace_2561_, v_next_2562_, v_orig_2563_, v___y_2848_, v_snd_2576_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
if (lean_ptr_tag(v___x_2853_) == 0)
{
lean_object* v_a_2854_; lean_object* v___x_2855_; 
v_a_2854_ = lean_ctor_get(v___x_2853_, 0);
lean_inc(v_a_2854_);
lean_dec_ref_known(v___x_2853_, 1);
v___x_2855_ = l_List_appendTR___redArg(v___y_2846_, v_a_2854_);
v___y_2826_ = v___y_2845_;
v___y_2827_ = v___y_2847_;
v_a_2828_ = v___x_2855_;
goto v___jp_2825_;
}
else
{
lean_object* v_a_2856_; 
lean_dec(v___y_2846_);
v_a_2856_ = lean_ctor_get(v___x_2853_, 0);
lean_inc(v_a_2856_);
lean_dec_ref_known(v___x_2853_, 1);
v___y_2821_ = v___y_2845_;
v___y_2822_ = v___y_2847_;
v_a_2823_ = v_a_2856_;
goto v___jp_2820_;
}
}
}
v___jp_2857_:
{
lean_object* v___x_2865_; double v___x_2866_; double v___x_2867_; double v___x_2868_; double v___x_2869_; double v___x_2870_; lean_object* v___x_2871_; lean_object* v___x_2872_; lean_object* v___x_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; 
v___x_2865_ = lean_io_mono_nanos_now();
v___x_2866_ = lean_float_of_nat(v___y_2863_);
lean_dec(v___y_2863_);
v___x_2867_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2868_ = lean_float_div(v___x_2866_, v___x_2867_);
v___x_2869_ = lean_float_of_nat(v___x_2865_);
lean_dec(v___x_2865_);
v___x_2870_ = lean_float_div(v___x_2869_, v___x_2867_);
v___x_2871_ = lean_box_float(v___x_2868_);
v___x_2872_ = lean_box_float(v___x_2870_);
v___x_2873_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2873_, 0, v___x_2871_);
lean_ctor_set(v___x_2873_, 1, v___x_2872_);
v___x_2874_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2874_, 0, v_a_2864_);
lean_ctor_set(v___x_2874_, 1, v___x_2873_);
lean_inc(v_trace_2561_);
v___x_2875_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_2561_, v_hasTrace_2583_, v___x_2655_, v_options_2582_, v___y_2862_, v___y_2859_, v___y_2858_, v___x_2874_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
v___y_2839_ = v___y_2860_;
v___y_2840_ = v___y_2861_;
v___y_2841_ = v___x_2875_;
goto v___jp_2838_;
}
v___jp_2876_:
{
lean_object* v___x_2884_; 
v___x_2884_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2884_, 0, v_a_2883_);
v___y_2858_ = v___y_2877_;
v___y_2859_ = v___y_2878_;
v___y_2860_ = v___y_2879_;
v___y_2861_ = v___y_2881_;
v___y_2862_ = v___y_2880_;
v___y_2863_ = v___y_2882_;
v_a_2864_ = v___x_2884_;
goto v___jp_2857_;
}
v___jp_2885_:
{
lean_object* v___x_2893_; 
v___x_2893_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2893_, 0, v_a_2892_);
v___y_2858_ = v___y_2886_;
v___y_2859_ = v___y_2887_;
v___y_2860_ = v___y_2888_;
v___y_2861_ = v___y_2890_;
v___y_2862_ = v___y_2889_;
v___y_2863_ = v___y_2891_;
v_a_2864_ = v___x_2893_;
goto v___jp_2857_;
}
v___jp_2894_:
{
lean_object* v___x_2904_; lean_object* v___x_2905_; 
v___x_2904_ = l_List_appendTR___redArg(v___y_2898_, v___y_2901_);
v___x_2905_ = l_List_appendTR___redArg(v___x_2904_, v_a_2903_);
v___y_2886_ = v___y_2895_;
v___y_2887_ = v___y_2896_;
v___y_2888_ = v___y_2897_;
v___y_2889_ = v___y_2900_;
v___y_2890_ = v___y_2899_;
v___y_2891_ = v___y_2902_;
v_a_2892_ = v___x_2905_;
goto v___jp_2885_;
}
v___jp_2906_:
{
uint8_t v___x_2916_; 
v___x_2916_ = l_List_isEmpty___redArg(v___y_2914_);
lean_dec(v___y_2914_);
if (v___x_2916_ == 0)
{
lean_object* v___x_2917_; lean_object* v___x_2918_; 
lean_dec(v___y_2911_);
lean_dec(v___y_2909_);
lean_dec(v_snd_2576_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec_ref(v_cfg_2560_);
v___x_2917_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2);
v___x_2918_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v___x_2917_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
if (lean_ptr_tag(v___x_2918_) == 0)
{
lean_object* v_a_2919_; 
v_a_2919_ = lean_ctor_get(v___x_2918_, 0);
lean_inc(v_a_2919_);
lean_dec_ref_known(v___x_2918_, 1);
v___y_2886_ = v___y_2907_;
v___y_2887_ = v___y_2908_;
v___y_2888_ = v___y_2910_;
v___y_2889_ = v___y_2913_;
v___y_2890_ = v___y_2912_;
v___y_2891_ = v___y_2915_;
v_a_2892_ = v_a_2919_;
goto v___jp_2885_;
}
else
{
lean_object* v_a_2920_; 
v_a_2920_ = lean_ctor_get(v___x_2918_, 0);
lean_inc(v_a_2920_);
lean_dec_ref_known(v___x_2918_, 1);
v___y_2877_ = v___y_2907_;
v___y_2878_ = v___y_2908_;
v___y_2879_ = v___y_2910_;
v___y_2880_ = v___y_2913_;
v___y_2881_ = v___y_2912_;
v___y_2882_ = v___y_2915_;
v_a_2883_ = v_a_2920_;
goto v___jp_2876_;
}
}
else
{
lean_object* v___x_2921_; 
lean_inc(v_trace_2561_);
v___x_2921_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2560_, v_trace_2561_, v_next_2562_, v_orig_2563_, v___y_2909_, v_snd_2576_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
if (lean_ptr_tag(v___x_2921_) == 0)
{
lean_object* v_a_2922_; lean_object* v___x_2923_; 
v_a_2922_ = lean_ctor_get(v___x_2921_, 0);
lean_inc(v_a_2922_);
lean_dec_ref_known(v___x_2921_, 1);
v___x_2923_ = l_List_appendTR___redArg(v___y_2911_, v_a_2922_);
v___y_2886_ = v___y_2907_;
v___y_2887_ = v___y_2908_;
v___y_2888_ = v___y_2910_;
v___y_2889_ = v___y_2913_;
v___y_2890_ = v___y_2912_;
v___y_2891_ = v___y_2915_;
v_a_2892_ = v___x_2923_;
goto v___jp_2885_;
}
else
{
lean_object* v_a_2924_; 
lean_dec(v___y_2911_);
v_a_2924_ = lean_ctor_get(v___x_2921_, 0);
lean_inc(v_a_2924_);
lean_dec_ref_known(v___x_2921_, 1);
v___y_2877_ = v___y_2907_;
v___y_2878_ = v___y_2908_;
v___y_2879_ = v___y_2910_;
v___y_2880_ = v___y_2913_;
v___y_2881_ = v___y_2912_;
v___y_2882_ = v___y_2915_;
v_a_2883_ = v_a_2924_;
goto v___jp_2876_;
}
}
}
v___jp_2925_:
{
lean_object* v___x_2933_; 
v___x_2933_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_2569_);
if (lean_ptr_tag(v___x_2933_) == 0)
{
lean_object* v_a_2934_; lean_object* v___x_2935_; lean_object* v___x_2936_; 
v_a_2934_ = lean_ctor_get(v___x_2933_, 0);
lean_inc(v_a_2934_);
lean_dec_ref_known(v___x_2933_, 1);
v___x_2935_ = lean_io_mono_nanos_now();
v___x_2936_ = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(v_hasTrace_2583_, v___x_2580_, v_goals_2564_, v___y_2928_, v_a_2567_);
if (lean_ptr_tag(v___x_2936_) == 0)
{
lean_object* v_a_2937_; uint8_t v_commitIndependentGoals_2938_; lean_object* v___x_2939_; lean_object* v___x_2940_; 
v_a_2937_ = lean_ctor_get(v___x_2936_, 0);
lean_inc(v_a_2937_);
lean_dec_ref_known(v___x_2936_, 1);
v_commitIndependentGoals_2938_ = lean_ctor_get_uint8(v_cfg_2560_, sizeof(void*)*4);
v___x_2939_ = l_List_reverse___redArg(v_a_2937_);
lean_inc(v___y_2929_);
v___x_2940_ = l_List_appendTR___redArg(v___x_2939_, v___y_2929_);
if (v_commitIndependentGoals_2938_ == 0)
{
v___y_2907_ = v___y_2926_;
v___y_2908_ = v_a_2934_;
v___y_2909_ = v___x_2940_;
v___y_2910_ = v___y_2927_;
v___y_2911_ = v___y_2929_;
v___y_2912_ = v___y_2931_;
v___y_2913_ = v___y_2930_;
v___y_2914_ = v___y_2932_;
v___y_2915_ = v___x_2935_;
goto v___jp_2906_;
}
else
{
uint8_t v___x_2941_; 
v___x_2941_ = l_List_isEmpty___redArg(v___y_2929_);
if (v___x_2941_ == 0)
{
lean_object* v___x_2942_; 
v___x_2942_ = l_Lean_Meta_saveState___redArg(v_a_2567_, v_a_2569_);
if (lean_ptr_tag(v___x_2942_) == 0)
{
lean_object* v_a_2943_; lean_object* v___x_2944_; 
v_a_2943_ = lean_ctor_get(v___x_2942_, 0);
lean_inc(v_a_2943_);
lean_dec_ref_known(v___x_2942_, 1);
lean_inc(v_snd_2576_);
lean_inc(v_trace_2561_);
v___x_2944_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2560_, v_trace_2561_, v_next_2562_, v_orig_2563_, v___x_2940_, v_snd_2576_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
if (lean_ptr_tag(v___x_2944_) == 0)
{
lean_object* v_a_2945_; 
lean_dec(v_a_2943_);
lean_dec(v_snd_2576_);
v_a_2945_ = lean_ctor_get(v___x_2944_, 0);
lean_inc(v_a_2945_);
lean_dec_ref_known(v___x_2944_, 1);
v___y_2895_ = v___y_2926_;
v___y_2896_ = v_a_2934_;
v___y_2897_ = v___y_2927_;
v___y_2898_ = v___y_2929_;
v___y_2899_ = v___y_2931_;
v___y_2900_ = v___y_2930_;
v___y_2901_ = v___y_2932_;
v___y_2902_ = v___x_2935_;
v_a_2903_ = v_a_2945_;
goto v___jp_2894_;
}
else
{
lean_object* v_a_2946_; uint8_t v___x_2947_; 
v_a_2946_ = lean_ctor_get(v___x_2944_, 0);
lean_inc(v_a_2946_);
lean_dec_ref_known(v___x_2944_, 1);
v___x_2947_ = l_Lean_Exception_isInterrupt(v_a_2946_);
if (v___x_2947_ == 0)
{
uint8_t v___x_2948_; 
lean_inc(v_a_2946_);
v___x_2948_ = l_Lean_Exception_isRuntime(v_a_2946_);
if (v___x_2948_ == 0)
{
lean_object* v___x_2949_; 
lean_dec(v_a_2946_);
v___x_2949_ = l_Lean_Meta_SavedState_restore___redArg(v_a_2943_, v_a_2567_, v_a_2569_);
if (lean_ptr_tag(v___x_2949_) == 0)
{
lean_dec_ref_known(v___x_2949_, 1);
v___y_2895_ = v___y_2926_;
v___y_2896_ = v_a_2934_;
v___y_2897_ = v___y_2927_;
v___y_2898_ = v___y_2929_;
v___y_2899_ = v___y_2931_;
v___y_2900_ = v___y_2930_;
v___y_2901_ = v___y_2932_;
v___y_2902_ = v___x_2935_;
v_a_2903_ = v_snd_2576_;
goto v___jp_2894_;
}
else
{
lean_object* v_a_2950_; 
lean_dec(v___y_2932_);
lean_dec(v___y_2929_);
lean_dec(v_snd_2576_);
v_a_2950_ = lean_ctor_get(v___x_2949_, 0);
lean_inc(v_a_2950_);
lean_dec_ref_known(v___x_2949_, 1);
v___y_2877_ = v___y_2926_;
v___y_2878_ = v_a_2934_;
v___y_2879_ = v___y_2927_;
v___y_2880_ = v___y_2930_;
v___y_2881_ = v___y_2931_;
v___y_2882_ = v___x_2935_;
v_a_2883_ = v_a_2950_;
goto v___jp_2876_;
}
}
else
{
lean_dec(v_a_2943_);
lean_dec(v___y_2932_);
lean_dec(v___y_2929_);
lean_dec(v_snd_2576_);
v___y_2877_ = v___y_2926_;
v___y_2878_ = v_a_2934_;
v___y_2879_ = v___y_2927_;
v___y_2880_ = v___y_2930_;
v___y_2881_ = v___y_2931_;
v___y_2882_ = v___x_2935_;
v_a_2883_ = v_a_2946_;
goto v___jp_2876_;
}
}
else
{
lean_dec(v_a_2943_);
lean_dec(v___y_2932_);
lean_dec(v___y_2929_);
lean_dec(v_snd_2576_);
v___y_2877_ = v___y_2926_;
v___y_2878_ = v_a_2934_;
v___y_2879_ = v___y_2927_;
v___y_2880_ = v___y_2930_;
v___y_2881_ = v___y_2931_;
v___y_2882_ = v___x_2935_;
v_a_2883_ = v_a_2946_;
goto v___jp_2876_;
}
}
}
else
{
lean_object* v_a_2951_; 
lean_dec(v___x_2940_);
lean_dec(v___y_2932_);
lean_dec(v___y_2929_);
lean_dec(v_snd_2576_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec_ref(v_cfg_2560_);
v_a_2951_ = lean_ctor_get(v___x_2942_, 0);
lean_inc(v_a_2951_);
lean_dec_ref_known(v___x_2942_, 1);
v___y_2877_ = v___y_2926_;
v___y_2878_ = v_a_2934_;
v___y_2879_ = v___y_2927_;
v___y_2880_ = v___y_2930_;
v___y_2881_ = v___y_2931_;
v___y_2882_ = v___x_2935_;
v_a_2883_ = v_a_2951_;
goto v___jp_2876_;
}
}
else
{
v___y_2907_ = v___y_2926_;
v___y_2908_ = v_a_2934_;
v___y_2909_ = v___x_2940_;
v___y_2910_ = v___y_2927_;
v___y_2911_ = v___y_2929_;
v___y_2912_ = v___y_2931_;
v___y_2913_ = v___y_2930_;
v___y_2914_ = v___y_2932_;
v___y_2915_ = v___x_2935_;
goto v___jp_2906_;
}
}
}
else
{
lean_object* v_a_2952_; 
lean_dec(v___y_2932_);
lean_dec(v___y_2929_);
lean_dec(v_snd_2576_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec_ref(v_cfg_2560_);
v_a_2952_ = lean_ctor_get(v___x_2936_, 0);
lean_inc(v_a_2952_);
lean_dec_ref_known(v___x_2936_, 1);
v___y_2877_ = v___y_2926_;
v___y_2878_ = v_a_2934_;
v___y_2879_ = v___y_2927_;
v___y_2880_ = v___y_2930_;
v___y_2881_ = v___y_2931_;
v___y_2882_ = v___x_2935_;
v_a_2883_ = v_a_2952_;
goto v___jp_2876_;
}
}
else
{
lean_object* v_a_2953_; 
lean_dec(v___y_2932_);
lean_dec(v___y_2929_);
lean_dec(v___y_2928_);
lean_dec_ref(v___y_2926_);
lean_dec(v_snd_2576_);
lean_dec(v_goals_2564_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec_ref(v_cfg_2560_);
v_a_2953_ = lean_ctor_get(v___x_2933_, 0);
lean_inc(v_a_2953_);
lean_dec_ref_known(v___x_2933_, 1);
v___y_2821_ = v___y_2927_;
v___y_2822_ = v___y_2931_;
v_a_2823_ = v_a_2953_;
goto v___jp_2820_;
}
}
v___jp_2954_:
{
lean_object* v___x_2955_; 
v___x_2955_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_2569_);
if (lean_ptr_tag(v___x_2955_) == 0)
{
lean_object* v_a_2956_; lean_object* v___x_2957_; uint8_t v___x_2958_; 
v_a_2956_ = lean_ctor_get(v___x_2955_, 0);
lean_inc(v_a_2956_);
lean_dec_ref_known(v___x_2955_, 1);
v___x_2957_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2958_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_2582_, v___x_2957_);
if (v___x_2958_ == 0)
{
lean_object* v___x_2959_; lean_object* v___x_2960_; 
lean_del_object(v___x_2578_);
v___x_2959_ = lean_io_mono_nanos_now();
v___x_2960_ = l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___redArg(v_fst_2575_, v___f_2571_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
if (lean_ptr_tag(v___x_2960_) == 0)
{
lean_object* v_a_2961_; lean_object* v_fst_2962_; lean_object* v_snd_2963_; lean_object* v___x_2964_; lean_object* v___f_2965_; lean_object* v___x_2966_; 
v_a_2961_ = lean_ctor_get(v___x_2960_, 0);
lean_inc(v_a_2961_);
lean_dec_ref_known(v___x_2960_, 1);
v_fst_2962_ = lean_ctor_get(v_a_2961_, 0);
lean_inc_n(v_fst_2962_, 2);
v_snd_2963_ = lean_ctor_get(v_a_2961_, 1);
lean_inc(v_snd_2963_);
lean_dec(v_a_2961_);
v___x_2964_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__3(v_snd_2963_, v___x_2572_);
lean_inc(v___x_2964_);
v___f_2965_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___boxed), 8, 2);
lean_closure_set(v___f_2965_, 0, v_fst_2962_);
lean_closure_set(v___f_2965_, 1, v___x_2964_);
v___x_2966_ = lean_box(0);
if (v___x_2658_ == 0)
{
lean_object* v___x_2967_; uint8_t v___x_2968_; 
v___x_2967_ = l_Lean_trace_profiler;
v___x_2968_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_2582_, v___x_2967_);
if (v___x_2968_ == 0)
{
lean_object* v___x_2969_; 
lean_dec_ref(v___f_2965_);
v___x_2969_ = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(v_hasTrace_2583_, v___x_2580_, v_goals_2564_, v___x_2966_, v_a_2567_);
if (lean_ptr_tag(v___x_2969_) == 0)
{
lean_object* v_a_2970_; uint8_t v_commitIndependentGoals_2971_; lean_object* v___x_2972_; lean_object* v___x_2973_; 
v_a_2970_ = lean_ctor_get(v___x_2969_, 0);
lean_inc(v_a_2970_);
lean_dec_ref_known(v___x_2969_, 1);
v_commitIndependentGoals_2971_ = lean_ctor_get_uint8(v_cfg_2560_, sizeof(void*)*4);
v___x_2972_ = l_List_reverse___redArg(v_a_2970_);
lean_inc(v___x_2964_);
v___x_2973_ = l_List_appendTR___redArg(v___x_2972_, v___x_2964_);
if (v_commitIndependentGoals_2971_ == 0)
{
v___y_2845_ = v_a_2956_;
v___y_2846_ = v___x_2964_;
v___y_2847_ = v___x_2959_;
v___y_2848_ = v___x_2973_;
v___y_2849_ = v_fst_2962_;
goto v___jp_2844_;
}
else
{
uint8_t v___x_2974_; 
v___x_2974_ = l_List_isEmpty___redArg(v___x_2964_);
if (v___x_2974_ == 0)
{
lean_object* v___x_2975_; 
v___x_2975_ = l_Lean_Meta_saveState___redArg(v_a_2567_, v_a_2569_);
if (lean_ptr_tag(v___x_2975_) == 0)
{
lean_object* v_a_2976_; lean_object* v___x_2977_; 
v_a_2976_ = lean_ctor_get(v___x_2975_, 0);
lean_inc(v_a_2976_);
lean_dec_ref_known(v___x_2975_, 1);
lean_inc(v_snd_2576_);
lean_inc(v_trace_2561_);
v___x_2977_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2560_, v_trace_2561_, v_next_2562_, v_orig_2563_, v___x_2973_, v_snd_2576_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
if (lean_ptr_tag(v___x_2977_) == 0)
{
lean_object* v_a_2978_; 
lean_dec(v_a_2976_);
lean_dec(v_snd_2576_);
v_a_2978_ = lean_ctor_get(v___x_2977_, 0);
lean_inc(v_a_2978_);
lean_dec_ref_known(v___x_2977_, 1);
v___y_2831_ = v_a_2956_;
v___y_2832_ = v___x_2964_;
v___y_2833_ = v___x_2959_;
v___y_2834_ = v_fst_2962_;
v_a_2835_ = v_a_2978_;
goto v___jp_2830_;
}
else
{
lean_object* v_a_2979_; uint8_t v___x_2980_; 
v_a_2979_ = lean_ctor_get(v___x_2977_, 0);
lean_inc(v_a_2979_);
lean_dec_ref_known(v___x_2977_, 1);
v___x_2980_ = l_Lean_Exception_isInterrupt(v_a_2979_);
if (v___x_2980_ == 0)
{
uint8_t v___x_2981_; 
lean_inc(v_a_2979_);
v___x_2981_ = l_Lean_Exception_isRuntime(v_a_2979_);
if (v___x_2981_ == 0)
{
lean_object* v___x_2982_; 
lean_dec(v_a_2979_);
v___x_2982_ = l_Lean_Meta_SavedState_restore___redArg(v_a_2976_, v_a_2567_, v_a_2569_);
if (lean_ptr_tag(v___x_2982_) == 0)
{
lean_dec_ref_known(v___x_2982_, 1);
v___y_2831_ = v_a_2956_;
v___y_2832_ = v___x_2964_;
v___y_2833_ = v___x_2959_;
v___y_2834_ = v_fst_2962_;
v_a_2835_ = v_snd_2576_;
goto v___jp_2830_;
}
else
{
lean_object* v_a_2983_; 
lean_dec(v___x_2964_);
lean_dec(v_fst_2962_);
lean_dec(v_snd_2576_);
v_a_2983_ = lean_ctor_get(v___x_2982_, 0);
lean_inc(v_a_2983_);
lean_dec_ref_known(v___x_2982_, 1);
v___y_2821_ = v_a_2956_;
v___y_2822_ = v___x_2959_;
v_a_2823_ = v_a_2983_;
goto v___jp_2820_;
}
}
else
{
lean_dec(v_a_2976_);
lean_dec(v___x_2964_);
lean_dec(v_fst_2962_);
lean_dec(v_snd_2576_);
v___y_2821_ = v_a_2956_;
v___y_2822_ = v___x_2959_;
v_a_2823_ = v_a_2979_;
goto v___jp_2820_;
}
}
else
{
lean_dec(v_a_2976_);
lean_dec(v___x_2964_);
lean_dec(v_fst_2962_);
lean_dec(v_snd_2576_);
v___y_2821_ = v_a_2956_;
v___y_2822_ = v___x_2959_;
v_a_2823_ = v_a_2979_;
goto v___jp_2820_;
}
}
}
else
{
lean_object* v_a_2984_; 
lean_dec(v___x_2973_);
lean_dec(v___x_2964_);
lean_dec(v_fst_2962_);
lean_dec(v_snd_2576_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec_ref(v_cfg_2560_);
v_a_2984_ = lean_ctor_get(v___x_2975_, 0);
lean_inc(v_a_2984_);
lean_dec_ref_known(v___x_2975_, 1);
v___y_2821_ = v_a_2956_;
v___y_2822_ = v___x_2959_;
v_a_2823_ = v_a_2984_;
goto v___jp_2820_;
}
}
else
{
v___y_2845_ = v_a_2956_;
v___y_2846_ = v___x_2964_;
v___y_2847_ = v___x_2959_;
v___y_2848_ = v___x_2973_;
v___y_2849_ = v_fst_2962_;
goto v___jp_2844_;
}
}
}
else
{
lean_object* v_a_2985_; 
lean_dec(v___x_2964_);
lean_dec(v_fst_2962_);
lean_dec(v_snd_2576_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec_ref(v_cfg_2560_);
v_a_2985_ = lean_ctor_get(v___x_2969_, 0);
lean_inc(v_a_2985_);
lean_dec_ref_known(v___x_2969_, 1);
v___y_2821_ = v_a_2956_;
v___y_2822_ = v___x_2959_;
v_a_2823_ = v_a_2985_;
goto v___jp_2820_;
}
}
else
{
v___y_2926_ = v___f_2965_;
v___y_2927_ = v_a_2956_;
v___y_2928_ = v___x_2966_;
v___y_2929_ = v___x_2964_;
v___y_2930_ = v___x_2658_;
v___y_2931_ = v___x_2959_;
v___y_2932_ = v_fst_2962_;
goto v___jp_2925_;
}
}
else
{
v___y_2926_ = v___f_2965_;
v___y_2927_ = v_a_2956_;
v___y_2928_ = v___x_2966_;
v___y_2929_ = v___x_2964_;
v___y_2930_ = v___x_2658_;
v___y_2931_ = v___x_2959_;
v___y_2932_ = v_fst_2962_;
goto v___jp_2925_;
}
}
else
{
lean_object* v_a_2986_; 
lean_dec(v_snd_2576_);
lean_dec(v_goals_2564_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec_ref(v_cfg_2560_);
v_a_2986_ = lean_ctor_get(v___x_2960_, 0);
lean_inc(v_a_2986_);
lean_dec_ref_known(v___x_2960_, 1);
v___y_2821_ = v_a_2956_;
v___y_2822_ = v___x_2959_;
v_a_2823_ = v_a_2986_;
goto v___jp_2820_;
}
}
else
{
lean_object* v___x_2987_; lean_object* v___x_2988_; 
v___x_2987_ = lean_io_get_num_heartbeats();
v___x_2988_ = l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___redArg(v_fst_2575_, v___f_2571_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
if (lean_ptr_tag(v___x_2988_) == 0)
{
lean_object* v_a_2989_; lean_object* v_fst_2990_; lean_object* v_snd_2991_; lean_object* v___x_2992_; lean_object* v___f_2993_; lean_object* v___x_2994_; 
v_a_2989_ = lean_ctor_get(v___x_2988_, 0);
lean_inc(v_a_2989_);
lean_dec_ref_known(v___x_2988_, 1);
v_fst_2990_ = lean_ctor_get(v_a_2989_, 0);
lean_inc_n(v_fst_2990_, 2);
v_snd_2991_ = lean_ctor_get(v_a_2989_, 1);
lean_inc(v_snd_2991_);
lean_dec(v_a_2989_);
v___x_2992_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__3(v_snd_2991_, v___x_2572_);
lean_inc(v___x_2992_);
v___f_2993_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___boxed), 8, 2);
lean_closure_set(v___f_2993_, 0, v_fst_2990_);
lean_closure_set(v___f_2993_, 1, v___x_2992_);
v___x_2994_ = lean_box(0);
if (v___x_2658_ == 0)
{
lean_object* v___x_2995_; uint8_t v___x_2996_; 
v___x_2995_ = l_Lean_trace_profiler;
v___x_2996_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_2582_, v___x_2995_);
if (v___x_2996_ == 0)
{
lean_object* v___x_2997_; 
lean_dec_ref(v___f_2993_);
v___x_2997_ = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(v___x_2958_, v___x_2580_, v_goals_2564_, v___x_2994_, v_a_2567_);
if (lean_ptr_tag(v___x_2997_) == 0)
{
lean_object* v_a_2998_; uint8_t v_commitIndependentGoals_2999_; lean_object* v___x_3000_; lean_object* v___x_3001_; 
v_a_2998_ = lean_ctor_get(v___x_2997_, 0);
lean_inc(v_a_2998_);
lean_dec_ref_known(v___x_2997_, 1);
v_commitIndependentGoals_2999_ = lean_ctor_get_uint8(v_cfg_2560_, sizeof(void*)*4);
v___x_3000_ = l_List_reverse___redArg(v_a_2998_);
lean_inc(v___x_2992_);
v___x_3001_ = l_List_appendTR___redArg(v___x_3000_, v___x_2992_);
if (v_commitIndependentGoals_2999_ == 0)
{
v___y_2793_ = v___x_2992_;
v___y_2794_ = v_a_2956_;
v___y_2795_ = v_fst_2990_;
v___y_2796_ = v___x_2987_;
v___y_2797_ = v___x_3001_;
goto v___jp_2792_;
}
else
{
uint8_t v___x_3002_; 
v___x_3002_ = l_List_isEmpty___redArg(v___x_2992_);
if (v___x_3002_ == 0)
{
lean_object* v___x_3003_; 
v___x_3003_ = l_Lean_Meta_saveState___redArg(v_a_2567_, v_a_2569_);
if (lean_ptr_tag(v___x_3003_) == 0)
{
lean_object* v_a_3004_; lean_object* v___x_3005_; 
v_a_3004_ = lean_ctor_get(v___x_3003_, 0);
lean_inc(v_a_3004_);
lean_dec_ref_known(v___x_3003_, 1);
lean_inc(v_snd_2576_);
lean_inc(v_trace_2561_);
v___x_3005_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2560_, v_trace_2561_, v_next_2562_, v_orig_2563_, v___x_3001_, v_snd_2576_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
if (lean_ptr_tag(v___x_3005_) == 0)
{
lean_object* v_a_3006_; 
lean_dec(v_a_3004_);
lean_dec(v_snd_2576_);
v_a_3006_ = lean_ctor_get(v___x_3005_, 0);
lean_inc(v_a_3006_);
lean_dec_ref_known(v___x_3005_, 1);
v___y_2679_ = v___x_2992_;
v___y_2680_ = v_a_2956_;
v___y_2681_ = v_fst_2990_;
v___y_2682_ = v___x_2987_;
v_a_2683_ = v_a_3006_;
goto v___jp_2678_;
}
else
{
lean_object* v_a_3007_; uint8_t v___x_3008_; 
v_a_3007_ = lean_ctor_get(v___x_3005_, 0);
lean_inc(v_a_3007_);
lean_dec_ref_known(v___x_3005_, 1);
v___x_3008_ = l_Lean_Exception_isInterrupt(v_a_3007_);
if (v___x_3008_ == 0)
{
uint8_t v___x_3009_; 
lean_inc(v_a_3007_);
v___x_3009_ = l_Lean_Exception_isRuntime(v_a_3007_);
if (v___x_3009_ == 0)
{
lean_object* v___x_3010_; 
lean_dec(v_a_3007_);
v___x_3010_ = l_Lean_Meta_SavedState_restore___redArg(v_a_3004_, v_a_2567_, v_a_2569_);
if (lean_ptr_tag(v___x_3010_) == 0)
{
lean_dec_ref_known(v___x_3010_, 1);
v___y_2679_ = v___x_2992_;
v___y_2680_ = v_a_2956_;
v___y_2681_ = v_fst_2990_;
v___y_2682_ = v___x_2987_;
v_a_2683_ = v_snd_2576_;
goto v___jp_2678_;
}
else
{
lean_object* v_a_3011_; 
lean_dec(v___x_2992_);
lean_dec(v_fst_2990_);
lean_dec(v_snd_2576_);
v_a_3011_ = lean_ctor_get(v___x_3010_, 0);
lean_inc(v_a_3011_);
lean_dec_ref_known(v___x_3010_, 1);
v___y_2687_ = v_a_2956_;
v___y_2688_ = v___x_2987_;
v_a_2689_ = v_a_3011_;
goto v___jp_2686_;
}
}
else
{
lean_dec(v_a_3004_);
lean_dec(v___x_2992_);
lean_dec(v_fst_2990_);
lean_dec(v_snd_2576_);
v___y_2687_ = v_a_2956_;
v___y_2688_ = v___x_2987_;
v_a_2689_ = v_a_3007_;
goto v___jp_2686_;
}
}
else
{
lean_dec(v_a_3004_);
lean_dec(v___x_2992_);
lean_dec(v_fst_2990_);
lean_dec(v_snd_2576_);
v___y_2687_ = v_a_2956_;
v___y_2688_ = v___x_2987_;
v_a_2689_ = v_a_3007_;
goto v___jp_2686_;
}
}
}
else
{
lean_object* v_a_3012_; 
lean_dec(v___x_3001_);
lean_dec(v___x_2992_);
lean_dec(v_fst_2990_);
lean_dec(v_snd_2576_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec_ref(v_cfg_2560_);
v_a_3012_ = lean_ctor_get(v___x_3003_, 0);
lean_inc(v_a_3012_);
lean_dec_ref_known(v___x_3003_, 1);
v___y_2687_ = v_a_2956_;
v___y_2688_ = v___x_2987_;
v_a_2689_ = v_a_3012_;
goto v___jp_2686_;
}
}
else
{
v___y_2793_ = v___x_2992_;
v___y_2794_ = v_a_2956_;
v___y_2795_ = v_fst_2990_;
v___y_2796_ = v___x_2987_;
v___y_2797_ = v___x_3001_;
goto v___jp_2792_;
}
}
}
else
{
lean_object* v_a_3013_; 
lean_dec(v___x_2992_);
lean_dec(v_fst_2990_);
lean_dec(v_snd_2576_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec_ref(v_cfg_2560_);
v_a_3013_ = lean_ctor_get(v___x_2997_, 0);
lean_inc(v_a_3013_);
lean_dec_ref_known(v___x_2997_, 1);
v___y_2687_ = v_a_2956_;
v___y_2688_ = v___x_2987_;
v_a_2689_ = v_a_3013_;
goto v___jp_2686_;
}
}
else
{
v___y_2763_ = v___x_2992_;
v___y_2764_ = v___x_2994_;
v___y_2765_ = v_fst_2990_;
v___y_2766_ = v_a_2956_;
v___y_2767_ = v___x_2987_;
v___y_2768_ = v___x_2658_;
v___y_2769_ = v___x_2958_;
v___y_2770_ = v___f_2993_;
goto v___jp_2762_;
}
}
else
{
v___y_2763_ = v___x_2992_;
v___y_2764_ = v___x_2994_;
v___y_2765_ = v_fst_2990_;
v___y_2766_ = v_a_2956_;
v___y_2767_ = v___x_2987_;
v___y_2768_ = v___x_2658_;
v___y_2769_ = v___x_2958_;
v___y_2770_ = v___f_2993_;
goto v___jp_2762_;
}
}
else
{
lean_object* v_a_3014_; 
lean_dec(v_snd_2576_);
lean_dec(v_goals_2564_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec_ref(v_cfg_2560_);
v_a_3014_ = lean_ctor_get(v___x_2988_, 0);
lean_inc(v_a_3014_);
lean_dec_ref_known(v___x_2988_, 1);
v___y_2687_ = v_a_2956_;
v___y_2688_ = v___x_2987_;
v_a_2689_ = v_a_3014_;
goto v___jp_2686_;
}
}
}
else
{
lean_object* v_a_3015_; lean_object* v___x_3017_; uint8_t v_isShared_3018_; uint8_t v_isSharedCheck_3022_; 
lean_dec_ref(v___f_2654_);
lean_del_object(v___x_2578_);
lean_dec(v_snd_2576_);
lean_dec(v_fst_2575_);
lean_dec_ref(v___f_2571_);
lean_dec(v_goals_2564_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec(v_trace_2561_);
lean_dec_ref(v_cfg_2560_);
v_a_3015_ = lean_ctor_get(v___x_2955_, 0);
v_isSharedCheck_3022_ = !lean_is_exclusive(v___x_2955_);
if (v_isSharedCheck_3022_ == 0)
{
v___x_3017_ = v___x_2955_;
v_isShared_3018_ = v_isSharedCheck_3022_;
goto v_resetjp_3016_;
}
else
{
lean_inc(v_a_3015_);
lean_dec(v___x_2955_);
v___x_3017_ = lean_box(0);
v_isShared_3018_ = v_isSharedCheck_3022_;
goto v_resetjp_3016_;
}
v_resetjp_3016_:
{
lean_object* v___x_3020_; 
if (v_isShared_3018_ == 0)
{
v___x_3020_ = v___x_3017_;
goto v_reusejp_3019_;
}
else
{
lean_object* v_reuseFailAlloc_3021_; 
v_reuseFailAlloc_3021_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3021_, 0, v_a_3015_);
v___x_3020_ = v_reuseFailAlloc_3021_;
goto v_reusejp_3019_;
}
v_reusejp_3019_:
{
return v___x_3020_;
}
}
}
}
}
}
else
{
lean_object* v_maxDepth_3214_; lean_object* v___x_3215_; lean_object* v___x_3216_; 
lean_del_object(v___x_2578_);
lean_dec(v_snd_2576_);
lean_dec(v_fst_2575_);
lean_dec_ref(v___f_2571_);
lean_dec(v_goals_2564_);
v_maxDepth_3214_ = lean_ctor_get(v_cfg_2560_, 0);
lean_inc(v_maxDepth_3214_);
v___x_3215_ = lean_box(0);
v___x_3216_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_2560_, v_trace_2561_, v_next_2562_, v_orig_2563_, v_maxDepth_3214_, v_remaining_2565_, v___x_3215_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_);
return v___x_3216_;
}
}
}
else
{
lean_object* v_a_3218_; lean_object* v___x_3220_; uint8_t v_isShared_3221_; uint8_t v_isSharedCheck_3225_; 
lean_dec_ref(v___f_2571_);
lean_dec(v_remaining_2565_);
lean_dec(v_goals_2564_);
lean_dec(v_orig_2563_);
lean_dec_ref(v_next_2562_);
lean_dec(v_trace_2561_);
lean_dec_ref(v_cfg_2560_);
v_a_3218_ = lean_ctor_get(v___x_2573_, 0);
v_isSharedCheck_3225_ = !lean_is_exclusive(v___x_2573_);
if (v_isSharedCheck_3225_ == 0)
{
v___x_3220_ = v___x_2573_;
v_isShared_3221_ = v_isSharedCheck_3225_;
goto v_resetjp_3219_;
}
else
{
lean_inc(v_a_3218_);
lean_dec(v___x_2573_);
v___x_3220_ = lean_box(0);
v_isShared_3221_ = v_isSharedCheck_3225_;
goto v_resetjp_3219_;
}
v_resetjp_3219_:
{
lean_object* v___x_3223_; 
if (v_isShared_3221_ == 0)
{
v___x_3223_ = v___x_3220_;
goto v_reusejp_3222_;
}
else
{
lean_object* v_reuseFailAlloc_3224_; 
v_reuseFailAlloc_3224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3224_, 0, v_a_3218_);
v___x_3223_ = v_reuseFailAlloc_3224_;
goto v_reusejp_3222_;
}
v_reusejp_3222_:
{
return v___x_3223_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___boxed(lean_object* v_cfg_3226_, lean_object* v_trace_3227_, lean_object* v_next_3228_, lean_object* v_orig_3229_, lean_object* v_goals_3230_, lean_object* v_remaining_3231_, lean_object* v_a_3232_, lean_object* v_a_3233_, lean_object* v_a_3234_, lean_object* v_a_3235_, lean_object* v_a_3236_){
_start:
{
lean_object* v_res_3237_; 
v_res_3237_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_3226_, v_trace_3227_, v_next_3228_, v_orig_3229_, v_goals_3230_, v_remaining_3231_, v_a_3232_, v_a_3233_, v_a_3234_, v_a_3235_);
lean_dec(v_a_3235_);
lean_dec_ref(v_a_3234_);
lean_dec(v_a_3233_);
lean_dec_ref(v_a_3232_);
return v_res_3237_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2(lean_object* v_00_u03b1_3238_, lean_object* v_00_u03b2_3239_, lean_object* v_L_3240_, lean_object* v_f_3241_, lean_object* v___y_3242_, lean_object* v___y_3243_, lean_object* v___y_3244_, lean_object* v___y_3245_){
_start:
{
lean_object* v___x_3247_; 
v___x_3247_ = l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___redArg(v_L_3240_, v_f_3241_, v___y_3242_, v___y_3243_, v___y_3244_, v___y_3245_);
return v___x_3247_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___boxed(lean_object* v_00_u03b1_3248_, lean_object* v_00_u03b2_3249_, lean_object* v_L_3250_, lean_object* v_f_3251_, lean_object* v___y_3252_, lean_object* v___y_3253_, lean_object* v___y_3254_, lean_object* v___y_3255_, lean_object* v___y_3256_){
_start:
{
lean_object* v_res_3257_; 
v_res_3257_ = l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2(v_00_u03b1_3248_, v_00_u03b2_3249_, v_L_3250_, v_f_3251_, v___y_3252_, v___y_3253_, v___y_3254_, v___y_3255_);
lean_dec(v___y_3255_);
lean_dec_ref(v___y_3254_);
lean_dec(v___y_3253_);
lean_dec_ref(v___y_3252_);
return v_res_3257_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4(uint8_t v___x_3258_, lean_object* v_x_3259_, lean_object* v_x_3260_, lean_object* v___y_3261_, lean_object* v___y_3262_, lean_object* v___y_3263_, lean_object* v___y_3264_){
_start:
{
lean_object* v___x_3266_; 
v___x_3266_ = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4___redArg(v___x_3258_, v_x_3259_, v_x_3260_, v___y_3262_);
return v___x_3266_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4___boxed(lean_object* v___x_3267_, lean_object* v_x_3268_, lean_object* v_x_3269_, lean_object* v___y_3270_, lean_object* v___y_3271_, lean_object* v___y_3272_, lean_object* v___y_3273_, lean_object* v___y_3274_){
_start:
{
uint8_t v___x_46554__boxed_3275_; lean_object* v_res_3276_; 
v___x_46554__boxed_3275_ = lean_unbox(v___x_3267_);
v_res_3276_ = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4(v___x_46554__boxed_3275_, v_x_3268_, v_x_3269_, v___y_3270_, v___y_3271_, v___y_3272_, v___y_3273_);
lean_dec(v___y_3273_);
lean_dec_ref(v___y_3272_);
lean_dec(v___y_3271_);
lean_dec_ref(v___y_3270_);
return v_res_3276_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5(uint8_t v___x_3277_, uint8_t v___x_3278_, lean_object* v_x_3279_, lean_object* v_x_3280_, lean_object* v___y_3281_, lean_object* v___y_3282_, lean_object* v___y_3283_, lean_object* v___y_3284_){
_start:
{
lean_object* v___x_3286_; 
v___x_3286_ = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(v___x_3277_, v___x_3278_, v_x_3279_, v_x_3280_, v___y_3282_);
return v___x_3286_;
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___boxed(lean_object* v___x_3287_, lean_object* v___x_3288_, lean_object* v_x_3289_, lean_object* v_x_3290_, lean_object* v___y_3291_, lean_object* v___y_3292_, lean_object* v___y_3293_, lean_object* v___y_3294_, lean_object* v___y_3295_){
_start:
{
uint8_t v___x_46580__boxed_3296_; uint8_t v___x_46581__boxed_3297_; lean_object* v_res_3298_; 
v___x_46580__boxed_3296_ = lean_unbox(v___x_3287_);
v___x_46581__boxed_3297_ = lean_unbox(v___x_3288_);
v_res_3298_ = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5(v___x_46580__boxed_3296_, v___x_46581__boxed_3297_, v_x_3289_, v_x_3290_, v___y_3291_, v___y_3292_, v___y_3293_, v___y_3294_);
lean_dec(v___y_3294_);
lean_dec_ref(v___y_3293_);
lean_dec(v___y_3292_);
lean_dec_ref(v___y_3291_);
return v_res_3298_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2(lean_object* v_00_u03b1_3299_, lean_object* v_00_u03b2_3300_, lean_object* v_f_3301_, lean_object* v_x_3302_, lean_object* v_x_3303_, lean_object* v___y_3304_, lean_object* v___y_3305_, lean_object* v___y_3306_, lean_object* v___y_3307_){
_start:
{
lean_object* v___x_3309_; 
v___x_3309_ = l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2___redArg(v_f_3301_, v_x_3302_, v_x_3303_, v___y_3304_, v___y_3305_, v___y_3306_, v___y_3307_);
return v___x_3309_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2___boxed(lean_object* v_00_u03b1_3310_, lean_object* v_00_u03b2_3311_, lean_object* v_f_3312_, lean_object* v_x_3313_, lean_object* v_x_3314_, lean_object* v___y_3315_, lean_object* v___y_3316_, lean_object* v___y_3317_, lean_object* v___y_3318_, lean_object* v___y_3319_){
_start:
{
lean_object* v_res_3320_; 
v_res_3320_ = l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2(v_00_u03b1_3310_, v_00_u03b2_3311_, v_f_3312_, v_x_3313_, v_x_3314_, v___y_3315_, v___y_3316_, v___y_3317_, v___y_3318_);
lean_dec(v___y_3318_);
lean_dec_ref(v___y_3317_);
lean_dec(v___y_3316_);
lean_dec_ref(v___y_3315_);
return v_res_3320_;
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__3(lean_object* v_00_u03b1_3321_, lean_object* v_00_u03b2_3322_, lean_object* v_a_3323_, lean_object* v_a_3324_){
_start:
{
lean_object* v___x_3325_; 
v___x_3325_ = l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__3___redArg(v_a_3323_, v_a_3324_);
return v___x_3325_;
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__4(lean_object* v_00_u03b1_3326_, lean_object* v_00_u03b2_3327_, lean_object* v_a_3328_, lean_object* v_a_3329_){
_start:
{
lean_object* v___x_3330_; 
v___x_3330_ = l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__4___redArg(v_a_3328_, v_a_3329_);
return v___x_3330_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_backtrack___lam__0(lean_object* v_next_3331_, lean_object* v_g_3332_, lean_object* v_f_3333_, lean_object* v___y_3334_, lean_object* v___y_3335_, lean_object* v___y_3336_, lean_object* v___y_3337_){
_start:
{
lean_object* v___x_3339_; 
lean_inc(v___y_3337_);
lean_inc_ref(v___y_3336_);
lean_inc(v___y_3335_);
lean_inc_ref(v___y_3334_);
v___x_3339_ = lean_apply_6(v_next_3331_, v_g_3332_, v___y_3334_, v___y_3335_, v___y_3336_, v___y_3337_, lean_box(0));
if (lean_ptr_tag(v___x_3339_) == 0)
{
lean_object* v_a_3340_; lean_object* v___x_3341_; 
v_a_3340_ = lean_ctor_get(v___x_3339_, 0);
lean_inc(v_a_3340_);
lean_dec_ref_known(v___x_3339_, 1);
v___x_3341_ = l_Lean_Meta_Iterator_firstM___redArg(v_a_3340_, v_f_3333_, v___y_3334_, v___y_3335_, v___y_3336_, v___y_3337_);
return v___x_3341_;
}
else
{
lean_object* v_a_3342_; lean_object* v___x_3344_; uint8_t v_isShared_3345_; uint8_t v_isSharedCheck_3349_; 
lean_dec_ref(v_f_3333_);
v_a_3342_ = lean_ctor_get(v___x_3339_, 0);
v_isSharedCheck_3349_ = !lean_is_exclusive(v___x_3339_);
if (v_isSharedCheck_3349_ == 0)
{
v___x_3344_ = v___x_3339_;
v_isShared_3345_ = v_isSharedCheck_3349_;
goto v_resetjp_3343_;
}
else
{
lean_inc(v_a_3342_);
lean_dec(v___x_3339_);
v___x_3344_ = lean_box(0);
v_isShared_3345_ = v_isSharedCheck_3349_;
goto v_resetjp_3343_;
}
v_resetjp_3343_:
{
lean_object* v___x_3347_; 
if (v_isShared_3345_ == 0)
{
v___x_3347_ = v___x_3344_;
goto v_reusejp_3346_;
}
else
{
lean_object* v_reuseFailAlloc_3348_; 
v_reuseFailAlloc_3348_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3348_, 0, v_a_3342_);
v___x_3347_ = v_reuseFailAlloc_3348_;
goto v_reusejp_3346_;
}
v_reusejp_3346_:
{
return v___x_3347_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_backtrack___lam__0___boxed(lean_object* v_next_3350_, lean_object* v_g_3351_, lean_object* v_f_3352_, lean_object* v___y_3353_, lean_object* v___y_3354_, lean_object* v___y_3355_, lean_object* v___y_3356_, lean_object* v___y_3357_){
_start:
{
lean_object* v_res_3358_; 
v_res_3358_ = l_Lean_Meta_Tactic_Backtrack_backtrack___lam__0(v_next_3350_, v_g_3351_, v_f_3352_, v___y_3353_, v___y_3354_, v___y_3355_, v___y_3356_);
lean_dec(v___y_3356_);
lean_dec_ref(v___y_3355_);
lean_dec(v___y_3354_);
lean_dec_ref(v___y_3353_);
return v_res_3358_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_backtrack(lean_object* v_cfg_3359_, lean_object* v_trace_3360_, lean_object* v_next_3361_, lean_object* v_goals_3362_, lean_object* v_a_3363_, lean_object* v_a_3364_, lean_object* v_a_3365_, lean_object* v_a_3366_){
_start:
{
lean_object* v_resolve_3368_; lean_object* v___x_3369_; 
v_resolve_3368_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Backtrack_backtrack___lam__0___boxed), 8, 1);
lean_closure_set(v_resolve_3368_, 0, v_next_3361_);
lean_inc_n(v_goals_3362_, 2);
v___x_3369_ = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_3359_, v_trace_3360_, v_resolve_3368_, v_goals_3362_, v_goals_3362_, v_goals_3362_, v_a_3363_, v_a_3364_, v_a_3365_, v_a_3366_);
return v___x_3369_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_backtrack___boxed(lean_object* v_cfg_3370_, lean_object* v_trace_3371_, lean_object* v_next_3372_, lean_object* v_goals_3373_, lean_object* v_a_3374_, lean_object* v_a_3375_, lean_object* v_a_3376_, lean_object* v_a_3377_, lean_object* v_a_3378_){
_start:
{
lean_object* v_res_3379_; 
v_res_3379_ = l_Lean_Meta_Tactic_Backtrack_backtrack(v_cfg_3370_, v_trace_3371_, v_next_3372_, v_goals_3373_, v_a_3374_, v_a_3375_, v_a_3376_, v_a_3377_);
lean_dec(v_a_3377_);
lean_dec_ref(v_a_3376_);
lean_dec(v_a_3375_);
lean_dec_ref(v_a_3374_);
return v_res_3379_;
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
