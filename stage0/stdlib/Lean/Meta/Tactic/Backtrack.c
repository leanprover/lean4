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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_ppExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_isIndependentOf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_Meta_Iterator_firstM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_List_filterMapTR_go___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_List_mapM_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarId(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarId___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "success!"};
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 35, .m_data = "⏬ discharger generated new subgoals"};
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 42, .m_data = "⏭️ deemed acceptable, returning as subgoal"};
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 45, .m_data = "⏸️ suspending search and returning as subgoal"};
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "working on: "};
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__6___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7_spec__12(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7_spec__12___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__3_spec__6(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "BacktrackConfig.proc failed: "};
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__5___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "discarding already assigned goal "};
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "failed: "};
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__1;
static const lean_string_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = ", new: "};
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__3(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_List_BasicAux_0__List_partitionM_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_BasicAux_0__List_partitionM_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "failed"};
static const lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Backtrack_backtrack___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_backtrack___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Backtrack_backtrack(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_backtrack___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarId(lean_object* v_g_1_, lean_object* v_a_2_, lean_object* v_a_3_, lean_object* v_a_4_, lean_object* v_a_5_){
_start:
{
lean_object* v___y_7_; uint8_t v___y_8_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_g_1_, v_a_2_, v_a_3_, v_a_4_, v_a_5_);
v___y_7_ = _res.v0;
v___y_8_ = _res.v1;
}
if (v___y_8_ == 0)
{
return l_Lean_Meta_ppExpr(v___y_7_, v_a_2_, v_a_3_, v_a_4_, v_a_5_);
}
else
{
uint8_t v_tag_11_; 
v_tag_11_ = 1;
struct lean_results_1 _res = {v___y_7_, v_tag_11_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarId___boxed(lean_object* v_g_12_, lean_object* v_a_13_, lean_object* v_a_14_, lean_object* v_a_15_, lean_object* v_a_16_, lean_object* v_a_17_){
_start:
{
lean_object* v_res_18_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarId(v_g_12_, v_a_13_, v_a_14_, v_a_15_, v_a_16_);
v_res_18_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_18_, 0, _res.v0);
}
lean_dec(v_a_16_);
lean_dec_ref(v_a_15_);
lean_dec(v_a_14_);
lean_dec_ref(v_a_13_);
return v_res_18_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds_spec__0(lean_object* v_x_19_, lean_object* v_x_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_){
_start:
{
if (!lean_is_scalar(v_x_19_))
{
lean_object* v_head_28_; lean_object* v_tail_29_; lean_object* v___x_31_; uint8_t v_isShared_32_; uint8_t v_isSharedCheck_41_; 
v_head_28_ = lean_ctor_get(v_x_19_, 0);
v_tail_29_ = lean_ctor_get(v_x_19_, 1);
v_isSharedCheck_41_ = !lean_is_exclusive(v_x_19_);
if (v_isSharedCheck_41_ == 0)
{
v___x_31_ = v_x_19_;
v_isShared_32_ = v_isSharedCheck_41_;
goto v_resetjp_30_;
}
else
{
lean_inc(v_tail_29_);
lean_inc(v_head_28_);
lean_dec(v_x_19_);
v___x_31_ = lean_box(0);
v_isShared_32_ = v_isSharedCheck_41_;
goto v_resetjp_30_;
}
v_resetjp_30_:
{
lean_object* v___y_33_; uint8_t v___y_34_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarId(v_head_28_, v___y_21_, v___y_22_, v___y_23_, v___y_24_);
v___y_33_ = _res.v0;
v___y_34_ = _res.v1;
}
if (v___y_34_ == 0)
{
lean_object* v___x_36_; 
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 1, v_x_20_);
lean_ctor_set(v___x_31_, 0, v___y_33_);
v___x_36_ = v___x_31_;
goto v_reusejp_35_;
}
else
{
lean_object* v_reuseFailAlloc_39_; 
v_reuseFailAlloc_39_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_39_, 0, v___y_33_);
lean_ctor_set(v_reuseFailAlloc_39_, 1, v_x_20_);
v___x_36_ = v_reuseFailAlloc_39_;
goto v_reusejp_35_;
}
v_reusejp_35_:
{
v_x_19_ = v_tail_29_;
v_x_20_ = v___x_36_;
goto _start;
}
}
else
{
uint8_t v_tag_40_; 
lean_del_object(v___x_31_);
lean_dec(v_tail_29_);
lean_dec(v_x_20_);
v_tag_40_ = 1;
struct lean_results_1 _res = {v___y_33_, v_tag_40_};
return _res;
}
}
}
else
{
lean_object* v___x_26_; uint8_t v_tag_27_; 
v___x_26_ = l_List_reverse___redArg(v_x_20_);
v_tag_27_ = 0;
struct lean_results_1 _res = {v___x_26_, v_tag_27_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds_spec__0___boxed(lean_object* v_x_42_, lean_object* v_x_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_){
_start:
{
lean_object* v_res_49_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds_spec__0(v_x_42_, v_x_43_, v___y_44_, v___y_45_, v___y_46_, v___y_47_);
v_res_49_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_49_, 0, _res.v0);
}
lean_dec(v___y_47_);
lean_dec_ref(v___y_46_);
lean_dec(v___y_45_);
lean_dec_ref(v___y_44_);
return v_res_49_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds(lean_object* v_gs_50_, lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_a_53_, lean_object* v_a_54_){
_start:
{
lean_object* v___x_56_; 
v___x_56_ = lean_box(0);
return l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds_spec__0(v_gs_50_, v___x_56_, v_a_51_, v_a_52_, v_a_53_, v_a_54_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds___boxed(lean_object* v_gs_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_a_64_){
_start:
{
lean_object* v_res_65_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds(v_gs_59_, v_a_60_, v_a_61_, v_a_62_, v_a_63_);
v_res_65_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_65_, 0, _res.v0);
}
lean_dec(v_a_63_);
lean_dec_ref(v_a_62_);
lean_dec(v_a_61_);
lean_dec_ref(v_a_60_);
return v_res_65_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__0(lean_object* v_s_66_){
_start:
{
if (lean_ptr_tag(v_s_66_) == 1)
{
lean_object* v_val_67_; lean_object* v___x_69_; uint8_t v_isShared_70_; uint8_t v_isSharedCheck_74_; 
v_val_67_ = lean_ctor_get(v_s_66_, 0);
v_isSharedCheck_74_ = !lean_is_exclusive(v_s_66_);
if (v_isSharedCheck_74_ == 0)
{
v___x_69_ = v_s_66_;
v_isShared_70_ = v_isSharedCheck_74_;
goto v_resetjp_68_;
}
else
{
lean_inc(v_val_67_);
lean_dec(v_s_66_);
v___x_69_ = lean_box(0);
v_isShared_70_ = v_isSharedCheck_74_;
goto v_resetjp_68_;
}
v_resetjp_68_:
{
lean_object* v___x_72_; 
if (v_isShared_70_ == 0)
{
v___x_72_ = v___x_69_;
goto v_reusejp_71_;
}
else
{
lean_object* v_reuseFailAlloc_73_; 
v_reuseFailAlloc_73_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_73_, 0, v_val_67_);
v___x_72_ = v_reuseFailAlloc_73_;
goto v_reusejp_71_;
}
v_reusejp_71_:
{
return v___x_72_;
}
}
}
else
{
lean_object* v___x_75_; 
lean_dec_ref(v_s_66_);
v___x_75_ = lean_box(0);
return v___x_75_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__1(lean_object* v_s_76_){
_start:
{
if (lean_ptr_tag(v_s_76_) == 0)
{
lean_object* v_val_77_; lean_object* v___x_79_; uint8_t v_isShared_80_; uint8_t v_isSharedCheck_84_; 
v_val_77_ = lean_ctor_get(v_s_76_, 0);
v_isSharedCheck_84_ = !lean_is_exclusive(v_s_76_);
if (v_isSharedCheck_84_ == 0)
{
v___x_79_ = v_s_76_;
v_isShared_80_ = v_isSharedCheck_84_;
goto v_resetjp_78_;
}
else
{
lean_inc(v_val_77_);
lean_dec(v_s_76_);
v___x_79_ = lean_box(0);
v_isShared_80_ = v_isSharedCheck_84_;
goto v_resetjp_78_;
}
v_resetjp_78_:
{
lean_object* v___x_82_; 
if (v_isShared_80_ == 0)
{
lean_ctor_set_tag(v___x_79_, 1);
v___x_82_ = v___x_79_;
goto v_reusejp_81_;
}
else
{
lean_object* v_reuseFailAlloc_83_; 
v_reuseFailAlloc_83_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_83_, 0, v_val_77_);
v___x_82_ = v_reuseFailAlloc_83_;
goto v_reusejp_81_;
}
v_reusejp_81_:
{
return v___x_82_;
}
}
}
else
{
lean_object* v___x_85_; 
lean_dec_ref(v_s_76_);
v___x_85_ = lean_box(0);
return v___x_85_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__2(lean_object* v_val_86_){
_start:
{
lean_object* v___x_87_; 
v___x_87_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_87_, 0, v_val_86_);
return v___x_87_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__3(lean_object* v___f_90_, lean_object* v___f_91_, lean_object* v_toPure_92_, lean_object* v_R_93_){
_start:
{
lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; 
v___x_94_ = ((lean_object*)(l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__3___closed__0));
lean_inc(v_R_93_);
v___x_95_ = l_List_filterMapTR_go___redArg(v___f_90_, v_R_93_, v___x_94_);
v___x_96_ = l_List_filterMapTR_go___redArg(v___f_91_, v_R_93_, v___x_94_);
v___x_97_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_97_, 0, v___x_95_);
lean_ctor_set(v___x_97_, 1, v___x_96_);
v___x_98_ = lean_apply_2(v_toPure_92_, lean_box(0), v___x_97_);
return v___x_98_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__4(lean_object* v_a_99_, lean_object* v_toPure_100_, lean_object* v_x_101_){
_start:
{
lean_object* v___x_102_; lean_object* v___x_103_; 
v___x_102_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_102_, 0, v_a_99_);
v___x_103_ = lean_apply_2(v_toPure_100_, lean_box(0), v___x_102_);
return v___x_103_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__5(lean_object* v_toFunctor_104_, lean_object* v_toPure_105_, lean_object* v_f_106_, lean_object* v___f_107_, lean_object* v_orElse_108_, lean_object* v_a_109_){
_start:
{
lean_object* v_map_110_; lean_object* v___f_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; 
v_map_110_ = lean_ctor_get(v_toFunctor_104_, 0);
lean_inc(v_map_110_);
lean_dec_ref(v_toFunctor_104_);
lean_inc(v_a_109_);
v___f_111_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__4), 3, 2);
lean_closure_set(v___f_111_, 0, v_a_109_);
lean_closure_set(v___f_111_, 1, v_toPure_105_);
v___x_112_ = lean_apply_1(v_f_106_, v_a_109_);
v___x_113_ = lean_apply_4(v_map_110_, lean_box(0), lean_box(0), v___f_107_, v___x_112_);
v___x_114_ = lean_apply_3(v_orElse_108_, lean_box(0), v___x_113_, v___f_111_);
return v___x_114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg(lean_object* v_inst_118_, lean_object* v_inst_119_, lean_object* v_L_120_, lean_object* v_f_121_){
_start:
{
lean_object* v_toApplicative_122_; lean_object* v_toBind_123_; lean_object* v_orElse_124_; lean_object* v_toFunctor_125_; lean_object* v_toPure_126_; lean_object* v___f_127_; lean_object* v___f_128_; lean_object* v___f_129_; lean_object* v___f_130_; lean_object* v___f_131_; lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; 
v_toApplicative_122_ = lean_ctor_get(v_inst_119_, 0);
lean_inc_ref(v_toApplicative_122_);
v_toBind_123_ = lean_ctor_get(v_inst_118_, 1);
lean_inc(v_toBind_123_);
v_orElse_124_ = lean_ctor_get(v_inst_119_, 2);
lean_inc(v_orElse_124_);
lean_dec_ref(v_inst_119_);
v_toFunctor_125_ = lean_ctor_get(v_toApplicative_122_, 0);
lean_inc_ref(v_toFunctor_125_);
v_toPure_126_ = lean_ctor_get(v_toApplicative_122_, 1);
lean_inc_n(v_toPure_126_, 2);
lean_dec_ref(v_toApplicative_122_);
v___f_127_ = ((lean_object*)(l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___closed__0));
v___f_128_ = ((lean_object*)(l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___closed__1));
v___f_129_ = ((lean_object*)(l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___closed__2));
v___f_130_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__3), 4, 3);
lean_closure_set(v___f_130_, 0, v___f_128_);
lean_closure_set(v___f_130_, 1, v___f_127_);
lean_closure_set(v___f_130_, 2, v_toPure_126_);
v___f_131_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__5), 6, 5);
lean_closure_set(v___f_131_, 0, v_toFunctor_125_);
lean_closure_set(v___f_131_, 1, v_toPure_126_);
lean_closure_set(v___f_131_, 2, v_f_121_);
lean_closure_set(v___f_131_, 3, v___f_129_);
lean_closure_set(v___f_131_, 4, v_orElse_124_);
v___x_132_ = lean_box(0);
v___x_133_ = l_List_mapM_loop___redArg(v_inst_118_, v___f_131_, v_L_120_, v___x_132_);
v___x_134_ = lean_apply_4(v_toBind_123_, lean_box(0), lean_box(0), v___x_133_, v___f_130_);
return v___x_134_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM(lean_object* v_m_135_, lean_object* v_00_u03b1_136_, lean_object* v_00_u03b2_137_, lean_object* v_inst_138_, lean_object* v_inst_139_, lean_object* v_L_140_, lean_object* v_f_141_){
_start:
{
lean_object* v___x_142_; 
v___x_142_ = l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg(v_inst_138_, v_inst_139_, v_L_140_, v_f_141_);
return v___x_142_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; 
v___x_143_ = lean_unsigned_to_nat(32u);
v___x_144_ = lean_mk_empty_array_with_capacity(v___x_143_);
v___x_145_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_145_, 0, v___x_144_);
return v___x_145_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg___closed__1(void){
_start:
{
size_t v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; 
v___x_146_ = ((size_t)5ULL);
v___x_147_ = lean_unsigned_to_nat(0u);
v___x_148_ = lean_unsigned_to_nat(32u);
v___x_149_ = lean_mk_empty_array_with_capacity(v___x_148_);
v___x_150_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg___closed__0);
v___x_151_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_151_, 0, v___x_150_);
lean_ctor_set(v___x_151_, 1, v___x_149_);
lean_ctor_set(v___x_151_, 2, v___x_147_);
lean_ctor_set(v___x_151_, 3, v___x_147_);
lean_ctor_set_usize(v___x_151_, 4, v___x_146_);
return v___x_151_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(lean_object* v___y_152_){
_start:
{
lean_object* v___x_154_; lean_object* v_traceState_155_; lean_object* v_traces_156_; lean_object* v___x_157_; lean_object* v_traceState_158_; lean_object* v_env_159_; lean_object* v_nextMacroScope_160_; lean_object* v_ngen_161_; lean_object* v_auxDeclNGen_162_; lean_object* v_cache_163_; lean_object* v_recordedDeps_164_; lean_object* v_messages_165_; lean_object* v_infoState_166_; lean_object* v_snapshotTasks_167_; lean_object* v___x_169_; uint8_t v_isShared_170_; uint8_t v_isSharedCheck_186_; 
v___x_154_ = lean_st_ref_get(v___y_152_);
v_traceState_155_ = lean_ctor_get(v___x_154_, 4);
lean_inc_ref(v_traceState_155_);
lean_dec(v___x_154_);
v_traces_156_ = lean_ctor_get(v_traceState_155_, 0);
lean_inc_ref(v_traces_156_);
lean_dec_ref(v_traceState_155_);
v___x_157_ = lean_st_ref_take(v___y_152_);
v_traceState_158_ = lean_ctor_get(v___x_157_, 4);
v_env_159_ = lean_ctor_get(v___x_157_, 0);
v_nextMacroScope_160_ = lean_ctor_get(v___x_157_, 1);
v_ngen_161_ = lean_ctor_get(v___x_157_, 2);
v_auxDeclNGen_162_ = lean_ctor_get(v___x_157_, 3);
v_cache_163_ = lean_ctor_get(v___x_157_, 5);
v_recordedDeps_164_ = lean_ctor_get(v___x_157_, 6);
v_messages_165_ = lean_ctor_get(v___x_157_, 7);
v_infoState_166_ = lean_ctor_get(v___x_157_, 8);
v_snapshotTasks_167_ = lean_ctor_get(v___x_157_, 9);
v_isSharedCheck_186_ = !lean_is_exclusive(v___x_157_);
if (v_isSharedCheck_186_ == 0)
{
v___x_169_ = v___x_157_;
v_isShared_170_ = v_isSharedCheck_186_;
goto v_resetjp_168_;
}
else
{
lean_inc(v_snapshotTasks_167_);
lean_inc(v_infoState_166_);
lean_inc(v_messages_165_);
lean_inc(v_recordedDeps_164_);
lean_inc(v_cache_163_);
lean_inc(v_traceState_158_);
lean_inc(v_auxDeclNGen_162_);
lean_inc(v_ngen_161_);
lean_inc(v_nextMacroScope_160_);
lean_inc(v_env_159_);
lean_dec(v___x_157_);
v___x_169_ = lean_box(0);
v_isShared_170_ = v_isSharedCheck_186_;
goto v_resetjp_168_;
}
v_resetjp_168_:
{
uint64_t v_tid_171_; lean_object* v___x_173_; uint8_t v_isShared_174_; uint8_t v_isSharedCheck_184_; 
v_tid_171_ = lean_ctor_get_uint64(v_traceState_158_, sizeof(void*)*1);
v_isSharedCheck_184_ = !lean_is_exclusive(v_traceState_158_);
if (v_isSharedCheck_184_ == 0)
{
lean_object* v_unused_185_; 
v_unused_185_ = lean_ctor_get(v_traceState_158_, 0);
lean_dec(v_unused_185_);
v___x_173_ = v_traceState_158_;
v_isShared_174_ = v_isSharedCheck_184_;
goto v_resetjp_172_;
}
else
{
lean_dec(v_traceState_158_);
v___x_173_ = lean_box(0);
v_isShared_174_ = v_isSharedCheck_184_;
goto v_resetjp_172_;
}
v_resetjp_172_:
{
lean_object* v___x_175_; lean_object* v___x_177_; 
v___x_175_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg___closed__1);
if (v_isShared_174_ == 0)
{
lean_ctor_set(v___x_173_, 0, v___x_175_);
v___x_177_ = v___x_173_;
goto v_reusejp_176_;
}
else
{
lean_object* v_reuseFailAlloc_183_; 
v_reuseFailAlloc_183_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_183_, 0, v___x_175_);
lean_ctor_set_uint64(v_reuseFailAlloc_183_, sizeof(void*)*1, v_tid_171_);
v___x_177_ = v_reuseFailAlloc_183_;
goto v_reusejp_176_;
}
v_reusejp_176_:
{
lean_object* v___x_179_; 
if (v_isShared_170_ == 0)
{
lean_ctor_set(v___x_169_, 4, v___x_177_);
v___x_179_ = v___x_169_;
goto v_reusejp_178_;
}
else
{
lean_object* v_reuseFailAlloc_182_; 
v_reuseFailAlloc_182_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_182_, 0, v_env_159_);
lean_ctor_set(v_reuseFailAlloc_182_, 1, v_nextMacroScope_160_);
lean_ctor_set(v_reuseFailAlloc_182_, 2, v_ngen_161_);
lean_ctor_set(v_reuseFailAlloc_182_, 3, v_auxDeclNGen_162_);
lean_ctor_set(v_reuseFailAlloc_182_, 4, v___x_177_);
lean_ctor_set(v_reuseFailAlloc_182_, 5, v_cache_163_);
lean_ctor_set(v_reuseFailAlloc_182_, 6, v_recordedDeps_164_);
lean_ctor_set(v_reuseFailAlloc_182_, 7, v_messages_165_);
lean_ctor_set(v_reuseFailAlloc_182_, 8, v_infoState_166_);
lean_ctor_set(v_reuseFailAlloc_182_, 9, v_snapshotTasks_167_);
v___x_179_ = v_reuseFailAlloc_182_;
goto v_reusejp_178_;
}
v_reusejp_178_:
{
lean_object* v___x_180_; uint8_t v_tag_181_; 
v___x_180_ = lean_st_ref_put(v___y_152_, v___x_179_);
v_tag_181_ = 0;
struct lean_results_1 _res = {v_traces_156_, v_tag_181_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg___boxed(lean_object* v___y_187_, lean_object* v___y_188_){
_start:
{
lean_object* v_res_189_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v___y_187_);
v_res_189_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_189_, 0, _res.v0);
}
lean_dec(v___y_187_);
return v_res_189_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1(lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v___y_193_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___boxed(lean_object* v___y_197_, lean_object* v___y_198_, lean_object* v___y_199_, lean_object* v___y_200_, lean_object* v___y_201_){
_start:
{
lean_object* v_res_202_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1(v___y_197_, v___y_198_, v___y_199_, v___y_200_);
v_res_202_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_202_, 0, _res.v0);
}
lean_dec(v___y_200_);
lean_dec_ref(v___y_199_);
lean_dec(v___y_198_);
lean_dec_ref(v___y_197_);
return v_res_202_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(lean_object* v_opts_203_, lean_object* v_opt_204_){
_start:
{
lean_object* v_name_205_; lean_object* v_defValue_206_; lean_object* v_map_207_; lean_object* v___x_208_; 
v_name_205_ = lean_ctor_get(v_opt_204_, 0);
v_defValue_206_ = lean_ctor_get(v_opt_204_, 1);
v_map_207_ = lean_ctor_get(v_opts_203_, 0);
v___x_208_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_207_, v_name_205_);
if (!lean_is_scalar(v___x_208_))
{
lean_object* v_val_210_; 
v_val_210_ = lean_ctor_get(v___x_208_, 0);
lean_inc(v_val_210_);
lean_dec_ref_known(v___x_208_, 1);
if (lean_obj_tag(v_val_210_) == 1)
{
uint8_t v_v_211_; 
v_v_211_ = lean_ctor_get_uint8(v_val_210_, 0);
lean_dec_ref_known(v_val_210_, 0);
return v_v_211_;
}
else
{
uint8_t v___x_212_; 
lean_dec(v_val_210_);
v___x_212_ = lean_unbox(v_defValue_206_);
return v___x_212_;
}
}
else
{
uint8_t v___x_209_; 
v___x_209_ = lean_unbox(v_defValue_206_);
return v___x_209_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2___boxed(lean_object* v_opts_213_, lean_object* v_opt_214_){
_start:
{
uint8_t v_res_215_; lean_object* v_r_216_; 
v_res_215_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_opts_213_, v_opt_214_);
lean_dec_ref(v_opt_214_);
lean_dec_ref(v_opts_213_);
v_r_216_ = lean_box(v_res_215_);
return v_r_216_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__4___redArg(lean_object* v_x_217_, lean_object* v___y_218_, lean_object* v___y_219_, lean_object* v___y_220_, lean_object* v___y_221_){
_start:
{
lean_object* v___y_223_; uint8_t v___y_224_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_219_, v___y_221_);
v___y_223_ = _res.v0;
v___y_224_ = _res.v1;
}
if (v___y_224_ == 0)
{
lean_object* v___x_225_; 
lean_inc(v___y_221_);
lean_inc_ref(v___y_220_);
lean_inc(v___y_219_);
lean_inc_ref(v___y_218_);
v___x_225_ = lean_apply_5(v_x_217_, v___y_218_, v___y_219_, v___y_220_, v___y_221_, lean_box(0));
if (lean_ptr_tag(v___x_225_) == 0)
{
lean_object* v_a_226_; lean_object* v___x_228_; uint8_t v_isShared_229_; uint8_t v_isSharedCheck_234_; 
lean_dec(v___y_223_);
v_a_226_ = lean_ctor_get(v___x_225_, 0);
v_isSharedCheck_234_ = !lean_is_exclusive(v___x_225_);
if (v_isSharedCheck_234_ == 0)
{
v___x_228_ = v___x_225_;
v_isShared_229_ = v_isSharedCheck_234_;
goto v_resetjp_227_;
}
else
{
lean_inc(v_a_226_);
lean_dec(v___x_225_);
v___x_228_ = lean_box(0);
v_isShared_229_ = v_isSharedCheck_234_;
goto v_resetjp_227_;
}
v_resetjp_227_:
{
lean_object* v___x_231_; 
if (v_isShared_229_ == 0)
{
lean_ctor_set_tag(v___x_228_, 1);
v___x_231_ = v___x_228_;
goto v_reusejp_230_;
}
else
{
lean_object* v_reuseFailAlloc_233_; 
v_reuseFailAlloc_233_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_233_, 0, v_a_226_);
v___x_231_ = v_reuseFailAlloc_233_;
goto v_reusejp_230_;
}
v_reusejp_230_:
{
uint8_t v_tag_232_; 
v_tag_232_ = 0;
struct lean_results_1 _res = {v___x_231_, v_tag_232_};
return _res;
}
}
}
else
{
lean_object* v_a_235_; uint8_t v___x_236_; 
v_a_235_ = lean_ctor_get(v___x_225_, 0);
lean_inc(v_a_235_);
lean_dec_ref_known(v___x_225_, 1);
v___x_236_ = l_Lean_Exception_isInterrupt(v_a_235_);
if (v___x_236_ == 0)
{
uint8_t v___x_237_; 
lean_inc(v_a_235_);
v___x_237_ = l_Lean_Exception_isRuntime(v_a_235_);
if (v___x_237_ == 0)
{
lean_object* v___y_238_; uint8_t v___y_239_; 
lean_dec(v_a_235_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_223_, v___y_219_, v___y_221_);
v___y_238_ = _res.v0;
v___y_239_ = _res.v1;
}
if (v___y_239_ == 0)
{
lean_object* v___x_240_; uint8_t v_tag_241_; 
lean_dec(v___y_238_);
v___x_240_ = lean_box(0);
v_tag_241_ = 0;
struct lean_results_1 _res = {v___x_240_, v_tag_241_};
return _res;
}
else
{
uint8_t v_tag_242_; 
v_tag_242_ = 1;
struct lean_results_1 _res = {v___y_238_, v_tag_242_};
return _res;
}
}
else
{
uint8_t v_tag_243_; 
lean_dec(v___y_223_);
v_tag_243_ = 1;
struct lean_results_1 _res = {v_a_235_, v_tag_243_};
return _res;
}
}
else
{
uint8_t v_tag_244_; 
lean_dec(v___y_223_);
v_tag_244_ = 1;
struct lean_results_1 _res = {v_a_235_, v_tag_244_};
return _res;
}
}
}
else
{
uint8_t v_tag_245_; 
lean_dec_ref(v_x_217_);
v_tag_245_ = 1;
struct lean_results_1 _res = {v___y_223_, v_tag_245_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__4___redArg___boxed(lean_object* v_x_246_, lean_object* v___y_247_, lean_object* v___y_248_, lean_object* v___y_249_, lean_object* v___y_250_, lean_object* v___y_251_){
_start:
{
lean_object* v_res_252_; 
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__4___redArg(v_x_246_, v___y_247_, v___y_248_, v___y_249_, v___y_250_);
v_res_252_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_252_, 0, _res.v0);
}
lean_dec(v___y_250_);
lean_dec_ref(v___y_249_);
lean_dec(v___y_248_);
lean_dec_ref(v___y_247_);
return v_res_252_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__4(lean_object* v_00_u03b1_253_, lean_object* v_x_254_, lean_object* v___y_255_, lean_object* v___y_256_, lean_object* v___y_257_, lean_object* v___y_258_){
_start:
{
return l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__4___redArg(v_x_254_, v___y_255_, v___y_256_, v___y_257_, v___y_258_);
}
}
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__4___boxed(lean_object* v_00_u03b1_262_, lean_object* v_x_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_, lean_object* v___y_267_, lean_object* v___y_268_){
_start:
{
lean_object* v_res_269_; 
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__4(v_00_u03b1_262_, v_x_263_, v___y_264_, v___y_265_, v___y_266_, v___y_267_);
v_res_269_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_269_, 0, _res.v0);
}
lean_dec(v___y_267_);
lean_dec_ref(v___y_266_);
lean_dec(v___y_265_);
lean_dec_ref(v___y_264_);
return v_res_269_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__5(lean_object* v_msgData_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_){
_start:
{
lean_object* v___x_276_; lean_object* v_env_277_; uint8_t v___x_278_; lean_object* v_env_279_; lean_object* v___x_280_; lean_object* v_toCold_281_; lean_object* v_mctx_282_; lean_object* v_lctx_283_; lean_object* v_options_284_; lean_object* v___x_285_; lean_object* v___x_286_; uint8_t v_tag_287_; 
v___x_276_ = lean_st_ref_get(v___y_274_);
v_env_277_ = lean_ctor_get(v___x_276_, 0);
lean_inc_ref(v_env_277_);
lean_dec(v___x_276_);
v___x_278_ = 0;
v_env_279_ = l_Lean_Environment_setRecordingDeps(v_env_277_, v___x_278_);
v___x_280_ = lean_st_ref_get(v___y_272_);
v_toCold_281_ = lean_ctor_get(v___y_273_, 0);
v_mctx_282_ = lean_ctor_get(v___x_280_, 0);
lean_inc_ref(v_mctx_282_);
lean_dec(v___x_280_);
v_lctx_283_ = lean_ctor_get(v___y_271_, 2);
v_options_284_ = lean_ctor_get(v_toCold_281_, 2);
lean_inc_ref(v_options_284_);
lean_inc_ref(v_lctx_283_);
v___x_285_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_285_, 0, v_env_279_);
lean_ctor_set(v___x_285_, 1, v_mctx_282_);
lean_ctor_set(v___x_285_, 2, v_lctx_283_);
lean_ctor_set(v___x_285_, 3, v_options_284_);
v___x_286_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_286_, 0, v___x_285_);
lean_ctor_set(v___x_286_, 1, v_msgData_270_);
v_tag_287_ = 0;
struct lean_results_1 _res = {v___x_286_, v_tag_287_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__5___boxed(lean_object* v_msgData_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_, lean_object* v___y_292_, lean_object* v___y_293_){
_start:
{
lean_object* v_res_294_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__5(v_msgData_288_, v___y_289_, v___y_290_, v___y_291_, v___y_292_);
v_res_294_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_294_, 0, _res.v0);
}
lean_dec(v___y_292_);
lean_dec_ref(v___y_291_);
lean_dec(v___y_290_);
lean_dec_ref(v___y_289_);
return v_res_294_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0___closed__1(void){
_start:
{
lean_object* v___x_296_; lean_object* v___x_297_; 
v___x_296_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0___closed__0));
v___x_297_ = l_Lean_stringToMessageData(v___x_296_);
return v___x_297_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0(lean_object* v_x_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_){
_start:
{
lean_object* v___x_304_; uint8_t v_tag_305_; 
v___x_304_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0___closed__1, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0___closed__1_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0___closed__1);
v_tag_305_ = 0;
struct lean_results_1 _res = {v___x_304_, v_tag_305_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0___boxed(lean_object* v_x_306_, lean_object* v___y_307_, lean_object* v___y_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_){
_start:
{
lean_object* v_res_312_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__0(v_x_306_, v___y_307_, v___y_308_, v___y_309_, v___y_310_);
v_res_312_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_312_, 0, _res.v0);
}
lean_dec(v___y_310_);
lean_dec_ref(v___y_309_);
lean_dec(v___y_308_);
lean_dec_ref(v___y_307_);
lean_dec_ref(v_x_306_);
return v_res_312_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1___closed__1(void){
_start:
{
lean_object* v___x_314_; lean_object* v___x_315_; 
v___x_314_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1___closed__0));
v___x_315_ = l_Lean_stringToMessageData(v___x_314_);
return v___x_315_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1(lean_object* v_x_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_){
_start:
{
lean_object* v___x_322_; uint8_t v_tag_323_; 
v___x_322_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1___closed__1, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1___closed__1_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1___closed__1);
v_tag_323_ = 0;
struct lean_results_1 _res = {v___x_322_, v_tag_323_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1___boxed(lean_object* v_x_324_, lean_object* v___y_325_, lean_object* v___y_326_, lean_object* v___y_327_, lean_object* v___y_328_, lean_object* v___y_329_){
_start:
{
lean_object* v_res_330_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__1(v_x_324_, v___y_325_, v___y_326_, v___y_327_, v___y_328_);
v_res_330_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_330_, 0, _res.v0);
}
lean_dec(v___y_328_);
lean_dec_ref(v___y_327_);
lean_dec(v___y_326_);
lean_dec_ref(v___y_325_);
lean_dec_ref(v_x_324_);
return v_res_330_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4___closed__1(void){
_start:
{
lean_object* v___x_332_; lean_object* v___x_333_; 
v___x_332_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4___closed__0));
v___x_333_ = l_Lean_stringToMessageData(v___x_332_);
return v___x_333_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4(lean_object* v_x_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_){
_start:
{
lean_object* v___x_340_; uint8_t v_tag_341_; 
v___x_340_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4___closed__1, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4___closed__1_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4___closed__1);
v_tag_341_ = 0;
struct lean_results_1 _res = {v___x_340_, v_tag_341_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4___boxed(lean_object* v_x_342_, lean_object* v___y_343_, lean_object* v___y_344_, lean_object* v___y_345_, lean_object* v___y_346_, lean_object* v___y_347_){
_start:
{
lean_object* v_res_348_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__4(v_x_342_, v___y_343_, v___y_344_, v___y_345_, v___y_346_);
v_res_348_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_348_, 0, _res.v0);
}
lean_dec(v___y_346_);
lean_dec_ref(v___y_345_);
lean_dec(v___y_344_);
lean_dec_ref(v___y_343_);
lean_dec_ref(v_x_342_);
return v_res_348_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2___closed__1(void){
_start:
{
lean_object* v___x_350_; lean_object* v___x_351_; 
v___x_350_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2___closed__0));
v___x_351_ = l_Lean_stringToMessageData(v___x_350_);
return v___x_351_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2(lean_object* v_x_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_, lean_object* v___y_356_){
_start:
{
lean_object* v___x_358_; uint8_t v_tag_359_; 
v___x_358_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2___closed__1, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2___closed__1_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2___closed__1);
v_tag_359_ = 0;
struct lean_results_1 _res = {v___x_358_, v_tag_359_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2___boxed(lean_object* v_x_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_){
_start:
{
lean_object* v_res_366_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__2(v_x_360_, v___y_361_, v___y_362_, v___y_363_, v___y_364_);
v_res_366_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_366_, 0, _res.v0);
}
lean_dec(v___y_364_);
lean_dec_ref(v___y_363_);
lean_dec(v___y_362_);
lean_dec_ref(v___y_361_);
lean_dec_ref(v_x_360_);
return v_res_366_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3___closed__1(void){
_start:
{
lean_object* v___x_368_; lean_object* v___x_369_; 
v___x_368_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3___closed__0));
v___x_369_ = l_Lean_stringToMessageData(v___x_368_);
return v___x_369_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3(lean_object* v_head_370_, lean_object* v_x_371_, lean_object* v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_){
_start:
{
lean_object* v___x_377_; lean_object* v___y_378_; uint8_t v___y_379_; lean_object* v___x_380_; lean_object* v___x_381_; uint8_t v_tag_382_; 
v___x_377_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_377_, 0, v_head_370_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__5(v___x_377_, v___y_372_, v___y_373_, v___y_374_, v___y_375_);
v___y_378_ = _res.v0;
v___y_379_ = _res.v1;
}
v___x_380_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3___closed__1, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3___closed__1_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3___closed__1);
v___x_381_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_381_, 0, v___x_380_);
lean_ctor_set(v___x_381_, 1, v___y_378_);
v_tag_382_ = 0;
struct lean_results_1 _res = {v___x_381_, v_tag_382_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3___boxed(lean_object* v_head_383_, lean_object* v_x_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_){
_start:
{
lean_object* v_res_390_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3(v_head_383_, v_x_384_, v___y_385_, v___y_386_, v___y_387_, v___y_388_);
v_res_390_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_390_, 0, _res.v0);
}
lean_dec(v___y_388_);
lean_dec_ref(v___y_387_);
lean_dec(v___y_386_);
lean_dec_ref(v___y_385_);
lean_dec_ref(v_x_384_);
return v_res_390_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__6(lean_object* v_opts_391_, lean_object* v_opt_392_){
_start:
{
lean_object* v_name_393_; lean_object* v_defValue_394_; lean_object* v_map_395_; lean_object* v___x_396_; 
v_name_393_ = lean_ctor_get(v_opt_392_, 0);
v_defValue_394_ = lean_ctor_get(v_opt_392_, 1);
v_map_395_ = lean_ctor_get(v_opts_391_, 0);
v___x_396_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_395_, v_name_393_);
if (!lean_is_scalar(v___x_396_))
{
lean_object* v_val_397_; 
v_val_397_ = lean_ctor_get(v___x_396_, 0);
lean_inc(v_val_397_);
lean_dec_ref_known(v___x_396_, 1);
if (lean_obj_tag(v_val_397_) == 3)
{
lean_object* v_v_398_; 
v_v_398_ = lean_ctor_get(v_val_397_, 0);
lean_inc(v_v_398_);
lean_dec_ref_known(v_val_397_, 1);
return v_v_398_;
}
else
{
lean_dec(v_val_397_);
lean_inc(v_defValue_394_);
return v_defValue_394_;
}
}
else
{
lean_inc(v_defValue_394_);
return v_defValue_394_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__6___boxed(lean_object* v_opts_399_, lean_object* v_opt_400_){
_start:
{
lean_object* v_res_401_; 
v_res_401_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__6(v_opts_399_, v_opt_400_);
lean_dec_ref(v_opt_400_);
lean_dec_ref(v_opts_399_);
return v_res_401_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7_spec__12(lean_object* v_e_402_){
_start:
{
if (lean_ptr_tag(v_e_402_) == 0)
{
uint8_t v___x_403_; 
v___x_403_ = 2;
return v___x_403_;
}
else
{
lean_object* v_a_404_; 
v_a_404_ = lean_ctor_get(v_e_402_, 0);
if (!lean_is_scalar(v_a_404_))
{
uint8_t v___x_406_; 
v___x_406_ = 0;
return v___x_406_;
}
else
{
uint8_t v___x_405_; 
v___x_405_ = 1;
return v___x_405_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7_spec__12___boxed(lean_object* v_e_407_){
_start:
{
uint8_t v_res_408_; lean_object* v_r_409_; 
v_res_408_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7_spec__12(v_e_407_);
lean_dec_ref(v_e_407_);
v_r_409_ = lean_box(v_res_408_);
return v_r_409_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4___redArg(lean_object* v_x_410_){
_start:
{
if (lean_ptr_tag(v_x_410_) == 0)
{
lean_object* v_a_412_; uint8_t v_tag_413_; 
v_a_412_ = lean_ctor_get(v_x_410_, 0);
v_tag_413_ = 1;
lean_inc(v_a_412_);
struct lean_results_1 _res = {v_a_412_, v_tag_413_};
return _res;
}
else
{
lean_object* v_a_414_; uint8_t v_tag_415_; 
v_a_414_ = lean_ctor_get(v_x_410_, 0);
v_tag_415_ = 0;
lean_inc(v_a_414_);
struct lean_results_1 _res = {v_a_414_, v_tag_415_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4___redArg___boxed(lean_object* v_x_416_, lean_object* v___y_417_){
_start:
{
lean_object* v_res_418_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4___redArg(v_x_416_);
v_res_418_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_418_, 0, _res.v0);
}
lean_dec_ref(v_x_416_);
return v_res_418_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__3_spec__6(size_t v_sz_419_, size_t v_i_420_, lean_object* v_bs_421_){
_start:
{
uint8_t v___x_422_; 
v___x_422_ = lean_usize_dec_lt(v_i_420_, v_sz_419_);
if (v___x_422_ == 0)
{
return v_bs_421_;
}
else
{
lean_object* v_v_423_; lean_object* v_msg_424_; lean_object* v___x_425_; lean_object* v_bs_x27_426_; size_t v___x_427_; size_t v___x_428_; lean_object* v___x_429_; 
v_v_423_ = lean_array_uget_borrowed(v_bs_421_, v_i_420_);
v_msg_424_ = lean_ctor_get(v_v_423_, 1);
lean_inc_ref(v_msg_424_);
v___x_425_ = lean_unsigned_to_nat(0u);
v_bs_x27_426_ = lean_array_uset(v_bs_421_, v_i_420_, v___x_425_);
v___x_427_ = ((size_t)1ULL);
v___x_428_ = lean_usize_add(v_i_420_, v___x_427_);
v___x_429_ = lean_array_uset(v_bs_x27_426_, v_i_420_, v_msg_424_);
v_i_420_ = v___x_428_;
v_bs_421_ = v___x_429_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__3_spec__6___boxed(lean_object* v_sz_431_, lean_object* v_i_432_, lean_object* v_bs_433_){
_start:
{
size_t v_sz_boxed_434_; size_t v_i_boxed_435_; lean_object* v_res_436_; 
v_sz_boxed_434_ = lean_unbox_usize(v_sz_431_);
lean_dec(v_sz_431_);
v_i_boxed_435_ = lean_unbox_usize(v_i_432_);
lean_dec(v_i_432_);
v_res_436_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__3_spec__6(v_sz_boxed_434_, v_i_boxed_435_, v_bs_433_);
return v_res_436_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__3(lean_object* v_oldTraces_437_, lean_object* v_data_438_, lean_object* v_ref_439_, lean_object* v_msg_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_, lean_object* v___y_444_){
_start:
{
lean_object* v_toCold_446_; lean_object* v_currRecDepth_447_; lean_object* v_ref_448_; uint16_t v_optionFlags_449_; uint8_t v_suppressElabErrors_450_; uint8_t v_checkDeprecated_451_; uint8_t v_isRecordingDeps_452_; lean_object* v_ref_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v_traceState_456_; lean_object* v_traces_457_; lean_object* v___x_458_; size_t v_sz_459_; size_t v___x_460_; lean_object* v___x_461_; lean_object* v_msg_462_; lean_object* v___y_463_; uint8_t v___y_464_; lean_object* v___x_465_; lean_object* v_traceState_466_; lean_object* v_env_467_; lean_object* v_nextMacroScope_468_; lean_object* v_ngen_469_; lean_object* v_auxDeclNGen_470_; lean_object* v_cache_471_; lean_object* v_recordedDeps_472_; lean_object* v_messages_473_; lean_object* v_infoState_474_; lean_object* v_snapshotTasks_475_; lean_object* v___x_477_; uint8_t v_isShared_478_; uint8_t v_isSharedCheck_496_; 
v_toCold_446_ = lean_ctor_get(v___y_443_, 0);
v_currRecDepth_447_ = lean_ctor_get(v___y_443_, 1);
v_ref_448_ = lean_ctor_get(v___y_443_, 2);
v_optionFlags_449_ = lean_ctor_get_uint16(v___y_443_, sizeof(void*)*3);
v_suppressElabErrors_450_ = lean_ctor_get_uint8(v___y_443_, sizeof(void*)*3 + 2);
v_checkDeprecated_451_ = lean_ctor_get_uint8(v___y_443_, sizeof(void*)*3 + 3);
v_isRecordingDeps_452_ = lean_ctor_get_uint8(v___y_443_, sizeof(void*)*3 + 4);
v_ref_453_ = l_Lean_replaceRef(v_ref_439_, v_ref_448_);
lean_inc(v_currRecDepth_447_);
lean_inc_ref(v_toCold_446_);
v___x_454_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_454_, 0, v_toCold_446_);
lean_ctor_set(v___x_454_, 1, v_currRecDepth_447_);
lean_ctor_set(v___x_454_, 2, v_ref_453_);
lean_ctor_set_uint16(v___x_454_, sizeof(void*)*3, v_optionFlags_449_);
lean_ctor_set_uint8(v___x_454_, sizeof(void*)*3 + 2, v_suppressElabErrors_450_);
lean_ctor_set_uint8(v___x_454_, sizeof(void*)*3 + 3, v_checkDeprecated_451_);
lean_ctor_set_uint8(v___x_454_, sizeof(void*)*3 + 4, v_isRecordingDeps_452_);
v___x_455_ = lean_st_ref_get(v___y_444_);
v_traceState_456_ = lean_ctor_get(v___x_455_, 4);
lean_inc_ref(v_traceState_456_);
lean_dec(v___x_455_);
v_traces_457_ = lean_ctor_get(v_traceState_456_, 0);
lean_inc_ref(v_traces_457_);
lean_dec_ref(v_traceState_456_);
v___x_458_ = l_Lean_PersistentArray_toArray___redArg(v_traces_457_);
lean_dec_ref(v_traces_457_);
v_sz_459_ = lean_array_size(v___x_458_);
v___x_460_ = ((size_t)0ULL);
v___x_461_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__3_spec__6(v_sz_459_, v___x_460_, v___x_458_);
v_msg_462_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_462_, 0, v_data_438_);
lean_ctor_set(v_msg_462_, 1, v_msg_440_);
lean_ctor_set(v_msg_462_, 2, v___x_461_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__5(v_msg_462_, v___y_441_, v___y_442_, v___x_454_, v___y_444_);
v___y_463_ = _res.v0;
v___y_464_ = _res.v1;
}
lean_dec_ref_known(v___x_454_, 3);
v___x_465_ = lean_st_ref_take(v___y_444_);
v_traceState_466_ = lean_ctor_get(v___x_465_, 4);
v_env_467_ = lean_ctor_get(v___x_465_, 0);
v_nextMacroScope_468_ = lean_ctor_get(v___x_465_, 1);
v_ngen_469_ = lean_ctor_get(v___x_465_, 2);
v_auxDeclNGen_470_ = lean_ctor_get(v___x_465_, 3);
v_cache_471_ = lean_ctor_get(v___x_465_, 5);
v_recordedDeps_472_ = lean_ctor_get(v___x_465_, 6);
v_messages_473_ = lean_ctor_get(v___x_465_, 7);
v_infoState_474_ = lean_ctor_get(v___x_465_, 8);
v_snapshotTasks_475_ = lean_ctor_get(v___x_465_, 9);
v_isSharedCheck_496_ = !lean_is_exclusive(v___x_465_);
if (v_isSharedCheck_496_ == 0)
{
v___x_477_ = v___x_465_;
v_isShared_478_ = v_isSharedCheck_496_;
goto v_resetjp_476_;
}
else
{
lean_inc(v_snapshotTasks_475_);
lean_inc(v_infoState_474_);
lean_inc(v_messages_473_);
lean_inc(v_recordedDeps_472_);
lean_inc(v_cache_471_);
lean_inc(v_traceState_466_);
lean_inc(v_auxDeclNGen_470_);
lean_inc(v_ngen_469_);
lean_inc(v_nextMacroScope_468_);
lean_inc(v_env_467_);
lean_dec(v___x_465_);
v___x_477_ = lean_box(0);
v_isShared_478_ = v_isSharedCheck_496_;
goto v_resetjp_476_;
}
v_resetjp_476_:
{
uint64_t v_tid_479_; lean_object* v___x_481_; uint8_t v_isShared_482_; uint8_t v_isSharedCheck_494_; 
v_tid_479_ = lean_ctor_get_uint64(v_traceState_466_, sizeof(void*)*1);
v_isSharedCheck_494_ = !lean_is_exclusive(v_traceState_466_);
if (v_isSharedCheck_494_ == 0)
{
lean_object* v_unused_495_; 
v_unused_495_ = lean_ctor_get(v_traceState_466_, 0);
lean_dec(v_unused_495_);
v___x_481_ = v_traceState_466_;
v_isShared_482_ = v_isSharedCheck_494_;
goto v_resetjp_480_;
}
else
{
lean_dec(v_traceState_466_);
v___x_481_ = lean_box(0);
v_isShared_482_ = v_isSharedCheck_494_;
goto v_resetjp_480_;
}
v_resetjp_480_:
{
lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_487_; 
v___x_483_ = lean_box(0);
v___x_484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_484_, 0, v_ref_439_);
lean_ctor_set(v___x_484_, 1, v___y_463_);
v___x_485_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_437_, v___x_484_);
if (v_isShared_482_ == 0)
{
lean_ctor_set(v___x_481_, 0, v___x_485_);
v___x_487_ = v___x_481_;
goto v_reusejp_486_;
}
else
{
lean_object* v_reuseFailAlloc_493_; 
v_reuseFailAlloc_493_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_493_, 0, v___x_485_);
lean_ctor_set_uint64(v_reuseFailAlloc_493_, sizeof(void*)*1, v_tid_479_);
v___x_487_ = v_reuseFailAlloc_493_;
goto v_reusejp_486_;
}
v_reusejp_486_:
{
lean_object* v___x_489_; 
if (v_isShared_478_ == 0)
{
lean_ctor_set(v___x_477_, 4, v___x_487_);
v___x_489_ = v___x_477_;
goto v_reusejp_488_;
}
else
{
lean_object* v_reuseFailAlloc_492_; 
v_reuseFailAlloc_492_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_492_, 0, v_env_467_);
lean_ctor_set(v_reuseFailAlloc_492_, 1, v_nextMacroScope_468_);
lean_ctor_set(v_reuseFailAlloc_492_, 2, v_ngen_469_);
lean_ctor_set(v_reuseFailAlloc_492_, 3, v_auxDeclNGen_470_);
lean_ctor_set(v_reuseFailAlloc_492_, 4, v___x_487_);
lean_ctor_set(v_reuseFailAlloc_492_, 5, v_cache_471_);
lean_ctor_set(v_reuseFailAlloc_492_, 6, v_recordedDeps_472_);
lean_ctor_set(v_reuseFailAlloc_492_, 7, v_messages_473_);
lean_ctor_set(v_reuseFailAlloc_492_, 8, v_infoState_474_);
lean_ctor_set(v_reuseFailAlloc_492_, 9, v_snapshotTasks_475_);
v___x_489_ = v_reuseFailAlloc_492_;
goto v_reusejp_488_;
}
v_reusejp_488_:
{
lean_object* v___x_490_; uint8_t v_tag_491_; 
v___x_490_ = lean_st_ref_put(v___y_444_, v___x_489_);
v_tag_491_ = 0;
struct lean_results_1 _res = {v___x_483_, v_tag_491_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__3___boxed(lean_object* v_oldTraces_497_, lean_object* v_data_498_, lean_object* v_ref_499_, lean_object* v_msg_500_, lean_object* v___y_501_, lean_object* v___y_502_, lean_object* v___y_503_, lean_object* v___y_504_, lean_object* v___y_505_){
_start:
{
lean_object* v_res_506_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__3(v_oldTraces_497_, v_data_498_, v_ref_499_, v_msg_500_, v___y_501_, v___y_502_, v___y_503_, v___y_504_);
v_res_506_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_506_, 0, _res.v0);
}
lean_dec(v___y_504_);
lean_dec_ref(v___y_503_);
lean_dec(v___y_502_);
lean_dec_ref(v___y_501_);
return v_res_506_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___closed__1(void){
_start:
{
lean_object* v___x_508_; lean_object* v___x_509_; 
v___x_508_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___closed__0));
v___x_509_ = l_Lean_stringToMessageData(v___x_508_);
return v___x_509_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7(lean_object* v_cls_510_, uint8_t v_collapsed_511_, lean_object* v_tag_512_, lean_object* v_opts_513_, uint8_t v_clsEnabled_514_, lean_object* v_oldTraces_515_, lean_object* v_msg_516_, lean_object* v_resStartStop_517_, lean_object* v___y_518_, lean_object* v___y_519_, lean_object* v___y_520_, lean_object* v___y_521_){
_start:
{
lean_object* v_fst_523_; lean_object* v_snd_524_; lean_object* v___y_526_; lean_object* v___y_527_; lean_object* v_data_528_; lean_object* v_fst_534_; lean_object* v_snd_535_; lean_object* v___x_536_; uint8_t v___x_537_; lean_object* v___y_539_; lean_object* v_a_540_; uint8_t v___y_555_; double v___y_588_; 
v_fst_523_ = lean_ctor_get(v_resStartStop_517_, 0);
lean_inc(v_fst_523_);
v_snd_524_ = lean_ctor_get(v_resStartStop_517_, 1);
lean_inc(v_snd_524_);
lean_dec_ref(v_resStartStop_517_);
v_fst_534_ = lean_ctor_get(v_snd_524_, 0);
lean_inc(v_fst_534_);
v_snd_535_ = lean_ctor_get(v_snd_524_, 1);
lean_inc(v_snd_535_);
lean_dec(v_snd_524_);
v___x_536_ = l_Lean_trace_profiler;
v___x_537_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_opts_513_, v___x_536_);
if (v___x_537_ == 0)
{
v___y_555_ = v___x_537_;
goto v___jp_554_;
}
else
{
lean_object* v___x_593_; uint8_t v___x_594_; 
v___x_593_ = l_Lean_trace_profiler_useHeartbeats;
v___x_594_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_opts_513_, v___x_593_);
if (v___x_594_ == 0)
{
lean_object* v___x_595_; lean_object* v___x_596_; double v___x_597_; double v___x_598_; double v___x_599_; 
v___x_595_ = l_Lean_trace_profiler_threshold;
v___x_596_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__6(v_opts_513_, v___x_595_);
v___x_597_ = lean_float_of_nat(v___x_596_);
lean_dec(v___x_596_);
v___x_598_ = lean_float_of_bits(4652007308841189376ULL);
v___x_599_ = lean_float_div(v___x_597_, v___x_598_);
v___y_588_ = v___x_599_;
goto v___jp_587_;
}
else
{
lean_object* v___x_600_; lean_object* v___x_601_; double v___x_602_; 
v___x_600_ = l_Lean_trace_profiler_threshold;
v___x_601_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__6(v_opts_513_, v___x_600_);
v___x_602_ = lean_float_of_nat(v___x_601_);
lean_dec(v___x_601_);
v___y_588_ = v___x_602_;
goto v___jp_587_;
}
}
v___jp_525_:
{
lean_object* v___y_529_; uint8_t v___y_530_; 
lean_inc(v___y_527_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__3(v_oldTraces_515_, v_data_528_, v___y_527_, v___y_526_, v___y_518_, v___y_519_, v___y_520_, v___y_521_);
v___y_529_ = _res.v0;
v___y_530_ = _res.v1;
}
if (v___y_530_ == 0)
{
lean_object* v___y_531_; uint8_t v___y_532_; 
lean_dec(v___y_529_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4___redArg(v_fst_523_);
v___y_531_ = _res.v0;
v___y_532_ = _res.v1;
}
lean_dec(v_fst_523_);
struct lean_results_1 _res = {v___y_531_, v___y_532_};
return _res;
}
else
{
uint8_t v_tag_533_; 
lean_dec(v_fst_523_);
v_tag_533_ = 1;
struct lean_results_1 _res = {v___y_529_, v_tag_533_};
return _res;
}
}
v___jp_538_:
{
uint8_t v_result_541_; lean_object* v___x_542_; lean_object* v___x_543_; double v___x_544_; lean_object* v_data_545_; 
v_result_541_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7_spec__12(v_fst_523_);
v___x_542_ = lean_box(v_result_541_);
v___x_543_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_543_, 0, v___x_542_);
v___x_544_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_512_);
lean_inc_ref(v___x_543_);
lean_inc(v_cls_510_);
v_data_545_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_545_, 0, v_cls_510_);
lean_ctor_set(v_data_545_, 1, v___x_543_);
lean_ctor_set(v_data_545_, 2, v_tag_512_);
lean_ctor_set_float(v_data_545_, sizeof(void*)*3, v___x_544_);
lean_ctor_set_float(v_data_545_, sizeof(void*)*3 + 8, v___x_544_);
lean_ctor_set_uint8(v_data_545_, sizeof(void*)*3 + 16, v_collapsed_511_);
if (v___x_537_ == 0)
{
lean_dec_ref_known(v___x_543_, 1);
lean_dec(v_snd_535_);
lean_dec(v_fst_534_);
lean_dec_ref(v_tag_512_);
lean_dec(v_cls_510_);
v___y_526_ = v_a_540_;
v___y_527_ = v___y_539_;
v_data_528_ = v_data_545_;
goto v___jp_525_;
}
else
{
lean_object* v_data_546_; double v___x_547_; double v___x_548_; 
lean_dec_ref_known(v_data_545_, 3);
v_data_546_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_546_, 0, v_cls_510_);
lean_ctor_set(v_data_546_, 1, v___x_543_);
lean_ctor_set(v_data_546_, 2, v_tag_512_);
v___x_547_ = lean_unbox_float(v_fst_534_);
lean_dec(v_fst_534_);
lean_ctor_set_float(v_data_546_, sizeof(void*)*3, v___x_547_);
v___x_548_ = lean_unbox_float(v_snd_535_);
lean_dec(v_snd_535_);
lean_ctor_set_float(v_data_546_, sizeof(void*)*3 + 8, v___x_548_);
lean_ctor_set_uint8(v_data_546_, sizeof(void*)*3 + 16, v_collapsed_511_);
v___y_526_ = v_a_540_;
v___y_527_ = v___y_539_;
v_data_528_ = v_data_546_;
goto v___jp_525_;
}
}
v___jp_549_:
{
lean_object* v_ref_550_; lean_object* v___x_551_; 
v_ref_550_ = lean_ctor_get(v___y_520_, 2);
lean_inc(v___y_521_);
lean_inc_ref(v___y_520_);
lean_inc(v___y_519_);
lean_inc_ref(v___y_518_);
lean_inc(v_fst_523_);
v___x_551_ = lean_apply_6(v_msg_516_, v_fst_523_, v___y_518_, v___y_519_, v___y_520_, v___y_521_, lean_box(0));
if (lean_ptr_tag(v___x_551_) == 0)
{
lean_object* v_a_552_; 
v_a_552_ = lean_ctor_get(v___x_551_, 0);
lean_inc(v_a_552_);
lean_dec_ref_known(v___x_551_, 1);
v___y_539_ = v_ref_550_;
v_a_540_ = v_a_552_;
goto v___jp_538_;
}
else
{
lean_object* v___x_553_; 
lean_dec_ref_known(v___x_551_, 1);
v___x_553_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___closed__1);
v___y_539_ = v_ref_550_;
v_a_540_ = v___x_553_;
goto v___jp_538_;
}
}
v___jp_554_:
{
if (v_clsEnabled_514_ == 0)
{
if (v___y_555_ == 0)
{
lean_object* v___x_556_; lean_object* v_traceState_557_; lean_object* v_env_558_; lean_object* v_nextMacroScope_559_; lean_object* v_ngen_560_; lean_object* v_auxDeclNGen_561_; lean_object* v_cache_562_; lean_object* v_recordedDeps_563_; lean_object* v_messages_564_; lean_object* v_infoState_565_; lean_object* v_snapshotTasks_566_; lean_object* v___x_568_; uint8_t v_isShared_569_; uint8_t v_isSharedCheck_586_; 
lean_dec(v_snd_535_);
lean_dec(v_fst_534_);
lean_dec_ref(v_msg_516_);
lean_dec_ref(v_tag_512_);
lean_dec(v_cls_510_);
v___x_556_ = lean_st_ref_take(v___y_521_);
v_traceState_557_ = lean_ctor_get(v___x_556_, 4);
v_env_558_ = lean_ctor_get(v___x_556_, 0);
v_nextMacroScope_559_ = lean_ctor_get(v___x_556_, 1);
v_ngen_560_ = lean_ctor_get(v___x_556_, 2);
v_auxDeclNGen_561_ = lean_ctor_get(v___x_556_, 3);
v_cache_562_ = lean_ctor_get(v___x_556_, 5);
v_recordedDeps_563_ = lean_ctor_get(v___x_556_, 6);
v_messages_564_ = lean_ctor_get(v___x_556_, 7);
v_infoState_565_ = lean_ctor_get(v___x_556_, 8);
v_snapshotTasks_566_ = lean_ctor_get(v___x_556_, 9);
v_isSharedCheck_586_ = !lean_is_exclusive(v___x_556_);
if (v_isSharedCheck_586_ == 0)
{
v___x_568_ = v___x_556_;
v_isShared_569_ = v_isSharedCheck_586_;
goto v_resetjp_567_;
}
else
{
lean_inc(v_snapshotTasks_566_);
lean_inc(v_infoState_565_);
lean_inc(v_messages_564_);
lean_inc(v_recordedDeps_563_);
lean_inc(v_cache_562_);
lean_inc(v_traceState_557_);
lean_inc(v_auxDeclNGen_561_);
lean_inc(v_ngen_560_);
lean_inc(v_nextMacroScope_559_);
lean_inc(v_env_558_);
lean_dec(v___x_556_);
v___x_568_ = lean_box(0);
v_isShared_569_ = v_isSharedCheck_586_;
goto v_resetjp_567_;
}
v_resetjp_567_:
{
uint64_t v_tid_570_; lean_object* v_traces_571_; lean_object* v___x_573_; uint8_t v_isShared_574_; uint8_t v_isSharedCheck_585_; 
v_tid_570_ = lean_ctor_get_uint64(v_traceState_557_, sizeof(void*)*1);
v_traces_571_ = lean_ctor_get(v_traceState_557_, 0);
v_isSharedCheck_585_ = !lean_is_exclusive(v_traceState_557_);
if (v_isSharedCheck_585_ == 0)
{
v___x_573_ = v_traceState_557_;
v_isShared_574_ = v_isSharedCheck_585_;
goto v_resetjp_572_;
}
else
{
lean_inc(v_traces_571_);
lean_dec(v_traceState_557_);
v___x_573_ = lean_box(0);
v_isShared_574_ = v_isSharedCheck_585_;
goto v_resetjp_572_;
}
v_resetjp_572_:
{
lean_object* v___x_575_; lean_object* v___x_577_; 
v___x_575_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_515_, v_traces_571_);
lean_dec_ref(v_traces_571_);
if (v_isShared_574_ == 0)
{
lean_ctor_set(v___x_573_, 0, v___x_575_);
v___x_577_ = v___x_573_;
goto v_reusejp_576_;
}
else
{
lean_object* v_reuseFailAlloc_584_; 
v_reuseFailAlloc_584_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_584_, 0, v___x_575_);
lean_ctor_set_uint64(v_reuseFailAlloc_584_, sizeof(void*)*1, v_tid_570_);
v___x_577_ = v_reuseFailAlloc_584_;
goto v_reusejp_576_;
}
v_reusejp_576_:
{
lean_object* v___x_579_; 
if (v_isShared_569_ == 0)
{
lean_ctor_set(v___x_568_, 4, v___x_577_);
v___x_579_ = v___x_568_;
goto v_reusejp_578_;
}
else
{
lean_object* v_reuseFailAlloc_583_; 
v_reuseFailAlloc_583_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_583_, 0, v_env_558_);
lean_ctor_set(v_reuseFailAlloc_583_, 1, v_nextMacroScope_559_);
lean_ctor_set(v_reuseFailAlloc_583_, 2, v_ngen_560_);
lean_ctor_set(v_reuseFailAlloc_583_, 3, v_auxDeclNGen_561_);
lean_ctor_set(v_reuseFailAlloc_583_, 4, v___x_577_);
lean_ctor_set(v_reuseFailAlloc_583_, 5, v_cache_562_);
lean_ctor_set(v_reuseFailAlloc_583_, 6, v_recordedDeps_563_);
lean_ctor_set(v_reuseFailAlloc_583_, 7, v_messages_564_);
lean_ctor_set(v_reuseFailAlloc_583_, 8, v_infoState_565_);
lean_ctor_set(v_reuseFailAlloc_583_, 9, v_snapshotTasks_566_);
v___x_579_ = v_reuseFailAlloc_583_;
goto v_reusejp_578_;
}
v_reusejp_578_:
{
lean_object* v___x_580_; lean_object* v___y_581_; uint8_t v___y_582_; 
v___x_580_ = lean_st_ref_put(v___y_521_, v___x_579_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4___redArg(v_fst_523_);
v___y_581_ = _res.v0;
v___y_582_ = _res.v1;
}
lean_dec(v_fst_523_);
struct lean_results_1 _res = {v___y_581_, v___y_582_};
return _res;
}
}
}
}
}
else
{
goto v___jp_549_;
}
}
else
{
goto v___jp_549_;
}
}
v___jp_587_:
{
double v___x_589_; double v___x_590_; double v___x_591_; uint8_t v___x_592_; 
v___x_589_ = lean_unbox_float(v_snd_535_);
v___x_590_ = lean_unbox_float(v_fst_534_);
v___x_591_ = lean_float_sub(v___x_589_, v___x_590_);
v___x_592_ = lean_float_decLt(v___y_588_, v___x_591_);
v___y_555_ = v___x_592_;
goto v___jp_554_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___boxed(lean_object* v_cls_603_, lean_object* v_collapsed_604_, lean_object* v_tag_605_, lean_object* v_opts_606_, lean_object* v_clsEnabled_607_, lean_object* v_oldTraces_608_, lean_object* v_msg_609_, lean_object* v_resStartStop_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_){
_start:
{
uint8_t v_collapsed_boxed_616_; uint8_t v_clsEnabled_boxed_617_; lean_object* v_res_618_; 
v_collapsed_boxed_616_ = lean_unbox(v_collapsed_604_);
v_clsEnabled_boxed_617_ = lean_unbox(v_clsEnabled_607_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7(v_cls_603_, v_collapsed_boxed_616_, v_tag_605_, v_opts_606_, v_clsEnabled_boxed_617_, v_oldTraces_608_, v_msg_609_, v_resStartStop_610_, v___y_611_, v___y_612_, v___y_613_, v___y_614_);
v_res_618_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_618_, 0, _res.v0);
}
lean_dec(v___y_614_);
lean_dec_ref(v___y_613_);
lean_dec(v___y_612_);
lean_dec_ref(v___y_611_);
lean_dec_ref(v_opts_606_);
return v_res_618_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15___redArg(lean_object* v_keys_619_, lean_object* v_k_620_, uint8_t v_miss_621_, size_t v_i_622_){
_start:
{
size_t v___x_623_; uint8_t v___x_624_; 
v___x_623_ = lean_array_size(v_keys_619_);
v___x_624_ = lean_usize_dec_lt(v_i_622_, v___x_623_);
if (v___x_624_ == 0)
{
return v_miss_621_;
}
else
{
lean_object* v_key_625_; uint8_t v___x_626_; 
v_key_625_ = lean_array_uget_borrowed(v_keys_619_, v_i_622_);
v___x_626_ = l_Lean_instBEqMVarId_beq(v_k_620_, v_key_625_);
if (v___x_626_ == 0)
{
size_t v___x_627_; size_t v___x_628_; 
v___x_627_ = ((size_t)1ULL);
v___x_628_ = lean_usize_add(v_i_622_, v___x_627_);
v_i_622_ = v___x_628_;
goto _start;
}
else
{
return v___x_626_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15___redArg___boxed(lean_object* v_keys_630_, lean_object* v_k_631_, lean_object* v_miss_632_, lean_object* v_i_633_){
_start:
{
uint8_t v_miss_boxed_634_; size_t v_i_boxed_635_; uint8_t v_res_636_; lean_object* v_r_637_; 
v_miss_boxed_634_ = lean_unbox(v_miss_632_);
v_i_boxed_635_ = lean_unbox_usize(v_i_633_);
lean_dec(v_i_633_);
v_res_636_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15___redArg(v_keys_630_, v_k_631_, v_miss_boxed_634_, v_i_boxed_635_);
lean_dec(v_k_631_);
lean_dec_ref(v_keys_630_);
v_r_637_ = lean_box(v_res_636_);
return v_r_637_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12___redArg(lean_object* v_x_638_, size_t v_x_639_, lean_object* v_x_640_){
_start:
{
if (lean_ptr_tag(v_x_638_) == 0)
{
lean_object* v_es_641_; lean_object* v___x_642_; size_t v___x_643_; size_t v___x_644_; lean_object* v_j_645_; lean_object* v___x_646_; 
v_es_641_ = lean_ctor_get(v_x_638_, 0);
v___x_642_ = lean_box(2);
v___x_643_ = ((size_t)31ULL);
v___x_644_ = lean_usize_land(v_x_639_, v___x_643_);
v_j_645_ = lean_usize_to_nat(v___x_644_);
v___x_646_ = lean_array_get_borrowed(v___x_642_, v_es_641_, v_j_645_);
lean_dec(v_j_645_);
switch(lean_obj_tag(v___x_646_))
{
case 0:
{
lean_object* v_key_647_; uint8_t v___x_648_; 
v_key_647_ = lean_ctor_get(v___x_646_, 0);
v___x_648_ = l_Lean_instBEqMVarId_beq(v_x_640_, v_key_647_);
return v___x_648_;
}
case 1:
{
lean_object* v_node_649_; size_t v___x_650_; size_t v___x_651_; 
v_node_649_ = lean_ctor_get(v___x_646_, 0);
v___x_650_ = ((size_t)5ULL);
v___x_651_ = lean_usize_shift_right(v_x_639_, v___x_650_);
v_x_638_ = v_node_649_;
v_x_639_ = v___x_651_;
goto _start;
}
case 2:
{
uint8_t v___x_653_; 
v___x_653_ = 0;
return v___x_653_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_654_; uint8_t v___x_655_; size_t v_i_656_; uint8_t v___x_657_; 
v_ks_654_ = lean_ctor_get(v_x_638_, 0);
v___x_655_ = 0;
v_i_656_ = ((size_t)0ULL);
v___x_657_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15___redArg(v_ks_654_, v_x_640_, v___x_655_, v_i_656_);
return v___x_657_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12___redArg___boxed(lean_object* v_x_658_, lean_object* v_x_659_, lean_object* v_x_660_){
_start:
{
size_t v_x_69826__boxed_661_; uint8_t v_res_662_; lean_object* v_r_663_; 
v_x_69826__boxed_661_ = lean_unbox_usize(v_x_659_);
lean_dec(v_x_659_);
v_res_662_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12___redArg(v_x_658_, v_x_69826__boxed_661_, v_x_660_);
lean_dec(v_x_660_);
lean_dec_ref(v_x_658_);
v_r_663_ = lean_box(v_res_662_);
return v_r_663_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10___redArg(lean_object* v_x_664_, lean_object* v_x_665_){
_start:
{
uint64_t v___x_666_; size_t v___x_667_; uint8_t v___x_668_; 
v___x_666_ = l_Lean_instHashableMVarId_hash(v_x_665_);
v___x_667_ = lean_uint64_to_usize(v___x_666_);
v___x_668_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12___redArg(v_x_664_, v___x_667_, v_x_665_);
return v___x_668_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10___redArg___boxed(lean_object* v_x_669_, lean_object* v_x_670_){
_start:
{
uint8_t v_res_671_; lean_object* v_r_672_; 
v_res_671_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10___redArg(v_x_669_, v_x_670_);
lean_dec(v_x_670_);
lean_dec_ref(v_x_669_);
v_r_672_ = lean_box(v_res_671_);
return v_r_672_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___redArg(lean_object* v_mvarId_673_, lean_object* v___y_674_){
_start:
{
lean_object* v___x_676_; lean_object* v_mctx_677_; lean_object* v_eAssignment_678_; uint8_t v___x_679_; uint8_t v_tag_680_; lean_object* v___x_681_; 
v___x_676_ = lean_st_ref_get(v___y_674_);
v_mctx_677_ = lean_ctor_get(v___x_676_, 0);
lean_inc_ref(v_mctx_677_);
lean_dec(v___x_676_);
v_eAssignment_678_ = lean_ctor_get(v_mctx_677_, 8);
lean_inc_ref(v_eAssignment_678_);
lean_dec_ref(v_mctx_677_);
v___x_679_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10___redArg(v_eAssignment_678_, v_mvarId_673_);
lean_dec_ref(v_eAssignment_678_);
v_tag_680_ = 0;
v___x_681_ = lean_box(v___x_679_);
struct lean_results_1 _res = {v___x_681_, v_tag_680_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___redArg___boxed(lean_object* v_mvarId_682_, lean_object* v___y_683_, lean_object* v___y_684_){
_start:
{
lean_object* v_res_685_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___redArg(v_mvarId_682_, v___y_683_);
v_res_685_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_685_, 0, _res.v0);
}
lean_dec(v___y_683_);
lean_dec(v_mvarId_682_);
return v_res_685_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(lean_object* v_msg_686_, lean_object* v___y_687_, lean_object* v___y_688_, lean_object* v___y_689_, lean_object* v___y_690_){
_start:
{
lean_object* v_ref_692_; lean_object* v___y_693_; uint8_t v___y_694_; lean_object* v___x_695_; uint8_t v_tag_696_; 
v_ref_692_ = lean_ctor_get(v___y_689_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__5(v_msg_686_, v___y_687_, v___y_688_, v___y_689_, v___y_690_);
v___y_693_ = _res.v0;
v___y_694_ = _res.v1;
}
lean_inc(v_ref_692_);
v___x_695_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_695_, 0, v_ref_692_);
lean_ctor_set(v___x_695_, 1, v___y_693_);
v_tag_696_ = 1;
struct lean_results_1 _res = {v___x_695_, v_tag_696_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg___boxed(lean_object* v_msg_697_, lean_object* v___y_698_, lean_object* v___y_699_, lean_object* v___y_700_, lean_object* v___y_701_, lean_object* v___y_702_){
_start:
{
lean_object* v_res_703_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v_msg_697_, v___y_698_, v___y_699_, v___y_700_, v___y_701_);
v_res_703_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_703_, 0, _res.v0);
}
lean_dec(v___y_701_);
lean_dec_ref(v___y_700_);
lean_dec(v___y_699_);
lean_dec_ref(v___y_698_);
return v_res_703_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___closed__1(void){
_start:
{
lean_object* v___x_705_; lean_object* v___x_706_; 
v___x_705_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___closed__0));
v___x_706_ = l_Lean_stringToMessageData(v___x_705_);
return v___x_706_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5(lean_object* v_a_707_, lean_object* v_x_708_, lean_object* v___y_709_, lean_object* v___y_710_, lean_object* v___y_711_, lean_object* v___y_712_){
_start:
{
lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; uint8_t v_tag_717_; 
v___x_714_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___closed__1, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___closed__1_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___closed__1);
v___x_715_ = l_Lean_Exception_toMessageData(v_a_707_);
v___x_716_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_716_, 0, v___x_714_);
lean_ctor_set(v___x_716_, 1, v___x_715_);
v_tag_717_ = 0;
struct lean_results_1 _res = {v___x_716_, v_tag_717_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___boxed(lean_object* v_a_718_, lean_object* v_x_719_, lean_object* v___y_720_, lean_object* v___y_721_, lean_object* v___y_722_, lean_object* v___y_723_, lean_object* v___y_724_){
_start:
{
lean_object* v_res_725_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5(v_a_718_, v_x_719_, v___y_720_, v___y_721_, v___y_722_, v___y_723_);
v_res_725_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_725_, 0, _res.v0);
}
lean_dec(v___y_723_);
lean_dec_ref(v___y_722_);
lean_dec(v___y_721_);
lean_dec_ref(v___y_720_);
lean_dec_ref(v_x_719_);
lean_dec_ref(v_a_718_);
return v_res_725_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__5(lean_object* v_e_726_){
_start:
{
if (lean_ptr_tag(v_e_726_) == 0)
{
uint8_t v___x_727_; 
v___x_727_ = 2;
return v___x_727_;
}
else
{
uint8_t v___x_728_; 
v___x_728_ = 0;
return v___x_728_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__5___boxed(lean_object* v_e_729_){
_start:
{
uint8_t v_res_730_; lean_object* v_r_731_; 
v_res_730_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__5(v_e_729_);
lean_dec_ref(v_e_729_);
v_r_731_ = lean_box(v_res_730_);
return v_r_731_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(lean_object* v_cls_732_, uint8_t v_collapsed_733_, lean_object* v_tag_734_, lean_object* v_opts_735_, uint8_t v_clsEnabled_736_, lean_object* v_oldTraces_737_, lean_object* v_msg_738_, lean_object* v_resStartStop_739_, lean_object* v___y_740_, lean_object* v___y_741_, lean_object* v___y_742_, lean_object* v___y_743_){
_start:
{
lean_object* v_fst_745_; lean_object* v_snd_746_; lean_object* v___y_748_; lean_object* v___y_749_; lean_object* v_data_750_; lean_object* v_fst_756_; lean_object* v_snd_757_; lean_object* v___x_758_; uint8_t v___x_759_; lean_object* v___y_761_; lean_object* v_a_762_; uint8_t v___y_777_; double v___y_810_; 
v_fst_745_ = lean_ctor_get(v_resStartStop_739_, 0);
lean_inc(v_fst_745_);
v_snd_746_ = lean_ctor_get(v_resStartStop_739_, 1);
lean_inc(v_snd_746_);
lean_dec_ref(v_resStartStop_739_);
v_fst_756_ = lean_ctor_get(v_snd_746_, 0);
lean_inc(v_fst_756_);
v_snd_757_ = lean_ctor_get(v_snd_746_, 1);
lean_inc(v_snd_757_);
lean_dec(v_snd_746_);
v___x_758_ = l_Lean_trace_profiler;
v___x_759_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_opts_735_, v___x_758_);
if (v___x_759_ == 0)
{
v___y_777_ = v___x_759_;
goto v___jp_776_;
}
else
{
lean_object* v___x_815_; uint8_t v___x_816_; 
v___x_815_ = l_Lean_trace_profiler_useHeartbeats;
v___x_816_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_opts_735_, v___x_815_);
if (v___x_816_ == 0)
{
lean_object* v___x_817_; lean_object* v___x_818_; double v___x_819_; double v___x_820_; double v___x_821_; 
v___x_817_ = l_Lean_trace_profiler_threshold;
v___x_818_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__6(v_opts_735_, v___x_817_);
v___x_819_ = lean_float_of_nat(v___x_818_);
lean_dec(v___x_818_);
v___x_820_ = lean_float_of_bits(4652007308841189376ULL);
v___x_821_ = lean_float_div(v___x_819_, v___x_820_);
v___y_810_ = v___x_821_;
goto v___jp_809_;
}
else
{
lean_object* v___x_822_; lean_object* v___x_823_; double v___x_824_; 
v___x_822_ = l_Lean_trace_profiler_threshold;
v___x_823_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__6(v_opts_735_, v___x_822_);
v___x_824_ = lean_float_of_nat(v___x_823_);
lean_dec(v___x_823_);
v___y_810_ = v___x_824_;
goto v___jp_809_;
}
}
v___jp_747_:
{
lean_object* v___y_751_; uint8_t v___y_752_; 
lean_inc(v___y_749_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__3(v_oldTraces_737_, v_data_750_, v___y_749_, v___y_748_, v___y_740_, v___y_741_, v___y_742_, v___y_743_);
v___y_751_ = _res.v0;
v___y_752_ = _res.v1;
}
if (v___y_752_ == 0)
{
lean_object* v___y_753_; uint8_t v___y_754_; 
lean_dec(v___y_751_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4___redArg(v_fst_745_);
v___y_753_ = _res.v0;
v___y_754_ = _res.v1;
}
lean_dec(v_fst_745_);
struct lean_results_1 _res = {v___y_753_, v___y_754_};
return _res;
}
else
{
uint8_t v_tag_755_; 
lean_dec(v_fst_745_);
v_tag_755_ = 1;
struct lean_results_1 _res = {v___y_751_, v_tag_755_};
return _res;
}
}
v___jp_760_:
{
uint8_t v_result_763_; lean_object* v___x_764_; lean_object* v___x_765_; double v___x_766_; lean_object* v_data_767_; 
v_result_763_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__5(v_fst_745_);
v___x_764_ = lean_box(v_result_763_);
v___x_765_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_765_, 0, v___x_764_);
v___x_766_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_734_);
lean_inc_ref(v___x_765_);
lean_inc(v_cls_732_);
v_data_767_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_767_, 0, v_cls_732_);
lean_ctor_set(v_data_767_, 1, v___x_765_);
lean_ctor_set(v_data_767_, 2, v_tag_734_);
lean_ctor_set_float(v_data_767_, sizeof(void*)*3, v___x_766_);
lean_ctor_set_float(v_data_767_, sizeof(void*)*3 + 8, v___x_766_);
lean_ctor_set_uint8(v_data_767_, sizeof(void*)*3 + 16, v_collapsed_733_);
if (v___x_759_ == 0)
{
lean_dec_ref_known(v___x_765_, 1);
lean_dec(v_snd_757_);
lean_dec(v_fst_756_);
lean_dec_ref(v_tag_734_);
lean_dec(v_cls_732_);
v___y_748_ = v_a_762_;
v___y_749_ = v___y_761_;
v_data_750_ = v_data_767_;
goto v___jp_747_;
}
else
{
lean_object* v_data_768_; double v___x_769_; double v___x_770_; 
lean_dec_ref_known(v_data_767_, 3);
v_data_768_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_768_, 0, v_cls_732_);
lean_ctor_set(v_data_768_, 1, v___x_765_);
lean_ctor_set(v_data_768_, 2, v_tag_734_);
v___x_769_ = lean_unbox_float(v_fst_756_);
lean_dec(v_fst_756_);
lean_ctor_set_float(v_data_768_, sizeof(void*)*3, v___x_769_);
v___x_770_ = lean_unbox_float(v_snd_757_);
lean_dec(v_snd_757_);
lean_ctor_set_float(v_data_768_, sizeof(void*)*3 + 8, v___x_770_);
lean_ctor_set_uint8(v_data_768_, sizeof(void*)*3 + 16, v_collapsed_733_);
v___y_748_ = v_a_762_;
v___y_749_ = v___y_761_;
v_data_750_ = v_data_768_;
goto v___jp_747_;
}
}
v___jp_771_:
{
lean_object* v_ref_772_; lean_object* v___x_773_; 
v_ref_772_ = lean_ctor_get(v___y_742_, 2);
lean_inc(v___y_743_);
lean_inc_ref(v___y_742_);
lean_inc(v___y_741_);
lean_inc_ref(v___y_740_);
lean_inc(v_fst_745_);
v___x_773_ = lean_apply_6(v_msg_738_, v_fst_745_, v___y_740_, v___y_741_, v___y_742_, v___y_743_, lean_box(0));
if (lean_ptr_tag(v___x_773_) == 0)
{
lean_object* v_a_774_; 
v_a_774_ = lean_ctor_get(v___x_773_, 0);
lean_inc(v_a_774_);
lean_dec_ref_known(v___x_773_, 1);
v___y_761_ = v_ref_772_;
v_a_762_ = v_a_774_;
goto v___jp_760_;
}
else
{
lean_object* v___x_775_; 
lean_dec_ref_known(v___x_773_, 1);
v___x_775_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7___closed__1);
v___y_761_ = v_ref_772_;
v_a_762_ = v___x_775_;
goto v___jp_760_;
}
}
v___jp_776_:
{
if (v_clsEnabled_736_ == 0)
{
if (v___y_777_ == 0)
{
lean_object* v___x_778_; lean_object* v_traceState_779_; lean_object* v_env_780_; lean_object* v_nextMacroScope_781_; lean_object* v_ngen_782_; lean_object* v_auxDeclNGen_783_; lean_object* v_cache_784_; lean_object* v_recordedDeps_785_; lean_object* v_messages_786_; lean_object* v_infoState_787_; lean_object* v_snapshotTasks_788_; lean_object* v___x_790_; uint8_t v_isShared_791_; uint8_t v_isSharedCheck_808_; 
lean_dec(v_snd_757_);
lean_dec(v_fst_756_);
lean_dec_ref(v_msg_738_);
lean_dec_ref(v_tag_734_);
lean_dec(v_cls_732_);
v___x_778_ = lean_st_ref_take(v___y_743_);
v_traceState_779_ = lean_ctor_get(v___x_778_, 4);
v_env_780_ = lean_ctor_get(v___x_778_, 0);
v_nextMacroScope_781_ = lean_ctor_get(v___x_778_, 1);
v_ngen_782_ = lean_ctor_get(v___x_778_, 2);
v_auxDeclNGen_783_ = lean_ctor_get(v___x_778_, 3);
v_cache_784_ = lean_ctor_get(v___x_778_, 5);
v_recordedDeps_785_ = lean_ctor_get(v___x_778_, 6);
v_messages_786_ = lean_ctor_get(v___x_778_, 7);
v_infoState_787_ = lean_ctor_get(v___x_778_, 8);
v_snapshotTasks_788_ = lean_ctor_get(v___x_778_, 9);
v_isSharedCheck_808_ = !lean_is_exclusive(v___x_778_);
if (v_isSharedCheck_808_ == 0)
{
v___x_790_ = v___x_778_;
v_isShared_791_ = v_isSharedCheck_808_;
goto v_resetjp_789_;
}
else
{
lean_inc(v_snapshotTasks_788_);
lean_inc(v_infoState_787_);
lean_inc(v_messages_786_);
lean_inc(v_recordedDeps_785_);
lean_inc(v_cache_784_);
lean_inc(v_traceState_779_);
lean_inc(v_auxDeclNGen_783_);
lean_inc(v_ngen_782_);
lean_inc(v_nextMacroScope_781_);
lean_inc(v_env_780_);
lean_dec(v___x_778_);
v___x_790_ = lean_box(0);
v_isShared_791_ = v_isSharedCheck_808_;
goto v_resetjp_789_;
}
v_resetjp_789_:
{
uint64_t v_tid_792_; lean_object* v_traces_793_; lean_object* v___x_795_; uint8_t v_isShared_796_; uint8_t v_isSharedCheck_807_; 
v_tid_792_ = lean_ctor_get_uint64(v_traceState_779_, sizeof(void*)*1);
v_traces_793_ = lean_ctor_get(v_traceState_779_, 0);
v_isSharedCheck_807_ = !lean_is_exclusive(v_traceState_779_);
if (v_isSharedCheck_807_ == 0)
{
v___x_795_ = v_traceState_779_;
v_isShared_796_ = v_isSharedCheck_807_;
goto v_resetjp_794_;
}
else
{
lean_inc(v_traces_793_);
lean_dec(v_traceState_779_);
v___x_795_ = lean_box(0);
v_isShared_796_ = v_isSharedCheck_807_;
goto v_resetjp_794_;
}
v_resetjp_794_:
{
lean_object* v___x_797_; lean_object* v___x_799_; 
v___x_797_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_737_, v_traces_793_);
lean_dec_ref(v_traces_793_);
if (v_isShared_796_ == 0)
{
lean_ctor_set(v___x_795_, 0, v___x_797_);
v___x_799_ = v___x_795_;
goto v_reusejp_798_;
}
else
{
lean_object* v_reuseFailAlloc_806_; 
v_reuseFailAlloc_806_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_806_, 0, v___x_797_);
lean_ctor_set_uint64(v_reuseFailAlloc_806_, sizeof(void*)*1, v_tid_792_);
v___x_799_ = v_reuseFailAlloc_806_;
goto v_reusejp_798_;
}
v_reusejp_798_:
{
lean_object* v___x_801_; 
if (v_isShared_791_ == 0)
{
lean_ctor_set(v___x_790_, 4, v___x_799_);
v___x_801_ = v___x_790_;
goto v_reusejp_800_;
}
else
{
lean_object* v_reuseFailAlloc_805_; 
v_reuseFailAlloc_805_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_805_, 0, v_env_780_);
lean_ctor_set(v_reuseFailAlloc_805_, 1, v_nextMacroScope_781_);
lean_ctor_set(v_reuseFailAlloc_805_, 2, v_ngen_782_);
lean_ctor_set(v_reuseFailAlloc_805_, 3, v_auxDeclNGen_783_);
lean_ctor_set(v_reuseFailAlloc_805_, 4, v___x_799_);
lean_ctor_set(v_reuseFailAlloc_805_, 5, v_cache_784_);
lean_ctor_set(v_reuseFailAlloc_805_, 6, v_recordedDeps_785_);
lean_ctor_set(v_reuseFailAlloc_805_, 7, v_messages_786_);
lean_ctor_set(v_reuseFailAlloc_805_, 8, v_infoState_787_);
lean_ctor_set(v_reuseFailAlloc_805_, 9, v_snapshotTasks_788_);
v___x_801_ = v_reuseFailAlloc_805_;
goto v_reusejp_800_;
}
v_reusejp_800_:
{
lean_object* v___x_802_; lean_object* v___y_803_; uint8_t v___y_804_; 
v___x_802_ = lean_st_ref_put(v___y_743_, v___x_801_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4___redArg(v_fst_745_);
v___y_803_ = _res.v0;
v___y_804_ = _res.v1;
}
lean_dec(v_fst_745_);
struct lean_results_1 _res = {v___y_803_, v___y_804_};
return _res;
}
}
}
}
}
else
{
goto v___jp_771_;
}
}
else
{
goto v___jp_771_;
}
}
v___jp_809_:
{
double v___x_811_; double v___x_812_; double v___x_813_; uint8_t v___x_814_; 
v___x_811_ = lean_unbox_float(v_snd_757_);
v___x_812_ = lean_unbox_float(v_fst_756_);
v___x_813_ = lean_float_sub(v___x_811_, v___x_812_);
v___x_814_ = lean_float_decLt(v___y_810_, v___x_813_);
v___y_777_ = v___x_814_;
goto v___jp_776_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3___boxed(lean_object* v_cls_825_, lean_object* v_collapsed_826_, lean_object* v_tag_827_, lean_object* v_opts_828_, lean_object* v_clsEnabled_829_, lean_object* v_oldTraces_830_, lean_object* v_msg_831_, lean_object* v_resStartStop_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_){
_start:
{
uint8_t v_collapsed_boxed_838_; uint8_t v_clsEnabled_boxed_839_; lean_object* v_res_840_; 
v_collapsed_boxed_838_ = lean_unbox(v_collapsed_826_);
v_clsEnabled_boxed_839_ = lean_unbox(v_clsEnabled_829_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_cls_825_, v_collapsed_boxed_838_, v_tag_827_, v_opts_828_, v_clsEnabled_boxed_839_, v_oldTraces_830_, v_msg_831_, v_resStartStop_832_, v___y_833_, v___y_834_, v___y_835_, v___y_836_);
v_res_840_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_840_, 0, _res.v0);
}
lean_dec(v___y_836_);
lean_dec_ref(v___y_835_);
lean_dec(v___y_834_);
lean_dec_ref(v___y_833_);
lean_dec_ref(v_opts_828_);
return v_res_840_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___closed__1(void){
_start:
{
lean_object* v___x_842_; lean_object* v___x_843_; 
v___x_842_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___closed__0));
v___x_843_ = l_Lean_stringToMessageData(v___x_842_);
return v___x_843_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7(lean_object* v_head_844_, lean_object* v_x_845_, lean_object* v___y_846_, lean_object* v___y_847_, lean_object* v___y_848_, lean_object* v___y_849_){
_start:
{
lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; uint8_t v_tag_854_; 
v___x_851_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___closed__1, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___closed__1_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___closed__1);
v___x_852_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_852_, 0, v_head_844_);
v___x_853_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_853_, 0, v___x_851_);
lean_ctor_set(v___x_853_, 1, v___x_852_);
v_tag_854_ = 0;
struct lean_results_1 _res = {v___x_853_, v_tag_854_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___boxed(lean_object* v_head_855_, lean_object* v_x_856_, lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_){
_start:
{
lean_object* v_res_862_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7(v_head_855_, v_x_856_, v___y_857_, v___y_858_, v___y_859_, v___y_860_);
v_res_862_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_862_, 0, _res.v0);
}
lean_dec(v___y_860_);
lean_dec_ref(v___y_859_);
lean_dec(v___y_858_);
lean_dec_ref(v___y_857_);
lean_dec_ref(v_x_856_);
return v_res_862_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__1(void){
_start:
{
lean_object* v___x_864_; lean_object* v___x_865_; 
v___x_864_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__0));
v___x_865_ = l_Lean_stringToMessageData(v___x_864_);
return v___x_865_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__8___boxed(lean_object* v_tail_874_, lean_object* v_cfg_875_, lean_object* v_trace_876_, lean_object* v_next_877_, lean_object* v_goals_878_, lean_object* v_n_879_, lean_object* v_acc_880_, lean_object* v_r_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_, lean_object* v___y_886_){
_start:
{
lean_object* v_res_887_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__8(v_tail_874_, v_cfg_875_, v_trace_876_, v_next_877_, v_goals_878_, v_n_879_, v_acc_880_, v_r_881_, v___y_882_, v___y_883_, v___y_884_, v___y_885_);
v_res_887_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_887_, 0, _res.v0);
}
lean_dec(v___y_885_);
lean_dec_ref(v___y_884_);
lean_dec(v___y_883_);
lean_dec_ref(v___y_882_);
return v_res_887_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(lean_object* v_cfg_888_, lean_object* v_trace_889_, lean_object* v_next_890_, lean_object* v_goals_891_, lean_object* v_n_892_, lean_object* v_curr_893_, lean_object* v_acc_894_, lean_object* v_a_895_, lean_object* v_a_896_, lean_object* v_a_897_, lean_object* v_a_898_){
_start:
{
lean_object* v___y_901_; uint8_t v___y_902_; lean_object* v___y_903_; lean_object* v___y_904_; lean_object* v___y_905_; uint8_t v___y_906_; lean_object* v___y_907_; lean_object* v_a_908_; lean_object* v___y_919_; uint8_t v___y_920_; lean_object* v___y_921_; lean_object* v___y_922_; lean_object* v___y_923_; uint8_t v___y_924_; lean_object* v___y_925_; lean_object* v_a_926_; uint8_t v___y_940_; lean_object* v___y_941_; lean_object* v___y_942_; lean_object* v___y_943_; uint8_t v___y_944_; lean_object* v___y_945_; lean_object* v___y_946_; uint8_t v___y_962_; uint8_t v___y_963_; lean_object* v___y_964_; lean_object* v___y_965_; lean_object* v___y_966_; lean_object* v___y_967_; lean_object* v___y_968_; lean_object* v_a_969_; uint8_t v___y_980_; lean_object* v___y_981_; uint8_t v___y_982_; lean_object* v___y_983_; lean_object* v___y_984_; lean_object* v___y_985_; lean_object* v___y_986_; lean_object* v_a_987_; uint8_t v___y_990_; lean_object* v___y_991_; uint8_t v___y_992_; lean_object* v___y_993_; lean_object* v___y_994_; lean_object* v___y_995_; lean_object* v___y_996_; lean_object* v_a_997_; uint8_t v___y_1000_; uint8_t v___y_1001_; lean_object* v___y_1002_; lean_object* v___y_1003_; lean_object* v___y_1004_; lean_object* v___y_1005_; lean_object* v___y_1006_; lean_object* v___y_1007_; uint8_t v___y_1011_; uint8_t v___y_1012_; lean_object* v___y_1013_; lean_object* v___y_1014_; lean_object* v___y_1015_; lean_object* v___y_1016_; lean_object* v___y_1017_; lean_object* v_a_1018_; uint8_t v___y_1032_; uint8_t v___y_1033_; lean_object* v___y_1034_; lean_object* v___y_1035_; lean_object* v___y_1036_; lean_object* v___y_1037_; lean_object* v___y_1038_; lean_object* v_a_1039_; uint8_t v___y_1042_; uint8_t v___y_1043_; lean_object* v___y_1044_; lean_object* v___y_1045_; lean_object* v___y_1046_; lean_object* v___y_1047_; lean_object* v___y_1048_; lean_object* v_a_1049_; uint8_t v___y_1052_; uint8_t v___y_1053_; lean_object* v___y_1054_; lean_object* v___y_1055_; lean_object* v___y_1056_; lean_object* v___y_1057_; lean_object* v___y_1058_; lean_object* v___y_1059_; lean_object* v_zero_1062_; uint8_t v_isZero_1063_; 
v_zero_1062_ = lean_unsigned_to_nat(0u);
v_isZero_1063_ = lean_nat_dec_eq(v_n_892_, v_zero_1062_);
if (v_isZero_1063_ == 1)
{
lean_object* v___x_1064_; 
lean_dec(v_acc_894_);
lean_dec(v_curr_893_);
lean_dec(v_n_892_);
lean_dec(v_goals_891_);
lean_dec_ref(v_next_890_);
lean_dec(v_trace_889_);
lean_dec_ref(v_cfg_888_);
v___x_1064_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__1, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__1_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__1);
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v___x_1064_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
}
else
{
lean_object* v_proc_1067_; lean_object* v_suspend_1068_; lean_object* v_discharge_1069_; lean_object* v___f_1070_; uint8_t v___y_1072_; uint8_t v___y_1073_; lean_object* v___y_1074_; lean_object* v___y_1075_; lean_object* v___y_1076_; lean_object* v___f_1106_; uint8_t v___y_1108_; lean_object* v___y_1109_; lean_object* v___y_1110_; lean_object* v___y_1111_; lean_object* v___y_1112_; uint8_t v___y_1113_; lean_object* v_a_1114_; uint8_t v___y_1128_; lean_object* v___y_1129_; lean_object* v___y_1130_; lean_object* v___y_1131_; uint8_t v___y_1132_; lean_object* v___y_1133_; lean_object* v_a_1134_; uint8_t v___y_1145_; lean_object* v___y_1146_; uint8_t v___y_1147_; lean_object* v___y_1148_; lean_object* v___y_1149_; lean_object* v___y_1150_; lean_object* v___y_1151_; lean_object* v___y_1152_; uint8_t v___y_1153_; lean_object* v___y_1154_; lean_object* v_a_1155_; uint8_t v___y_1165_; lean_object* v___y_1166_; uint8_t v___y_1167_; lean_object* v___y_1168_; lean_object* v___y_1169_; lean_object* v___y_1170_; lean_object* v___y_1171_; uint8_t v___y_1172_; lean_object* v___y_1173_; lean_object* v___y_1174_; lean_object* v_a_1175_; lean_object* v___f_1187_; uint8_t v___y_1189_; uint8_t v___y_1190_; lean_object* v___y_1191_; lean_object* v___y_1192_; lean_object* v___y_1193_; uint8_t v___y_1194_; lean_object* v___y_1195_; lean_object* v___y_1196_; lean_object* v___y_1197_; lean_object* v___y_1198_; lean_object* v_a_1199_; uint8_t v___y_1212_; uint8_t v___y_1213_; lean_object* v___y_1214_; lean_object* v___y_1215_; lean_object* v___y_1216_; uint8_t v___y_1217_; lean_object* v___y_1218_; lean_object* v___y_1219_; lean_object* v___y_1220_; lean_object* v___y_1221_; lean_object* v___y_1222_; lean_object* v___f_1230_; uint8_t v___y_1232_; uint8_t v___y_1233_; uint8_t v___y_1234_; lean_object* v___y_1235_; lean_object* v___y_1236_; lean_object* v___y_1237_; lean_object* v___y_1238_; lean_object* v___y_1239_; lean_object* v___y_1240_; lean_object* v___y_1241_; lean_object* v_a_1242_; uint8_t v___y_1255_; lean_object* v___y_1256_; uint8_t v___y_1257_; uint8_t v___y_1258_; lean_object* v___y_1259_; lean_object* v___y_1260_; lean_object* v___y_1261_; lean_object* v___y_1262_; lean_object* v___y_1263_; lean_object* v___y_1264_; lean_object* v___y_1265_; uint8_t v___y_1274_; lean_object* v___y_1275_; uint8_t v___y_1276_; lean_object* v___y_1277_; lean_object* v___y_1278_; uint8_t v___y_1279_; lean_object* v___y_1280_; lean_object* v___y_1281_; lean_object* v___y_1282_; lean_object* v___y_1283_; lean_object* v_a_1284_; lean_object* v___y_1294_; uint8_t v___y_1295_; lean_object* v___y_1296_; uint8_t v___y_1297_; lean_object* v___y_1298_; lean_object* v___y_1299_; lean_object* v___y_1300_; uint8_t v___y_1301_; lean_object* v___y_1302_; lean_object* v___y_1303_; lean_object* v___y_1304_; uint8_t v___y_1313_; lean_object* v___y_1314_; uint8_t v___y_1315_; lean_object* v___y_1316_; lean_object* v___y_1317_; lean_object* v___y_1318_; lean_object* v___y_1319_; lean_object* v___y_1320_; lean_object* v___y_1321_; uint8_t v___y_1322_; lean_object* v_a_1323_; uint8_t v___y_1333_; lean_object* v___y_1334_; uint8_t v___y_1335_; lean_object* v___y_1336_; lean_object* v___y_1337_; lean_object* v___y_1338_; lean_object* v___y_1339_; lean_object* v___y_1340_; lean_object* v___y_1341_; uint8_t v___y_1342_; lean_object* v___y_1343_; uint8_t v___y_1352_; uint8_t v___y_1353_; lean_object* v___y_1354_; lean_object* v___y_1355_; lean_object* v___y_1356_; lean_object* v___y_1357_; lean_object* v_a_1358_; uint8_t v___y_1369_; uint8_t v___y_1370_; lean_object* v___y_1371_; lean_object* v___y_1372_; lean_object* v___y_1373_; lean_object* v___y_1374_; lean_object* v_a_1375_; uint8_t v___y_1389_; lean_object* v___y_1390_; lean_object* v___y_1391_; lean_object* v___y_1392_; lean_object* v___y_1393_; uint8_t v___y_1394_; lean_object* v_a_1395_; uint8_t v___y_1409_; lean_object* v___y_1410_; lean_object* v___y_1411_; lean_object* v___y_1412_; uint8_t v___y_1413_; lean_object* v___y_1414_; lean_object* v_a_1415_; lean_object* v_one_1425_; lean_object* v_n_1426_; uint8_t v___y_1428_; uint8_t v___y_1429_; lean_object* v___y_1430_; lean_object* v___y_1431_; lean_object* v___y_1432_; lean_object* v___y_1433_; lean_object* v___y_1434_; uint8_t v___y_1435_; lean_object* v___y_1436_; uint8_t v___y_1445_; uint8_t v___y_1446_; lean_object* v___y_1447_; lean_object* v___y_1448_; lean_object* v___y_1449_; lean_object* v___y_1450_; lean_object* v___y_1451_; uint8_t v___y_1452_; lean_object* v___y_1453_; uint8_t v___y_1462_; uint8_t v___y_1463_; lean_object* v___y_1464_; lean_object* v___y_1465_; lean_object* v___y_1466_; lean_object* v___y_1467_; lean_object* v___y_1468_; lean_object* v___y_1469_; lean_object* v___y_1470_; lean_object* v___y_1471_; lean_object* v___y_1472_; lean_object* v___y_1473_; lean_object* v_a_1553_; lean_object* v___y_1745_; lean_object* v___x_1749_; 
v_proc_1067_ = lean_ctor_get(v_cfg_888_, 1);
v_suspend_1068_ = lean_ctor_get(v_cfg_888_, 2);
v_discharge_1069_ = lean_ctor_get(v_cfg_888_, 3);
v___f_1070_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__2));
v___f_1106_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__3));
v___f_1187_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__4));
v___f_1230_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__5));
v_one_1425_ = lean_unsigned_to_nat(1u);
v_n_1426_ = lean_nat_sub(v_n_892_, v_one_1425_);
lean_dec(v_n_892_);
lean_inc_ref(v_proc_1067_);
lean_inc(v_a_898_);
lean_inc_ref(v_a_897_);
lean_inc(v_a_896_);
lean_inc_ref(v_a_895_);
lean_inc(v_curr_893_);
lean_inc(v_goals_891_);
v___x_1749_ = lean_apply_7(v_proc_1067_, v_goals_891_, v_curr_893_, v_a_895_, v_a_896_, v_a_897_, v_a_898_, lean_box(0));
if (lean_ptr_tag(v___x_1749_) == 0)
{
lean_object* v_a_1750_; 
v_a_1750_ = lean_ctor_get(v___x_1749_, 0);
lean_inc(v_a_1750_);
lean_dec_ref_known(v___x_1749_, 1);
v_a_1553_ = v_a_1750_;
goto v___jp_1552_;
}
else
{
lean_object* v_a_1751_; lean_object* v___x_1753_; uint8_t v_isShared_1754_; uint8_t v_isSharedCheck_1804_; 
v_a_1751_ = lean_ctor_get(v___x_1749_, 0);
v_isSharedCheck_1804_ = !lean_is_exclusive(v___x_1749_);
if (v_isSharedCheck_1804_ == 0)
{
v___x_1753_ = v___x_1749_;
v_isShared_1754_ = v_isSharedCheck_1804_;
goto v_resetjp_1752_;
}
else
{
lean_inc(v_a_1751_);
lean_dec(v___x_1749_);
v___x_1753_ = lean_box(0);
v_isShared_1754_ = v_isSharedCheck_1804_;
goto v_resetjp_1752_;
}
v_resetjp_1752_:
{
uint8_t v___x_1755_; 
v___x_1755_ = l_Lean_Exception_isInterrupt(v_a_1751_);
if (v___x_1755_ == 0)
{
uint8_t v___x_1756_; 
lean_inc(v_a_1751_);
v___x_1756_ = l_Lean_Exception_isRuntime(v_a_1751_);
if (v___x_1756_ == 0)
{
lean_object* v_toCold_1757_; lean_object* v_options_1758_; uint8_t v_hasTrace_1759_; 
v_toCold_1757_ = lean_ctor_get(v_a_897_, 0);
v_options_1758_ = lean_ctor_get(v_toCold_1757_, 2);
v_hasTrace_1759_ = lean_ctor_get_uint8(v_options_1758_, sizeof(void*)*1);
if (v_hasTrace_1759_ == 0)
{
uint8_t v_tag_1760_; 
lean_del_object(v___x_1753_);
lean_dec(v_n_1426_);
lean_dec(v_acc_894_);
lean_dec(v_curr_893_);
lean_dec(v_goals_891_);
lean_dec_ref(v_next_890_);
lean_dec(v_trace_889_);
lean_dec_ref(v_cfg_888_);
v_tag_1760_ = 1;
struct lean_results_1 _res = {v_a_1751_, v_tag_1760_};
return _res;
}
else
{
lean_object* v_inheritedTraceOptions_1761_; lean_object* v___f_1762_; lean_object* v___x_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; uint8_t v___x_1766_; 
v_inheritedTraceOptions_1761_ = lean_ctor_get(v_toCold_1757_, 11);
lean_inc(v_a_1751_);
v___f_1762_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__5___boxed), 7, 1);
lean_closure_set(v___f_1762_, 0, v_a_1751_);
v___x_1763_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__8));
v___x_1764_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_889_);
v___x_1765_ = l_Lean_Name_append(v___x_1764_, v_trace_889_);
v___x_1766_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1761_, v_options_1758_, v___x_1765_);
lean_dec(v___x_1765_);
if (v___x_1766_ == 0)
{
lean_object* v___x_1799_; uint8_t v___x_1800_; 
v___x_1799_ = l_Lean_trace_profiler;
v___x_1800_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_1758_, v___x_1799_);
if (v___x_1800_ == 0)
{
uint8_t v_tag_1801_; 
lean_dec_ref(v___f_1762_);
lean_del_object(v___x_1753_);
lean_dec(v_n_1426_);
lean_dec(v_acc_894_);
lean_dec(v_curr_893_);
lean_dec(v_goals_891_);
lean_dec_ref(v_next_890_);
lean_dec(v_trace_889_);
lean_dec_ref(v_cfg_888_);
v_tag_1801_ = 1;
struct lean_results_1 _res = {v_a_1751_, v_tag_1801_};
return _res;
}
else
{
goto v___jp_1767_;
}
}
else
{
goto v___jp_1767_;
}
v___jp_1767_:
{
lean_object* v___y_1768_; uint8_t v___y_1769_; lean_object* v___x_1770_; uint8_t v___x_1771_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_898_);
v___y_1768_ = _res.v0;
v___y_1769_ = _res.v1;
}
v___x_1770_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1771_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_1758_, v___x_1770_);
if (v___x_1771_ == 0)
{
lean_object* v___x_1772_; lean_object* v___x_1774_; 
v___x_1772_ = lean_io_mono_nanos_now();
if (v_isShared_1754_ == 0)
{
lean_ctor_set_tag(v___x_1753_, 0);
v___x_1774_ = v___x_1753_;
goto v_reusejp_1773_;
}
else
{
lean_object* v_reuseFailAlloc_1786_; 
v_reuseFailAlloc_1786_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1786_, 0, v_a_1751_);
v___x_1774_ = v_reuseFailAlloc_1786_;
goto v_reusejp_1773_;
}
v_reusejp_1773_:
{
lean_object* v___x_1775_; double v___x_1776_; double v___x_1777_; double v___x_1778_; double v___x_1779_; double v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; lean_object* v___x_1785_; 
v___x_1775_ = lean_io_mono_nanos_now();
v___x_1776_ = lean_float_of_nat(v___x_1772_);
lean_dec(v___x_1772_);
v___x_1777_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1778_ = lean_float_div(v___x_1776_, v___x_1777_);
v___x_1779_ = lean_float_of_nat(v___x_1775_);
lean_dec(v___x_1775_);
v___x_1780_ = lean_float_div(v___x_1779_, v___x_1777_);
v___x_1781_ = lean_box_float(v___x_1778_);
v___x_1782_ = lean_box_float(v___x_1780_);
v___x_1783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1783_, 0, v___x_1781_);
lean_ctor_set(v___x_1783_, 1, v___x_1782_);
v___x_1784_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1784_, 0, v___x_1774_);
lean_ctor_set(v___x_1784_, 1, v___x_1783_);
lean_inc(v_trace_889_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7(v_trace_889_, v_hasTrace_1759_, v___x_1763_, v_options_1758_, v___x_1766_, v___y_1768_, v___f_1762_, v___x_1784_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___x_1785_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1785_, 0, _res.v0);
}
v___y_1745_ = v___x_1785_;
goto v___jp_1744_;
}
}
else
{
lean_object* v___x_1787_; lean_object* v___x_1789_; 
v___x_1787_ = lean_io_get_num_heartbeats();
if (v_isShared_1754_ == 0)
{
lean_ctor_set_tag(v___x_1753_, 0);
v___x_1789_ = v___x_1753_;
goto v_reusejp_1788_;
}
else
{
lean_object* v_reuseFailAlloc_1798_; 
v_reuseFailAlloc_1798_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1798_, 0, v_a_1751_);
v___x_1789_ = v_reuseFailAlloc_1798_;
goto v_reusejp_1788_;
}
v_reusejp_1788_:
{
lean_object* v___x_1790_; double v___x_1791_; double v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; 
v___x_1790_ = lean_io_get_num_heartbeats();
v___x_1791_ = lean_float_of_nat(v___x_1787_);
lean_dec(v___x_1787_);
v___x_1792_ = lean_float_of_nat(v___x_1790_);
lean_dec(v___x_1790_);
v___x_1793_ = lean_box_float(v___x_1791_);
v___x_1794_ = lean_box_float(v___x_1792_);
v___x_1795_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1795_, 0, v___x_1793_);
lean_ctor_set(v___x_1795_, 1, v___x_1794_);
v___x_1796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1796_, 0, v___x_1789_);
lean_ctor_set(v___x_1796_, 1, v___x_1795_);
lean_inc(v_trace_889_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__7(v_trace_889_, v_hasTrace_1759_, v___x_1763_, v_options_1758_, v___x_1766_, v___y_1768_, v___f_1762_, v___x_1796_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___x_1797_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1797_, 0, _res.v0);
}
v___y_1745_ = v___x_1797_;
goto v___jp_1744_;
}
}
}
}
}
else
{
uint8_t v_tag_1802_; 
lean_del_object(v___x_1753_);
lean_dec(v_n_1426_);
lean_dec(v_acc_894_);
lean_dec(v_curr_893_);
lean_dec(v_goals_891_);
lean_dec_ref(v_next_890_);
lean_dec(v_trace_889_);
lean_dec_ref(v_cfg_888_);
v_tag_1802_ = 1;
struct lean_results_1 _res = {v_a_1751_, v_tag_1802_};
return _res;
}
}
else
{
uint8_t v_tag_1803_; 
lean_del_object(v___x_1753_);
lean_dec(v_n_1426_);
lean_dec(v_acc_894_);
lean_dec(v_curr_893_);
lean_dec(v_goals_891_);
lean_dec_ref(v_next_890_);
lean_dec(v_trace_889_);
lean_dec_ref(v_cfg_888_);
v_tag_1803_ = 1;
struct lean_results_1 _res = {v_a_1751_, v_tag_1803_};
return _res;
}
}
}
v___jp_1071_:
{
lean_object* v___y_1077_; uint8_t v___y_1078_; lean_object* v___x_1079_; uint8_t v___x_1080_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_898_);
v___y_1077_ = _res.v0;
v___y_1078_ = _res.v1;
}
v___x_1079_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1080_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v___y_1076_, v___x_1079_);
if (v___x_1080_ == 0)
{
lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; double v___x_1084_; double v___x_1085_; double v___x_1086_; double v___x_1087_; double v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; 
v___x_1081_ = lean_io_mono_nanos_now();
v___x_1082_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1082_, 0, v___y_1075_);
v___x_1083_ = lean_io_mono_nanos_now();
v___x_1084_ = lean_float_of_nat(v___x_1081_);
lean_dec(v___x_1081_);
v___x_1085_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1086_ = lean_float_div(v___x_1084_, v___x_1085_);
v___x_1087_ = lean_float_of_nat(v___x_1083_);
lean_dec(v___x_1083_);
v___x_1088_ = lean_float_div(v___x_1087_, v___x_1085_);
v___x_1089_ = lean_box_float(v___x_1086_);
v___x_1090_ = lean_box_float(v___x_1088_);
v___x_1091_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1091_, 0, v___x_1089_);
lean_ctor_set(v___x_1091_, 1, v___x_1090_);
v___x_1092_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1092_, 0, v___x_1082_);
lean_ctor_set(v___x_1092_, 1, v___x_1091_);
lean_inc_ref(v___y_1074_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_889_, v___y_1073_, v___y_1074_, v___y_1076_, v___y_1072_, v___y_1077_, v___f_1070_, v___x_1092_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
}
else
{
lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; double v___x_1098_; double v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; 
v___x_1095_ = lean_io_get_num_heartbeats();
v___x_1096_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1096_, 0, v___y_1075_);
v___x_1097_ = lean_io_get_num_heartbeats();
v___x_1098_ = lean_float_of_nat(v___x_1095_);
lean_dec(v___x_1095_);
v___x_1099_ = lean_float_of_nat(v___x_1097_);
lean_dec(v___x_1097_);
v___x_1100_ = lean_box_float(v___x_1098_);
v___x_1101_ = lean_box_float(v___x_1099_);
v___x_1102_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1102_, 0, v___x_1100_);
lean_ctor_set(v___x_1102_, 1, v___x_1101_);
v___x_1103_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1103_, 0, v___x_1096_);
lean_ctor_set(v___x_1103_, 1, v___x_1102_);
lean_inc_ref(v___y_1074_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_889_, v___y_1073_, v___y_1074_, v___y_1076_, v___y_1072_, v___y_1077_, v___f_1070_, v___x_1103_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
}
}
v___jp_1107_:
{
lean_object* v___x_1115_; double v___x_1116_; double v___x_1117_; double v___x_1118_; double v___x_1119_; double v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; 
v___x_1115_ = lean_io_mono_nanos_now();
v___x_1116_ = lean_float_of_nat(v___y_1111_);
lean_dec(v___y_1111_);
v___x_1117_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1118_ = lean_float_div(v___x_1116_, v___x_1117_);
v___x_1119_ = lean_float_of_nat(v___x_1115_);
lean_dec(v___x_1115_);
v___x_1120_ = lean_float_div(v___x_1119_, v___x_1117_);
v___x_1121_ = lean_box_float(v___x_1118_);
v___x_1122_ = lean_box_float(v___x_1120_);
v___x_1123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1123_, 0, v___x_1121_);
lean_ctor_set(v___x_1123_, 1, v___x_1122_);
v___x_1124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1124_, 0, v_a_1114_);
lean_ctor_set(v___x_1124_, 1, v___x_1123_);
lean_inc_ref(v___y_1110_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_889_, v___y_1108_, v___y_1110_, v___y_1109_, v___y_1113_, v___y_1112_, v___f_1106_, v___x_1124_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
}
v___jp_1127_:
{
lean_object* v___x_1135_; double v___x_1136_; double v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; 
v___x_1135_ = lean_io_get_num_heartbeats();
v___x_1136_ = lean_float_of_nat(v___y_1133_);
lean_dec(v___y_1133_);
v___x_1137_ = lean_float_of_nat(v___x_1135_);
lean_dec(v___x_1135_);
v___x_1138_ = lean_box_float(v___x_1136_);
v___x_1139_ = lean_box_float(v___x_1137_);
v___x_1140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1140_, 0, v___x_1138_);
lean_ctor_set(v___x_1140_, 1, v___x_1139_);
v___x_1141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1141_, 0, v_a_1134_);
lean_ctor_set(v___x_1141_, 1, v___x_1140_);
lean_inc_ref(v___y_1130_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_889_, v___y_1128_, v___y_1130_, v___y_1129_, v___y_1132_, v___y_1131_, v___f_1106_, v___x_1141_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
}
v___jp_1144_:
{
lean_object* v___x_1156_; double v___x_1157_; double v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; 
v___x_1156_ = lean_io_get_num_heartbeats();
v___x_1157_ = lean_float_of_nat(v___y_1152_);
lean_dec(v___y_1152_);
v___x_1158_ = lean_float_of_nat(v___x_1156_);
lean_dec(v___x_1156_);
v___x_1159_ = lean_box_float(v___x_1157_);
v___x_1160_ = lean_box_float(v___x_1158_);
v___x_1161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1161_, 0, v___x_1159_);
lean_ctor_set(v___x_1161_, 1, v___x_1160_);
v___x_1162_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1162_, 0, v_a_1155_);
lean_ctor_set(v___x_1162_, 1, v___x_1161_);
lean_inc_ref(v___y_1149_);
lean_inc(v_trace_889_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_889_, v___y_1145_, v___y_1149_, v___y_1148_, v___y_1153_, v___y_1150_, v___f_1106_, v___x_1162_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___x_1163_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1163_, 0, _res.v0);
}
v___y_1000_ = v___y_1145_;
v___y_1001_ = v___y_1147_;
v___y_1002_ = v___y_1146_;
v___y_1003_ = v___y_1148_;
v___y_1004_ = v___y_1149_;
v___y_1005_ = v___y_1151_;
v___y_1006_ = v___y_1154_;
v___y_1007_ = v___x_1163_;
goto v___jp_999_;
}
v___jp_1164_:
{
lean_object* v___x_1176_; double v___x_1177_; double v___x_1178_; double v___x_1179_; double v___x_1180_; double v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; 
v___x_1176_ = lean_io_mono_nanos_now();
v___x_1177_ = lean_float_of_nat(v___y_1173_);
lean_dec(v___y_1173_);
v___x_1178_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1179_ = lean_float_div(v___x_1177_, v___x_1178_);
v___x_1180_ = lean_float_of_nat(v___x_1176_);
lean_dec(v___x_1176_);
v___x_1181_ = lean_float_div(v___x_1180_, v___x_1178_);
v___x_1182_ = lean_box_float(v___x_1179_);
v___x_1183_ = lean_box_float(v___x_1181_);
v___x_1184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1184_, 0, v___x_1182_);
lean_ctor_set(v___x_1184_, 1, v___x_1183_);
v___x_1185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1185_, 0, v_a_1175_);
lean_ctor_set(v___x_1185_, 1, v___x_1184_);
lean_inc_ref(v___y_1169_);
lean_inc(v_trace_889_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_889_, v___y_1165_, v___y_1169_, v___y_1168_, v___y_1172_, v___y_1166_, v___f_1106_, v___x_1185_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___x_1186_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1186_, 0, _res.v0);
}
v___y_1052_ = v___y_1165_;
v___y_1053_ = v___y_1167_;
v___y_1054_ = v___y_1168_;
v___y_1055_ = v___y_1169_;
v___y_1056_ = v___y_1170_;
v___y_1057_ = v___y_1171_;
v___y_1058_ = v___y_1174_;
v___y_1059_ = v___x_1186_;
goto v___jp_1051_;
}
v___jp_1188_:
{
lean_object* v___x_1200_; double v___x_1201_; double v___x_1202_; double v___x_1203_; double v___x_1204_; double v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; 
v___x_1200_ = lean_io_mono_nanos_now();
v___x_1201_ = lean_float_of_nat(v___y_1197_);
lean_dec(v___y_1197_);
v___x_1202_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1203_ = lean_float_div(v___x_1201_, v___x_1202_);
v___x_1204_ = lean_float_of_nat(v___x_1200_);
lean_dec(v___x_1200_);
v___x_1205_ = lean_float_div(v___x_1204_, v___x_1202_);
v___x_1206_ = lean_box_float(v___x_1203_);
v___x_1207_ = lean_box_float(v___x_1205_);
v___x_1208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1208_, 0, v___x_1206_);
lean_ctor_set(v___x_1208_, 1, v___x_1207_);
v___x_1209_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1209_, 0, v_a_1199_);
lean_ctor_set(v___x_1209_, 1, v___x_1208_);
lean_inc_ref(v___y_1192_);
lean_inc(v_trace_889_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_889_, v___y_1189_, v___y_1192_, v___y_1191_, v___y_1194_, v___y_1195_, v___f_1187_, v___x_1209_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___x_1210_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1210_, 0, _res.v0);
}
v___y_1052_ = v___y_1189_;
v___y_1053_ = v___y_1190_;
v___y_1054_ = v___y_1191_;
v___y_1055_ = v___y_1192_;
v___y_1056_ = v___y_1193_;
v___y_1057_ = v___y_1196_;
v___y_1058_ = v___y_1198_;
v___y_1059_ = v___x_1210_;
goto v___jp_1051_;
}
v___jp_1211_:
{
lean_object* v___y_1223_; uint8_t v___y_1224_; lean_object* v___x_1225_; lean_object* v___y_1226_; uint8_t v___y_1227_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_898_);
v___y_1223_ = _res.v0;
v___y_1224_ = _res.v1;
}
v___x_1225_ = lean_io_mono_nanos_now();
lean_inc(v_trace_889_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_888_, v_trace_889_, v_next_890_, v_goals_891_, v___y_1221_, v___y_1220_, v___y_1216_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___y_1226_ = _res.v0;
v___y_1227_ = _res.v1;
}
if (v___y_1227_ == 0)
{
lean_object* v___x_1228_; 
v___x_1228_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1228_, 0, v___y_1226_);
v___y_1189_ = v___y_1212_;
v___y_1190_ = v___y_1213_;
v___y_1191_ = v___y_1215_;
v___y_1192_ = v___y_1214_;
v___y_1193_ = v___y_1218_;
v___y_1194_ = v___y_1217_;
v___y_1195_ = v___y_1223_;
v___y_1196_ = v___y_1219_;
v___y_1197_ = v___x_1225_;
v___y_1198_ = v___y_1222_;
v_a_1199_ = v___x_1228_;
goto v___jp_1188_;
}
else
{
lean_object* v___x_1229_; 
v___x_1229_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1229_, 0, v___y_1226_);
v___y_1189_ = v___y_1212_;
v___y_1190_ = v___y_1213_;
v___y_1191_ = v___y_1215_;
v___y_1192_ = v___y_1214_;
v___y_1193_ = v___y_1218_;
v___y_1194_ = v___y_1217_;
v___y_1195_ = v___y_1223_;
v___y_1196_ = v___y_1219_;
v___y_1197_ = v___x_1225_;
v___y_1198_ = v___y_1222_;
v_a_1199_ = v___x_1229_;
goto v___jp_1188_;
}
}
v___jp_1231_:
{
lean_object* v___x_1243_; double v___x_1244_; double v___x_1245_; double v___x_1246_; double v___x_1247_; double v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; 
v___x_1243_ = lean_io_mono_nanos_now();
v___x_1244_ = lean_float_of_nat(v___y_1238_);
lean_dec(v___y_1238_);
v___x_1245_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1246_ = lean_float_div(v___x_1244_, v___x_1245_);
v___x_1247_ = lean_float_of_nat(v___x_1243_);
lean_dec(v___x_1243_);
v___x_1248_ = lean_float_div(v___x_1247_, v___x_1245_);
v___x_1249_ = lean_box_float(v___x_1246_);
v___x_1250_ = lean_box_float(v___x_1248_);
v___x_1251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1251_, 0, v___x_1249_);
lean_ctor_set(v___x_1251_, 1, v___x_1250_);
v___x_1252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1252_, 0, v_a_1242_);
lean_ctor_set(v___x_1252_, 1, v___x_1251_);
lean_inc_ref(v___y_1237_);
lean_inc(v_trace_889_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_889_, v___y_1232_, v___y_1237_, v___y_1236_, v___y_1234_, v___y_1235_, v___f_1230_, v___x_1252_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___x_1253_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1253_, 0, _res.v0);
}
v___y_1052_ = v___y_1232_;
v___y_1053_ = v___y_1233_;
v___y_1054_ = v___y_1236_;
v___y_1055_ = v___y_1237_;
v___y_1056_ = v___y_1239_;
v___y_1057_ = v___y_1240_;
v___y_1058_ = v___y_1241_;
v___y_1059_ = v___x_1253_;
goto v___jp_1051_;
}
v___jp_1254_:
{
lean_object* v___y_1266_; uint8_t v___y_1267_; lean_object* v___x_1268_; lean_object* v___y_1269_; uint8_t v___y_1270_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_898_);
v___y_1266_ = _res.v0;
v___y_1267_ = _res.v1;
}
v___x_1268_ = lean_io_mono_nanos_now();
lean_inc(v_trace_889_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_888_, v_trace_889_, v_next_890_, v_goals_891_, v___y_1261_, v___y_1264_, v___y_1256_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___y_1269_ = _res.v0;
v___y_1270_ = _res.v1;
}
if (v___y_1270_ == 0)
{
lean_object* v___x_1271_; 
v___x_1271_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1271_, 0, v___y_1269_);
v___y_1232_ = v___y_1255_;
v___y_1233_ = v___y_1258_;
v___y_1234_ = v___y_1257_;
v___y_1235_ = v___y_1266_;
v___y_1236_ = v___y_1260_;
v___y_1237_ = v___y_1259_;
v___y_1238_ = v___x_1268_;
v___y_1239_ = v___y_1262_;
v___y_1240_ = v___y_1263_;
v___y_1241_ = v___y_1265_;
v_a_1242_ = v___x_1271_;
goto v___jp_1231_;
}
else
{
lean_object* v___x_1272_; 
v___x_1272_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1272_, 0, v___y_1269_);
v___y_1232_ = v___y_1255_;
v___y_1233_ = v___y_1258_;
v___y_1234_ = v___y_1257_;
v___y_1235_ = v___y_1266_;
v___y_1236_ = v___y_1260_;
v___y_1237_ = v___y_1259_;
v___y_1238_ = v___x_1268_;
v___y_1239_ = v___y_1262_;
v___y_1240_ = v___y_1263_;
v___y_1241_ = v___y_1265_;
v_a_1242_ = v___x_1272_;
goto v___jp_1231_;
}
}
v___jp_1273_:
{
lean_object* v___x_1285_; double v___x_1286_; double v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; 
v___x_1285_ = lean_io_get_num_heartbeats();
v___x_1286_ = lean_float_of_nat(v___y_1277_);
lean_dec(v___y_1277_);
v___x_1287_ = lean_float_of_nat(v___x_1285_);
lean_dec(v___x_1285_);
v___x_1288_ = lean_box_float(v___x_1286_);
v___x_1289_ = lean_box_float(v___x_1287_);
v___x_1290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1290_, 0, v___x_1288_);
lean_ctor_set(v___x_1290_, 1, v___x_1289_);
v___x_1291_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1291_, 0, v_a_1284_);
lean_ctor_set(v___x_1291_, 1, v___x_1290_);
lean_inc_ref(v___y_1281_);
lean_inc(v_trace_889_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_889_, v___y_1274_, v___y_1281_, v___y_1280_, v___y_1279_, v___y_1278_, v___f_1187_, v___x_1291_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___x_1292_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1292_, 0, _res.v0);
}
v___y_1000_ = v___y_1274_;
v___y_1001_ = v___y_1276_;
v___y_1002_ = v___y_1275_;
v___y_1003_ = v___y_1280_;
v___y_1004_ = v___y_1281_;
v___y_1005_ = v___y_1282_;
v___y_1006_ = v___y_1283_;
v___y_1007_ = v___x_1292_;
goto v___jp_999_;
}
v___jp_1293_:
{
lean_object* v___y_1305_; uint8_t v___y_1306_; lean_object* v___x_1307_; lean_object* v___y_1308_; uint8_t v___y_1309_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_898_);
v___y_1305_ = _res.v0;
v___y_1306_ = _res.v1;
}
v___x_1307_ = lean_io_get_num_heartbeats();
lean_inc(v_trace_889_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_888_, v_trace_889_, v_next_890_, v_goals_891_, v___y_1294_, v___y_1303_, v___y_1296_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___y_1308_ = _res.v0;
v___y_1309_ = _res.v1;
}
if (v___y_1309_ == 0)
{
lean_object* v___x_1310_; 
v___x_1310_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1310_, 0, v___y_1308_);
v___y_1274_ = v___y_1295_;
v___y_1275_ = v___y_1298_;
v___y_1276_ = v___y_1297_;
v___y_1277_ = v___x_1307_;
v___y_1278_ = v___y_1305_;
v___y_1279_ = v___y_1301_;
v___y_1280_ = v___y_1300_;
v___y_1281_ = v___y_1299_;
v___y_1282_ = v___y_1302_;
v___y_1283_ = v___y_1304_;
v_a_1284_ = v___x_1310_;
goto v___jp_1273_;
}
else
{
lean_object* v___x_1311_; 
v___x_1311_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1311_, 0, v___y_1308_);
v___y_1274_ = v___y_1295_;
v___y_1275_ = v___y_1298_;
v___y_1276_ = v___y_1297_;
v___y_1277_ = v___x_1307_;
v___y_1278_ = v___y_1305_;
v___y_1279_ = v___y_1301_;
v___y_1280_ = v___y_1300_;
v___y_1281_ = v___y_1299_;
v___y_1282_ = v___y_1302_;
v___y_1283_ = v___y_1304_;
v_a_1284_ = v___x_1311_;
goto v___jp_1273_;
}
}
v___jp_1312_:
{
lean_object* v___x_1324_; double v___x_1325_; double v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; 
v___x_1324_ = lean_io_get_num_heartbeats();
v___x_1325_ = lean_float_of_nat(v___y_1318_);
lean_dec(v___y_1318_);
v___x_1326_ = lean_float_of_nat(v___x_1324_);
lean_dec(v___x_1324_);
v___x_1327_ = lean_box_float(v___x_1325_);
v___x_1328_ = lean_box_float(v___x_1326_);
v___x_1329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1329_, 0, v___x_1327_);
lean_ctor_set(v___x_1329_, 1, v___x_1328_);
v___x_1330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1330_, 0, v_a_1323_);
lean_ctor_set(v___x_1330_, 1, v___x_1329_);
lean_inc_ref(v___y_1317_);
lean_inc(v_trace_889_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_889_, v___y_1313_, v___y_1317_, v___y_1316_, v___y_1322_, v___y_1321_, v___f_1230_, v___x_1330_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___x_1331_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1331_, 0, _res.v0);
}
v___y_1000_ = v___y_1313_;
v___y_1001_ = v___y_1315_;
v___y_1002_ = v___y_1314_;
v___y_1003_ = v___y_1316_;
v___y_1004_ = v___y_1317_;
v___y_1005_ = v___y_1319_;
v___y_1006_ = v___y_1320_;
v___y_1007_ = v___x_1331_;
goto v___jp_999_;
}
v___jp_1332_:
{
lean_object* v___y_1344_; uint8_t v___y_1345_; lean_object* v___x_1346_; lean_object* v___y_1347_; uint8_t v___y_1348_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_898_);
v___y_1344_ = _res.v0;
v___y_1345_ = _res.v1;
}
v___x_1346_ = lean_io_get_num_heartbeats();
lean_inc(v_trace_889_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_888_, v_trace_889_, v_next_890_, v_goals_891_, v___y_1339_, v___y_1341_, v___y_1334_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___y_1347_ = _res.v0;
v___y_1348_ = _res.v1;
}
if (v___y_1348_ == 0)
{
lean_object* v___x_1349_; 
v___x_1349_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1349_, 0, v___y_1347_);
v___y_1313_ = v___y_1333_;
v___y_1314_ = v___y_1336_;
v___y_1315_ = v___y_1335_;
v___y_1316_ = v___y_1338_;
v___y_1317_ = v___y_1337_;
v___y_1318_ = v___x_1346_;
v___y_1319_ = v___y_1340_;
v___y_1320_ = v___y_1343_;
v___y_1321_ = v___y_1344_;
v___y_1322_ = v___y_1342_;
v_a_1323_ = v___x_1349_;
goto v___jp_1312_;
}
else
{
lean_object* v___x_1350_; 
v___x_1350_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1350_, 0, v___y_1347_);
v___y_1313_ = v___y_1333_;
v___y_1314_ = v___y_1336_;
v___y_1315_ = v___y_1335_;
v___y_1316_ = v___y_1338_;
v___y_1317_ = v___y_1337_;
v___y_1318_ = v___x_1346_;
v___y_1319_ = v___y_1340_;
v___y_1320_ = v___y_1343_;
v___y_1321_ = v___y_1344_;
v___y_1322_ = v___y_1342_;
v_a_1323_ = v___x_1350_;
goto v___jp_1312_;
}
}
v___jp_1351_:
{
lean_object* v___x_1359_; double v___x_1360_; double v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; 
v___x_1359_ = lean_io_get_num_heartbeats();
v___x_1360_ = lean_float_of_nat(v___y_1357_);
lean_dec(v___y_1357_);
v___x_1361_ = lean_float_of_nat(v___x_1359_);
lean_dec(v___x_1359_);
v___x_1362_ = lean_box_float(v___x_1360_);
v___x_1363_ = lean_box_float(v___x_1361_);
v___x_1364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1364_, 0, v___x_1362_);
lean_ctor_set(v___x_1364_, 1, v___x_1363_);
v___x_1365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1365_, 0, v_a_1358_);
lean_ctor_set(v___x_1365_, 1, v___x_1364_);
lean_inc_ref(v___y_1355_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_889_, v___y_1352_, v___y_1355_, v___y_1354_, v___y_1353_, v___y_1356_, v___f_1187_, v___x_1365_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
}
v___jp_1368_:
{
lean_object* v___x_1376_; double v___x_1377_; double v___x_1378_; double v___x_1379_; double v___x_1380_; double v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; 
v___x_1376_ = lean_io_mono_nanos_now();
v___x_1377_ = lean_float_of_nat(v___y_1374_);
lean_dec(v___y_1374_);
v___x_1378_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1379_ = lean_float_div(v___x_1377_, v___x_1378_);
v___x_1380_ = lean_float_of_nat(v___x_1376_);
lean_dec(v___x_1376_);
v___x_1381_ = lean_float_div(v___x_1380_, v___x_1378_);
v___x_1382_ = lean_box_float(v___x_1379_);
v___x_1383_ = lean_box_float(v___x_1381_);
v___x_1384_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1384_, 0, v___x_1382_);
lean_ctor_set(v___x_1384_, 1, v___x_1383_);
v___x_1385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1385_, 0, v_a_1375_);
lean_ctor_set(v___x_1385_, 1, v___x_1384_);
lean_inc_ref(v___y_1372_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_889_, v___y_1369_, v___y_1372_, v___y_1371_, v___y_1370_, v___y_1373_, v___f_1187_, v___x_1385_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
}
v___jp_1388_:
{
lean_object* v___x_1396_; double v___x_1397_; double v___x_1398_; double v___x_1399_; double v___x_1400_; double v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; 
v___x_1396_ = lean_io_mono_nanos_now();
v___x_1397_ = lean_float_of_nat(v___y_1390_);
lean_dec(v___y_1390_);
v___x_1398_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1399_ = lean_float_div(v___x_1397_, v___x_1398_);
v___x_1400_ = lean_float_of_nat(v___x_1396_);
lean_dec(v___x_1396_);
v___x_1401_ = lean_float_div(v___x_1400_, v___x_1398_);
v___x_1402_ = lean_box_float(v___x_1399_);
v___x_1403_ = lean_box_float(v___x_1401_);
v___x_1404_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1404_, 0, v___x_1402_);
lean_ctor_set(v___x_1404_, 1, v___x_1403_);
v___x_1405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1405_, 0, v_a_1395_);
lean_ctor_set(v___x_1405_, 1, v___x_1404_);
lean_inc_ref(v___y_1393_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_889_, v___y_1389_, v___y_1393_, v___y_1392_, v___y_1394_, v___y_1391_, v___f_1230_, v___x_1405_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
}
v___jp_1408_:
{
lean_object* v___x_1416_; double v___x_1417_; double v___x_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; 
v___x_1416_ = lean_io_get_num_heartbeats();
v___x_1417_ = lean_float_of_nat(v___y_1414_);
lean_dec(v___y_1414_);
v___x_1418_ = lean_float_of_nat(v___x_1416_);
lean_dec(v___x_1416_);
v___x_1419_ = lean_box_float(v___x_1417_);
v___x_1420_ = lean_box_float(v___x_1418_);
v___x_1421_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1421_, 0, v___x_1419_);
lean_ctor_set(v___x_1421_, 1, v___x_1420_);
v___x_1422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1422_, 0, v_a_1415_);
lean_ctor_set(v___x_1422_, 1, v___x_1421_);
lean_inc_ref(v___y_1412_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_889_, v___y_1409_, v___y_1412_, v___y_1411_, v___y_1413_, v___y_1410_, v___f_1230_, v___x_1422_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
}
v___jp_1427_:
{
lean_object* v___y_1437_; uint8_t v___y_1438_; lean_object* v___x_1439_; lean_object* v___y_1440_; uint8_t v___y_1441_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_898_);
v___y_1437_ = _res.v0;
v___y_1438_ = _res.v1;
}
v___x_1439_ = lean_io_get_num_heartbeats();
lean_inc(v_trace_889_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_888_, v_trace_889_, v_next_890_, v_goals_891_, v_n_1426_, v___y_1433_, v_acc_894_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___y_1440_ = _res.v0;
v___y_1441_ = _res.v1;
}
if (v___y_1441_ == 0)
{
lean_object* v___x_1442_; 
v___x_1442_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1442_, 0, v___y_1440_);
v___y_1145_ = v___y_1428_;
v___y_1146_ = v___y_1430_;
v___y_1147_ = v___y_1429_;
v___y_1148_ = v___y_1432_;
v___y_1149_ = v___y_1431_;
v___y_1150_ = v___y_1437_;
v___y_1151_ = v___y_1434_;
v___y_1152_ = v___x_1439_;
v___y_1153_ = v___y_1435_;
v___y_1154_ = v___y_1436_;
v_a_1155_ = v___x_1442_;
goto v___jp_1144_;
}
else
{
lean_object* v___x_1443_; 
v___x_1443_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1443_, 0, v___y_1440_);
v___y_1145_ = v___y_1428_;
v___y_1146_ = v___y_1430_;
v___y_1147_ = v___y_1429_;
v___y_1148_ = v___y_1432_;
v___y_1149_ = v___y_1431_;
v___y_1150_ = v___y_1437_;
v___y_1151_ = v___y_1434_;
v___y_1152_ = v___x_1439_;
v___y_1153_ = v___y_1435_;
v___y_1154_ = v___y_1436_;
v_a_1155_ = v___x_1443_;
goto v___jp_1144_;
}
}
v___jp_1444_:
{
lean_object* v___y_1454_; uint8_t v___y_1455_; lean_object* v___x_1456_; lean_object* v___y_1457_; uint8_t v___y_1458_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_898_);
v___y_1454_ = _res.v0;
v___y_1455_ = _res.v1;
}
v___x_1456_ = lean_io_mono_nanos_now();
lean_inc(v_trace_889_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_888_, v_trace_889_, v_next_890_, v_goals_891_, v_n_1426_, v___y_1447_, v_acc_894_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___y_1457_ = _res.v0;
v___y_1458_ = _res.v1;
}
if (v___y_1458_ == 0)
{
lean_object* v___x_1459_; 
v___x_1459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1459_, 0, v___y_1457_);
v___y_1165_ = v___y_1445_;
v___y_1166_ = v___y_1454_;
v___y_1167_ = v___y_1446_;
v___y_1168_ = v___y_1449_;
v___y_1169_ = v___y_1448_;
v___y_1170_ = v___y_1450_;
v___y_1171_ = v___y_1451_;
v___y_1172_ = v___y_1452_;
v___y_1173_ = v___x_1456_;
v___y_1174_ = v___y_1453_;
v_a_1175_ = v___x_1459_;
goto v___jp_1164_;
}
else
{
lean_object* v___x_1460_; 
v___x_1460_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1460_, 0, v___y_1457_);
v___y_1165_ = v___y_1445_;
v___y_1166_ = v___y_1454_;
v___y_1167_ = v___y_1446_;
v___y_1168_ = v___y_1449_;
v___y_1169_ = v___y_1448_;
v___y_1170_ = v___y_1450_;
v___y_1171_ = v___y_1451_;
v___y_1172_ = v___y_1452_;
v___y_1173_ = v___x_1456_;
v___y_1174_ = v___y_1453_;
v_a_1175_ = v___x_1460_;
goto v___jp_1164_;
}
}
v___jp_1461_:
{
lean_object* v___y_1474_; uint8_t v___y_1475_; lean_object* v___x_1476_; uint8_t v___x_1477_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_898_);
v___y_1474_ = _res.v0;
v___y_1475_ = _res.v1;
}
v___x_1476_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1477_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v___y_1473_, v___x_1476_);
if (v___x_1477_ == 0)
{
lean_object* v___x_1478_; lean_object* v___x_1479_; 
lean_dec_ref(v___y_1468_);
v___x_1478_ = lean_io_mono_nanos_now();
lean_inc(v_a_898_);
lean_inc_ref(v_a_897_);
lean_inc(v_a_896_);
lean_inc_ref(v_a_895_);
lean_inc(v___y_1466_);
v___x_1479_ = lean_apply_6(v___y_1467_, v___y_1466_, v_a_895_, v_a_896_, v_a_897_, v_a_898_, lean_box(0));
if (lean_ptr_tag(v___x_1479_) == 0)
{
lean_object* v_a_1480_; uint8_t v___x_1481_; 
v_a_1480_ = lean_ctor_get(v___x_1479_, 0);
lean_inc(v_a_1480_);
lean_dec_ref_known(v___x_1479_, 1);
v___x_1481_ = lean_unbox(v_a_1480_);
lean_dec(v_a_1480_);
if (v___x_1481_ == 0)
{
lean_object* v___x_1482_; 
lean_inc_ref(v_next_890_);
lean_inc(v_a_898_);
lean_inc_ref(v_a_897_);
lean_inc(v_a_896_);
lean_inc_ref(v_a_895_);
lean_inc(v___y_1466_);
v___x_1482_ = lean_apply_7(v_next_890_, v___y_1466_, v___y_1465_, v_a_895_, v_a_896_, v_a_897_, v_a_898_, lean_box(0));
if (lean_ptr_tag(v___x_1482_) == 0)
{
lean_object* v_a_1483_; 
lean_dec_ref(v___y_1472_);
lean_dec(v___y_1470_);
lean_dec(v___y_1466_);
lean_dec(v_n_1426_);
lean_dec(v_acc_894_);
lean_dec(v_goals_891_);
lean_dec_ref(v_next_890_);
lean_dec_ref(v_cfg_888_);
v_a_1483_ = lean_ctor_get(v___x_1482_, 0);
lean_inc(v_a_1483_);
lean_dec_ref_known(v___x_1482_, 1);
v___y_1042_ = v___y_1462_;
v___y_1043_ = v___y_1463_;
v___y_1044_ = v___y_1464_;
v___y_1045_ = v___y_1473_;
v___y_1046_ = v___x_1478_;
v___y_1047_ = v___y_1469_;
v___y_1048_ = v___y_1474_;
v_a_1049_ = v_a_1483_;
goto v___jp_1041_;
}
else
{
lean_object* v_a_1484_; uint8_t v___x_1485_; 
v_a_1484_ = lean_ctor_get(v___x_1482_, 0);
lean_inc(v_a_1484_);
lean_dec_ref_known(v___x_1482_, 1);
v___x_1485_ = l_Lean_Exception_isInterrupt(v_a_1484_);
if (v___x_1485_ == 0)
{
uint8_t v___x_1486_; 
lean_inc(v_a_1484_);
v___x_1486_ = l_Lean_Exception_isRuntime(v_a_1484_);
if (v___x_1486_ == 0)
{
lean_object* v___x_1487_; 
lean_dec(v_a_1484_);
lean_inc(v_a_898_);
lean_inc_ref(v_a_897_);
lean_inc(v_a_896_);
lean_inc_ref(v_a_895_);
lean_inc(v___y_1466_);
v___x_1487_ = lean_apply_6(v___y_1472_, v___y_1466_, v_a_895_, v_a_896_, v_a_897_, v_a_898_, lean_box(0));
if (lean_ptr_tag(v___x_1487_) == 0)
{
lean_object* v_a_1488_; 
v_a_1488_ = lean_ctor_get(v___x_1487_, 0);
lean_inc(v_a_1488_);
lean_dec_ref_known(v___x_1487_, 1);
if (!lean_is_scalar(v_a_1488_))
{
lean_object* v_val_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; uint8_t v___x_1501_; 
lean_dec(v___y_1466_);
v_val_1497_ = lean_ctor_get(v_a_1488_, 0);
lean_inc(v_val_1497_);
lean_dec_ref_known(v_a_1488_, 1);
v___x_1498_ = l_List_appendTR___redArg(v_val_1497_, v___y_1470_);
v___x_1499_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_889_);
v___x_1500_ = l_Lean_Name_append(v___x_1499_, v_trace_889_);
v___x_1501_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_1471_, v___y_1473_, v___x_1500_);
lean_dec(v___x_1500_);
if (v___x_1501_ == 0)
{
lean_object* v___x_1502_; uint8_t v___x_1503_; 
v___x_1502_ = l_Lean_trace_profiler;
v___x_1503_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v___y_1473_, v___x_1502_);
if (v___x_1503_ == 0)
{
lean_object* v___x_1504_; 
lean_inc(v_trace_889_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_888_, v_trace_889_, v_next_890_, v_goals_891_, v_n_1426_, v___x_1498_, v_acc_894_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___x_1504_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1504_, 0, _res.v0);
}
v___y_1052_ = v___y_1462_;
v___y_1053_ = v___y_1463_;
v___y_1054_ = v___y_1473_;
v___y_1055_ = v___y_1464_;
v___y_1056_ = v___x_1478_;
v___y_1057_ = v___y_1469_;
v___y_1058_ = v___y_1474_;
v___y_1059_ = v___x_1504_;
goto v___jp_1051_;
}
else
{
v___y_1445_ = v___y_1462_;
v___y_1446_ = v___y_1463_;
v___y_1447_ = v___x_1498_;
v___y_1448_ = v___y_1464_;
v___y_1449_ = v___y_1473_;
v___y_1450_ = v___x_1478_;
v___y_1451_ = v___y_1469_;
v___y_1452_ = v___x_1501_;
v___y_1453_ = v___y_1474_;
goto v___jp_1444_;
}
}
else
{
v___y_1445_ = v___y_1462_;
v___y_1446_ = v___y_1463_;
v___y_1447_ = v___x_1498_;
v___y_1448_ = v___y_1464_;
v___y_1449_ = v___y_1473_;
v___y_1450_ = v___x_1478_;
v___y_1451_ = v___y_1469_;
v___y_1452_ = v___x_1501_;
v___y_1453_ = v___y_1474_;
goto v___jp_1444_;
}
}
else
{
lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; uint8_t v___x_1493_; 
v___x_1489_ = lean_nat_add(v_n_1426_, v_one_1425_);
lean_dec(v_n_1426_);
v___x_1490_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1490_, 0, v___y_1466_);
lean_ctor_set(v___x_1490_, 1, v_acc_894_);
v___x_1491_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_889_);
v___x_1492_ = l_Lean_Name_append(v___x_1491_, v_trace_889_);
v___x_1493_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_1471_, v___y_1473_, v___x_1492_);
lean_dec(v___x_1492_);
if (v___x_1493_ == 0)
{
lean_object* v___x_1494_; uint8_t v___x_1495_; 
v___x_1494_ = l_Lean_trace_profiler;
v___x_1495_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v___y_1473_, v___x_1494_);
if (v___x_1495_ == 0)
{
lean_object* v___x_1496_; 
lean_inc(v_trace_889_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_888_, v_trace_889_, v_next_890_, v_goals_891_, v___x_1489_, v___y_1470_, v___x_1490_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___x_1496_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1496_, 0, _res.v0);
}
v___y_1052_ = v___y_1462_;
v___y_1053_ = v___y_1463_;
v___y_1054_ = v___y_1473_;
v___y_1055_ = v___y_1464_;
v___y_1056_ = v___x_1478_;
v___y_1057_ = v___y_1469_;
v___y_1058_ = v___y_1474_;
v___y_1059_ = v___x_1496_;
goto v___jp_1051_;
}
else
{
v___y_1212_ = v___y_1462_;
v___y_1213_ = v___y_1463_;
v___y_1214_ = v___y_1464_;
v___y_1215_ = v___y_1473_;
v___y_1216_ = v___x_1490_;
v___y_1217_ = v___x_1493_;
v___y_1218_ = v___x_1478_;
v___y_1219_ = v___y_1469_;
v___y_1220_ = v___y_1470_;
v___y_1221_ = v___x_1489_;
v___y_1222_ = v___y_1474_;
goto v___jp_1211_;
}
}
else
{
v___y_1212_ = v___y_1462_;
v___y_1213_ = v___y_1463_;
v___y_1214_ = v___y_1464_;
v___y_1215_ = v___y_1473_;
v___y_1216_ = v___x_1490_;
v___y_1217_ = v___x_1493_;
v___y_1218_ = v___x_1478_;
v___y_1219_ = v___y_1469_;
v___y_1220_ = v___y_1470_;
v___y_1221_ = v___x_1489_;
v___y_1222_ = v___y_1474_;
goto v___jp_1211_;
}
}
}
else
{
lean_object* v_a_1505_; 
lean_dec(v___y_1470_);
lean_dec(v___y_1466_);
lean_dec(v_n_1426_);
lean_dec(v_acc_894_);
lean_dec(v_goals_891_);
lean_dec_ref(v_next_890_);
lean_dec_ref(v_cfg_888_);
v_a_1505_ = lean_ctor_get(v___x_1487_, 0);
lean_inc(v_a_1505_);
lean_dec_ref_known(v___x_1487_, 1);
v___y_1032_ = v___y_1462_;
v___y_1033_ = v___y_1463_;
v___y_1034_ = v___y_1464_;
v___y_1035_ = v___y_1473_;
v___y_1036_ = v___x_1478_;
v___y_1037_ = v___y_1469_;
v___y_1038_ = v___y_1474_;
v_a_1039_ = v_a_1505_;
goto v___jp_1031_;
}
}
else
{
lean_dec_ref(v___y_1472_);
lean_dec(v___y_1470_);
lean_dec(v___y_1466_);
lean_dec(v_n_1426_);
lean_dec(v_acc_894_);
lean_dec(v_goals_891_);
lean_dec_ref(v_next_890_);
lean_dec_ref(v_cfg_888_);
v___y_1032_ = v___y_1462_;
v___y_1033_ = v___y_1463_;
v___y_1034_ = v___y_1464_;
v___y_1035_ = v___y_1473_;
v___y_1036_ = v___x_1478_;
v___y_1037_ = v___y_1469_;
v___y_1038_ = v___y_1474_;
v_a_1039_ = v_a_1484_;
goto v___jp_1031_;
}
}
else
{
lean_dec_ref(v___y_1472_);
lean_dec(v___y_1470_);
lean_dec(v___y_1466_);
lean_dec(v_n_1426_);
lean_dec(v_acc_894_);
lean_dec(v_goals_891_);
lean_dec_ref(v_next_890_);
lean_dec_ref(v_cfg_888_);
v___y_1032_ = v___y_1462_;
v___y_1033_ = v___y_1463_;
v___y_1034_ = v___y_1464_;
v___y_1035_ = v___y_1473_;
v___y_1036_ = v___x_1478_;
v___y_1037_ = v___y_1469_;
v___y_1038_ = v___y_1474_;
v_a_1039_ = v_a_1484_;
goto v___jp_1031_;
}
}
}
else
{
lean_object* v___x_1506_; lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; uint8_t v___x_1510_; 
lean_dec_ref(v___y_1472_);
lean_dec_ref(v___y_1465_);
v___x_1506_ = lean_nat_add(v_n_1426_, v_one_1425_);
lean_dec(v_n_1426_);
v___x_1507_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1507_, 0, v___y_1466_);
lean_ctor_set(v___x_1507_, 1, v_acc_894_);
v___x_1508_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_889_);
v___x_1509_ = l_Lean_Name_append(v___x_1508_, v_trace_889_);
v___x_1510_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_1471_, v___y_1473_, v___x_1509_);
lean_dec(v___x_1509_);
if (v___x_1510_ == 0)
{
lean_object* v___x_1511_; uint8_t v___x_1512_; 
v___x_1511_ = l_Lean_trace_profiler;
v___x_1512_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v___y_1473_, v___x_1511_);
if (v___x_1512_ == 0)
{
lean_object* v___x_1513_; 
lean_inc(v_trace_889_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_888_, v_trace_889_, v_next_890_, v_goals_891_, v___x_1506_, v___y_1470_, v___x_1507_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___x_1513_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1513_, 0, _res.v0);
}
v___y_1052_ = v___y_1462_;
v___y_1053_ = v___y_1463_;
v___y_1054_ = v___y_1473_;
v___y_1055_ = v___y_1464_;
v___y_1056_ = v___x_1478_;
v___y_1057_ = v___y_1469_;
v___y_1058_ = v___y_1474_;
v___y_1059_ = v___x_1513_;
goto v___jp_1051_;
}
else
{
v___y_1255_ = v___y_1462_;
v___y_1256_ = v___x_1507_;
v___y_1257_ = v___x_1510_;
v___y_1258_ = v___y_1463_;
v___y_1259_ = v___y_1464_;
v___y_1260_ = v___y_1473_;
v___y_1261_ = v___x_1506_;
v___y_1262_ = v___x_1478_;
v___y_1263_ = v___y_1469_;
v___y_1264_ = v___y_1470_;
v___y_1265_ = v___y_1474_;
goto v___jp_1254_;
}
}
else
{
v___y_1255_ = v___y_1462_;
v___y_1256_ = v___x_1507_;
v___y_1257_ = v___x_1510_;
v___y_1258_ = v___y_1463_;
v___y_1259_ = v___y_1464_;
v___y_1260_ = v___y_1473_;
v___y_1261_ = v___x_1506_;
v___y_1262_ = v___x_1478_;
v___y_1263_ = v___y_1469_;
v___y_1264_ = v___y_1470_;
v___y_1265_ = v___y_1474_;
goto v___jp_1254_;
}
}
}
else
{
lean_object* v_a_1514_; 
lean_dec_ref(v___y_1472_);
lean_dec(v___y_1470_);
lean_dec(v___y_1466_);
lean_dec_ref(v___y_1465_);
lean_dec(v_n_1426_);
lean_dec(v_acc_894_);
lean_dec(v_goals_891_);
lean_dec_ref(v_next_890_);
lean_dec_ref(v_cfg_888_);
v_a_1514_ = lean_ctor_get(v___x_1479_, 0);
lean_inc(v_a_1514_);
lean_dec_ref_known(v___x_1479_, 1);
v___y_1032_ = v___y_1462_;
v___y_1033_ = v___y_1463_;
v___y_1034_ = v___y_1464_;
v___y_1035_ = v___y_1473_;
v___y_1036_ = v___x_1478_;
v___y_1037_ = v___y_1469_;
v___y_1038_ = v___y_1474_;
v_a_1039_ = v_a_1514_;
goto v___jp_1031_;
}
}
else
{
lean_object* v___x_1515_; lean_object* v___x_1516_; 
lean_dec_ref(v___y_1465_);
v___x_1515_ = lean_io_get_num_heartbeats();
lean_inc(v_a_898_);
lean_inc_ref(v_a_897_);
lean_inc(v_a_896_);
lean_inc_ref(v_a_895_);
lean_inc(v___y_1466_);
v___x_1516_ = lean_apply_6(v___y_1467_, v___y_1466_, v_a_895_, v_a_896_, v_a_897_, v_a_898_, lean_box(0));
if (lean_ptr_tag(v___x_1516_) == 0)
{
lean_object* v_a_1517_; uint8_t v___x_1518_; 
v_a_1517_ = lean_ctor_get(v___x_1516_, 0);
lean_inc(v_a_1517_);
lean_dec_ref_known(v___x_1516_, 1);
v___x_1518_ = lean_unbox(v_a_1517_);
lean_dec(v_a_1517_);
if (v___x_1518_ == 0)
{
lean_object* v___x_1519_; 
lean_inc_ref(v_next_890_);
lean_inc(v_a_898_);
lean_inc_ref(v_a_897_);
lean_inc(v_a_896_);
lean_inc_ref(v_a_895_);
lean_inc(v___y_1466_);
v___x_1519_ = lean_apply_7(v_next_890_, v___y_1466_, v___y_1468_, v_a_895_, v_a_896_, v_a_897_, v_a_898_, lean_box(0));
if (lean_ptr_tag(v___x_1519_) == 0)
{
lean_object* v_a_1520_; 
lean_dec_ref(v___y_1472_);
lean_dec(v___y_1470_);
lean_dec(v___y_1466_);
lean_dec(v_n_1426_);
lean_dec(v_acc_894_);
lean_dec(v_goals_891_);
lean_dec_ref(v_next_890_);
lean_dec_ref(v_cfg_888_);
v_a_1520_ = lean_ctor_get(v___x_1519_, 0);
lean_inc(v_a_1520_);
lean_dec_ref_known(v___x_1519_, 1);
v___y_990_ = v___y_1462_;
v___y_991_ = v___x_1515_;
v___y_992_ = v___y_1463_;
v___y_993_ = v___y_1464_;
v___y_994_ = v___y_1473_;
v___y_995_ = v___y_1469_;
v___y_996_ = v___y_1474_;
v_a_997_ = v_a_1520_;
goto v___jp_989_;
}
else
{
lean_object* v_a_1521_; uint8_t v___x_1522_; 
v_a_1521_ = lean_ctor_get(v___x_1519_, 0);
lean_inc(v_a_1521_);
lean_dec_ref_known(v___x_1519_, 1);
v___x_1522_ = l_Lean_Exception_isInterrupt(v_a_1521_);
if (v___x_1522_ == 0)
{
uint8_t v___x_1523_; 
lean_inc(v_a_1521_);
v___x_1523_ = l_Lean_Exception_isRuntime(v_a_1521_);
if (v___x_1523_ == 0)
{
lean_object* v___x_1524_; 
lean_dec(v_a_1521_);
lean_inc(v_a_898_);
lean_inc_ref(v_a_897_);
lean_inc(v_a_896_);
lean_inc_ref(v_a_895_);
lean_inc(v___y_1466_);
v___x_1524_ = lean_apply_6(v___y_1472_, v___y_1466_, v_a_895_, v_a_896_, v_a_897_, v_a_898_, lean_box(0));
if (lean_ptr_tag(v___x_1524_) == 0)
{
lean_object* v_a_1525_; 
v_a_1525_ = lean_ctor_get(v___x_1524_, 0);
lean_inc(v_a_1525_);
lean_dec_ref_known(v___x_1524_, 1);
if (!lean_is_scalar(v_a_1525_))
{
lean_object* v_val_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; uint8_t v___x_1538_; 
lean_dec(v___y_1466_);
v_val_1534_ = lean_ctor_get(v_a_1525_, 0);
lean_inc(v_val_1534_);
lean_dec_ref_known(v_a_1525_, 1);
v___x_1535_ = l_List_appendTR___redArg(v_val_1534_, v___y_1470_);
v___x_1536_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_889_);
v___x_1537_ = l_Lean_Name_append(v___x_1536_, v_trace_889_);
v___x_1538_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_1471_, v___y_1473_, v___x_1537_);
lean_dec(v___x_1537_);
if (v___x_1538_ == 0)
{
lean_object* v___x_1539_; uint8_t v___x_1540_; 
v___x_1539_ = l_Lean_trace_profiler;
v___x_1540_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v___y_1473_, v___x_1539_);
if (v___x_1540_ == 0)
{
lean_object* v___x_1541_; 
lean_inc(v_trace_889_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_888_, v_trace_889_, v_next_890_, v_goals_891_, v_n_1426_, v___x_1535_, v_acc_894_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___x_1541_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1541_, 0, _res.v0);
}
v___y_1000_ = v___y_1462_;
v___y_1001_ = v___y_1463_;
v___y_1002_ = v___x_1515_;
v___y_1003_ = v___y_1473_;
v___y_1004_ = v___y_1464_;
v___y_1005_ = v___y_1469_;
v___y_1006_ = v___y_1474_;
v___y_1007_ = v___x_1541_;
goto v___jp_999_;
}
else
{
v___y_1428_ = v___y_1462_;
v___y_1429_ = v___y_1463_;
v___y_1430_ = v___x_1515_;
v___y_1431_ = v___y_1464_;
v___y_1432_ = v___y_1473_;
v___y_1433_ = v___x_1535_;
v___y_1434_ = v___y_1469_;
v___y_1435_ = v___x_1538_;
v___y_1436_ = v___y_1474_;
goto v___jp_1427_;
}
}
else
{
v___y_1428_ = v___y_1462_;
v___y_1429_ = v___y_1463_;
v___y_1430_ = v___x_1515_;
v___y_1431_ = v___y_1464_;
v___y_1432_ = v___y_1473_;
v___y_1433_ = v___x_1535_;
v___y_1434_ = v___y_1469_;
v___y_1435_ = v___x_1538_;
v___y_1436_ = v___y_1474_;
goto v___jp_1427_;
}
}
else
{
lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; uint8_t v___x_1530_; 
v___x_1526_ = lean_nat_add(v_n_1426_, v_one_1425_);
lean_dec(v_n_1426_);
v___x_1527_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1527_, 0, v___y_1466_);
lean_ctor_set(v___x_1527_, 1, v_acc_894_);
v___x_1528_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_889_);
v___x_1529_ = l_Lean_Name_append(v___x_1528_, v_trace_889_);
v___x_1530_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_1471_, v___y_1473_, v___x_1529_);
lean_dec(v___x_1529_);
if (v___x_1530_ == 0)
{
lean_object* v___x_1531_; uint8_t v___x_1532_; 
v___x_1531_ = l_Lean_trace_profiler;
v___x_1532_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v___y_1473_, v___x_1531_);
if (v___x_1532_ == 0)
{
lean_object* v___x_1533_; 
lean_inc(v_trace_889_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_888_, v_trace_889_, v_next_890_, v_goals_891_, v___x_1526_, v___y_1470_, v___x_1527_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___x_1533_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1533_, 0, _res.v0);
}
v___y_1000_ = v___y_1462_;
v___y_1001_ = v___y_1463_;
v___y_1002_ = v___x_1515_;
v___y_1003_ = v___y_1473_;
v___y_1004_ = v___y_1464_;
v___y_1005_ = v___y_1469_;
v___y_1006_ = v___y_1474_;
v___y_1007_ = v___x_1533_;
goto v___jp_999_;
}
else
{
v___y_1294_ = v___x_1526_;
v___y_1295_ = v___y_1462_;
v___y_1296_ = v___x_1527_;
v___y_1297_ = v___y_1463_;
v___y_1298_ = v___x_1515_;
v___y_1299_ = v___y_1464_;
v___y_1300_ = v___y_1473_;
v___y_1301_ = v___x_1530_;
v___y_1302_ = v___y_1469_;
v___y_1303_ = v___y_1470_;
v___y_1304_ = v___y_1474_;
goto v___jp_1293_;
}
}
else
{
v___y_1294_ = v___x_1526_;
v___y_1295_ = v___y_1462_;
v___y_1296_ = v___x_1527_;
v___y_1297_ = v___y_1463_;
v___y_1298_ = v___x_1515_;
v___y_1299_ = v___y_1464_;
v___y_1300_ = v___y_1473_;
v___y_1301_ = v___x_1530_;
v___y_1302_ = v___y_1469_;
v___y_1303_ = v___y_1470_;
v___y_1304_ = v___y_1474_;
goto v___jp_1293_;
}
}
}
else
{
lean_object* v_a_1542_; 
lean_dec(v___y_1470_);
lean_dec(v___y_1466_);
lean_dec(v_n_1426_);
lean_dec(v_acc_894_);
lean_dec(v_goals_891_);
lean_dec_ref(v_next_890_);
lean_dec_ref(v_cfg_888_);
v_a_1542_ = lean_ctor_get(v___x_1524_, 0);
lean_inc(v_a_1542_);
lean_dec_ref_known(v___x_1524_, 1);
v___y_980_ = v___y_1462_;
v___y_981_ = v___x_1515_;
v___y_982_ = v___y_1463_;
v___y_983_ = v___y_1464_;
v___y_984_ = v___y_1473_;
v___y_985_ = v___y_1469_;
v___y_986_ = v___y_1474_;
v_a_987_ = v_a_1542_;
goto v___jp_979_;
}
}
else
{
lean_dec_ref(v___y_1472_);
lean_dec(v___y_1470_);
lean_dec(v___y_1466_);
lean_dec(v_n_1426_);
lean_dec(v_acc_894_);
lean_dec(v_goals_891_);
lean_dec_ref(v_next_890_);
lean_dec_ref(v_cfg_888_);
v___y_980_ = v___y_1462_;
v___y_981_ = v___x_1515_;
v___y_982_ = v___y_1463_;
v___y_983_ = v___y_1464_;
v___y_984_ = v___y_1473_;
v___y_985_ = v___y_1469_;
v___y_986_ = v___y_1474_;
v_a_987_ = v_a_1521_;
goto v___jp_979_;
}
}
else
{
lean_dec_ref(v___y_1472_);
lean_dec(v___y_1470_);
lean_dec(v___y_1466_);
lean_dec(v_n_1426_);
lean_dec(v_acc_894_);
lean_dec(v_goals_891_);
lean_dec_ref(v_next_890_);
lean_dec_ref(v_cfg_888_);
v___y_980_ = v___y_1462_;
v___y_981_ = v___x_1515_;
v___y_982_ = v___y_1463_;
v___y_983_ = v___y_1464_;
v___y_984_ = v___y_1473_;
v___y_985_ = v___y_1469_;
v___y_986_ = v___y_1474_;
v_a_987_ = v_a_1521_;
goto v___jp_979_;
}
}
}
else
{
lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; uint8_t v___x_1547_; 
lean_dec_ref(v___y_1472_);
lean_dec_ref(v___y_1468_);
v___x_1543_ = lean_nat_add(v_n_1426_, v_one_1425_);
lean_dec(v_n_1426_);
v___x_1544_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1544_, 0, v___y_1466_);
lean_ctor_set(v___x_1544_, 1, v_acc_894_);
v___x_1545_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_889_);
v___x_1546_ = l_Lean_Name_append(v___x_1545_, v_trace_889_);
v___x_1547_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_1471_, v___y_1473_, v___x_1546_);
lean_dec(v___x_1546_);
if (v___x_1547_ == 0)
{
lean_object* v___x_1548_; uint8_t v___x_1549_; 
v___x_1548_ = l_Lean_trace_profiler;
v___x_1549_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v___y_1473_, v___x_1548_);
if (v___x_1549_ == 0)
{
lean_object* v___x_1550_; 
lean_inc(v_trace_889_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_888_, v_trace_889_, v_next_890_, v_goals_891_, v___x_1543_, v___y_1470_, v___x_1544_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___x_1550_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1550_, 0, _res.v0);
}
v___y_1000_ = v___y_1462_;
v___y_1001_ = v___y_1463_;
v___y_1002_ = v___x_1515_;
v___y_1003_ = v___y_1473_;
v___y_1004_ = v___y_1464_;
v___y_1005_ = v___y_1469_;
v___y_1006_ = v___y_1474_;
v___y_1007_ = v___x_1550_;
goto v___jp_999_;
}
else
{
v___y_1333_ = v___y_1462_;
v___y_1334_ = v___x_1544_;
v___y_1335_ = v___y_1463_;
v___y_1336_ = v___x_1515_;
v___y_1337_ = v___y_1464_;
v___y_1338_ = v___y_1473_;
v___y_1339_ = v___x_1543_;
v___y_1340_ = v___y_1469_;
v___y_1341_ = v___y_1470_;
v___y_1342_ = v___x_1547_;
v___y_1343_ = v___y_1474_;
goto v___jp_1332_;
}
}
else
{
v___y_1333_ = v___y_1462_;
v___y_1334_ = v___x_1544_;
v___y_1335_ = v___y_1463_;
v___y_1336_ = v___x_1515_;
v___y_1337_ = v___y_1464_;
v___y_1338_ = v___y_1473_;
v___y_1339_ = v___x_1543_;
v___y_1340_ = v___y_1469_;
v___y_1341_ = v___y_1470_;
v___y_1342_ = v___x_1547_;
v___y_1343_ = v___y_1474_;
goto v___jp_1332_;
}
}
}
else
{
lean_object* v_a_1551_; 
lean_dec_ref(v___y_1472_);
lean_dec(v___y_1470_);
lean_dec_ref(v___y_1468_);
lean_dec(v___y_1466_);
lean_dec(v_n_1426_);
lean_dec(v_acc_894_);
lean_dec(v_goals_891_);
lean_dec_ref(v_next_890_);
lean_dec_ref(v_cfg_888_);
v_a_1551_ = lean_ctor_get(v___x_1516_, 0);
lean_inc(v_a_1551_);
lean_dec_ref_known(v___x_1516_, 1);
v___y_980_ = v___y_1462_;
v___y_981_ = v___x_1515_;
v___y_982_ = v___y_1463_;
v___y_983_ = v___y_1464_;
v___y_984_ = v___y_1473_;
v___y_985_ = v___y_1469_;
v___y_986_ = v___y_1474_;
v_a_987_ = v_a_1551_;
goto v___jp_979_;
}
}
}
v___jp_1552_:
{
if (!lean_is_scalar(v_a_1553_))
{
lean_object* v_val_1741_; 
lean_dec(v_curr_893_);
v_val_1741_ = lean_ctor_get(v_a_1553_, 0);
lean_inc(v_val_1741_);
lean_dec_ref_known(v_a_1553_, 1);
v_n_892_ = v_n_1426_;
v_curr_893_ = v_val_1741_;
goto _start;
}
else
{
if (!lean_is_scalar(v_curr_893_))
{
lean_object* v_head_1567_; lean_object* v_tail_1568_; lean_object* v___x_1570_; uint8_t v_isShared_1571_; uint8_t v_isSharedCheck_1740_; 
v_head_1567_ = lean_ctor_get(v_curr_893_, 0);
v_tail_1568_ = lean_ctor_get(v_curr_893_, 1);
v_isSharedCheck_1740_ = !lean_is_exclusive(v_curr_893_);
if (v_isSharedCheck_1740_ == 0)
{
v___x_1570_ = v_curr_893_;
v_isShared_1571_ = v_isSharedCheck_1740_;
goto v_resetjp_1569_;
}
else
{
lean_inc(v_tail_1568_);
lean_inc(v_head_1567_);
lean_dec(v_curr_893_);
v___x_1570_ = lean_box(0);
v_isShared_1571_ = v_isSharedCheck_1740_;
goto v_resetjp_1569_;
}
v_resetjp_1569_:
{
lean_object* v___f_1572_; lean_object* v___f_1573_; lean_object* v___f_1574_; lean_object* v___y_1575_; uint8_t v___y_1576_; uint8_t v___x_1577_; uint8_t v___x_1578_; 
lean_inc(v_acc_894_);
lean_inc(v_n_1426_);
lean_inc(v_goals_891_);
lean_inc_ref(v_next_890_);
lean_inc(v_trace_889_);
lean_inc_ref(v_cfg_888_);
lean_inc(v_tail_1568_);
v___f_1572_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__8___boxed), 13, 7);
lean_closure_set(v___f_1572_, 0, v_tail_1568_);
lean_closure_set(v___f_1572_, 1, v_cfg_888_);
lean_closure_set(v___f_1572_, 2, v_trace_889_);
lean_closure_set(v___f_1572_, 3, v_next_890_);
lean_closure_set(v___f_1572_, 4, v_goals_891_);
lean_closure_set(v___f_1572_, 5, v_n_1426_);
lean_closure_set(v___f_1572_, 6, v_acc_894_);
lean_inc_n(v_head_1567_, 2);
v___f_1573_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__7___boxed), 7, 1);
lean_closure_set(v___f_1573_, 0, v_head_1567_);
v___f_1574_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__3___boxed), 7, 1);
lean_closure_set(v___f_1574_, 0, v_head_1567_);
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___redArg(v_head_1567_, v_a_896_);
v___y_1575_ = _res.v0;
v___y_1576_ = _res.v1;
}
v___x_1577_ = 1;
v___x_1578_ = lean_unbox(v___y_1575_);
lean_dec(v___y_1575_);
if (v___x_1578_ == 0)
{
lean_object* v_toCold_1579_; lean_object* v_options_1580_; uint8_t v_hasTrace_1581_; 
lean_dec_ref(v___f_1573_);
v_toCold_1579_ = lean_ctor_get(v_a_897_, 0);
v_options_1580_ = lean_ctor_get(v_toCold_1579_, 2);
v_hasTrace_1581_ = lean_ctor_get_uint8(v_options_1580_, sizeof(void*)*1);
if (v_hasTrace_1581_ == 0)
{
lean_object* v___x_1582_; 
lean_dec_ref(v___f_1574_);
lean_inc_ref(v_suspend_1068_);
lean_inc(v_a_898_);
lean_inc_ref(v_a_897_);
lean_inc(v_a_896_);
lean_inc_ref(v_a_895_);
lean_inc(v_head_1567_);
v___x_1582_ = lean_apply_6(v_suspend_1068_, v_head_1567_, v_a_895_, v_a_896_, v_a_897_, v_a_898_, lean_box(0));
if (lean_ptr_tag(v___x_1582_) == 0)
{
lean_object* v_a_1583_; uint8_t v___x_1584_; 
v_a_1583_ = lean_ctor_get(v___x_1582_, 0);
lean_inc(v_a_1583_);
lean_dec_ref_known(v___x_1582_, 1);
v___x_1584_ = lean_unbox(v_a_1583_);
lean_dec(v_a_1583_);
if (v___x_1584_ == 0)
{
lean_object* v___x_1585_; 
lean_inc_ref(v_next_890_);
lean_inc(v_a_898_);
lean_inc_ref(v_a_897_);
lean_inc(v_a_896_);
lean_inc_ref(v_a_895_);
lean_inc(v_head_1567_);
v___x_1585_ = lean_apply_7(v_next_890_, v_head_1567_, v___f_1572_, v_a_895_, v_a_896_, v_a_897_, v_a_898_, lean_box(0));
if (lean_ptr_tag(v___x_1585_) == 0)
{
lean_del_object(v___x_1570_);
lean_dec(v_tail_1568_);
lean_dec(v_head_1567_);
lean_dec(v_n_1426_);
lean_dec(v_acc_894_);
lean_dec(v_goals_891_);
lean_dec_ref(v_next_890_);
lean_dec(v_trace_889_);
lean_dec_ref(v_cfg_888_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1585_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1585_);
lean_dec_ref(v___x_1585_);
return _res;
}
else
{
lean_object* v_a_1586_; uint8_t v___x_1587_; 
v_a_1586_ = lean_ctor_get(v___x_1585_, 0);
lean_inc(v_a_1586_);
v___x_1587_ = l_Lean_Exception_isInterrupt(v_a_1586_);
if (v___x_1587_ == 0)
{
uint8_t v___x_1588_; 
v___x_1588_ = l_Lean_Exception_isRuntime(v_a_1586_);
if (v___x_1588_ == 0)
{
lean_object* v___x_1589_; 
lean_dec_ref_known(v___x_1585_, 1);
lean_inc_ref(v_discharge_1069_);
lean_inc(v_a_898_);
lean_inc_ref(v_a_897_);
lean_inc(v_a_896_);
lean_inc_ref(v_a_895_);
lean_inc(v_head_1567_);
v___x_1589_ = lean_apply_6(v_discharge_1069_, v_head_1567_, v_a_895_, v_a_896_, v_a_897_, v_a_898_, lean_box(0));
if (lean_ptr_tag(v___x_1589_) == 0)
{
lean_object* v_a_1590_; 
v_a_1590_ = lean_ctor_get(v___x_1589_, 0);
lean_inc(v_a_1590_);
lean_dec_ref_known(v___x_1589_, 1);
if (!lean_is_scalar(v_a_1590_))
{
lean_object* v_val_1597_; lean_object* v___x_1598_; 
lean_del_object(v___x_1570_);
lean_dec(v_head_1567_);
v_val_1597_ = lean_ctor_get(v_a_1590_, 0);
lean_inc(v_val_1597_);
lean_dec_ref_known(v_a_1590_, 1);
v___x_1598_ = l_List_appendTR___redArg(v_val_1597_, v_tail_1568_);
v_n_892_ = v_n_1426_;
v_curr_893_ = v___x_1598_;
goto _start;
}
else
{
lean_object* v___x_1591_; lean_object* v___x_1593_; 
v___x_1591_ = lean_nat_add(v_n_1426_, v_one_1425_);
lean_dec(v_n_1426_);
if (v_isShared_1571_ == 0)
{
lean_ctor_set(v___x_1570_, 1, v_acc_894_);
v___x_1593_ = v___x_1570_;
goto v_reusejp_1592_;
}
else
{
lean_object* v_reuseFailAlloc_1596_; 
v_reuseFailAlloc_1596_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1596_, 0, v_head_1567_);
lean_ctor_set(v_reuseFailAlloc_1596_, 1, v_acc_894_);
v___x_1593_ = v_reuseFailAlloc_1596_;
goto v_reusejp_1592_;
}
v_reusejp_1592_:
{
v_n_892_ = v___x_1591_;
v_curr_893_ = v_tail_1568_;
v_acc_894_ = v___x_1593_;
goto _start;
}
}
}
else
{
lean_object* v_a_1601_; uint8_t v_tag_1602_; 
lean_del_object(v___x_1570_);
lean_dec(v_tail_1568_);
lean_dec(v_head_1567_);
lean_dec(v_n_1426_);
lean_dec(v_acc_894_);
lean_dec(v_goals_891_);
lean_dec_ref(v_next_890_);
lean_dec(v_trace_889_);
lean_dec_ref(v_cfg_888_);
v_a_1601_ = lean_ctor_get(v___x_1589_, 0);
lean_inc(v_a_1601_);
lean_dec_ref_known(v___x_1589_, 1);
v_tag_1602_ = 1;
struct lean_results_1 _res = {v_a_1601_, v_tag_1602_};
return _res;
}
}
else
{
lean_del_object(v___x_1570_);
lean_dec(v_tail_1568_);
lean_dec(v_head_1567_);
lean_dec(v_n_1426_);
lean_dec(v_acc_894_);
lean_dec(v_goals_891_);
lean_dec_ref(v_next_890_);
lean_dec(v_trace_889_);
lean_dec_ref(v_cfg_888_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1585_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1585_);
lean_dec_ref(v___x_1585_);
return _res;
}
}
else
{
lean_dec(v_a_1586_);
lean_del_object(v___x_1570_);
lean_dec(v_tail_1568_);
lean_dec(v_head_1567_);
lean_dec(v_n_1426_);
lean_dec(v_acc_894_);
lean_dec(v_goals_891_);
lean_dec_ref(v_next_890_);
lean_dec(v_trace_889_);
lean_dec_ref(v_cfg_888_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1585_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1585_);
lean_dec_ref(v___x_1585_);
return _res;
}
}
}
else
{
lean_object* v___x_1603_; lean_object* v___x_1605_; 
lean_dec_ref(v___f_1572_);
v___x_1603_ = lean_nat_add(v_n_1426_, v_one_1425_);
lean_dec(v_n_1426_);
if (v_isShared_1571_ == 0)
{
lean_ctor_set(v___x_1570_, 1, v_acc_894_);
v___x_1605_ = v___x_1570_;
goto v_reusejp_1604_;
}
else
{
lean_object* v_reuseFailAlloc_1608_; 
v_reuseFailAlloc_1608_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1608_, 0, v_head_1567_);
lean_ctor_set(v_reuseFailAlloc_1608_, 1, v_acc_894_);
v___x_1605_ = v_reuseFailAlloc_1608_;
goto v_reusejp_1604_;
}
v_reusejp_1604_:
{
v_n_892_ = v___x_1603_;
v_curr_893_ = v_tail_1568_;
v_acc_894_ = v___x_1605_;
goto _start;
}
}
}
else
{
lean_object* v_a_1609_; uint8_t v_tag_1610_; 
lean_dec_ref(v___f_1572_);
lean_del_object(v___x_1570_);
lean_dec(v_tail_1568_);
lean_dec(v_head_1567_);
lean_dec(v_n_1426_);
lean_dec(v_acc_894_);
lean_dec(v_goals_891_);
lean_dec_ref(v_next_890_);
lean_dec(v_trace_889_);
lean_dec_ref(v_cfg_888_);
v_a_1609_ = lean_ctor_get(v___x_1582_, 0);
lean_inc(v_a_1609_);
lean_dec_ref_known(v___x_1582_, 1);
v_tag_1610_ = 1;
struct lean_results_1 _res = {v_a_1609_, v_tag_1610_};
return _res;
}
}
else
{
lean_object* v_inheritedTraceOptions_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; uint8_t v___x_1615_; 
v_inheritedTraceOptions_1611_ = lean_ctor_get(v_toCold_1579_, 11);
v___x_1612_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__8));
v___x_1613_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_889_);
v___x_1614_ = l_Lean_Name_append(v___x_1613_, v_trace_889_);
v___x_1615_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1611_, v_options_1580_, v___x_1614_);
lean_dec(v___x_1614_);
if (v___x_1615_ == 0)
{
lean_object* v___x_1616_; uint8_t v___x_1617_; 
v___x_1616_ = l_Lean_trace_profiler;
v___x_1617_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_1580_, v___x_1616_);
if (v___x_1617_ == 0)
{
lean_object* v___x_1618_; 
lean_dec_ref(v___f_1574_);
lean_inc_ref(v_suspend_1068_);
lean_inc(v_a_898_);
lean_inc_ref(v_a_897_);
lean_inc(v_a_896_);
lean_inc_ref(v_a_895_);
lean_inc(v_head_1567_);
v___x_1618_ = lean_apply_6(v_suspend_1068_, v_head_1567_, v_a_895_, v_a_896_, v_a_897_, v_a_898_, lean_box(0));
if (lean_ptr_tag(v___x_1618_) == 0)
{
lean_object* v_a_1619_; lean_object* v___x_1621_; uint8_t v_isShared_1622_; uint8_t v_isSharedCheck_1722_; 
v_a_1619_ = lean_ctor_get(v___x_1618_, 0);
v_isSharedCheck_1722_ = !lean_is_exclusive(v___x_1618_);
if (v_isSharedCheck_1722_ == 0)
{
v___x_1621_ = v___x_1618_;
v_isShared_1622_ = v_isSharedCheck_1722_;
goto v_resetjp_1620_;
}
else
{
lean_inc(v_a_1619_);
lean_dec(v___x_1618_);
v___x_1621_ = lean_box(0);
v_isShared_1622_ = v_isSharedCheck_1722_;
goto v_resetjp_1620_;
}
v_resetjp_1620_:
{
uint8_t v___x_1623_; 
v___x_1623_ = lean_unbox(v_a_1619_);
lean_dec(v_a_1619_);
if (v___x_1623_ == 0)
{
lean_object* v___x_1624_; 
lean_del_object(v___x_1621_);
lean_inc_ref(v_next_890_);
lean_inc(v_a_898_);
lean_inc_ref(v_a_897_);
lean_inc(v_a_896_);
lean_inc_ref(v_a_895_);
lean_inc(v_head_1567_);
v___x_1624_ = lean_apply_7(v_next_890_, v_head_1567_, v___f_1572_, v_a_895_, v_a_896_, v_a_897_, v_a_898_, lean_box(0));
if (lean_ptr_tag(v___x_1624_) == 0)
{
lean_del_object(v___x_1570_);
lean_dec(v_tail_1568_);
lean_dec(v_head_1567_);
lean_dec(v_n_1426_);
lean_dec(v_acc_894_);
lean_dec(v_goals_891_);
lean_dec_ref(v_next_890_);
lean_dec(v_trace_889_);
lean_dec_ref(v_cfg_888_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1624_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1624_);
lean_dec_ref(v___x_1624_);
return _res;
}
else
{
lean_object* v_a_1625_; uint8_t v___x_1626_; 
v_a_1625_ = lean_ctor_get(v___x_1624_, 0);
lean_inc(v_a_1625_);
v___x_1626_ = l_Lean_Exception_isInterrupt(v_a_1625_);
if (v___x_1626_ == 0)
{
uint8_t v___x_1627_; 
v___x_1627_ = l_Lean_Exception_isRuntime(v_a_1625_);
if (v___x_1627_ == 0)
{
lean_object* v___x_1628_; 
lean_dec_ref_known(v___x_1624_, 1);
lean_inc_ref(v_discharge_1069_);
lean_inc(v_a_898_);
lean_inc_ref(v_a_897_);
lean_inc(v_a_896_);
lean_inc_ref(v_a_895_);
lean_inc(v_head_1567_);
v___x_1628_ = lean_apply_6(v_discharge_1069_, v_head_1567_, v_a_895_, v_a_896_, v_a_897_, v_a_898_, lean_box(0));
if (lean_ptr_tag(v___x_1628_) == 0)
{
lean_object* v_a_1629_; lean_object* v___x_1631_; uint8_t v_isShared_1632_; uint8_t v_isSharedCheck_1691_; 
v_a_1629_ = lean_ctor_get(v___x_1628_, 0);
v_isSharedCheck_1691_ = !lean_is_exclusive(v___x_1628_);
if (v_isSharedCheck_1691_ == 0)
{
v___x_1631_ = v___x_1628_;
v_isShared_1632_ = v_isSharedCheck_1691_;
goto v_resetjp_1630_;
}
else
{
lean_inc(v_a_1629_);
lean_dec(v___x_1628_);
v___x_1631_ = lean_box(0);
v_isShared_1632_ = v_isSharedCheck_1691_;
goto v_resetjp_1630_;
}
v_resetjp_1630_:
{
if (!lean_is_scalar(v_a_1629_))
{
lean_object* v_val_1661_; lean_object* v___x_1663_; uint8_t v_isShared_1664_; uint8_t v_isSharedCheck_1690_; 
lean_del_object(v___x_1631_);
lean_del_object(v___x_1570_);
lean_dec(v_head_1567_);
v_val_1661_ = lean_ctor_get(v_a_1629_, 0);
v_isSharedCheck_1690_ = !lean_is_exclusive(v_a_1629_);
if (v_isSharedCheck_1690_ == 0)
{
v___x_1663_ = v_a_1629_;
v_isShared_1664_ = v_isSharedCheck_1690_;
goto v_resetjp_1662_;
}
else
{
lean_inc(v_val_1661_);
lean_dec(v_a_1629_);
v___x_1663_ = lean_box(0);
v_isShared_1664_ = v_isSharedCheck_1690_;
goto v_resetjp_1662_;
}
v_resetjp_1662_:
{
lean_object* v___x_1665_; 
v___x_1665_ = l_List_appendTR___redArg(v_val_1661_, v_tail_1568_);
if (v___x_1615_ == 0)
{
lean_del_object(v___x_1663_);
v_n_892_ = v_n_1426_;
v_curr_893_ = v___x_1665_;
goto _start;
}
else
{
lean_object* v___y_1668_; uint8_t v___y_1669_; lean_object* v___x_1670_; uint8_t v___x_1671_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_898_);
v___y_1668_ = _res.v0;
v___y_1669_ = _res.v1;
}
v___x_1670_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1671_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_1580_, v___x_1670_);
if (v___x_1671_ == 0)
{
lean_object* v___x_1672_; lean_object* v___y_1673_; uint8_t v___y_1674_; 
v___x_1672_ = lean_io_mono_nanos_now();
lean_inc(v_trace_889_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_888_, v_trace_889_, v_next_890_, v_goals_891_, v_n_1426_, v___x_1665_, v_acc_894_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___y_1673_ = _res.v0;
v___y_1674_ = _res.v1;
}
if (v___y_1674_ == 0)
{
lean_object* v___x_1676_; 
if (v_isShared_1664_ == 0)
{
lean_ctor_set(v___x_1663_, 0, v___y_1673_);
v___x_1676_ = v___x_1663_;
goto v_reusejp_1675_;
}
else
{
lean_object* v_reuseFailAlloc_1677_; 
v_reuseFailAlloc_1677_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1677_, 0, v___y_1673_);
v___x_1676_ = v_reuseFailAlloc_1677_;
goto v_reusejp_1675_;
}
v_reusejp_1675_:
{
v___y_1108_ = v___x_1577_;
v___y_1109_ = v_options_1580_;
v___y_1110_ = v___x_1612_;
v___y_1111_ = v___x_1672_;
v___y_1112_ = v___y_1668_;
v___y_1113_ = v___x_1615_;
v_a_1114_ = v___x_1676_;
goto v___jp_1107_;
}
}
else
{
lean_object* v___x_1679_; 
if (v_isShared_1664_ == 0)
{
lean_ctor_set_tag(v___x_1663_, 0);
lean_ctor_set(v___x_1663_, 0, v___y_1673_);
v___x_1679_ = v___x_1663_;
goto v_reusejp_1678_;
}
else
{
lean_object* v_reuseFailAlloc_1680_; 
v_reuseFailAlloc_1680_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1680_, 0, v___y_1673_);
v___x_1679_ = v_reuseFailAlloc_1680_;
goto v_reusejp_1678_;
}
v_reusejp_1678_:
{
v___y_1108_ = v___x_1577_;
v___y_1109_ = v_options_1580_;
v___y_1110_ = v___x_1612_;
v___y_1111_ = v___x_1672_;
v___y_1112_ = v___y_1668_;
v___y_1113_ = v___x_1615_;
v_a_1114_ = v___x_1679_;
goto v___jp_1107_;
}
}
}
else
{
lean_object* v___x_1681_; lean_object* v___y_1682_; uint8_t v___y_1683_; 
v___x_1681_ = lean_io_get_num_heartbeats();
lean_inc(v_trace_889_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_888_, v_trace_889_, v_next_890_, v_goals_891_, v_n_1426_, v___x_1665_, v_acc_894_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___y_1682_ = _res.v0;
v___y_1683_ = _res.v1;
}
if (v___y_1683_ == 0)
{
lean_object* v___x_1685_; 
if (v_isShared_1664_ == 0)
{
lean_ctor_set(v___x_1663_, 0, v___y_1682_);
v___x_1685_ = v___x_1663_;
goto v_reusejp_1684_;
}
else
{
lean_object* v_reuseFailAlloc_1686_; 
v_reuseFailAlloc_1686_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1686_, 0, v___y_1682_);
v___x_1685_ = v_reuseFailAlloc_1686_;
goto v_reusejp_1684_;
}
v_reusejp_1684_:
{
v___y_1128_ = v___x_1577_;
v___y_1129_ = v_options_1580_;
v___y_1130_ = v___x_1612_;
v___y_1131_ = v___y_1668_;
v___y_1132_ = v___x_1615_;
v___y_1133_ = v___x_1681_;
v_a_1134_ = v___x_1685_;
goto v___jp_1127_;
}
}
else
{
lean_object* v___x_1688_; 
if (v_isShared_1664_ == 0)
{
lean_ctor_set_tag(v___x_1663_, 0);
lean_ctor_set(v___x_1663_, 0, v___y_1682_);
v___x_1688_ = v___x_1663_;
goto v_reusejp_1687_;
}
else
{
lean_object* v_reuseFailAlloc_1689_; 
v_reuseFailAlloc_1689_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1689_, 0, v___y_1682_);
v___x_1688_ = v_reuseFailAlloc_1689_;
goto v_reusejp_1687_;
}
v_reusejp_1687_:
{
v___y_1128_ = v___x_1577_;
v___y_1129_ = v_options_1580_;
v___y_1130_ = v___x_1612_;
v___y_1131_ = v___y_1668_;
v___y_1132_ = v___x_1615_;
v___y_1133_ = v___x_1681_;
v_a_1134_ = v___x_1688_;
goto v___jp_1127_;
}
}
}
}
}
}
else
{
lean_object* v___x_1633_; lean_object* v___x_1635_; 
v___x_1633_ = lean_nat_add(v_n_1426_, v_one_1425_);
lean_dec(v_n_1426_);
if (v_isShared_1571_ == 0)
{
lean_ctor_set(v___x_1570_, 1, v_acc_894_);
v___x_1635_ = v___x_1570_;
goto v_reusejp_1634_;
}
else
{
lean_object* v_reuseFailAlloc_1660_; 
v_reuseFailAlloc_1660_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1660_, 0, v_head_1567_);
lean_ctor_set(v_reuseFailAlloc_1660_, 1, v_acc_894_);
v___x_1635_ = v_reuseFailAlloc_1660_;
goto v_reusejp_1634_;
}
v_reusejp_1634_:
{
if (v___x_1615_ == 0)
{
lean_del_object(v___x_1631_);
v_n_892_ = v___x_1633_;
v_curr_893_ = v_tail_1568_;
v_acc_894_ = v___x_1635_;
goto _start;
}
else
{
lean_object* v___y_1638_; uint8_t v___y_1639_; lean_object* v___x_1640_; uint8_t v___x_1641_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_898_);
v___y_1638_ = _res.v0;
v___y_1639_ = _res.v1;
}
v___x_1640_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1641_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_1580_, v___x_1640_);
if (v___x_1641_ == 0)
{
lean_object* v___x_1642_; lean_object* v___y_1643_; uint8_t v___y_1644_; 
v___x_1642_ = lean_io_mono_nanos_now();
lean_inc(v_trace_889_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_888_, v_trace_889_, v_next_890_, v_goals_891_, v___x_1633_, v_tail_1568_, v___x_1635_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___y_1643_ = _res.v0;
v___y_1644_ = _res.v1;
}
if (v___y_1644_ == 0)
{
lean_object* v___x_1646_; 
if (v_isShared_1632_ == 0)
{
lean_ctor_set_tag(v___x_1631_, 1);
lean_ctor_set(v___x_1631_, 0, v___y_1643_);
v___x_1646_ = v___x_1631_;
goto v_reusejp_1645_;
}
else
{
lean_object* v_reuseFailAlloc_1647_; 
v_reuseFailAlloc_1647_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1647_, 0, v___y_1643_);
v___x_1646_ = v_reuseFailAlloc_1647_;
goto v_reusejp_1645_;
}
v_reusejp_1645_:
{
v___y_1369_ = v___x_1577_;
v___y_1370_ = v___x_1615_;
v___y_1371_ = v_options_1580_;
v___y_1372_ = v___x_1612_;
v___y_1373_ = v___y_1638_;
v___y_1374_ = v___x_1642_;
v_a_1375_ = v___x_1646_;
goto v___jp_1368_;
}
}
else
{
lean_object* v___x_1649_; 
if (v_isShared_1632_ == 0)
{
lean_ctor_set(v___x_1631_, 0, v___y_1643_);
v___x_1649_ = v___x_1631_;
goto v_reusejp_1648_;
}
else
{
lean_object* v_reuseFailAlloc_1650_; 
v_reuseFailAlloc_1650_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1650_, 0, v___y_1643_);
v___x_1649_ = v_reuseFailAlloc_1650_;
goto v_reusejp_1648_;
}
v_reusejp_1648_:
{
v___y_1369_ = v___x_1577_;
v___y_1370_ = v___x_1615_;
v___y_1371_ = v_options_1580_;
v___y_1372_ = v___x_1612_;
v___y_1373_ = v___y_1638_;
v___y_1374_ = v___x_1642_;
v_a_1375_ = v___x_1649_;
goto v___jp_1368_;
}
}
}
else
{
lean_object* v___x_1651_; lean_object* v___y_1652_; uint8_t v___y_1653_; 
v___x_1651_ = lean_io_get_num_heartbeats();
lean_inc(v_trace_889_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_888_, v_trace_889_, v_next_890_, v_goals_891_, v___x_1633_, v_tail_1568_, v___x_1635_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___y_1652_ = _res.v0;
v___y_1653_ = _res.v1;
}
if (v___y_1653_ == 0)
{
lean_object* v___x_1655_; 
if (v_isShared_1632_ == 0)
{
lean_ctor_set_tag(v___x_1631_, 1);
lean_ctor_set(v___x_1631_, 0, v___y_1652_);
v___x_1655_ = v___x_1631_;
goto v_reusejp_1654_;
}
else
{
lean_object* v_reuseFailAlloc_1656_; 
v_reuseFailAlloc_1656_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1656_, 0, v___y_1652_);
v___x_1655_ = v_reuseFailAlloc_1656_;
goto v_reusejp_1654_;
}
v_reusejp_1654_:
{
v___y_1352_ = v___x_1577_;
v___y_1353_ = v___x_1615_;
v___y_1354_ = v_options_1580_;
v___y_1355_ = v___x_1612_;
v___y_1356_ = v___y_1638_;
v___y_1357_ = v___x_1651_;
v_a_1358_ = v___x_1655_;
goto v___jp_1351_;
}
}
else
{
lean_object* v___x_1658_; 
if (v_isShared_1632_ == 0)
{
lean_ctor_set(v___x_1631_, 0, v___y_1652_);
v___x_1658_ = v___x_1631_;
goto v_reusejp_1657_;
}
else
{
lean_object* v_reuseFailAlloc_1659_; 
v_reuseFailAlloc_1659_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1659_, 0, v___y_1652_);
v___x_1658_ = v_reuseFailAlloc_1659_;
goto v_reusejp_1657_;
}
v_reusejp_1657_:
{
v___y_1352_ = v___x_1577_;
v___y_1353_ = v___x_1615_;
v___y_1354_ = v_options_1580_;
v___y_1355_ = v___x_1612_;
v___y_1356_ = v___y_1638_;
v___y_1357_ = v___x_1651_;
v_a_1358_ = v___x_1658_;
goto v___jp_1351_;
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
lean_object* v_a_1692_; uint8_t v_tag_1693_; 
lean_del_object(v___x_1570_);
lean_dec(v_tail_1568_);
lean_dec(v_head_1567_);
lean_dec(v_n_1426_);
lean_dec(v_acc_894_);
lean_dec(v_goals_891_);
lean_dec_ref(v_next_890_);
lean_dec(v_trace_889_);
lean_dec_ref(v_cfg_888_);
v_a_1692_ = lean_ctor_get(v___x_1628_, 0);
lean_inc(v_a_1692_);
lean_dec_ref_known(v___x_1628_, 1);
v_tag_1693_ = 1;
struct lean_results_1 _res = {v_a_1692_, v_tag_1693_};
return _res;
}
}
else
{
lean_del_object(v___x_1570_);
lean_dec(v_tail_1568_);
lean_dec(v_head_1567_);
lean_dec(v_n_1426_);
lean_dec(v_acc_894_);
lean_dec(v_goals_891_);
lean_dec_ref(v_next_890_);
lean_dec(v_trace_889_);
lean_dec_ref(v_cfg_888_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1624_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1624_);
lean_dec_ref(v___x_1624_);
return _res;
}
}
else
{
lean_dec(v_a_1625_);
lean_del_object(v___x_1570_);
lean_dec(v_tail_1568_);
lean_dec(v_head_1567_);
lean_dec(v_n_1426_);
lean_dec(v_acc_894_);
lean_dec(v_goals_891_);
lean_dec_ref(v_next_890_);
lean_dec(v_trace_889_);
lean_dec_ref(v_cfg_888_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1624_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1624_);
lean_dec_ref(v___x_1624_);
return _res;
}
}
}
else
{
lean_object* v___x_1694_; lean_object* v___x_1696_; 
lean_dec_ref(v___f_1572_);
v___x_1694_ = lean_nat_add(v_n_1426_, v_one_1425_);
lean_dec(v_n_1426_);
if (v_isShared_1571_ == 0)
{
lean_ctor_set(v___x_1570_, 1, v_acc_894_);
v___x_1696_ = v___x_1570_;
goto v_reusejp_1695_;
}
else
{
lean_object* v_reuseFailAlloc_1721_; 
v_reuseFailAlloc_1721_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1721_, 0, v_head_1567_);
lean_ctor_set(v_reuseFailAlloc_1721_, 1, v_acc_894_);
v___x_1696_ = v_reuseFailAlloc_1721_;
goto v_reusejp_1695_;
}
v_reusejp_1695_:
{
if (v___x_1615_ == 0)
{
lean_del_object(v___x_1621_);
v_n_892_ = v___x_1694_;
v_curr_893_ = v_tail_1568_;
v_acc_894_ = v___x_1696_;
goto _start;
}
else
{
lean_object* v___y_1699_; uint8_t v___y_1700_; lean_object* v___x_1701_; uint8_t v___x_1702_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_898_);
v___y_1699_ = _res.v0;
v___y_1700_ = _res.v1;
}
v___x_1701_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1702_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_1580_, v___x_1701_);
if (v___x_1702_ == 0)
{
lean_object* v___x_1703_; lean_object* v___y_1704_; uint8_t v___y_1705_; 
v___x_1703_ = lean_io_mono_nanos_now();
lean_inc(v_trace_889_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_888_, v_trace_889_, v_next_890_, v_goals_891_, v___x_1694_, v_tail_1568_, v___x_1696_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___y_1704_ = _res.v0;
v___y_1705_ = _res.v1;
}
if (v___y_1705_ == 0)
{
lean_object* v___x_1707_; 
if (v_isShared_1622_ == 0)
{
lean_ctor_set_tag(v___x_1621_, 1);
lean_ctor_set(v___x_1621_, 0, v___y_1704_);
v___x_1707_ = v___x_1621_;
goto v_reusejp_1706_;
}
else
{
lean_object* v_reuseFailAlloc_1708_; 
v_reuseFailAlloc_1708_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1708_, 0, v___y_1704_);
v___x_1707_ = v_reuseFailAlloc_1708_;
goto v_reusejp_1706_;
}
v_reusejp_1706_:
{
v___y_1389_ = v___x_1577_;
v___y_1390_ = v___x_1703_;
v___y_1391_ = v___y_1699_;
v___y_1392_ = v_options_1580_;
v___y_1393_ = v___x_1612_;
v___y_1394_ = v___x_1615_;
v_a_1395_ = v___x_1707_;
goto v___jp_1388_;
}
}
else
{
lean_object* v___x_1710_; 
if (v_isShared_1622_ == 0)
{
lean_ctor_set(v___x_1621_, 0, v___y_1704_);
v___x_1710_ = v___x_1621_;
goto v_reusejp_1709_;
}
else
{
lean_object* v_reuseFailAlloc_1711_; 
v_reuseFailAlloc_1711_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1711_, 0, v___y_1704_);
v___x_1710_ = v_reuseFailAlloc_1711_;
goto v_reusejp_1709_;
}
v_reusejp_1709_:
{
v___y_1389_ = v___x_1577_;
v___y_1390_ = v___x_1703_;
v___y_1391_ = v___y_1699_;
v___y_1392_ = v_options_1580_;
v___y_1393_ = v___x_1612_;
v___y_1394_ = v___x_1615_;
v_a_1395_ = v___x_1710_;
goto v___jp_1388_;
}
}
}
else
{
lean_object* v___x_1712_; lean_object* v___y_1713_; uint8_t v___y_1714_; 
v___x_1712_ = lean_io_get_num_heartbeats();
lean_inc(v_trace_889_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_888_, v_trace_889_, v_next_890_, v_goals_891_, v___x_1694_, v_tail_1568_, v___x_1696_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___y_1713_ = _res.v0;
v___y_1714_ = _res.v1;
}
if (v___y_1714_ == 0)
{
lean_object* v___x_1716_; 
if (v_isShared_1622_ == 0)
{
lean_ctor_set_tag(v___x_1621_, 1);
lean_ctor_set(v___x_1621_, 0, v___y_1713_);
v___x_1716_ = v___x_1621_;
goto v_reusejp_1715_;
}
else
{
lean_object* v_reuseFailAlloc_1717_; 
v_reuseFailAlloc_1717_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1717_, 0, v___y_1713_);
v___x_1716_ = v_reuseFailAlloc_1717_;
goto v_reusejp_1715_;
}
v_reusejp_1715_:
{
v___y_1409_ = v___x_1577_;
v___y_1410_ = v___y_1699_;
v___y_1411_ = v_options_1580_;
v___y_1412_ = v___x_1612_;
v___y_1413_ = v___x_1615_;
v___y_1414_ = v___x_1712_;
v_a_1415_ = v___x_1716_;
goto v___jp_1408_;
}
}
else
{
lean_object* v___x_1719_; 
if (v_isShared_1622_ == 0)
{
lean_ctor_set(v___x_1621_, 0, v___y_1713_);
v___x_1719_ = v___x_1621_;
goto v_reusejp_1718_;
}
else
{
lean_object* v_reuseFailAlloc_1720_; 
v_reuseFailAlloc_1720_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1720_, 0, v___y_1713_);
v___x_1719_ = v_reuseFailAlloc_1720_;
goto v_reusejp_1718_;
}
v_reusejp_1718_:
{
v___y_1409_ = v___x_1577_;
v___y_1410_ = v___y_1699_;
v___y_1411_ = v_options_1580_;
v___y_1412_ = v___x_1612_;
v___y_1413_ = v___x_1615_;
v___y_1414_ = v___x_1712_;
v_a_1415_ = v___x_1719_;
goto v___jp_1408_;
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
lean_object* v_a_1723_; uint8_t v_tag_1724_; 
lean_dec_ref(v___f_1572_);
lean_del_object(v___x_1570_);
lean_dec(v_tail_1568_);
lean_dec(v_head_1567_);
lean_dec(v_n_1426_);
lean_dec(v_acc_894_);
lean_dec(v_goals_891_);
lean_dec_ref(v_next_890_);
lean_dec(v_trace_889_);
lean_dec_ref(v_cfg_888_);
v_a_1723_ = lean_ctor_get(v___x_1618_, 0);
lean_inc(v_a_1723_);
lean_dec_ref_known(v___x_1618_, 1);
v_tag_1724_ = 1;
struct lean_results_1 _res = {v_a_1723_, v_tag_1724_};
return _res;
}
}
else
{
lean_del_object(v___x_1570_);
lean_inc_ref(v_discharge_1069_);
lean_inc_ref(v_suspend_1068_);
lean_inc_ref(v___f_1572_);
v___y_1462_ = v___x_1577_;
v___y_1463_ = v___x_1615_;
v___y_1464_ = v___x_1612_;
v___y_1465_ = v___f_1572_;
v___y_1466_ = v_head_1567_;
v___y_1467_ = v_suspend_1068_;
v___y_1468_ = v___f_1572_;
v___y_1469_ = v___f_1574_;
v___y_1470_ = v_tail_1568_;
v___y_1471_ = v_inheritedTraceOptions_1611_;
v___y_1472_ = v_discharge_1069_;
v___y_1473_ = v_options_1580_;
goto v___jp_1461_;
}
}
else
{
lean_del_object(v___x_1570_);
lean_inc_ref(v_discharge_1069_);
lean_inc_ref(v_suspend_1068_);
lean_inc_ref(v___f_1572_);
v___y_1462_ = v___x_1577_;
v___y_1463_ = v___x_1615_;
v___y_1464_ = v___x_1612_;
v___y_1465_ = v___f_1572_;
v___y_1466_ = v_head_1567_;
v___y_1467_ = v_suspend_1068_;
v___y_1468_ = v___f_1572_;
v___y_1469_ = v___f_1574_;
v___y_1470_ = v_tail_1568_;
v___y_1471_ = v_inheritedTraceOptions_1611_;
v___y_1472_ = v_discharge_1069_;
v___y_1473_ = v_options_1580_;
goto v___jp_1461_;
}
}
}
else
{
lean_object* v_toCold_1725_; lean_object* v_options_1726_; lean_object* v_inheritedTraceOptions_1727_; uint8_t v_hasTrace_1728_; lean_object* v___x_1729_; 
lean_dec_ref(v___f_1574_);
lean_dec_ref(v___f_1572_);
lean_del_object(v___x_1570_);
lean_dec(v_head_1567_);
v_toCold_1725_ = lean_ctor_get(v_a_897_, 0);
v_options_1726_ = lean_ctor_get(v_toCold_1725_, 2);
v_inheritedTraceOptions_1727_ = lean_ctor_get(v_toCold_1725_, 11);
v_hasTrace_1728_ = lean_ctor_get_uint8(v_options_1726_, sizeof(void*)*1);
v___x_1729_ = lean_nat_add(v_n_1426_, v_one_1425_);
lean_dec(v_n_1426_);
if (v_hasTrace_1728_ == 0)
{
lean_dec_ref(v___f_1573_);
v_n_892_ = v___x_1729_;
v_curr_893_ = v_tail_1568_;
goto _start;
}
else
{
lean_object* v___x_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; uint8_t v___x_1735_; 
v___x_1732_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__8));
v___x_1733_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_889_);
v___x_1734_ = l_Lean_Name_append(v___x_1733_, v_trace_889_);
v___x_1735_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1727_, v_options_1726_, v___x_1734_);
lean_dec(v___x_1734_);
if (v___x_1735_ == 0)
{
lean_object* v___x_1736_; uint8_t v___x_1737_; 
v___x_1736_ = l_Lean_trace_profiler;
v___x_1737_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_1726_, v___x_1736_);
if (v___x_1737_ == 0)
{
lean_dec_ref(v___f_1573_);
v_n_892_ = v___x_1729_;
v_curr_893_ = v_tail_1568_;
goto _start;
}
else
{
v___y_940_ = v___x_1577_;
v___y_941_ = v___x_1732_;
v___y_942_ = v___f_1573_;
v___y_943_ = v_tail_1568_;
v___y_944_ = v___x_1735_;
v___y_945_ = v_options_1726_;
v___y_946_ = v___x_1729_;
goto v___jp_939_;
}
}
else
{
v___y_940_ = v___x_1577_;
v___y_941_ = v___x_1732_;
v___y_942_ = v___f_1573_;
v___y_943_ = v_tail_1568_;
v___y_944_ = v___x_1735_;
v___y_945_ = v_options_1726_;
v___y_946_ = v___x_1729_;
goto v___jp_939_;
}
}
}
}
}
else
{
lean_object* v_toCold_1554_; lean_object* v_options_1555_; lean_object* v_inheritedTraceOptions_1556_; uint8_t v_hasTrace_1557_; lean_object* v___x_1558_; 
lean_dec(v_n_1426_);
lean_dec(v_goals_891_);
lean_dec_ref(v_next_890_);
lean_dec_ref(v_cfg_888_);
v_toCold_1554_ = lean_ctor_get(v_a_897_, 0);
v_options_1555_ = lean_ctor_get(v_toCold_1554_, 2);
v_inheritedTraceOptions_1556_ = lean_ctor_get(v_toCold_1554_, 11);
v_hasTrace_1557_ = lean_ctor_get_uint8(v_options_1555_, sizeof(void*)*1);
v___x_1558_ = l_List_reverse___redArg(v_acc_894_);
if (v_hasTrace_1557_ == 0)
{
uint8_t v_tag_1559_; 
lean_dec(v_trace_889_);
v_tag_1559_ = 0;
struct lean_results_1 _res = {v___x_1558_, v_tag_1559_};
return _res;
}
else
{
lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; uint8_t v___x_1563_; 
v___x_1560_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__8));
v___x_1561_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_889_);
v___x_1562_ = l_Lean_Name_append(v___x_1561_, v_trace_889_);
v___x_1563_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1556_, v_options_1555_, v___x_1562_);
lean_dec(v___x_1562_);
if (v___x_1563_ == 0)
{
lean_object* v___x_1564_; uint8_t v___x_1565_; 
v___x_1564_ = l_Lean_trace_profiler;
v___x_1565_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_1555_, v___x_1564_);
if (v___x_1565_ == 0)
{
uint8_t v_tag_1566_; 
lean_dec(v_trace_889_);
v_tag_1566_ = 0;
struct lean_results_1 _res = {v___x_1558_, v_tag_1566_};
return _res;
}
else
{
v___y_1072_ = v___x_1563_;
v___y_1073_ = v_hasTrace_1557_;
v___y_1074_ = v___x_1560_;
v___y_1075_ = v___x_1558_;
v___y_1076_ = v_options_1555_;
goto v___jp_1071_;
}
}
else
{
v___y_1072_ = v___x_1563_;
v___y_1073_ = v_hasTrace_1557_;
v___y_1074_ = v___x_1560_;
v___y_1075_ = v___x_1558_;
v___y_1076_ = v_options_1555_;
goto v___jp_1071_;
}
}
}
}
}
v___jp_1744_:
{
if (lean_ptr_tag(v___y_1745_) == 0)
{
lean_object* v_a_1746_; 
v_a_1746_ = lean_ctor_get(v___y_1745_, 0);
lean_inc(v_a_1746_);
lean_dec_ref_known(v___y_1745_, 1);
v_a_1553_ = v_a_1746_;
goto v___jp_1552_;
}
else
{
lean_object* v_a_1747_; uint8_t v_tag_1748_; 
lean_dec(v_n_1426_);
lean_dec(v_acc_894_);
lean_dec(v_curr_893_);
lean_dec(v_goals_891_);
lean_dec_ref(v_next_890_);
lean_dec(v_trace_889_);
lean_dec_ref(v_cfg_888_);
v_a_1747_ = lean_ctor_get(v___y_1745_, 0);
lean_inc(v_a_1747_);
lean_dec_ref_known(v___y_1745_, 1);
v_tag_1748_ = 1;
struct lean_results_1 _res = {v_a_1747_, v_tag_1748_};
return _res;
}
}
}
v___jp_900_:
{
lean_object* v___x_909_; double v___x_910_; double v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; 
v___x_909_ = lean_io_get_num_heartbeats();
v___x_910_ = lean_float_of_nat(v___y_903_);
lean_dec(v___y_903_);
v___x_911_ = lean_float_of_nat(v___x_909_);
lean_dec(v___x_909_);
v___x_912_ = lean_box_float(v___x_910_);
v___x_913_ = lean_box_float(v___x_911_);
v___x_914_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_914_, 0, v___x_912_);
lean_ctor_set(v___x_914_, 1, v___x_913_);
v___x_915_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_915_, 0, v_a_908_);
lean_ctor_set(v___x_915_, 1, v___x_914_);
lean_inc_ref(v___y_901_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_889_, v___y_902_, v___y_901_, v___y_907_, v___y_906_, v___y_905_, v___y_904_, v___x_915_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
}
v___jp_918_:
{
lean_object* v___x_927_; double v___x_928_; double v___x_929_; double v___x_930_; double v___x_931_; double v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; 
v___x_927_ = lean_io_mono_nanos_now();
v___x_928_ = lean_float_of_nat(v___y_921_);
lean_dec(v___y_921_);
v___x_929_ = lean_float_of_bits(4741671816366391296ULL);
v___x_930_ = lean_float_div(v___x_928_, v___x_929_);
v___x_931_ = lean_float_of_nat(v___x_927_);
lean_dec(v___x_927_);
v___x_932_ = lean_float_div(v___x_931_, v___x_929_);
v___x_933_ = lean_box_float(v___x_930_);
v___x_934_ = lean_box_float(v___x_932_);
v___x_935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_935_, 0, v___x_933_);
lean_ctor_set(v___x_935_, 1, v___x_934_);
v___x_936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_936_, 0, v_a_926_);
lean_ctor_set(v___x_936_, 1, v___x_935_);
lean_inc_ref(v___y_919_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_889_, v___y_920_, v___y_919_, v___y_925_, v___y_924_, v___y_923_, v___y_922_, v___x_936_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
}
v___jp_939_:
{
lean_object* v___y_947_; uint8_t v___y_948_; lean_object* v___x_949_; uint8_t v___x_950_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_898_);
v___y_947_ = _res.v0;
v___y_948_ = _res.v1;
}
v___x_949_ = l_Lean_trace_profiler_useHeartbeats;
v___x_950_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v___y_945_, v___x_949_);
if (v___x_950_ == 0)
{
lean_object* v___x_951_; lean_object* v___y_952_; uint8_t v___y_953_; 
v___x_951_ = lean_io_mono_nanos_now();
lean_inc(v_trace_889_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_888_, v_trace_889_, v_next_890_, v_goals_891_, v___y_946_, v___y_943_, v_acc_894_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___y_952_ = _res.v0;
v___y_953_ = _res.v1;
}
if (v___y_953_ == 0)
{
lean_object* v___x_954_; 
v___x_954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_954_, 0, v___y_952_);
v___y_919_ = v___y_941_;
v___y_920_ = v___y_940_;
v___y_921_ = v___x_951_;
v___y_922_ = v___y_942_;
v___y_923_ = v___y_947_;
v___y_924_ = v___y_944_;
v___y_925_ = v___y_945_;
v_a_926_ = v___x_954_;
goto v___jp_918_;
}
else
{
lean_object* v___x_955_; 
v___x_955_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_955_, 0, v___y_952_);
v___y_919_ = v___y_941_;
v___y_920_ = v___y_940_;
v___y_921_ = v___x_951_;
v___y_922_ = v___y_942_;
v___y_923_ = v___y_947_;
v___y_924_ = v___y_944_;
v___y_925_ = v___y_945_;
v_a_926_ = v___x_955_;
goto v___jp_918_;
}
}
else
{
lean_object* v___x_956_; lean_object* v___y_957_; uint8_t v___y_958_; 
v___x_956_ = lean_io_get_num_heartbeats();
lean_inc(v_trace_889_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_888_, v_trace_889_, v_next_890_, v_goals_891_, v___y_946_, v___y_943_, v_acc_894_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
v___y_957_ = _res.v0;
v___y_958_ = _res.v1;
}
if (v___y_958_ == 0)
{
lean_object* v___x_959_; 
v___x_959_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_959_, 0, v___y_957_);
v___y_901_ = v___y_941_;
v___y_902_ = v___y_940_;
v___y_903_ = v___x_956_;
v___y_904_ = v___y_942_;
v___y_905_ = v___y_947_;
v___y_906_ = v___y_944_;
v___y_907_ = v___y_945_;
v_a_908_ = v___x_959_;
goto v___jp_900_;
}
else
{
lean_object* v___x_960_; 
v___x_960_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_960_, 0, v___y_957_);
v___y_901_ = v___y_941_;
v___y_902_ = v___y_940_;
v___y_903_ = v___x_956_;
v___y_904_ = v___y_942_;
v___y_905_ = v___y_947_;
v___y_906_ = v___y_944_;
v___y_907_ = v___y_945_;
v_a_908_ = v___x_960_;
goto v___jp_900_;
}
}
}
v___jp_961_:
{
lean_object* v___x_970_; double v___x_971_; double v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; 
v___x_970_ = lean_io_get_num_heartbeats();
v___x_971_ = lean_float_of_nat(v___y_964_);
lean_dec(v___y_964_);
v___x_972_ = lean_float_of_nat(v___x_970_);
lean_dec(v___x_970_);
v___x_973_ = lean_box_float(v___x_971_);
v___x_974_ = lean_box_float(v___x_972_);
v___x_975_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_975_, 0, v___x_973_);
lean_ctor_set(v___x_975_, 1, v___x_974_);
v___x_976_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_976_, 0, v_a_969_);
lean_ctor_set(v___x_976_, 1, v___x_975_);
lean_inc_ref(v___y_966_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_889_, v___y_962_, v___y_966_, v___y_965_, v___y_963_, v___y_968_, v___y_967_, v___x_976_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
}
v___jp_979_:
{
lean_object* v___x_988_; 
v___x_988_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_988_, 0, v_a_987_);
v___y_962_ = v___y_980_;
v___y_963_ = v___y_982_;
v___y_964_ = v___y_981_;
v___y_965_ = v___y_984_;
v___y_966_ = v___y_983_;
v___y_967_ = v___y_985_;
v___y_968_ = v___y_986_;
v_a_969_ = v___x_988_;
goto v___jp_961_;
}
v___jp_989_:
{
lean_object* v___x_998_; 
v___x_998_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_998_, 0, v_a_997_);
v___y_962_ = v___y_990_;
v___y_963_ = v___y_992_;
v___y_964_ = v___y_991_;
v___y_965_ = v___y_994_;
v___y_966_ = v___y_993_;
v___y_967_ = v___y_995_;
v___y_968_ = v___y_996_;
v_a_969_ = v___x_998_;
goto v___jp_961_;
}
v___jp_999_:
{
if (lean_ptr_tag(v___y_1007_) == 0)
{
lean_object* v_a_1008_; 
v_a_1008_ = lean_ctor_get(v___y_1007_, 0);
lean_inc(v_a_1008_);
lean_dec_ref_known(v___y_1007_, 1);
v___y_990_ = v___y_1000_;
v___y_991_ = v___y_1002_;
v___y_992_ = v___y_1001_;
v___y_993_ = v___y_1004_;
v___y_994_ = v___y_1003_;
v___y_995_ = v___y_1005_;
v___y_996_ = v___y_1006_;
v_a_997_ = v_a_1008_;
goto v___jp_989_;
}
else
{
lean_object* v_a_1009_; 
v_a_1009_ = lean_ctor_get(v___y_1007_, 0);
lean_inc(v_a_1009_);
lean_dec_ref_known(v___y_1007_, 1);
v___y_980_ = v___y_1000_;
v___y_981_ = v___y_1002_;
v___y_982_ = v___y_1001_;
v___y_983_ = v___y_1004_;
v___y_984_ = v___y_1003_;
v___y_985_ = v___y_1005_;
v___y_986_ = v___y_1006_;
v_a_987_ = v_a_1009_;
goto v___jp_979_;
}
}
v___jp_1010_:
{
lean_object* v___x_1019_; double v___x_1020_; double v___x_1021_; double v___x_1022_; double v___x_1023_; double v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; 
v___x_1019_ = lean_io_mono_nanos_now();
v___x_1020_ = lean_float_of_nat(v___y_1015_);
lean_dec(v___y_1015_);
v___x_1021_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1022_ = lean_float_div(v___x_1020_, v___x_1021_);
v___x_1023_ = lean_float_of_nat(v___x_1019_);
lean_dec(v___x_1019_);
v___x_1024_ = lean_float_div(v___x_1023_, v___x_1021_);
v___x_1025_ = lean_box_float(v___x_1022_);
v___x_1026_ = lean_box_float(v___x_1024_);
v___x_1027_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1027_, 0, v___x_1025_);
lean_ctor_set(v___x_1027_, 1, v___x_1026_);
v___x_1028_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1028_, 0, v_a_1018_);
lean_ctor_set(v___x_1028_, 1, v___x_1027_);
lean_inc_ref(v___y_1014_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_889_, v___y_1011_, v___y_1014_, v___y_1013_, v___y_1012_, v___y_1017_, v___y_1016_, v___x_1028_, v_a_895_, v_a_896_, v_a_897_, v_a_898_);
}
v___jp_1031_:
{
lean_object* v___x_1040_; 
v___x_1040_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1040_, 0, v_a_1039_);
v___y_1011_ = v___y_1032_;
v___y_1012_ = v___y_1033_;
v___y_1013_ = v___y_1035_;
v___y_1014_ = v___y_1034_;
v___y_1015_ = v___y_1036_;
v___y_1016_ = v___y_1037_;
v___y_1017_ = v___y_1038_;
v_a_1018_ = v___x_1040_;
goto v___jp_1010_;
}
v___jp_1041_:
{
lean_object* v___x_1050_; 
v___x_1050_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1050_, 0, v_a_1049_);
v___y_1011_ = v___y_1042_;
v___y_1012_ = v___y_1043_;
v___y_1013_ = v___y_1045_;
v___y_1014_ = v___y_1044_;
v___y_1015_ = v___y_1046_;
v___y_1016_ = v___y_1047_;
v___y_1017_ = v___y_1048_;
v_a_1018_ = v___x_1050_;
goto v___jp_1010_;
}
v___jp_1051_:
{
if (lean_ptr_tag(v___y_1059_) == 0)
{
lean_object* v_a_1060_; 
v_a_1060_ = lean_ctor_get(v___y_1059_, 0);
lean_inc(v_a_1060_);
lean_dec_ref_known(v___y_1059_, 1);
v___y_1042_ = v___y_1052_;
v___y_1043_ = v___y_1053_;
v___y_1044_ = v___y_1055_;
v___y_1045_ = v___y_1054_;
v___y_1046_ = v___y_1056_;
v___y_1047_ = v___y_1057_;
v___y_1048_ = v___y_1058_;
v_a_1049_ = v_a_1060_;
goto v___jp_1041_;
}
else
{
lean_object* v_a_1061_; 
v_a_1061_ = lean_ctor_get(v___y_1059_, 0);
lean_inc(v_a_1061_);
lean_dec_ref_known(v___y_1059_, 1);
v___y_1032_ = v___y_1052_;
v___y_1033_ = v___y_1053_;
v___y_1034_ = v___y_1055_;
v___y_1035_ = v___y_1054_;
v___y_1036_ = v___y_1056_;
v___y_1037_ = v___y_1057_;
v___y_1038_ = v___y_1058_;
v_a_1039_ = v_a_1061_;
goto v___jp_1031_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___boxed(lean_object* v_cfg_1805_, lean_object* v_trace_1806_, lean_object* v_next_1807_, lean_object* v_goals_1808_, lean_object* v_n_1809_, lean_object* v_curr_1810_, lean_object* v_acc_1811_, lean_object* v_a_1812_, lean_object* v_a_1813_, lean_object* v_a_1814_, lean_object* v_a_1815_, lean_object* v_a_1816_){
_start:
{
lean_object* v_res_1817_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_1805_, v_trace_1806_, v_next_1807_, v_goals_1808_, v_n_1809_, v_curr_1810_, v_acc_1811_, v_a_1812_, v_a_1813_, v_a_1814_, v_a_1815_);
v_res_1817_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1817_, 0, _res.v0);
}
lean_dec(v_a_1815_);
lean_dec_ref(v_a_1814_);
lean_dec(v_a_1813_);
lean_dec_ref(v_a_1812_);
return v_res_1817_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___lam__8(lean_object* v_tail_1818_, lean_object* v_cfg_1819_, lean_object* v_trace_1820_, lean_object* v_next_1821_, lean_object* v_goals_1822_, lean_object* v_n_1823_, lean_object* v_acc_1824_, lean_object* v_r_1825_, lean_object* v___y_1826_, lean_object* v___y_1827_, lean_object* v___y_1828_, lean_object* v___y_1829_){
_start:
{
lean_object* v___x_1831_; lean_object* v___x_1832_; 
v___x_1831_ = l_List_appendTR___redArg(v_r_1825_, v_tail_1818_);
v___x_1832_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___boxed), 12, 7);
lean_closure_set(v___x_1832_, 0, v_cfg_1819_);
lean_closure_set(v___x_1832_, 1, v_trace_1820_);
lean_closure_set(v___x_1832_, 2, v_next_1821_);
lean_closure_set(v___x_1832_, 3, v_goals_1822_);
lean_closure_set(v___x_1832_, 4, v_n_1823_);
lean_closure_set(v___x_1832_, 5, v___x_1831_);
lean_closure_set(v___x_1832_, 6, v_acc_1824_);
return l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__4___redArg(v___x_1832_, v___y_1826_, v___y_1827_, v___y_1828_, v___y_1829_);
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0(lean_object* v_00_u03b1_1835_, lean_object* v_msg_1836_, lean_object* v___y_1837_, lean_object* v___y_1838_, lean_object* v___y_1839_, lean_object* v___y_1840_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v_msg_1836_, v___y_1837_, v___y_1838_, v___y_1839_, v___y_1840_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___boxed(lean_object* v_00_u03b1_1844_, lean_object* v_msg_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_, lean_object* v___y_1850_){
_start:
{
lean_object* v_res_1851_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0(v_00_u03b1_1844_, v_msg_1845_, v___y_1846_, v___y_1847_, v___y_1848_, v___y_1849_);
v_res_1851_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1851_, 0, _res.v0);
}
lean_dec(v___y_1849_);
lean_dec_ref(v___y_1848_);
lean_dec(v___y_1847_);
lean_dec_ref(v___y_1846_);
return v_res_1851_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4(lean_object* v_00_u03b1_1852_, lean_object* v_x_1853_, lean_object* v___y_1854_, lean_object* v___y_1855_, lean_object* v___y_1856_, lean_object* v___y_1857_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4___redArg(v_x_1853_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4___boxed(lean_object* v_00_u03b1_1861_, lean_object* v_x_1862_, lean_object* v___y_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_){
_start:
{
lean_object* v_res_1868_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3_spec__4(v_00_u03b1_1861_, v_x_1862_, v___y_1863_, v___y_1864_, v___y_1865_, v___y_1866_);
v_res_1868_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1868_, 0, _res.v0);
}
lean_dec(v___y_1866_);
lean_dec_ref(v___y_1865_);
lean_dec(v___y_1864_);
lean_dec_ref(v___y_1863_);
lean_dec_ref(v_x_1862_);
return v_res_1868_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6(lean_object* v_mvarId_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_){
_start:
{
return l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___redArg(v_mvarId_1869_, v___y_1871_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___boxed(lean_object* v_mvarId_1877_, lean_object* v___y_1878_, lean_object* v___y_1879_, lean_object* v___y_1880_, lean_object* v___y_1881_, lean_object* v___y_1882_){
_start:
{
lean_object* v_res_1883_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6(v_mvarId_1877_, v___y_1878_, v___y_1879_, v___y_1880_, v___y_1881_);
v_res_1883_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1883_, 0, _res.v0);
}
lean_dec(v___y_1881_);
lean_dec_ref(v___y_1880_);
lean_dec(v___y_1879_);
lean_dec_ref(v___y_1878_);
lean_dec(v_mvarId_1877_);
return v_res_1883_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10(lean_object* v_00_u03b2_1884_, lean_object* v_x_1885_, lean_object* v_x_1886_){
_start:
{
uint8_t v___x_1887_; 
v___x_1887_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10___redArg(v_x_1885_, v_x_1886_);
return v___x_1887_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10___boxed(lean_object* v_00_u03b2_1888_, lean_object* v_x_1889_, lean_object* v_x_1890_){
_start:
{
uint8_t v_res_1891_; lean_object* v_r_1892_; 
v_res_1891_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10(v_00_u03b2_1888_, v_x_1889_, v_x_1890_);
lean_dec(v_x_1890_);
lean_dec_ref(v_x_1889_);
v_r_1892_ = lean_box(v_res_1891_);
return v_r_1892_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12(lean_object* v_00_u03b2_1893_, lean_object* v_x_1894_, size_t v_x_1895_, lean_object* v_x_1896_){
_start:
{
uint8_t v___x_1897_; 
v___x_1897_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12___redArg(v_x_1894_, v_x_1895_, v_x_1896_);
return v___x_1897_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12___boxed(lean_object* v_00_u03b2_1898_, lean_object* v_x_1899_, lean_object* v_x_1900_, lean_object* v_x_1901_){
_start:
{
size_t v_x_72207__boxed_1902_; uint8_t v_res_1903_; lean_object* v_r_1904_; 
v_x_72207__boxed_1902_ = lean_unbox_usize(v_x_1900_);
lean_dec(v_x_1900_);
v_res_1903_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12(v_00_u03b2_1898_, v_x_1899_, v_x_72207__boxed_1902_, v_x_1901_);
lean_dec(v_x_1901_);
lean_dec_ref(v_x_1899_);
v_r_1904_ = lean_box(v_res_1903_);
return v_r_1904_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15(lean_object* v_00_u03b2_1905_, lean_object* v_keys_1906_, lean_object* v_vals_1907_, lean_object* v_heq_1908_, lean_object* v_k_1909_, uint8_t v_miss_1910_, size_t v_i_1911_){
_start:
{
uint8_t v___x_1912_; 
v___x_1912_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15___redArg(v_keys_1906_, v_k_1909_, v_miss_1910_, v_i_1911_);
return v___x_1912_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15___boxed(lean_object* v_00_u03b2_1913_, lean_object* v_keys_1914_, lean_object* v_vals_1915_, lean_object* v_heq_1916_, lean_object* v_k_1917_, lean_object* v_miss_1918_, lean_object* v_i_1919_){
_start:
{
uint8_t v_miss_boxed_1920_; size_t v_i_boxed_1921_; uint8_t v_res_1922_; lean_object* v_r_1923_; 
v_miss_boxed_1920_ = lean_unbox(v_miss_1918_);
v_i_boxed_1921_ = lean_unbox_usize(v_i_1919_);
lean_dec(v_i_1919_);
v_res_1922_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6_spec__10_spec__12_spec__15(v_00_u03b2_1913_, v_keys_1914_, v_vals_1915_, v_heq_1916_, v_k_1917_, v_miss_boxed_1920_, v_i_boxed_1921_);
lean_dec(v_k_1917_);
lean_dec_ref(v_vals_1915_);
lean_dec_ref(v_keys_1914_);
v_r_1923_ = lean_box(v_res_1922_);
return v_r_1923_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__0(lean_object* v_cfg_1924_, lean_object* v_trace_1925_, lean_object* v_next_1926_, lean_object* v_orig_1927_, lean_object* v_g_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_, lean_object* v___y_1932_){
_start:
{
lean_object* v_maxDepth_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; 
v_maxDepth_1934_ = lean_ctor_get(v_cfg_1924_, 0);
lean_inc(v_maxDepth_1934_);
v___x_1935_ = lean_box(0);
v___x_1936_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1936_, 0, v_g_1928_);
lean_ctor_set(v___x_1936_, 1, v___x_1935_);
return l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_1924_, v_trace_1925_, v_next_1926_, v_orig_1927_, v_maxDepth_1934_, v___x_1936_, v___x_1935_, v___y_1929_, v___y_1930_, v___y_1931_, v___y_1932_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__0___boxed(lean_object* v_cfg_1939_, lean_object* v_trace_1940_, lean_object* v_next_1941_, lean_object* v_orig_1942_, lean_object* v_g_1943_, lean_object* v___y_1944_, lean_object* v___y_1945_, lean_object* v___y_1946_, lean_object* v___y_1947_, lean_object* v___y_1948_){
_start:
{
lean_object* v_res_1949_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__0(v_cfg_1939_, v_trace_1940_, v_next_1941_, v_orig_1942_, v_g_1943_, v___y_1944_, v___y_1945_, v___y_1946_, v___y_1947_);
v_res_1949_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1949_, 0, _res.v0);
}
lean_dec(v___y_1947_);
lean_dec_ref(v___y_1946_);
lean_dec(v___y_1945_);
lean_dec_ref(v___y_1944_);
return v_res_1949_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__1(lean_object* v_a_1950_, lean_object* v_a_1951_){
_start:
{
if (!lean_is_scalar(v_a_1950_))
{
lean_object* v_head_1953_; lean_object* v_tail_1954_; lean_object* v___x_1956_; uint8_t v_isShared_1957_; uint8_t v_isSharedCheck_1963_; 
v_head_1953_ = lean_ctor_get(v_a_1950_, 0);
v_tail_1954_ = lean_ctor_get(v_a_1950_, 1);
v_isSharedCheck_1963_ = !lean_is_exclusive(v_a_1950_);
if (v_isSharedCheck_1963_ == 0)
{
v___x_1956_ = v_a_1950_;
v_isShared_1957_ = v_isSharedCheck_1963_;
goto v_resetjp_1955_;
}
else
{
lean_inc(v_tail_1954_);
lean_inc(v_head_1953_);
lean_dec(v_a_1950_);
v___x_1956_ = lean_box(0);
v_isShared_1957_ = v_isSharedCheck_1963_;
goto v_resetjp_1955_;
}
v_resetjp_1955_:
{
lean_object* v___x_1958_; lean_object* v___x_1960_; 
v___x_1958_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1958_, 0, v_head_1953_);
if (v_isShared_1957_ == 0)
{
lean_ctor_set(v___x_1956_, 1, v_a_1951_);
lean_ctor_set(v___x_1956_, 0, v___x_1958_);
v___x_1960_ = v___x_1956_;
goto v_reusejp_1959_;
}
else
{
lean_object* v_reuseFailAlloc_1962_; 
v_reuseFailAlloc_1962_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1962_, 0, v___x_1958_);
lean_ctor_set(v_reuseFailAlloc_1962_, 1, v_a_1951_);
v___x_1960_ = v_reuseFailAlloc_1962_;
goto v_reusejp_1959_;
}
v_reusejp_1959_:
{
v_a_1950_ = v_tail_1954_;
v_a_1951_ = v___x_1960_;
goto _start;
}
}
}
else
{
lean_object* v___x_1952_; 
v___x_1952_ = l_List_reverse___redArg(v_a_1951_);
return v___x_1952_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1965_; lean_object* v___x_1966_; 
v___x_1965_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__0));
v___x_1966_ = l_Lean_stringToMessageData(v___x_1965_);
return v___x_1966_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__3(void){
_start:
{
lean_object* v___x_1968_; lean_object* v___x_1969_; 
v___x_1968_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__2));
v___x_1969_ = l_Lean_stringToMessageData(v___x_1968_);
return v___x_1969_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__5(void){
_start:
{
lean_object* v___x_1971_; lean_object* v___x_1972_; 
v___x_1971_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__4));
v___x_1972_ = l_Lean_stringToMessageData(v___x_1971_);
return v___x_1972_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1(lean_object* v_fst_1973_, lean_object* v_snd_1974_, lean_object* v_x_1975_, lean_object* v___y_1976_, lean_object* v___y_1977_, lean_object* v___y_1978_, lean_object* v___y_1979_){
_start:
{
lean_object* v___y_1981_; uint8_t v___y_1982_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds(v_fst_1973_, v___y_1976_, v___y_1977_, v___y_1978_, v___y_1979_);
v___y_1981_ = _res.v0;
v___y_1982_ = _res.v1;
}
if (v___y_1982_ == 0)
{
lean_object* v___y_1983_; uint8_t v___y_1984_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds(v_snd_1974_, v___y_1976_, v___y_1977_, v___y_1978_, v___y_1979_);
v___y_1983_ = _res.v0;
v___y_1984_ = _res.v1;
}
if (v___y_1984_ == 0)
{
lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; uint8_t v_tag_1997_; 
v___x_1985_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__1, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__1_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__1);
v___x_1986_ = lean_box(0);
v___x_1987_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__1(v___y_1981_, v___x_1986_);
v___x_1988_ = l_Lean_MessageData_ofList(v___x_1987_);
v___x_1989_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1989_, 0, v___x_1985_);
lean_ctor_set(v___x_1989_, 1, v___x_1988_);
v___x_1990_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__3, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__3_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__3);
v___x_1991_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1991_, 0, v___x_1989_);
lean_ctor_set(v___x_1991_, 1, v___x_1990_);
v___x_1992_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__5, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__5_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___closed__5);
v___x_1993_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__1(v___y_1983_, v___x_1986_);
v___x_1994_ = l_Lean_MessageData_ofList(v___x_1993_);
v___x_1995_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1995_, 0, v___x_1992_);
lean_ctor_set(v___x_1995_, 1, v___x_1994_);
v___x_1996_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1996_, 0, v___x_1991_);
lean_ctor_set(v___x_1996_, 1, v___x_1995_);
v_tag_1997_ = 0;
struct lean_results_1 _res = {v___x_1996_, v_tag_1997_};
return _res;
}
else
{
uint8_t v_tag_1998_; 
lean_dec(v___y_1981_);
v_tag_1998_ = 1;
struct lean_results_1 _res = {v___y_1983_, v_tag_1998_};
return _res;
}
}
else
{
uint8_t v_tag_1999_; 
lean_dec(v_snd_1974_);
v_tag_1999_ = 1;
struct lean_results_1 _res = {v___y_1981_, v_tag_1999_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___boxed(lean_object* v_fst_2000_, lean_object* v_snd_2001_, lean_object* v_x_2002_, lean_object* v___y_2003_, lean_object* v___y_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_, lean_object* v___y_2007_){
_start:
{
lean_object* v_res_2008_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1(v_fst_2000_, v_snd_2001_, v_x_2002_, v___y_2003_, v___y_2004_, v___y_2005_, v___y_2006_);
v_res_2008_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2008_, 0, _res.v0);
}
lean_dec(v___y_2006_);
lean_dec_ref(v___y_2005_);
lean_dec(v___y_2004_);
lean_dec_ref(v___y_2003_);
lean_dec_ref(v_x_2002_);
return v_res_2008_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__1(void){
_start:
{
lean_object* v___x_2010_; lean_object* v___x_2011_; 
v___x_2010_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__0));
v___x_2011_ = l_Lean_stringToMessageData(v___x_2010_);
return v___x_2011_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__3(void){
_start:
{
lean_object* v___x_2013_; lean_object* v___x_2014_; 
v___x_2013_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__2));
v___x_2014_ = l_Lean_stringToMessageData(v___x_2013_);
return v___x_2014_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2(lean_object* v_fst_2015_, lean_object* v___x_2016_, lean_object* v_x_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_, lean_object* v___y_2020_, lean_object* v___y_2021_){
_start:
{
lean_object* v___y_2023_; uint8_t v___y_2024_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds(v_fst_2015_, v___y_2018_, v___y_2019_, v___y_2020_, v___y_2021_);
v___y_2023_ = _res.v0;
v___y_2024_ = _res.v1;
}
if (v___y_2024_ == 0)
{
lean_object* v___y_2025_; uint8_t v___y_2026_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_ppMVarIds(v___x_2016_, v___y_2018_, v___y_2019_, v___y_2020_, v___y_2021_);
v___y_2025_ = _res.v0;
v___y_2026_ = _res.v1;
}
if (v___y_2026_ == 0)
{
lean_object* v___x_2027_; lean_object* v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; uint8_t v_tag_2037_; 
v___x_2027_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__1, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__1_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__1);
v___x_2028_ = lean_box(0);
v___x_2029_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__1(v___y_2023_, v___x_2028_);
v___x_2030_ = l_Lean_MessageData_ofList(v___x_2029_);
v___x_2031_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2031_, 0, v___x_2027_);
lean_ctor_set(v___x_2031_, 1, v___x_2030_);
v___x_2032_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__3, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__3_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___closed__3);
v___x_2033_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2033_, 0, v___x_2031_);
lean_ctor_set(v___x_2033_, 1, v___x_2032_);
v___x_2034_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__1(v___y_2025_, v___x_2028_);
v___x_2035_ = l_Lean_MessageData_ofList(v___x_2034_);
v___x_2036_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2036_, 0, v___x_2033_);
lean_ctor_set(v___x_2036_, 1, v___x_2035_);
v_tag_2037_ = 0;
struct lean_results_1 _res = {v___x_2036_, v_tag_2037_};
return _res;
}
else
{
uint8_t v_tag_2038_; 
lean_dec(v___y_2023_);
v_tag_2038_ = 1;
struct lean_results_1 _res = {v___y_2025_, v_tag_2038_};
return _res;
}
}
else
{
uint8_t v_tag_2039_; 
lean_dec(v___x_2016_);
v_tag_2039_ = 1;
struct lean_results_1 _res = {v___y_2023_, v_tag_2039_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___boxed(lean_object* v_fst_2040_, lean_object* v___x_2041_, lean_object* v_x_2042_, lean_object* v___y_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_, lean_object* v___y_2047_){
_start:
{
lean_object* v_res_2048_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2(v_fst_2040_, v___x_2041_, v_x_2042_, v___y_2043_, v___y_2044_, v___y_2045_, v___y_2046_);
v_res_2048_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2048_, 0, _res.v0);
}
lean_dec(v___y_2046_);
lean_dec_ref(v___y_2045_);
lean_dec(v___y_2044_);
lean_dec_ref(v___y_2043_);
lean_dec_ref(v_x_2042_);
return v_res_2048_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4___redArg(uint8_t v___x_2049_, lean_object* v_x_2050_, lean_object* v_x_2051_, lean_object* v___y_2052_){
_start:
{
if (!lean_is_scalar(v_x_2050_))
{
lean_object* v_head_2055_; lean_object* v_tail_2056_; lean_object* v___x_2058_; uint8_t v_isShared_2059_; uint8_t v_isSharedCheck_2071_; 
v_head_2055_ = lean_ctor_get(v_x_2050_, 0);
v_tail_2056_ = lean_ctor_get(v_x_2050_, 1);
v_isSharedCheck_2071_ = !lean_is_exclusive(v_x_2050_);
if (v_isSharedCheck_2071_ == 0)
{
v___x_2058_ = v_x_2050_;
v_isShared_2059_ = v_isSharedCheck_2071_;
goto v_resetjp_2057_;
}
else
{
lean_inc(v_tail_2056_);
lean_inc(v_head_2055_);
lean_dec(v_x_2050_);
v___x_2058_ = lean_box(0);
v_isShared_2059_ = v_isSharedCheck_2071_;
goto v_resetjp_2057_;
}
v_resetjp_2057_:
{
lean_object* v___y_2066_; uint8_t v___y_2067_; uint8_t v___x_2068_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___redArg(v_head_2055_, v___y_2052_);
v___y_2066_ = _res.v0;
v___y_2067_ = _res.v1;
}
v___x_2068_ = lean_unbox(v___y_2066_);
lean_dec(v___y_2066_);
if (v___x_2068_ == 0)
{
goto v___jp_2060_;
}
else
{
if (v___x_2049_ == 0)
{
lean_del_object(v___x_2058_);
lean_dec(v_head_2055_);
v_x_2050_ = v_tail_2056_;
goto _start;
}
else
{
goto v___jp_2060_;
}
}
v___jp_2060_:
{
lean_object* v___x_2062_; 
if (v_isShared_2059_ == 0)
{
lean_ctor_set(v___x_2058_, 1, v_x_2051_);
v___x_2062_ = v___x_2058_;
goto v_reusejp_2061_;
}
else
{
lean_object* v_reuseFailAlloc_2065_; 
v_reuseFailAlloc_2065_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2065_, 0, v_head_2055_);
lean_ctor_set(v_reuseFailAlloc_2065_, 1, v_x_2051_);
v___x_2062_ = v_reuseFailAlloc_2065_;
goto v_reusejp_2061_;
}
v_reusejp_2061_:
{
v_x_2050_ = v_tail_2056_;
v_x_2051_ = v___x_2062_;
goto _start;
}
}
}
}
else
{
uint8_t v_tag_2054_; 
v_tag_2054_ = 0;
struct lean_results_1 _res = {v_x_2051_, v_tag_2054_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4___redArg___boxed(lean_object* v___x_2072_, lean_object* v_x_2073_, lean_object* v_x_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_){
_start:
{
uint8_t v___x_44993__boxed_2077_; lean_object* v_res_2078_; 
v___x_44993__boxed_2077_ = lean_unbox(v___x_2072_);
{
struct lean_results_1 _res = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4___redArg(v___x_44993__boxed_2077_, v_x_2073_, v_x_2074_, v___y_2075_);
v_res_2078_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2078_, 0, _res.v0);
}
lean_dec(v___y_2075_);
return v_res_2078_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__3(lean_object* v_a_2079_, lean_object* v_a_2080_){
_start:
{
if (!lean_is_scalar(v_a_2079_))
{
lean_object* v_head_2082_; lean_object* v_tail_2083_; lean_object* v___x_2084_; 
v_head_2082_ = lean_ctor_get(v_a_2079_, 0);
lean_inc(v_head_2082_);
v_tail_2083_ = lean_ctor_get(v_a_2079_, 1);
lean_inc(v_tail_2083_);
lean_dec_ref_known(v_a_2079_, 2);
v___x_2084_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_2080_, v_head_2082_);
v_a_2079_ = v_tail_2083_;
v_a_2080_ = v___x_2084_;
goto _start;
}
else
{
lean_object* v___x_2081_; 
v___x_2081_ = lean_array_to_list(v_a_2080_);
return v___x_2081_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_List_BasicAux_0__List_partitionM_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__0(lean_object* v_goals_2086_, lean_object* v_a_2087_, lean_object* v_a_2088_, lean_object* v_a_2089_, lean_object* v___y_2090_, lean_object* v___y_2091_, lean_object* v___y_2092_, lean_object* v___y_2093_){
_start:
{
if (!lean_is_scalar(v_a_2087_))
{
lean_object* v_head_2099_; lean_object* v_tail_2100_; lean_object* v___y_2101_; uint8_t v___y_2102_; 
v_head_2099_ = lean_ctor_get(v_a_2087_, 0);
lean_inc_n(v_head_2099_, 2);
v_tail_2100_ = lean_ctor_get(v_a_2087_, 1);
lean_inc(v_tail_2100_);
lean_dec_ref_known(v_a_2087_, 2);
lean_inc(v_goals_2086_);
{
struct lean_results_1 _res = l_Lean_MVarId_isIndependentOf(v_goals_2086_, v_head_2099_, v___y_2090_, v___y_2091_, v___y_2092_, v___y_2093_);
v___y_2101_ = _res.v0;
v___y_2102_ = _res.v1;
}
if (v___y_2102_ == 0)
{
uint8_t v___x_2103_; 
v___x_2103_ = lean_unbox(v___y_2101_);
lean_dec(v___y_2101_);
if (v___x_2103_ == 0)
{
lean_object* v___x_2104_; 
v___x_2104_ = lean_array_push(v_a_2089_, v_head_2099_);
v_a_2087_ = v_tail_2100_;
v_a_2089_ = v___x_2104_;
goto _start;
}
else
{
lean_object* v___x_2107_; 
v___x_2107_ = lean_array_push(v_a_2088_, v_head_2099_);
v_a_2087_ = v_tail_2100_;
v_a_2088_ = v___x_2107_;
goto _start;
}
}
else
{
uint8_t v_tag_2110_; 
lean_dec(v_tail_2100_);
lean_dec(v_head_2099_);
lean_dec_ref(v_a_2089_);
lean_dec_ref(v_a_2088_);
lean_dec(v_goals_2086_);
v_tag_2110_ = 1;
struct lean_results_1 _res = {v___y_2101_, v_tag_2110_};
return _res;
}
}
else
{
lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; uint8_t v_tag_2098_; 
lean_dec(v_goals_2086_);
v___x_2095_ = lean_array_to_list(v_a_2088_);
v___x_2096_ = lean_array_to_list(v_a_2089_);
v___x_2097_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2097_, 0, v___x_2095_);
lean_ctor_set(v___x_2097_, 1, v___x_2096_);
v_tag_2098_ = 0;
struct lean_results_1 _res = {v___x_2097_, v_tag_2098_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_BasicAux_0__List_partitionM_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__0___boxed(lean_object* v_goals_2111_, lean_object* v_a_2112_, lean_object* v_a_2113_, lean_object* v_a_2114_, lean_object* v___y_2115_, lean_object* v___y_2116_, lean_object* v___y_2117_, lean_object* v___y_2118_, lean_object* v___y_2119_){
_start:
{
lean_object* v_res_2120_; 
{
struct lean_results_1 _res = l___private_Init_Data_List_BasicAux_0__List_partitionM_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__0(v_goals_2111_, v_a_2112_, v_a_2113_, v_a_2114_, v___y_2115_, v___y_2116_, v___y_2117_, v___y_2118_);
v_res_2120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2120_, 0, _res.v0);
}
lean_dec(v___y_2118_);
lean_dec_ref(v___y_2117_);
lean_dec(v___y_2116_);
lean_dec_ref(v___y_2115_);
return v_res_2120_;
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__3___redArg(lean_object* v_a_2121_, lean_object* v_a_2122_){
_start:
{
if (!lean_is_scalar(v_a_2121_))
{
lean_object* v_head_2124_; 
v_head_2124_ = lean_ctor_get(v_a_2121_, 0);
if (lean_obj_tag(v_head_2124_) == 0)
{
lean_object* v_tail_2125_; lean_object* v_val_2126_; lean_object* v___x_2127_; 
lean_inc_ref(v_head_2124_);
v_tail_2125_ = lean_ctor_get(v_a_2121_, 1);
lean_inc(v_tail_2125_);
lean_dec_ref_known(v_a_2121_, 2);
v_val_2126_ = lean_ctor_get(v_head_2124_, 0);
lean_inc(v_val_2126_);
lean_dec_ref_known(v_head_2124_, 1);
v___x_2127_ = lean_array_push(v_a_2122_, v_val_2126_);
v_a_2121_ = v_tail_2125_;
v_a_2122_ = v___x_2127_;
goto _start;
}
else
{
lean_object* v_tail_2129_; 
v_tail_2129_ = lean_ctor_get(v_a_2121_, 1);
lean_inc(v_tail_2129_);
lean_dec_ref_known(v_a_2121_, 2);
v_a_2121_ = v_tail_2129_;
goto _start;
}
}
else
{
lean_object* v___x_2123_; 
v___x_2123_ = lean_array_to_list(v_a_2122_);
return v___x_2123_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2___redArg(lean_object* v_f_2131_, lean_object* v_x_2132_, lean_object* v_x_2133_, lean_object* v___y_2134_, lean_object* v___y_2135_, lean_object* v___y_2136_, lean_object* v___y_2137_){
_start:
{
if (!lean_is_scalar(v_x_2132_))
{
lean_object* v_head_2141_; lean_object* v_tail_2142_; lean_object* v___x_2144_; uint8_t v_isShared_2145_; uint8_t v_isSharedCheck_2180_; 
v_head_2141_ = lean_ctor_get(v_x_2132_, 0);
v_tail_2142_ = lean_ctor_get(v_x_2132_, 1);
v_isSharedCheck_2180_ = !lean_is_exclusive(v_x_2132_);
if (v_isSharedCheck_2180_ == 0)
{
v___x_2144_ = v_x_2132_;
v_isShared_2145_ = v_isSharedCheck_2180_;
goto v_resetjp_2143_;
}
else
{
lean_inc(v_tail_2142_);
lean_inc(v_head_2141_);
lean_dec(v_x_2132_);
v___x_2144_ = lean_box(0);
v_isShared_2145_ = v_isSharedCheck_2180_;
goto v_resetjp_2143_;
}
v_resetjp_2143_:
{
lean_object* v_a_2147_; lean_object* v___y_2153_; uint8_t v___y_2154_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_2135_, v___y_2137_);
v___y_2153_ = _res.v0;
v___y_2154_ = _res.v1;
}
if (v___y_2154_ == 0)
{
lean_object* v___x_2155_; 
lean_inc_ref(v_f_2131_);
lean_inc(v___y_2137_);
lean_inc_ref(v___y_2136_);
lean_inc(v___y_2135_);
lean_inc_ref(v___y_2134_);
lean_inc(v_head_2141_);
v___x_2155_ = lean_apply_6(v_f_2131_, v_head_2141_, v___y_2134_, v___y_2135_, v___y_2136_, v___y_2137_, lean_box(0));
if (lean_ptr_tag(v___x_2155_) == 0)
{
lean_object* v_a_2156_; lean_object* v___x_2158_; uint8_t v_isShared_2159_; uint8_t v_isSharedCheck_2163_; 
lean_dec(v___y_2153_);
lean_dec(v_head_2141_);
v_a_2156_ = lean_ctor_get(v___x_2155_, 0);
v_isSharedCheck_2163_ = !lean_is_exclusive(v___x_2155_);
if (v_isSharedCheck_2163_ == 0)
{
v___x_2158_ = v___x_2155_;
v_isShared_2159_ = v_isSharedCheck_2163_;
goto v_resetjp_2157_;
}
else
{
lean_inc(v_a_2156_);
lean_dec(v___x_2155_);
v___x_2158_ = lean_box(0);
v_isShared_2159_ = v_isSharedCheck_2163_;
goto v_resetjp_2157_;
}
v_resetjp_2157_:
{
lean_object* v___x_2161_; 
if (v_isShared_2159_ == 0)
{
lean_ctor_set_tag(v___x_2158_, 1);
v___x_2161_ = v___x_2158_;
goto v_reusejp_2160_;
}
else
{
lean_object* v_reuseFailAlloc_2162_; 
v_reuseFailAlloc_2162_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2162_, 0, v_a_2156_);
v___x_2161_ = v_reuseFailAlloc_2162_;
goto v_reusejp_2160_;
}
v_reusejp_2160_:
{
v_a_2147_ = v___x_2161_;
goto v___jp_2146_;
}
}
}
else
{
lean_object* v_a_2164_; lean_object* v___x_2166_; uint8_t v_isShared_2167_; uint8_t v_isSharedCheck_2178_; 
v_a_2164_ = lean_ctor_get(v___x_2155_, 0);
v_isSharedCheck_2178_ = !lean_is_exclusive(v___x_2155_);
if (v_isSharedCheck_2178_ == 0)
{
v___x_2166_ = v___x_2155_;
v_isShared_2167_ = v_isSharedCheck_2178_;
goto v_resetjp_2165_;
}
else
{
lean_inc(v_a_2164_);
lean_dec(v___x_2155_);
v___x_2166_ = lean_box(0);
v_isShared_2167_ = v_isSharedCheck_2178_;
goto v_resetjp_2165_;
}
v_resetjp_2165_:
{
uint8_t v___x_2168_; 
v___x_2168_ = l_Lean_Exception_isInterrupt(v_a_2164_);
if (v___x_2168_ == 0)
{
uint8_t v___x_2169_; 
lean_inc(v_a_2164_);
v___x_2169_ = l_Lean_Exception_isRuntime(v_a_2164_);
if (v___x_2169_ == 0)
{
lean_object* v___y_2170_; uint8_t v___y_2171_; 
lean_dec(v_a_2164_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_2153_, v___y_2135_, v___y_2137_);
v___y_2170_ = _res.v0;
v___y_2171_ = _res.v1;
}
if (v___y_2171_ == 0)
{
lean_object* v___x_2173_; 
lean_dec(v___y_2170_);
if (v_isShared_2167_ == 0)
{
lean_ctor_set_tag(v___x_2166_, 0);
lean_ctor_set(v___x_2166_, 0, v_head_2141_);
v___x_2173_ = v___x_2166_;
goto v_reusejp_2172_;
}
else
{
lean_object* v_reuseFailAlloc_2174_; 
v_reuseFailAlloc_2174_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2174_, 0, v_head_2141_);
v___x_2173_ = v_reuseFailAlloc_2174_;
goto v_reusejp_2172_;
}
v_reusejp_2172_:
{
v_a_2147_ = v___x_2173_;
goto v___jp_2146_;
}
}
else
{
uint8_t v_tag_2175_; 
lean_del_object(v___x_2166_);
lean_del_object(v___x_2144_);
lean_dec(v_tail_2142_);
lean_dec(v_head_2141_);
lean_dec(v_x_2133_);
lean_dec_ref(v_f_2131_);
v_tag_2175_ = 1;
struct lean_results_1 _res = {v___y_2170_, v_tag_2175_};
return _res;
}
}
else
{
uint8_t v_tag_2176_; 
lean_del_object(v___x_2166_);
lean_dec(v___y_2153_);
lean_del_object(v___x_2144_);
lean_dec(v_tail_2142_);
lean_dec(v_head_2141_);
lean_dec(v_x_2133_);
lean_dec_ref(v_f_2131_);
v_tag_2176_ = 1;
struct lean_results_1 _res = {v_a_2164_, v_tag_2176_};
return _res;
}
}
else
{
uint8_t v_tag_2177_; 
lean_del_object(v___x_2166_);
lean_dec(v___y_2153_);
lean_del_object(v___x_2144_);
lean_dec(v_tail_2142_);
lean_dec(v_head_2141_);
lean_dec(v_x_2133_);
lean_dec_ref(v_f_2131_);
v_tag_2177_ = 1;
struct lean_results_1 _res = {v_a_2164_, v_tag_2177_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2179_; 
lean_del_object(v___x_2144_);
lean_dec(v_tail_2142_);
lean_dec(v_head_2141_);
lean_dec(v_x_2133_);
lean_dec_ref(v_f_2131_);
v_tag_2179_ = 1;
struct lean_results_1 _res = {v___y_2153_, v_tag_2179_};
return _res;
}
v___jp_2146_:
{
lean_object* v___x_2149_; 
if (v_isShared_2145_ == 0)
{
lean_ctor_set(v___x_2144_, 1, v_x_2133_);
lean_ctor_set(v___x_2144_, 0, v_a_2147_);
v___x_2149_ = v___x_2144_;
goto v_reusejp_2148_;
}
else
{
lean_object* v_reuseFailAlloc_2152_; 
v_reuseFailAlloc_2152_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2152_, 0, v_a_2147_);
lean_ctor_set(v_reuseFailAlloc_2152_, 1, v_x_2133_);
v___x_2149_ = v_reuseFailAlloc_2152_;
goto v_reusejp_2148_;
}
v_reusejp_2148_:
{
v_x_2132_ = v_tail_2142_;
v_x_2133_ = v___x_2149_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_2139_; uint8_t v_tag_2140_; 
lean_dec_ref(v_f_2131_);
v___x_2139_ = l_List_reverse___redArg(v_x_2133_);
v_tag_2140_ = 0;
struct lean_results_1 _res = {v___x_2139_, v_tag_2140_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2___redArg___boxed(lean_object* v_f_2181_, lean_object* v_x_2182_, lean_object* v_x_2183_, lean_object* v___y_2184_, lean_object* v___y_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_){
_start:
{
lean_object* v_res_2189_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2___redArg(v_f_2181_, v_x_2182_, v_x_2183_, v___y_2184_, v___y_2185_, v___y_2186_, v___y_2187_);
v_res_2189_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2189_, 0, _res.v0);
}
lean_dec(v___y_2187_);
lean_dec_ref(v___y_2186_);
lean_dec(v___y_2185_);
lean_dec_ref(v___y_2184_);
return v_res_2189_;
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__4___redArg(lean_object* v_a_2190_, lean_object* v_a_2191_){
_start:
{
if (!lean_is_scalar(v_a_2190_))
{
lean_object* v_head_2193_; 
v_head_2193_ = lean_ctor_get(v_a_2190_, 0);
if (lean_obj_tag(v_head_2193_) == 1)
{
lean_object* v_tail_2194_; lean_object* v_val_2195_; lean_object* v___x_2196_; 
lean_inc_ref(v_head_2193_);
v_tail_2194_ = lean_ctor_get(v_a_2190_, 1);
lean_inc(v_tail_2194_);
lean_dec_ref_known(v_a_2190_, 2);
v_val_2195_ = lean_ctor_get(v_head_2193_, 0);
lean_inc(v_val_2195_);
lean_dec_ref_known(v_head_2193_, 1);
v___x_2196_ = lean_array_push(v_a_2191_, v_val_2195_);
v_a_2190_ = v_tail_2194_;
v_a_2191_ = v___x_2196_;
goto _start;
}
else
{
lean_object* v_tail_2198_; 
v_tail_2198_ = lean_ctor_get(v_a_2190_, 1);
lean_inc(v_tail_2198_);
lean_dec_ref_known(v_a_2190_, 2);
v_a_2190_ = v_tail_2198_;
goto _start;
}
}
else
{
lean_object* v___x_2192_; 
v___x_2192_ = lean_array_to_list(v_a_2191_);
return v___x_2192_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___redArg(lean_object* v_L_2200_, lean_object* v_f_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_, lean_object* v___y_2204_, lean_object* v___y_2205_){
_start:
{
lean_object* v___x_2207_; lean_object* v___y_2208_; uint8_t v___y_2209_; 
v___x_2207_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2___redArg(v_f_2201_, v_L_2200_, v___x_2207_, v___y_2202_, v___y_2203_, v___y_2204_, v___y_2205_);
v___y_2208_ = _res.v0;
v___y_2209_ = _res.v1;
}
if (v___y_2209_ == 0)
{
lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; uint8_t v_tag_2214_; 
v___x_2210_ = ((lean_object*)(l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___redArg___lam__3___closed__0));
lean_inc(v___y_2208_);
v___x_2211_ = l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__3___redArg(v___y_2208_, v___x_2210_);
v___x_2212_ = l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__4___redArg(v___y_2208_, v___x_2210_);
v___x_2213_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2213_, 0, v___x_2211_);
lean_ctor_set(v___x_2213_, 1, v___x_2212_);
v_tag_2214_ = 0;
struct lean_results_1 _res = {v___x_2213_, v_tag_2214_};
return _res;
}
else
{
uint8_t v_tag_2215_; 
v_tag_2215_ = 1;
struct lean_results_1 _res = {v___y_2208_, v_tag_2215_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___redArg___boxed(lean_object* v_L_2216_, lean_object* v_f_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_, lean_object* v___y_2222_){
_start:
{
lean_object* v_res_2223_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___redArg(v_L_2216_, v_f_2217_, v___y_2218_, v___y_2219_, v___y_2220_, v___y_2221_);
v_res_2223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2223_, 0, _res.v0);
}
lean_dec(v___y_2221_);
lean_dec_ref(v___y_2220_);
lean_dec(v___y_2219_);
lean_dec_ref(v___y_2218_);
return v_res_2223_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(uint8_t v___x_2224_, uint8_t v___x_2225_, lean_object* v_x_2226_, lean_object* v_x_2227_, lean_object* v___y_2228_){
_start:
{
if (!lean_is_scalar(v_x_2226_))
{
lean_object* v_head_2231_; lean_object* v_tail_2232_; lean_object* v___x_2234_; uint8_t v_isShared_2235_; uint8_t v_isSharedCheck_2248_; 
v_head_2231_ = lean_ctor_get(v_x_2226_, 0);
v_tail_2232_ = lean_ctor_get(v_x_2226_, 1);
v_isSharedCheck_2248_ = !lean_is_exclusive(v_x_2226_);
if (v_isSharedCheck_2248_ == 0)
{
v___x_2234_ = v_x_2226_;
v_isShared_2235_ = v_isSharedCheck_2248_;
goto v_resetjp_2233_;
}
else
{
lean_inc(v_tail_2232_);
lean_inc(v_head_2231_);
lean_dec(v_x_2226_);
v___x_2234_ = lean_box(0);
v_isShared_2235_ = v_isSharedCheck_2248_;
goto v_resetjp_2233_;
}
v_resetjp_2233_:
{
uint8_t v_a_2237_; lean_object* v___y_2245_; uint8_t v___y_2246_; uint8_t v___x_2247_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__6___redArg(v_head_2231_, v___y_2228_);
v___y_2245_ = _res.v0;
v___y_2246_ = _res.v1;
}
v___x_2247_ = lean_unbox(v___y_2245_);
lean_dec(v___y_2245_);
if (v___x_2247_ == 0)
{
v_a_2237_ = v___x_2224_;
goto v___jp_2236_;
}
else
{
v_a_2237_ = v___x_2225_;
goto v___jp_2236_;
}
v___jp_2236_:
{
if (v_a_2237_ == 0)
{
lean_del_object(v___x_2234_);
lean_dec(v_head_2231_);
v_x_2226_ = v_tail_2232_;
goto _start;
}
else
{
lean_object* v___x_2241_; 
if (v_isShared_2235_ == 0)
{
lean_ctor_set(v___x_2234_, 1, v_x_2227_);
v___x_2241_ = v___x_2234_;
goto v_reusejp_2240_;
}
else
{
lean_object* v_reuseFailAlloc_2244_; 
v_reuseFailAlloc_2244_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2244_, 0, v_head_2231_);
lean_ctor_set(v_reuseFailAlloc_2244_, 1, v_x_2227_);
v___x_2241_ = v_reuseFailAlloc_2244_;
goto v_reusejp_2240_;
}
v_reusejp_2240_:
{
v_x_2226_ = v_tail_2232_;
v_x_2227_ = v___x_2241_;
goto _start;
}
}
}
}
}
else
{
uint8_t v_tag_2230_; 
v_tag_2230_ = 0;
struct lean_results_1 _res = {v_x_2227_, v_tag_2230_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg___boxed(lean_object* v___x_2249_, lean_object* v___x_2250_, lean_object* v_x_2251_, lean_object* v_x_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_){
_start:
{
uint8_t v___x_45325__boxed_2255_; uint8_t v___x_45326__boxed_2256_; lean_object* v_res_2257_; 
v___x_45325__boxed_2255_ = lean_unbox(v___x_2249_);
v___x_45326__boxed_2256_ = lean_unbox(v___x_2250_);
{
struct lean_results_1 _res = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(v___x_45325__boxed_2255_, v___x_45326__boxed_2256_, v_x_2251_, v_x_2252_, v___y_2253_);
v_res_2257_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2257_, 0, _res.v0);
}
lean_dec(v___y_2253_);
return v_res_2257_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2(void){
_start:
{
lean_object* v___x_2261_; lean_object* v___x_2262_; 
v___x_2261_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__1));
v___x_2262_ = l_Lean_stringToMessageData(v___x_2261_);
return v___x_2262_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(lean_object* v_cfg_2263_, lean_object* v_trace_2264_, lean_object* v_next_2265_, lean_object* v_orig_2266_, lean_object* v_goals_2267_, lean_object* v_remaining_2268_, lean_object* v_a_2269_, lean_object* v_a_2270_, lean_object* v_a_2271_, lean_object* v_a_2272_){
_start:
{
lean_object* v___f_2274_; lean_object* v___x_2275_; lean_object* v___y_2276_; uint8_t v___y_2277_; 
lean_inc(v_orig_2266_);
lean_inc_ref(v_next_2265_);
lean_inc(v_trace_2264_);
lean_inc_ref(v_cfg_2263_);
v___f_2274_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__0___boxed), 10, 4);
lean_closure_set(v___f_2274_, 0, v_cfg_2263_);
lean_closure_set(v___f_2274_, 1, v_trace_2264_);
lean_closure_set(v___f_2274_, 2, v_next_2265_);
lean_closure_set(v___f_2274_, 3, v_orig_2266_);
v___x_2275_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__0));
lean_inc(v_remaining_2268_);
lean_inc(v_goals_2267_);
{
struct lean_results_1 _res = l___private_Init_Data_List_BasicAux_0__List_partitionM_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__0(v_goals_2267_, v_remaining_2268_, v___x_2275_, v___x_2275_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v___y_2276_ = _res.v0;
v___y_2277_ = _res.v1;
}
if (v___y_2277_ == 0)
{
lean_object* v_fst_2278_; lean_object* v_snd_2279_; lean_object* v___x_2281_; uint8_t v_isShared_2282_; uint8_t v_isSharedCheck_2815_; 
v_fst_2278_ = lean_ctor_get(v___y_2276_, 0);
v_snd_2279_ = lean_ctor_get(v___y_2276_, 1);
v_isSharedCheck_2815_ = !lean_is_exclusive(v___y_2276_);
if (v_isSharedCheck_2815_ == 0)
{
v___x_2281_ = v___y_2276_;
v_isShared_2282_ = v_isSharedCheck_2815_;
goto v_resetjp_2280_;
}
else
{
lean_inc(v_snd_2279_);
lean_inc(v_fst_2278_);
lean_dec(v___y_2276_);
v___x_2281_ = lean_box(0);
v_isShared_2282_ = v_isSharedCheck_2815_;
goto v_resetjp_2280_;
}
v_resetjp_2280_:
{
uint8_t v___x_2283_; 
v___x_2283_ = l_List_isEmpty___redArg(v_fst_2278_);
if (v___x_2283_ == 0)
{
lean_object* v_toCold_2284_; lean_object* v_options_2285_; uint8_t v_hasTrace_2286_; 
lean_dec(v_remaining_2268_);
v_toCold_2284_ = lean_ctor_get(v_a_2271_, 0);
v_options_2285_ = lean_ctor_get(v_toCold_2284_, 2);
v_hasTrace_2286_ = lean_ctor_get_uint8(v_options_2285_, sizeof(void*)*1);
if (v_hasTrace_2286_ == 0)
{
lean_object* v___y_2287_; uint8_t v___y_2288_; 
lean_del_object(v___x_2281_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___redArg(v_fst_2278_, v___f_2274_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v___y_2287_ = _res.v0;
v___y_2288_ = _res.v1;
}
if (v___y_2288_ == 0)
{
lean_object* v_fst_2289_; lean_object* v_snd_2290_; lean_object* v___x_2291_; lean_object* v_a_2293_; lean_object* v___x_2297_; lean_object* v___y_2298_; uint8_t v___y_2299_; 
v_fst_2289_ = lean_ctor_get(v___y_2287_, 0);
lean_inc(v_fst_2289_);
v_snd_2290_ = lean_ctor_get(v___y_2287_, 1);
lean_inc(v_snd_2290_);
lean_dec(v___y_2287_);
v___x_2291_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__3(v_snd_2290_, v___x_2275_);
v___x_2297_ = lean_box(0);
{
struct lean_results_1 _res = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4___redArg(v___x_2283_, v_goals_2267_, v___x_2297_, v_a_2270_);
v___y_2298_ = _res.v0;
v___y_2299_ = _res.v1;
}
if (v___y_2299_ == 0)
{
uint8_t v_commitIndependentGoals_2300_; lean_object* v___x_2301_; lean_object* v___x_2302_; 
v_commitIndependentGoals_2300_ = lean_ctor_get_uint8(v_cfg_2263_, sizeof(void*)*4);
v___x_2301_ = l_List_reverse___redArg(v___y_2298_);
lean_inc(v___x_2291_);
v___x_2302_ = l_List_appendTR___redArg(v___x_2301_, v___x_2291_);
if (v_commitIndependentGoals_2300_ == 0)
{
goto v___jp_2303_;
}
else
{
uint8_t v___x_2312_; 
v___x_2312_ = l_List_isEmpty___redArg(v___x_2291_);
if (v___x_2312_ == 0)
{
lean_object* v___y_2313_; uint8_t v___y_2314_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v_a_2270_, v_a_2272_);
v___y_2313_ = _res.v0;
v___y_2314_ = _res.v1;
}
if (v___y_2314_ == 0)
{
lean_object* v___y_2315_; uint8_t v___y_2316_; 
lean_inc(v_snd_2279_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2263_, v_trace_2264_, v_next_2265_, v_orig_2266_, v___x_2302_, v_snd_2279_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v___y_2315_ = _res.v0;
v___y_2316_ = _res.v1;
}
if (v___y_2316_ == 0)
{
lean_dec(v___y_2313_);
lean_dec(v_snd_2279_);
v_a_2293_ = v___y_2315_;
goto v___jp_2292_;
}
else
{
uint8_t v___x_2317_; 
v___x_2317_ = l_Lean_Exception_isInterrupt(v___y_2315_);
if (v___x_2317_ == 0)
{
uint8_t v___x_2318_; 
lean_inc(v___y_2315_);
v___x_2318_ = l_Lean_Exception_isRuntime(v___y_2315_);
if (v___x_2318_ == 0)
{
lean_object* v___y_2319_; uint8_t v___y_2320_; 
lean_dec(v___y_2315_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_2313_, v_a_2270_, v_a_2272_);
v___y_2319_ = _res.v0;
v___y_2320_ = _res.v1;
}
if (v___y_2320_ == 0)
{
lean_dec(v___y_2319_);
v_a_2293_ = v_snd_2279_;
goto v___jp_2292_;
}
else
{
uint8_t v_tag_2321_; 
lean_dec(v___x_2291_);
lean_dec(v_fst_2289_);
lean_dec(v_snd_2279_);
v_tag_2321_ = 1;
struct lean_results_1 _res = {v___y_2319_, v_tag_2321_};
return _res;
}
}
else
{
lean_dec(v___y_2313_);
lean_dec(v___x_2291_);
lean_dec(v_fst_2289_);
lean_dec(v_snd_2279_);
struct lean_results_1 _res = {v___y_2315_, v___y_2316_};
return _res;
}
}
else
{
lean_dec(v___y_2313_);
lean_dec(v___x_2291_);
lean_dec(v_fst_2289_);
lean_dec(v_snd_2279_);
struct lean_results_1 _res = {v___y_2315_, v___y_2316_};
return _res;
}
}
}
else
{
uint8_t v_tag_2322_; 
lean_dec(v___x_2302_);
lean_dec(v___x_2291_);
lean_dec(v_fst_2289_);
lean_dec(v_snd_2279_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec(v_trace_2264_);
lean_dec_ref(v_cfg_2263_);
v_tag_2322_ = 1;
struct lean_results_1 _res = {v___y_2313_, v_tag_2322_};
return _res;
}
}
else
{
goto v___jp_2303_;
}
}
v___jp_2303_:
{
uint8_t v___x_2304_; 
v___x_2304_ = l_List_isEmpty___redArg(v_fst_2289_);
lean_dec(v_fst_2289_);
if (v___x_2304_ == 0)
{
lean_object* v___x_2305_; 
lean_dec(v___x_2302_);
lean_dec(v___x_2291_);
lean_dec(v_snd_2279_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec(v_trace_2264_);
lean_dec_ref(v_cfg_2263_);
v___x_2305_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2);
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v___x_2305_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
}
else
{
lean_object* v___y_2308_; uint8_t v___y_2309_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2263_, v_trace_2264_, v_next_2265_, v_orig_2266_, v___x_2302_, v_snd_2279_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v___y_2308_ = _res.v0;
v___y_2309_ = _res.v1;
}
if (v___y_2309_ == 0)
{
lean_object* v___x_2310_; uint8_t v_tag_2311_; 
v___x_2310_ = l_List_appendTR___redArg(v___x_2291_, v___y_2308_);
v_tag_2311_ = 0;
struct lean_results_1 _res = {v___x_2310_, v_tag_2311_};
return _res;
}
else
{
lean_dec(v___x_2291_);
struct lean_results_1 _res = {v___y_2308_, v___y_2309_};
return _res;
}
}
}
}
else
{
lean_dec(v___x_2291_);
lean_dec(v_fst_2289_);
lean_dec(v_snd_2279_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec(v_trace_2264_);
lean_dec_ref(v_cfg_2263_);
struct lean_results_1 _res = {v___y_2298_, v___y_2299_};
return _res;
}
v___jp_2292_:
{
lean_object* v___x_2294_; lean_object* v___x_2295_; uint8_t v_tag_2296_; 
v___x_2294_ = l_List_appendTR___redArg(v___x_2291_, v_fst_2289_);
v___x_2295_ = l_List_appendTR___redArg(v___x_2294_, v_a_2293_);
v_tag_2296_ = 0;
struct lean_results_1 _res = {v___x_2295_, v_tag_2296_};
return _res;
}
}
else
{
uint8_t v_tag_2323_; 
lean_dec(v_snd_2279_);
lean_dec(v_goals_2267_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec(v_trace_2264_);
lean_dec_ref(v_cfg_2263_);
v_tag_2323_ = 1;
struct lean_results_1 _res = {v___y_2287_, v_tag_2323_};
return _res;
}
}
else
{
lean_object* v_inheritedTraceOptions_2324_; lean_object* v___f_2325_; lean_object* v___x_2326_; lean_object* v___x_2327_; lean_object* v___x_2328_; uint8_t v___x_2329_; lean_object* v___y_2331_; lean_object* v___y_2332_; lean_object* v_a_2333_; lean_object* v___y_2346_; lean_object* v___y_2347_; lean_object* v_a_2348_; lean_object* v___y_2351_; lean_object* v___y_2352_; lean_object* v___y_2353_; lean_object* v___y_2354_; lean_object* v_a_2355_; lean_object* v___y_2359_; lean_object* v___y_2360_; lean_object* v_a_2361_; lean_object* v___y_2364_; lean_object* v___y_2365_; lean_object* v___y_2366_; lean_object* v___y_2370_; lean_object* v___y_2371_; lean_object* v___y_2372_; lean_object* v___y_2373_; uint8_t v___y_2374_; lean_object* v___y_2375_; lean_object* v_a_2376_; lean_object* v___y_2386_; lean_object* v___y_2387_; lean_object* v___y_2388_; lean_object* v___y_2389_; uint8_t v___y_2390_; lean_object* v___y_2391_; lean_object* v_a_2392_; lean_object* v___y_2395_; lean_object* v___y_2396_; lean_object* v___y_2397_; lean_object* v___y_2398_; uint8_t v___y_2399_; lean_object* v___y_2400_; lean_object* v_a_2401_; lean_object* v___y_2404_; lean_object* v___y_2405_; lean_object* v___y_2406_; lean_object* v___y_2407_; lean_object* v___y_2408_; uint8_t v___y_2409_; lean_object* v___y_2410_; lean_object* v___y_2411_; lean_object* v___y_2412_; lean_object* v___y_2421_; lean_object* v___y_2422_; lean_object* v___y_2423_; lean_object* v___y_2424_; lean_object* v___y_2425_; uint8_t v___y_2426_; lean_object* v___y_2427_; lean_object* v___y_2428_; lean_object* v_a_2429_; lean_object* v___y_2433_; lean_object* v___y_2434_; lean_object* v___y_2435_; lean_object* v___y_2436_; uint8_t v___y_2437_; lean_object* v___y_2438_; lean_object* v___y_2439_; uint8_t v___y_2440_; lean_object* v___y_2459_; lean_object* v___y_2460_; lean_object* v___y_2461_; lean_object* v___y_2462_; lean_object* v___y_2463_; lean_object* v___y_2471_; lean_object* v___y_2472_; lean_object* v_a_2473_; lean_object* v___y_2487_; lean_object* v___y_2488_; lean_object* v_a_2489_; lean_object* v___y_2492_; lean_object* v___y_2493_; lean_object* v_a_2494_; lean_object* v___y_2497_; lean_object* v___y_2498_; lean_object* v___y_2499_; lean_object* v___y_2500_; lean_object* v_a_2501_; lean_object* v___y_2505_; lean_object* v___y_2506_; lean_object* v___y_2507_; lean_object* v___y_2511_; lean_object* v___y_2512_; lean_object* v___y_2513_; lean_object* v___y_2514_; lean_object* v___y_2515_; lean_object* v___y_2523_; lean_object* v___y_2524_; uint8_t v___y_2525_; lean_object* v___y_2526_; lean_object* v___y_2527_; lean_object* v___y_2528_; lean_object* v_a_2529_; lean_object* v___y_2542_; uint8_t v___y_2543_; lean_object* v___y_2544_; lean_object* v___y_2545_; lean_object* v___y_2546_; lean_object* v___y_2547_; lean_object* v_a_2548_; lean_object* v___y_2551_; uint8_t v___y_2552_; lean_object* v___y_2553_; lean_object* v___y_2554_; lean_object* v___y_2555_; lean_object* v___y_2556_; lean_object* v_a_2557_; lean_object* v___y_2560_; lean_object* v___y_2561_; lean_object* v___y_2562_; uint8_t v___y_2563_; lean_object* v___y_2564_; lean_object* v___y_2565_; lean_object* v___y_2566_; lean_object* v___y_2567_; lean_object* v_a_2568_; lean_object* v___y_2572_; lean_object* v___y_2573_; lean_object* v___y_2574_; lean_object* v___y_2575_; uint8_t v___y_2576_; lean_object* v___y_2577_; lean_object* v___y_2578_; lean_object* v___y_2579_; lean_object* v___y_2580_; lean_object* v___y_2589_; lean_object* v___y_2590_; lean_object* v___y_2591_; uint8_t v___y_2592_; lean_object* v___y_2593_; lean_object* v___y_2594_; lean_object* v___y_2595_; 
v_inheritedTraceOptions_2324_ = lean_ctor_get(v_toCold_2284_, 11);
lean_inc(v_snd_2279_);
lean_inc(v_fst_2278_);
v___f_2325_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__1___boxed), 8, 2);
lean_closure_set(v___f_2325_, 0, v_fst_2278_);
lean_closure_set(v___f_2325_, 1, v_snd_2279_);
v___x_2326_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__8));
v___x_2327_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run___closed__7));
lean_inc(v_trace_2264_);
v___x_2328_ = l_Lean_Name_append(v___x_2327_, v_trace_2264_);
v___x_2329_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2324_, v_options_2285_, v___x_2328_);
lean_dec(v___x_2328_);
if (v___x_2329_ == 0)
{
lean_object* v___x_2667_; uint8_t v___x_2668_; 
v___x_2667_ = l_Lean_trace_profiler;
v___x_2668_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_2285_, v___x_2667_);
if (v___x_2668_ == 0)
{
lean_object* v___y_2669_; uint8_t v___y_2670_; 
lean_dec_ref(v___f_2325_);
lean_del_object(v___x_2281_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___redArg(v_fst_2278_, v___f_2274_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v___y_2669_ = _res.v0;
v___y_2670_ = _res.v1;
}
if (v___y_2670_ == 0)
{
lean_object* v_fst_2671_; lean_object* v_snd_2672_; lean_object* v___x_2674_; uint8_t v_isShared_2675_; uint8_t v_isSharedCheck_2809_; 
v_fst_2671_ = lean_ctor_get(v___y_2669_, 0);
v_snd_2672_ = lean_ctor_get(v___y_2669_, 1);
v_isSharedCheck_2809_ = !lean_is_exclusive(v___y_2669_);
if (v_isSharedCheck_2809_ == 0)
{
v___x_2674_ = v___y_2669_;
v_isShared_2675_ = v_isSharedCheck_2809_;
goto v_resetjp_2673_;
}
else
{
lean_inc(v_snd_2672_);
lean_inc(v_fst_2671_);
lean_dec(v___y_2669_);
v___x_2674_ = lean_box(0);
v_isShared_2675_ = v_isSharedCheck_2809_;
goto v_resetjp_2673_;
}
v_resetjp_2673_:
{
lean_object* v___x_2676_; lean_object* v_a_2678_; lean_object* v___x_2682_; 
v___x_2676_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__3(v_snd_2672_, v___x_2275_);
v___x_2682_ = lean_box(0);
if (v___x_2329_ == 0)
{
lean_object* v___y_2683_; uint8_t v___y_2684_; 
lean_del_object(v___x_2674_);
{
struct lean_results_1 _res = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(v_hasTrace_2286_, v___x_2283_, v_goals_2267_, v___x_2682_, v_a_2270_);
v___y_2683_ = _res.v0;
v___y_2684_ = _res.v1;
}
if (v___y_2684_ == 0)
{
uint8_t v_commitIndependentGoals_2685_; lean_object* v___x_2686_; lean_object* v___x_2687_; 
v_commitIndependentGoals_2685_ = lean_ctor_get_uint8(v_cfg_2263_, sizeof(void*)*4);
v___x_2686_ = l_List_reverse___redArg(v___y_2683_);
lean_inc(v___x_2676_);
v___x_2687_ = l_List_appendTR___redArg(v___x_2686_, v___x_2676_);
if (v_commitIndependentGoals_2685_ == 0)
{
goto v___jp_2688_;
}
else
{
uint8_t v___x_2697_; 
v___x_2697_ = l_List_isEmpty___redArg(v___x_2676_);
if (v___x_2697_ == 0)
{
lean_object* v___y_2698_; uint8_t v___y_2699_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v_a_2270_, v_a_2272_);
v___y_2698_ = _res.v0;
v___y_2699_ = _res.v1;
}
if (v___y_2699_ == 0)
{
lean_object* v___y_2700_; uint8_t v___y_2701_; 
lean_inc(v_snd_2279_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2263_, v_trace_2264_, v_next_2265_, v_orig_2266_, v___x_2687_, v_snd_2279_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v___y_2700_ = _res.v0;
v___y_2701_ = _res.v1;
}
if (v___y_2701_ == 0)
{
lean_dec(v___y_2698_);
lean_dec(v_snd_2279_);
v_a_2678_ = v___y_2700_;
goto v___jp_2677_;
}
else
{
uint8_t v___x_2702_; 
v___x_2702_ = l_Lean_Exception_isInterrupt(v___y_2700_);
if (v___x_2702_ == 0)
{
uint8_t v___x_2703_; 
lean_inc(v___y_2700_);
v___x_2703_ = l_Lean_Exception_isRuntime(v___y_2700_);
if (v___x_2703_ == 0)
{
lean_object* v___y_2704_; uint8_t v___y_2705_; 
lean_dec(v___y_2700_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_2698_, v_a_2270_, v_a_2272_);
v___y_2704_ = _res.v0;
v___y_2705_ = _res.v1;
}
if (v___y_2705_ == 0)
{
lean_dec(v___y_2704_);
v_a_2678_ = v_snd_2279_;
goto v___jp_2677_;
}
else
{
uint8_t v_tag_2706_; 
lean_dec(v___x_2676_);
lean_dec(v_fst_2671_);
lean_dec(v_snd_2279_);
v_tag_2706_ = 1;
struct lean_results_1 _res = {v___y_2704_, v_tag_2706_};
return _res;
}
}
else
{
lean_dec(v___y_2698_);
lean_dec(v___x_2676_);
lean_dec(v_fst_2671_);
lean_dec(v_snd_2279_);
struct lean_results_1 _res = {v___y_2700_, v___y_2701_};
return _res;
}
}
else
{
lean_dec(v___y_2698_);
lean_dec(v___x_2676_);
lean_dec(v_fst_2671_);
lean_dec(v_snd_2279_);
struct lean_results_1 _res = {v___y_2700_, v___y_2701_};
return _res;
}
}
}
else
{
uint8_t v_tag_2707_; 
lean_dec(v___x_2687_);
lean_dec(v___x_2676_);
lean_dec(v_fst_2671_);
lean_dec(v_snd_2279_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec(v_trace_2264_);
lean_dec_ref(v_cfg_2263_);
v_tag_2707_ = 1;
struct lean_results_1 _res = {v___y_2698_, v_tag_2707_};
return _res;
}
}
else
{
goto v___jp_2688_;
}
}
v___jp_2688_:
{
uint8_t v___x_2689_; 
v___x_2689_ = l_List_isEmpty___redArg(v_fst_2671_);
lean_dec(v_fst_2671_);
if (v___x_2689_ == 0)
{
lean_object* v___x_2690_; 
lean_dec(v___x_2687_);
lean_dec(v___x_2676_);
lean_dec(v_snd_2279_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec(v_trace_2264_);
lean_dec_ref(v_cfg_2263_);
v___x_2690_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2);
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v___x_2690_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
}
else
{
lean_object* v___y_2693_; uint8_t v___y_2694_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2263_, v_trace_2264_, v_next_2265_, v_orig_2266_, v___x_2687_, v_snd_2279_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v___y_2693_ = _res.v0;
v___y_2694_ = _res.v1;
}
if (v___y_2694_ == 0)
{
lean_object* v___x_2695_; uint8_t v_tag_2696_; 
v___x_2695_ = l_List_appendTR___redArg(v___x_2676_, v___y_2693_);
v_tag_2696_ = 0;
struct lean_results_1 _res = {v___x_2695_, v_tag_2696_};
return _res;
}
else
{
lean_dec(v___x_2676_);
struct lean_results_1 _res = {v___y_2693_, v___y_2694_};
return _res;
}
}
}
}
else
{
lean_dec(v___x_2676_);
lean_dec(v_fst_2671_);
lean_dec(v_snd_2279_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec(v_trace_2264_);
lean_dec_ref(v_cfg_2263_);
struct lean_results_1 _res = {v___y_2683_, v___y_2684_};
return _res;
}
}
else
{
lean_object* v___f_2708_; lean_object* v___y_2709_; uint8_t v___y_2710_; 
lean_inc(v___x_2676_);
lean_inc(v_fst_2671_);
v___f_2708_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___boxed), 8, 2);
lean_closure_set(v___f_2708_, 0, v_fst_2671_);
lean_closure_set(v___f_2708_, 1, v___x_2676_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_2272_);
v___y_2709_ = _res.v0;
v___y_2710_ = _res.v1;
}
if (v___y_2710_ == 0)
{
lean_object* v___x_2711_; uint8_t v___x_2712_; 
v___x_2711_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2712_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_2285_, v___x_2711_);
if (v___x_2712_ == 0)
{
lean_object* v___x_2713_; lean_object* v_a_2715_; lean_object* v_a_2731_; lean_object* v_a_2734_; lean_object* v_a_2738_; lean_object* v___y_2740_; uint8_t v___y_2741_; 
v___x_2713_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(v_hasTrace_2286_, v___x_2283_, v_goals_2267_, v___x_2682_, v_a_2270_);
v___y_2740_ = _res.v0;
v___y_2741_ = _res.v1;
}
if (v___y_2741_ == 0)
{
uint8_t v_commitIndependentGoals_2742_; lean_object* v___x_2743_; lean_object* v___x_2744_; 
v_commitIndependentGoals_2742_ = lean_ctor_get_uint8(v_cfg_2263_, sizeof(void*)*4);
v___x_2743_ = l_List_reverse___redArg(v___y_2740_);
lean_inc(v___x_2676_);
v___x_2744_ = l_List_appendTR___redArg(v___x_2743_, v___x_2676_);
if (v_commitIndependentGoals_2742_ == 0)
{
goto v___jp_2745_;
}
else
{
uint8_t v___x_2753_; 
v___x_2753_ = l_List_isEmpty___redArg(v___x_2676_);
if (v___x_2753_ == 0)
{
lean_object* v___y_2754_; uint8_t v___y_2755_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v_a_2270_, v_a_2272_);
v___y_2754_ = _res.v0;
v___y_2755_ = _res.v1;
}
if (v___y_2755_ == 0)
{
lean_object* v___y_2756_; uint8_t v___y_2757_; 
lean_inc(v_snd_2279_);
lean_inc(v_trace_2264_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2263_, v_trace_2264_, v_next_2265_, v_orig_2266_, v___x_2744_, v_snd_2279_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v___y_2756_ = _res.v0;
v___y_2757_ = _res.v1;
}
if (v___y_2757_ == 0)
{
lean_dec(v___y_2754_);
lean_dec(v_snd_2279_);
v_a_2734_ = v___y_2756_;
goto v___jp_2733_;
}
else
{
uint8_t v___x_2758_; 
v___x_2758_ = l_Lean_Exception_isInterrupt(v___y_2756_);
if (v___x_2758_ == 0)
{
uint8_t v___x_2759_; 
lean_inc(v___y_2756_);
v___x_2759_ = l_Lean_Exception_isRuntime(v___y_2756_);
if (v___x_2759_ == 0)
{
lean_object* v___y_2760_; uint8_t v___y_2761_; 
lean_dec(v___y_2756_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_2754_, v_a_2270_, v_a_2272_);
v___y_2760_ = _res.v0;
v___y_2761_ = _res.v1;
}
if (v___y_2761_ == 0)
{
lean_dec(v___y_2760_);
v_a_2734_ = v_snd_2279_;
goto v___jp_2733_;
}
else
{
lean_dec(v___x_2676_);
lean_dec(v_fst_2671_);
lean_dec(v_snd_2279_);
v_a_2738_ = v___y_2760_;
goto v___jp_2737_;
}
}
else
{
lean_dec(v___y_2754_);
lean_dec(v___x_2676_);
lean_dec(v_fst_2671_);
lean_dec(v_snd_2279_);
v_a_2738_ = v___y_2756_;
goto v___jp_2737_;
}
}
else
{
lean_dec(v___y_2754_);
lean_dec(v___x_2676_);
lean_dec(v_fst_2671_);
lean_dec(v_snd_2279_);
v_a_2738_ = v___y_2756_;
goto v___jp_2737_;
}
}
}
else
{
lean_dec(v___x_2744_);
lean_dec(v___x_2676_);
lean_dec(v_fst_2671_);
lean_dec(v_snd_2279_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec_ref(v_cfg_2263_);
v_a_2738_ = v___y_2754_;
goto v___jp_2737_;
}
}
else
{
goto v___jp_2745_;
}
}
v___jp_2745_:
{
uint8_t v___x_2746_; 
v___x_2746_ = l_List_isEmpty___redArg(v_fst_2671_);
lean_dec(v_fst_2671_);
if (v___x_2746_ == 0)
{
lean_object* v___x_2747_; lean_object* v___y_2748_; uint8_t v___y_2749_; 
lean_dec(v___x_2744_);
lean_dec(v___x_2676_);
lean_dec(v_snd_2279_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec_ref(v_cfg_2263_);
v___x_2747_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v___x_2747_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v___y_2748_ = _res.v0;
v___y_2749_ = _res.v1;
}
if (v___y_2749_ == 0)
{
v_a_2731_ = v___y_2748_;
goto v___jp_2730_;
}
else
{
v_a_2738_ = v___y_2748_;
goto v___jp_2737_;
}
}
else
{
lean_object* v___y_2750_; uint8_t v___y_2751_; 
lean_inc(v_trace_2264_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2263_, v_trace_2264_, v_next_2265_, v_orig_2266_, v___x_2744_, v_snd_2279_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v___y_2750_ = _res.v0;
v___y_2751_ = _res.v1;
}
if (v___y_2751_ == 0)
{
lean_object* v___x_2752_; 
v___x_2752_ = l_List_appendTR___redArg(v___x_2676_, v___y_2750_);
v_a_2731_ = v___x_2752_;
goto v___jp_2730_;
}
else
{
lean_dec(v___x_2676_);
v_a_2738_ = v___y_2750_;
goto v___jp_2737_;
}
}
}
}
else
{
lean_dec(v___x_2676_);
lean_dec(v_fst_2671_);
lean_dec(v_snd_2279_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec_ref(v_cfg_2263_);
v_a_2738_ = v___y_2740_;
goto v___jp_2737_;
}
v___jp_2714_:
{
lean_object* v___x_2716_; double v___x_2717_; double v___x_2718_; double v___x_2719_; double v___x_2720_; double v___x_2721_; lean_object* v___x_2722_; lean_object* v___x_2723_; lean_object* v___x_2725_; 
v___x_2716_ = lean_io_mono_nanos_now();
v___x_2717_ = lean_float_of_nat(v___x_2713_);
lean_dec(v___x_2713_);
v___x_2718_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2719_ = lean_float_div(v___x_2717_, v___x_2718_);
v___x_2720_ = lean_float_of_nat(v___x_2716_);
lean_dec(v___x_2716_);
v___x_2721_ = lean_float_div(v___x_2720_, v___x_2718_);
v___x_2722_ = lean_box_float(v___x_2719_);
v___x_2723_ = lean_box_float(v___x_2721_);
if (v_isShared_2675_ == 0)
{
lean_ctor_set(v___x_2674_, 1, v___x_2723_);
lean_ctor_set(v___x_2674_, 0, v___x_2722_);
v___x_2725_ = v___x_2674_;
goto v_reusejp_2724_;
}
else
{
lean_object* v_reuseFailAlloc_2729_; 
v_reuseFailAlloc_2729_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2729_, 0, v___x_2722_);
lean_ctor_set(v_reuseFailAlloc_2729_, 1, v___x_2723_);
v___x_2725_ = v_reuseFailAlloc_2729_;
goto v_reusejp_2724_;
}
v_reusejp_2724_:
{
lean_object* v___x_2726_; 
v___x_2726_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2726_, 0, v_a_2715_);
lean_ctor_set(v___x_2726_, 1, v___x_2725_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_2264_, v_hasTrace_2286_, v___x_2326_, v_options_2285_, v___x_2329_, v___y_2709_, v___f_2708_, v___x_2726_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
}
}
v___jp_2730_:
{
lean_object* v___x_2732_; 
v___x_2732_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2732_, 0, v_a_2731_);
v_a_2715_ = v___x_2732_;
goto v___jp_2714_;
}
v___jp_2733_:
{
lean_object* v___x_2735_; lean_object* v___x_2736_; 
v___x_2735_ = l_List_appendTR___redArg(v___x_2676_, v_fst_2671_);
v___x_2736_ = l_List_appendTR___redArg(v___x_2735_, v_a_2734_);
v_a_2731_ = v___x_2736_;
goto v___jp_2730_;
}
v___jp_2737_:
{
lean_object* v___x_2739_; 
v___x_2739_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2739_, 0, v_a_2738_);
v_a_2715_ = v___x_2739_;
goto v___jp_2714_;
}
}
else
{
lean_object* v___x_2762_; lean_object* v_a_2764_; lean_object* v_a_2777_; lean_object* v_a_2780_; lean_object* v_a_2784_; lean_object* v___y_2786_; uint8_t v___y_2787_; 
v___x_2762_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(v_hasTrace_2286_, v___x_2283_, v_goals_2267_, v___x_2682_, v_a_2270_);
v___y_2786_ = _res.v0;
v___y_2787_ = _res.v1;
}
if (v___y_2787_ == 0)
{
uint8_t v_commitIndependentGoals_2788_; lean_object* v___x_2789_; lean_object* v___x_2790_; 
v_commitIndependentGoals_2788_ = lean_ctor_get_uint8(v_cfg_2263_, sizeof(void*)*4);
v___x_2789_ = l_List_reverse___redArg(v___y_2786_);
lean_inc(v___x_2676_);
v___x_2790_ = l_List_appendTR___redArg(v___x_2789_, v___x_2676_);
if (v_commitIndependentGoals_2788_ == 0)
{
goto v___jp_2791_;
}
else
{
uint8_t v___x_2799_; 
v___x_2799_ = l_List_isEmpty___redArg(v___x_2676_);
if (v___x_2799_ == 0)
{
lean_object* v___y_2800_; uint8_t v___y_2801_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v_a_2270_, v_a_2272_);
v___y_2800_ = _res.v0;
v___y_2801_ = _res.v1;
}
if (v___y_2801_ == 0)
{
lean_object* v___y_2802_; uint8_t v___y_2803_; 
lean_inc(v_snd_2279_);
lean_inc(v_trace_2264_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2263_, v_trace_2264_, v_next_2265_, v_orig_2266_, v___x_2790_, v_snd_2279_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v___y_2802_ = _res.v0;
v___y_2803_ = _res.v1;
}
if (v___y_2803_ == 0)
{
lean_dec(v___y_2800_);
lean_dec(v_snd_2279_);
v_a_2780_ = v___y_2802_;
goto v___jp_2779_;
}
else
{
uint8_t v___x_2804_; 
v___x_2804_ = l_Lean_Exception_isInterrupt(v___y_2802_);
if (v___x_2804_ == 0)
{
uint8_t v___x_2805_; 
lean_inc(v___y_2802_);
v___x_2805_ = l_Lean_Exception_isRuntime(v___y_2802_);
if (v___x_2805_ == 0)
{
lean_object* v___y_2806_; uint8_t v___y_2807_; 
lean_dec(v___y_2802_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_2800_, v_a_2270_, v_a_2272_);
v___y_2806_ = _res.v0;
v___y_2807_ = _res.v1;
}
if (v___y_2807_ == 0)
{
lean_dec(v___y_2806_);
v_a_2780_ = v_snd_2279_;
goto v___jp_2779_;
}
else
{
lean_dec(v___x_2676_);
lean_dec(v_fst_2671_);
lean_dec(v_snd_2279_);
v_a_2784_ = v___y_2806_;
goto v___jp_2783_;
}
}
else
{
lean_dec(v___y_2800_);
lean_dec(v___x_2676_);
lean_dec(v_fst_2671_);
lean_dec(v_snd_2279_);
v_a_2784_ = v___y_2802_;
goto v___jp_2783_;
}
}
else
{
lean_dec(v___y_2800_);
lean_dec(v___x_2676_);
lean_dec(v_fst_2671_);
lean_dec(v_snd_2279_);
v_a_2784_ = v___y_2802_;
goto v___jp_2783_;
}
}
}
else
{
lean_dec(v___x_2790_);
lean_dec(v___x_2676_);
lean_dec(v_fst_2671_);
lean_dec(v_snd_2279_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec_ref(v_cfg_2263_);
v_a_2784_ = v___y_2800_;
goto v___jp_2783_;
}
}
else
{
goto v___jp_2791_;
}
}
v___jp_2791_:
{
uint8_t v___x_2792_; 
v___x_2792_ = l_List_isEmpty___redArg(v_fst_2671_);
lean_dec(v_fst_2671_);
if (v___x_2792_ == 0)
{
lean_object* v___x_2793_; lean_object* v___y_2794_; uint8_t v___y_2795_; 
lean_dec(v___x_2790_);
lean_dec(v___x_2676_);
lean_dec(v_snd_2279_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec_ref(v_cfg_2263_);
v___x_2793_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v___x_2793_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v___y_2794_ = _res.v0;
v___y_2795_ = _res.v1;
}
if (v___y_2795_ == 0)
{
v_a_2777_ = v___y_2794_;
goto v___jp_2776_;
}
else
{
v_a_2784_ = v___y_2794_;
goto v___jp_2783_;
}
}
else
{
lean_object* v___y_2796_; uint8_t v___y_2797_; 
lean_inc(v_trace_2264_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2263_, v_trace_2264_, v_next_2265_, v_orig_2266_, v___x_2790_, v_snd_2279_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v___y_2796_ = _res.v0;
v___y_2797_ = _res.v1;
}
if (v___y_2797_ == 0)
{
lean_object* v___x_2798_; 
v___x_2798_ = l_List_appendTR___redArg(v___x_2676_, v___y_2796_);
v_a_2777_ = v___x_2798_;
goto v___jp_2776_;
}
else
{
lean_dec(v___x_2676_);
v_a_2784_ = v___y_2796_;
goto v___jp_2783_;
}
}
}
}
else
{
lean_dec(v___x_2676_);
lean_dec(v_fst_2671_);
lean_dec(v_snd_2279_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec_ref(v_cfg_2263_);
v_a_2784_ = v___y_2786_;
goto v___jp_2783_;
}
v___jp_2763_:
{
lean_object* v___x_2765_; double v___x_2766_; double v___x_2767_; lean_object* v___x_2768_; lean_object* v___x_2769_; lean_object* v___x_2771_; 
v___x_2765_ = lean_io_get_num_heartbeats();
v___x_2766_ = lean_float_of_nat(v___x_2762_);
lean_dec(v___x_2762_);
v___x_2767_ = lean_float_of_nat(v___x_2765_);
lean_dec(v___x_2765_);
v___x_2768_ = lean_box_float(v___x_2766_);
v___x_2769_ = lean_box_float(v___x_2767_);
if (v_isShared_2675_ == 0)
{
lean_ctor_set(v___x_2674_, 1, v___x_2769_);
lean_ctor_set(v___x_2674_, 0, v___x_2768_);
v___x_2771_ = v___x_2674_;
goto v_reusejp_2770_;
}
else
{
lean_object* v_reuseFailAlloc_2775_; 
v_reuseFailAlloc_2775_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2775_, 0, v___x_2768_);
lean_ctor_set(v_reuseFailAlloc_2775_, 1, v___x_2769_);
v___x_2771_ = v_reuseFailAlloc_2775_;
goto v_reusejp_2770_;
}
v_reusejp_2770_:
{
lean_object* v___x_2772_; 
v___x_2772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2772_, 0, v_a_2764_);
lean_ctor_set(v___x_2772_, 1, v___x_2771_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_2264_, v_hasTrace_2286_, v___x_2326_, v_options_2285_, v___x_2329_, v___y_2709_, v___f_2708_, v___x_2772_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
}
}
v___jp_2776_:
{
lean_object* v___x_2778_; 
v___x_2778_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2778_, 0, v_a_2777_);
v_a_2764_ = v___x_2778_;
goto v___jp_2763_;
}
v___jp_2779_:
{
lean_object* v___x_2781_; lean_object* v___x_2782_; 
v___x_2781_ = l_List_appendTR___redArg(v___x_2676_, v_fst_2671_);
v___x_2782_ = l_List_appendTR___redArg(v___x_2781_, v_a_2780_);
v_a_2777_ = v___x_2782_;
goto v___jp_2776_;
}
v___jp_2783_:
{
lean_object* v___x_2785_; 
v___x_2785_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2785_, 0, v_a_2784_);
v_a_2764_ = v___x_2785_;
goto v___jp_2763_;
}
}
}
else
{
uint8_t v_tag_2808_; 
lean_dec_ref(v___f_2708_);
lean_dec(v___x_2676_);
lean_del_object(v___x_2674_);
lean_dec(v_fst_2671_);
lean_dec(v_snd_2279_);
lean_dec(v_goals_2267_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec(v_trace_2264_);
lean_dec_ref(v_cfg_2263_);
v_tag_2808_ = 1;
struct lean_results_1 _res = {v___y_2709_, v_tag_2808_};
return _res;
}
}
v___jp_2677_:
{
lean_object* v___x_2679_; lean_object* v___x_2680_; uint8_t v_tag_2681_; 
v___x_2679_ = l_List_appendTR___redArg(v___x_2676_, v_fst_2671_);
v___x_2680_ = l_List_appendTR___redArg(v___x_2679_, v_a_2678_);
v_tag_2681_ = 0;
struct lean_results_1 _res = {v___x_2680_, v_tag_2681_};
return _res;
}
}
}
else
{
uint8_t v_tag_2810_; 
lean_dec(v_snd_2279_);
lean_dec(v_goals_2267_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec(v_trace_2264_);
lean_dec_ref(v_cfg_2263_);
v_tag_2810_ = 1;
struct lean_results_1 _res = {v___y_2669_, v_tag_2810_};
return _res;
}
}
else
{
goto v___jp_2613_;
}
}
else
{
goto v___jp_2613_;
}
v___jp_2330_:
{
lean_object* v___x_2334_; double v___x_2335_; double v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; lean_object* v___x_2340_; 
v___x_2334_ = lean_io_get_num_heartbeats();
v___x_2335_ = lean_float_of_nat(v___y_2332_);
lean_dec(v___y_2332_);
v___x_2336_ = lean_float_of_nat(v___x_2334_);
lean_dec(v___x_2334_);
v___x_2337_ = lean_box_float(v___x_2335_);
v___x_2338_ = lean_box_float(v___x_2336_);
if (v_isShared_2282_ == 0)
{
lean_ctor_set(v___x_2281_, 1, v___x_2338_);
lean_ctor_set(v___x_2281_, 0, v___x_2337_);
v___x_2340_ = v___x_2281_;
goto v_reusejp_2339_;
}
else
{
lean_object* v_reuseFailAlloc_2344_; 
v_reuseFailAlloc_2344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2344_, 0, v___x_2337_);
lean_ctor_set(v_reuseFailAlloc_2344_, 1, v___x_2338_);
v___x_2340_ = v_reuseFailAlloc_2344_;
goto v_reusejp_2339_;
}
v_reusejp_2339_:
{
lean_object* v___x_2341_; 
v___x_2341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2341_, 0, v_a_2333_);
lean_ctor_set(v___x_2341_, 1, v___x_2340_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_2264_, v_hasTrace_2286_, v___x_2326_, v_options_2285_, v___x_2329_, v___y_2331_, v___f_2325_, v___x_2341_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
}
}
v___jp_2345_:
{
lean_object* v___x_2349_; 
v___x_2349_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2349_, 0, v_a_2348_);
v___y_2331_ = v___y_2346_;
v___y_2332_ = v___y_2347_;
v_a_2333_ = v___x_2349_;
goto v___jp_2330_;
}
v___jp_2350_:
{
lean_object* v___x_2356_; lean_object* v___x_2357_; 
v___x_2356_ = l_List_appendTR___redArg(v___y_2353_, v___y_2351_);
v___x_2357_ = l_List_appendTR___redArg(v___x_2356_, v_a_2355_);
v___y_2346_ = v___y_2352_;
v___y_2347_ = v___y_2354_;
v_a_2348_ = v___x_2357_;
goto v___jp_2345_;
}
v___jp_2358_:
{
lean_object* v___x_2362_; 
v___x_2362_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2362_, 0, v_a_2361_);
v___y_2331_ = v___y_2359_;
v___y_2332_ = v___y_2360_;
v_a_2333_ = v___x_2362_;
goto v___jp_2330_;
}
v___jp_2363_:
{
if (lean_ptr_tag(v___y_2366_) == 0)
{
lean_object* v_a_2367_; 
v_a_2367_ = lean_ctor_get(v___y_2366_, 0);
lean_inc(v_a_2367_);
lean_dec_ref_known(v___y_2366_, 1);
v___y_2346_ = v___y_2364_;
v___y_2347_ = v___y_2365_;
v_a_2348_ = v_a_2367_;
goto v___jp_2345_;
}
else
{
lean_object* v_a_2368_; 
v_a_2368_ = lean_ctor_get(v___y_2366_, 0);
lean_inc(v_a_2368_);
lean_dec_ref_known(v___y_2366_, 1);
v___y_2359_ = v___y_2364_;
v___y_2360_ = v___y_2365_;
v_a_2361_ = v_a_2368_;
goto v___jp_2358_;
}
}
v___jp_2369_:
{
lean_object* v___x_2377_; double v___x_2378_; double v___x_2379_; lean_object* v___x_2380_; lean_object* v___x_2381_; lean_object* v___x_2382_; lean_object* v___x_2383_; lean_object* v___x_2384_; 
v___x_2377_ = lean_io_get_num_heartbeats();
v___x_2378_ = lean_float_of_nat(v___y_2373_);
lean_dec(v___y_2373_);
v___x_2379_ = lean_float_of_nat(v___x_2377_);
lean_dec(v___x_2377_);
v___x_2380_ = lean_box_float(v___x_2378_);
v___x_2381_ = lean_box_float(v___x_2379_);
v___x_2382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2382_, 0, v___x_2380_);
lean_ctor_set(v___x_2382_, 1, v___x_2381_);
v___x_2383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2383_, 0, v_a_2376_);
lean_ctor_set(v___x_2383_, 1, v___x_2382_);
lean_inc(v_trace_2264_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_2264_, v_hasTrace_2286_, v___x_2326_, v_options_2285_, v___y_2374_, v___y_2372_, v___y_2370_, v___x_2383_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v___x_2384_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2384_, 0, _res.v0);
}
v___y_2364_ = v___y_2371_;
v___y_2365_ = v___y_2375_;
v___y_2366_ = v___x_2384_;
goto v___jp_2363_;
}
v___jp_2385_:
{
lean_object* v___x_2393_; 
v___x_2393_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2393_, 0, v_a_2392_);
v___y_2370_ = v___y_2386_;
v___y_2371_ = v___y_2388_;
v___y_2372_ = v___y_2387_;
v___y_2373_ = v___y_2389_;
v___y_2374_ = v___y_2390_;
v___y_2375_ = v___y_2391_;
v_a_2376_ = v___x_2393_;
goto v___jp_2369_;
}
v___jp_2394_:
{
lean_object* v___x_2402_; 
v___x_2402_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2402_, 0, v_a_2401_);
v___y_2370_ = v___y_2395_;
v___y_2371_ = v___y_2397_;
v___y_2372_ = v___y_2396_;
v___y_2373_ = v___y_2398_;
v___y_2374_ = v___y_2399_;
v___y_2375_ = v___y_2400_;
v_a_2376_ = v___x_2402_;
goto v___jp_2369_;
}
v___jp_2403_:
{
uint8_t v___x_2413_; 
v___x_2413_ = l_List_isEmpty___redArg(v___y_2405_);
lean_dec(v___y_2405_);
if (v___x_2413_ == 0)
{
lean_object* v___x_2414_; lean_object* v___y_2415_; uint8_t v___y_2416_; 
lean_dec(v___y_2412_);
lean_dec(v___y_2410_);
lean_dec(v_snd_2279_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec_ref(v_cfg_2263_);
v___x_2414_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v___x_2414_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v___y_2415_ = _res.v0;
v___y_2416_ = _res.v1;
}
if (v___y_2416_ == 0)
{
v___y_2395_ = v___y_2404_;
v___y_2396_ = v___y_2407_;
v___y_2397_ = v___y_2406_;
v___y_2398_ = v___y_2408_;
v___y_2399_ = v___y_2409_;
v___y_2400_ = v___y_2411_;
v_a_2401_ = v___y_2415_;
goto v___jp_2394_;
}
else
{
v___y_2386_ = v___y_2404_;
v___y_2387_ = v___y_2407_;
v___y_2388_ = v___y_2406_;
v___y_2389_ = v___y_2408_;
v___y_2390_ = v___y_2409_;
v___y_2391_ = v___y_2411_;
v_a_2392_ = v___y_2415_;
goto v___jp_2385_;
}
}
else
{
lean_object* v___y_2417_; uint8_t v___y_2418_; 
lean_inc(v_trace_2264_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2263_, v_trace_2264_, v_next_2265_, v_orig_2266_, v___y_2412_, v_snd_2279_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v___y_2417_ = _res.v0;
v___y_2418_ = _res.v1;
}
if (v___y_2418_ == 0)
{
lean_object* v___x_2419_; 
v___x_2419_ = l_List_appendTR___redArg(v___y_2410_, v___y_2417_);
v___y_2395_ = v___y_2404_;
v___y_2396_ = v___y_2407_;
v___y_2397_ = v___y_2406_;
v___y_2398_ = v___y_2408_;
v___y_2399_ = v___y_2409_;
v___y_2400_ = v___y_2411_;
v_a_2401_ = v___x_2419_;
goto v___jp_2394_;
}
else
{
lean_dec(v___y_2410_);
v___y_2386_ = v___y_2404_;
v___y_2387_ = v___y_2407_;
v___y_2388_ = v___y_2406_;
v___y_2389_ = v___y_2408_;
v___y_2390_ = v___y_2409_;
v___y_2391_ = v___y_2411_;
v_a_2392_ = v___y_2417_;
goto v___jp_2385_;
}
}
}
v___jp_2420_:
{
lean_object* v___x_2430_; lean_object* v___x_2431_; 
v___x_2430_ = l_List_appendTR___redArg(v___y_2427_, v___y_2422_);
v___x_2431_ = l_List_appendTR___redArg(v___x_2430_, v_a_2429_);
v___y_2395_ = v___y_2421_;
v___y_2396_ = v___y_2424_;
v___y_2397_ = v___y_2423_;
v___y_2398_ = v___y_2425_;
v___y_2399_ = v___y_2426_;
v___y_2400_ = v___y_2428_;
v_a_2401_ = v___x_2431_;
goto v___jp_2394_;
}
v___jp_2432_:
{
lean_object* v___y_2441_; uint8_t v___y_2442_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_2272_);
v___y_2441_ = _res.v0;
v___y_2442_ = _res.v1;
}
if (v___y_2442_ == 0)
{
lean_object* v___x_2443_; lean_object* v___y_2444_; uint8_t v___y_2445_; 
v___x_2443_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(v___y_2440_, v___x_2283_, v_goals_2267_, v___y_2435_, v_a_2270_);
v___y_2444_ = _res.v0;
v___y_2445_ = _res.v1;
}
if (v___y_2445_ == 0)
{
uint8_t v_commitIndependentGoals_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; 
v_commitIndependentGoals_2446_ = lean_ctor_get_uint8(v_cfg_2263_, sizeof(void*)*4);
v___x_2447_ = l_List_reverse___redArg(v___y_2444_);
lean_inc(v___y_2438_);
v___x_2448_ = l_List_appendTR___redArg(v___x_2447_, v___y_2438_);
if (v_commitIndependentGoals_2446_ == 0)
{
v___y_2404_ = v___y_2433_;
v___y_2405_ = v___y_2434_;
v___y_2406_ = v___y_2436_;
v___y_2407_ = v___y_2441_;
v___y_2408_ = v___x_2443_;
v___y_2409_ = v___y_2437_;
v___y_2410_ = v___y_2438_;
v___y_2411_ = v___y_2439_;
v___y_2412_ = v___x_2448_;
goto v___jp_2403_;
}
else
{
uint8_t v___x_2449_; 
v___x_2449_ = l_List_isEmpty___redArg(v___y_2438_);
if (v___x_2449_ == 0)
{
lean_object* v___y_2450_; uint8_t v___y_2451_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v_a_2270_, v_a_2272_);
v___y_2450_ = _res.v0;
v___y_2451_ = _res.v1;
}
if (v___y_2451_ == 0)
{
lean_object* v___y_2452_; uint8_t v___y_2453_; 
lean_inc(v_snd_2279_);
lean_inc(v_trace_2264_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2263_, v_trace_2264_, v_next_2265_, v_orig_2266_, v___x_2448_, v_snd_2279_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v___y_2452_ = _res.v0;
v___y_2453_ = _res.v1;
}
if (v___y_2453_ == 0)
{
lean_dec(v___y_2450_);
lean_dec(v_snd_2279_);
v___y_2421_ = v___y_2433_;
v___y_2422_ = v___y_2434_;
v___y_2423_ = v___y_2436_;
v___y_2424_ = v___y_2441_;
v___y_2425_ = v___x_2443_;
v___y_2426_ = v___y_2437_;
v___y_2427_ = v___y_2438_;
v___y_2428_ = v___y_2439_;
v_a_2429_ = v___y_2452_;
goto v___jp_2420_;
}
else
{
uint8_t v___x_2454_; 
v___x_2454_ = l_Lean_Exception_isInterrupt(v___y_2452_);
if (v___x_2454_ == 0)
{
uint8_t v___x_2455_; 
lean_inc(v___y_2452_);
v___x_2455_ = l_Lean_Exception_isRuntime(v___y_2452_);
if (v___x_2455_ == 0)
{
lean_object* v___y_2456_; uint8_t v___y_2457_; 
lean_dec(v___y_2452_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_2450_, v_a_2270_, v_a_2272_);
v___y_2456_ = _res.v0;
v___y_2457_ = _res.v1;
}
if (v___y_2457_ == 0)
{
lean_dec(v___y_2456_);
v___y_2421_ = v___y_2433_;
v___y_2422_ = v___y_2434_;
v___y_2423_ = v___y_2436_;
v___y_2424_ = v___y_2441_;
v___y_2425_ = v___x_2443_;
v___y_2426_ = v___y_2437_;
v___y_2427_ = v___y_2438_;
v___y_2428_ = v___y_2439_;
v_a_2429_ = v_snd_2279_;
goto v___jp_2420_;
}
else
{
lean_dec(v___y_2438_);
lean_dec(v___y_2434_);
lean_dec(v_snd_2279_);
v___y_2386_ = v___y_2433_;
v___y_2387_ = v___y_2441_;
v___y_2388_ = v___y_2436_;
v___y_2389_ = v___x_2443_;
v___y_2390_ = v___y_2437_;
v___y_2391_ = v___y_2439_;
v_a_2392_ = v___y_2456_;
goto v___jp_2385_;
}
}
else
{
lean_dec(v___y_2450_);
lean_dec(v___y_2438_);
lean_dec(v___y_2434_);
lean_dec(v_snd_2279_);
v___y_2386_ = v___y_2433_;
v___y_2387_ = v___y_2441_;
v___y_2388_ = v___y_2436_;
v___y_2389_ = v___x_2443_;
v___y_2390_ = v___y_2437_;
v___y_2391_ = v___y_2439_;
v_a_2392_ = v___y_2452_;
goto v___jp_2385_;
}
}
else
{
lean_dec(v___y_2450_);
lean_dec(v___y_2438_);
lean_dec(v___y_2434_);
lean_dec(v_snd_2279_);
v___y_2386_ = v___y_2433_;
v___y_2387_ = v___y_2441_;
v___y_2388_ = v___y_2436_;
v___y_2389_ = v___x_2443_;
v___y_2390_ = v___y_2437_;
v___y_2391_ = v___y_2439_;
v_a_2392_ = v___y_2452_;
goto v___jp_2385_;
}
}
}
else
{
lean_dec(v___x_2448_);
lean_dec(v___y_2438_);
lean_dec(v___y_2434_);
lean_dec(v_snd_2279_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec_ref(v_cfg_2263_);
v___y_2386_ = v___y_2433_;
v___y_2387_ = v___y_2441_;
v___y_2388_ = v___y_2436_;
v___y_2389_ = v___x_2443_;
v___y_2390_ = v___y_2437_;
v___y_2391_ = v___y_2439_;
v_a_2392_ = v___y_2450_;
goto v___jp_2385_;
}
}
else
{
v___y_2404_ = v___y_2433_;
v___y_2405_ = v___y_2434_;
v___y_2406_ = v___y_2436_;
v___y_2407_ = v___y_2441_;
v___y_2408_ = v___x_2443_;
v___y_2409_ = v___y_2437_;
v___y_2410_ = v___y_2438_;
v___y_2411_ = v___y_2439_;
v___y_2412_ = v___x_2448_;
goto v___jp_2403_;
}
}
}
else
{
lean_dec(v___y_2438_);
lean_dec(v___y_2434_);
lean_dec(v_snd_2279_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec_ref(v_cfg_2263_);
v___y_2386_ = v___y_2433_;
v___y_2387_ = v___y_2441_;
v___y_2388_ = v___y_2436_;
v___y_2389_ = v___x_2443_;
v___y_2390_ = v___y_2437_;
v___y_2391_ = v___y_2439_;
v_a_2392_ = v___y_2444_;
goto v___jp_2385_;
}
}
else
{
lean_dec(v___y_2438_);
lean_dec(v___y_2435_);
lean_dec(v___y_2434_);
lean_dec_ref(v___y_2433_);
lean_dec(v_snd_2279_);
lean_dec(v_goals_2267_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec_ref(v_cfg_2263_);
v___y_2359_ = v___y_2436_;
v___y_2360_ = v___y_2439_;
v_a_2361_ = v___y_2441_;
goto v___jp_2358_;
}
}
v___jp_2458_:
{
uint8_t v___x_2464_; 
v___x_2464_ = l_List_isEmpty___redArg(v___y_2459_);
lean_dec(v___y_2459_);
if (v___x_2464_ == 0)
{
lean_object* v___x_2465_; lean_object* v___x_2466_; 
lean_dec(v___y_2463_);
lean_dec(v___y_2461_);
lean_dec(v_snd_2279_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec_ref(v_cfg_2263_);
v___x_2465_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v___x_2465_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v___x_2466_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2466_, 0, _res.v0);
}
v___y_2364_ = v___y_2460_;
v___y_2365_ = v___y_2462_;
v___y_2366_ = v___x_2466_;
goto v___jp_2363_;
}
else
{
lean_object* v___y_2467_; uint8_t v___y_2468_; 
lean_inc(v_trace_2264_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2263_, v_trace_2264_, v_next_2265_, v_orig_2266_, v___y_2463_, v_snd_2279_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v___y_2467_ = _res.v0;
v___y_2468_ = _res.v1;
}
if (v___y_2468_ == 0)
{
lean_object* v___x_2469_; 
v___x_2469_ = l_List_appendTR___redArg(v___y_2461_, v___y_2467_);
v___y_2346_ = v___y_2460_;
v___y_2347_ = v___y_2462_;
v_a_2348_ = v___x_2469_;
goto v___jp_2345_;
}
else
{
lean_dec(v___y_2461_);
v___y_2359_ = v___y_2460_;
v___y_2360_ = v___y_2462_;
v_a_2361_ = v___y_2467_;
goto v___jp_2358_;
}
}
}
v___jp_2470_:
{
lean_object* v___x_2474_; double v___x_2475_; double v___x_2476_; double v___x_2477_; double v___x_2478_; double v___x_2479_; lean_object* v___x_2480_; lean_object* v___x_2481_; lean_object* v___x_2482_; lean_object* v___x_2483_; 
v___x_2474_ = lean_io_mono_nanos_now();
v___x_2475_ = lean_float_of_nat(v___y_2472_);
lean_dec(v___y_2472_);
v___x_2476_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2477_ = lean_float_div(v___x_2475_, v___x_2476_);
v___x_2478_ = lean_float_of_nat(v___x_2474_);
lean_dec(v___x_2474_);
v___x_2479_ = lean_float_div(v___x_2478_, v___x_2476_);
v___x_2480_ = lean_box_float(v___x_2477_);
v___x_2481_ = lean_box_float(v___x_2479_);
v___x_2482_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2482_, 0, v___x_2480_);
lean_ctor_set(v___x_2482_, 1, v___x_2481_);
v___x_2483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2483_, 0, v_a_2473_);
lean_ctor_set(v___x_2483_, 1, v___x_2482_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_2264_, v_hasTrace_2286_, v___x_2326_, v_options_2285_, v___x_2329_, v___y_2471_, v___f_2325_, v___x_2483_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
}
v___jp_2486_:
{
lean_object* v___x_2490_; 
v___x_2490_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2490_, 0, v_a_2489_);
v___y_2471_ = v___y_2487_;
v___y_2472_ = v___y_2488_;
v_a_2473_ = v___x_2490_;
goto v___jp_2470_;
}
v___jp_2491_:
{
lean_object* v___x_2495_; 
v___x_2495_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2495_, 0, v_a_2494_);
v___y_2471_ = v___y_2492_;
v___y_2472_ = v___y_2493_;
v_a_2473_ = v___x_2495_;
goto v___jp_2470_;
}
v___jp_2496_:
{
lean_object* v___x_2502_; lean_object* v___x_2503_; 
v___x_2502_ = l_List_appendTR___redArg(v___y_2500_, v___y_2498_);
v___x_2503_ = l_List_appendTR___redArg(v___x_2502_, v_a_2501_);
v___y_2492_ = v___y_2497_;
v___y_2493_ = v___y_2499_;
v_a_2494_ = v___x_2503_;
goto v___jp_2491_;
}
v___jp_2504_:
{
if (lean_ptr_tag(v___y_2507_) == 0)
{
lean_object* v_a_2508_; 
v_a_2508_ = lean_ctor_get(v___y_2507_, 0);
lean_inc(v_a_2508_);
lean_dec_ref_known(v___y_2507_, 1);
v___y_2492_ = v___y_2505_;
v___y_2493_ = v___y_2506_;
v_a_2494_ = v_a_2508_;
goto v___jp_2491_;
}
else
{
lean_object* v_a_2509_; 
v_a_2509_ = lean_ctor_get(v___y_2507_, 0);
lean_inc(v_a_2509_);
lean_dec_ref_known(v___y_2507_, 1);
v___y_2487_ = v___y_2505_;
v___y_2488_ = v___y_2506_;
v_a_2489_ = v_a_2509_;
goto v___jp_2486_;
}
}
v___jp_2510_:
{
uint8_t v___x_2516_; 
v___x_2516_ = l_List_isEmpty___redArg(v___y_2512_);
lean_dec(v___y_2512_);
if (v___x_2516_ == 0)
{
lean_object* v___x_2517_; lean_object* v___x_2518_; 
lean_dec(v___y_2515_);
lean_dec(v___y_2513_);
lean_dec(v_snd_2279_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec_ref(v_cfg_2263_);
v___x_2517_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v___x_2517_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v___x_2518_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2518_, 0, _res.v0);
}
v___y_2505_ = v___y_2511_;
v___y_2506_ = v___y_2514_;
v___y_2507_ = v___x_2518_;
goto v___jp_2504_;
}
else
{
lean_object* v___y_2519_; uint8_t v___y_2520_; 
lean_inc(v_trace_2264_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2263_, v_trace_2264_, v_next_2265_, v_orig_2266_, v___y_2513_, v_snd_2279_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v___y_2519_ = _res.v0;
v___y_2520_ = _res.v1;
}
if (v___y_2520_ == 0)
{
lean_object* v___x_2521_; 
v___x_2521_ = l_List_appendTR___redArg(v___y_2515_, v___y_2519_);
v___y_2492_ = v___y_2511_;
v___y_2493_ = v___y_2514_;
v_a_2494_ = v___x_2521_;
goto v___jp_2491_;
}
else
{
lean_dec(v___y_2515_);
v___y_2487_ = v___y_2511_;
v___y_2488_ = v___y_2514_;
v_a_2489_ = v___y_2519_;
goto v___jp_2486_;
}
}
}
v___jp_2522_:
{
lean_object* v___x_2530_; double v___x_2531_; double v___x_2532_; double v___x_2533_; double v___x_2534_; double v___x_2535_; lean_object* v___x_2536_; lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; 
v___x_2530_ = lean_io_mono_nanos_now();
v___x_2531_ = lean_float_of_nat(v___y_2527_);
lean_dec(v___y_2527_);
v___x_2532_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2533_ = lean_float_div(v___x_2531_, v___x_2532_);
v___x_2534_ = lean_float_of_nat(v___x_2530_);
lean_dec(v___x_2530_);
v___x_2535_ = lean_float_div(v___x_2534_, v___x_2532_);
v___x_2536_ = lean_box_float(v___x_2533_);
v___x_2537_ = lean_box_float(v___x_2535_);
v___x_2538_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2538_, 0, v___x_2536_);
lean_ctor_set(v___x_2538_, 1, v___x_2537_);
v___x_2539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2539_, 0, v_a_2529_);
lean_ctor_set(v___x_2539_, 1, v___x_2538_);
lean_inc(v_trace_2264_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__3(v_trace_2264_, v_hasTrace_2286_, v___x_2326_, v_options_2285_, v___y_2525_, v___y_2528_, v___y_2526_, v___x_2539_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v___x_2540_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2540_, 0, _res.v0);
}
v___y_2505_ = v___y_2523_;
v___y_2506_ = v___y_2524_;
v___y_2507_ = v___x_2540_;
goto v___jp_2504_;
}
v___jp_2541_:
{
lean_object* v___x_2549_; 
v___x_2549_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2549_, 0, v_a_2548_);
v___y_2523_ = v___y_2542_;
v___y_2524_ = v___y_2544_;
v___y_2525_ = v___y_2543_;
v___y_2526_ = v___y_2546_;
v___y_2527_ = v___y_2545_;
v___y_2528_ = v___y_2547_;
v_a_2529_ = v___x_2549_;
goto v___jp_2522_;
}
v___jp_2550_:
{
lean_object* v___x_2558_; 
v___x_2558_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2558_, 0, v_a_2557_);
v___y_2523_ = v___y_2551_;
v___y_2524_ = v___y_2553_;
v___y_2525_ = v___y_2552_;
v___y_2526_ = v___y_2555_;
v___y_2527_ = v___y_2554_;
v___y_2528_ = v___y_2556_;
v_a_2529_ = v___x_2558_;
goto v___jp_2522_;
}
v___jp_2559_:
{
lean_object* v___x_2569_; lean_object* v___x_2570_; 
v___x_2569_ = l_List_appendTR___redArg(v___y_2567_, v___y_2561_);
v___x_2570_ = l_List_appendTR___redArg(v___x_2569_, v_a_2568_);
v___y_2551_ = v___y_2560_;
v___y_2552_ = v___y_2563_;
v___y_2553_ = v___y_2562_;
v___y_2554_ = v___y_2565_;
v___y_2555_ = v___y_2564_;
v___y_2556_ = v___y_2566_;
v_a_2557_ = v___x_2570_;
goto v___jp_2550_;
}
v___jp_2571_:
{
uint8_t v___x_2581_; 
v___x_2581_ = l_List_isEmpty___redArg(v___y_2573_);
lean_dec(v___y_2573_);
if (v___x_2581_ == 0)
{
lean_object* v___x_2582_; lean_object* v___y_2583_; uint8_t v___y_2584_; 
lean_dec(v___y_2580_);
lean_dec(v___y_2574_);
lean_dec(v_snd_2279_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec_ref(v_cfg_2263_);
v___x_2582_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2, &l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2_once, _init_l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___closed__2);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__0___redArg(v___x_2582_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v___y_2583_ = _res.v0;
v___y_2584_ = _res.v1;
}
if (v___y_2584_ == 0)
{
v___y_2551_ = v___y_2572_;
v___y_2552_ = v___y_2576_;
v___y_2553_ = v___y_2575_;
v___y_2554_ = v___y_2578_;
v___y_2555_ = v___y_2577_;
v___y_2556_ = v___y_2579_;
v_a_2557_ = v___y_2583_;
goto v___jp_2550_;
}
else
{
v___y_2542_ = v___y_2572_;
v___y_2543_ = v___y_2576_;
v___y_2544_ = v___y_2575_;
v___y_2545_ = v___y_2578_;
v___y_2546_ = v___y_2577_;
v___y_2547_ = v___y_2579_;
v_a_2548_ = v___y_2583_;
goto v___jp_2541_;
}
}
else
{
lean_object* v___y_2585_; uint8_t v___y_2586_; 
lean_inc(v_trace_2264_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2263_, v_trace_2264_, v_next_2265_, v_orig_2266_, v___y_2574_, v_snd_2279_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v___y_2585_ = _res.v0;
v___y_2586_ = _res.v1;
}
if (v___y_2586_ == 0)
{
lean_object* v___x_2587_; 
v___x_2587_ = l_List_appendTR___redArg(v___y_2580_, v___y_2585_);
v___y_2551_ = v___y_2572_;
v___y_2552_ = v___y_2576_;
v___y_2553_ = v___y_2575_;
v___y_2554_ = v___y_2578_;
v___y_2555_ = v___y_2577_;
v___y_2556_ = v___y_2579_;
v_a_2557_ = v___x_2587_;
goto v___jp_2550_;
}
else
{
lean_dec(v___y_2580_);
v___y_2542_ = v___y_2572_;
v___y_2543_ = v___y_2576_;
v___y_2544_ = v___y_2575_;
v___y_2545_ = v___y_2578_;
v___y_2546_ = v___y_2577_;
v___y_2547_ = v___y_2579_;
v_a_2548_ = v___y_2585_;
goto v___jp_2541_;
}
}
}
v___jp_2588_:
{
lean_object* v___y_2596_; uint8_t v___y_2597_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_2272_);
v___y_2596_ = _res.v0;
v___y_2597_ = _res.v1;
}
if (v___y_2597_ == 0)
{
lean_object* v___x_2598_; lean_object* v___y_2599_; uint8_t v___y_2600_; 
v___x_2598_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(v_hasTrace_2286_, v___x_2283_, v_goals_2267_, v___y_2591_, v_a_2270_);
v___y_2599_ = _res.v0;
v___y_2600_ = _res.v1;
}
if (v___y_2600_ == 0)
{
uint8_t v_commitIndependentGoals_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; 
v_commitIndependentGoals_2601_ = lean_ctor_get_uint8(v_cfg_2263_, sizeof(void*)*4);
v___x_2602_ = l_List_reverse___redArg(v___y_2599_);
lean_inc(v___y_2595_);
v___x_2603_ = l_List_appendTR___redArg(v___x_2602_, v___y_2595_);
if (v_commitIndependentGoals_2601_ == 0)
{
v___y_2572_ = v___y_2589_;
v___y_2573_ = v___y_2590_;
v___y_2574_ = v___x_2603_;
v___y_2575_ = v___y_2593_;
v___y_2576_ = v___y_2592_;
v___y_2577_ = v___y_2594_;
v___y_2578_ = v___x_2598_;
v___y_2579_ = v___y_2596_;
v___y_2580_ = v___y_2595_;
goto v___jp_2571_;
}
else
{
uint8_t v___x_2604_; 
v___x_2604_ = l_List_isEmpty___redArg(v___y_2595_);
if (v___x_2604_ == 0)
{
lean_object* v___y_2605_; uint8_t v___y_2606_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v_a_2270_, v_a_2272_);
v___y_2605_ = _res.v0;
v___y_2606_ = _res.v1;
}
if (v___y_2606_ == 0)
{
lean_object* v___y_2607_; uint8_t v___y_2608_; 
lean_inc(v_snd_2279_);
lean_inc(v_trace_2264_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2263_, v_trace_2264_, v_next_2265_, v_orig_2266_, v___x_2603_, v_snd_2279_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v___y_2607_ = _res.v0;
v___y_2608_ = _res.v1;
}
if (v___y_2608_ == 0)
{
lean_dec(v___y_2605_);
lean_dec(v_snd_2279_);
v___y_2560_ = v___y_2589_;
v___y_2561_ = v___y_2590_;
v___y_2562_ = v___y_2593_;
v___y_2563_ = v___y_2592_;
v___y_2564_ = v___y_2594_;
v___y_2565_ = v___x_2598_;
v___y_2566_ = v___y_2596_;
v___y_2567_ = v___y_2595_;
v_a_2568_ = v___y_2607_;
goto v___jp_2559_;
}
else
{
uint8_t v___x_2609_; 
v___x_2609_ = l_Lean_Exception_isInterrupt(v___y_2607_);
if (v___x_2609_ == 0)
{
uint8_t v___x_2610_; 
lean_inc(v___y_2607_);
v___x_2610_ = l_Lean_Exception_isRuntime(v___y_2607_);
if (v___x_2610_ == 0)
{
lean_object* v___y_2611_; uint8_t v___y_2612_; 
lean_dec(v___y_2607_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_2605_, v_a_2270_, v_a_2272_);
v___y_2611_ = _res.v0;
v___y_2612_ = _res.v1;
}
if (v___y_2612_ == 0)
{
lean_dec(v___y_2611_);
v___y_2560_ = v___y_2589_;
v___y_2561_ = v___y_2590_;
v___y_2562_ = v___y_2593_;
v___y_2563_ = v___y_2592_;
v___y_2564_ = v___y_2594_;
v___y_2565_ = v___x_2598_;
v___y_2566_ = v___y_2596_;
v___y_2567_ = v___y_2595_;
v_a_2568_ = v_snd_2279_;
goto v___jp_2559_;
}
else
{
lean_dec(v___y_2595_);
lean_dec(v___y_2590_);
lean_dec(v_snd_2279_);
v___y_2542_ = v___y_2589_;
v___y_2543_ = v___y_2592_;
v___y_2544_ = v___y_2593_;
v___y_2545_ = v___x_2598_;
v___y_2546_ = v___y_2594_;
v___y_2547_ = v___y_2596_;
v_a_2548_ = v___y_2611_;
goto v___jp_2541_;
}
}
else
{
lean_dec(v___y_2605_);
lean_dec(v___y_2595_);
lean_dec(v___y_2590_);
lean_dec(v_snd_2279_);
v___y_2542_ = v___y_2589_;
v___y_2543_ = v___y_2592_;
v___y_2544_ = v___y_2593_;
v___y_2545_ = v___x_2598_;
v___y_2546_ = v___y_2594_;
v___y_2547_ = v___y_2596_;
v_a_2548_ = v___y_2607_;
goto v___jp_2541_;
}
}
else
{
lean_dec(v___y_2605_);
lean_dec(v___y_2595_);
lean_dec(v___y_2590_);
lean_dec(v_snd_2279_);
v___y_2542_ = v___y_2589_;
v___y_2543_ = v___y_2592_;
v___y_2544_ = v___y_2593_;
v___y_2545_ = v___x_2598_;
v___y_2546_ = v___y_2594_;
v___y_2547_ = v___y_2596_;
v_a_2548_ = v___y_2607_;
goto v___jp_2541_;
}
}
}
else
{
lean_dec(v___x_2603_);
lean_dec(v___y_2595_);
lean_dec(v___y_2590_);
lean_dec(v_snd_2279_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec_ref(v_cfg_2263_);
v___y_2542_ = v___y_2589_;
v___y_2543_ = v___y_2592_;
v___y_2544_ = v___y_2593_;
v___y_2545_ = v___x_2598_;
v___y_2546_ = v___y_2594_;
v___y_2547_ = v___y_2596_;
v_a_2548_ = v___y_2605_;
goto v___jp_2541_;
}
}
else
{
v___y_2572_ = v___y_2589_;
v___y_2573_ = v___y_2590_;
v___y_2574_ = v___x_2603_;
v___y_2575_ = v___y_2593_;
v___y_2576_ = v___y_2592_;
v___y_2577_ = v___y_2594_;
v___y_2578_ = v___x_2598_;
v___y_2579_ = v___y_2596_;
v___y_2580_ = v___y_2595_;
goto v___jp_2571_;
}
}
}
else
{
lean_dec(v___y_2595_);
lean_dec(v___y_2590_);
lean_dec(v_snd_2279_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec_ref(v_cfg_2263_);
v___y_2542_ = v___y_2589_;
v___y_2543_ = v___y_2592_;
v___y_2544_ = v___y_2593_;
v___y_2545_ = v___x_2598_;
v___y_2546_ = v___y_2594_;
v___y_2547_ = v___y_2596_;
v_a_2548_ = v___y_2599_;
goto v___jp_2541_;
}
}
else
{
lean_dec(v___y_2595_);
lean_dec_ref(v___y_2594_);
lean_dec(v___y_2591_);
lean_dec(v___y_2590_);
lean_dec(v_snd_2279_);
lean_dec(v_goals_2267_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec_ref(v_cfg_2263_);
v___y_2487_ = v___y_2589_;
v___y_2488_ = v___y_2593_;
v_a_2489_ = v___y_2596_;
goto v___jp_2486_;
}
}
v___jp_2613_:
{
lean_object* v___y_2614_; uint8_t v___y_2615_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__1___redArg(v_a_2272_);
v___y_2614_ = _res.v0;
v___y_2615_ = _res.v1;
}
if (v___y_2615_ == 0)
{
lean_object* v___x_2616_; uint8_t v___x_2617_; 
v___x_2616_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2617_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_2285_, v___x_2616_);
if (v___x_2617_ == 0)
{
lean_object* v___x_2618_; lean_object* v___y_2619_; uint8_t v___y_2620_; 
lean_del_object(v___x_2281_);
v___x_2618_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___redArg(v_fst_2278_, v___f_2274_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v___y_2619_ = _res.v0;
v___y_2620_ = _res.v1;
}
if (v___y_2620_ == 0)
{
lean_object* v_fst_2621_; lean_object* v_snd_2622_; lean_object* v___x_2623_; lean_object* v___f_2624_; lean_object* v___x_2625_; 
v_fst_2621_ = lean_ctor_get(v___y_2619_, 0);
lean_inc_n(v_fst_2621_, 2);
v_snd_2622_ = lean_ctor_get(v___y_2619_, 1);
lean_inc(v_snd_2622_);
lean_dec(v___y_2619_);
v___x_2623_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__3(v_snd_2622_, v___x_2275_);
lean_inc(v___x_2623_);
v___f_2624_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___boxed), 8, 2);
lean_closure_set(v___f_2624_, 0, v_fst_2621_);
lean_closure_set(v___f_2624_, 1, v___x_2623_);
v___x_2625_ = lean_box(0);
if (v___x_2329_ == 0)
{
lean_object* v___x_2626_; uint8_t v___x_2627_; 
v___x_2626_ = l_Lean_trace_profiler;
v___x_2627_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_2285_, v___x_2626_);
if (v___x_2627_ == 0)
{
lean_object* v___y_2628_; uint8_t v___y_2629_; 
lean_dec_ref(v___f_2624_);
{
struct lean_results_1 _res = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(v_hasTrace_2286_, v___x_2283_, v_goals_2267_, v___x_2625_, v_a_2270_);
v___y_2628_ = _res.v0;
v___y_2629_ = _res.v1;
}
if (v___y_2629_ == 0)
{
uint8_t v_commitIndependentGoals_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; 
v_commitIndependentGoals_2630_ = lean_ctor_get_uint8(v_cfg_2263_, sizeof(void*)*4);
v___x_2631_ = l_List_reverse___redArg(v___y_2628_);
lean_inc(v___x_2623_);
v___x_2632_ = l_List_appendTR___redArg(v___x_2631_, v___x_2623_);
if (v_commitIndependentGoals_2630_ == 0)
{
v___y_2511_ = v___y_2614_;
v___y_2512_ = v_fst_2621_;
v___y_2513_ = v___x_2632_;
v___y_2514_ = v___x_2618_;
v___y_2515_ = v___x_2623_;
goto v___jp_2510_;
}
else
{
uint8_t v___x_2633_; 
v___x_2633_ = l_List_isEmpty___redArg(v___x_2623_);
if (v___x_2633_ == 0)
{
lean_object* v___y_2634_; uint8_t v___y_2635_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v_a_2270_, v_a_2272_);
v___y_2634_ = _res.v0;
v___y_2635_ = _res.v1;
}
if (v___y_2635_ == 0)
{
lean_object* v___y_2636_; uint8_t v___y_2637_; 
lean_inc(v_snd_2279_);
lean_inc(v_trace_2264_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2263_, v_trace_2264_, v_next_2265_, v_orig_2266_, v___x_2632_, v_snd_2279_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v___y_2636_ = _res.v0;
v___y_2637_ = _res.v1;
}
if (v___y_2637_ == 0)
{
lean_dec(v___y_2634_);
lean_dec(v_snd_2279_);
v___y_2497_ = v___y_2614_;
v___y_2498_ = v_fst_2621_;
v___y_2499_ = v___x_2618_;
v___y_2500_ = v___x_2623_;
v_a_2501_ = v___y_2636_;
goto v___jp_2496_;
}
else
{
uint8_t v___x_2638_; 
v___x_2638_ = l_Lean_Exception_isInterrupt(v___y_2636_);
if (v___x_2638_ == 0)
{
uint8_t v___x_2639_; 
lean_inc(v___y_2636_);
v___x_2639_ = l_Lean_Exception_isRuntime(v___y_2636_);
if (v___x_2639_ == 0)
{
lean_object* v___y_2640_; uint8_t v___y_2641_; 
lean_dec(v___y_2636_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_2634_, v_a_2270_, v_a_2272_);
v___y_2640_ = _res.v0;
v___y_2641_ = _res.v1;
}
if (v___y_2641_ == 0)
{
lean_dec(v___y_2640_);
v___y_2497_ = v___y_2614_;
v___y_2498_ = v_fst_2621_;
v___y_2499_ = v___x_2618_;
v___y_2500_ = v___x_2623_;
v_a_2501_ = v_snd_2279_;
goto v___jp_2496_;
}
else
{
lean_dec(v___x_2623_);
lean_dec(v_fst_2621_);
lean_dec(v_snd_2279_);
v___y_2487_ = v___y_2614_;
v___y_2488_ = v___x_2618_;
v_a_2489_ = v___y_2640_;
goto v___jp_2486_;
}
}
else
{
lean_dec(v___y_2634_);
lean_dec(v___x_2623_);
lean_dec(v_fst_2621_);
lean_dec(v_snd_2279_);
v___y_2487_ = v___y_2614_;
v___y_2488_ = v___x_2618_;
v_a_2489_ = v___y_2636_;
goto v___jp_2486_;
}
}
else
{
lean_dec(v___y_2634_);
lean_dec(v___x_2623_);
lean_dec(v_fst_2621_);
lean_dec(v_snd_2279_);
v___y_2487_ = v___y_2614_;
v___y_2488_ = v___x_2618_;
v_a_2489_ = v___y_2636_;
goto v___jp_2486_;
}
}
}
else
{
lean_dec(v___x_2632_);
lean_dec(v___x_2623_);
lean_dec(v_fst_2621_);
lean_dec(v_snd_2279_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec_ref(v_cfg_2263_);
v___y_2487_ = v___y_2614_;
v___y_2488_ = v___x_2618_;
v_a_2489_ = v___y_2634_;
goto v___jp_2486_;
}
}
else
{
v___y_2511_ = v___y_2614_;
v___y_2512_ = v_fst_2621_;
v___y_2513_ = v___x_2632_;
v___y_2514_ = v___x_2618_;
v___y_2515_ = v___x_2623_;
goto v___jp_2510_;
}
}
}
else
{
lean_dec(v___x_2623_);
lean_dec(v_fst_2621_);
lean_dec(v_snd_2279_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec_ref(v_cfg_2263_);
v___y_2487_ = v___y_2614_;
v___y_2488_ = v___x_2618_;
v_a_2489_ = v___y_2628_;
goto v___jp_2486_;
}
}
else
{
v___y_2589_ = v___y_2614_;
v___y_2590_ = v_fst_2621_;
v___y_2591_ = v___x_2625_;
v___y_2592_ = v___x_2329_;
v___y_2593_ = v___x_2618_;
v___y_2594_ = v___f_2624_;
v___y_2595_ = v___x_2623_;
goto v___jp_2588_;
}
}
else
{
v___y_2589_ = v___y_2614_;
v___y_2590_ = v_fst_2621_;
v___y_2591_ = v___x_2625_;
v___y_2592_ = v___x_2329_;
v___y_2593_ = v___x_2618_;
v___y_2594_ = v___f_2624_;
v___y_2595_ = v___x_2623_;
goto v___jp_2588_;
}
}
else
{
lean_dec(v_snd_2279_);
lean_dec(v_goals_2267_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec_ref(v_cfg_2263_);
v___y_2487_ = v___y_2614_;
v___y_2488_ = v___x_2618_;
v_a_2489_ = v___y_2619_;
goto v___jp_2486_;
}
}
else
{
lean_object* v___x_2642_; lean_object* v___y_2643_; uint8_t v___y_2644_; 
v___x_2642_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___redArg(v_fst_2278_, v___f_2274_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v___y_2643_ = _res.v0;
v___y_2644_ = _res.v1;
}
if (v___y_2644_ == 0)
{
lean_object* v_fst_2645_; lean_object* v_snd_2646_; lean_object* v___x_2647_; lean_object* v___f_2648_; lean_object* v___x_2649_; 
v_fst_2645_ = lean_ctor_get(v___y_2643_, 0);
lean_inc_n(v_fst_2645_, 2);
v_snd_2646_ = lean_ctor_get(v___y_2643_, 1);
lean_inc(v_snd_2646_);
lean_dec(v___y_2643_);
v___x_2647_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__3(v_snd_2646_, v___x_2275_);
lean_inc(v___x_2647_);
v___f_2648_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___lam__2___boxed), 8, 2);
lean_closure_set(v___f_2648_, 0, v_fst_2645_);
lean_closure_set(v___f_2648_, 1, v___x_2647_);
v___x_2649_ = lean_box(0);
if (v___x_2329_ == 0)
{
lean_object* v___x_2650_; uint8_t v___x_2651_; 
v___x_2650_ = l_Lean_trace_profiler;
v___x_2651_ = l_Lean_Option_get___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run_spec__2(v_options_2285_, v___x_2650_);
if (v___x_2651_ == 0)
{
lean_object* v___y_2652_; uint8_t v___y_2653_; 
lean_dec_ref(v___f_2648_);
{
struct lean_results_1 _res = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(v___x_2617_, v___x_2283_, v_goals_2267_, v___x_2649_, v_a_2270_);
v___y_2652_ = _res.v0;
v___y_2653_ = _res.v1;
}
if (v___y_2653_ == 0)
{
uint8_t v_commitIndependentGoals_2654_; lean_object* v___x_2655_; lean_object* v___x_2656_; 
v_commitIndependentGoals_2654_ = lean_ctor_get_uint8(v_cfg_2263_, sizeof(void*)*4);
v___x_2655_ = l_List_reverse___redArg(v___y_2652_);
lean_inc(v___x_2647_);
v___x_2656_ = l_List_appendTR___redArg(v___x_2655_, v___x_2647_);
if (v_commitIndependentGoals_2654_ == 0)
{
v___y_2459_ = v_fst_2645_;
v___y_2460_ = v___y_2614_;
v___y_2461_ = v___x_2647_;
v___y_2462_ = v___x_2642_;
v___y_2463_ = v___x_2656_;
goto v___jp_2458_;
}
else
{
uint8_t v___x_2657_; 
v___x_2657_ = l_List_isEmpty___redArg(v___x_2647_);
if (v___x_2657_ == 0)
{
lean_object* v___y_2658_; uint8_t v___y_2659_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v_a_2270_, v_a_2272_);
v___y_2658_ = _res.v0;
v___y_2659_ = _res.v1;
}
if (v___y_2659_ == 0)
{
lean_object* v___y_2660_; uint8_t v___y_2661_; 
lean_inc(v_snd_2279_);
lean_inc(v_trace_2264_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2263_, v_trace_2264_, v_next_2265_, v_orig_2266_, v___x_2656_, v_snd_2279_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v___y_2660_ = _res.v0;
v___y_2661_ = _res.v1;
}
if (v___y_2661_ == 0)
{
lean_dec(v___y_2658_);
lean_dec(v_snd_2279_);
v___y_2351_ = v_fst_2645_;
v___y_2352_ = v___y_2614_;
v___y_2353_ = v___x_2647_;
v___y_2354_ = v___x_2642_;
v_a_2355_ = v___y_2660_;
goto v___jp_2350_;
}
else
{
uint8_t v___x_2662_; 
v___x_2662_ = l_Lean_Exception_isInterrupt(v___y_2660_);
if (v___x_2662_ == 0)
{
uint8_t v___x_2663_; 
lean_inc(v___y_2660_);
v___x_2663_ = l_Lean_Exception_isRuntime(v___y_2660_);
if (v___x_2663_ == 0)
{
lean_object* v___y_2664_; uint8_t v___y_2665_; 
lean_dec(v___y_2660_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_2658_, v_a_2270_, v_a_2272_);
v___y_2664_ = _res.v0;
v___y_2665_ = _res.v1;
}
if (v___y_2665_ == 0)
{
lean_dec(v___y_2664_);
v___y_2351_ = v_fst_2645_;
v___y_2352_ = v___y_2614_;
v___y_2353_ = v___x_2647_;
v___y_2354_ = v___x_2642_;
v_a_2355_ = v_snd_2279_;
goto v___jp_2350_;
}
else
{
lean_dec(v___x_2647_);
lean_dec(v_fst_2645_);
lean_dec(v_snd_2279_);
v___y_2359_ = v___y_2614_;
v___y_2360_ = v___x_2642_;
v_a_2361_ = v___y_2664_;
goto v___jp_2358_;
}
}
else
{
lean_dec(v___y_2658_);
lean_dec(v___x_2647_);
lean_dec(v_fst_2645_);
lean_dec(v_snd_2279_);
v___y_2359_ = v___y_2614_;
v___y_2360_ = v___x_2642_;
v_a_2361_ = v___y_2660_;
goto v___jp_2358_;
}
}
else
{
lean_dec(v___y_2658_);
lean_dec(v___x_2647_);
lean_dec(v_fst_2645_);
lean_dec(v_snd_2279_);
v___y_2359_ = v___y_2614_;
v___y_2360_ = v___x_2642_;
v_a_2361_ = v___y_2660_;
goto v___jp_2358_;
}
}
}
else
{
lean_dec(v___x_2656_);
lean_dec(v___x_2647_);
lean_dec(v_fst_2645_);
lean_dec(v_snd_2279_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec_ref(v_cfg_2263_);
v___y_2359_ = v___y_2614_;
v___y_2360_ = v___x_2642_;
v_a_2361_ = v___y_2658_;
goto v___jp_2358_;
}
}
else
{
v___y_2459_ = v_fst_2645_;
v___y_2460_ = v___y_2614_;
v___y_2461_ = v___x_2647_;
v___y_2462_ = v___x_2642_;
v___y_2463_ = v___x_2656_;
goto v___jp_2458_;
}
}
}
else
{
lean_dec(v___x_2647_);
lean_dec(v_fst_2645_);
lean_dec(v_snd_2279_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec_ref(v_cfg_2263_);
v___y_2359_ = v___y_2614_;
v___y_2360_ = v___x_2642_;
v_a_2361_ = v___y_2652_;
goto v___jp_2358_;
}
}
else
{
v___y_2433_ = v___f_2648_;
v___y_2434_ = v_fst_2645_;
v___y_2435_ = v___x_2649_;
v___y_2436_ = v___y_2614_;
v___y_2437_ = v___x_2329_;
v___y_2438_ = v___x_2647_;
v___y_2439_ = v___x_2642_;
v___y_2440_ = v___x_2617_;
goto v___jp_2432_;
}
}
else
{
v___y_2433_ = v___f_2648_;
v___y_2434_ = v_fst_2645_;
v___y_2435_ = v___x_2649_;
v___y_2436_ = v___y_2614_;
v___y_2437_ = v___x_2329_;
v___y_2438_ = v___x_2647_;
v___y_2439_ = v___x_2642_;
v___y_2440_ = v___x_2617_;
goto v___jp_2432_;
}
}
else
{
lean_dec(v_snd_2279_);
lean_dec(v_goals_2267_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec_ref(v_cfg_2263_);
v___y_2359_ = v___y_2614_;
v___y_2360_ = v___x_2642_;
v_a_2361_ = v___y_2643_;
goto v___jp_2358_;
}
}
}
else
{
uint8_t v_tag_2666_; 
lean_dec_ref(v___f_2325_);
lean_del_object(v___x_2281_);
lean_dec(v_snd_2279_);
lean_dec(v_fst_2278_);
lean_dec_ref(v___f_2274_);
lean_dec(v_goals_2267_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec(v_trace_2264_);
lean_dec_ref(v_cfg_2263_);
v_tag_2666_ = 1;
struct lean_results_1 _res = {v___y_2614_, v_tag_2666_};
return _res;
}
}
}
}
else
{
lean_object* v_maxDepth_2811_; lean_object* v___x_2812_; 
lean_del_object(v___x_2281_);
lean_dec(v_snd_2279_);
lean_dec(v_fst_2278_);
lean_dec_ref(v___f_2274_);
lean_dec(v_goals_2267_);
v_maxDepth_2811_ = lean_ctor_get(v_cfg_2263_, 0);
lean_inc(v_maxDepth_2811_);
v___x_2812_ = lean_box(0);
return l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_run(v_cfg_2263_, v_trace_2264_, v_next_2265_, v_orig_2266_, v_maxDepth_2811_, v_remaining_2268_, v___x_2812_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
}
}
}
else
{
uint8_t v_tag_2816_; 
lean_dec_ref(v___f_2274_);
lean_dec(v_remaining_2268_);
lean_dec(v_goals_2267_);
lean_dec(v_orig_2266_);
lean_dec_ref(v_next_2265_);
lean_dec(v_trace_2264_);
lean_dec_ref(v_cfg_2263_);
v_tag_2816_ = 1;
struct lean_results_1 _res = {v___y_2276_, v_tag_2816_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals___boxed(lean_object* v_cfg_2817_, lean_object* v_trace_2818_, lean_object* v_next_2819_, lean_object* v_orig_2820_, lean_object* v_goals_2821_, lean_object* v_remaining_2822_, lean_object* v_a_2823_, lean_object* v_a_2824_, lean_object* v_a_2825_, lean_object* v_a_2826_, lean_object* v_a_2827_){
_start:
{
lean_object* v_res_2828_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2817_, v_trace_2818_, v_next_2819_, v_orig_2820_, v_goals_2821_, v_remaining_2822_, v_a_2823_, v_a_2824_, v_a_2825_, v_a_2826_);
v_res_2828_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2828_, 0, _res.v0);
}
lean_dec(v_a_2826_);
lean_dec_ref(v_a_2825_);
lean_dec(v_a_2824_);
lean_dec_ref(v_a_2823_);
return v_res_2828_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2(lean_object* v_00_u03b1_2829_, lean_object* v_00_u03b2_2830_, lean_object* v_L_2831_, lean_object* v_f_2832_, lean_object* v___y_2833_, lean_object* v___y_2834_, lean_object* v___y_2835_, lean_object* v___y_2836_){
_start:
{
return l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___redArg(v_L_2831_, v_f_2832_, v___y_2833_, v___y_2834_, v___y_2835_, v___y_2836_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2___boxed(lean_object* v_00_u03b1_2840_, lean_object* v_00_u03b2_2841_, lean_object* v_L_2842_, lean_object* v_f_2843_, lean_object* v___y_2844_, lean_object* v___y_2845_, lean_object* v___y_2846_, lean_object* v___y_2847_, lean_object* v___y_2848_){
_start:
{
lean_object* v_res_2849_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2(v_00_u03b1_2840_, v_00_u03b2_2841_, v_L_2842_, v_f_2843_, v___y_2844_, v___y_2845_, v___y_2846_, v___y_2847_);
v_res_2849_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2849_, 0, _res.v0);
}
lean_dec(v___y_2847_);
lean_dec_ref(v___y_2846_);
lean_dec(v___y_2845_);
lean_dec_ref(v___y_2844_);
return v_res_2849_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4(uint8_t v___x_2850_, lean_object* v_x_2851_, lean_object* v_x_2852_, lean_object* v___y_2853_, lean_object* v___y_2854_, lean_object* v___y_2855_, lean_object* v___y_2856_){
_start:
{
return l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4___redArg(v___x_2850_, v_x_2851_, v_x_2852_, v___y_2854_);
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4___boxed(lean_object* v___x_2860_, lean_object* v_x_2861_, lean_object* v_x_2862_, lean_object* v___y_2863_, lean_object* v___y_2864_, lean_object* v___y_2865_, lean_object* v___y_2866_, lean_object* v___y_2867_){
_start:
{
uint8_t v___x_46640__boxed_2868_; lean_object* v_res_2869_; 
v___x_46640__boxed_2868_ = lean_unbox(v___x_2860_);
{
struct lean_results_1 _res = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__4(v___x_46640__boxed_2868_, v_x_2861_, v_x_2862_, v___y_2863_, v___y_2864_, v___y_2865_, v___y_2866_);
v_res_2869_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2869_, 0, _res.v0);
}
lean_dec(v___y_2866_);
lean_dec_ref(v___y_2865_);
lean_dec(v___y_2864_);
lean_dec_ref(v___y_2863_);
return v_res_2869_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5(uint8_t v___x_2870_, uint8_t v___x_2871_, lean_object* v_x_2872_, lean_object* v_x_2873_, lean_object* v___y_2874_, lean_object* v___y_2875_, lean_object* v___y_2876_, lean_object* v___y_2877_){
_start:
{
return l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___redArg(v___x_2870_, v___x_2871_, v_x_2872_, v_x_2873_, v___y_2875_);
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5___boxed(lean_object* v___x_2881_, lean_object* v___x_2882_, lean_object* v_x_2883_, lean_object* v_x_2884_, lean_object* v___y_2885_, lean_object* v___y_2886_, lean_object* v___y_2887_, lean_object* v___y_2888_, lean_object* v___y_2889_){
_start:
{
uint8_t v___x_46670__boxed_2890_; uint8_t v___x_46671__boxed_2891_; lean_object* v_res_2892_; 
v___x_46670__boxed_2890_ = lean_unbox(v___x_2881_);
v___x_46671__boxed_2891_ = lean_unbox(v___x_2882_);
{
struct lean_results_1 _res = l_List_filterAuxM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__5(v___x_46670__boxed_2890_, v___x_46671__boxed_2891_, v_x_2883_, v_x_2884_, v___y_2885_, v___y_2886_, v___y_2887_, v___y_2888_);
v_res_2892_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2892_, 0, _res.v0);
}
lean_dec(v___y_2888_);
lean_dec_ref(v___y_2887_);
lean_dec(v___y_2886_);
lean_dec_ref(v___y_2885_);
return v_res_2892_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2(lean_object* v_00_u03b1_2893_, lean_object* v_00_u03b2_2894_, lean_object* v_f_2895_, lean_object* v_x_2896_, lean_object* v_x_2897_, lean_object* v___y_2898_, lean_object* v___y_2899_, lean_object* v___y_2900_, lean_object* v___y_2901_){
_start:
{
return l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2___redArg(v_f_2895_, v_x_2896_, v_x_2897_, v___y_2898_, v___y_2899_, v___y_2900_, v___y_2901_);
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2___boxed(lean_object* v_00_u03b1_2905_, lean_object* v_00_u03b2_2906_, lean_object* v_f_2907_, lean_object* v_x_2908_, lean_object* v_x_2909_, lean_object* v___y_2910_, lean_object* v___y_2911_, lean_object* v___y_2912_, lean_object* v___y_2913_, lean_object* v___y_2914_){
_start:
{
lean_object* v_res_2915_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__2(v_00_u03b1_2905_, v_00_u03b2_2906_, v_f_2907_, v_x_2908_, v_x_2909_, v___y_2910_, v___y_2911_, v___y_2912_, v___y_2913_);
v_res_2915_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2915_, 0, _res.v0);
}
lean_dec(v___y_2913_);
lean_dec_ref(v___y_2912_);
lean_dec(v___y_2911_);
lean_dec_ref(v___y_2910_);
return v_res_2915_;
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__3(lean_object* v_00_u03b1_2916_, lean_object* v_00_u03b2_2917_, lean_object* v_a_2918_, lean_object* v_a_2919_){
_start:
{
lean_object* v___x_2920_; 
v___x_2920_ = l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__3___redArg(v_a_2918_, v_a_2919_);
return v___x_2920_;
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__4(lean_object* v_00_u03b1_2921_, lean_object* v_00_u03b2_2922_, lean_object* v_a_2923_, lean_object* v_a_2924_){
_start:
{
lean_object* v___x_2925_; 
v___x_2925_ = l_List_filterMapTR_go___at___00Lean_Meta_Tactic_Backtrack_Backtrack_tryAllM___at___00__private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals_spec__2_spec__4___redArg(v_a_2923_, v_a_2924_);
return v___x_2925_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Backtrack_backtrack___lam__0(lean_object* v_next_2926_, lean_object* v_g_2927_, lean_object* v_f_2928_, lean_object* v___y_2929_, lean_object* v___y_2930_, lean_object* v___y_2931_, lean_object* v___y_2932_){
_start:
{
lean_object* v___x_2934_; 
lean_inc(v___y_2932_);
lean_inc_ref(v___y_2931_);
lean_inc(v___y_2930_);
lean_inc_ref(v___y_2929_);
v___x_2934_ = lean_apply_6(v_next_2926_, v_g_2927_, v___y_2929_, v___y_2930_, v___y_2931_, v___y_2932_, lean_box(0));
if (lean_ptr_tag(v___x_2934_) == 0)
{
lean_object* v_a_2935_; 
v_a_2935_ = lean_ctor_get(v___x_2934_, 0);
lean_inc(v_a_2935_);
lean_dec_ref_known(v___x_2934_, 1);
return l_Lean_Meta_Iterator_firstM___redArg(v_a_2935_, v_f_2928_, v___y_2929_, v___y_2930_, v___y_2931_, v___y_2932_);
}
else
{
lean_object* v_a_2938_; uint8_t v_tag_2939_; 
lean_dec_ref(v_f_2928_);
v_a_2938_ = lean_ctor_get(v___x_2934_, 0);
lean_inc(v_a_2938_);
lean_dec_ref_known(v___x_2934_, 1);
v_tag_2939_ = 1;
struct lean_results_1 _res = {v_a_2938_, v_tag_2939_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_backtrack___lam__0___boxed(lean_object* v_next_2940_, lean_object* v_g_2941_, lean_object* v_f_2942_, lean_object* v___y_2943_, lean_object* v___y_2944_, lean_object* v___y_2945_, lean_object* v___y_2946_, lean_object* v___y_2947_){
_start:
{
lean_object* v_res_2948_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Backtrack_backtrack___lam__0(v_next_2940_, v_g_2941_, v_f_2942_, v___y_2943_, v___y_2944_, v___y_2945_, v___y_2946_);
v_res_2948_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2948_, 0, _res.v0);
}
lean_dec(v___y_2946_);
lean_dec_ref(v___y_2945_);
lean_dec(v___y_2944_);
lean_dec_ref(v___y_2943_);
return v_res_2948_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_Backtrack_backtrack(lean_object* v_cfg_2949_, lean_object* v_trace_2950_, lean_object* v_next_2951_, lean_object* v_goals_2952_, lean_object* v_a_2953_, lean_object* v_a_2954_, lean_object* v_a_2955_, lean_object* v_a_2956_){
_start:
{
lean_object* v_resolve_2958_; 
v_resolve_2958_ = lean_alloc_closure((void*)(l_Lean_Meta_Tactic_Backtrack_backtrack___lam__0___boxed), 8, 1);
lean_closure_set(v_resolve_2958_, 0, v_next_2951_);
lean_inc_n(v_goals_2952_, 2);
return l___private_Lean_Meta_Tactic_Backtrack_0__Lean_Meta_Tactic_Backtrack_Backtrack_processIndependentGoals(v_cfg_2949_, v_trace_2950_, v_resolve_2958_, v_goals_2952_, v_goals_2952_, v_goals_2952_, v_a_2953_, v_a_2954_, v_a_2955_, v_a_2956_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_Backtrack_backtrack___boxed(lean_object* v_cfg_2961_, lean_object* v_trace_2962_, lean_object* v_next_2963_, lean_object* v_goals_2964_, lean_object* v_a_2965_, lean_object* v_a_2966_, lean_object* v_a_2967_, lean_object* v_a_2968_, lean_object* v_a_2969_){
_start:
{
lean_object* v_res_2970_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_Backtrack_backtrack(v_cfg_2961_, v_trace_2962_, v_next_2963_, v_goals_2964_, v_a_2965_, v_a_2966_, v_a_2967_, v_a_2968_);
v_res_2970_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2970_, 0, _res.v0);
}
lean_dec(v_a_2968_);
lean_dec_ref(v_a_2967_);
lean_dec(v_a_2966_);
lean_dec_ref(v_a_2965_);
return v_res_2970_;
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
