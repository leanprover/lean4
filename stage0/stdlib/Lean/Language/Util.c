// Lean compiler output
// Module: Lean.Language.Util
// Imports: public import Lean.Elab.InfoTree import Init.Data.Format.Macro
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
lean_object* l_Lean_Language_SnapshotTask_get___redArg(lean_object*);
lean_object* lean_io_get_num_heartbeats();
double lean_float_of_nat(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
double lean_float_div(double, double);
lean_object* lean_io_mono_nanos_now();
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_InfoTree_format(lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* l_Lean_MessageLog_toList(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_Message_toString(lean_object*, uint8_t);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_prefixJoin___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__3_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_prefixJoin___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__3(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__9___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__9___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__11(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__11___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__8_spec__9(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__8_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__10(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__10___boxed(lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "info"};
static const lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__0 = (const lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__0_value;
static const lean_string_object l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__1 = (const lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__1_value;
static const lean_ctor_object l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__1_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__2 = (const lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__2_value;
static const lean_string_object l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__3 = (const lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__3_value;
static const lean_string_object l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 3, .m_data = "\n• "};
static const lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__4 = (const lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__4_value;
static const lean_ctor_object l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__4_value)}};
static const lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__5 = (const lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__5_value;
static const lean_string_object l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "snapshotTree"};
static const lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__6 = (const lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__6_value;
static const lean_ctor_object l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__3_value),LEAN_SCALAR_PTR_LITERAL(13, 84, 199, 228, 250, 36, 60, 178)}};
static const lean_ctor_object l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__6_value),LEAN_SCALAR_PTR_LITERAL(11, 136, 72, 78, 187, 126, 217, 153)}};
static const lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__7 = (const lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__7_value;
static lean_once_cell_t l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__8;
static const lean_ctor_object l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__3_value),LEAN_SCALAR_PTR_LITERAL(13, 84, 199, 228, 250, 36, 60, 178)}};
static const lean_ctor_object l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(237, 108, 214, 181, 226, 69, 54, 12)}};
static const lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__9 = (const lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__9_value;
static lean_once_cell_t l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__10;
static const lean_string_object l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "<range inherited> "};
static const lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__11 = (const lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__11_value;
static const lean_ctor_object l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__11_value)}};
static const lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__12 = (const lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__12_value;
static const lean_string_object l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "⟨"};
static const lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__13 = (const lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__13_value;
static const lean_ctor_object l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__13_value)}};
static const lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__14 = (const lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__14_value;
static const lean_string_object l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__15 = (const lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__15_value;
static const lean_ctor_object l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__15_value)}};
static const lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__16 = (const lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__16_value;
static const lean_string_object l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "⟩"};
static const lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__17 = (const lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__17_value;
static const lean_ctor_object l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__17_value)}};
static const lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__18 = (const lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__18_value;
static const lean_string_object l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "-"};
static const lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__19 = (const lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__19_value;
static const lean_ctor_object l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__19_value)}};
static const lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__20 = (const lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__20_value;
static const lean_string_object l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__21 = (const lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__21_value;
static const lean_ctor_object l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__21_value)}};
static const lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__22 = (const lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__22_value;
static const lean_string_object l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "<no range> "};
static const lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__23 = (const lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__23_value;
static const lean_ctor_object l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__23_value)}};
static const lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__24 = (const lean_object*)&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__24_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Language_SnapshotTree_trace(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTree_trace___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_1_ = lean_unsigned_to_nat(32u);
v___x_2_ = lean_mk_empty_array_with_capacity(v___x_1_);
v___x_3_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3_, 0, v___x_2_);
return v___x_3_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4___redArg___closed__1(void){
_start:
{
size_t v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_4_ = ((size_t)5ULL);
v___x_5_ = lean_unsigned_to_nat(0u);
v___x_6_ = lean_unsigned_to_nat(32u);
v___x_7_ = lean_mk_empty_array_with_capacity(v___x_6_);
v___x_8_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4___redArg___closed__0);
v___x_9_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_9_, 0, v___x_8_);
lean_ctor_set(v___x_9_, 1, v___x_7_);
lean_ctor_set(v___x_9_, 2, v___x_5_);
lean_ctor_set(v___x_9_, 3, v___x_5_);
lean_ctor_set_usize(v___x_9_, 4, v___x_4_);
return v___x_9_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4___redArg(lean_object* v___y_10_){
_start:
{
lean_object* v___x_12_; lean_object* v_traceState_13_; lean_object* v_traces_14_; lean_object* v___x_15_; lean_object* v_traceState_16_; lean_object* v_env_17_; lean_object* v_nextMacroScope_18_; lean_object* v_ngen_19_; lean_object* v_auxDeclNGen_20_; lean_object* v_cache_21_; lean_object* v_recordedDeps_22_; lean_object* v_messages_23_; lean_object* v_infoState_24_; lean_object* v_snapshotTasks_25_; lean_object* v___x_27_; uint8_t v_isShared_28_; uint8_t v_isSharedCheck_44_; 
v___x_12_ = lean_st_ref_get(v___y_10_);
v_traceState_13_ = lean_ctor_get(v___x_12_, 4);
lean_inc_ref(v_traceState_13_);
lean_dec(v___x_12_);
v_traces_14_ = lean_ctor_get(v_traceState_13_, 0);
lean_inc_ref(v_traces_14_);
lean_dec_ref(v_traceState_13_);
v___x_15_ = lean_st_ref_take(v___y_10_);
v_traceState_16_ = lean_ctor_get(v___x_15_, 4);
v_env_17_ = lean_ctor_get(v___x_15_, 0);
v_nextMacroScope_18_ = lean_ctor_get(v___x_15_, 1);
v_ngen_19_ = lean_ctor_get(v___x_15_, 2);
v_auxDeclNGen_20_ = lean_ctor_get(v___x_15_, 3);
v_cache_21_ = lean_ctor_get(v___x_15_, 5);
v_recordedDeps_22_ = lean_ctor_get(v___x_15_, 6);
v_messages_23_ = lean_ctor_get(v___x_15_, 7);
v_infoState_24_ = lean_ctor_get(v___x_15_, 8);
v_snapshotTasks_25_ = lean_ctor_get(v___x_15_, 9);
v_isSharedCheck_44_ = !lean_is_exclusive(v___x_15_);
if (v_isSharedCheck_44_ == 0)
{
v___x_27_ = v___x_15_;
v_isShared_28_ = v_isSharedCheck_44_;
goto v_resetjp_26_;
}
else
{
lean_inc(v_snapshotTasks_25_);
lean_inc(v_infoState_24_);
lean_inc(v_messages_23_);
lean_inc(v_recordedDeps_22_);
lean_inc(v_cache_21_);
lean_inc(v_traceState_16_);
lean_inc(v_auxDeclNGen_20_);
lean_inc(v_ngen_19_);
lean_inc(v_nextMacroScope_18_);
lean_inc(v_env_17_);
lean_dec(v___x_15_);
v___x_27_ = lean_box(0);
v_isShared_28_ = v_isSharedCheck_44_;
goto v_resetjp_26_;
}
v_resetjp_26_:
{
uint64_t v_tid_29_; lean_object* v___x_31_; uint8_t v_isShared_32_; uint8_t v_isSharedCheck_42_; 
v_tid_29_ = lean_ctor_get_uint64(v_traceState_16_, sizeof(void*)*1);
v_isSharedCheck_42_ = !lean_is_exclusive(v_traceState_16_);
if (v_isSharedCheck_42_ == 0)
{
lean_object* v_unused_43_; 
v_unused_43_ = lean_ctor_get(v_traceState_16_, 0);
lean_dec(v_unused_43_);
v___x_31_ = v_traceState_16_;
v_isShared_32_ = v_isSharedCheck_42_;
goto v_resetjp_30_;
}
else
{
lean_dec(v_traceState_16_);
v___x_31_ = lean_box(0);
v_isShared_32_ = v_isSharedCheck_42_;
goto v_resetjp_30_;
}
v_resetjp_30_:
{
lean_object* v___x_33_; lean_object* v___x_35_; 
v___x_33_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4___redArg___closed__1);
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 0, v___x_33_);
v___x_35_ = v___x_31_;
goto v_reusejp_34_;
}
else
{
lean_object* v_reuseFailAlloc_41_; 
v_reuseFailAlloc_41_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_41_, 0, v___x_33_);
lean_ctor_set_uint64(v_reuseFailAlloc_41_, sizeof(void*)*1, v_tid_29_);
v___x_35_ = v_reuseFailAlloc_41_;
goto v_reusejp_34_;
}
v_reusejp_34_:
{
lean_object* v___x_37_; 
if (v_isShared_28_ == 0)
{
lean_ctor_set(v___x_27_, 4, v___x_35_);
v___x_37_ = v___x_27_;
goto v_reusejp_36_;
}
else
{
lean_object* v_reuseFailAlloc_40_; 
v_reuseFailAlloc_40_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_40_, 0, v_env_17_);
lean_ctor_set(v_reuseFailAlloc_40_, 1, v_nextMacroScope_18_);
lean_ctor_set(v_reuseFailAlloc_40_, 2, v_ngen_19_);
lean_ctor_set(v_reuseFailAlloc_40_, 3, v_auxDeclNGen_20_);
lean_ctor_set(v_reuseFailAlloc_40_, 4, v___x_35_);
lean_ctor_set(v_reuseFailAlloc_40_, 5, v_cache_21_);
lean_ctor_set(v_reuseFailAlloc_40_, 6, v_recordedDeps_22_);
lean_ctor_set(v_reuseFailAlloc_40_, 7, v_messages_23_);
lean_ctor_set(v_reuseFailAlloc_40_, 8, v_infoState_24_);
lean_ctor_set(v_reuseFailAlloc_40_, 9, v_snapshotTasks_25_);
v___x_37_ = v_reuseFailAlloc_40_;
goto v_reusejp_36_;
}
v_reusejp_36_:
{
lean_object* v___x_38_; uint8_t v_tag_39_; 
v___x_38_ = lean_st_ref_put(v___y_10_, v___x_37_);
v_tag_39_ = 0;
struct lean_results_1 _res = {v_traces_14_, v_tag_39_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4___redArg___boxed(lean_object* v___y_45_, lean_object* v___y_46_){
_start:
{
lean_object* v_res_47_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4___redArg(v___y_45_);
v_res_47_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_47_, 0, _res.v0);
}
lean_dec(v___y_45_);
return v_res_47_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4(lean_object* v___y_48_, lean_object* v___y_49_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4___redArg(v___y_49_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4___boxed(lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_){
_start:
{
lean_object* v_res_56_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4(v___y_53_, v___y_54_);
v_res_56_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_56_, 0, _res.v0);
}
lean_dec(v___y_54_);
lean_dec_ref(v___y_53_);
return v_res_56_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__5(lean_object* v_opts_57_, lean_object* v_opt_58_){
_start:
{
lean_object* v_name_59_; lean_object* v_defValue_60_; lean_object* v_map_61_; lean_object* v___x_62_; 
v_name_59_ = lean_ctor_get(v_opt_58_, 0);
v_defValue_60_ = lean_ctor_get(v_opt_58_, 1);
v_map_61_ = lean_ctor_get(v_opts_57_, 0);
v___x_62_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_61_, v_name_59_);
if (!lean_is_scalar(v___x_62_))
{
lean_object* v_val_64_; 
v_val_64_ = lean_ctor_get(v___x_62_, 0);
lean_inc(v_val_64_);
lean_dec_ref_known(v___x_62_, 1);
if (lean_obj_tag(v_val_64_) == 1)
{
uint8_t v_v_65_; 
v_v_65_ = lean_ctor_get_uint8(v_val_64_, 0);
lean_dec_ref_known(v_val_64_, 0);
return v_v_65_;
}
else
{
uint8_t v___x_66_; 
lean_dec(v_val_64_);
v___x_66_ = lean_unbox(v_defValue_60_);
return v___x_66_;
}
}
else
{
uint8_t v___x_63_; 
v___x_63_ = lean_unbox(v_defValue_60_);
return v___x_63_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__5___boxed(lean_object* v_opts_67_, lean_object* v_opt_68_){
_start:
{
uint8_t v_res_69_; lean_object* v_r_70_; 
v_res_69_ = l_Lean_Option_get___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__5(v_opts_67_, v_opt_68_);
lean_dec_ref(v_opt_68_);
lean_dec_ref(v_opts_67_);
v_r_70_ = lean_box(v_res_69_);
return v_r_70_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___lam__0(lean_object* v___x_71_, lean_object* v_x_72_, lean_object* v___y_73_, lean_object* v___y_74_){
_start:
{
lean_object* v___x_76_; uint8_t v_tag_77_; 
v___x_76_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_76_, 0, v___x_71_);
v_tag_77_ = 0;
struct lean_results_1 _res = {v___x_76_, v_tag_77_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___lam__0___boxed(lean_object* v___x_78_, lean_object* v_x_79_, lean_object* v___y_80_, lean_object* v___y_81_, lean_object* v___y_82_){
_start:
{
lean_object* v_res_83_; 
{
struct lean_results_1 _res = l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___lam__0(v___x_78_, v_x_79_, v___y_80_, v___y_81_);
v_res_83_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_83_, 0, _res.v0);
}
lean_dec(v___y_81_);
lean_dec_ref(v___y_80_);
lean_dec_ref(v_x_79_);
return v_res_83_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__0(void){
_start:
{
lean_object* v___x_84_; 
v___x_84_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_84_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__1(void){
_start:
{
lean_object* v___x_85_; lean_object* v___x_86_; 
v___x_85_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__0);
v___x_86_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_86_, 0, v___x_85_);
return v___x_86_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__2(void){
_start:
{
lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; 
v___x_87_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__1);
v___x_88_ = lean_unsigned_to_nat(0u);
v___x_89_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_89_, 0, v___x_88_);
lean_ctor_set(v___x_89_, 1, v___x_88_);
lean_ctor_set(v___x_89_, 2, v___x_88_);
lean_ctor_set(v___x_89_, 3, v___x_88_);
lean_ctor_set(v___x_89_, 4, v___x_87_);
lean_ctor_set(v___x_89_, 5, v___x_87_);
lean_ctor_set(v___x_89_, 6, v___x_87_);
lean_ctor_set(v___x_89_, 7, v___x_87_);
lean_ctor_set(v___x_89_, 8, v___x_87_);
lean_ctor_set(v___x_89_, 9, v___x_87_);
lean_ctor_set(v___x_89_, 10, v___x_87_);
return v___x_89_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__3(void){
_start:
{
lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; 
v___x_90_ = lean_unsigned_to_nat(32u);
v___x_91_ = lean_mk_empty_array_with_capacity(v___x_90_);
v___x_92_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_92_, 0, v___x_91_);
return v___x_92_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__4(void){
_start:
{
size_t v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; 
v___x_93_ = ((size_t)5ULL);
v___x_94_ = lean_unsigned_to_nat(0u);
v___x_95_ = lean_unsigned_to_nat(32u);
v___x_96_ = lean_mk_empty_array_with_capacity(v___x_95_);
v___x_97_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__3);
v___x_98_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_98_, 0, v___x_97_);
lean_ctor_set(v___x_98_, 1, v___x_96_);
lean_ctor_set(v___x_98_, 2, v___x_94_);
lean_ctor_set(v___x_98_, 3, v___x_94_);
lean_ctor_set_usize(v___x_98_, 4, v___x_93_);
return v___x_98_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__5(void){
_start:
{
lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; 
v___x_99_ = lean_box(1);
v___x_100_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__4);
v___x_101_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__1);
v___x_102_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_102_, 0, v___x_101_);
lean_ctor_set(v___x_102_, 1, v___x_100_);
lean_ctor_set(v___x_102_, 2, v___x_99_);
return v___x_102_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2(lean_object* v_msgData_103_, lean_object* v___y_104_, lean_object* v___y_105_){
_start:
{
lean_object* v___x_107_; lean_object* v_toCold_108_; lean_object* v_env_109_; lean_object* v_options_110_; uint8_t v___x_111_; lean_object* v_env_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; uint8_t v_tag_117_; 
v___x_107_ = lean_st_ref_get(v___y_105_);
v_toCold_108_ = lean_ctor_get(v___y_104_, 0);
v_env_109_ = lean_ctor_get(v___x_107_, 0);
lean_inc_ref(v_env_109_);
lean_dec(v___x_107_);
v_options_110_ = lean_ctor_get(v_toCold_108_, 2);
v___x_111_ = 0;
v_env_112_ = l_Lean_Environment_setRecordingDeps(v_env_109_, v___x_111_);
v___x_113_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__2);
v___x_114_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__5);
lean_inc_ref(v_options_110_);
v___x_115_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_115_, 0, v_env_112_);
lean_ctor_set(v___x_115_, 1, v___x_113_);
lean_ctor_set(v___x_115_, 2, v___x_114_);
lean_ctor_set(v___x_115_, 3, v_options_110_);
v___x_116_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_116_, 0, v___x_115_);
lean_ctor_set(v___x_116_, 1, v_msgData_103_);
v_tag_117_ = 0;
struct lean_results_1 _res = {v___x_116_, v_tag_117_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___boxed(lean_object* v_msgData_118_, lean_object* v___y_119_, lean_object* v___y_120_, lean_object* v___y_121_){
_start:
{
lean_object* v_res_122_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2(v_msgData_118_, v___y_119_, v___y_120_);
v_res_122_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_122_, 0, _res.v0);
}
lean_dec(v___y_120_);
lean_dec_ref(v___y_119_);
return v_res_122_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2(lean_object* v_cls_126_, lean_object* v_msg_127_, lean_object* v___y_128_, lean_object* v___y_129_){
_start:
{
lean_object* v_ref_131_; lean_object* v___y_132_; uint8_t v___y_133_; lean_object* v___x_134_; lean_object* v_traceState_135_; lean_object* v_env_136_; lean_object* v_nextMacroScope_137_; lean_object* v_ngen_138_; lean_object* v_auxDeclNGen_139_; lean_object* v_cache_140_; lean_object* v_recordedDeps_141_; lean_object* v_messages_142_; lean_object* v_infoState_143_; lean_object* v_snapshotTasks_144_; lean_object* v___x_146_; uint8_t v_isShared_147_; uint8_t v_isSharedCheck_172_; 
v_ref_131_ = lean_ctor_get(v___y_128_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2(v_msg_127_, v___y_128_, v___y_129_);
v___y_132_ = _res.v0;
v___y_133_ = _res.v1;
}
v___x_134_ = lean_st_ref_take(v___y_129_);
v_traceState_135_ = lean_ctor_get(v___x_134_, 4);
v_env_136_ = lean_ctor_get(v___x_134_, 0);
v_nextMacroScope_137_ = lean_ctor_get(v___x_134_, 1);
v_ngen_138_ = lean_ctor_get(v___x_134_, 2);
v_auxDeclNGen_139_ = lean_ctor_get(v___x_134_, 3);
v_cache_140_ = lean_ctor_get(v___x_134_, 5);
v_recordedDeps_141_ = lean_ctor_get(v___x_134_, 6);
v_messages_142_ = lean_ctor_get(v___x_134_, 7);
v_infoState_143_ = lean_ctor_get(v___x_134_, 8);
v_snapshotTasks_144_ = lean_ctor_get(v___x_134_, 9);
v_isSharedCheck_172_ = !lean_is_exclusive(v___x_134_);
if (v_isSharedCheck_172_ == 0)
{
v___x_146_ = v___x_134_;
v_isShared_147_ = v_isSharedCheck_172_;
goto v_resetjp_145_;
}
else
{
lean_inc(v_snapshotTasks_144_);
lean_inc(v_infoState_143_);
lean_inc(v_messages_142_);
lean_inc(v_recordedDeps_141_);
lean_inc(v_cache_140_);
lean_inc(v_traceState_135_);
lean_inc(v_auxDeclNGen_139_);
lean_inc(v_ngen_138_);
lean_inc(v_nextMacroScope_137_);
lean_inc(v_env_136_);
lean_dec(v___x_134_);
v___x_146_ = lean_box(0);
v_isShared_147_ = v_isSharedCheck_172_;
goto v_resetjp_145_;
}
v_resetjp_145_:
{
uint64_t v_tid_148_; lean_object* v_traces_149_; lean_object* v___x_151_; uint8_t v_isShared_152_; uint8_t v_isSharedCheck_171_; 
v_tid_148_ = lean_ctor_get_uint64(v_traceState_135_, sizeof(void*)*1);
v_traces_149_ = lean_ctor_get(v_traceState_135_, 0);
v_isSharedCheck_171_ = !lean_is_exclusive(v_traceState_135_);
if (v_isSharedCheck_171_ == 0)
{
v___x_151_ = v_traceState_135_;
v_isShared_152_ = v_isSharedCheck_171_;
goto v_resetjp_150_;
}
else
{
lean_inc(v_traces_149_);
lean_dec(v_traceState_135_);
v___x_151_ = lean_box(0);
v_isShared_152_ = v_isSharedCheck_171_;
goto v_resetjp_150_;
}
v_resetjp_150_:
{
lean_object* v___x_153_; lean_object* v___x_154_; double v___x_155_; uint8_t v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_164_; 
v___x_153_ = lean_box(0);
v___x_154_ = lean_box(0);
v___x_155_ = lean_float_of_bits(0ULL);
v___x_156_ = 0;
v___x_157_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2___closed__0));
v___x_158_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_158_, 0, v_cls_126_);
lean_ctor_set(v___x_158_, 1, v___x_154_);
lean_ctor_set(v___x_158_, 2, v___x_157_);
lean_ctor_set_float(v___x_158_, sizeof(void*)*3, v___x_155_);
lean_ctor_set_float(v___x_158_, sizeof(void*)*3 + 8, v___x_155_);
lean_ctor_set_uint8(v___x_158_, sizeof(void*)*3 + 16, v___x_156_);
v___x_159_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2___closed__1));
v___x_160_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_160_, 0, v___x_158_);
lean_ctor_set(v___x_160_, 1, v___y_132_);
lean_ctor_set(v___x_160_, 2, v___x_159_);
lean_inc(v_ref_131_);
v___x_161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_161_, 0, v_ref_131_);
lean_ctor_set(v___x_161_, 1, v___x_160_);
v___x_162_ = l_Lean_PersistentArray_push___redArg(v_traces_149_, v___x_161_);
if (v_isShared_152_ == 0)
{
lean_ctor_set(v___x_151_, 0, v___x_162_);
v___x_164_ = v___x_151_;
goto v_reusejp_163_;
}
else
{
lean_object* v_reuseFailAlloc_170_; 
v_reuseFailAlloc_170_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_170_, 0, v___x_162_);
lean_ctor_set_uint64(v_reuseFailAlloc_170_, sizeof(void*)*1, v_tid_148_);
v___x_164_ = v_reuseFailAlloc_170_;
goto v_reusejp_163_;
}
v_reusejp_163_:
{
lean_object* v___x_166_; 
if (v_isShared_147_ == 0)
{
lean_ctor_set(v___x_146_, 4, v___x_164_);
v___x_166_ = v___x_146_;
goto v_reusejp_165_;
}
else
{
lean_object* v_reuseFailAlloc_169_; 
v_reuseFailAlloc_169_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_169_, 0, v_env_136_);
lean_ctor_set(v_reuseFailAlloc_169_, 1, v_nextMacroScope_137_);
lean_ctor_set(v_reuseFailAlloc_169_, 2, v_ngen_138_);
lean_ctor_set(v_reuseFailAlloc_169_, 3, v_auxDeclNGen_139_);
lean_ctor_set(v_reuseFailAlloc_169_, 4, v___x_164_);
lean_ctor_set(v_reuseFailAlloc_169_, 5, v_cache_140_);
lean_ctor_set(v_reuseFailAlloc_169_, 6, v_recordedDeps_141_);
lean_ctor_set(v_reuseFailAlloc_169_, 7, v_messages_142_);
lean_ctor_set(v_reuseFailAlloc_169_, 8, v_infoState_143_);
lean_ctor_set(v_reuseFailAlloc_169_, 9, v_snapshotTasks_144_);
v___x_166_ = v_reuseFailAlloc_169_;
goto v_reusejp_165_;
}
v_reusejp_165_:
{
lean_object* v___x_167_; uint8_t v_tag_168_; 
v___x_167_ = lean_st_ref_put(v___y_129_, v___x_166_);
v_tag_168_ = 0;
struct lean_results_1 _res = {v___x_153_, v_tag_168_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2___boxed(lean_object* v_cls_173_, lean_object* v_msg_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_){
_start:
{
lean_object* v_res_178_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2(v_cls_173_, v_msg_174_, v___y_175_, v___y_176_);
v_res_178_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_178_, 0, _res.v0);
}
lean_dec(v___y_176_);
lean_dec_ref(v___y_175_);
return v_res_178_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_prefixJoin___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__3_spec__4(lean_object* v_pre_179_, lean_object* v_x_180_, lean_object* v_x_181_){
_start:
{
if (!lean_is_scalar(v_x_181_))
{
lean_object* v_head_182_; lean_object* v_tail_183_; lean_object* v___x_185_; uint8_t v_isShared_186_; uint8_t v_isSharedCheck_193_; 
v_head_182_ = lean_ctor_get(v_x_181_, 0);
v_tail_183_ = lean_ctor_get(v_x_181_, 1);
v_isSharedCheck_193_ = !lean_is_exclusive(v_x_181_);
if (v_isSharedCheck_193_ == 0)
{
v___x_185_ = v_x_181_;
v_isShared_186_ = v_isSharedCheck_193_;
goto v_resetjp_184_;
}
else
{
lean_inc(v_tail_183_);
lean_inc(v_head_182_);
lean_dec(v_x_181_);
v___x_185_ = lean_box(0);
v_isShared_186_ = v_isSharedCheck_193_;
goto v_resetjp_184_;
}
v_resetjp_184_:
{
lean_object* v___x_188_; 
lean_inc(v_pre_179_);
if (v_isShared_186_ == 0)
{
lean_ctor_set_tag(v___x_185_, 5);
lean_ctor_set(v___x_185_, 1, v_pre_179_);
lean_ctor_set(v___x_185_, 0, v_x_180_);
v___x_188_ = v___x_185_;
goto v_reusejp_187_;
}
else
{
lean_object* v_reuseFailAlloc_192_; 
v_reuseFailAlloc_192_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_192_, 0, v_x_180_);
lean_ctor_set(v_reuseFailAlloc_192_, 1, v_pre_179_);
v___x_188_ = v_reuseFailAlloc_192_;
goto v_reusejp_187_;
}
v_reusejp_187_:
{
lean_object* v___x_189_; lean_object* v___x_190_; 
v___x_189_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_189_, 0, v_head_182_);
v___x_190_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_190_, 0, v___x_188_);
lean_ctor_set(v___x_190_, 1, v___x_189_);
v_x_180_ = v___x_190_;
v_x_181_ = v_tail_183_;
goto _start;
}
}
}
else
{
lean_dec(v_pre_179_);
return v_x_180_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_prefixJoin___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__3(lean_object* v_pre_194_, lean_object* v_x_195_){
_start:
{
if (!lean_is_scalar(v_x_195_))
{
lean_object* v_head_197_; lean_object* v_tail_198_; lean_object* v___x_200_; uint8_t v_isShared_201_; uint8_t v_isSharedCheck_207_; 
v_head_197_ = lean_ctor_get(v_x_195_, 0);
v_tail_198_ = lean_ctor_get(v_x_195_, 1);
v_isSharedCheck_207_ = !lean_is_exclusive(v_x_195_);
if (v_isSharedCheck_207_ == 0)
{
v___x_200_ = v_x_195_;
v_isShared_201_ = v_isSharedCheck_207_;
goto v_resetjp_199_;
}
else
{
lean_inc(v_tail_198_);
lean_inc(v_head_197_);
lean_dec(v_x_195_);
v___x_200_ = lean_box(0);
v_isShared_201_ = v_isSharedCheck_207_;
goto v_resetjp_199_;
}
v_resetjp_199_:
{
lean_object* v___x_202_; lean_object* v___x_204_; 
v___x_202_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_202_, 0, v_head_197_);
lean_inc(v_pre_194_);
if (v_isShared_201_ == 0)
{
lean_ctor_set_tag(v___x_200_, 5);
lean_ctor_set(v___x_200_, 1, v___x_202_);
lean_ctor_set(v___x_200_, 0, v_pre_194_);
v___x_204_ = v___x_200_;
goto v_reusejp_203_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v_pre_194_);
lean_ctor_set(v_reuseFailAlloc_206_, 1, v___x_202_);
v___x_204_ = v_reuseFailAlloc_206_;
goto v_reusejp_203_;
}
v_reusejp_203_:
{
lean_object* v___x_205_; 
v___x_205_ = l_List_foldl___at___00Std_Format_prefixJoin___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__3_spec__4(v_pre_194_, v___x_204_, v_tail_198_);
return v___x_205_;
}
}
}
else
{
lean_object* v___x_196_; 
lean_dec(v_pre_194_);
v___x_196_ = lean_box(0);
return v___x_196_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__0___redArg(lean_object* v_x_208_, lean_object* v_x_209_){
_start:
{
if (!lean_is_scalar(v_x_208_))
{
lean_object* v_head_213_; lean_object* v_tail_214_; lean_object* v___x_216_; uint8_t v_isShared_217_; uint8_t v_isSharedCheck_225_; 
v_head_213_ = lean_ctor_get(v_x_208_, 0);
v_tail_214_ = lean_ctor_get(v_x_208_, 1);
v_isSharedCheck_225_ = !lean_is_exclusive(v_x_208_);
if (v_isSharedCheck_225_ == 0)
{
v___x_216_ = v_x_208_;
v_isShared_217_ = v_isSharedCheck_225_;
goto v_resetjp_215_;
}
else
{
lean_inc(v_tail_214_);
lean_inc(v_head_213_);
lean_dec(v_x_208_);
v___x_216_ = lean_box(0);
v_isShared_217_ = v_isSharedCheck_225_;
goto v_resetjp_215_;
}
v_resetjp_215_:
{
uint8_t v___x_218_; lean_object* v___x_219_; lean_object* v___x_221_; 
v___x_218_ = 0;
v___x_219_ = l_Lean_Message_toString(v_head_213_, v___x_218_);
if (v_isShared_217_ == 0)
{
lean_ctor_set(v___x_216_, 1, v_x_209_);
lean_ctor_set(v___x_216_, 0, v___x_219_);
v___x_221_ = v___x_216_;
goto v_reusejp_220_;
}
else
{
lean_object* v_reuseFailAlloc_224_; 
v_reuseFailAlloc_224_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_224_, 0, v___x_219_);
lean_ctor_set(v_reuseFailAlloc_224_, 1, v_x_209_);
v___x_221_ = v_reuseFailAlloc_224_;
goto v_reusejp_220_;
}
v_reusejp_220_:
{
v_x_208_ = v_tail_214_;
v_x_209_ = v___x_221_;
goto _start;
}
}
}
else
{
lean_object* v___x_211_; uint8_t v_tag_212_; 
v___x_211_ = l_List_reverse___redArg(v_x_209_);
v_tag_212_ = 0;
struct lean_results_1 _res = {v___x_211_, v_tag_212_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__0___redArg___boxed(lean_object* v_x_226_, lean_object* v_x_227_, lean_object* v___y_228_){
_start:
{
lean_object* v_res_229_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__0___redArg(v_x_226_, v_x_227_);
v_res_229_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_229_, 0, _res.v0);
}
return v_res_229_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__9___redArg(lean_object* v_x_230_){
_start:
{
if (lean_ptr_tag(v_x_230_) == 0)
{
lean_object* v_a_232_; uint8_t v_tag_233_; 
v_a_232_ = lean_ctor_get(v_x_230_, 0);
v_tag_233_ = 1;
lean_inc(v_a_232_);
struct lean_results_1 _res = {v_a_232_, v_tag_233_};
return _res;
}
else
{
lean_object* v_a_234_; uint8_t v_tag_235_; 
v_a_234_ = lean_ctor_get(v_x_230_, 0);
v_tag_235_ = 0;
lean_inc(v_a_234_);
struct lean_results_1 _res = {v_a_234_, v_tag_235_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__9___redArg___boxed(lean_object* v_x_236_, lean_object* v___y_237_){
_start:
{
lean_object* v_res_238_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__9___redArg(v_x_236_);
v_res_238_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_238_, 0, _res.v0);
}
lean_dec_ref(v_x_236_);
return v_res_238_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__11(lean_object* v_opts_239_, lean_object* v_opt_240_){
_start:
{
lean_object* v_name_241_; lean_object* v_defValue_242_; lean_object* v_map_243_; lean_object* v___x_244_; 
v_name_241_ = lean_ctor_get(v_opt_240_, 0);
v_defValue_242_ = lean_ctor_get(v_opt_240_, 1);
v_map_243_ = lean_ctor_get(v_opts_239_, 0);
v___x_244_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_243_, v_name_241_);
if (!lean_is_scalar(v___x_244_))
{
lean_object* v_val_245_; 
v_val_245_ = lean_ctor_get(v___x_244_, 0);
lean_inc(v_val_245_);
lean_dec_ref_known(v___x_244_, 1);
if (lean_obj_tag(v_val_245_) == 3)
{
lean_object* v_v_246_; 
v_v_246_ = lean_ctor_get(v_val_245_, 0);
lean_inc(v_v_246_);
lean_dec_ref_known(v_val_245_, 1);
return v_v_246_;
}
else
{
lean_dec(v_val_245_);
lean_inc(v_defValue_242_);
return v_defValue_242_;
}
}
else
{
lean_inc(v_defValue_242_);
return v_defValue_242_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__11___boxed(lean_object* v_opts_247_, lean_object* v_opt_248_){
_start:
{
lean_object* v_res_249_; 
v_res_249_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__11(v_opts_247_, v_opt_248_);
lean_dec_ref(v_opt_248_);
lean_dec_ref(v_opts_247_);
return v_res_249_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__8_spec__9(size_t v_sz_250_, size_t v_i_251_, lean_object* v_bs_252_){
_start:
{
uint8_t v___x_253_; 
v___x_253_ = lean_usize_dec_lt(v_i_251_, v_sz_250_);
if (v___x_253_ == 0)
{
return v_bs_252_;
}
else
{
lean_object* v_v_254_; lean_object* v_msg_255_; lean_object* v___x_256_; lean_object* v_bs_x27_257_; size_t v___x_258_; size_t v___x_259_; lean_object* v___x_260_; 
v_v_254_ = lean_array_uget_borrowed(v_bs_252_, v_i_251_);
v_msg_255_ = lean_ctor_get(v_v_254_, 1);
lean_inc_ref(v_msg_255_);
v___x_256_ = lean_unsigned_to_nat(0u);
v_bs_x27_257_ = lean_array_uset(v_bs_252_, v_i_251_, v___x_256_);
v___x_258_ = ((size_t)1ULL);
v___x_259_ = lean_usize_add(v_i_251_, v___x_258_);
v___x_260_ = lean_array_uset(v_bs_x27_257_, v_i_251_, v_msg_255_);
v_i_251_ = v___x_259_;
v_bs_252_ = v___x_260_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__8_spec__9___boxed(lean_object* v_sz_262_, lean_object* v_i_263_, lean_object* v_bs_264_){
_start:
{
size_t v_sz_boxed_265_; size_t v_i_boxed_266_; lean_object* v_res_267_; 
v_sz_boxed_265_ = lean_unbox_usize(v_sz_262_);
lean_dec(v_sz_262_);
v_i_boxed_266_ = lean_unbox_usize(v_i_263_);
lean_dec(v_i_263_);
v_res_267_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__8_spec__9(v_sz_boxed_265_, v_i_boxed_266_, v_bs_264_);
return v_res_267_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__8(lean_object* v_oldTraces_268_, lean_object* v_data_269_, lean_object* v_ref_270_, lean_object* v_msg_271_, lean_object* v___y_272_, lean_object* v___y_273_){
_start:
{
lean_object* v_toCold_275_; lean_object* v_currRecDepth_276_; lean_object* v_ref_277_; uint16_t v_optionFlags_278_; uint8_t v_suppressElabErrors_279_; uint8_t v_checkDeprecated_280_; uint8_t v_isRecordingDeps_281_; lean_object* v_ref_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v_traceState_285_; lean_object* v_traces_286_; lean_object* v___x_287_; size_t v_sz_288_; size_t v___x_289_; lean_object* v___x_290_; lean_object* v_msg_291_; lean_object* v___y_292_; uint8_t v___y_293_; lean_object* v___x_294_; lean_object* v_traceState_295_; lean_object* v_env_296_; lean_object* v_nextMacroScope_297_; lean_object* v_ngen_298_; lean_object* v_auxDeclNGen_299_; lean_object* v_cache_300_; lean_object* v_recordedDeps_301_; lean_object* v_messages_302_; lean_object* v_infoState_303_; lean_object* v_snapshotTasks_304_; lean_object* v___x_306_; uint8_t v_isShared_307_; uint8_t v_isSharedCheck_325_; 
v_toCold_275_ = lean_ctor_get(v___y_272_, 0);
v_currRecDepth_276_ = lean_ctor_get(v___y_272_, 1);
v_ref_277_ = lean_ctor_get(v___y_272_, 2);
v_optionFlags_278_ = lean_ctor_get_uint16(v___y_272_, sizeof(void*)*3);
v_suppressElabErrors_279_ = lean_ctor_get_uint8(v___y_272_, sizeof(void*)*3 + 2);
v_checkDeprecated_280_ = lean_ctor_get_uint8(v___y_272_, sizeof(void*)*3 + 3);
v_isRecordingDeps_281_ = lean_ctor_get_uint8(v___y_272_, sizeof(void*)*3 + 4);
v_ref_282_ = l_Lean_replaceRef(v_ref_270_, v_ref_277_);
lean_inc(v_currRecDepth_276_);
lean_inc_ref(v_toCold_275_);
v___x_283_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_283_, 0, v_toCold_275_);
lean_ctor_set(v___x_283_, 1, v_currRecDepth_276_);
lean_ctor_set(v___x_283_, 2, v_ref_282_);
lean_ctor_set_uint16(v___x_283_, sizeof(void*)*3, v_optionFlags_278_);
lean_ctor_set_uint8(v___x_283_, sizeof(void*)*3 + 2, v_suppressElabErrors_279_);
lean_ctor_set_uint8(v___x_283_, sizeof(void*)*3 + 3, v_checkDeprecated_280_);
lean_ctor_set_uint8(v___x_283_, sizeof(void*)*3 + 4, v_isRecordingDeps_281_);
v___x_284_ = lean_st_ref_get(v___y_273_);
v_traceState_285_ = lean_ctor_get(v___x_284_, 4);
lean_inc_ref(v_traceState_285_);
lean_dec(v___x_284_);
v_traces_286_ = lean_ctor_get(v_traceState_285_, 0);
lean_inc_ref(v_traces_286_);
lean_dec_ref(v_traceState_285_);
v___x_287_ = l_Lean_PersistentArray_toArray___redArg(v_traces_286_);
lean_dec_ref(v_traces_286_);
v_sz_288_ = lean_array_size(v___x_287_);
v___x_289_ = ((size_t)0ULL);
v___x_290_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__8_spec__9(v_sz_288_, v___x_289_, v___x_287_);
v_msg_291_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_291_, 0, v_data_269_);
lean_ctor_set(v_msg_291_, 1, v_msg_271_);
lean_ctor_set(v_msg_291_, 2, v___x_290_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2(v_msg_291_, v___x_283_, v___y_273_);
v___y_292_ = _res.v0;
v___y_293_ = _res.v1;
}
lean_dec_ref_known(v___x_283_, 3);
v___x_294_ = lean_st_ref_take(v___y_273_);
v_traceState_295_ = lean_ctor_get(v___x_294_, 4);
v_env_296_ = lean_ctor_get(v___x_294_, 0);
v_nextMacroScope_297_ = lean_ctor_get(v___x_294_, 1);
v_ngen_298_ = lean_ctor_get(v___x_294_, 2);
v_auxDeclNGen_299_ = lean_ctor_get(v___x_294_, 3);
v_cache_300_ = lean_ctor_get(v___x_294_, 5);
v_recordedDeps_301_ = lean_ctor_get(v___x_294_, 6);
v_messages_302_ = lean_ctor_get(v___x_294_, 7);
v_infoState_303_ = lean_ctor_get(v___x_294_, 8);
v_snapshotTasks_304_ = lean_ctor_get(v___x_294_, 9);
v_isSharedCheck_325_ = !lean_is_exclusive(v___x_294_);
if (v_isSharedCheck_325_ == 0)
{
v___x_306_ = v___x_294_;
v_isShared_307_ = v_isSharedCheck_325_;
goto v_resetjp_305_;
}
else
{
lean_inc(v_snapshotTasks_304_);
lean_inc(v_infoState_303_);
lean_inc(v_messages_302_);
lean_inc(v_recordedDeps_301_);
lean_inc(v_cache_300_);
lean_inc(v_traceState_295_);
lean_inc(v_auxDeclNGen_299_);
lean_inc(v_ngen_298_);
lean_inc(v_nextMacroScope_297_);
lean_inc(v_env_296_);
lean_dec(v___x_294_);
v___x_306_ = lean_box(0);
v_isShared_307_ = v_isSharedCheck_325_;
goto v_resetjp_305_;
}
v_resetjp_305_:
{
uint64_t v_tid_308_; lean_object* v___x_310_; uint8_t v_isShared_311_; uint8_t v_isSharedCheck_323_; 
v_tid_308_ = lean_ctor_get_uint64(v_traceState_295_, sizeof(void*)*1);
v_isSharedCheck_323_ = !lean_is_exclusive(v_traceState_295_);
if (v_isSharedCheck_323_ == 0)
{
lean_object* v_unused_324_; 
v_unused_324_ = lean_ctor_get(v_traceState_295_, 0);
lean_dec(v_unused_324_);
v___x_310_ = v_traceState_295_;
v_isShared_311_ = v_isSharedCheck_323_;
goto v_resetjp_309_;
}
else
{
lean_dec(v_traceState_295_);
v___x_310_ = lean_box(0);
v_isShared_311_ = v_isSharedCheck_323_;
goto v_resetjp_309_;
}
v_resetjp_309_:
{
lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_316_; 
v___x_312_ = lean_box(0);
v___x_313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_313_, 0, v_ref_270_);
lean_ctor_set(v___x_313_, 1, v___y_292_);
v___x_314_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_268_, v___x_313_);
if (v_isShared_311_ == 0)
{
lean_ctor_set(v___x_310_, 0, v___x_314_);
v___x_316_ = v___x_310_;
goto v_reusejp_315_;
}
else
{
lean_object* v_reuseFailAlloc_322_; 
v_reuseFailAlloc_322_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_322_, 0, v___x_314_);
lean_ctor_set_uint64(v_reuseFailAlloc_322_, sizeof(void*)*1, v_tid_308_);
v___x_316_ = v_reuseFailAlloc_322_;
goto v_reusejp_315_;
}
v_reusejp_315_:
{
lean_object* v___x_318_; 
if (v_isShared_307_ == 0)
{
lean_ctor_set(v___x_306_, 4, v___x_316_);
v___x_318_ = v___x_306_;
goto v_reusejp_317_;
}
else
{
lean_object* v_reuseFailAlloc_321_; 
v_reuseFailAlloc_321_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_321_, 0, v_env_296_);
lean_ctor_set(v_reuseFailAlloc_321_, 1, v_nextMacroScope_297_);
lean_ctor_set(v_reuseFailAlloc_321_, 2, v_ngen_298_);
lean_ctor_set(v_reuseFailAlloc_321_, 3, v_auxDeclNGen_299_);
lean_ctor_set(v_reuseFailAlloc_321_, 4, v___x_316_);
lean_ctor_set(v_reuseFailAlloc_321_, 5, v_cache_300_);
lean_ctor_set(v_reuseFailAlloc_321_, 6, v_recordedDeps_301_);
lean_ctor_set(v_reuseFailAlloc_321_, 7, v_messages_302_);
lean_ctor_set(v_reuseFailAlloc_321_, 8, v_infoState_303_);
lean_ctor_set(v_reuseFailAlloc_321_, 9, v_snapshotTasks_304_);
v___x_318_ = v_reuseFailAlloc_321_;
goto v_reusejp_317_;
}
v_reusejp_317_:
{
lean_object* v___x_319_; uint8_t v_tag_320_; 
v___x_319_ = lean_st_ref_put(v___y_273_, v___x_318_);
v_tag_320_ = 0;
struct lean_results_1 _res = {v___x_312_, v_tag_320_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__8___boxed(lean_object* v_oldTraces_326_, lean_object* v_data_327_, lean_object* v_ref_328_, lean_object* v_msg_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_){
_start:
{
lean_object* v_res_333_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__8(v_oldTraces_326_, v_data_327_, v_ref_328_, v_msg_329_, v___y_330_, v___y_331_);
v_res_333_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_333_, 0, _res.v0);
}
lean_dec(v___y_331_);
lean_dec_ref(v___y_330_);
return v_res_333_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__10(lean_object* v_e_334_){
_start:
{
if (lean_ptr_tag(v_e_334_) == 0)
{
uint8_t v___x_335_; 
v___x_335_ = 2;
return v___x_335_;
}
else
{
uint8_t v___x_336_; 
v___x_336_ = 0;
return v___x_336_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__10___boxed(lean_object* v_e_337_){
_start:
{
uint8_t v_res_338_; lean_object* v_r_339_; 
v_res_338_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__10(v_e_337_);
lean_dec_ref(v_e_337_);
v_r_339_ = lean_box(v_res_338_);
return v_r_339_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6___closed__1(void){
_start:
{
lean_object* v___x_341_; lean_object* v___x_342_; 
v___x_341_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6___closed__0));
v___x_342_ = l_Lean_stringToMessageData(v___x_341_);
return v___x_342_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6(lean_object* v_cls_343_, uint8_t v_collapsed_344_, lean_object* v_tag_345_, lean_object* v_opts_346_, uint8_t v_clsEnabled_347_, lean_object* v_oldTraces_348_, lean_object* v_msg_349_, lean_object* v_resStartStop_350_, lean_object* v___y_351_, lean_object* v___y_352_){
_start:
{
lean_object* v_fst_354_; lean_object* v_snd_355_; lean_object* v___y_357_; lean_object* v___y_358_; lean_object* v_data_359_; lean_object* v_fst_364_; lean_object* v_snd_365_; lean_object* v___x_366_; uint8_t v___x_367_; lean_object* v___y_369_; lean_object* v_a_370_; uint8_t v___y_385_; double v___y_418_; 
v_fst_354_ = lean_ctor_get(v_resStartStop_350_, 0);
lean_inc(v_fst_354_);
v_snd_355_ = lean_ctor_get(v_resStartStop_350_, 1);
lean_inc(v_snd_355_);
lean_dec_ref(v_resStartStop_350_);
v_fst_364_ = lean_ctor_get(v_snd_355_, 0);
lean_inc(v_fst_364_);
v_snd_365_ = lean_ctor_get(v_snd_355_, 1);
lean_inc(v_snd_365_);
lean_dec(v_snd_355_);
v___x_366_ = l_Lean_trace_profiler;
v___x_367_ = l_Lean_Option_get___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__5(v_opts_346_, v___x_366_);
if (v___x_367_ == 0)
{
v___y_385_ = v___x_367_;
goto v___jp_384_;
}
else
{
lean_object* v___x_423_; uint8_t v___x_424_; 
v___x_423_ = l_Lean_trace_profiler_useHeartbeats;
v___x_424_ = l_Lean_Option_get___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__5(v_opts_346_, v___x_423_);
if (v___x_424_ == 0)
{
lean_object* v___x_425_; lean_object* v___x_426_; double v___x_427_; double v___x_428_; double v___x_429_; 
v___x_425_ = l_Lean_trace_profiler_threshold;
v___x_426_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__11(v_opts_346_, v___x_425_);
v___x_427_ = lean_float_of_nat(v___x_426_);
lean_dec(v___x_426_);
v___x_428_ = lean_float_of_bits(4652007308841189376ULL);
v___x_429_ = lean_float_div(v___x_427_, v___x_428_);
v___y_418_ = v___x_429_;
goto v___jp_417_;
}
else
{
lean_object* v___x_430_; lean_object* v___x_431_; double v___x_432_; 
v___x_430_ = l_Lean_trace_profiler_threshold;
v___x_431_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__11(v_opts_346_, v___x_430_);
v___x_432_ = lean_float_of_nat(v___x_431_);
lean_dec(v___x_431_);
v___y_418_ = v___x_432_;
goto v___jp_417_;
}
}
v___jp_356_:
{
lean_object* v___y_360_; uint8_t v___y_361_; 
lean_inc(v___y_357_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__8(v_oldTraces_348_, v_data_359_, v___y_357_, v___y_358_, v___y_351_, v___y_352_);
v___y_360_ = _res.v0;
v___y_361_ = _res.v1;
}
if (v___y_361_ == 0)
{
lean_object* v___y_362_; uint8_t v___y_363_; 
lean_dec(v___y_360_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__9___redArg(v_fst_354_);
v___y_362_ = _res.v0;
v___y_363_ = _res.v1;
}
lean_dec(v_fst_354_);
struct lean_results_1 _res = {v___y_362_, v___y_363_};
return _res;
}
else
{
lean_dec(v_fst_354_);
struct lean_results_1 _res = {v___y_360_, v___y_361_};
return _res;
}
}
v___jp_368_:
{
uint8_t v_result_371_; lean_object* v___x_372_; lean_object* v___x_373_; double v___x_374_; lean_object* v_data_375_; 
v_result_371_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__10(v_fst_354_);
v___x_372_ = lean_box(v_result_371_);
v___x_373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_373_, 0, v___x_372_);
v___x_374_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_345_);
lean_inc_ref(v___x_373_);
lean_inc(v_cls_343_);
v_data_375_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_375_, 0, v_cls_343_);
lean_ctor_set(v_data_375_, 1, v___x_373_);
lean_ctor_set(v_data_375_, 2, v_tag_345_);
lean_ctor_set_float(v_data_375_, sizeof(void*)*3, v___x_374_);
lean_ctor_set_float(v_data_375_, sizeof(void*)*3 + 8, v___x_374_);
lean_ctor_set_uint8(v_data_375_, sizeof(void*)*3 + 16, v_collapsed_344_);
if (v___x_367_ == 0)
{
lean_dec_ref_known(v___x_373_, 1);
lean_dec(v_snd_365_);
lean_dec(v_fst_364_);
lean_dec_ref(v_tag_345_);
lean_dec(v_cls_343_);
v___y_357_ = v___y_369_;
v___y_358_ = v_a_370_;
v_data_359_ = v_data_375_;
goto v___jp_356_;
}
else
{
lean_object* v_data_376_; double v___x_377_; double v___x_378_; 
lean_dec_ref_known(v_data_375_, 3);
v_data_376_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_376_, 0, v_cls_343_);
lean_ctor_set(v_data_376_, 1, v___x_373_);
lean_ctor_set(v_data_376_, 2, v_tag_345_);
v___x_377_ = lean_unbox_float(v_fst_364_);
lean_dec(v_fst_364_);
lean_ctor_set_float(v_data_376_, sizeof(void*)*3, v___x_377_);
v___x_378_ = lean_unbox_float(v_snd_365_);
lean_dec(v_snd_365_);
lean_ctor_set_float(v_data_376_, sizeof(void*)*3 + 8, v___x_378_);
lean_ctor_set_uint8(v_data_376_, sizeof(void*)*3 + 16, v_collapsed_344_);
v___y_357_ = v___y_369_;
v___y_358_ = v_a_370_;
v_data_359_ = v_data_376_;
goto v___jp_356_;
}
}
v___jp_379_:
{
lean_object* v_ref_380_; lean_object* v___x_381_; 
v_ref_380_ = lean_ctor_get(v___y_351_, 2);
lean_inc(v___y_352_);
lean_inc_ref(v___y_351_);
lean_inc(v_fst_354_);
v___x_381_ = lean_apply_4(v_msg_349_, v_fst_354_, v___y_351_, v___y_352_, lean_box(0));
if (lean_ptr_tag(v___x_381_) == 0)
{
lean_object* v_a_382_; 
v_a_382_ = lean_ctor_get(v___x_381_, 0);
lean_inc(v_a_382_);
lean_dec_ref_known(v___x_381_, 1);
v___y_369_ = v_ref_380_;
v_a_370_ = v_a_382_;
goto v___jp_368_;
}
else
{
lean_object* v___x_383_; 
lean_dec_ref_known(v___x_381_, 1);
v___x_383_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6___closed__1);
v___y_369_ = v_ref_380_;
v_a_370_ = v___x_383_;
goto v___jp_368_;
}
}
v___jp_384_:
{
if (v_clsEnabled_347_ == 0)
{
if (v___y_385_ == 0)
{
lean_object* v___x_386_; lean_object* v_traceState_387_; lean_object* v_env_388_; lean_object* v_nextMacroScope_389_; lean_object* v_ngen_390_; lean_object* v_auxDeclNGen_391_; lean_object* v_cache_392_; lean_object* v_recordedDeps_393_; lean_object* v_messages_394_; lean_object* v_infoState_395_; lean_object* v_snapshotTasks_396_; lean_object* v___x_398_; uint8_t v_isShared_399_; uint8_t v_isSharedCheck_416_; 
lean_dec(v_snd_365_);
lean_dec(v_fst_364_);
lean_dec_ref(v_msg_349_);
lean_dec_ref(v_tag_345_);
lean_dec(v_cls_343_);
v___x_386_ = lean_st_ref_take(v___y_352_);
v_traceState_387_ = lean_ctor_get(v___x_386_, 4);
v_env_388_ = lean_ctor_get(v___x_386_, 0);
v_nextMacroScope_389_ = lean_ctor_get(v___x_386_, 1);
v_ngen_390_ = lean_ctor_get(v___x_386_, 2);
v_auxDeclNGen_391_ = lean_ctor_get(v___x_386_, 3);
v_cache_392_ = lean_ctor_get(v___x_386_, 5);
v_recordedDeps_393_ = lean_ctor_get(v___x_386_, 6);
v_messages_394_ = lean_ctor_get(v___x_386_, 7);
v_infoState_395_ = lean_ctor_get(v___x_386_, 8);
v_snapshotTasks_396_ = lean_ctor_get(v___x_386_, 9);
v_isSharedCheck_416_ = !lean_is_exclusive(v___x_386_);
if (v_isSharedCheck_416_ == 0)
{
v___x_398_ = v___x_386_;
v_isShared_399_ = v_isSharedCheck_416_;
goto v_resetjp_397_;
}
else
{
lean_inc(v_snapshotTasks_396_);
lean_inc(v_infoState_395_);
lean_inc(v_messages_394_);
lean_inc(v_recordedDeps_393_);
lean_inc(v_cache_392_);
lean_inc(v_traceState_387_);
lean_inc(v_auxDeclNGen_391_);
lean_inc(v_ngen_390_);
lean_inc(v_nextMacroScope_389_);
lean_inc(v_env_388_);
lean_dec(v___x_386_);
v___x_398_ = lean_box(0);
v_isShared_399_ = v_isSharedCheck_416_;
goto v_resetjp_397_;
}
v_resetjp_397_:
{
uint64_t v_tid_400_; lean_object* v_traces_401_; lean_object* v___x_403_; uint8_t v_isShared_404_; uint8_t v_isSharedCheck_415_; 
v_tid_400_ = lean_ctor_get_uint64(v_traceState_387_, sizeof(void*)*1);
v_traces_401_ = lean_ctor_get(v_traceState_387_, 0);
v_isSharedCheck_415_ = !lean_is_exclusive(v_traceState_387_);
if (v_isSharedCheck_415_ == 0)
{
v___x_403_ = v_traceState_387_;
v_isShared_404_ = v_isSharedCheck_415_;
goto v_resetjp_402_;
}
else
{
lean_inc(v_traces_401_);
lean_dec(v_traceState_387_);
v___x_403_ = lean_box(0);
v_isShared_404_ = v_isSharedCheck_415_;
goto v_resetjp_402_;
}
v_resetjp_402_:
{
lean_object* v___x_405_; lean_object* v___x_407_; 
v___x_405_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_348_, v_traces_401_);
lean_dec_ref(v_traces_401_);
if (v_isShared_404_ == 0)
{
lean_ctor_set(v___x_403_, 0, v___x_405_);
v___x_407_ = v___x_403_;
goto v_reusejp_406_;
}
else
{
lean_object* v_reuseFailAlloc_414_; 
v_reuseFailAlloc_414_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_414_, 0, v___x_405_);
lean_ctor_set_uint64(v_reuseFailAlloc_414_, sizeof(void*)*1, v_tid_400_);
v___x_407_ = v_reuseFailAlloc_414_;
goto v_reusejp_406_;
}
v_reusejp_406_:
{
lean_object* v___x_409_; 
if (v_isShared_399_ == 0)
{
lean_ctor_set(v___x_398_, 4, v___x_407_);
v___x_409_ = v___x_398_;
goto v_reusejp_408_;
}
else
{
lean_object* v_reuseFailAlloc_413_; 
v_reuseFailAlloc_413_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_413_, 0, v_env_388_);
lean_ctor_set(v_reuseFailAlloc_413_, 1, v_nextMacroScope_389_);
lean_ctor_set(v_reuseFailAlloc_413_, 2, v_ngen_390_);
lean_ctor_set(v_reuseFailAlloc_413_, 3, v_auxDeclNGen_391_);
lean_ctor_set(v_reuseFailAlloc_413_, 4, v___x_407_);
lean_ctor_set(v_reuseFailAlloc_413_, 5, v_cache_392_);
lean_ctor_set(v_reuseFailAlloc_413_, 6, v_recordedDeps_393_);
lean_ctor_set(v_reuseFailAlloc_413_, 7, v_messages_394_);
lean_ctor_set(v_reuseFailAlloc_413_, 8, v_infoState_395_);
lean_ctor_set(v_reuseFailAlloc_413_, 9, v_snapshotTasks_396_);
v___x_409_ = v_reuseFailAlloc_413_;
goto v_reusejp_408_;
}
v_reusejp_408_:
{
lean_object* v___x_410_; lean_object* v___y_411_; uint8_t v___y_412_; 
v___x_410_ = lean_st_ref_put(v___y_352_, v___x_409_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__9___redArg(v_fst_354_);
v___y_411_ = _res.v0;
v___y_412_ = _res.v1;
}
lean_dec(v_fst_354_);
struct lean_results_1 _res = {v___y_411_, v___y_412_};
return _res;
}
}
}
}
}
else
{
goto v___jp_379_;
}
}
else
{
goto v___jp_379_;
}
}
v___jp_417_:
{
double v___x_419_; double v___x_420_; double v___x_421_; uint8_t v___x_422_; 
v___x_419_ = lean_unbox_float(v_snd_365_);
v___x_420_ = lean_unbox_float(v_fst_364_);
v___x_421_ = lean_float_sub(v___x_419_, v___x_420_);
v___x_422_ = lean_float_decLt(v___y_418_, v___x_421_);
v___y_385_ = v___x_422_;
goto v___jp_384_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6___boxed(lean_object* v_cls_433_, lean_object* v_collapsed_434_, lean_object* v_tag_435_, lean_object* v_opts_436_, lean_object* v_clsEnabled_437_, lean_object* v_oldTraces_438_, lean_object* v_msg_439_, lean_object* v_resStartStop_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_){
_start:
{
uint8_t v_collapsed_boxed_444_; uint8_t v_clsEnabled_boxed_445_; lean_object* v_res_446_; 
v_collapsed_boxed_444_ = lean_unbox(v_collapsed_434_);
v_clsEnabled_boxed_445_ = lean_unbox(v_clsEnabled_437_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6(v_cls_433_, v_collapsed_boxed_444_, v_tag_435_, v_opts_436_, v_clsEnabled_boxed_445_, v_oldTraces_438_, v_msg_439_, v_resStartStop_440_, v___y_441_, v___y_442_);
v_res_446_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_446_, 0, _res.v0);
}
lean_dec(v___y_442_);
lean_dec_ref(v___y_441_);
lean_dec_ref(v_opts_436_);
return v_res_446_;
}
}
static lean_object* _init_l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__8(void){
_start:
{
lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; 
v___x_459_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__7));
v___x_460_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__2));
v___x_461_ = l_Lean_Name_append(v___x_460_, v___x_459_);
return v___x_461_;
}
}
static lean_object* _init_l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__10(void){
_start:
{
lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; 
v___x_465_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__9));
v___x_466_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__2));
v___x_467_ = l_Lean_Name_append(v___x_466_, v___x_465_);
return v___x_467_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go(lean_object* v_range_x3f_489_, lean_object* v_s_490_, lean_object* v_a_491_, lean_object* v_a_492_){
_start:
{
lean_object* v___y_495_; lean_object* v___y_496_; uint8_t v___y_497_; uint8_t v___y_498_; lean_object* v___y_499_; lean_object* v___y_500_; lean_object* v___y_501_; lean_object* v___y_502_; lean_object* v___y_503_; lean_object* v___y_504_; lean_object* v_a_505_; lean_object* v___y_516_; uint8_t v___y_517_; lean_object* v___y_518_; uint8_t v___y_519_; lean_object* v___y_520_; lean_object* v___y_521_; lean_object* v___y_522_; lean_object* v___y_523_; lean_object* v___y_524_; lean_object* v___y_525_; lean_object* v_a_526_; lean_object* v___y_529_; uint8_t v___y_530_; lean_object* v___y_531_; uint8_t v___y_532_; lean_object* v___y_533_; lean_object* v___y_534_; lean_object* v___y_535_; lean_object* v___y_536_; lean_object* v___y_537_; lean_object* v___y_538_; lean_object* v_a_539_; lean_object* v___y_542_; lean_object* v___y_543_; uint8_t v___y_544_; uint8_t v___y_545_; lean_object* v___y_546_; lean_object* v___y_547_; lean_object* v___y_548_; lean_object* v___y_549_; lean_object* v___y_550_; lean_object* v___y_551_; lean_object* v_a_552_; lean_object* v___y_566_; uint8_t v___y_567_; lean_object* v___y_568_; uint8_t v___y_569_; lean_object* v___y_570_; lean_object* v___y_571_; lean_object* v___y_572_; lean_object* v___y_573_; lean_object* v___y_574_; lean_object* v___y_575_; lean_object* v_a_576_; lean_object* v___y_579_; uint8_t v___y_580_; lean_object* v___y_581_; uint8_t v___y_582_; lean_object* v___y_583_; lean_object* v___y_584_; lean_object* v___y_585_; lean_object* v___y_586_; lean_object* v___y_587_; lean_object* v___y_588_; lean_object* v_a_589_; lean_object* v___y_592_; uint8_t v___y_593_; lean_object* v___y_594_; lean_object* v___y_595_; lean_object* v___y_596_; lean_object* v___y_597_; lean_object* v___y_598_; lean_object* v___y_599_; uint8_t v___y_600_; lean_object* v___y_601_; lean_object* v___y_602_; lean_object* v___y_603_; lean_object* v___y_604_; lean_object* v_element_668_; lean_object* v_children_669_; lean_object* v___x_671_; uint8_t v_isShared_672_; uint8_t v_isSharedCheck_810_; 
v_element_668_ = lean_ctor_get(v_s_490_, 0);
v_children_669_ = lean_ctor_get(v_s_490_, 1);
v_isSharedCheck_810_ = !lean_is_exclusive(v_s_490_);
if (v_isSharedCheck_810_ == 0)
{
v___x_671_ = v_s_490_;
v_isShared_672_ = v_isSharedCheck_810_;
goto v_resetjp_670_;
}
else
{
lean_inc(v_children_669_);
lean_inc(v_element_668_);
lean_dec(v_s_490_);
v___x_671_ = lean_box(0);
v_isShared_672_ = v_isSharedCheck_810_;
goto v_resetjp_670_;
}
v___jp_494_:
{
lean_object* v___x_506_; double v___x_507_; double v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; 
v___x_506_ = lean_io_get_num_heartbeats();
v___x_507_ = lean_float_of_nat(v___y_501_);
lean_dec(v___y_501_);
v___x_508_ = lean_float_of_nat(v___x_506_);
lean_dec(v___x_506_);
v___x_509_ = lean_box_float(v___x_507_);
v___x_510_ = lean_box_float(v___x_508_);
v___x_511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_511_, 0, v___x_509_);
lean_ctor_set(v___x_511_, 1, v___x_510_);
v___x_512_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_512_, 0, v_a_505_);
lean_ctor_set(v___x_512_, 1, v___x_511_);
lean_inc_ref(v___y_503_);
lean_inc(v___y_499_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6(v___y_499_, v___y_497_, v___y_503_, v___y_500_, v___y_498_, v___y_496_, v___y_495_, v___x_512_, v___y_504_, v___y_502_);
}
v___jp_515_:
{
lean_object* v___x_527_; 
v___x_527_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_527_, 0, v_a_526_);
v___y_495_ = v___y_516_;
v___y_496_ = v___y_518_;
v___y_497_ = v___y_517_;
v___y_498_ = v___y_519_;
v___y_499_ = v___y_520_;
v___y_500_ = v___y_522_;
v___y_501_ = v___y_521_;
v___y_502_ = v___y_523_;
v___y_503_ = v___y_524_;
v___y_504_ = v___y_525_;
v_a_505_ = v___x_527_;
goto v___jp_494_;
}
v___jp_528_:
{
lean_object* v___x_540_; 
v___x_540_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_540_, 0, v_a_539_);
v___y_495_ = v___y_529_;
v___y_496_ = v___y_531_;
v___y_497_ = v___y_530_;
v___y_498_ = v___y_532_;
v___y_499_ = v___y_533_;
v___y_500_ = v___y_535_;
v___y_501_ = v___y_534_;
v___y_502_ = v___y_536_;
v___y_503_ = v___y_537_;
v___y_504_ = v___y_538_;
v_a_505_ = v___x_540_;
goto v___jp_494_;
}
v___jp_541_:
{
lean_object* v___x_553_; double v___x_554_; double v___x_555_; double v___x_556_; double v___x_557_; double v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; 
v___x_553_ = lean_io_mono_nanos_now();
v___x_554_ = lean_float_of_nat(v___y_547_);
lean_dec(v___y_547_);
v___x_555_ = lean_float_of_bits(4741671816366391296ULL);
v___x_556_ = lean_float_div(v___x_554_, v___x_555_);
v___x_557_ = lean_float_of_nat(v___x_553_);
lean_dec(v___x_553_);
v___x_558_ = lean_float_div(v___x_557_, v___x_555_);
v___x_559_ = lean_box_float(v___x_556_);
v___x_560_ = lean_box_float(v___x_558_);
v___x_561_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_561_, 0, v___x_559_);
lean_ctor_set(v___x_561_, 1, v___x_560_);
v___x_562_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_562_, 0, v_a_552_);
lean_ctor_set(v___x_562_, 1, v___x_561_);
lean_inc_ref(v___y_550_);
lean_inc(v___y_546_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6(v___y_546_, v___y_544_, v___y_550_, v___y_548_, v___y_545_, v___y_543_, v___y_542_, v___x_562_, v___y_551_, v___y_549_);
}
v___jp_565_:
{
lean_object* v___x_577_; 
v___x_577_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_577_, 0, v_a_576_);
v___y_542_ = v___y_566_;
v___y_543_ = v___y_568_;
v___y_544_ = v___y_567_;
v___y_545_ = v___y_569_;
v___y_546_ = v___y_571_;
v___y_547_ = v___y_570_;
v___y_548_ = v___y_572_;
v___y_549_ = v___y_573_;
v___y_550_ = v___y_574_;
v___y_551_ = v___y_575_;
v_a_552_ = v___x_577_;
goto v___jp_541_;
}
v___jp_578_:
{
lean_object* v___x_590_; 
v___x_590_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_590_, 0, v_a_589_);
v___y_542_ = v___y_579_;
v___y_543_ = v___y_581_;
v___y_544_ = v___y_580_;
v___y_545_ = v___y_582_;
v___y_546_ = v___y_584_;
v___y_547_ = v___y_583_;
v___y_548_ = v___y_585_;
v___y_549_ = v___y_586_;
v___y_550_ = v___y_587_;
v___y_551_ = v___y_588_;
v_a_552_ = v___x_590_;
goto v___jp_541_;
}
v___jp_591_:
{
lean_object* v___y_605_; uint8_t v___y_606_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4___redArg(v___y_597_);
v___y_605_ = _res.v0;
v___y_606_ = _res.v1;
}
if (v___y_606_ == 0)
{
lean_object* v___x_607_; uint8_t v___x_608_; 
v___x_607_ = l_Lean_trace_profiler_useHeartbeats;
v___x_608_ = l_Lean_Option_get___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__5(v___y_596_, v___x_607_);
if (v___x_608_ == 0)
{
lean_object* v___x_609_; lean_object* v___y_610_; uint8_t v___y_611_; 
v___x_609_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__1(v___y_598_, v___y_604_, v___y_597_);
v___y_610_ = _res.v0;
v___y_611_ = _res.v1;
}
if (v___y_611_ == 0)
{
lean_dec(v___y_610_);
if (lean_obj_tag(v___y_601_) == 1)
{
lean_object* v_val_612_; lean_object* v___x_614_; uint8_t v_isShared_615_; uint8_t v_isSharedCheck_636_; 
v_val_612_ = lean_ctor_get(v___y_601_, 0);
v_isSharedCheck_636_ = !lean_is_exclusive(v___y_601_);
if (v_isSharedCheck_636_ == 0)
{
v___x_614_ = v___y_601_;
v_isShared_615_ = v_isSharedCheck_636_;
goto v_resetjp_613_;
}
else
{
lean_inc(v_val_612_);
lean_dec(v___y_601_);
v___x_614_ = lean_box(0);
v_isShared_615_ = v_isSharedCheck_636_;
goto v_resetjp_613_;
}
v_resetjp_613_:
{
lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; uint8_t v___x_620_; 
v___x_616_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__0));
lean_inc_ref(v___y_602_);
v___x_617_ = l_Lean_Name_mkStr2(v___y_602_, v___x_616_);
v___x_618_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__2));
lean_inc(v___x_617_);
v___x_619_ = l_Lean_Name_append(v___x_618_, v___x_617_);
v___x_620_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_594_, v___y_596_, v___x_619_);
lean_dec(v___x_619_);
if (v___x_620_ == 0)
{
lean_object* v___x_621_; 
lean_dec(v___x_617_);
lean_del_object(v___x_614_);
lean_dec(v_val_612_);
v___x_621_ = lean_box(0);
v___y_566_ = v___y_592_;
v___y_567_ = v___y_600_;
v___y_568_ = v___y_605_;
v___y_569_ = v___y_593_;
v___y_570_ = v___x_609_;
v___y_571_ = v___y_595_;
v___y_572_ = v___y_596_;
v___y_573_ = v___y_597_;
v___y_574_ = v___y_603_;
v___y_575_ = v___y_604_;
v_a_576_ = v___x_621_;
goto v___jp_565_;
}
else
{
lean_object* v___x_622_; lean_object* v___y_623_; uint8_t v___y_624_; 
v___x_622_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_InfoTree_format(v_val_612_, v___x_622_);
v___y_623_ = _res.v0;
v___y_624_ = _res.v1;
}
if (v___y_624_ == 0)
{
lean_object* v___x_626_; 
if (v_isShared_615_ == 0)
{
lean_ctor_set_tag(v___x_614_, 0);
lean_ctor_set(v___x_614_, 0, v___y_623_);
v___x_626_ = v___x_614_;
goto v_reusejp_625_;
}
else
{
lean_object* v_reuseFailAlloc_629_; 
v_reuseFailAlloc_629_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_629_, 0, v___y_623_);
v___x_626_ = v_reuseFailAlloc_629_;
goto v_reusejp_625_;
}
v_reusejp_625_:
{
lean_object* v___y_627_; uint8_t v___y_628_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2(v___x_617_, v___x_626_, v___y_604_, v___y_597_);
v___y_627_ = _res.v0;
v___y_628_ = _res.v1;
}
if (v___y_628_ == 0)
{
v___y_566_ = v___y_592_;
v___y_567_ = v___y_600_;
v___y_568_ = v___y_605_;
v___y_569_ = v___y_593_;
v___y_570_ = v___x_609_;
v___y_571_ = v___y_595_;
v___y_572_ = v___y_596_;
v___y_573_ = v___y_597_;
v___y_574_ = v___y_603_;
v___y_575_ = v___y_604_;
v_a_576_ = v___y_627_;
goto v___jp_565_;
}
else
{
v___y_579_ = v___y_592_;
v___y_580_ = v___y_600_;
v___y_581_ = v___y_605_;
v___y_582_ = v___y_593_;
v___y_583_ = v___x_609_;
v___y_584_ = v___y_595_;
v___y_585_ = v___y_596_;
v___y_586_ = v___y_597_;
v___y_587_ = v___y_603_;
v___y_588_ = v___y_604_;
v_a_589_ = v___y_627_;
goto v___jp_578_;
}
}
}
else
{
lean_object* v___x_630_; lean_object* v___x_632_; 
lean_dec(v___x_617_);
v___x_630_ = lean_io_error_to_string(v___y_623_);
if (v_isShared_615_ == 0)
{
lean_ctor_set_tag(v___x_614_, 3);
lean_ctor_set(v___x_614_, 0, v___x_630_);
v___x_632_ = v___x_614_;
goto v_reusejp_631_;
}
else
{
lean_object* v_reuseFailAlloc_635_; 
v_reuseFailAlloc_635_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_635_, 0, v___x_630_);
v___x_632_ = v_reuseFailAlloc_635_;
goto v_reusejp_631_;
}
v_reusejp_631_:
{
lean_object* v___x_633_; lean_object* v___x_634_; 
v___x_633_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_633_, 0, v___x_632_);
lean_inc(v___y_599_);
v___x_634_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_634_, 0, v___y_599_);
lean_ctor_set(v___x_634_, 1, v___x_633_);
v___y_579_ = v___y_592_;
v___y_580_ = v___y_600_;
v___y_581_ = v___y_605_;
v___y_582_ = v___y_593_;
v___y_583_ = v___x_609_;
v___y_584_ = v___y_595_;
v___y_585_ = v___y_596_;
v___y_586_ = v___y_597_;
v___y_587_ = v___y_603_;
v___y_588_ = v___y_604_;
v_a_589_ = v___x_634_;
goto v___jp_578_;
}
}
}
}
}
else
{
lean_object* v___x_637_; 
lean_dec(v___y_601_);
v___x_637_ = lean_box(0);
v___y_566_ = v___y_592_;
v___y_567_ = v___y_600_;
v___y_568_ = v___y_605_;
v___y_569_ = v___y_593_;
v___y_570_ = v___x_609_;
v___y_571_ = v___y_595_;
v___y_572_ = v___y_596_;
v___y_573_ = v___y_597_;
v___y_574_ = v___y_603_;
v___y_575_ = v___y_604_;
v_a_576_ = v___x_637_;
goto v___jp_565_;
}
}
else
{
lean_dec(v___y_601_);
v___y_579_ = v___y_592_;
v___y_580_ = v___y_600_;
v___y_581_ = v___y_605_;
v___y_582_ = v___y_593_;
v___y_583_ = v___x_609_;
v___y_584_ = v___y_595_;
v___y_585_ = v___y_596_;
v___y_586_ = v___y_597_;
v___y_587_ = v___y_603_;
v___y_588_ = v___y_604_;
v_a_589_ = v___y_610_;
goto v___jp_578_;
}
}
else
{
lean_object* v___x_638_; lean_object* v___y_639_; uint8_t v___y_640_; 
v___x_638_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__1(v___y_598_, v___y_604_, v___y_597_);
v___y_639_ = _res.v0;
v___y_640_ = _res.v1;
}
if (v___y_640_ == 0)
{
lean_dec(v___y_639_);
if (lean_obj_tag(v___y_601_) == 1)
{
lean_object* v_val_641_; lean_object* v___x_643_; uint8_t v_isShared_644_; uint8_t v_isSharedCheck_665_; 
v_val_641_ = lean_ctor_get(v___y_601_, 0);
v_isSharedCheck_665_ = !lean_is_exclusive(v___y_601_);
if (v_isSharedCheck_665_ == 0)
{
v___x_643_ = v___y_601_;
v_isShared_644_ = v_isSharedCheck_665_;
goto v_resetjp_642_;
}
else
{
lean_inc(v_val_641_);
lean_dec(v___y_601_);
v___x_643_ = lean_box(0);
v_isShared_644_ = v_isSharedCheck_665_;
goto v_resetjp_642_;
}
v_resetjp_642_:
{
lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; uint8_t v___x_649_; 
v___x_645_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__0));
lean_inc_ref(v___y_602_);
v___x_646_ = l_Lean_Name_mkStr2(v___y_602_, v___x_645_);
v___x_647_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__2));
lean_inc(v___x_646_);
v___x_648_ = l_Lean_Name_append(v___x_647_, v___x_646_);
v___x_649_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_594_, v___y_596_, v___x_648_);
lean_dec(v___x_648_);
if (v___x_649_ == 0)
{
lean_object* v___x_650_; 
lean_dec(v___x_646_);
lean_del_object(v___x_643_);
lean_dec(v_val_641_);
v___x_650_ = lean_box(0);
v___y_516_ = v___y_592_;
v___y_517_ = v___y_600_;
v___y_518_ = v___y_605_;
v___y_519_ = v___y_593_;
v___y_520_ = v___y_595_;
v___y_521_ = v___x_638_;
v___y_522_ = v___y_596_;
v___y_523_ = v___y_597_;
v___y_524_ = v___y_603_;
v___y_525_ = v___y_604_;
v_a_526_ = v___x_650_;
goto v___jp_515_;
}
else
{
lean_object* v___x_651_; lean_object* v___y_652_; uint8_t v___y_653_; 
v___x_651_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_InfoTree_format(v_val_641_, v___x_651_);
v___y_652_ = _res.v0;
v___y_653_ = _res.v1;
}
if (v___y_653_ == 0)
{
lean_object* v___x_655_; 
if (v_isShared_644_ == 0)
{
lean_ctor_set_tag(v___x_643_, 0);
lean_ctor_set(v___x_643_, 0, v___y_652_);
v___x_655_ = v___x_643_;
goto v_reusejp_654_;
}
else
{
lean_object* v_reuseFailAlloc_658_; 
v_reuseFailAlloc_658_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_658_, 0, v___y_652_);
v___x_655_ = v_reuseFailAlloc_658_;
goto v_reusejp_654_;
}
v_reusejp_654_:
{
lean_object* v___y_656_; uint8_t v___y_657_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2(v___x_646_, v___x_655_, v___y_604_, v___y_597_);
v___y_656_ = _res.v0;
v___y_657_ = _res.v1;
}
if (v___y_657_ == 0)
{
v___y_516_ = v___y_592_;
v___y_517_ = v___y_600_;
v___y_518_ = v___y_605_;
v___y_519_ = v___y_593_;
v___y_520_ = v___y_595_;
v___y_521_ = v___x_638_;
v___y_522_ = v___y_596_;
v___y_523_ = v___y_597_;
v___y_524_ = v___y_603_;
v___y_525_ = v___y_604_;
v_a_526_ = v___y_656_;
goto v___jp_515_;
}
else
{
v___y_529_ = v___y_592_;
v___y_530_ = v___y_600_;
v___y_531_ = v___y_605_;
v___y_532_ = v___y_593_;
v___y_533_ = v___y_595_;
v___y_534_ = v___x_638_;
v___y_535_ = v___y_596_;
v___y_536_ = v___y_597_;
v___y_537_ = v___y_603_;
v___y_538_ = v___y_604_;
v_a_539_ = v___y_656_;
goto v___jp_528_;
}
}
}
else
{
lean_object* v___x_659_; lean_object* v___x_661_; 
lean_dec(v___x_646_);
v___x_659_ = lean_io_error_to_string(v___y_652_);
if (v_isShared_644_ == 0)
{
lean_ctor_set_tag(v___x_643_, 3);
lean_ctor_set(v___x_643_, 0, v___x_659_);
v___x_661_ = v___x_643_;
goto v_reusejp_660_;
}
else
{
lean_object* v_reuseFailAlloc_664_; 
v_reuseFailAlloc_664_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_664_, 0, v___x_659_);
v___x_661_ = v_reuseFailAlloc_664_;
goto v_reusejp_660_;
}
v_reusejp_660_:
{
lean_object* v___x_662_; lean_object* v___x_663_; 
v___x_662_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_662_, 0, v___x_661_);
lean_inc(v___y_599_);
v___x_663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_663_, 0, v___y_599_);
lean_ctor_set(v___x_663_, 1, v___x_662_);
v___y_529_ = v___y_592_;
v___y_530_ = v___y_600_;
v___y_531_ = v___y_605_;
v___y_532_ = v___y_593_;
v___y_533_ = v___y_595_;
v___y_534_ = v___x_638_;
v___y_535_ = v___y_596_;
v___y_536_ = v___y_597_;
v___y_537_ = v___y_603_;
v___y_538_ = v___y_604_;
v_a_539_ = v___x_663_;
goto v___jp_528_;
}
}
}
}
}
else
{
lean_object* v___x_666_; 
lean_dec(v___y_601_);
v___x_666_ = lean_box(0);
v___y_516_ = v___y_592_;
v___y_517_ = v___y_600_;
v___y_518_ = v___y_605_;
v___y_519_ = v___y_593_;
v___y_520_ = v___y_595_;
v___y_521_ = v___x_638_;
v___y_522_ = v___y_596_;
v___y_523_ = v___y_597_;
v___y_524_ = v___y_603_;
v___y_525_ = v___y_604_;
v_a_526_ = v___x_666_;
goto v___jp_515_;
}
}
else
{
lean_dec(v___y_601_);
v___y_529_ = v___y_592_;
v___y_530_ = v___y_600_;
v___y_531_ = v___y_605_;
v___y_532_ = v___y_593_;
v___y_533_ = v___y_595_;
v___y_534_ = v___x_638_;
v___y_535_ = v___y_596_;
v___y_536_ = v___y_597_;
v___y_537_ = v___y_603_;
v___y_538_ = v___y_604_;
v_a_539_ = v___y_639_;
goto v___jp_528_;
}
}
}
else
{
uint8_t v_tag_667_; 
lean_dec(v___y_601_);
lean_dec(v___y_598_);
lean_dec_ref(v___y_592_);
v_tag_667_ = 1;
struct lean_results_1 _res = {v___y_605_, v_tag_667_};
return _res;
}
}
v_resetjp_670_:
{
lean_object* v_desc_673_; lean_object* v_diagnostics_674_; lean_object* v_infoTree_x3f_675_; lean_object* v_desc_677_; lean_object* v___y_678_; lean_object* v___y_679_; lean_object* v___x_745_; 
v_desc_673_ = lean_ctor_get(v_element_668_, 0);
lean_inc_ref(v_desc_673_);
v_diagnostics_674_ = lean_ctor_get(v_element_668_, 1);
lean_inc_ref(v_diagnostics_674_);
v_infoTree_x3f_675_ = lean_ctor_get(v_element_668_, 2);
lean_inc(v_infoTree_x3f_675_);
lean_dec_ref(v_element_668_);
v___x_745_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_745_, 0, v_desc_673_);
if (!lean_is_scalar(v_range_x3f_489_))
{
lean_object* v_toCold_748_; lean_object* v_range_749_; lean_object* v___x_751_; uint8_t v_isShared_752_; uint8_t v_isSharedCheck_807_; 
v_toCold_748_ = lean_ctor_get(v_a_491_, 0);
v_range_749_ = lean_ctor_get(v_range_x3f_489_, 0);
v_isSharedCheck_807_ = !lean_is_exclusive(v_range_x3f_489_);
if (v_isSharedCheck_807_ == 0)
{
v___x_751_ = v_range_x3f_489_;
v_isShared_752_ = v_isSharedCheck_807_;
goto v_resetjp_750_;
}
else
{
lean_inc(v_range_749_);
lean_dec(v_range_x3f_489_);
v___x_751_ = lean_box(0);
v_isShared_752_ = v_isSharedCheck_807_;
goto v_resetjp_750_;
}
v_resetjp_750_:
{
lean_object* v_fileMap_753_; lean_object* v_start_754_; lean_object* v_stop_755_; lean_object* v___x_757_; uint8_t v_isShared_758_; uint8_t v_isSharedCheck_806_; 
v_fileMap_753_ = lean_ctor_get(v_toCold_748_, 1);
v_start_754_ = lean_ctor_get(v_range_749_, 0);
v_stop_755_ = lean_ctor_get(v_range_749_, 1);
v_isSharedCheck_806_ = !lean_is_exclusive(v_range_749_);
if (v_isSharedCheck_806_ == 0)
{
v___x_757_ = v_range_749_;
v_isShared_758_ = v_isSharedCheck_806_;
goto v_resetjp_756_;
}
else
{
lean_inc(v_stop_755_);
lean_inc(v_start_754_);
lean_dec(v_range_749_);
v___x_757_ = lean_box(0);
v_isShared_758_ = v_isSharedCheck_806_;
goto v_resetjp_756_;
}
v_resetjp_756_:
{
lean_object* v___x_759_; lean_object* v_line_760_; lean_object* v_column_761_; lean_object* v___x_763_; uint8_t v_isShared_764_; uint8_t v_isSharedCheck_805_; 
lean_inc_ref(v_fileMap_753_);
v___x_759_ = l_Lean_FileMap_toPosition(v_fileMap_753_, v_start_754_);
lean_dec(v_start_754_);
v_line_760_ = lean_ctor_get(v___x_759_, 0);
v_column_761_ = lean_ctor_get(v___x_759_, 1);
v_isSharedCheck_805_ = !lean_is_exclusive(v___x_759_);
if (v_isSharedCheck_805_ == 0)
{
v___x_763_ = v___x_759_;
v_isShared_764_ = v_isSharedCheck_805_;
goto v_resetjp_762_;
}
else
{
lean_inc(v_column_761_);
lean_inc(v_line_760_);
lean_dec(v___x_759_);
v___x_763_ = lean_box(0);
v_isShared_764_ = v_isSharedCheck_805_;
goto v_resetjp_762_;
}
v_resetjp_762_:
{
lean_object* v___x_765_; lean_object* v_line_766_; lean_object* v_column_767_; lean_object* v___x_769_; uint8_t v_isShared_770_; uint8_t v_isSharedCheck_804_; 
lean_inc_ref(v_fileMap_753_);
v___x_765_ = l_Lean_FileMap_toPosition(v_fileMap_753_, v_stop_755_);
lean_dec(v_stop_755_);
v_line_766_ = lean_ctor_get(v___x_765_, 0);
v_column_767_ = lean_ctor_get(v___x_765_, 1);
v_isSharedCheck_804_ = !lean_is_exclusive(v___x_765_);
if (v_isSharedCheck_804_ == 0)
{
v___x_769_ = v___x_765_;
v_isShared_770_ = v_isSharedCheck_804_;
goto v_resetjp_768_;
}
else
{
lean_inc(v_column_767_);
lean_inc(v_line_766_);
lean_dec(v___x_765_);
v___x_769_ = lean_box(0);
v_isShared_770_ = v_isSharedCheck_804_;
goto v_resetjp_768_;
}
v_resetjp_768_:
{
lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___x_774_; 
v___x_771_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__14));
v___x_772_ = l_Nat_reprFast(v_line_760_);
lean_dec(v_line_760_);
if (v_isShared_752_ == 0)
{
lean_ctor_set_tag(v___x_751_, 3);
lean_ctor_set(v___x_751_, 0, v___x_772_);
v___x_774_ = v___x_751_;
goto v_reusejp_773_;
}
else
{
lean_object* v_reuseFailAlloc_803_; 
v_reuseFailAlloc_803_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_803_, 0, v___x_772_);
v___x_774_ = v_reuseFailAlloc_803_;
goto v_reusejp_773_;
}
v_reusejp_773_:
{
lean_object* v___x_776_; 
if (v_isShared_770_ == 0)
{
lean_ctor_set_tag(v___x_769_, 5);
lean_ctor_set(v___x_769_, 1, v___x_774_);
lean_ctor_set(v___x_769_, 0, v___x_771_);
v___x_776_ = v___x_769_;
goto v_reusejp_775_;
}
else
{
lean_object* v_reuseFailAlloc_802_; 
v_reuseFailAlloc_802_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_802_, 0, v___x_771_);
lean_ctor_set(v_reuseFailAlloc_802_, 1, v___x_774_);
v___x_776_ = v_reuseFailAlloc_802_;
goto v_reusejp_775_;
}
v_reusejp_775_:
{
lean_object* v___x_777_; lean_object* v___x_779_; 
v___x_777_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__16));
if (v_isShared_764_ == 0)
{
lean_ctor_set_tag(v___x_763_, 5);
lean_ctor_set(v___x_763_, 1, v___x_777_);
lean_ctor_set(v___x_763_, 0, v___x_776_);
v___x_779_ = v___x_763_;
goto v_reusejp_778_;
}
else
{
lean_object* v_reuseFailAlloc_801_; 
v_reuseFailAlloc_801_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_801_, 0, v___x_776_);
lean_ctor_set(v_reuseFailAlloc_801_, 1, v___x_777_);
v___x_779_ = v_reuseFailAlloc_801_;
goto v_reusejp_778_;
}
v_reusejp_778_:
{
lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_783_; 
v___x_780_ = l_Nat_reprFast(v_column_761_);
lean_dec(v_column_761_);
v___x_781_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_781_, 0, v___x_780_);
if (v_isShared_758_ == 0)
{
lean_ctor_set_tag(v___x_757_, 5);
lean_ctor_set(v___x_757_, 1, v___x_781_);
lean_ctor_set(v___x_757_, 0, v___x_779_);
v___x_783_ = v___x_757_;
goto v_reusejp_782_;
}
else
{
lean_object* v_reuseFailAlloc_800_; 
v_reuseFailAlloc_800_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_800_, 0, v___x_779_);
lean_ctor_set(v_reuseFailAlloc_800_, 1, v___x_781_);
v___x_783_ = v_reuseFailAlloc_800_;
goto v_reusejp_782_;
}
v_reusejp_782_:
{
lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; 
v___x_784_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__18));
v___x_785_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_785_, 0, v___x_783_);
lean_ctor_set(v___x_785_, 1, v___x_784_);
v___x_786_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__20));
v___x_787_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_787_, 0, v___x_785_);
lean_ctor_set(v___x_787_, 1, v___x_786_);
v___x_788_ = l_Nat_reprFast(v_line_766_);
lean_dec(v_line_766_);
v___x_789_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_789_, 0, v___x_788_);
v___x_790_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_790_, 0, v___x_771_);
lean_ctor_set(v___x_790_, 1, v___x_789_);
v___x_791_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_791_, 0, v___x_790_);
lean_ctor_set(v___x_791_, 1, v___x_777_);
v___x_792_ = l_Nat_reprFast(v_column_767_);
lean_dec(v_column_767_);
v___x_793_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_793_, 0, v___x_792_);
v___x_794_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_794_, 0, v___x_791_);
lean_ctor_set(v___x_794_, 1, v___x_793_);
v___x_795_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_795_, 0, v___x_794_);
lean_ctor_set(v___x_795_, 1, v___x_784_);
v___x_796_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_796_, 0, v___x_787_);
lean_ctor_set(v___x_796_, 1, v___x_795_);
v___x_797_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__22));
v___x_798_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_798_, 0, v___x_796_);
lean_ctor_set(v___x_798_, 1, v___x_797_);
v___x_799_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_799_, 0, v___x_745_);
lean_ctor_set(v___x_799_, 1, v___x_798_);
v_desc_677_ = v___x_799_;
v___y_678_ = v_a_491_;
v___y_679_ = v_a_492_;
goto v___jp_676_;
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
switch(lean_unbox(v_range_x3f_489_))
{
case 0:
{
lean_object* v___x_746_; lean_object* v___x_747_; 
v___x_746_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__12));
v___x_747_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_747_, 0, v___x_745_);
lean_ctor_set(v___x_747_, 1, v___x_746_);
v_desc_677_ = v___x_747_;
v___y_678_ = v_a_491_;
v___y_679_ = v_a_492_;
goto v___jp_676_;
}
case 2:
{
lean_object* v___x_808_; lean_object* v___x_809_; 
v___x_808_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__24));
v___x_809_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_809_, 0, v___x_745_);
lean_ctor_set(v___x_809_, 1, v___x_808_);
v_desc_677_ = v___x_809_;
v___y_678_ = v_a_491_;
v___y_679_ = v_a_492_;
goto v___jp_676_;
}
default: LEAN_UNREACHABLE();
}
v___jp_676_:
{
lean_object* v_msgLog_680_; lean_object* v___x_682_; uint8_t v_isShared_683_; uint8_t v_isSharedCheck_743_; 
v_msgLog_680_ = lean_ctor_get(v_diagnostics_674_, 0);
v_isSharedCheck_743_ = !lean_is_exclusive(v_diagnostics_674_);
if (v_isSharedCheck_743_ == 0)
{
lean_object* v_unused_744_; 
v_unused_744_ = lean_ctor_get(v_diagnostics_674_, 1);
lean_dec(v_unused_744_);
v___x_682_ = v_diagnostics_674_;
v_isShared_683_ = v_isSharedCheck_743_;
goto v_resetjp_681_;
}
else
{
lean_inc(v_msgLog_680_);
lean_dec(v_diagnostics_674_);
v___x_682_ = lean_box(0);
v_isShared_683_ = v_isSharedCheck_743_;
goto v_resetjp_681_;
}
v_resetjp_681_:
{
lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___y_686_; uint8_t v___y_687_; 
v___x_684_ = l_Lean_MessageLog_toList(v_msgLog_680_);
lean_dec_ref(v_msgLog_680_);
v___x_685_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__0___redArg(v___x_684_, v___x_685_);
v___y_686_ = _res.v0;
v___y_687_ = _res.v1;
}
if (v___y_687_ == 0)
{
lean_object* v_toCold_688_; lean_object* v_options_689_; lean_object* v_ref_690_; lean_object* v_inheritedTraceOptions_691_; uint8_t v_hasTrace_692_; lean_object* v___x_693_; 
v_toCold_688_ = lean_ctor_get(v___y_678_, 0);
v_options_689_ = lean_ctor_get(v_toCold_688_, 2);
v_ref_690_ = lean_ctor_get(v___y_678_, 2);
v_inheritedTraceOptions_691_ = lean_ctor_get(v_toCold_688_, 11);
v_hasTrace_692_ = lean_ctor_get_uint8(v_options_689_, sizeof(void*)*1);
v___x_693_ = lean_array_to_list(v_children_669_);
if (v_hasTrace_692_ == 0)
{
lean_object* v___y_694_; uint8_t v___y_695_; 
lean_dec(v___y_686_);
lean_del_object(v___x_682_);
lean_dec(v_desc_677_);
lean_dec(v_infoTree_x3f_675_);
lean_del_object(v___x_671_);
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__1(v___x_693_, v___y_678_, v___y_679_);
v___y_694_ = _res.v0;
v___y_695_ = _res.v1;
}
if (v___y_695_ == 0)
{
lean_object* v___x_696_; uint8_t v_tag_697_; 
lean_dec(v___y_694_);
v___x_696_ = lean_box(0);
v_tag_697_ = 0;
struct lean_results_1 _res = {v___x_696_, v_tag_697_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_694_, v___y_695_};
return _res;
}
}
else
{
lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_702_; 
v___x_698_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__3));
v___x_699_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__5));
v___x_700_ = l_Std_Format_prefixJoin___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__3(v___x_699_, v___y_686_);
if (v_isShared_683_ == 0)
{
lean_ctor_set_tag(v___x_682_, 5);
lean_ctor_set(v___x_682_, 1, v___x_700_);
lean_ctor_set(v___x_682_, 0, v_desc_677_);
v___x_702_ = v___x_682_;
goto v_reusejp_701_;
}
else
{
lean_object* v_reuseFailAlloc_741_; 
v_reuseFailAlloc_741_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_741_, 0, v_desc_677_);
lean_ctor_set(v_reuseFailAlloc_741_, 1, v___x_700_);
v___x_702_ = v_reuseFailAlloc_741_;
goto v_reusejp_701_;
}
v_reusejp_701_:
{
lean_object* v___f_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; uint8_t v___x_707_; 
v___f_703_ = lean_alloc_closure((void*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___lam__0___boxed), 5, 1);
lean_closure_set(v___f_703_, 0, v___x_702_);
v___x_704_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__7));
v___x_705_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2___closed__0));
v___x_706_ = lean_obj_once(&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__8, &l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__8_once, _init_l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__8);
v___x_707_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_691_, v_options_689_, v___x_706_);
if (v___x_707_ == 0)
{
lean_object* v___x_708_; uint8_t v___x_709_; 
v___x_708_ = l_Lean_trace_profiler;
v___x_709_ = l_Lean_Option_get___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__5(v_options_689_, v___x_708_);
if (v___x_709_ == 0)
{
lean_object* v___y_710_; uint8_t v___y_711_; 
lean_dec_ref(v___f_703_);
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__1(v___x_693_, v___y_678_, v___y_679_);
v___y_710_ = _res.v0;
v___y_711_ = _res.v1;
}
if (v___y_711_ == 0)
{
lean_dec(v___y_710_);
if (lean_obj_tag(v_infoTree_x3f_675_) == 1)
{
lean_object* v_val_712_; lean_object* v___x_714_; uint8_t v_isShared_715_; uint8_t v_isSharedCheck_738_; 
v_val_712_ = lean_ctor_get(v_infoTree_x3f_675_, 0);
v_isSharedCheck_738_ = !lean_is_exclusive(v_infoTree_x3f_675_);
if (v_isSharedCheck_738_ == 0)
{
v___x_714_ = v_infoTree_x3f_675_;
v_isShared_715_ = v_isSharedCheck_738_;
goto v_resetjp_713_;
}
else
{
lean_inc(v_val_712_);
lean_dec(v_infoTree_x3f_675_);
v___x_714_ = lean_box(0);
v_isShared_715_ = v_isSharedCheck_738_;
goto v_resetjp_713_;
}
v_resetjp_713_:
{
lean_object* v___x_716_; lean_object* v___x_717_; uint8_t v___x_718_; 
v___x_716_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__9));
v___x_717_ = lean_obj_once(&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__10, &l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__10_once, _init_l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__10);
v___x_718_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_691_, v_options_689_, v___x_717_);
if (v___x_718_ == 0)
{
lean_object* v___x_719_; uint8_t v_tag_720_; 
lean_del_object(v___x_714_);
lean_dec(v_val_712_);
lean_del_object(v___x_671_);
v___x_719_ = lean_box(0);
v_tag_720_ = 0;
struct lean_results_1 _res = {v___x_719_, v_tag_720_};
return _res;
}
else
{
lean_object* v___x_721_; lean_object* v___y_722_; uint8_t v___y_723_; 
v___x_721_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_InfoTree_format(v_val_712_, v___x_721_);
v___y_722_ = _res.v0;
v___y_723_ = _res.v1;
}
if (v___y_723_ == 0)
{
lean_object* v___x_725_; 
lean_del_object(v___x_671_);
if (v_isShared_715_ == 0)
{
lean_ctor_set_tag(v___x_714_, 0);
lean_ctor_set(v___x_714_, 0, v___y_722_);
v___x_725_ = v___x_714_;
goto v_reusejp_724_;
}
else
{
lean_object* v_reuseFailAlloc_728_; 
v_reuseFailAlloc_728_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_728_, 0, v___y_722_);
v___x_725_ = v_reuseFailAlloc_728_;
goto v_reusejp_724_;
}
v_reusejp_724_:
{
return l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2(v___x_716_, v___x_725_, v___y_678_, v___y_679_);
}
}
else
{
lean_object* v___x_729_; lean_object* v___x_731_; 
v___x_729_ = lean_io_error_to_string(v___y_722_);
if (v_isShared_715_ == 0)
{
lean_ctor_set_tag(v___x_714_, 3);
lean_ctor_set(v___x_714_, 0, v___x_729_);
v___x_731_ = v___x_714_;
goto v_reusejp_730_;
}
else
{
lean_object* v_reuseFailAlloc_737_; 
v_reuseFailAlloc_737_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_737_, 0, v___x_729_);
v___x_731_ = v_reuseFailAlloc_737_;
goto v_reusejp_730_;
}
v_reusejp_730_:
{
lean_object* v___x_732_; lean_object* v___x_734_; 
v___x_732_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_732_, 0, v___x_731_);
lean_inc(v_ref_690_);
if (v_isShared_672_ == 0)
{
lean_ctor_set(v___x_671_, 1, v___x_732_);
lean_ctor_set(v___x_671_, 0, v_ref_690_);
v___x_734_ = v___x_671_;
goto v_reusejp_733_;
}
else
{
lean_object* v_reuseFailAlloc_736_; 
v_reuseFailAlloc_736_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_736_, 0, v_ref_690_);
lean_ctor_set(v_reuseFailAlloc_736_, 1, v___x_732_);
v___x_734_ = v_reuseFailAlloc_736_;
goto v_reusejp_733_;
}
v_reusejp_733_:
{
uint8_t v_tag_735_; 
v_tag_735_ = 1;
struct lean_results_1 _res = {v___x_734_, v_tag_735_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___x_739_; uint8_t v_tag_740_; 
lean_dec(v_infoTree_x3f_675_);
lean_del_object(v___x_671_);
v___x_739_ = lean_box(0);
v_tag_740_ = 0;
struct lean_results_1 _res = {v___x_739_, v_tag_740_};
return _res;
}
}
else
{
lean_dec(v_infoTree_x3f_675_);
lean_del_object(v___x_671_);
struct lean_results_1 _res = {v___y_710_, v___y_711_};
return _res;
}
}
else
{
lean_del_object(v___x_671_);
v___y_592_ = v___f_703_;
v___y_593_ = v___x_707_;
v___y_594_ = v_inheritedTraceOptions_691_;
v___y_595_ = v___x_704_;
v___y_596_ = v_options_689_;
v___y_597_ = v___y_679_;
v___y_598_ = v___x_693_;
v___y_599_ = v_ref_690_;
v___y_600_ = v_hasTrace_692_;
v___y_601_ = v_infoTree_x3f_675_;
v___y_602_ = v___x_698_;
v___y_603_ = v___x_705_;
v___y_604_ = v___y_678_;
goto v___jp_591_;
}
}
else
{
lean_del_object(v___x_671_);
v___y_592_ = v___f_703_;
v___y_593_ = v___x_707_;
v___y_594_ = v_inheritedTraceOptions_691_;
v___y_595_ = v___x_704_;
v___y_596_ = v_options_689_;
v___y_597_ = v___y_679_;
v___y_598_ = v___x_693_;
v___y_599_ = v_ref_690_;
v___y_600_ = v_hasTrace_692_;
v___y_601_ = v_infoTree_x3f_675_;
v___y_602_ = v___x_698_;
v___y_603_ = v___x_705_;
v___y_604_ = v___y_678_;
goto v___jp_591_;
}
}
}
}
else
{
uint8_t v_tag_742_; 
lean_del_object(v___x_682_);
lean_dec(v_desc_677_);
lean_dec(v_infoTree_x3f_675_);
lean_del_object(v___x_671_);
lean_dec_ref(v_children_669_);
v_tag_742_ = 1;
struct lean_results_1 _res = {v___y_686_, v_tag_742_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__1(lean_object* v_as_811_, lean_object* v___y_812_, lean_object* v___y_813_){
_start:
{
if (!lean_is_scalar(v_as_811_))
{
lean_object* v_head_817_; lean_object* v_tail_818_; lean_object* v_reportingRange_819_; lean_object* v___x_820_; lean_object* v___y_821_; uint8_t v___y_822_; 
v_head_817_ = lean_ctor_get(v_as_811_, 0);
lean_inc(v_head_817_);
v_tail_818_ = lean_ctor_get(v_as_811_, 1);
lean_inc(v_tail_818_);
lean_dec_ref_known(v_as_811_, 2);
v_reportingRange_819_ = lean_ctor_get(v_head_817_, 1);
lean_inc(v_reportingRange_819_);
v___x_820_ = l_Lean_Language_SnapshotTask_get___redArg(v_head_817_);
{
struct lean_results_1 _res = l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go(v_reportingRange_819_, v___x_820_, v___y_812_, v___y_813_);
v___y_821_ = _res.v0;
v___y_822_ = _res.v1;
}
if (v___y_822_ == 0)
{
lean_dec(v___y_821_);
v_as_811_ = v_tail_818_;
goto _start;
}
else
{
lean_dec(v_tail_818_);
struct lean_results_1 _res = {v___y_821_, v___y_822_};
return _res;
}
}
else
{
lean_object* v___x_815_; uint8_t v_tag_816_; 
v___x_815_ = lean_box(0);
v_tag_816_ = 0;
struct lean_results_1 _res = {v___x_815_, v_tag_816_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__1___boxed(lean_object* v_as_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_){
_start:
{
lean_object* v_res_829_; 
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__1(v_as_825_, v___y_826_, v___y_827_);
v_res_829_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_829_, 0, _res.v0);
}
lean_dec(v___y_827_);
lean_dec_ref(v___y_826_);
return v_res_829_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___boxed(lean_object* v_range_x3f_830_, lean_object* v_s_831_, lean_object* v_a_832_, lean_object* v_a_833_, lean_object* v_a_834_){
_start:
{
lean_object* v_res_835_; 
{
struct lean_results_1 _res = l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go(v_range_x3f_830_, v_s_831_, v_a_832_, v_a_833_);
v_res_835_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_835_, 0, _res.v0);
}
lean_dec(v_a_833_);
lean_dec_ref(v_a_832_);
return v_res_835_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__0(lean_object* v_x_836_, lean_object* v_x_837_, lean_object* v___y_838_, lean_object* v___y_839_){
_start:
{
return l_List_mapM_loop___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__0___redArg(v_x_836_, v_x_837_);
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__0___boxed(lean_object* v_x_843_, lean_object* v_x_844_, lean_object* v___y_845_, lean_object* v___y_846_, lean_object* v___y_847_){
_start:
{
lean_object* v_res_848_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__0(v_x_843_, v_x_844_, v___y_845_, v___y_846_);
v_res_848_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_848_, 0, _res.v0);
}
lean_dec(v___y_846_);
lean_dec_ref(v___y_845_);
return v_res_848_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__9(lean_object* v_00_u03b1_849_, lean_object* v_x_850_, lean_object* v___y_851_, lean_object* v___y_852_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__9___redArg(v_x_850_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__9___boxed(lean_object* v_00_u03b1_856_, lean_object* v_x_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_){
_start:
{
lean_object* v_res_861_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__9(v_00_u03b1_856_, v_x_857_, v___y_858_, v___y_859_);
v_res_861_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_861_, 0, _res.v0);
}
lean_dec(v___y_859_);
lean_dec_ref(v___y_858_);
lean_dec_ref(v_x_857_);
return v_res_861_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Language_SnapshotTree_trace(lean_object* v_s_862_, lean_object* v_a_863_, lean_object* v_a_864_){
_start:
{
lean_object* v___x_866_; 
v___x_866_ = lean_box(2);
return l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go(v___x_866_, v_s_862_, v_a_863_, v_a_864_);
}
}
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTree_trace___boxed(lean_object* v_s_869_, lean_object* v_a_870_, lean_object* v_a_871_, lean_object* v_a_872_){
_start:
{
lean_object* v_res_873_; 
{
struct lean_results_1 _res = l_Lean_Language_SnapshotTree_trace(v_s_869_, v_a_870_, v_a_871_);
v_res_873_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_873_, 0, _res.v0);
}
lean_dec(v_a_871_);
lean_dec_ref(v_a_870_);
return v_res_873_;
}
}
lean_object* runtime_initialize_Lean_Elab_InfoTree(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Format_Macro(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Language_Util(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_InfoTree(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Format_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Language_Util(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_InfoTree(uint8_t builtin);
lean_object* initialize_Init_Data_Format_Macro(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Language_Util(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_InfoTree(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Format_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Language_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Language_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Language_Util(builtin);
}
#ifdef __cplusplus
}
#endif
