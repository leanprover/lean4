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
lean_object* l_Lean_Elab_InfoTree_format(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_prefixJoin___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__3_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_prefixJoin___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__9___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__9___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__11(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__11___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__8_spec__9(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__8_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__10(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__10___boxed(lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTree_trace(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4___redArg(lean_object* v___y_10_){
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
lean_object* v___x_38_; lean_object* v___x_39_; 
v___x_38_ = lean_st_ref_put(v___y_10_, v___x_37_);
v___x_39_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_39_, 0, v_traces_14_);
return v___x_39_;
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
v_res_47_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4___redArg(v___y_45_);
lean_dec(v___y_45_);
return v_res_47_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4(lean_object* v___y_48_, lean_object* v___y_49_){
_start:
{
lean_object* v___x_51_; 
v___x_51_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4___redArg(v___y_49_);
return v___x_51_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4___boxed(lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_){
_start:
{
lean_object* v_res_55_; 
v_res_55_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4(v___y_52_, v___y_53_);
lean_dec(v___y_53_);
lean_dec_ref(v___y_52_);
return v_res_55_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__5(lean_object* v_opts_56_, lean_object* v_opt_57_){
_start:
{
lean_object* v_name_58_; lean_object* v_defValue_59_; lean_object* v_map_60_; lean_object* v___x_61_; 
v_name_58_ = lean_ctor_get(v_opt_57_, 0);
v_defValue_59_ = lean_ctor_get(v_opt_57_, 1);
v_map_60_ = lean_ctor_get(v_opts_56_, 0);
v___x_61_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_60_, v_name_58_);
if (!lean_is_scalar(v___x_61_))
{
lean_object* v_val_63_; 
v_val_63_ = lean_ctor_get(v___x_61_, 0);
lean_inc(v_val_63_);
lean_dec_ref_known(v___x_61_, 1);
if (lean_obj_tag(v_val_63_) == 1)
{
uint8_t v_v_64_; 
v_v_64_ = lean_ctor_get_uint8(v_val_63_, 0);
lean_dec_ref_known(v_val_63_, 0);
return v_v_64_;
}
else
{
uint8_t v___x_65_; 
lean_dec(v_val_63_);
v___x_65_ = lean_unbox(v_defValue_59_);
return v___x_65_;
}
}
else
{
uint8_t v___x_62_; 
v___x_62_ = lean_unbox(v_defValue_59_);
return v___x_62_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__5___boxed(lean_object* v_opts_66_, lean_object* v_opt_67_){
_start:
{
uint8_t v_res_68_; lean_object* v_r_69_; 
v_res_68_ = l_Lean_Option_get___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__5(v_opts_66_, v_opt_67_);
lean_dec_ref(v_opt_67_);
lean_dec_ref(v_opts_66_);
v_r_69_ = lean_box(v_res_68_);
return v_r_69_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___lam__0(lean_object* v___x_70_, lean_object* v_x_71_, lean_object* v___y_72_, lean_object* v___y_73_){
_start:
{
lean_object* v___x_75_; lean_object* v___x_76_; 
v___x_75_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_75_, 0, v___x_70_);
v___x_76_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_76_, 0, v___x_75_);
return v___x_76_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___lam__0___boxed(lean_object* v___x_77_, lean_object* v_x_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_){
_start:
{
lean_object* v_res_82_; 
v_res_82_ = l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___lam__0(v___x_77_, v_x_78_, v___y_79_, v___y_80_);
lean_dec(v___y_80_);
lean_dec_ref(v___y_79_);
lean_dec_ref(v_x_78_);
return v_res_82_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__0(void){
_start:
{
lean_object* v___x_83_; 
v___x_83_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_83_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__1(void){
_start:
{
lean_object* v___x_84_; lean_object* v___x_85_; 
v___x_84_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__0);
v___x_85_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_85_, 0, v___x_84_);
return v___x_85_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__2(void){
_start:
{
lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; 
v___x_86_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__1);
v___x_87_ = lean_unsigned_to_nat(0u);
v___x_88_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_88_, 0, v___x_87_);
lean_ctor_set(v___x_88_, 1, v___x_87_);
lean_ctor_set(v___x_88_, 2, v___x_87_);
lean_ctor_set(v___x_88_, 3, v___x_87_);
lean_ctor_set(v___x_88_, 4, v___x_86_);
lean_ctor_set(v___x_88_, 5, v___x_86_);
lean_ctor_set(v___x_88_, 6, v___x_86_);
lean_ctor_set(v___x_88_, 7, v___x_86_);
lean_ctor_set(v___x_88_, 8, v___x_86_);
lean_ctor_set(v___x_88_, 9, v___x_86_);
lean_ctor_set(v___x_88_, 10, v___x_86_);
return v___x_88_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__3(void){
_start:
{
lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; 
v___x_89_ = lean_unsigned_to_nat(32u);
v___x_90_ = lean_mk_empty_array_with_capacity(v___x_89_);
v___x_91_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_91_, 0, v___x_90_);
return v___x_91_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__4(void){
_start:
{
size_t v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; 
v___x_92_ = ((size_t)5ULL);
v___x_93_ = lean_unsigned_to_nat(0u);
v___x_94_ = lean_unsigned_to_nat(32u);
v___x_95_ = lean_mk_empty_array_with_capacity(v___x_94_);
v___x_96_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__3);
v___x_97_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_97_, 0, v___x_96_);
lean_ctor_set(v___x_97_, 1, v___x_95_);
lean_ctor_set(v___x_97_, 2, v___x_93_);
lean_ctor_set(v___x_97_, 3, v___x_93_);
lean_ctor_set_usize(v___x_97_, 4, v___x_92_);
return v___x_97_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__5(void){
_start:
{
lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; 
v___x_98_ = lean_box(1);
v___x_99_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__4);
v___x_100_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__1);
v___x_101_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_101_, 0, v___x_100_);
lean_ctor_set(v___x_101_, 1, v___x_99_);
lean_ctor_set(v___x_101_, 2, v___x_98_);
return v___x_101_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2(lean_object* v_msgData_102_, lean_object* v___y_103_, lean_object* v___y_104_){
_start:
{
lean_object* v___x_106_; lean_object* v_toCold_107_; lean_object* v_env_108_; lean_object* v_options_109_; uint8_t v___x_110_; lean_object* v_env_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; 
v___x_106_ = lean_st_ref_get(v___y_104_);
v_toCold_107_ = lean_ctor_get(v___y_103_, 0);
v_env_108_ = lean_ctor_get(v___x_106_, 0);
lean_inc_ref(v_env_108_);
lean_dec(v___x_106_);
v_options_109_ = lean_ctor_get(v_toCold_107_, 2);
v___x_110_ = 0;
v_env_111_ = l_Lean_Environment_setRecordingDeps(v_env_108_, v___x_110_);
v___x_112_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__2);
v___x_113_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___closed__5);
lean_inc_ref(v_options_109_);
v___x_114_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_114_, 0, v_env_111_);
lean_ctor_set(v___x_114_, 1, v___x_112_);
lean_ctor_set(v___x_114_, 2, v___x_113_);
lean_ctor_set(v___x_114_, 3, v_options_109_);
v___x_115_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_115_, 0, v___x_114_);
lean_ctor_set(v___x_115_, 1, v_msgData_102_);
v___x_116_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_116_, 0, v___x_115_);
return v___x_116_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2___boxed(lean_object* v_msgData_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_){
_start:
{
lean_object* v_res_121_; 
v_res_121_ = l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2(v_msgData_117_, v___y_118_, v___y_119_);
lean_dec(v___y_119_);
lean_dec_ref(v___y_118_);
return v_res_121_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2(lean_object* v_cls_125_, lean_object* v_msg_126_, lean_object* v___y_127_, lean_object* v___y_128_){
_start:
{
lean_object* v_ref_130_; lean_object* v___x_131_; lean_object* v_a_132_; lean_object* v___x_134_; uint8_t v_isShared_135_; uint8_t v_isSharedCheck_177_; 
v_ref_130_ = lean_ctor_get(v___y_127_, 2);
v___x_131_ = l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2(v_msg_126_, v___y_127_, v___y_128_);
v_a_132_ = lean_ctor_get(v___x_131_, 0);
v_isSharedCheck_177_ = !lean_is_exclusive(v___x_131_);
if (v_isSharedCheck_177_ == 0)
{
v___x_134_ = v___x_131_;
v_isShared_135_ = v_isSharedCheck_177_;
goto v_resetjp_133_;
}
else
{
lean_inc(v_a_132_);
lean_dec(v___x_131_);
v___x_134_ = lean_box(0);
v_isShared_135_ = v_isSharedCheck_177_;
goto v_resetjp_133_;
}
v_resetjp_133_:
{
lean_object* v___x_136_; lean_object* v_traceState_137_; lean_object* v_env_138_; lean_object* v_nextMacroScope_139_; lean_object* v_ngen_140_; lean_object* v_auxDeclNGen_141_; lean_object* v_cache_142_; lean_object* v_recordedDeps_143_; lean_object* v_messages_144_; lean_object* v_infoState_145_; lean_object* v_snapshotTasks_146_; lean_object* v___x_148_; uint8_t v_isShared_149_; uint8_t v_isSharedCheck_176_; 
v___x_136_ = lean_st_ref_take(v___y_128_);
v_traceState_137_ = lean_ctor_get(v___x_136_, 4);
v_env_138_ = lean_ctor_get(v___x_136_, 0);
v_nextMacroScope_139_ = lean_ctor_get(v___x_136_, 1);
v_ngen_140_ = lean_ctor_get(v___x_136_, 2);
v_auxDeclNGen_141_ = lean_ctor_get(v___x_136_, 3);
v_cache_142_ = lean_ctor_get(v___x_136_, 5);
v_recordedDeps_143_ = lean_ctor_get(v___x_136_, 6);
v_messages_144_ = lean_ctor_get(v___x_136_, 7);
v_infoState_145_ = lean_ctor_get(v___x_136_, 8);
v_snapshotTasks_146_ = lean_ctor_get(v___x_136_, 9);
v_isSharedCheck_176_ = !lean_is_exclusive(v___x_136_);
if (v_isSharedCheck_176_ == 0)
{
v___x_148_ = v___x_136_;
v_isShared_149_ = v_isSharedCheck_176_;
goto v_resetjp_147_;
}
else
{
lean_inc(v_snapshotTasks_146_);
lean_inc(v_infoState_145_);
lean_inc(v_messages_144_);
lean_inc(v_recordedDeps_143_);
lean_inc(v_cache_142_);
lean_inc(v_traceState_137_);
lean_inc(v_auxDeclNGen_141_);
lean_inc(v_ngen_140_);
lean_inc(v_nextMacroScope_139_);
lean_inc(v_env_138_);
lean_dec(v___x_136_);
v___x_148_ = lean_box(0);
v_isShared_149_ = v_isSharedCheck_176_;
goto v_resetjp_147_;
}
v_resetjp_147_:
{
uint64_t v_tid_150_; lean_object* v_traces_151_; lean_object* v___x_153_; uint8_t v_isShared_154_; uint8_t v_isSharedCheck_175_; 
v_tid_150_ = lean_ctor_get_uint64(v_traceState_137_, sizeof(void*)*1);
v_traces_151_ = lean_ctor_get(v_traceState_137_, 0);
v_isSharedCheck_175_ = !lean_is_exclusive(v_traceState_137_);
if (v_isSharedCheck_175_ == 0)
{
v___x_153_ = v_traceState_137_;
v_isShared_154_ = v_isSharedCheck_175_;
goto v_resetjp_152_;
}
else
{
lean_inc(v_traces_151_);
lean_dec(v_traceState_137_);
v___x_153_ = lean_box(0);
v_isShared_154_ = v_isSharedCheck_175_;
goto v_resetjp_152_;
}
v_resetjp_152_:
{
lean_object* v___x_155_; lean_object* v___x_156_; double v___x_157_; uint8_t v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_166_; 
v___x_155_ = lean_box(0);
v___x_156_ = lean_box(0);
v___x_157_ = lean_float_of_bits(0ULL);
v___x_158_ = 0;
v___x_159_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2___closed__0));
v___x_160_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_160_, 0, v_cls_125_);
lean_ctor_set(v___x_160_, 1, v___x_156_);
lean_ctor_set(v___x_160_, 2, v___x_159_);
lean_ctor_set_float(v___x_160_, sizeof(void*)*3, v___x_157_);
lean_ctor_set_float(v___x_160_, sizeof(void*)*3 + 8, v___x_157_);
lean_ctor_set_uint8(v___x_160_, sizeof(void*)*3 + 16, v___x_158_);
v___x_161_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2___closed__1));
v___x_162_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_162_, 0, v___x_160_);
lean_ctor_set(v___x_162_, 1, v_a_132_);
lean_ctor_set(v___x_162_, 2, v___x_161_);
lean_inc(v_ref_130_);
v___x_163_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_163_, 0, v_ref_130_);
lean_ctor_set(v___x_163_, 1, v___x_162_);
v___x_164_ = l_Lean_PersistentArray_push___redArg(v_traces_151_, v___x_163_);
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 0, v___x_164_);
v___x_166_ = v___x_153_;
goto v_reusejp_165_;
}
else
{
lean_object* v_reuseFailAlloc_174_; 
v_reuseFailAlloc_174_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_174_, 0, v___x_164_);
lean_ctor_set_uint64(v_reuseFailAlloc_174_, sizeof(void*)*1, v_tid_150_);
v___x_166_ = v_reuseFailAlloc_174_;
goto v_reusejp_165_;
}
v_reusejp_165_:
{
lean_object* v___x_168_; 
if (v_isShared_149_ == 0)
{
lean_ctor_set(v___x_148_, 4, v___x_166_);
v___x_168_ = v___x_148_;
goto v_reusejp_167_;
}
else
{
lean_object* v_reuseFailAlloc_173_; 
v_reuseFailAlloc_173_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_173_, 0, v_env_138_);
lean_ctor_set(v_reuseFailAlloc_173_, 1, v_nextMacroScope_139_);
lean_ctor_set(v_reuseFailAlloc_173_, 2, v_ngen_140_);
lean_ctor_set(v_reuseFailAlloc_173_, 3, v_auxDeclNGen_141_);
lean_ctor_set(v_reuseFailAlloc_173_, 4, v___x_166_);
lean_ctor_set(v_reuseFailAlloc_173_, 5, v_cache_142_);
lean_ctor_set(v_reuseFailAlloc_173_, 6, v_recordedDeps_143_);
lean_ctor_set(v_reuseFailAlloc_173_, 7, v_messages_144_);
lean_ctor_set(v_reuseFailAlloc_173_, 8, v_infoState_145_);
lean_ctor_set(v_reuseFailAlloc_173_, 9, v_snapshotTasks_146_);
v___x_168_ = v_reuseFailAlloc_173_;
goto v_reusejp_167_;
}
v_reusejp_167_:
{
lean_object* v___x_169_; lean_object* v___x_171_; 
v___x_169_ = lean_st_ref_put(v___y_128_, v___x_168_);
if (v_isShared_135_ == 0)
{
lean_ctor_set(v___x_134_, 0, v___x_155_);
v___x_171_ = v___x_134_;
goto v_reusejp_170_;
}
else
{
lean_object* v_reuseFailAlloc_172_; 
v_reuseFailAlloc_172_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_172_, 0, v___x_155_);
v___x_171_ = v_reuseFailAlloc_172_;
goto v_reusejp_170_;
}
v_reusejp_170_:
{
return v___x_171_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2___boxed(lean_object* v_cls_178_, lean_object* v_msg_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_){
_start:
{
lean_object* v_res_183_; 
v_res_183_ = l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2(v_cls_178_, v_msg_179_, v___y_180_, v___y_181_);
lean_dec(v___y_181_);
lean_dec_ref(v___y_180_);
return v_res_183_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_prefixJoin___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__3_spec__4(lean_object* v_pre_184_, lean_object* v_x_185_, lean_object* v_x_186_){
_start:
{
if (!lean_is_scalar(v_x_186_))
{
lean_object* v_head_187_; lean_object* v_tail_188_; lean_object* v___x_190_; uint8_t v_isShared_191_; uint8_t v_isSharedCheck_198_; 
v_head_187_ = lean_ctor_get(v_x_186_, 0);
v_tail_188_ = lean_ctor_get(v_x_186_, 1);
v_isSharedCheck_198_ = !lean_is_exclusive(v_x_186_);
if (v_isSharedCheck_198_ == 0)
{
v___x_190_ = v_x_186_;
v_isShared_191_ = v_isSharedCheck_198_;
goto v_resetjp_189_;
}
else
{
lean_inc(v_tail_188_);
lean_inc(v_head_187_);
lean_dec(v_x_186_);
v___x_190_ = lean_box(0);
v_isShared_191_ = v_isSharedCheck_198_;
goto v_resetjp_189_;
}
v_resetjp_189_:
{
lean_object* v___x_193_; 
lean_inc(v_pre_184_);
if (v_isShared_191_ == 0)
{
lean_ctor_set_tag(v___x_190_, 5);
lean_ctor_set(v___x_190_, 1, v_pre_184_);
lean_ctor_set(v___x_190_, 0, v_x_185_);
v___x_193_ = v___x_190_;
goto v_reusejp_192_;
}
else
{
lean_object* v_reuseFailAlloc_197_; 
v_reuseFailAlloc_197_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_197_, 0, v_x_185_);
lean_ctor_set(v_reuseFailAlloc_197_, 1, v_pre_184_);
v___x_193_ = v_reuseFailAlloc_197_;
goto v_reusejp_192_;
}
v_reusejp_192_:
{
lean_object* v___x_194_; lean_object* v___x_195_; 
v___x_194_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_194_, 0, v_head_187_);
v___x_195_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_195_, 0, v___x_193_);
lean_ctor_set(v___x_195_, 1, v___x_194_);
v_x_185_ = v___x_195_;
v_x_186_ = v_tail_188_;
goto _start;
}
}
}
else
{
lean_dec(v_pre_184_);
return v_x_185_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_prefixJoin___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__3(lean_object* v_pre_199_, lean_object* v_x_200_){
_start:
{
if (!lean_is_scalar(v_x_200_))
{
lean_object* v_head_202_; lean_object* v_tail_203_; lean_object* v___x_205_; uint8_t v_isShared_206_; uint8_t v_isSharedCheck_212_; 
v_head_202_ = lean_ctor_get(v_x_200_, 0);
v_tail_203_ = lean_ctor_get(v_x_200_, 1);
v_isSharedCheck_212_ = !lean_is_exclusive(v_x_200_);
if (v_isSharedCheck_212_ == 0)
{
v___x_205_ = v_x_200_;
v_isShared_206_ = v_isSharedCheck_212_;
goto v_resetjp_204_;
}
else
{
lean_inc(v_tail_203_);
lean_inc(v_head_202_);
lean_dec(v_x_200_);
v___x_205_ = lean_box(0);
v_isShared_206_ = v_isSharedCheck_212_;
goto v_resetjp_204_;
}
v_resetjp_204_:
{
lean_object* v___x_207_; lean_object* v___x_209_; 
v___x_207_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_207_, 0, v_head_202_);
lean_inc(v_pre_199_);
if (v_isShared_206_ == 0)
{
lean_ctor_set_tag(v___x_205_, 5);
lean_ctor_set(v___x_205_, 1, v___x_207_);
lean_ctor_set(v___x_205_, 0, v_pre_199_);
v___x_209_ = v___x_205_;
goto v_reusejp_208_;
}
else
{
lean_object* v_reuseFailAlloc_211_; 
v_reuseFailAlloc_211_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_211_, 0, v_pre_199_);
lean_ctor_set(v_reuseFailAlloc_211_, 1, v___x_207_);
v___x_209_ = v_reuseFailAlloc_211_;
goto v_reusejp_208_;
}
v_reusejp_208_:
{
lean_object* v___x_210_; 
v___x_210_ = l_List_foldl___at___00Std_Format_prefixJoin___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__3_spec__4(v_pre_199_, v___x_209_, v_tail_203_);
return v___x_210_;
}
}
}
else
{
lean_object* v___x_201_; 
lean_dec(v_pre_199_);
v___x_201_ = lean_box(0);
return v___x_201_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__0___redArg(lean_object* v_x_213_, lean_object* v_x_214_){
_start:
{
if (!lean_is_scalar(v_x_213_))
{
lean_object* v_head_218_; lean_object* v_tail_219_; lean_object* v___x_221_; uint8_t v_isShared_222_; uint8_t v_isSharedCheck_229_; 
v_head_218_ = lean_ctor_get(v_x_213_, 0);
v_tail_219_ = lean_ctor_get(v_x_213_, 1);
v_isSharedCheck_229_ = !lean_is_exclusive(v_x_213_);
if (v_isSharedCheck_229_ == 0)
{
v___x_221_ = v_x_213_;
v_isShared_222_ = v_isSharedCheck_229_;
goto v_resetjp_220_;
}
else
{
lean_inc(v_tail_219_);
lean_inc(v_head_218_);
lean_dec(v_x_213_);
v___x_221_ = lean_box(0);
v_isShared_222_ = v_isSharedCheck_229_;
goto v_resetjp_220_;
}
v_resetjp_220_:
{
uint8_t v___x_223_; lean_object* v___x_224_; lean_object* v___x_226_; 
v___x_223_ = 0;
v___x_224_ = l_Lean_Message_toString(v_head_218_, v___x_223_);
if (v_isShared_222_ == 0)
{
lean_ctor_set(v___x_221_, 1, v_x_214_);
lean_ctor_set(v___x_221_, 0, v___x_224_);
v___x_226_ = v___x_221_;
goto v_reusejp_225_;
}
else
{
lean_object* v_reuseFailAlloc_228_; 
v_reuseFailAlloc_228_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_228_, 0, v___x_224_);
lean_ctor_set(v_reuseFailAlloc_228_, 1, v_x_214_);
v___x_226_ = v_reuseFailAlloc_228_;
goto v_reusejp_225_;
}
v_reusejp_225_:
{
v_x_213_ = v_tail_219_;
v_x_214_ = v___x_226_;
goto _start;
}
}
}
else
{
lean_object* v___x_216_; lean_object* v___x_217_; 
v___x_216_ = l_List_reverse___redArg(v_x_214_);
v___x_217_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_217_, 0, v___x_216_);
return v___x_217_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__0___redArg___boxed(lean_object* v_x_230_, lean_object* v_x_231_, lean_object* v___y_232_){
_start:
{
lean_object* v_res_233_; 
v_res_233_ = l_List_mapM_loop___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__0___redArg(v_x_230_, v_x_231_);
return v_res_233_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__9___redArg(lean_object* v_x_234_){
_start:
{
if (lean_ptr_tag(v_x_234_) == 0)
{
lean_object* v_a_236_; lean_object* v___x_238_; uint8_t v_isShared_239_; uint8_t v_isSharedCheck_243_; 
v_a_236_ = lean_ctor_get(v_x_234_, 0);
v_isSharedCheck_243_ = !lean_is_exclusive(v_x_234_);
if (v_isSharedCheck_243_ == 0)
{
v___x_238_ = v_x_234_;
v_isShared_239_ = v_isSharedCheck_243_;
goto v_resetjp_237_;
}
else
{
lean_inc(v_a_236_);
lean_dec(v_x_234_);
v___x_238_ = lean_box(0);
v_isShared_239_ = v_isSharedCheck_243_;
goto v_resetjp_237_;
}
v_resetjp_237_:
{
lean_object* v___x_241_; 
if (v_isShared_239_ == 0)
{
lean_ctor_set_tag(v___x_238_, 1);
v___x_241_ = v___x_238_;
goto v_reusejp_240_;
}
else
{
lean_object* v_reuseFailAlloc_242_; 
v_reuseFailAlloc_242_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_242_, 0, v_a_236_);
v___x_241_ = v_reuseFailAlloc_242_;
goto v_reusejp_240_;
}
v_reusejp_240_:
{
return v___x_241_;
}
}
}
else
{
lean_object* v_a_244_; lean_object* v___x_246_; uint8_t v_isShared_247_; uint8_t v_isSharedCheck_251_; 
v_a_244_ = lean_ctor_get(v_x_234_, 0);
v_isSharedCheck_251_ = !lean_is_exclusive(v_x_234_);
if (v_isSharedCheck_251_ == 0)
{
v___x_246_ = v_x_234_;
v_isShared_247_ = v_isSharedCheck_251_;
goto v_resetjp_245_;
}
else
{
lean_inc(v_a_244_);
lean_dec(v_x_234_);
v___x_246_ = lean_box(0);
v_isShared_247_ = v_isSharedCheck_251_;
goto v_resetjp_245_;
}
v_resetjp_245_:
{
lean_object* v___x_249_; 
if (v_isShared_247_ == 0)
{
lean_ctor_set_tag(v___x_246_, 0);
v___x_249_ = v___x_246_;
goto v_reusejp_248_;
}
else
{
lean_object* v_reuseFailAlloc_250_; 
v_reuseFailAlloc_250_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_250_, 0, v_a_244_);
v___x_249_ = v_reuseFailAlloc_250_;
goto v_reusejp_248_;
}
v_reusejp_248_:
{
return v___x_249_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__9___redArg___boxed(lean_object* v_x_252_, lean_object* v___y_253_){
_start:
{
lean_object* v_res_254_; 
v_res_254_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__9___redArg(v_x_252_);
return v_res_254_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__11(lean_object* v_opts_255_, lean_object* v_opt_256_){
_start:
{
lean_object* v_name_257_; lean_object* v_defValue_258_; lean_object* v_map_259_; lean_object* v___x_260_; 
v_name_257_ = lean_ctor_get(v_opt_256_, 0);
v_defValue_258_ = lean_ctor_get(v_opt_256_, 1);
v_map_259_ = lean_ctor_get(v_opts_255_, 0);
v___x_260_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_259_, v_name_257_);
if (!lean_is_scalar(v___x_260_))
{
lean_object* v_val_261_; 
v_val_261_ = lean_ctor_get(v___x_260_, 0);
lean_inc(v_val_261_);
lean_dec_ref_known(v___x_260_, 1);
if (lean_obj_tag(v_val_261_) == 3)
{
lean_object* v_v_262_; 
v_v_262_ = lean_ctor_get(v_val_261_, 0);
lean_inc(v_v_262_);
lean_dec_ref_known(v_val_261_, 1);
return v_v_262_;
}
else
{
lean_dec(v_val_261_);
lean_inc(v_defValue_258_);
return v_defValue_258_;
}
}
else
{
lean_inc(v_defValue_258_);
return v_defValue_258_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__11___boxed(lean_object* v_opts_263_, lean_object* v_opt_264_){
_start:
{
lean_object* v_res_265_; 
v_res_265_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__11(v_opts_263_, v_opt_264_);
lean_dec_ref(v_opt_264_);
lean_dec_ref(v_opts_263_);
return v_res_265_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__8_spec__9(size_t v_sz_266_, size_t v_i_267_, lean_object* v_bs_268_){
_start:
{
uint8_t v___x_269_; 
v___x_269_ = lean_usize_dec_lt(v_i_267_, v_sz_266_);
if (v___x_269_ == 0)
{
return v_bs_268_;
}
else
{
lean_object* v_v_270_; lean_object* v_msg_271_; lean_object* v___x_272_; lean_object* v_bs_x27_273_; size_t v___x_274_; size_t v___x_275_; lean_object* v___x_276_; 
v_v_270_ = lean_array_uget_borrowed(v_bs_268_, v_i_267_);
v_msg_271_ = lean_ctor_get(v_v_270_, 1);
lean_inc_ref(v_msg_271_);
v___x_272_ = lean_unsigned_to_nat(0u);
v_bs_x27_273_ = lean_array_uset(v_bs_268_, v_i_267_, v___x_272_);
v___x_274_ = ((size_t)1ULL);
v___x_275_ = lean_usize_add(v_i_267_, v___x_274_);
v___x_276_ = lean_array_uset(v_bs_x27_273_, v_i_267_, v_msg_271_);
v_i_267_ = v___x_275_;
v_bs_268_ = v___x_276_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__8_spec__9___boxed(lean_object* v_sz_278_, lean_object* v_i_279_, lean_object* v_bs_280_){
_start:
{
size_t v_sz_boxed_281_; size_t v_i_boxed_282_; lean_object* v_res_283_; 
v_sz_boxed_281_ = lean_unbox_usize(v_sz_278_);
lean_dec(v_sz_278_);
v_i_boxed_282_ = lean_unbox_usize(v_i_279_);
lean_dec(v_i_279_);
v_res_283_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__8_spec__9(v_sz_boxed_281_, v_i_boxed_282_, v_bs_280_);
return v_res_283_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__8(lean_object* v_oldTraces_284_, lean_object* v_data_285_, lean_object* v_ref_286_, lean_object* v_msg_287_, lean_object* v___y_288_, lean_object* v___y_289_){
_start:
{
lean_object* v_toCold_291_; lean_object* v_currRecDepth_292_; lean_object* v_ref_293_; uint16_t v_optionFlags_294_; uint8_t v_suppressElabErrors_295_; uint8_t v_checkDeprecated_296_; uint8_t v_isRecordingDeps_297_; lean_object* v_ref_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v_traceState_301_; lean_object* v_traces_302_; lean_object* v___x_303_; size_t v_sz_304_; size_t v___x_305_; lean_object* v___x_306_; lean_object* v_msg_307_; lean_object* v___x_308_; lean_object* v_a_309_; lean_object* v___x_311_; uint8_t v_isShared_312_; uint8_t v_isSharedCheck_347_; 
v_toCold_291_ = lean_ctor_get(v___y_288_, 0);
v_currRecDepth_292_ = lean_ctor_get(v___y_288_, 1);
v_ref_293_ = lean_ctor_get(v___y_288_, 2);
v_optionFlags_294_ = lean_ctor_get_uint16(v___y_288_, sizeof(void*)*3);
v_suppressElabErrors_295_ = lean_ctor_get_uint8(v___y_288_, sizeof(void*)*3 + 2);
v_checkDeprecated_296_ = lean_ctor_get_uint8(v___y_288_, sizeof(void*)*3 + 3);
v_isRecordingDeps_297_ = lean_ctor_get_uint8(v___y_288_, sizeof(void*)*3 + 4);
v_ref_298_ = l_Lean_replaceRef(v_ref_286_, v_ref_293_);
lean_inc(v_currRecDepth_292_);
lean_inc_ref(v_toCold_291_);
v___x_299_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_299_, 0, v_toCold_291_);
lean_ctor_set(v___x_299_, 1, v_currRecDepth_292_);
lean_ctor_set(v___x_299_, 2, v_ref_298_);
lean_ctor_set_uint16(v___x_299_, sizeof(void*)*3, v_optionFlags_294_);
lean_ctor_set_uint8(v___x_299_, sizeof(void*)*3 + 2, v_suppressElabErrors_295_);
lean_ctor_set_uint8(v___x_299_, sizeof(void*)*3 + 3, v_checkDeprecated_296_);
lean_ctor_set_uint8(v___x_299_, sizeof(void*)*3 + 4, v_isRecordingDeps_297_);
v___x_300_ = lean_st_ref_get(v___y_289_);
v_traceState_301_ = lean_ctor_get(v___x_300_, 4);
lean_inc_ref(v_traceState_301_);
lean_dec(v___x_300_);
v_traces_302_ = lean_ctor_get(v_traceState_301_, 0);
lean_inc_ref(v_traces_302_);
lean_dec_ref(v_traceState_301_);
v___x_303_ = l_Lean_PersistentArray_toArray___redArg(v_traces_302_);
lean_dec_ref(v_traces_302_);
v_sz_304_ = lean_array_size(v___x_303_);
v___x_305_ = ((size_t)0ULL);
v___x_306_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__8_spec__9(v_sz_304_, v___x_305_, v___x_303_);
v_msg_307_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_307_, 0, v_data_285_);
lean_ctor_set(v_msg_307_, 1, v_msg_287_);
lean_ctor_set(v_msg_307_, 2, v___x_306_);
v___x_308_ = l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2_spec__2(v_msg_307_, v___x_299_, v___y_289_);
lean_dec_ref_known(v___x_299_, 3);
v_a_309_ = lean_ctor_get(v___x_308_, 0);
v_isSharedCheck_347_ = !lean_is_exclusive(v___x_308_);
if (v_isSharedCheck_347_ == 0)
{
v___x_311_ = v___x_308_;
v_isShared_312_ = v_isSharedCheck_347_;
goto v_resetjp_310_;
}
else
{
lean_inc(v_a_309_);
lean_dec(v___x_308_);
v___x_311_ = lean_box(0);
v_isShared_312_ = v_isSharedCheck_347_;
goto v_resetjp_310_;
}
v_resetjp_310_:
{
lean_object* v___x_313_; lean_object* v_traceState_314_; lean_object* v_env_315_; lean_object* v_nextMacroScope_316_; lean_object* v_ngen_317_; lean_object* v_auxDeclNGen_318_; lean_object* v_cache_319_; lean_object* v_recordedDeps_320_; lean_object* v_messages_321_; lean_object* v_infoState_322_; lean_object* v_snapshotTasks_323_; lean_object* v___x_325_; uint8_t v_isShared_326_; uint8_t v_isSharedCheck_346_; 
v___x_313_ = lean_st_ref_take(v___y_289_);
v_traceState_314_ = lean_ctor_get(v___x_313_, 4);
v_env_315_ = lean_ctor_get(v___x_313_, 0);
v_nextMacroScope_316_ = lean_ctor_get(v___x_313_, 1);
v_ngen_317_ = lean_ctor_get(v___x_313_, 2);
v_auxDeclNGen_318_ = lean_ctor_get(v___x_313_, 3);
v_cache_319_ = lean_ctor_get(v___x_313_, 5);
v_recordedDeps_320_ = lean_ctor_get(v___x_313_, 6);
v_messages_321_ = lean_ctor_get(v___x_313_, 7);
v_infoState_322_ = lean_ctor_get(v___x_313_, 8);
v_snapshotTasks_323_ = lean_ctor_get(v___x_313_, 9);
v_isSharedCheck_346_ = !lean_is_exclusive(v___x_313_);
if (v_isSharedCheck_346_ == 0)
{
v___x_325_ = v___x_313_;
v_isShared_326_ = v_isSharedCheck_346_;
goto v_resetjp_324_;
}
else
{
lean_inc(v_snapshotTasks_323_);
lean_inc(v_infoState_322_);
lean_inc(v_messages_321_);
lean_inc(v_recordedDeps_320_);
lean_inc(v_cache_319_);
lean_inc(v_traceState_314_);
lean_inc(v_auxDeclNGen_318_);
lean_inc(v_ngen_317_);
lean_inc(v_nextMacroScope_316_);
lean_inc(v_env_315_);
lean_dec(v___x_313_);
v___x_325_ = lean_box(0);
v_isShared_326_ = v_isSharedCheck_346_;
goto v_resetjp_324_;
}
v_resetjp_324_:
{
uint64_t v_tid_327_; lean_object* v___x_329_; uint8_t v_isShared_330_; uint8_t v_isSharedCheck_344_; 
v_tid_327_ = lean_ctor_get_uint64(v_traceState_314_, sizeof(void*)*1);
v_isSharedCheck_344_ = !lean_is_exclusive(v_traceState_314_);
if (v_isSharedCheck_344_ == 0)
{
lean_object* v_unused_345_; 
v_unused_345_ = lean_ctor_get(v_traceState_314_, 0);
lean_dec(v_unused_345_);
v___x_329_ = v_traceState_314_;
v_isShared_330_ = v_isSharedCheck_344_;
goto v_resetjp_328_;
}
else
{
lean_dec(v_traceState_314_);
v___x_329_ = lean_box(0);
v_isShared_330_ = v_isSharedCheck_344_;
goto v_resetjp_328_;
}
v_resetjp_328_:
{
lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_335_; 
v___x_331_ = lean_box(0);
v___x_332_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_332_, 0, v_ref_286_);
lean_ctor_set(v___x_332_, 1, v_a_309_);
v___x_333_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_284_, v___x_332_);
if (v_isShared_330_ == 0)
{
lean_ctor_set(v___x_329_, 0, v___x_333_);
v___x_335_ = v___x_329_;
goto v_reusejp_334_;
}
else
{
lean_object* v_reuseFailAlloc_343_; 
v_reuseFailAlloc_343_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_343_, 0, v___x_333_);
lean_ctor_set_uint64(v_reuseFailAlloc_343_, sizeof(void*)*1, v_tid_327_);
v___x_335_ = v_reuseFailAlloc_343_;
goto v_reusejp_334_;
}
v_reusejp_334_:
{
lean_object* v___x_337_; 
if (v_isShared_326_ == 0)
{
lean_ctor_set(v___x_325_, 4, v___x_335_);
v___x_337_ = v___x_325_;
goto v_reusejp_336_;
}
else
{
lean_object* v_reuseFailAlloc_342_; 
v_reuseFailAlloc_342_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_342_, 0, v_env_315_);
lean_ctor_set(v_reuseFailAlloc_342_, 1, v_nextMacroScope_316_);
lean_ctor_set(v_reuseFailAlloc_342_, 2, v_ngen_317_);
lean_ctor_set(v_reuseFailAlloc_342_, 3, v_auxDeclNGen_318_);
lean_ctor_set(v_reuseFailAlloc_342_, 4, v___x_335_);
lean_ctor_set(v_reuseFailAlloc_342_, 5, v_cache_319_);
lean_ctor_set(v_reuseFailAlloc_342_, 6, v_recordedDeps_320_);
lean_ctor_set(v_reuseFailAlloc_342_, 7, v_messages_321_);
lean_ctor_set(v_reuseFailAlloc_342_, 8, v_infoState_322_);
lean_ctor_set(v_reuseFailAlloc_342_, 9, v_snapshotTasks_323_);
v___x_337_ = v_reuseFailAlloc_342_;
goto v_reusejp_336_;
}
v_reusejp_336_:
{
lean_object* v___x_338_; lean_object* v___x_340_; 
v___x_338_ = lean_st_ref_put(v___y_289_, v___x_337_);
if (v_isShared_312_ == 0)
{
lean_ctor_set(v___x_311_, 0, v___x_331_);
v___x_340_ = v___x_311_;
goto v_reusejp_339_;
}
else
{
lean_object* v_reuseFailAlloc_341_; 
v_reuseFailAlloc_341_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_341_, 0, v___x_331_);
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
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__8___boxed(lean_object* v_oldTraces_348_, lean_object* v_data_349_, lean_object* v_ref_350_, lean_object* v_msg_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_){
_start:
{
lean_object* v_res_355_; 
v_res_355_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__8(v_oldTraces_348_, v_data_349_, v_ref_350_, v_msg_351_, v___y_352_, v___y_353_);
lean_dec(v___y_353_);
lean_dec_ref(v___y_352_);
return v_res_355_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__10(lean_object* v_e_356_){
_start:
{
if (lean_ptr_tag(v_e_356_) == 0)
{
uint8_t v___x_357_; 
v___x_357_ = 2;
return v___x_357_;
}
else
{
uint8_t v___x_358_; 
v___x_358_ = 0;
return v___x_358_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__10___boxed(lean_object* v_e_359_){
_start:
{
uint8_t v_res_360_; lean_object* v_r_361_; 
v_res_360_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__10(v_e_359_);
lean_dec_ref(v_e_359_);
v_r_361_ = lean_box(v_res_360_);
return v_r_361_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6___closed__1(void){
_start:
{
lean_object* v___x_363_; lean_object* v___x_364_; 
v___x_363_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6___closed__0));
v___x_364_ = l_Lean_stringToMessageData(v___x_363_);
return v___x_364_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6(lean_object* v_cls_365_, uint8_t v_collapsed_366_, lean_object* v_tag_367_, lean_object* v_opts_368_, uint8_t v_clsEnabled_369_, lean_object* v_oldTraces_370_, lean_object* v_msg_371_, lean_object* v_resStartStop_372_, lean_object* v___y_373_, lean_object* v___y_374_){
_start:
{
lean_object* v_fst_376_; lean_object* v_snd_377_; lean_object* v___y_379_; lean_object* v___y_380_; lean_object* v_data_381_; lean_object* v_fst_384_; lean_object* v_snd_385_; lean_object* v___x_386_; uint8_t v___x_387_; lean_object* v___y_389_; lean_object* v_a_390_; uint8_t v___y_405_; double v___y_437_; 
v_fst_376_ = lean_ctor_get(v_resStartStop_372_, 0);
lean_inc(v_fst_376_);
v_snd_377_ = lean_ctor_get(v_resStartStop_372_, 1);
lean_inc(v_snd_377_);
lean_dec_ref(v_resStartStop_372_);
v_fst_384_ = lean_ctor_get(v_snd_377_, 0);
lean_inc(v_fst_384_);
v_snd_385_ = lean_ctor_get(v_snd_377_, 1);
lean_inc(v_snd_385_);
lean_dec(v_snd_377_);
v___x_386_ = l_Lean_trace_profiler;
v___x_387_ = l_Lean_Option_get___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__5(v_opts_368_, v___x_386_);
if (v___x_387_ == 0)
{
v___y_405_ = v___x_387_;
goto v___jp_404_;
}
else
{
lean_object* v___x_442_; uint8_t v___x_443_; 
v___x_442_ = l_Lean_trace_profiler_useHeartbeats;
v___x_443_ = l_Lean_Option_get___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__5(v_opts_368_, v___x_442_);
if (v___x_443_ == 0)
{
lean_object* v___x_444_; lean_object* v___x_445_; double v___x_446_; double v___x_447_; double v___x_448_; 
v___x_444_ = l_Lean_trace_profiler_threshold;
v___x_445_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__11(v_opts_368_, v___x_444_);
v___x_446_ = lean_float_of_nat(v___x_445_);
lean_dec(v___x_445_);
v___x_447_ = lean_float_of_bits(4652007308841189376ULL);
v___x_448_ = lean_float_div(v___x_446_, v___x_447_);
v___y_437_ = v___x_448_;
goto v___jp_436_;
}
else
{
lean_object* v___x_449_; lean_object* v___x_450_; double v___x_451_; 
v___x_449_ = l_Lean_trace_profiler_threshold;
v___x_450_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__11(v_opts_368_, v___x_449_);
v___x_451_ = lean_float_of_nat(v___x_450_);
lean_dec(v___x_450_);
v___y_437_ = v___x_451_;
goto v___jp_436_;
}
}
v___jp_378_:
{
lean_object* v___x_382_; 
lean_inc(v___y_379_);
v___x_382_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__8(v_oldTraces_370_, v_data_381_, v___y_379_, v___y_380_, v___y_373_, v___y_374_);
if (lean_ptr_tag(v___x_382_) == 0)
{
lean_object* v___x_383_; 
lean_dec_ref_known(v___x_382_, 1);
v___x_383_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__9___redArg(v_fst_376_);
return v___x_383_;
}
else
{
lean_dec(v_fst_376_);
return v___x_382_;
}
}
v___jp_388_:
{
uint8_t v_result_391_; lean_object* v___x_392_; lean_object* v___x_393_; double v___x_394_; lean_object* v_data_395_; 
v_result_391_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__10(v_fst_376_);
v___x_392_ = lean_box(v_result_391_);
v___x_393_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_393_, 0, v___x_392_);
v___x_394_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_367_);
lean_inc_ref(v___x_393_);
lean_inc(v_cls_365_);
v_data_395_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_395_, 0, v_cls_365_);
lean_ctor_set(v_data_395_, 1, v___x_393_);
lean_ctor_set(v_data_395_, 2, v_tag_367_);
lean_ctor_set_float(v_data_395_, sizeof(void*)*3, v___x_394_);
lean_ctor_set_float(v_data_395_, sizeof(void*)*3 + 8, v___x_394_);
lean_ctor_set_uint8(v_data_395_, sizeof(void*)*3 + 16, v_collapsed_366_);
if (v___x_387_ == 0)
{
lean_dec_ref_known(v___x_393_, 1);
lean_dec(v_snd_385_);
lean_dec(v_fst_384_);
lean_dec_ref(v_tag_367_);
lean_dec(v_cls_365_);
v___y_379_ = v___y_389_;
v___y_380_ = v_a_390_;
v_data_381_ = v_data_395_;
goto v___jp_378_;
}
else
{
lean_object* v_data_396_; double v___x_397_; double v___x_398_; 
lean_dec_ref_known(v_data_395_, 3);
v_data_396_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_396_, 0, v_cls_365_);
lean_ctor_set(v_data_396_, 1, v___x_393_);
lean_ctor_set(v_data_396_, 2, v_tag_367_);
v___x_397_ = lean_unbox_float(v_fst_384_);
lean_dec(v_fst_384_);
lean_ctor_set_float(v_data_396_, sizeof(void*)*3, v___x_397_);
v___x_398_ = lean_unbox_float(v_snd_385_);
lean_dec(v_snd_385_);
lean_ctor_set_float(v_data_396_, sizeof(void*)*3 + 8, v___x_398_);
lean_ctor_set_uint8(v_data_396_, sizeof(void*)*3 + 16, v_collapsed_366_);
v___y_379_ = v___y_389_;
v___y_380_ = v_a_390_;
v_data_381_ = v_data_396_;
goto v___jp_378_;
}
}
v___jp_399_:
{
lean_object* v_ref_400_; lean_object* v___x_401_; 
v_ref_400_ = lean_ctor_get(v___y_373_, 2);
lean_inc(v___y_374_);
lean_inc_ref(v___y_373_);
lean_inc(v_fst_376_);
v___x_401_ = lean_apply_4(v_msg_371_, v_fst_376_, v___y_373_, v___y_374_, lean_box(0));
if (lean_ptr_tag(v___x_401_) == 0)
{
lean_object* v_a_402_; 
v_a_402_ = lean_ctor_get(v___x_401_, 0);
lean_inc(v_a_402_);
lean_dec_ref_known(v___x_401_, 1);
v___y_389_ = v_ref_400_;
v_a_390_ = v_a_402_;
goto v___jp_388_;
}
else
{
lean_object* v___x_403_; 
lean_dec_ref_known(v___x_401_, 1);
v___x_403_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6___closed__1);
v___y_389_ = v_ref_400_;
v_a_390_ = v___x_403_;
goto v___jp_388_;
}
}
v___jp_404_:
{
if (v_clsEnabled_369_ == 0)
{
if (v___y_405_ == 0)
{
lean_object* v___x_406_; lean_object* v_traceState_407_; lean_object* v_env_408_; lean_object* v_nextMacroScope_409_; lean_object* v_ngen_410_; lean_object* v_auxDeclNGen_411_; lean_object* v_cache_412_; lean_object* v_recordedDeps_413_; lean_object* v_messages_414_; lean_object* v_infoState_415_; lean_object* v_snapshotTasks_416_; lean_object* v___x_418_; uint8_t v_isShared_419_; uint8_t v_isSharedCheck_435_; 
lean_dec(v_snd_385_);
lean_dec(v_fst_384_);
lean_dec_ref(v_msg_371_);
lean_dec_ref(v_tag_367_);
lean_dec(v_cls_365_);
v___x_406_ = lean_st_ref_take(v___y_374_);
v_traceState_407_ = lean_ctor_get(v___x_406_, 4);
v_env_408_ = lean_ctor_get(v___x_406_, 0);
v_nextMacroScope_409_ = lean_ctor_get(v___x_406_, 1);
v_ngen_410_ = lean_ctor_get(v___x_406_, 2);
v_auxDeclNGen_411_ = lean_ctor_get(v___x_406_, 3);
v_cache_412_ = lean_ctor_get(v___x_406_, 5);
v_recordedDeps_413_ = lean_ctor_get(v___x_406_, 6);
v_messages_414_ = lean_ctor_get(v___x_406_, 7);
v_infoState_415_ = lean_ctor_get(v___x_406_, 8);
v_snapshotTasks_416_ = lean_ctor_get(v___x_406_, 9);
v_isSharedCheck_435_ = !lean_is_exclusive(v___x_406_);
if (v_isSharedCheck_435_ == 0)
{
v___x_418_ = v___x_406_;
v_isShared_419_ = v_isSharedCheck_435_;
goto v_resetjp_417_;
}
else
{
lean_inc(v_snapshotTasks_416_);
lean_inc(v_infoState_415_);
lean_inc(v_messages_414_);
lean_inc(v_recordedDeps_413_);
lean_inc(v_cache_412_);
lean_inc(v_traceState_407_);
lean_inc(v_auxDeclNGen_411_);
lean_inc(v_ngen_410_);
lean_inc(v_nextMacroScope_409_);
lean_inc(v_env_408_);
lean_dec(v___x_406_);
v___x_418_ = lean_box(0);
v_isShared_419_ = v_isSharedCheck_435_;
goto v_resetjp_417_;
}
v_resetjp_417_:
{
uint64_t v_tid_420_; lean_object* v_traces_421_; lean_object* v___x_423_; uint8_t v_isShared_424_; uint8_t v_isSharedCheck_434_; 
v_tid_420_ = lean_ctor_get_uint64(v_traceState_407_, sizeof(void*)*1);
v_traces_421_ = lean_ctor_get(v_traceState_407_, 0);
v_isSharedCheck_434_ = !lean_is_exclusive(v_traceState_407_);
if (v_isSharedCheck_434_ == 0)
{
v___x_423_ = v_traceState_407_;
v_isShared_424_ = v_isSharedCheck_434_;
goto v_resetjp_422_;
}
else
{
lean_inc(v_traces_421_);
lean_dec(v_traceState_407_);
v___x_423_ = lean_box(0);
v_isShared_424_ = v_isSharedCheck_434_;
goto v_resetjp_422_;
}
v_resetjp_422_:
{
lean_object* v___x_425_; lean_object* v___x_427_; 
v___x_425_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_370_, v_traces_421_);
lean_dec_ref(v_traces_421_);
if (v_isShared_424_ == 0)
{
lean_ctor_set(v___x_423_, 0, v___x_425_);
v___x_427_ = v___x_423_;
goto v_reusejp_426_;
}
else
{
lean_object* v_reuseFailAlloc_433_; 
v_reuseFailAlloc_433_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_433_, 0, v___x_425_);
lean_ctor_set_uint64(v_reuseFailAlloc_433_, sizeof(void*)*1, v_tid_420_);
v___x_427_ = v_reuseFailAlloc_433_;
goto v_reusejp_426_;
}
v_reusejp_426_:
{
lean_object* v___x_429_; 
if (v_isShared_419_ == 0)
{
lean_ctor_set(v___x_418_, 4, v___x_427_);
v___x_429_ = v___x_418_;
goto v_reusejp_428_;
}
else
{
lean_object* v_reuseFailAlloc_432_; 
v_reuseFailAlloc_432_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_432_, 0, v_env_408_);
lean_ctor_set(v_reuseFailAlloc_432_, 1, v_nextMacroScope_409_);
lean_ctor_set(v_reuseFailAlloc_432_, 2, v_ngen_410_);
lean_ctor_set(v_reuseFailAlloc_432_, 3, v_auxDeclNGen_411_);
lean_ctor_set(v_reuseFailAlloc_432_, 4, v___x_427_);
lean_ctor_set(v_reuseFailAlloc_432_, 5, v_cache_412_);
lean_ctor_set(v_reuseFailAlloc_432_, 6, v_recordedDeps_413_);
lean_ctor_set(v_reuseFailAlloc_432_, 7, v_messages_414_);
lean_ctor_set(v_reuseFailAlloc_432_, 8, v_infoState_415_);
lean_ctor_set(v_reuseFailAlloc_432_, 9, v_snapshotTasks_416_);
v___x_429_ = v_reuseFailAlloc_432_;
goto v_reusejp_428_;
}
v_reusejp_428_:
{
lean_object* v___x_430_; lean_object* v___x_431_; 
v___x_430_ = lean_st_ref_put(v___y_374_, v___x_429_);
v___x_431_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__9___redArg(v_fst_376_);
return v___x_431_;
}
}
}
}
}
else
{
goto v___jp_399_;
}
}
else
{
goto v___jp_399_;
}
}
v___jp_436_:
{
double v___x_438_; double v___x_439_; double v___x_440_; uint8_t v___x_441_; 
v___x_438_ = lean_unbox_float(v_snd_385_);
v___x_439_ = lean_unbox_float(v_fst_384_);
v___x_440_ = lean_float_sub(v___x_438_, v___x_439_);
v___x_441_ = lean_float_decLt(v___y_437_, v___x_440_);
v___y_405_ = v___x_441_;
goto v___jp_404_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6___boxed(lean_object* v_cls_452_, lean_object* v_collapsed_453_, lean_object* v_tag_454_, lean_object* v_opts_455_, lean_object* v_clsEnabled_456_, lean_object* v_oldTraces_457_, lean_object* v_msg_458_, lean_object* v_resStartStop_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_){
_start:
{
uint8_t v_collapsed_boxed_463_; uint8_t v_clsEnabled_boxed_464_; lean_object* v_res_465_; 
v_collapsed_boxed_463_ = lean_unbox(v_collapsed_453_);
v_clsEnabled_boxed_464_ = lean_unbox(v_clsEnabled_456_);
v_res_465_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6(v_cls_452_, v_collapsed_boxed_463_, v_tag_454_, v_opts_455_, v_clsEnabled_boxed_464_, v_oldTraces_457_, v_msg_458_, v_resStartStop_459_, v___y_460_, v___y_461_);
lean_dec(v___y_461_);
lean_dec_ref(v___y_460_);
lean_dec_ref(v_opts_455_);
return v_res_465_;
}
}
static lean_object* _init_l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__8(void){
_start:
{
lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; 
v___x_478_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__7));
v___x_479_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__2));
v___x_480_ = l_Lean_Name_append(v___x_479_, v___x_478_);
return v___x_480_;
}
}
static lean_object* _init_l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__10(void){
_start:
{
lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; 
v___x_484_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__9));
v___x_485_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__2));
v___x_486_ = l_Lean_Name_append(v___x_485_, v___x_484_);
return v___x_486_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go(lean_object* v_range_x3f_508_, lean_object* v_s_509_, lean_object* v_a_510_, lean_object* v_a_511_){
_start:
{
lean_object* v___y_514_; lean_object* v___y_515_; uint8_t v___y_516_; uint8_t v___y_517_; lean_object* v___y_518_; lean_object* v___y_519_; lean_object* v___y_520_; lean_object* v___y_521_; lean_object* v___y_522_; lean_object* v___y_523_; lean_object* v_a_524_; lean_object* v___y_534_; uint8_t v___y_535_; lean_object* v___y_536_; uint8_t v___y_537_; lean_object* v___y_538_; lean_object* v___y_539_; lean_object* v___y_540_; lean_object* v___y_541_; lean_object* v___y_542_; lean_object* v___y_543_; lean_object* v_a_544_; lean_object* v___y_547_; uint8_t v___y_548_; lean_object* v___y_549_; uint8_t v___y_550_; lean_object* v___y_551_; lean_object* v___y_552_; lean_object* v___y_553_; lean_object* v___y_554_; lean_object* v___y_555_; lean_object* v___y_556_; lean_object* v_a_557_; lean_object* v___y_560_; lean_object* v___y_561_; uint8_t v___y_562_; uint8_t v___y_563_; lean_object* v___y_564_; lean_object* v___y_565_; lean_object* v___y_566_; lean_object* v___y_567_; lean_object* v___y_568_; lean_object* v___y_569_; lean_object* v_a_570_; lean_object* v___y_583_; uint8_t v___y_584_; lean_object* v___y_585_; uint8_t v___y_586_; lean_object* v___y_587_; lean_object* v___y_588_; lean_object* v___y_589_; lean_object* v___y_590_; lean_object* v___y_591_; lean_object* v___y_592_; lean_object* v_a_593_; lean_object* v___y_596_; uint8_t v___y_597_; lean_object* v___y_598_; uint8_t v___y_599_; lean_object* v___y_600_; lean_object* v___y_601_; lean_object* v___y_602_; lean_object* v___y_603_; lean_object* v___y_604_; lean_object* v___y_605_; lean_object* v_a_606_; lean_object* v___y_609_; uint8_t v___y_610_; lean_object* v___y_611_; lean_object* v___y_612_; lean_object* v___y_613_; lean_object* v___y_614_; lean_object* v___y_615_; lean_object* v___y_616_; uint8_t v___y_617_; lean_object* v___y_618_; lean_object* v___y_619_; lean_object* v___y_620_; lean_object* v___y_621_; lean_object* v_element_716_; lean_object* v_children_717_; lean_object* v___x_719_; uint8_t v_isShared_720_; uint8_t v_isSharedCheck_885_; 
v_element_716_ = lean_ctor_get(v_s_509_, 0);
v_children_717_ = lean_ctor_get(v_s_509_, 1);
v_isSharedCheck_885_ = !lean_is_exclusive(v_s_509_);
if (v_isSharedCheck_885_ == 0)
{
v___x_719_ = v_s_509_;
v_isShared_720_ = v_isSharedCheck_885_;
goto v_resetjp_718_;
}
else
{
lean_inc(v_children_717_);
lean_inc(v_element_716_);
lean_dec(v_s_509_);
v___x_719_ = lean_box(0);
v_isShared_720_ = v_isSharedCheck_885_;
goto v_resetjp_718_;
}
v___jp_513_:
{
lean_object* v___x_525_; double v___x_526_; double v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; 
v___x_525_ = lean_io_get_num_heartbeats();
v___x_526_ = lean_float_of_nat(v___y_520_);
lean_dec(v___y_520_);
v___x_527_ = lean_float_of_nat(v___x_525_);
lean_dec(v___x_525_);
v___x_528_ = lean_box_float(v___x_526_);
v___x_529_ = lean_box_float(v___x_527_);
v___x_530_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_530_, 0, v___x_528_);
lean_ctor_set(v___x_530_, 1, v___x_529_);
v___x_531_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_531_, 0, v_a_524_);
lean_ctor_set(v___x_531_, 1, v___x_530_);
lean_inc_ref(v___y_522_);
lean_inc(v___y_518_);
v___x_532_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6(v___y_518_, v___y_516_, v___y_522_, v___y_519_, v___y_517_, v___y_515_, v___y_514_, v___x_531_, v___y_523_, v___y_521_);
return v___x_532_;
}
v___jp_533_:
{
lean_object* v___x_545_; 
v___x_545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_545_, 0, v_a_544_);
v___y_514_ = v___y_534_;
v___y_515_ = v___y_536_;
v___y_516_ = v___y_535_;
v___y_517_ = v___y_537_;
v___y_518_ = v___y_538_;
v___y_519_ = v___y_540_;
v___y_520_ = v___y_539_;
v___y_521_ = v___y_541_;
v___y_522_ = v___y_542_;
v___y_523_ = v___y_543_;
v_a_524_ = v___x_545_;
goto v___jp_513_;
}
v___jp_546_:
{
lean_object* v___x_558_; 
v___x_558_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_558_, 0, v_a_557_);
v___y_514_ = v___y_547_;
v___y_515_ = v___y_549_;
v___y_516_ = v___y_548_;
v___y_517_ = v___y_550_;
v___y_518_ = v___y_551_;
v___y_519_ = v___y_553_;
v___y_520_ = v___y_552_;
v___y_521_ = v___y_554_;
v___y_522_ = v___y_555_;
v___y_523_ = v___y_556_;
v_a_524_ = v___x_558_;
goto v___jp_513_;
}
v___jp_559_:
{
lean_object* v___x_571_; double v___x_572_; double v___x_573_; double v___x_574_; double v___x_575_; double v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; 
v___x_571_ = lean_io_mono_nanos_now();
v___x_572_ = lean_float_of_nat(v___y_565_);
lean_dec(v___y_565_);
v___x_573_ = lean_float_of_bits(4741671816366391296ULL);
v___x_574_ = lean_float_div(v___x_572_, v___x_573_);
v___x_575_ = lean_float_of_nat(v___x_571_);
lean_dec(v___x_571_);
v___x_576_ = lean_float_div(v___x_575_, v___x_573_);
v___x_577_ = lean_box_float(v___x_574_);
v___x_578_ = lean_box_float(v___x_576_);
v___x_579_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_579_, 0, v___x_577_);
lean_ctor_set(v___x_579_, 1, v___x_578_);
v___x_580_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_580_, 0, v_a_570_);
lean_ctor_set(v___x_580_, 1, v___x_579_);
lean_inc_ref(v___y_568_);
lean_inc(v___y_564_);
v___x_581_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6(v___y_564_, v___y_562_, v___y_568_, v___y_566_, v___y_563_, v___y_561_, v___y_560_, v___x_580_, v___y_569_, v___y_567_);
return v___x_581_;
}
v___jp_582_:
{
lean_object* v___x_594_; 
v___x_594_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_594_, 0, v_a_593_);
v___y_560_ = v___y_583_;
v___y_561_ = v___y_585_;
v___y_562_ = v___y_584_;
v___y_563_ = v___y_586_;
v___y_564_ = v___y_588_;
v___y_565_ = v___y_587_;
v___y_566_ = v___y_589_;
v___y_567_ = v___y_590_;
v___y_568_ = v___y_591_;
v___y_569_ = v___y_592_;
v_a_570_ = v___x_594_;
goto v___jp_559_;
}
v___jp_595_:
{
lean_object* v___x_607_; 
v___x_607_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_607_, 0, v_a_606_);
v___y_560_ = v___y_596_;
v___y_561_ = v___y_598_;
v___y_562_ = v___y_597_;
v___y_563_ = v___y_599_;
v___y_564_ = v___y_601_;
v___y_565_ = v___y_600_;
v___y_566_ = v___y_602_;
v___y_567_ = v___y_603_;
v___y_568_ = v___y_604_;
v___y_569_ = v___y_605_;
v_a_570_ = v___x_607_;
goto v___jp_559_;
}
v___jp_608_:
{
lean_object* v___x_622_; 
v___x_622_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__4___redArg(v___y_614_);
if (lean_ptr_tag(v___x_622_) == 0)
{
lean_object* v_a_623_; lean_object* v___x_624_; uint8_t v___x_625_; 
v_a_623_ = lean_ctor_get(v___x_622_, 0);
lean_inc(v_a_623_);
lean_dec_ref_known(v___x_622_, 1);
v___x_624_ = l_Lean_trace_profiler_useHeartbeats;
v___x_625_ = l_Lean_Option_get___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__5(v___y_613_, v___x_624_);
if (v___x_625_ == 0)
{
lean_object* v___x_626_; lean_object* v___x_627_; 
v___x_626_ = lean_io_mono_nanos_now();
v___x_627_ = l_List_forM___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__1(v___y_615_, v___y_621_, v___y_614_);
if (lean_ptr_tag(v___x_627_) == 0)
{
lean_dec_ref_known(v___x_627_, 1);
if (lean_obj_tag(v___y_618_) == 1)
{
lean_object* v_val_628_; lean_object* v___x_630_; uint8_t v_isShared_631_; uint8_t v_isSharedCheck_664_; 
v_val_628_ = lean_ctor_get(v___y_618_, 0);
v_isSharedCheck_664_ = !lean_is_exclusive(v___y_618_);
if (v_isSharedCheck_664_ == 0)
{
v___x_630_ = v___y_618_;
v_isShared_631_ = v_isSharedCheck_664_;
goto v_resetjp_629_;
}
else
{
lean_inc(v_val_628_);
lean_dec(v___y_618_);
v___x_630_ = lean_box(0);
v_isShared_631_ = v_isSharedCheck_664_;
goto v_resetjp_629_;
}
v_resetjp_629_:
{
lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; uint8_t v___x_636_; 
v___x_632_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__0));
lean_inc_ref(v___y_619_);
v___x_633_ = l_Lean_Name_mkStr2(v___y_619_, v___x_632_);
v___x_634_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__2));
lean_inc(v___x_633_);
v___x_635_ = l_Lean_Name_append(v___x_634_, v___x_633_);
v___x_636_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_611_, v___y_613_, v___x_635_);
lean_dec(v___x_635_);
if (v___x_636_ == 0)
{
lean_object* v___x_637_; 
lean_dec(v___x_633_);
lean_del_object(v___x_630_);
lean_dec(v_val_628_);
v___x_637_ = lean_box(0);
v___y_583_ = v___y_609_;
v___y_584_ = v___y_617_;
v___y_585_ = v_a_623_;
v___y_586_ = v___y_610_;
v___y_587_ = v___x_626_;
v___y_588_ = v___y_612_;
v___y_589_ = v___y_613_;
v___y_590_ = v___y_614_;
v___y_591_ = v___y_620_;
v___y_592_ = v___y_621_;
v_a_593_ = v___x_637_;
goto v___jp_582_;
}
else
{
lean_object* v___x_638_; lean_object* v___x_639_; 
v___x_638_ = lean_box(0);
v___x_639_ = l_Lean_Elab_InfoTree_format(v_val_628_, v___x_638_);
if (lean_ptr_tag(v___x_639_) == 0)
{
lean_object* v_a_640_; lean_object* v___x_642_; uint8_t v_isShared_643_; uint8_t v_isSharedCheck_650_; 
lean_del_object(v___x_630_);
v_a_640_ = lean_ctor_get(v___x_639_, 0);
v_isSharedCheck_650_ = !lean_is_exclusive(v___x_639_);
if (v_isSharedCheck_650_ == 0)
{
v___x_642_ = v___x_639_;
v_isShared_643_ = v_isSharedCheck_650_;
goto v_resetjp_641_;
}
else
{
lean_inc(v_a_640_);
lean_dec(v___x_639_);
v___x_642_ = lean_box(0);
v_isShared_643_ = v_isSharedCheck_650_;
goto v_resetjp_641_;
}
v_resetjp_641_:
{
lean_object* v___x_645_; 
if (v_isShared_643_ == 0)
{
v___x_645_ = v___x_642_;
goto v_reusejp_644_;
}
else
{
lean_object* v_reuseFailAlloc_649_; 
v_reuseFailAlloc_649_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_649_, 0, v_a_640_);
v___x_645_ = v_reuseFailAlloc_649_;
goto v_reusejp_644_;
}
v_reusejp_644_:
{
lean_object* v___x_646_; 
v___x_646_ = l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2(v___x_633_, v___x_645_, v___y_621_, v___y_614_);
if (lean_ptr_tag(v___x_646_) == 0)
{
lean_object* v_a_647_; 
v_a_647_ = lean_ctor_get(v___x_646_, 0);
lean_inc(v_a_647_);
lean_dec_ref_known(v___x_646_, 1);
v___y_583_ = v___y_609_;
v___y_584_ = v___y_617_;
v___y_585_ = v_a_623_;
v___y_586_ = v___y_610_;
v___y_587_ = v___x_626_;
v___y_588_ = v___y_612_;
v___y_589_ = v___y_613_;
v___y_590_ = v___y_614_;
v___y_591_ = v___y_620_;
v___y_592_ = v___y_621_;
v_a_593_ = v_a_647_;
goto v___jp_582_;
}
else
{
lean_object* v_a_648_; 
v_a_648_ = lean_ctor_get(v___x_646_, 0);
lean_inc(v_a_648_);
lean_dec_ref_known(v___x_646_, 1);
v___y_596_ = v___y_609_;
v___y_597_ = v___y_617_;
v___y_598_ = v_a_623_;
v___y_599_ = v___y_610_;
v___y_600_ = v___x_626_;
v___y_601_ = v___y_612_;
v___y_602_ = v___y_613_;
v___y_603_ = v___y_614_;
v___y_604_ = v___y_620_;
v___y_605_ = v___y_621_;
v_a_606_ = v_a_648_;
goto v___jp_595_;
}
}
}
}
else
{
lean_object* v_a_651_; lean_object* v___x_653_; uint8_t v_isShared_654_; uint8_t v_isSharedCheck_663_; 
lean_dec(v___x_633_);
v_a_651_ = lean_ctor_get(v___x_639_, 0);
v_isSharedCheck_663_ = !lean_is_exclusive(v___x_639_);
if (v_isSharedCheck_663_ == 0)
{
v___x_653_ = v___x_639_;
v_isShared_654_ = v_isSharedCheck_663_;
goto v_resetjp_652_;
}
else
{
lean_inc(v_a_651_);
lean_dec(v___x_639_);
v___x_653_ = lean_box(0);
v_isShared_654_ = v_isSharedCheck_663_;
goto v_resetjp_652_;
}
v_resetjp_652_:
{
lean_object* v___x_655_; lean_object* v___x_657_; 
v___x_655_ = lean_io_error_to_string(v_a_651_);
if (v_isShared_654_ == 0)
{
lean_ctor_set_tag(v___x_653_, 3);
lean_ctor_set(v___x_653_, 0, v___x_655_);
v___x_657_ = v___x_653_;
goto v_reusejp_656_;
}
else
{
lean_object* v_reuseFailAlloc_662_; 
v_reuseFailAlloc_662_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_662_, 0, v___x_655_);
v___x_657_ = v_reuseFailAlloc_662_;
goto v_reusejp_656_;
}
v_reusejp_656_:
{
lean_object* v___x_659_; 
if (v_isShared_631_ == 0)
{
lean_ctor_set_tag(v___x_630_, 0);
lean_ctor_set(v___x_630_, 0, v___x_657_);
v___x_659_ = v___x_630_;
goto v_reusejp_658_;
}
else
{
lean_object* v_reuseFailAlloc_661_; 
v_reuseFailAlloc_661_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_661_, 0, v___x_657_);
v___x_659_ = v_reuseFailAlloc_661_;
goto v_reusejp_658_;
}
v_reusejp_658_:
{
lean_object* v___x_660_; 
lean_inc(v___y_616_);
v___x_660_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_660_, 0, v___y_616_);
lean_ctor_set(v___x_660_, 1, v___x_659_);
v___y_596_ = v___y_609_;
v___y_597_ = v___y_617_;
v___y_598_ = v_a_623_;
v___y_599_ = v___y_610_;
v___y_600_ = v___x_626_;
v___y_601_ = v___y_612_;
v___y_602_ = v___y_613_;
v___y_603_ = v___y_614_;
v___y_604_ = v___y_620_;
v___y_605_ = v___y_621_;
v_a_606_ = v___x_660_;
goto v___jp_595_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_665_; 
lean_dec(v___y_618_);
v___x_665_ = lean_box(0);
v___y_583_ = v___y_609_;
v___y_584_ = v___y_617_;
v___y_585_ = v_a_623_;
v___y_586_ = v___y_610_;
v___y_587_ = v___x_626_;
v___y_588_ = v___y_612_;
v___y_589_ = v___y_613_;
v___y_590_ = v___y_614_;
v___y_591_ = v___y_620_;
v___y_592_ = v___y_621_;
v_a_593_ = v___x_665_;
goto v___jp_582_;
}
}
else
{
lean_object* v_a_666_; 
lean_dec(v___y_618_);
v_a_666_ = lean_ctor_get(v___x_627_, 0);
lean_inc(v_a_666_);
lean_dec_ref_known(v___x_627_, 1);
v___y_596_ = v___y_609_;
v___y_597_ = v___y_617_;
v___y_598_ = v_a_623_;
v___y_599_ = v___y_610_;
v___y_600_ = v___x_626_;
v___y_601_ = v___y_612_;
v___y_602_ = v___y_613_;
v___y_603_ = v___y_614_;
v___y_604_ = v___y_620_;
v___y_605_ = v___y_621_;
v_a_606_ = v_a_666_;
goto v___jp_595_;
}
}
else
{
lean_object* v___x_667_; lean_object* v___x_668_; 
v___x_667_ = lean_io_get_num_heartbeats();
v___x_668_ = l_List_forM___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__1(v___y_615_, v___y_621_, v___y_614_);
if (lean_ptr_tag(v___x_668_) == 0)
{
lean_dec_ref_known(v___x_668_, 1);
if (lean_obj_tag(v___y_618_) == 1)
{
lean_object* v_val_669_; lean_object* v___x_671_; uint8_t v_isShared_672_; uint8_t v_isSharedCheck_705_; 
v_val_669_ = lean_ctor_get(v___y_618_, 0);
v_isSharedCheck_705_ = !lean_is_exclusive(v___y_618_);
if (v_isSharedCheck_705_ == 0)
{
v___x_671_ = v___y_618_;
v_isShared_672_ = v_isSharedCheck_705_;
goto v_resetjp_670_;
}
else
{
lean_inc(v_val_669_);
lean_dec(v___y_618_);
v___x_671_ = lean_box(0);
v_isShared_672_ = v_isSharedCheck_705_;
goto v_resetjp_670_;
}
v_resetjp_670_:
{
lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; uint8_t v___x_677_; 
v___x_673_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__0));
lean_inc_ref(v___y_619_);
v___x_674_ = l_Lean_Name_mkStr2(v___y_619_, v___x_673_);
v___x_675_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__2));
lean_inc(v___x_674_);
v___x_676_ = l_Lean_Name_append(v___x_675_, v___x_674_);
v___x_677_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_611_, v___y_613_, v___x_676_);
lean_dec(v___x_676_);
if (v___x_677_ == 0)
{
lean_object* v___x_678_; 
lean_dec(v___x_674_);
lean_del_object(v___x_671_);
lean_dec(v_val_669_);
v___x_678_ = lean_box(0);
v___y_534_ = v___y_609_;
v___y_535_ = v___y_617_;
v___y_536_ = v_a_623_;
v___y_537_ = v___y_610_;
v___y_538_ = v___y_612_;
v___y_539_ = v___x_667_;
v___y_540_ = v___y_613_;
v___y_541_ = v___y_614_;
v___y_542_ = v___y_620_;
v___y_543_ = v___y_621_;
v_a_544_ = v___x_678_;
goto v___jp_533_;
}
else
{
lean_object* v___x_679_; lean_object* v___x_680_; 
v___x_679_ = lean_box(0);
v___x_680_ = l_Lean_Elab_InfoTree_format(v_val_669_, v___x_679_);
if (lean_ptr_tag(v___x_680_) == 0)
{
lean_object* v_a_681_; lean_object* v___x_683_; uint8_t v_isShared_684_; uint8_t v_isSharedCheck_691_; 
lean_del_object(v___x_671_);
v_a_681_ = lean_ctor_get(v___x_680_, 0);
v_isSharedCheck_691_ = !lean_is_exclusive(v___x_680_);
if (v_isSharedCheck_691_ == 0)
{
v___x_683_ = v___x_680_;
v_isShared_684_ = v_isSharedCheck_691_;
goto v_resetjp_682_;
}
else
{
lean_inc(v_a_681_);
lean_dec(v___x_680_);
v___x_683_ = lean_box(0);
v_isShared_684_ = v_isSharedCheck_691_;
goto v_resetjp_682_;
}
v_resetjp_682_:
{
lean_object* v___x_686_; 
if (v_isShared_684_ == 0)
{
v___x_686_ = v___x_683_;
goto v_reusejp_685_;
}
else
{
lean_object* v_reuseFailAlloc_690_; 
v_reuseFailAlloc_690_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_690_, 0, v_a_681_);
v___x_686_ = v_reuseFailAlloc_690_;
goto v_reusejp_685_;
}
v_reusejp_685_:
{
lean_object* v___x_687_; 
v___x_687_ = l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2(v___x_674_, v___x_686_, v___y_621_, v___y_614_);
if (lean_ptr_tag(v___x_687_) == 0)
{
lean_object* v_a_688_; 
v_a_688_ = lean_ctor_get(v___x_687_, 0);
lean_inc(v_a_688_);
lean_dec_ref_known(v___x_687_, 1);
v___y_534_ = v___y_609_;
v___y_535_ = v___y_617_;
v___y_536_ = v_a_623_;
v___y_537_ = v___y_610_;
v___y_538_ = v___y_612_;
v___y_539_ = v___x_667_;
v___y_540_ = v___y_613_;
v___y_541_ = v___y_614_;
v___y_542_ = v___y_620_;
v___y_543_ = v___y_621_;
v_a_544_ = v_a_688_;
goto v___jp_533_;
}
else
{
lean_object* v_a_689_; 
v_a_689_ = lean_ctor_get(v___x_687_, 0);
lean_inc(v_a_689_);
lean_dec_ref_known(v___x_687_, 1);
v___y_547_ = v___y_609_;
v___y_548_ = v___y_617_;
v___y_549_ = v_a_623_;
v___y_550_ = v___y_610_;
v___y_551_ = v___y_612_;
v___y_552_ = v___x_667_;
v___y_553_ = v___y_613_;
v___y_554_ = v___y_614_;
v___y_555_ = v___y_620_;
v___y_556_ = v___y_621_;
v_a_557_ = v_a_689_;
goto v___jp_546_;
}
}
}
}
else
{
lean_object* v_a_692_; lean_object* v___x_694_; uint8_t v_isShared_695_; uint8_t v_isSharedCheck_704_; 
lean_dec(v___x_674_);
v_a_692_ = lean_ctor_get(v___x_680_, 0);
v_isSharedCheck_704_ = !lean_is_exclusive(v___x_680_);
if (v_isSharedCheck_704_ == 0)
{
v___x_694_ = v___x_680_;
v_isShared_695_ = v_isSharedCheck_704_;
goto v_resetjp_693_;
}
else
{
lean_inc(v_a_692_);
lean_dec(v___x_680_);
v___x_694_ = lean_box(0);
v_isShared_695_ = v_isSharedCheck_704_;
goto v_resetjp_693_;
}
v_resetjp_693_:
{
lean_object* v___x_696_; lean_object* v___x_698_; 
v___x_696_ = lean_io_error_to_string(v_a_692_);
if (v_isShared_695_ == 0)
{
lean_ctor_set_tag(v___x_694_, 3);
lean_ctor_set(v___x_694_, 0, v___x_696_);
v___x_698_ = v___x_694_;
goto v_reusejp_697_;
}
else
{
lean_object* v_reuseFailAlloc_703_; 
v_reuseFailAlloc_703_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_703_, 0, v___x_696_);
v___x_698_ = v_reuseFailAlloc_703_;
goto v_reusejp_697_;
}
v_reusejp_697_:
{
lean_object* v___x_700_; 
if (v_isShared_672_ == 0)
{
lean_ctor_set_tag(v___x_671_, 0);
lean_ctor_set(v___x_671_, 0, v___x_698_);
v___x_700_ = v___x_671_;
goto v_reusejp_699_;
}
else
{
lean_object* v_reuseFailAlloc_702_; 
v_reuseFailAlloc_702_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_702_, 0, v___x_698_);
v___x_700_ = v_reuseFailAlloc_702_;
goto v_reusejp_699_;
}
v_reusejp_699_:
{
lean_object* v___x_701_; 
lean_inc(v___y_616_);
v___x_701_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_701_, 0, v___y_616_);
lean_ctor_set(v___x_701_, 1, v___x_700_);
v___y_547_ = v___y_609_;
v___y_548_ = v___y_617_;
v___y_549_ = v_a_623_;
v___y_550_ = v___y_610_;
v___y_551_ = v___y_612_;
v___y_552_ = v___x_667_;
v___y_553_ = v___y_613_;
v___y_554_ = v___y_614_;
v___y_555_ = v___y_620_;
v___y_556_ = v___y_621_;
v_a_557_ = v___x_701_;
goto v___jp_546_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_706_; 
lean_dec(v___y_618_);
v___x_706_ = lean_box(0);
v___y_534_ = v___y_609_;
v___y_535_ = v___y_617_;
v___y_536_ = v_a_623_;
v___y_537_ = v___y_610_;
v___y_538_ = v___y_612_;
v___y_539_ = v___x_667_;
v___y_540_ = v___y_613_;
v___y_541_ = v___y_614_;
v___y_542_ = v___y_620_;
v___y_543_ = v___y_621_;
v_a_544_ = v___x_706_;
goto v___jp_533_;
}
}
else
{
lean_object* v_a_707_; 
lean_dec(v___y_618_);
v_a_707_ = lean_ctor_get(v___x_668_, 0);
lean_inc(v_a_707_);
lean_dec_ref_known(v___x_668_, 1);
v___y_547_ = v___y_609_;
v___y_548_ = v___y_617_;
v___y_549_ = v_a_623_;
v___y_550_ = v___y_610_;
v___y_551_ = v___y_612_;
v___y_552_ = v___x_667_;
v___y_553_ = v___y_613_;
v___y_554_ = v___y_614_;
v___y_555_ = v___y_620_;
v___y_556_ = v___y_621_;
v_a_557_ = v_a_707_;
goto v___jp_546_;
}
}
}
else
{
lean_object* v_a_708_; lean_object* v___x_710_; uint8_t v_isShared_711_; uint8_t v_isSharedCheck_715_; 
lean_dec(v___y_618_);
lean_dec(v___y_615_);
lean_dec_ref(v___y_609_);
v_a_708_ = lean_ctor_get(v___x_622_, 0);
v_isSharedCheck_715_ = !lean_is_exclusive(v___x_622_);
if (v_isSharedCheck_715_ == 0)
{
v___x_710_ = v___x_622_;
v_isShared_711_ = v_isSharedCheck_715_;
goto v_resetjp_709_;
}
else
{
lean_inc(v_a_708_);
lean_dec(v___x_622_);
v___x_710_ = lean_box(0);
v_isShared_711_ = v_isSharedCheck_715_;
goto v_resetjp_709_;
}
v_resetjp_709_:
{
lean_object* v___x_713_; 
if (v_isShared_711_ == 0)
{
v___x_713_ = v___x_710_;
goto v_reusejp_712_;
}
else
{
lean_object* v_reuseFailAlloc_714_; 
v_reuseFailAlloc_714_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_714_, 0, v_a_708_);
v___x_713_ = v_reuseFailAlloc_714_;
goto v_reusejp_712_;
}
v_reusejp_712_:
{
return v___x_713_;
}
}
}
}
v_resetjp_718_:
{
lean_object* v_desc_721_; lean_object* v_diagnostics_722_; lean_object* v_infoTree_x3f_723_; lean_object* v_desc_725_; lean_object* v___y_726_; lean_object* v___y_727_; lean_object* v___x_820_; 
v_desc_721_ = lean_ctor_get(v_element_716_, 0);
lean_inc_ref(v_desc_721_);
v_diagnostics_722_ = lean_ctor_get(v_element_716_, 1);
lean_inc_ref(v_diagnostics_722_);
v_infoTree_x3f_723_ = lean_ctor_get(v_element_716_, 2);
lean_inc(v_infoTree_x3f_723_);
lean_dec_ref(v_element_716_);
v___x_820_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_820_, 0, v_desc_721_);
if (!lean_is_scalar(v_range_x3f_508_))
{
lean_object* v_toCold_823_; lean_object* v_range_824_; lean_object* v___x_826_; uint8_t v_isShared_827_; uint8_t v_isSharedCheck_882_; 
v_toCold_823_ = lean_ctor_get(v_a_510_, 0);
v_range_824_ = lean_ctor_get(v_range_x3f_508_, 0);
v_isSharedCheck_882_ = !lean_is_exclusive(v_range_x3f_508_);
if (v_isSharedCheck_882_ == 0)
{
v___x_826_ = v_range_x3f_508_;
v_isShared_827_ = v_isSharedCheck_882_;
goto v_resetjp_825_;
}
else
{
lean_inc(v_range_824_);
lean_dec(v_range_x3f_508_);
v___x_826_ = lean_box(0);
v_isShared_827_ = v_isSharedCheck_882_;
goto v_resetjp_825_;
}
v_resetjp_825_:
{
lean_object* v_fileMap_828_; lean_object* v_start_829_; lean_object* v_stop_830_; lean_object* v___x_832_; uint8_t v_isShared_833_; uint8_t v_isSharedCheck_881_; 
v_fileMap_828_ = lean_ctor_get(v_toCold_823_, 1);
v_start_829_ = lean_ctor_get(v_range_824_, 0);
v_stop_830_ = lean_ctor_get(v_range_824_, 1);
v_isSharedCheck_881_ = !lean_is_exclusive(v_range_824_);
if (v_isSharedCheck_881_ == 0)
{
v___x_832_ = v_range_824_;
v_isShared_833_ = v_isSharedCheck_881_;
goto v_resetjp_831_;
}
else
{
lean_inc(v_stop_830_);
lean_inc(v_start_829_);
lean_dec(v_range_824_);
v___x_832_ = lean_box(0);
v_isShared_833_ = v_isSharedCheck_881_;
goto v_resetjp_831_;
}
v_resetjp_831_:
{
lean_object* v___x_834_; lean_object* v_line_835_; lean_object* v_column_836_; lean_object* v___x_838_; uint8_t v_isShared_839_; uint8_t v_isSharedCheck_880_; 
lean_inc_ref(v_fileMap_828_);
v___x_834_ = l_Lean_FileMap_toPosition(v_fileMap_828_, v_start_829_);
lean_dec(v_start_829_);
v_line_835_ = lean_ctor_get(v___x_834_, 0);
v_column_836_ = lean_ctor_get(v___x_834_, 1);
v_isSharedCheck_880_ = !lean_is_exclusive(v___x_834_);
if (v_isSharedCheck_880_ == 0)
{
v___x_838_ = v___x_834_;
v_isShared_839_ = v_isSharedCheck_880_;
goto v_resetjp_837_;
}
else
{
lean_inc(v_column_836_);
lean_inc(v_line_835_);
lean_dec(v___x_834_);
v___x_838_ = lean_box(0);
v_isShared_839_ = v_isSharedCheck_880_;
goto v_resetjp_837_;
}
v_resetjp_837_:
{
lean_object* v___x_840_; lean_object* v_line_841_; lean_object* v_column_842_; lean_object* v___x_844_; uint8_t v_isShared_845_; uint8_t v_isSharedCheck_879_; 
lean_inc_ref(v_fileMap_828_);
v___x_840_ = l_Lean_FileMap_toPosition(v_fileMap_828_, v_stop_830_);
lean_dec(v_stop_830_);
v_line_841_ = lean_ctor_get(v___x_840_, 0);
v_column_842_ = lean_ctor_get(v___x_840_, 1);
v_isSharedCheck_879_ = !lean_is_exclusive(v___x_840_);
if (v_isSharedCheck_879_ == 0)
{
v___x_844_ = v___x_840_;
v_isShared_845_ = v_isSharedCheck_879_;
goto v_resetjp_843_;
}
else
{
lean_inc(v_column_842_);
lean_inc(v_line_841_);
lean_dec(v___x_840_);
v___x_844_ = lean_box(0);
v_isShared_845_ = v_isSharedCheck_879_;
goto v_resetjp_843_;
}
v_resetjp_843_:
{
lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_849_; 
v___x_846_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__14));
v___x_847_ = l_Nat_reprFast(v_line_835_);
lean_dec(v_line_835_);
if (v_isShared_827_ == 0)
{
lean_ctor_set_tag(v___x_826_, 3);
lean_ctor_set(v___x_826_, 0, v___x_847_);
v___x_849_ = v___x_826_;
goto v_reusejp_848_;
}
else
{
lean_object* v_reuseFailAlloc_878_; 
v_reuseFailAlloc_878_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_878_, 0, v___x_847_);
v___x_849_ = v_reuseFailAlloc_878_;
goto v_reusejp_848_;
}
v_reusejp_848_:
{
lean_object* v___x_851_; 
if (v_isShared_845_ == 0)
{
lean_ctor_set_tag(v___x_844_, 5);
lean_ctor_set(v___x_844_, 1, v___x_849_);
lean_ctor_set(v___x_844_, 0, v___x_846_);
v___x_851_ = v___x_844_;
goto v_reusejp_850_;
}
else
{
lean_object* v_reuseFailAlloc_877_; 
v_reuseFailAlloc_877_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_877_, 0, v___x_846_);
lean_ctor_set(v_reuseFailAlloc_877_, 1, v___x_849_);
v___x_851_ = v_reuseFailAlloc_877_;
goto v_reusejp_850_;
}
v_reusejp_850_:
{
lean_object* v___x_852_; lean_object* v___x_854_; 
v___x_852_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__16));
if (v_isShared_839_ == 0)
{
lean_ctor_set_tag(v___x_838_, 5);
lean_ctor_set(v___x_838_, 1, v___x_852_);
lean_ctor_set(v___x_838_, 0, v___x_851_);
v___x_854_ = v___x_838_;
goto v_reusejp_853_;
}
else
{
lean_object* v_reuseFailAlloc_876_; 
v_reuseFailAlloc_876_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_876_, 0, v___x_851_);
lean_ctor_set(v_reuseFailAlloc_876_, 1, v___x_852_);
v___x_854_ = v_reuseFailAlloc_876_;
goto v_reusejp_853_;
}
v_reusejp_853_:
{
lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_858_; 
v___x_855_ = l_Nat_reprFast(v_column_836_);
lean_dec(v_column_836_);
v___x_856_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_856_, 0, v___x_855_);
if (v_isShared_833_ == 0)
{
lean_ctor_set_tag(v___x_832_, 5);
lean_ctor_set(v___x_832_, 1, v___x_856_);
lean_ctor_set(v___x_832_, 0, v___x_854_);
v___x_858_ = v___x_832_;
goto v_reusejp_857_;
}
else
{
lean_object* v_reuseFailAlloc_875_; 
v_reuseFailAlloc_875_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_875_, 0, v___x_854_);
lean_ctor_set(v_reuseFailAlloc_875_, 1, v___x_856_);
v___x_858_ = v_reuseFailAlloc_875_;
goto v_reusejp_857_;
}
v_reusejp_857_:
{
lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v___x_874_; 
v___x_859_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__18));
v___x_860_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_860_, 0, v___x_858_);
lean_ctor_set(v___x_860_, 1, v___x_859_);
v___x_861_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__20));
v___x_862_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_862_, 0, v___x_860_);
lean_ctor_set(v___x_862_, 1, v___x_861_);
v___x_863_ = l_Nat_reprFast(v_line_841_);
lean_dec(v_line_841_);
v___x_864_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_864_, 0, v___x_863_);
v___x_865_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_865_, 0, v___x_846_);
lean_ctor_set(v___x_865_, 1, v___x_864_);
v___x_866_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_866_, 0, v___x_865_);
lean_ctor_set(v___x_866_, 1, v___x_852_);
v___x_867_ = l_Nat_reprFast(v_column_842_);
lean_dec(v_column_842_);
v___x_868_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_868_, 0, v___x_867_);
v___x_869_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_869_, 0, v___x_866_);
lean_ctor_set(v___x_869_, 1, v___x_868_);
v___x_870_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_870_, 0, v___x_869_);
lean_ctor_set(v___x_870_, 1, v___x_859_);
v___x_871_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_871_, 0, v___x_862_);
lean_ctor_set(v___x_871_, 1, v___x_870_);
v___x_872_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__22));
v___x_873_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_873_, 0, v___x_871_);
lean_ctor_set(v___x_873_, 1, v___x_872_);
v___x_874_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_874_, 0, v___x_820_);
lean_ctor_set(v___x_874_, 1, v___x_873_);
v_desc_725_ = v___x_874_;
v___y_726_ = v_a_510_;
v___y_727_ = v_a_511_;
goto v___jp_724_;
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
switch(lean_unbox(v_range_x3f_508_))
{
case 0:
{
lean_object* v___x_821_; lean_object* v___x_822_; 
v___x_821_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__12));
v___x_822_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_822_, 0, v___x_820_);
lean_ctor_set(v___x_822_, 1, v___x_821_);
v_desc_725_ = v___x_822_;
v___y_726_ = v_a_510_;
v___y_727_ = v_a_511_;
goto v___jp_724_;
}
case 2:
{
lean_object* v___x_883_; lean_object* v___x_884_; 
v___x_883_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__24));
v___x_884_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_884_, 0, v___x_820_);
lean_ctor_set(v___x_884_, 1, v___x_883_);
v_desc_725_ = v___x_884_;
v___y_726_ = v_a_510_;
v___y_727_ = v_a_511_;
goto v___jp_724_;
}
default: LEAN_UNREACHABLE();
}
v___jp_724_:
{
lean_object* v_msgLog_728_; lean_object* v___x_730_; uint8_t v_isShared_731_; uint8_t v_isSharedCheck_818_; 
v_msgLog_728_ = lean_ctor_get(v_diagnostics_722_, 0);
v_isSharedCheck_818_ = !lean_is_exclusive(v_diagnostics_722_);
if (v_isSharedCheck_818_ == 0)
{
lean_object* v_unused_819_; 
v_unused_819_ = lean_ctor_get(v_diagnostics_722_, 1);
lean_dec(v_unused_819_);
v___x_730_ = v_diagnostics_722_;
v_isShared_731_ = v_isSharedCheck_818_;
goto v_resetjp_729_;
}
else
{
lean_inc(v_msgLog_728_);
lean_dec(v_diagnostics_722_);
v___x_730_ = lean_box(0);
v_isShared_731_ = v_isSharedCheck_818_;
goto v_resetjp_729_;
}
v_resetjp_729_:
{
lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; 
v___x_732_ = l_Lean_MessageLog_toList(v_msgLog_728_);
lean_dec_ref(v_msgLog_728_);
v___x_733_ = lean_box(0);
v___x_734_ = l_List_mapM_loop___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__0___redArg(v___x_732_, v___x_733_);
if (lean_ptr_tag(v___x_734_) == 0)
{
lean_object* v_toCold_735_; lean_object* v_options_736_; lean_object* v_a_737_; lean_object* v_ref_738_; lean_object* v_inheritedTraceOptions_739_; uint8_t v_hasTrace_740_; lean_object* v___x_741_; 
v_toCold_735_ = lean_ctor_get(v___y_726_, 0);
v_options_736_ = lean_ctor_get(v_toCold_735_, 2);
v_a_737_ = lean_ctor_get(v___x_734_, 0);
lean_inc(v_a_737_);
lean_dec_ref_known(v___x_734_, 1);
v_ref_738_ = lean_ctor_get(v___y_726_, 2);
v_inheritedTraceOptions_739_ = lean_ctor_get(v_toCold_735_, 11);
v_hasTrace_740_ = lean_ctor_get_uint8(v_options_736_, sizeof(void*)*1);
v___x_741_ = lean_array_to_list(v_children_717_);
if (v_hasTrace_740_ == 0)
{
lean_object* v___x_742_; 
lean_dec(v_a_737_);
lean_del_object(v___x_730_);
lean_dec(v_desc_725_);
lean_dec(v_infoTree_x3f_723_);
lean_del_object(v___x_719_);
v___x_742_ = l_List_forM___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__1(v___x_741_, v___y_726_, v___y_727_);
if (lean_ptr_tag(v___x_742_) == 0)
{
lean_object* v___x_744_; uint8_t v_isShared_745_; uint8_t v_isSharedCheck_750_; 
v_isSharedCheck_750_ = !lean_is_exclusive(v___x_742_);
if (v_isSharedCheck_750_ == 0)
{
lean_object* v_unused_751_; 
v_unused_751_ = lean_ctor_get(v___x_742_, 0);
lean_dec(v_unused_751_);
v___x_744_ = v___x_742_;
v_isShared_745_ = v_isSharedCheck_750_;
goto v_resetjp_743_;
}
else
{
lean_dec(v___x_742_);
v___x_744_ = lean_box(0);
v_isShared_745_ = v_isSharedCheck_750_;
goto v_resetjp_743_;
}
v_resetjp_743_:
{
lean_object* v___x_746_; lean_object* v___x_748_; 
v___x_746_ = lean_box(0);
if (v_isShared_745_ == 0)
{
lean_ctor_set(v___x_744_, 0, v___x_746_);
v___x_748_ = v___x_744_;
goto v_reusejp_747_;
}
else
{
lean_object* v_reuseFailAlloc_749_; 
v_reuseFailAlloc_749_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_749_, 0, v___x_746_);
v___x_748_ = v_reuseFailAlloc_749_;
goto v_reusejp_747_;
}
v_reusejp_747_:
{
return v___x_748_;
}
}
}
else
{
return v___x_742_;
}
}
else
{
lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_756_; 
v___x_752_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__3));
v___x_753_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__5));
v___x_754_ = l_Std_Format_prefixJoin___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__3(v___x_753_, v_a_737_);
if (v_isShared_731_ == 0)
{
lean_ctor_set_tag(v___x_730_, 5);
lean_ctor_set(v___x_730_, 1, v___x_754_);
lean_ctor_set(v___x_730_, 0, v_desc_725_);
v___x_756_ = v___x_730_;
goto v_reusejp_755_;
}
else
{
lean_object* v_reuseFailAlloc_809_; 
v_reuseFailAlloc_809_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_809_, 0, v_desc_725_);
lean_ctor_set(v_reuseFailAlloc_809_, 1, v___x_754_);
v___x_756_ = v_reuseFailAlloc_809_;
goto v_reusejp_755_;
}
v_reusejp_755_:
{
lean_object* v___f_757_; lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; uint8_t v___x_761_; 
v___f_757_ = lean_alloc_closure((void*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___lam__0___boxed), 5, 1);
lean_closure_set(v___f_757_, 0, v___x_756_);
v___x_758_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__7));
v___x_759_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2___closed__0));
v___x_760_ = lean_obj_once(&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__8, &l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__8_once, _init_l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__8);
v___x_761_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_739_, v_options_736_, v___x_760_);
if (v___x_761_ == 0)
{
lean_object* v___x_762_; uint8_t v___x_763_; 
v___x_762_ = l_Lean_trace_profiler;
v___x_763_ = l_Lean_Option_get___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__5(v_options_736_, v___x_762_);
if (v___x_763_ == 0)
{
lean_object* v___x_764_; 
lean_dec_ref(v___f_757_);
v___x_764_ = l_List_forM___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__1(v___x_741_, v___y_726_, v___y_727_);
if (lean_ptr_tag(v___x_764_) == 0)
{
lean_object* v___x_766_; uint8_t v_isShared_767_; uint8_t v_isSharedCheck_807_; 
v_isSharedCheck_807_ = !lean_is_exclusive(v___x_764_);
if (v_isSharedCheck_807_ == 0)
{
lean_object* v_unused_808_; 
v_unused_808_ = lean_ctor_get(v___x_764_, 0);
lean_dec(v_unused_808_);
v___x_766_ = v___x_764_;
v_isShared_767_ = v_isSharedCheck_807_;
goto v_resetjp_765_;
}
else
{
lean_dec(v___x_764_);
v___x_766_ = lean_box(0);
v_isShared_767_ = v_isSharedCheck_807_;
goto v_resetjp_765_;
}
v_resetjp_765_:
{
if (lean_obj_tag(v_infoTree_x3f_723_) == 1)
{
lean_object* v_val_768_; lean_object* v___x_770_; uint8_t v_isShared_771_; uint8_t v_isSharedCheck_802_; 
v_val_768_ = lean_ctor_get(v_infoTree_x3f_723_, 0);
v_isSharedCheck_802_ = !lean_is_exclusive(v_infoTree_x3f_723_);
if (v_isSharedCheck_802_ == 0)
{
v___x_770_ = v_infoTree_x3f_723_;
v_isShared_771_ = v_isSharedCheck_802_;
goto v_resetjp_769_;
}
else
{
lean_inc(v_val_768_);
lean_dec(v_infoTree_x3f_723_);
v___x_770_ = lean_box(0);
v_isShared_771_ = v_isSharedCheck_802_;
goto v_resetjp_769_;
}
v_resetjp_769_:
{
lean_object* v___x_772_; lean_object* v___x_773_; uint8_t v___x_774_; 
v___x_772_ = ((lean_object*)(l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__9));
v___x_773_ = lean_obj_once(&l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__10, &l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__10_once, _init_l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___closed__10);
v___x_774_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_739_, v_options_736_, v___x_773_);
if (v___x_774_ == 0)
{
lean_object* v___x_775_; lean_object* v___x_777_; 
lean_del_object(v___x_770_);
lean_dec(v_val_768_);
lean_del_object(v___x_719_);
v___x_775_ = lean_box(0);
if (v_isShared_767_ == 0)
{
lean_ctor_set(v___x_766_, 0, v___x_775_);
v___x_777_ = v___x_766_;
goto v_reusejp_776_;
}
else
{
lean_object* v_reuseFailAlloc_778_; 
v_reuseFailAlloc_778_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_778_, 0, v___x_775_);
v___x_777_ = v_reuseFailAlloc_778_;
goto v_reusejp_776_;
}
v_reusejp_776_:
{
return v___x_777_;
}
}
else
{
lean_object* v___x_779_; lean_object* v___x_780_; 
lean_del_object(v___x_766_);
v___x_779_ = lean_box(0);
v___x_780_ = l_Lean_Elab_InfoTree_format(v_val_768_, v___x_779_);
if (lean_ptr_tag(v___x_780_) == 0)
{
lean_object* v_a_781_; lean_object* v___x_783_; 
lean_del_object(v___x_719_);
v_a_781_ = lean_ctor_get(v___x_780_, 0);
lean_inc(v_a_781_);
lean_dec_ref_known(v___x_780_, 1);
if (v_isShared_771_ == 0)
{
lean_ctor_set_tag(v___x_770_, 0);
lean_ctor_set(v___x_770_, 0, v_a_781_);
v___x_783_ = v___x_770_;
goto v_reusejp_782_;
}
else
{
lean_object* v_reuseFailAlloc_785_; 
v_reuseFailAlloc_785_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_785_, 0, v_a_781_);
v___x_783_ = v_reuseFailAlloc_785_;
goto v_reusejp_782_;
}
v_reusejp_782_:
{
lean_object* v___x_784_; 
v___x_784_ = l_Lean_addTrace___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__2(v___x_772_, v___x_783_, v___y_726_, v___y_727_);
return v___x_784_;
}
}
else
{
lean_object* v_a_786_; lean_object* v___x_788_; uint8_t v_isShared_789_; uint8_t v_isSharedCheck_801_; 
v_a_786_ = lean_ctor_get(v___x_780_, 0);
v_isSharedCheck_801_ = !lean_is_exclusive(v___x_780_);
if (v_isSharedCheck_801_ == 0)
{
v___x_788_ = v___x_780_;
v_isShared_789_ = v_isSharedCheck_801_;
goto v_resetjp_787_;
}
else
{
lean_inc(v_a_786_);
lean_dec(v___x_780_);
v___x_788_ = lean_box(0);
v_isShared_789_ = v_isSharedCheck_801_;
goto v_resetjp_787_;
}
v_resetjp_787_:
{
lean_object* v___x_790_; lean_object* v___x_792_; 
v___x_790_ = lean_io_error_to_string(v_a_786_);
if (v_isShared_771_ == 0)
{
lean_ctor_set_tag(v___x_770_, 3);
lean_ctor_set(v___x_770_, 0, v___x_790_);
v___x_792_ = v___x_770_;
goto v_reusejp_791_;
}
else
{
lean_object* v_reuseFailAlloc_800_; 
v_reuseFailAlloc_800_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_800_, 0, v___x_790_);
v___x_792_ = v_reuseFailAlloc_800_;
goto v_reusejp_791_;
}
v_reusejp_791_:
{
lean_object* v___x_793_; lean_object* v___x_795_; 
v___x_793_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_793_, 0, v___x_792_);
lean_inc(v_ref_738_);
if (v_isShared_720_ == 0)
{
lean_ctor_set(v___x_719_, 1, v___x_793_);
lean_ctor_set(v___x_719_, 0, v_ref_738_);
v___x_795_ = v___x_719_;
goto v_reusejp_794_;
}
else
{
lean_object* v_reuseFailAlloc_799_; 
v_reuseFailAlloc_799_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_799_, 0, v_ref_738_);
lean_ctor_set(v_reuseFailAlloc_799_, 1, v___x_793_);
v___x_795_ = v_reuseFailAlloc_799_;
goto v_reusejp_794_;
}
v_reusejp_794_:
{
lean_object* v___x_797_; 
if (v_isShared_789_ == 0)
{
lean_ctor_set(v___x_788_, 0, v___x_795_);
v___x_797_ = v___x_788_;
goto v_reusejp_796_;
}
else
{
lean_object* v_reuseFailAlloc_798_; 
v_reuseFailAlloc_798_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_798_, 0, v___x_795_);
v___x_797_ = v_reuseFailAlloc_798_;
goto v_reusejp_796_;
}
v_reusejp_796_:
{
return v___x_797_;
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
lean_object* v___x_803_; lean_object* v___x_805_; 
lean_dec(v_infoTree_x3f_723_);
lean_del_object(v___x_719_);
v___x_803_ = lean_box(0);
if (v_isShared_767_ == 0)
{
lean_ctor_set(v___x_766_, 0, v___x_803_);
v___x_805_ = v___x_766_;
goto v_reusejp_804_;
}
else
{
lean_object* v_reuseFailAlloc_806_; 
v_reuseFailAlloc_806_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_806_, 0, v___x_803_);
v___x_805_ = v_reuseFailAlloc_806_;
goto v_reusejp_804_;
}
v_reusejp_804_:
{
return v___x_805_;
}
}
}
}
else
{
lean_dec(v_infoTree_x3f_723_);
lean_del_object(v___x_719_);
return v___x_764_;
}
}
else
{
lean_del_object(v___x_719_);
v___y_609_ = v___f_757_;
v___y_610_ = v___x_761_;
v___y_611_ = v_inheritedTraceOptions_739_;
v___y_612_ = v___x_758_;
v___y_613_ = v_options_736_;
v___y_614_ = v___y_727_;
v___y_615_ = v___x_741_;
v___y_616_ = v_ref_738_;
v___y_617_ = v_hasTrace_740_;
v___y_618_ = v_infoTree_x3f_723_;
v___y_619_ = v___x_752_;
v___y_620_ = v___x_759_;
v___y_621_ = v___y_726_;
goto v___jp_608_;
}
}
else
{
lean_del_object(v___x_719_);
v___y_609_ = v___f_757_;
v___y_610_ = v___x_761_;
v___y_611_ = v_inheritedTraceOptions_739_;
v___y_612_ = v___x_758_;
v___y_613_ = v_options_736_;
v___y_614_ = v___y_727_;
v___y_615_ = v___x_741_;
v___y_616_ = v_ref_738_;
v___y_617_ = v_hasTrace_740_;
v___y_618_ = v_infoTree_x3f_723_;
v___y_619_ = v___x_752_;
v___y_620_ = v___x_759_;
v___y_621_ = v___y_726_;
goto v___jp_608_;
}
}
}
}
else
{
lean_object* v_a_810_; lean_object* v___x_812_; uint8_t v_isShared_813_; uint8_t v_isSharedCheck_817_; 
lean_del_object(v___x_730_);
lean_dec(v_desc_725_);
lean_dec(v_infoTree_x3f_723_);
lean_del_object(v___x_719_);
lean_dec_ref(v_children_717_);
v_a_810_ = lean_ctor_get(v___x_734_, 0);
v_isSharedCheck_817_ = !lean_is_exclusive(v___x_734_);
if (v_isSharedCheck_817_ == 0)
{
v___x_812_ = v___x_734_;
v_isShared_813_ = v_isSharedCheck_817_;
goto v_resetjp_811_;
}
else
{
lean_inc(v_a_810_);
lean_dec(v___x_734_);
v___x_812_ = lean_box(0);
v_isShared_813_ = v_isSharedCheck_817_;
goto v_resetjp_811_;
}
v_resetjp_811_:
{
lean_object* v___x_815_; 
if (v_isShared_813_ == 0)
{
v___x_815_ = v___x_812_;
goto v_reusejp_814_;
}
else
{
lean_object* v_reuseFailAlloc_816_; 
v_reuseFailAlloc_816_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_816_, 0, v_a_810_);
v___x_815_ = v_reuseFailAlloc_816_;
goto v_reusejp_814_;
}
v_reusejp_814_:
{
return v___x_815_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__1(lean_object* v_as_886_, lean_object* v___y_887_, lean_object* v___y_888_){
_start:
{
if (!lean_is_scalar(v_as_886_))
{
lean_object* v_head_892_; lean_object* v_tail_893_; lean_object* v_reportingRange_894_; lean_object* v___x_895_; lean_object* v___x_896_; 
v_head_892_ = lean_ctor_get(v_as_886_, 0);
lean_inc(v_head_892_);
v_tail_893_ = lean_ctor_get(v_as_886_, 1);
lean_inc(v_tail_893_);
lean_dec_ref_known(v_as_886_, 2);
v_reportingRange_894_ = lean_ctor_get(v_head_892_, 1);
lean_inc(v_reportingRange_894_);
v___x_895_ = l_Lean_Language_SnapshotTask_get___redArg(v_head_892_);
v___x_896_ = l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go(v_reportingRange_894_, v___x_895_, v___y_887_, v___y_888_);
if (lean_ptr_tag(v___x_896_) == 0)
{
lean_dec_ref_known(v___x_896_, 1);
v_as_886_ = v_tail_893_;
goto _start;
}
else
{
lean_dec(v_tail_893_);
return v___x_896_;
}
}
else
{
lean_object* v___x_890_; lean_object* v___x_891_; 
v___x_890_ = lean_box(0);
v___x_891_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_891_, 0, v___x_890_);
return v___x_891_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__1___boxed(lean_object* v_as_898_, lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_){
_start:
{
lean_object* v_res_902_; 
v_res_902_ = l_List_forM___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__1(v_as_898_, v___y_899_, v___y_900_);
lean_dec(v___y_900_);
lean_dec_ref(v___y_899_);
return v_res_902_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go___boxed(lean_object* v_range_x3f_903_, lean_object* v_s_904_, lean_object* v_a_905_, lean_object* v_a_906_, lean_object* v_a_907_){
_start:
{
lean_object* v_res_908_; 
v_res_908_ = l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go(v_range_x3f_903_, v_s_904_, v_a_905_, v_a_906_);
lean_dec(v_a_906_);
lean_dec_ref(v_a_905_);
return v_res_908_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__0(lean_object* v_x_909_, lean_object* v_x_910_, lean_object* v___y_911_, lean_object* v___y_912_){
_start:
{
lean_object* v___x_914_; 
v___x_914_ = l_List_mapM_loop___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__0___redArg(v_x_909_, v_x_910_);
return v___x_914_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__0___boxed(lean_object* v_x_915_, lean_object* v_x_916_, lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_){
_start:
{
lean_object* v_res_920_; 
v_res_920_ = l_List_mapM_loop___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__0(v_x_915_, v_x_916_, v___y_917_, v___y_918_);
lean_dec(v___y_918_);
lean_dec_ref(v___y_917_);
return v_res_920_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__9(lean_object* v_00_u03b1_921_, lean_object* v_x_922_, lean_object* v___y_923_, lean_object* v___y_924_){
_start:
{
lean_object* v___x_926_; 
v___x_926_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__9___redArg(v_x_922_);
return v___x_926_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__9___boxed(lean_object* v_00_u03b1_927_, lean_object* v_x_928_, lean_object* v___y_929_, lean_object* v___y_930_, lean_object* v___y_931_){
_start:
{
lean_object* v_res_932_; 
v_res_932_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go_spec__6_spec__9(v_00_u03b1_927_, v_x_928_, v___y_929_, v___y_930_);
lean_dec(v___y_930_);
lean_dec_ref(v___y_929_);
return v_res_932_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTree_trace(lean_object* v_s_933_, lean_object* v_a_934_, lean_object* v_a_935_){
_start:
{
lean_object* v___x_937_; lean_object* v___x_938_; 
v___x_937_ = lean_box(2);
v___x_938_ = l___private_Lean_Language_Util_0__Lean_Language_SnapshotTree_trace_go(v___x_937_, v_s_933_, v_a_934_, v_a_935_);
return v___x_938_;
}
}
LEAN_EXPORT lean_object* l_Lean_Language_SnapshotTree_trace___boxed(lean_object* v_s_939_, lean_object* v_a_940_, lean_object* v_a_941_, lean_object* v_a_942_){
_start:
{
lean_object* v_res_943_; 
v_res_943_ = l_Lean_Language_SnapshotTree_trace(v_s_939_, v_a_940_, v_a_941_);
lean_dec(v_a_941_);
lean_dec_ref(v_a_940_);
return v_res_943_;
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
