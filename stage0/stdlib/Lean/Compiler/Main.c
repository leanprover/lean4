// Lean compiler output
// Module: Lean.Compiler.Main
// Imports: public import Lean.Compiler.LCNF import Lean.Compiler.Options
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Compiler_LCNF_main(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepth;
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
extern lean_object* l_Lean_Compiler_compiler_postponeCompile;
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_profileitIOUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Options_empty;
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Compiler_compile_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Compiler_compile_spec__1___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_compile_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_compile_spec__2___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_compile_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_compile_spec__2___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_compile_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_compile_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_compile_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_compile_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Compiler_compile_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Compiler_compile_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00Lean_Compiler_compile_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Compiler_compile_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00Lean_Compiler_compile_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Compiler_compile_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Compiler_compile_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_compile___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "compiling: "};
static const lean_object* l_Lean_Compiler_compile___lam__0___closed__0 = (const lean_object*)&l_Lean_Compiler_compile___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_compile___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_compile___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_compile___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_compile___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__6(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__6___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__5___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__6(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_compile_spec__5_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_compile_spec__5_spec__8___closed__0 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_compile_spec__5_spec__8___closed__0_value;
static const lean_ctor_object l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_compile_spec__5_spec__8___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_compile_spec__5_spec__8___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_compile_spec__5_spec__8___closed__1 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_compile_spec__5_spec__8___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_compile_spec__5_spec__8(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_compile_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Compiler_compile_spec__5(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Compiler_compile_spec__5___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_compile___lam__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_compile___lam__1___closed__0;
static lean_once_cell_t l_Lean_Compiler_compile___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_compile___lam__1___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_compile___lam__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_compile___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_compile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "compiler new"};
static const lean_object* l_Lean_Compiler_compile___closed__0 = (const lean_object*)&l_Lean_Compiler_compile___closed__0_value;
static const lean_string_object l_Lean_Compiler_compile___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Compiler"};
static const lean_object* l_Lean_Compiler_compile___closed__1 = (const lean_object*)&l_Lean_Compiler_compile___closed__1_value;
static const lean_ctor_object l_Lean_Compiler_compile___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_compile___closed__1_value),LEAN_SCALAR_PTR_LITERAL(253, 55, 142, 128, 91, 63, 88, 28)}};
static const lean_object* l_Lean_Compiler_compile___closed__2 = (const lean_object*)&l_Lean_Compiler_compile___closed__2_value;
static const lean_string_object l_Lean_Compiler_compile___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Compiler_compile___closed__3 = (const lean_object*)&l_Lean_Compiler_compile___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_compile(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_compile___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__0_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__0_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__0_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__1_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__0_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__1_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__1_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__2_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__2_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__2_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__3_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__1_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__2_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__3_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__3_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__4_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__3_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Compiler_compile___closed__1_value),LEAN_SCALAR_PTR_LITERAL(72, 245, 227, 28, 172, 102, 215, 20)}};
static const lean_object* l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__4_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__4_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__5_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Main"};
static const lean_object* l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__5_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__5_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__6_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__4_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__5_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(109, 231, 106, 210, 155, 191, 188, 215)}};
static const lean_object* l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__6_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__6_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__7_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__6_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(88, 110, 247, 202, 196, 18, 225, 12)}};
static const lean_object* l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__7_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__7_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__8_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__7_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__2_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(209, 199, 171, 242, 108, 0, 168, 62)}};
static const lean_object* l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__8_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__8_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__9_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__8_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Compiler_compile___closed__1_value),LEAN_SCALAR_PTR_LITERAL(223, 224, 113, 12, 117, 229, 139, 207)}};
static const lean_object* l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__9_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__9_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__10_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__10_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__10_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__11_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__9_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__10_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(254, 173, 214, 72, 203, 43, 191, 75)}};
static const lean_object* l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__11_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__11_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__12_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__12_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__12_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__13_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__11_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__12_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(31, 211, 100, 122, 27, 185, 240, 172)}};
static const lean_object* l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__13_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__13_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__14_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__13_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__2_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(210, 110, 221, 45, 141, 179, 128, 62)}};
static const lean_object* l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__14_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__14_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__15_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__14_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Compiler_compile___closed__1_value),LEAN_SCALAR_PTR_LITERAL(32, 7, 52, 191, 12, 227, 44, 166)}};
static const lean_object* l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__15_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__15_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__16_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__15_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__5_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(229, 220, 174, 246, 72, 178, 46, 181)}};
static const lean_object* l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__16_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__16_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__17_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__16_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value),((lean_object*)(((size_t)(509999922) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(58, 199, 166, 135, 2, 243, 26, 150)}};
static const lean_object* l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__17_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__17_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__18_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__18_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__18_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__19_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__17_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__18_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(21, 17, 12, 122, 46, 204, 68, 176)}};
static const lean_object* l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__19_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__19_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__20_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__20_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__20_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__21_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__19_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__20_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(213, 30, 97, 98, 87, 32, 148, 239)}};
static const lean_object* l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__21_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__21_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__22_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__21_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(88, 94, 102, 220, 218, 136, 156, 190)}};
static const lean_object* l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__22_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__22_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__23_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "stat"};
static const lean_object* l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__23_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__23_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__24_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_compile___closed__1_value),LEAN_SCALAR_PTR_LITERAL(253, 55, 142, 128, 91, 63, 88, 28)}};
static const lean_ctor_object l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__24_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__24_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__23_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(17, 239, 216, 162, 43, 249, 69, 56)}};
static const lean_object* l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__24_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__24_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Compiler_compile_spec__1(lean_object* v_opts_1_, lean_object* v_opt_2_){
_start:
{
lean_object* v_name_3_; lean_object* v_defValue_4_; lean_object* v_map_5_; lean_object* v___x_6_; 
v_name_3_ = lean_ctor_get(v_opt_2_, 0);
v_defValue_4_ = lean_ctor_get(v_opt_2_, 1);
v_map_5_ = lean_ctor_get(v_opts_1_, 0);
v___x_6_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_5_, v_name_3_);
if (!lean_is_scalar(v___x_6_))
{
lean_object* v_val_7_; 
v_val_7_ = lean_ctor_get(v___x_6_, 0);
lean_inc(v_val_7_);
lean_dec_ref_known(v___x_6_, 1);
if (lean_obj_tag(v_val_7_) == 3)
{
lean_object* v_v_8_; 
v_v_8_ = lean_ctor_get(v_val_7_, 0);
lean_inc(v_v_8_);
lean_dec_ref_known(v_val_7_, 1);
return v_v_8_;
}
else
{
lean_dec(v_val_7_);
lean_inc(v_defValue_4_);
return v_defValue_4_;
}
}
else
{
lean_inc(v_defValue_4_);
return v_defValue_4_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Compiler_compile_spec__1___boxed(lean_object* v_opts_9_, lean_object* v_opt_10_){
_start:
{
lean_object* v_res_11_; 
v_res_11_ = l_Lean_Option_get___at___00Lean_Compiler_compile_spec__1(v_opts_9_, v_opt_10_);
lean_dec_ref(v_opt_10_);
lean_dec_ref(v_opts_9_);
return v_res_11_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_compile_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; 
v___x_12_ = lean_unsigned_to_nat(32u);
v___x_13_ = lean_mk_empty_array_with_capacity(v___x_12_);
v___x_14_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_14_, 0, v___x_13_);
return v___x_14_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_compile_spec__2___redArg___closed__1(void){
_start:
{
size_t v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; 
v___x_15_ = ((size_t)5ULL);
v___x_16_ = lean_unsigned_to_nat(0u);
v___x_17_ = lean_unsigned_to_nat(32u);
v___x_18_ = lean_mk_empty_array_with_capacity(v___x_17_);
v___x_19_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_compile_spec__2___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_compile_spec__2___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_compile_spec__2___redArg___closed__0);
v___x_20_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_20_, 0, v___x_19_);
lean_ctor_set(v___x_20_, 1, v___x_18_);
lean_ctor_set(v___x_20_, 2, v___x_16_);
lean_ctor_set(v___x_20_, 3, v___x_16_);
lean_ctor_set_usize(v___x_20_, 4, v___x_15_);
return v___x_20_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_compile_spec__2___redArg(lean_object* v___y_21_){
_start:
{
lean_object* v___x_23_; lean_object* v_traceState_24_; lean_object* v_traces_25_; lean_object* v___x_26_; lean_object* v_traceState_27_; lean_object* v_env_28_; lean_object* v_nextMacroScope_29_; lean_object* v_ngen_30_; lean_object* v_auxDeclNGen_31_; lean_object* v_cache_32_; lean_object* v_recordedDeps_33_; lean_object* v_messages_34_; lean_object* v_infoState_35_; lean_object* v_snapshotTasks_36_; lean_object* v___x_38_; uint8_t v_isShared_39_; uint8_t v_isSharedCheck_55_; 
v___x_23_ = lean_st_ref_get(v___y_21_);
v_traceState_24_ = lean_ctor_get(v___x_23_, 4);
lean_inc_ref(v_traceState_24_);
lean_dec(v___x_23_);
v_traces_25_ = lean_ctor_get(v_traceState_24_, 0);
lean_inc_ref(v_traces_25_);
lean_dec_ref(v_traceState_24_);
v___x_26_ = lean_st_ref_take(v___y_21_);
v_traceState_27_ = lean_ctor_get(v___x_26_, 4);
v_env_28_ = lean_ctor_get(v___x_26_, 0);
v_nextMacroScope_29_ = lean_ctor_get(v___x_26_, 1);
v_ngen_30_ = lean_ctor_get(v___x_26_, 2);
v_auxDeclNGen_31_ = lean_ctor_get(v___x_26_, 3);
v_cache_32_ = lean_ctor_get(v___x_26_, 5);
v_recordedDeps_33_ = lean_ctor_get(v___x_26_, 6);
v_messages_34_ = lean_ctor_get(v___x_26_, 7);
v_infoState_35_ = lean_ctor_get(v___x_26_, 8);
v_snapshotTasks_36_ = lean_ctor_get(v___x_26_, 9);
v_isSharedCheck_55_ = !lean_is_exclusive(v___x_26_);
if (v_isSharedCheck_55_ == 0)
{
v___x_38_ = v___x_26_;
v_isShared_39_ = v_isSharedCheck_55_;
goto v_resetjp_37_;
}
else
{
lean_inc(v_snapshotTasks_36_);
lean_inc(v_infoState_35_);
lean_inc(v_messages_34_);
lean_inc(v_recordedDeps_33_);
lean_inc(v_cache_32_);
lean_inc(v_traceState_27_);
lean_inc(v_auxDeclNGen_31_);
lean_inc(v_ngen_30_);
lean_inc(v_nextMacroScope_29_);
lean_inc(v_env_28_);
lean_dec(v___x_26_);
v___x_38_ = lean_box(0);
v_isShared_39_ = v_isSharedCheck_55_;
goto v_resetjp_37_;
}
v_resetjp_37_:
{
uint64_t v_tid_40_; lean_object* v___x_42_; uint8_t v_isShared_43_; uint8_t v_isSharedCheck_53_; 
v_tid_40_ = lean_ctor_get_uint64(v_traceState_27_, sizeof(void*)*1);
v_isSharedCheck_53_ = !lean_is_exclusive(v_traceState_27_);
if (v_isSharedCheck_53_ == 0)
{
lean_object* v_unused_54_; 
v_unused_54_ = lean_ctor_get(v_traceState_27_, 0);
lean_dec(v_unused_54_);
v___x_42_ = v_traceState_27_;
v_isShared_43_ = v_isSharedCheck_53_;
goto v_resetjp_41_;
}
else
{
lean_dec(v_traceState_27_);
v___x_42_ = lean_box(0);
v_isShared_43_ = v_isSharedCheck_53_;
goto v_resetjp_41_;
}
v_resetjp_41_:
{
lean_object* v___x_44_; lean_object* v___x_46_; 
v___x_44_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_compile_spec__2___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_compile_spec__2___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_compile_spec__2___redArg___closed__1);
if (v_isShared_43_ == 0)
{
lean_ctor_set(v___x_42_, 0, v___x_44_);
v___x_46_ = v___x_42_;
goto v_reusejp_45_;
}
else
{
lean_object* v_reuseFailAlloc_52_; 
v_reuseFailAlloc_52_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_52_, 0, v___x_44_);
lean_ctor_set_uint64(v_reuseFailAlloc_52_, sizeof(void*)*1, v_tid_40_);
v___x_46_ = v_reuseFailAlloc_52_;
goto v_reusejp_45_;
}
v_reusejp_45_:
{
lean_object* v___x_48_; 
if (v_isShared_39_ == 0)
{
lean_ctor_set(v___x_38_, 4, v___x_46_);
v___x_48_ = v___x_38_;
goto v_reusejp_47_;
}
else
{
lean_object* v_reuseFailAlloc_51_; 
v_reuseFailAlloc_51_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_51_, 0, v_env_28_);
lean_ctor_set(v_reuseFailAlloc_51_, 1, v_nextMacroScope_29_);
lean_ctor_set(v_reuseFailAlloc_51_, 2, v_ngen_30_);
lean_ctor_set(v_reuseFailAlloc_51_, 3, v_auxDeclNGen_31_);
lean_ctor_set(v_reuseFailAlloc_51_, 4, v___x_46_);
lean_ctor_set(v_reuseFailAlloc_51_, 5, v_cache_32_);
lean_ctor_set(v_reuseFailAlloc_51_, 6, v_recordedDeps_33_);
lean_ctor_set(v_reuseFailAlloc_51_, 7, v_messages_34_);
lean_ctor_set(v_reuseFailAlloc_51_, 8, v_infoState_35_);
lean_ctor_set(v_reuseFailAlloc_51_, 9, v_snapshotTasks_36_);
v___x_48_ = v_reuseFailAlloc_51_;
goto v_reusejp_47_;
}
v_reusejp_47_:
{
lean_object* v___x_49_; uint8_t v_tag_50_; 
v___x_49_ = lean_st_ref_put(v___y_21_, v___x_48_);
v_tag_50_ = 0;
struct lean_results_1 _res = {v_traces_25_, v_tag_50_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_compile_spec__2___redArg___boxed(lean_object* v___y_56_, lean_object* v___y_57_){
_start:
{
lean_object* v_res_58_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_compile_spec__2___redArg(v___y_56_);
v_res_58_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_58_, 0, _res.v0);
}
lean_dec(v___y_56_);
return v_res_58_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_compile_spec__2(lean_object* v___y_59_, lean_object* v___y_60_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_compile_spec__2___redArg(v___y_60_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_compile_spec__2___boxed(lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_){
_start:
{
lean_object* v_res_67_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_compile_spec__2(v___y_64_, v___y_65_);
v_res_67_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_67_, 0, _res.v0);
}
lean_dec(v___y_65_);
lean_dec_ref(v___y_64_);
return v_res_67_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Compiler_compile_spec__3(lean_object* v_opts_68_, lean_object* v_opt_69_){
_start:
{
lean_object* v_name_70_; lean_object* v_defValue_71_; lean_object* v_map_72_; lean_object* v___x_73_; 
v_name_70_ = lean_ctor_get(v_opt_69_, 0);
v_defValue_71_ = lean_ctor_get(v_opt_69_, 1);
v_map_72_ = lean_ctor_get(v_opts_68_, 0);
v___x_73_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_72_, v_name_70_);
if (!lean_is_scalar(v___x_73_))
{
lean_object* v_val_75_; 
v_val_75_ = lean_ctor_get(v___x_73_, 0);
lean_inc(v_val_75_);
lean_dec_ref_known(v___x_73_, 1);
if (lean_obj_tag(v_val_75_) == 1)
{
uint8_t v_v_76_; 
v_v_76_ = lean_ctor_get_uint8(v_val_75_, 0);
lean_dec_ref_known(v_val_75_, 0);
return v_v_76_;
}
else
{
uint8_t v___x_77_; 
lean_dec(v_val_75_);
v___x_77_ = lean_unbox(v_defValue_71_);
return v___x_77_;
}
}
else
{
uint8_t v___x_74_; 
v___x_74_ = lean_unbox(v_defValue_71_);
return v___x_74_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Compiler_compile_spec__3___boxed(lean_object* v_opts_78_, lean_object* v_opt_79_){
_start:
{
uint8_t v_res_80_; lean_object* v_r_81_; 
v_res_80_ = l_Lean_Option_get___at___00Lean_Compiler_compile_spec__3(v_opts_78_, v_opt_79_);
lean_dec_ref(v_opt_79_);
lean_dec_ref(v_opts_78_);
v_r_81_ = lean_box(v_res_80_);
return v_r_81_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00Lean_Compiler_compile_spec__6___redArg(lean_object* v_category_82_, lean_object* v_opts_83_, lean_object* v_act_84_, lean_object* v_decl_85_, lean_object* v___y_86_, lean_object* v___y_87_){
_start:
{
lean_object* v___x_89_; 
lean_inc(v___y_87_);
lean_inc_ref(v___y_86_);
v___x_89_ = lean_apply_2(v_act_84_, v___y_86_, v___y_87_);
return l_Lean_profileitIOUnsafe___redArg(v_category_82_, v_opts_83_, v___x_89_, v_decl_85_);
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Compiler_compile_spec__6___redArg___boxed(lean_object* v_category_92_, lean_object* v_opts_93_, lean_object* v_act_94_, lean_object* v_decl_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_){
_start:
{
lean_object* v_res_99_; 
{
struct lean_results_1 _res = l_Lean_profileitM___at___00Lean_Compiler_compile_spec__6___redArg(v_category_92_, v_opts_93_, v_act_94_, v_decl_95_, v___y_96_, v___y_97_);
v_res_99_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_99_, 0, _res.v0);
}
lean_dec(v___y_97_);
lean_dec_ref(v___y_96_);
lean_dec_ref(v_opts_93_);
lean_dec_ref(v_category_92_);
return v_res_99_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00Lean_Compiler_compile_spec__6(lean_object* v_00_u03b1_100_, lean_object* v_category_101_, lean_object* v_opts_102_, lean_object* v_act_103_, lean_object* v_decl_104_, lean_object* v___y_105_, lean_object* v___y_106_){
_start:
{
return l_Lean_profileitM___at___00Lean_Compiler_compile_spec__6___redArg(v_category_101_, v_opts_102_, v_act_103_, v_decl_104_, v___y_105_, v___y_106_);
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Compiler_compile_spec__6___boxed(lean_object* v_00_u03b1_110_, lean_object* v_category_111_, lean_object* v_opts_112_, lean_object* v_act_113_, lean_object* v_decl_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_){
_start:
{
lean_object* v_res_118_; 
{
struct lean_results_1 _res = l_Lean_profileitM___at___00Lean_Compiler_compile_spec__6(v_00_u03b1_110_, v_category_111_, v_opts_112_, v_act_113_, v_decl_114_, v___y_115_, v___y_116_);
v_res_118_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_118_, 0, _res.v0);
}
lean_dec(v___y_116_);
lean_dec_ref(v___y_115_);
lean_dec_ref(v_opts_112_);
lean_dec_ref(v_category_111_);
return v_res_118_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Compiler_compile_spec__0(lean_object* v_a_119_, lean_object* v_a_120_){
_start:
{
if (!lean_is_scalar(v_a_119_))
{
lean_object* v_head_122_; lean_object* v_tail_123_; lean_object* v___x_125_; uint8_t v_isShared_126_; uint8_t v_isSharedCheck_132_; 
v_head_122_ = lean_ctor_get(v_a_119_, 0);
v_tail_123_ = lean_ctor_get(v_a_119_, 1);
v_isSharedCheck_132_ = !lean_is_exclusive(v_a_119_);
if (v_isSharedCheck_132_ == 0)
{
v___x_125_ = v_a_119_;
v_isShared_126_ = v_isSharedCheck_132_;
goto v_resetjp_124_;
}
else
{
lean_inc(v_tail_123_);
lean_inc(v_head_122_);
lean_dec(v_a_119_);
v___x_125_ = lean_box(0);
v_isShared_126_ = v_isSharedCheck_132_;
goto v_resetjp_124_;
}
v_resetjp_124_:
{
lean_object* v___x_127_; lean_object* v___x_129_; 
v___x_127_ = l_Lean_MessageData_ofName(v_head_122_);
if (v_isShared_126_ == 0)
{
lean_ctor_set(v___x_125_, 1, v_a_120_);
lean_ctor_set(v___x_125_, 0, v___x_127_);
v___x_129_ = v___x_125_;
goto v_reusejp_128_;
}
else
{
lean_object* v_reuseFailAlloc_131_; 
v_reuseFailAlloc_131_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_131_, 0, v___x_127_);
lean_ctor_set(v_reuseFailAlloc_131_, 1, v_a_120_);
v___x_129_ = v_reuseFailAlloc_131_;
goto v_reusejp_128_;
}
v_reusejp_128_:
{
v_a_119_ = v_tail_123_;
v_a_120_ = v___x_129_;
goto _start;
}
}
}
else
{
lean_object* v___x_121_; 
v___x_121_ = l_List_reverse___redArg(v_a_120_);
return v___x_121_;
}
}
}
static lean_object* _init_l_Lean_Compiler_compile___lam__0___closed__1(void){
_start:
{
lean_object* v___x_134_; lean_object* v___x_135_; 
v___x_134_ = ((lean_object*)(l_Lean_Compiler_compile___lam__0___closed__0));
v___x_135_ = l_Lean_stringToMessageData(v___x_134_);
return v___x_135_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_compile___lam__0(lean_object* v_declNames_136_, lean_object* v_x_137_, lean_object* v___y_138_, lean_object* v___y_139_){
_start:
{
lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; uint8_t v_tag_147_; 
v___x_141_ = lean_obj_once(&l_Lean_Compiler_compile___lam__0___closed__1, &l_Lean_Compiler_compile___lam__0___closed__1_once, _init_l_Lean_Compiler_compile___lam__0___closed__1);
v___x_142_ = lean_array_to_list(v_declNames_136_);
v___x_143_ = lean_box(0);
v___x_144_ = l_List_mapTR_loop___at___00Lean_Compiler_compile_spec__0(v___x_142_, v___x_143_);
v___x_145_ = l_Lean_MessageData_ofList(v___x_144_);
v___x_146_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_146_, 0, v___x_141_);
lean_ctor_set(v___x_146_, 1, v___x_145_);
v_tag_147_ = 0;
struct lean_results_1 _res = {v___x_146_, v_tag_147_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_compile___lam__0___boxed(lean_object* v_declNames_148_, lean_object* v_x_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_){
_start:
{
lean_object* v_res_153_; 
{
struct lean_results_1 _res = l_Lean_Compiler_compile___lam__0(v_declNames_148_, v_x_149_, v___y_150_, v___y_151_);
v_res_153_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_153_, 0, _res.v0);
}
lean_dec(v___y_151_);
lean_dec_ref(v___y_150_);
lean_dec_ref(v_x_149_);
return v_res_153_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__6(lean_object* v_e_154_){
_start:
{
if (lean_ptr_tag(v_e_154_) == 0)
{
uint8_t v___x_155_; 
v___x_155_ = 2;
return v___x_155_;
}
else
{
uint8_t v___x_156_; 
v___x_156_ = 0;
return v___x_156_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__6___boxed(lean_object* v_e_157_){
_start:
{
uint8_t v_res_158_; lean_object* v_r_159_; 
v_res_158_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__6(v_e_157_);
lean_dec_ref(v_e_157_);
v_r_159_ = lean_box(v_res_158_);
return v_r_159_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__5___redArg(lean_object* v_x_160_){
_start:
{
if (lean_ptr_tag(v_x_160_) == 0)
{
lean_object* v_a_162_; uint8_t v_tag_163_; 
v_a_162_ = lean_ctor_get(v_x_160_, 0);
v_tag_163_ = 1;
lean_inc(v_a_162_);
struct lean_results_1 _res = {v_a_162_, v_tag_163_};
return _res;
}
else
{
lean_object* v_a_164_; uint8_t v_tag_165_; 
v_a_164_ = lean_ctor_get(v_x_160_, 0);
v_tag_165_ = 0;
lean_inc(v_a_164_);
struct lean_results_1 _res = {v_a_164_, v_tag_165_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__5___redArg___boxed(lean_object* v_x_166_, lean_object* v___y_167_){
_start:
{
lean_object* v_res_168_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__5___redArg(v_x_166_);
v_res_168_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_168_, 0, _res.v0);
}
lean_dec_ref(v_x_166_);
return v_res_168_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__6(size_t v_sz_169_, size_t v_i_170_, lean_object* v_bs_171_){
_start:
{
uint8_t v___x_172_; 
v___x_172_ = lean_usize_dec_lt(v_i_170_, v_sz_169_);
if (v___x_172_ == 0)
{
return v_bs_171_;
}
else
{
lean_object* v_v_173_; lean_object* v_msg_174_; lean_object* v___x_175_; lean_object* v_bs_x27_176_; size_t v___x_177_; size_t v___x_178_; lean_object* v___x_179_; 
v_v_173_ = lean_array_uget_borrowed(v_bs_171_, v_i_170_);
v_msg_174_ = lean_ctor_get(v_v_173_, 1);
lean_inc_ref(v_msg_174_);
v___x_175_ = lean_unsigned_to_nat(0u);
v_bs_x27_176_ = lean_array_uset(v_bs_171_, v_i_170_, v___x_175_);
v___x_177_ = ((size_t)1ULL);
v___x_178_ = lean_usize_add(v_i_170_, v___x_177_);
v___x_179_ = lean_array_uset(v_bs_x27_176_, v_i_170_, v_msg_174_);
v_i_170_ = v___x_178_;
v_bs_171_ = v___x_179_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__6___boxed(lean_object* v_sz_181_, lean_object* v_i_182_, lean_object* v_bs_183_){
_start:
{
size_t v_sz_boxed_184_; size_t v_i_boxed_185_; lean_object* v_res_186_; 
v_sz_boxed_184_ = lean_unbox_usize(v_sz_181_);
lean_dec(v_sz_181_);
v_i_boxed_185_ = lean_unbox_usize(v_i_182_);
lean_dec(v_i_182_);
v_res_186_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__6(v_sz_boxed_184_, v_i_boxed_185_, v_bs_183_);
return v_res_186_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__0(void){
_start:
{
lean_object* v___x_187_; 
v___x_187_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_187_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__1(void){
_start:
{
lean_object* v___x_188_; lean_object* v___x_189_; 
v___x_188_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__0, &l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__0);
v___x_189_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_189_, 0, v___x_188_);
return v___x_189_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__2(void){
_start:
{
lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; 
v___x_190_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__1, &l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__1);
v___x_191_ = lean_unsigned_to_nat(0u);
v___x_192_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_192_, 0, v___x_191_);
lean_ctor_set(v___x_192_, 1, v___x_191_);
lean_ctor_set(v___x_192_, 2, v___x_191_);
lean_ctor_set(v___x_192_, 3, v___x_191_);
lean_ctor_set(v___x_192_, 4, v___x_190_);
lean_ctor_set(v___x_192_, 5, v___x_190_);
lean_ctor_set(v___x_192_, 6, v___x_190_);
lean_ctor_set(v___x_192_, 7, v___x_190_);
lean_ctor_set(v___x_192_, 8, v___x_190_);
lean_ctor_set(v___x_192_, 9, v___x_190_);
lean_ctor_set(v___x_192_, 10, v___x_190_);
return v___x_192_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__3(void){
_start:
{
lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; 
v___x_193_ = lean_unsigned_to_nat(32u);
v___x_194_ = lean_mk_empty_array_with_capacity(v___x_193_);
v___x_195_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_195_, 0, v___x_194_);
return v___x_195_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__4(void){
_start:
{
size_t v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; 
v___x_196_ = ((size_t)5ULL);
v___x_197_ = lean_unsigned_to_nat(0u);
v___x_198_ = lean_unsigned_to_nat(32u);
v___x_199_ = lean_mk_empty_array_with_capacity(v___x_198_);
v___x_200_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__3, &l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__3);
v___x_201_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_201_, 0, v___x_200_);
lean_ctor_set(v___x_201_, 1, v___x_199_);
lean_ctor_set(v___x_201_, 2, v___x_197_);
lean_ctor_set(v___x_201_, 3, v___x_197_);
lean_ctor_set_usize(v___x_201_, 4, v___x_196_);
return v___x_201_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__5(void){
_start:
{
lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; 
v___x_202_ = lean_box(1);
v___x_203_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__4, &l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__4);
v___x_204_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__1, &l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__1);
v___x_205_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_205_, 0, v___x_204_);
lean_ctor_set(v___x_205_, 1, v___x_203_);
lean_ctor_set(v___x_205_, 2, v___x_202_);
return v___x_205_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7(lean_object* v_msgData_206_, lean_object* v___y_207_, lean_object* v___y_208_){
_start:
{
lean_object* v___x_210_; lean_object* v_toCold_211_; lean_object* v_env_212_; lean_object* v_options_213_; uint8_t v___x_214_; lean_object* v_env_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; uint8_t v_tag_220_; 
v___x_210_ = lean_st_ref_get(v___y_208_);
v_toCold_211_ = lean_ctor_get(v___y_207_, 0);
v_env_212_ = lean_ctor_get(v___x_210_, 0);
lean_inc_ref(v_env_212_);
lean_dec(v___x_210_);
v_options_213_ = lean_ctor_get(v_toCold_211_, 2);
v___x_214_ = 0;
v_env_215_ = l_Lean_Environment_setRecordingDeps(v_env_212_, v___x_214_);
v___x_216_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__2, &l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__2);
v___x_217_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__5, &l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__5);
lean_inc_ref(v_options_213_);
v___x_218_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_218_, 0, v_env_215_);
lean_ctor_set(v___x_218_, 1, v___x_216_);
lean_ctor_set(v___x_218_, 2, v___x_217_);
lean_ctor_set(v___x_218_, 3, v_options_213_);
v___x_219_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_219_, 0, v___x_218_);
lean_ctor_set(v___x_219_, 1, v_msgData_206_);
v_tag_220_ = 0;
struct lean_results_1 _res = {v___x_219_, v_tag_220_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___boxed(lean_object* v_msgData_221_, lean_object* v___y_222_, lean_object* v___y_223_, lean_object* v___y_224_){
_start:
{
lean_object* v_res_225_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7(v_msgData_221_, v___y_222_, v___y_223_);
v_res_225_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_225_, 0, _res.v0);
}
lean_dec(v___y_223_);
lean_dec_ref(v___y_222_);
return v_res_225_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4(lean_object* v_oldTraces_226_, lean_object* v_data_227_, lean_object* v_ref_228_, lean_object* v_msg_229_, lean_object* v___y_230_, lean_object* v___y_231_){
_start:
{
lean_object* v_toCold_233_; lean_object* v_currRecDepth_234_; lean_object* v_ref_235_; uint16_t v_optionFlags_236_; uint8_t v_suppressElabErrors_237_; uint8_t v_checkDeprecated_238_; uint8_t v_isRecordingDeps_239_; lean_object* v_ref_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v_traceState_243_; lean_object* v_traces_244_; lean_object* v___x_245_; size_t v_sz_246_; size_t v___x_247_; lean_object* v___x_248_; lean_object* v_msg_249_; lean_object* v___y_250_; uint8_t v___y_251_; lean_object* v___x_252_; lean_object* v_traceState_253_; lean_object* v_env_254_; lean_object* v_nextMacroScope_255_; lean_object* v_ngen_256_; lean_object* v_auxDeclNGen_257_; lean_object* v_cache_258_; lean_object* v_recordedDeps_259_; lean_object* v_messages_260_; lean_object* v_infoState_261_; lean_object* v_snapshotTasks_262_; lean_object* v___x_264_; uint8_t v_isShared_265_; uint8_t v_isSharedCheck_283_; 
v_toCold_233_ = lean_ctor_get(v___y_230_, 0);
v_currRecDepth_234_ = lean_ctor_get(v___y_230_, 1);
v_ref_235_ = lean_ctor_get(v___y_230_, 2);
v_optionFlags_236_ = lean_ctor_get_uint16(v___y_230_, sizeof(void*)*3);
v_suppressElabErrors_237_ = lean_ctor_get_uint8(v___y_230_, sizeof(void*)*3 + 2);
v_checkDeprecated_238_ = lean_ctor_get_uint8(v___y_230_, sizeof(void*)*3 + 3);
v_isRecordingDeps_239_ = lean_ctor_get_uint8(v___y_230_, sizeof(void*)*3 + 4);
v_ref_240_ = l_Lean_replaceRef(v_ref_228_, v_ref_235_);
lean_inc(v_currRecDepth_234_);
lean_inc_ref(v_toCold_233_);
v___x_241_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_241_, 0, v_toCold_233_);
lean_ctor_set(v___x_241_, 1, v_currRecDepth_234_);
lean_ctor_set(v___x_241_, 2, v_ref_240_);
lean_ctor_set_uint16(v___x_241_, sizeof(void*)*3, v_optionFlags_236_);
lean_ctor_set_uint8(v___x_241_, sizeof(void*)*3 + 2, v_suppressElabErrors_237_);
lean_ctor_set_uint8(v___x_241_, sizeof(void*)*3 + 3, v_checkDeprecated_238_);
lean_ctor_set_uint8(v___x_241_, sizeof(void*)*3 + 4, v_isRecordingDeps_239_);
v___x_242_ = lean_st_ref_get(v___y_231_);
v_traceState_243_ = lean_ctor_get(v___x_242_, 4);
lean_inc_ref(v_traceState_243_);
lean_dec(v___x_242_);
v_traces_244_ = lean_ctor_get(v_traceState_243_, 0);
lean_inc_ref(v_traces_244_);
lean_dec_ref(v_traceState_243_);
v___x_245_ = l_Lean_PersistentArray_toArray___redArg(v_traces_244_);
lean_dec_ref(v_traces_244_);
v_sz_246_ = lean_array_size(v___x_245_);
v___x_247_ = ((size_t)0ULL);
v___x_248_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__6(v_sz_246_, v___x_247_, v___x_245_);
v_msg_249_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_249_, 0, v_data_227_);
lean_ctor_set(v_msg_249_, 1, v_msg_229_);
lean_ctor_set(v_msg_249_, 2, v___x_248_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7(v_msg_249_, v___x_241_, v___y_231_);
v___y_250_ = _res.v0;
v___y_251_ = _res.v1;
}
lean_dec_ref_known(v___x_241_, 3);
v___x_252_ = lean_st_ref_take(v___y_231_);
v_traceState_253_ = lean_ctor_get(v___x_252_, 4);
v_env_254_ = lean_ctor_get(v___x_252_, 0);
v_nextMacroScope_255_ = lean_ctor_get(v___x_252_, 1);
v_ngen_256_ = lean_ctor_get(v___x_252_, 2);
v_auxDeclNGen_257_ = lean_ctor_get(v___x_252_, 3);
v_cache_258_ = lean_ctor_get(v___x_252_, 5);
v_recordedDeps_259_ = lean_ctor_get(v___x_252_, 6);
v_messages_260_ = lean_ctor_get(v___x_252_, 7);
v_infoState_261_ = lean_ctor_get(v___x_252_, 8);
v_snapshotTasks_262_ = lean_ctor_get(v___x_252_, 9);
v_isSharedCheck_283_ = !lean_is_exclusive(v___x_252_);
if (v_isSharedCheck_283_ == 0)
{
v___x_264_ = v___x_252_;
v_isShared_265_ = v_isSharedCheck_283_;
goto v_resetjp_263_;
}
else
{
lean_inc(v_snapshotTasks_262_);
lean_inc(v_infoState_261_);
lean_inc(v_messages_260_);
lean_inc(v_recordedDeps_259_);
lean_inc(v_cache_258_);
lean_inc(v_traceState_253_);
lean_inc(v_auxDeclNGen_257_);
lean_inc(v_ngen_256_);
lean_inc(v_nextMacroScope_255_);
lean_inc(v_env_254_);
lean_dec(v___x_252_);
v___x_264_ = lean_box(0);
v_isShared_265_ = v_isSharedCheck_283_;
goto v_resetjp_263_;
}
v_resetjp_263_:
{
uint64_t v_tid_266_; lean_object* v___x_268_; uint8_t v_isShared_269_; uint8_t v_isSharedCheck_281_; 
v_tid_266_ = lean_ctor_get_uint64(v_traceState_253_, sizeof(void*)*1);
v_isSharedCheck_281_ = !lean_is_exclusive(v_traceState_253_);
if (v_isSharedCheck_281_ == 0)
{
lean_object* v_unused_282_; 
v_unused_282_ = lean_ctor_get(v_traceState_253_, 0);
lean_dec(v_unused_282_);
v___x_268_ = v_traceState_253_;
v_isShared_269_ = v_isSharedCheck_281_;
goto v_resetjp_267_;
}
else
{
lean_dec(v_traceState_253_);
v___x_268_ = lean_box(0);
v_isShared_269_ = v_isSharedCheck_281_;
goto v_resetjp_267_;
}
v_resetjp_267_:
{
lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_274_; 
v___x_270_ = lean_box(0);
v___x_271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_271_, 0, v_ref_228_);
lean_ctor_set(v___x_271_, 1, v___y_250_);
v___x_272_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_226_, v___x_271_);
if (v_isShared_269_ == 0)
{
lean_ctor_set(v___x_268_, 0, v___x_272_);
v___x_274_ = v___x_268_;
goto v_reusejp_273_;
}
else
{
lean_object* v_reuseFailAlloc_280_; 
v_reuseFailAlloc_280_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_280_, 0, v___x_272_);
lean_ctor_set_uint64(v_reuseFailAlloc_280_, sizeof(void*)*1, v_tid_266_);
v___x_274_ = v_reuseFailAlloc_280_;
goto v_reusejp_273_;
}
v_reusejp_273_:
{
lean_object* v___x_276_; 
if (v_isShared_265_ == 0)
{
lean_ctor_set(v___x_264_, 4, v___x_274_);
v___x_276_ = v___x_264_;
goto v_reusejp_275_;
}
else
{
lean_object* v_reuseFailAlloc_279_; 
v_reuseFailAlloc_279_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_279_, 0, v_env_254_);
lean_ctor_set(v_reuseFailAlloc_279_, 1, v_nextMacroScope_255_);
lean_ctor_set(v_reuseFailAlloc_279_, 2, v_ngen_256_);
lean_ctor_set(v_reuseFailAlloc_279_, 3, v_auxDeclNGen_257_);
lean_ctor_set(v_reuseFailAlloc_279_, 4, v___x_274_);
lean_ctor_set(v_reuseFailAlloc_279_, 5, v_cache_258_);
lean_ctor_set(v_reuseFailAlloc_279_, 6, v_recordedDeps_259_);
lean_ctor_set(v_reuseFailAlloc_279_, 7, v_messages_260_);
lean_ctor_set(v_reuseFailAlloc_279_, 8, v_infoState_261_);
lean_ctor_set(v_reuseFailAlloc_279_, 9, v_snapshotTasks_262_);
v___x_276_ = v_reuseFailAlloc_279_;
goto v_reusejp_275_;
}
v_reusejp_275_:
{
lean_object* v___x_277_; uint8_t v_tag_278_; 
v___x_277_ = lean_st_ref_put(v___y_231_, v___x_276_);
v_tag_278_ = 0;
struct lean_results_1 _res = {v___x_270_, v_tag_278_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4___boxed(lean_object* v_oldTraces_284_, lean_object* v_data_285_, lean_object* v_ref_286_, lean_object* v_msg_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_){
_start:
{
lean_object* v_res_291_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4(v_oldTraces_284_, v_data_285_, v_ref_286_, v_msg_287_, v___y_288_, v___y_289_);
v_res_291_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_291_, 0, _res.v0);
}
lean_dec(v___y_289_);
lean_dec_ref(v___y_288_);
return v_res_291_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4___closed__1(void){
_start:
{
lean_object* v___x_293_; lean_object* v___x_294_; 
v___x_293_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4___closed__0));
v___x_294_ = l_Lean_stringToMessageData(v___x_293_);
return v___x_294_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4(lean_object* v_cls_295_, uint8_t v_collapsed_296_, lean_object* v_tag_297_, lean_object* v_opts_298_, uint8_t v_clsEnabled_299_, lean_object* v_oldTraces_300_, lean_object* v_msg_301_, lean_object* v_resStartStop_302_, lean_object* v___y_303_, lean_object* v___y_304_){
_start:
{
lean_object* v_fst_306_; lean_object* v_snd_307_; lean_object* v___y_309_; lean_object* v___y_310_; lean_object* v_data_311_; lean_object* v_fst_316_; lean_object* v_snd_317_; lean_object* v___x_318_; uint8_t v___x_319_; lean_object* v___y_321_; lean_object* v_a_322_; uint8_t v___y_337_; double v___y_370_; 
v_fst_306_ = lean_ctor_get(v_resStartStop_302_, 0);
lean_inc(v_fst_306_);
v_snd_307_ = lean_ctor_get(v_resStartStop_302_, 1);
lean_inc(v_snd_307_);
lean_dec_ref(v_resStartStop_302_);
v_fst_316_ = lean_ctor_get(v_snd_307_, 0);
lean_inc(v_fst_316_);
v_snd_317_ = lean_ctor_get(v_snd_307_, 1);
lean_inc(v_snd_317_);
lean_dec(v_snd_307_);
v___x_318_ = l_Lean_trace_profiler;
v___x_319_ = l_Lean_Option_get___at___00Lean_Compiler_compile_spec__3(v_opts_298_, v___x_318_);
if (v___x_319_ == 0)
{
v___y_337_ = v___x_319_;
goto v___jp_336_;
}
else
{
lean_object* v___x_375_; uint8_t v___x_376_; 
v___x_375_ = l_Lean_trace_profiler_useHeartbeats;
v___x_376_ = l_Lean_Option_get___at___00Lean_Compiler_compile_spec__3(v_opts_298_, v___x_375_);
if (v___x_376_ == 0)
{
lean_object* v___x_377_; lean_object* v___x_378_; double v___x_379_; double v___x_380_; double v___x_381_; 
v___x_377_ = l_Lean_trace_profiler_threshold;
v___x_378_ = l_Lean_Option_get___at___00Lean_Compiler_compile_spec__1(v_opts_298_, v___x_377_);
v___x_379_ = lean_float_of_nat(v___x_378_);
lean_dec(v___x_378_);
v___x_380_ = lean_float_of_bits(4652007308841189376ULL);
v___x_381_ = lean_float_div(v___x_379_, v___x_380_);
v___y_370_ = v___x_381_;
goto v___jp_369_;
}
else
{
lean_object* v___x_382_; lean_object* v___x_383_; double v___x_384_; 
v___x_382_ = l_Lean_trace_profiler_threshold;
v___x_383_ = l_Lean_Option_get___at___00Lean_Compiler_compile_spec__1(v_opts_298_, v___x_382_);
v___x_384_ = lean_float_of_nat(v___x_383_);
lean_dec(v___x_383_);
v___y_370_ = v___x_384_;
goto v___jp_369_;
}
}
v___jp_308_:
{
lean_object* v___y_312_; uint8_t v___y_313_; 
lean_inc(v___y_310_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4(v_oldTraces_300_, v_data_311_, v___y_310_, v___y_309_, v___y_303_, v___y_304_);
v___y_312_ = _res.v0;
v___y_313_ = _res.v1;
}
if (v___y_313_ == 0)
{
lean_object* v___y_314_; uint8_t v___y_315_; 
lean_dec(v___y_312_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__5___redArg(v_fst_306_);
v___y_314_ = _res.v0;
v___y_315_ = _res.v1;
}
lean_dec(v_fst_306_);
struct lean_results_1 _res = {v___y_314_, v___y_315_};
return _res;
}
else
{
lean_dec(v_fst_306_);
struct lean_results_1 _res = {v___y_312_, v___y_313_};
return _res;
}
}
v___jp_320_:
{
uint8_t v_result_323_; lean_object* v___x_324_; lean_object* v___x_325_; double v___x_326_; lean_object* v_data_327_; 
v_result_323_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__6(v_fst_306_);
v___x_324_ = lean_box(v_result_323_);
v___x_325_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_325_, 0, v___x_324_);
v___x_326_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_297_);
lean_inc_ref(v___x_325_);
lean_inc(v_cls_295_);
v_data_327_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_327_, 0, v_cls_295_);
lean_ctor_set(v_data_327_, 1, v___x_325_);
lean_ctor_set(v_data_327_, 2, v_tag_297_);
lean_ctor_set_float(v_data_327_, sizeof(void*)*3, v___x_326_);
lean_ctor_set_float(v_data_327_, sizeof(void*)*3 + 8, v___x_326_);
lean_ctor_set_uint8(v_data_327_, sizeof(void*)*3 + 16, v_collapsed_296_);
if (v___x_319_ == 0)
{
lean_dec_ref_known(v___x_325_, 1);
lean_dec(v_snd_317_);
lean_dec(v_fst_316_);
lean_dec_ref(v_tag_297_);
lean_dec(v_cls_295_);
v___y_309_ = v_a_322_;
v___y_310_ = v___y_321_;
v_data_311_ = v_data_327_;
goto v___jp_308_;
}
else
{
lean_object* v_data_328_; double v___x_329_; double v___x_330_; 
lean_dec_ref_known(v_data_327_, 3);
v_data_328_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_328_, 0, v_cls_295_);
lean_ctor_set(v_data_328_, 1, v___x_325_);
lean_ctor_set(v_data_328_, 2, v_tag_297_);
v___x_329_ = lean_unbox_float(v_fst_316_);
lean_dec(v_fst_316_);
lean_ctor_set_float(v_data_328_, sizeof(void*)*3, v___x_329_);
v___x_330_ = lean_unbox_float(v_snd_317_);
lean_dec(v_snd_317_);
lean_ctor_set_float(v_data_328_, sizeof(void*)*3 + 8, v___x_330_);
lean_ctor_set_uint8(v_data_328_, sizeof(void*)*3 + 16, v_collapsed_296_);
v___y_309_ = v_a_322_;
v___y_310_ = v___y_321_;
v_data_311_ = v_data_328_;
goto v___jp_308_;
}
}
v___jp_331_:
{
lean_object* v_ref_332_; lean_object* v___x_333_; 
v_ref_332_ = lean_ctor_get(v___y_303_, 2);
lean_inc(v___y_304_);
lean_inc_ref(v___y_303_);
lean_inc(v_fst_306_);
v___x_333_ = lean_apply_4(v_msg_301_, v_fst_306_, v___y_303_, v___y_304_, lean_box(0));
if (lean_ptr_tag(v___x_333_) == 0)
{
lean_object* v_a_334_; 
v_a_334_ = lean_ctor_get(v___x_333_, 0);
lean_inc(v_a_334_);
lean_dec_ref_known(v___x_333_, 1);
v___y_321_ = v_ref_332_;
v_a_322_ = v_a_334_;
goto v___jp_320_;
}
else
{
lean_object* v___x_335_; 
lean_dec_ref_known(v___x_333_, 1);
v___x_335_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4___closed__1);
v___y_321_ = v_ref_332_;
v_a_322_ = v___x_335_;
goto v___jp_320_;
}
}
v___jp_336_:
{
if (v_clsEnabled_299_ == 0)
{
if (v___y_337_ == 0)
{
lean_object* v___x_338_; lean_object* v_traceState_339_; lean_object* v_env_340_; lean_object* v_nextMacroScope_341_; lean_object* v_ngen_342_; lean_object* v_auxDeclNGen_343_; lean_object* v_cache_344_; lean_object* v_recordedDeps_345_; lean_object* v_messages_346_; lean_object* v_infoState_347_; lean_object* v_snapshotTasks_348_; lean_object* v___x_350_; uint8_t v_isShared_351_; uint8_t v_isSharedCheck_368_; 
lean_dec(v_snd_317_);
lean_dec(v_fst_316_);
lean_dec_ref(v_msg_301_);
lean_dec_ref(v_tag_297_);
lean_dec(v_cls_295_);
v___x_338_ = lean_st_ref_take(v___y_304_);
v_traceState_339_ = lean_ctor_get(v___x_338_, 4);
v_env_340_ = lean_ctor_get(v___x_338_, 0);
v_nextMacroScope_341_ = lean_ctor_get(v___x_338_, 1);
v_ngen_342_ = lean_ctor_get(v___x_338_, 2);
v_auxDeclNGen_343_ = lean_ctor_get(v___x_338_, 3);
v_cache_344_ = lean_ctor_get(v___x_338_, 5);
v_recordedDeps_345_ = lean_ctor_get(v___x_338_, 6);
v_messages_346_ = lean_ctor_get(v___x_338_, 7);
v_infoState_347_ = lean_ctor_get(v___x_338_, 8);
v_snapshotTasks_348_ = lean_ctor_get(v___x_338_, 9);
v_isSharedCheck_368_ = !lean_is_exclusive(v___x_338_);
if (v_isSharedCheck_368_ == 0)
{
v___x_350_ = v___x_338_;
v_isShared_351_ = v_isSharedCheck_368_;
goto v_resetjp_349_;
}
else
{
lean_inc(v_snapshotTasks_348_);
lean_inc(v_infoState_347_);
lean_inc(v_messages_346_);
lean_inc(v_recordedDeps_345_);
lean_inc(v_cache_344_);
lean_inc(v_traceState_339_);
lean_inc(v_auxDeclNGen_343_);
lean_inc(v_ngen_342_);
lean_inc(v_nextMacroScope_341_);
lean_inc(v_env_340_);
lean_dec(v___x_338_);
v___x_350_ = lean_box(0);
v_isShared_351_ = v_isSharedCheck_368_;
goto v_resetjp_349_;
}
v_resetjp_349_:
{
uint64_t v_tid_352_; lean_object* v_traces_353_; lean_object* v___x_355_; uint8_t v_isShared_356_; uint8_t v_isSharedCheck_367_; 
v_tid_352_ = lean_ctor_get_uint64(v_traceState_339_, sizeof(void*)*1);
v_traces_353_ = lean_ctor_get(v_traceState_339_, 0);
v_isSharedCheck_367_ = !lean_is_exclusive(v_traceState_339_);
if (v_isSharedCheck_367_ == 0)
{
v___x_355_ = v_traceState_339_;
v_isShared_356_ = v_isSharedCheck_367_;
goto v_resetjp_354_;
}
else
{
lean_inc(v_traces_353_);
lean_dec(v_traceState_339_);
v___x_355_ = lean_box(0);
v_isShared_356_ = v_isSharedCheck_367_;
goto v_resetjp_354_;
}
v_resetjp_354_:
{
lean_object* v___x_357_; lean_object* v___x_359_; 
v___x_357_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_300_, v_traces_353_);
lean_dec_ref(v_traces_353_);
if (v_isShared_356_ == 0)
{
lean_ctor_set(v___x_355_, 0, v___x_357_);
v___x_359_ = v___x_355_;
goto v_reusejp_358_;
}
else
{
lean_object* v_reuseFailAlloc_366_; 
v_reuseFailAlloc_366_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_366_, 0, v___x_357_);
lean_ctor_set_uint64(v_reuseFailAlloc_366_, sizeof(void*)*1, v_tid_352_);
v___x_359_ = v_reuseFailAlloc_366_;
goto v_reusejp_358_;
}
v_reusejp_358_:
{
lean_object* v___x_361_; 
if (v_isShared_351_ == 0)
{
lean_ctor_set(v___x_350_, 4, v___x_359_);
v___x_361_ = v___x_350_;
goto v_reusejp_360_;
}
else
{
lean_object* v_reuseFailAlloc_365_; 
v_reuseFailAlloc_365_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_365_, 0, v_env_340_);
lean_ctor_set(v_reuseFailAlloc_365_, 1, v_nextMacroScope_341_);
lean_ctor_set(v_reuseFailAlloc_365_, 2, v_ngen_342_);
lean_ctor_set(v_reuseFailAlloc_365_, 3, v_auxDeclNGen_343_);
lean_ctor_set(v_reuseFailAlloc_365_, 4, v___x_359_);
lean_ctor_set(v_reuseFailAlloc_365_, 5, v_cache_344_);
lean_ctor_set(v_reuseFailAlloc_365_, 6, v_recordedDeps_345_);
lean_ctor_set(v_reuseFailAlloc_365_, 7, v_messages_346_);
lean_ctor_set(v_reuseFailAlloc_365_, 8, v_infoState_347_);
lean_ctor_set(v_reuseFailAlloc_365_, 9, v_snapshotTasks_348_);
v___x_361_ = v_reuseFailAlloc_365_;
goto v_reusejp_360_;
}
v_reusejp_360_:
{
lean_object* v___x_362_; lean_object* v___y_363_; uint8_t v___y_364_; 
v___x_362_ = lean_st_ref_put(v___y_304_, v___x_361_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__5___redArg(v_fst_306_);
v___y_363_ = _res.v0;
v___y_364_ = _res.v1;
}
lean_dec(v_fst_306_);
struct lean_results_1 _res = {v___y_363_, v___y_364_};
return _res;
}
}
}
}
}
else
{
goto v___jp_331_;
}
}
else
{
goto v___jp_331_;
}
}
v___jp_369_:
{
double v___x_371_; double v___x_372_; double v___x_373_; uint8_t v___x_374_; 
v___x_371_ = lean_unbox_float(v_snd_317_);
v___x_372_ = lean_unbox_float(v_fst_316_);
v___x_373_ = lean_float_sub(v___x_371_, v___x_372_);
v___x_374_ = lean_float_decLt(v___y_370_, v___x_373_);
v___y_337_ = v___x_374_;
goto v___jp_336_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4___boxed(lean_object* v_cls_385_, lean_object* v_collapsed_386_, lean_object* v_tag_387_, lean_object* v_opts_388_, lean_object* v_clsEnabled_389_, lean_object* v_oldTraces_390_, lean_object* v_msg_391_, lean_object* v_resStartStop_392_, lean_object* v___y_393_, lean_object* v___y_394_, lean_object* v___y_395_){
_start:
{
uint8_t v_collapsed_boxed_396_; uint8_t v_clsEnabled_boxed_397_; lean_object* v_res_398_; 
v_collapsed_boxed_396_ = lean_unbox(v_collapsed_386_);
v_clsEnabled_boxed_397_ = lean_unbox(v_clsEnabled_389_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4(v_cls_385_, v_collapsed_boxed_396_, v_tag_387_, v_opts_388_, v_clsEnabled_boxed_397_, v_oldTraces_390_, v_msg_391_, v_resStartStop_392_, v___y_393_, v___y_394_);
v_res_398_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_398_, 0, _res.v0);
}
lean_dec(v___y_394_);
lean_dec_ref(v___y_393_);
lean_dec_ref(v_opts_388_);
return v_res_398_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_compile_spec__5_spec__8(lean_object* v_o_402_, lean_object* v_k_403_, uint8_t v_v_404_){
_start:
{
lean_object* v_map_405_; uint8_t v_hasTrace_406_; lean_object* v___x_408_; uint8_t v_isShared_409_; uint8_t v_isSharedCheck_420_; 
v_map_405_ = lean_ctor_get(v_o_402_, 0);
v_hasTrace_406_ = lean_ctor_get_uint8(v_o_402_, sizeof(void*)*1);
v_isSharedCheck_420_ = !lean_is_exclusive(v_o_402_);
if (v_isSharedCheck_420_ == 0)
{
v___x_408_ = v_o_402_;
v_isShared_409_ = v_isSharedCheck_420_;
goto v_resetjp_407_;
}
else
{
lean_inc(v_map_405_);
lean_dec(v_o_402_);
v___x_408_ = lean_box(0);
v_isShared_409_ = v_isSharedCheck_420_;
goto v_resetjp_407_;
}
v_resetjp_407_:
{
lean_object* v___x_410_; lean_object* v___x_411_; 
v___x_410_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_410_, 0, v_v_404_);
lean_inc(v_k_403_);
v___x_411_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_403_, v___x_410_, v_map_405_);
if (v_hasTrace_406_ == 0)
{
lean_object* v___x_412_; uint8_t v___x_413_; lean_object* v___x_415_; 
v___x_412_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_compile_spec__5_spec__8___closed__1));
v___x_413_ = l_Lean_Name_isPrefixOf(v___x_412_, v_k_403_);
lean_dec(v_k_403_);
if (v_isShared_409_ == 0)
{
lean_ctor_set(v___x_408_, 0, v___x_411_);
v___x_415_ = v___x_408_;
goto v_reusejp_414_;
}
else
{
lean_object* v_reuseFailAlloc_416_; 
v_reuseFailAlloc_416_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_416_, 0, v___x_411_);
v___x_415_ = v_reuseFailAlloc_416_;
goto v_reusejp_414_;
}
v_reusejp_414_:
{
lean_ctor_set_uint8(v___x_415_, sizeof(void*)*1, v___x_413_);
return v___x_415_;
}
}
else
{
lean_object* v___x_418_; 
lean_dec(v_k_403_);
if (v_isShared_409_ == 0)
{
lean_ctor_set(v___x_408_, 0, v___x_411_);
v___x_418_ = v___x_408_;
goto v_reusejp_417_;
}
else
{
lean_object* v_reuseFailAlloc_419_; 
v_reuseFailAlloc_419_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_419_, 0, v___x_411_);
lean_ctor_set_uint8(v_reuseFailAlloc_419_, sizeof(void*)*1, v_hasTrace_406_);
v___x_418_ = v_reuseFailAlloc_419_;
goto v_reusejp_417_;
}
v_reusejp_417_:
{
return v___x_418_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_compile_spec__5_spec__8___boxed(lean_object* v_o_421_, lean_object* v_k_422_, lean_object* v_v_423_){
_start:
{
uint8_t v_v_boxed_424_; lean_object* v_res_425_; 
v_v_boxed_424_ = lean_unbox(v_v_423_);
v_res_425_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_compile_spec__5_spec__8(v_o_421_, v_k_422_, v_v_boxed_424_);
return v_res_425_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Compiler_compile_spec__5(lean_object* v_opts_426_, lean_object* v_opt_427_, uint8_t v_val_428_){
_start:
{
lean_object* v_name_429_; lean_object* v___x_430_; 
v_name_429_ = lean_ctor_get(v_opt_427_, 0);
lean_inc(v_name_429_);
lean_dec_ref(v_opt_427_);
v___x_430_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_compile_spec__5_spec__8(v_opts_426_, v_name_429_, v_val_428_);
return v___x_430_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Compiler_compile_spec__5___boxed(lean_object* v_opts_431_, lean_object* v_opt_432_, lean_object* v_val_433_){
_start:
{
uint8_t v_val_boxed_434_; lean_object* v_res_435_; 
v_val_boxed_434_ = lean_unbox(v_val_433_);
v_res_435_ = l_Lean_Option_set___at___00Lean_Compiler_compile_spec__5(v_opts_431_, v_opt_432_, v_val_boxed_434_);
return v_res_435_;
}
}
static lean_object* _init_l_Lean_Compiler_compile___lam__1___closed__0(void){
_start:
{
lean_object* v___x_436_; lean_object* v___x_437_; 
v___x_436_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__0, &l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__4_spec__7___closed__0);
v___x_437_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_437_, 0, v___x_436_);
return v___x_437_;
}
}
static lean_object* _init_l_Lean_Compiler_compile___lam__1___closed__1(void){
_start:
{
lean_object* v___x_438_; lean_object* v___x_439_; 
v___x_438_ = lean_obj_once(&l_Lean_Compiler_compile___lam__1___closed__0, &l_Lean_Compiler_compile___lam__1___closed__0_once, _init_l_Lean_Compiler_compile___lam__1___closed__0);
v___x_439_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_439_, 0, v___x_438_);
lean_ctor_set(v___x_439_, 1, v___x_438_);
return v___x_439_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_compile___lam__1(lean_object* v___x_440_, uint8_t v___x_441_, lean_object* v___x_442_, lean_object* v___f_443_, lean_object* v_declNames_444_, lean_object* v___x_445_, lean_object* v___y_446_, lean_object* v___y_447_){
_start:
{
uint8_t v___y_450_; lean_object* v___y_451_; lean_object* v___y_452_; lean_object* v___y_453_; lean_object* v___y_454_; lean_object* v___y_455_; lean_object* v_a_456_; uint8_t v___y_467_; lean_object* v___y_468_; lean_object* v___y_469_; lean_object* v___y_470_; lean_object* v___y_471_; lean_object* v___y_472_; lean_object* v_a_473_; uint8_t v___y_487_; lean_object* v___y_488_; lean_object* v___y_489_; lean_object* v___y_490_; uint16_t v___y_506_; lean_object* v___y_507_; lean_object* v_fileName_508_; lean_object* v_fileMap_509_; lean_object* v_currNamespace_510_; lean_object* v_openDecls_511_; lean_object* v_initHeartbeats_512_; lean_object* v_maxHeartbeats_513_; lean_object* v_quotContext_514_; lean_object* v_currMacroScope_515_; lean_object* v_cancelTk_x3f_516_; lean_object* v_inheritedTraceOptions_517_; lean_object* v_currRecDepth_518_; lean_object* v_ref_519_; uint8_t v_suppressElabErrors_520_; uint8_t v_checkDeprecated_521_; uint8_t v_isRecordingDeps_522_; lean_object* v___y_523_; lean_object* v_toCold_538_; lean_object* v_currRecDepth_539_; lean_object* v_ref_540_; uint8_t v_suppressElabErrors_541_; uint8_t v_checkDeprecated_542_; uint8_t v_isRecordingDeps_543_; lean_object* v_fileName_544_; lean_object* v_fileMap_545_; lean_object* v_options_546_; lean_object* v_currNamespace_547_; lean_object* v_openDecls_548_; lean_object* v_initHeartbeats_549_; lean_object* v_maxHeartbeats_550_; lean_object* v_quotContext_551_; lean_object* v_currMacroScope_552_; lean_object* v_cancelTk_x3f_553_; lean_object* v_inheritedTraceOptions_554_; uint16_t v___y_556_; lean_object* v___y_557_; uint8_t v___y_558_; lean_object* v___y_581_; 
v_toCold_538_ = lean_ctor_get(v___y_446_, 0);
lean_inc_ref(v_toCold_538_);
v_currRecDepth_539_ = lean_ctor_get(v___y_446_, 1);
lean_inc(v_currRecDepth_539_);
v_ref_540_ = lean_ctor_get(v___y_446_, 2);
lean_inc(v_ref_540_);
v_suppressElabErrors_541_ = lean_ctor_get_uint8(v___y_446_, sizeof(void*)*3 + 2);
v_checkDeprecated_542_ = lean_ctor_get_uint8(v___y_446_, sizeof(void*)*3 + 3);
v_isRecordingDeps_543_ = lean_ctor_get_uint8(v___y_446_, sizeof(void*)*3 + 4);
lean_dec_ref(v___y_446_);
v_fileName_544_ = lean_ctor_get(v_toCold_538_, 0);
lean_inc_ref(v_fileName_544_);
v_fileMap_545_ = lean_ctor_get(v_toCold_538_, 1);
lean_inc_ref(v_fileMap_545_);
v_options_546_ = lean_ctor_get(v_toCold_538_, 2);
lean_inc_ref(v_options_546_);
v_currNamespace_547_ = lean_ctor_get(v_toCold_538_, 4);
lean_inc(v_currNamespace_547_);
v_openDecls_548_ = lean_ctor_get(v_toCold_538_, 5);
lean_inc(v_openDecls_548_);
v_initHeartbeats_549_ = lean_ctor_get(v_toCold_538_, 6);
lean_inc(v_initHeartbeats_549_);
v_maxHeartbeats_550_ = lean_ctor_get(v_toCold_538_, 7);
lean_inc(v_maxHeartbeats_550_);
v_quotContext_551_ = lean_ctor_get(v_toCold_538_, 8);
lean_inc(v_quotContext_551_);
v_currMacroScope_552_ = lean_ctor_get(v_toCold_538_, 9);
lean_inc(v_currMacroScope_552_);
v_cancelTk_x3f_553_ = lean_ctor_get(v_toCold_538_, 10);
lean_inc(v_cancelTk_x3f_553_);
v_inheritedTraceOptions_554_ = lean_ctor_get(v_toCold_538_, 11);
lean_inc_ref(v_inheritedTraceOptions_554_);
lean_dec_ref(v_toCold_538_);
if (v_isRecordingDeps_543_ == 0)
{
lean_object* v___x_591_; lean_object* v___x_592_; 
v___x_591_ = l_Lean_Compiler_compiler_postponeCompile;
v___x_592_ = l_Lean_Option_set___at___00Lean_Compiler_compile_spec__5(v_options_546_, v___x_591_, v_isRecordingDeps_543_);
v___y_581_ = v___x_592_;
goto v___jp_580_;
}
else
{
lean_object* v___x_593_; 
v___x_593_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_546_);
v___y_581_ = v___x_593_;
goto v___jp_580_;
}
v___jp_449_:
{
lean_object* v___x_457_; double v___x_458_; double v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___y_464_; uint8_t v___y_465_; 
v___x_457_ = lean_io_get_num_heartbeats();
v___x_458_ = lean_float_of_nat(v___y_453_);
lean_dec(v___y_453_);
v___x_459_ = lean_float_of_nat(v___x_457_);
lean_dec(v___x_457_);
v___x_460_ = lean_box_float(v___x_458_);
v___x_461_ = lean_box_float(v___x_459_);
v___x_462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_462_, 0, v___x_460_);
lean_ctor_set(v___x_462_, 1, v___x_461_);
v___x_463_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_463_, 0, v_a_456_);
lean_ctor_set(v___x_463_, 1, v___x_462_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4(v___x_440_, v___x_441_, v___x_442_, v___y_454_, v___y_450_, v___y_451_, v___f_443_, v___x_463_, v___y_455_, v___y_452_);
v___y_464_ = _res.v0;
v___y_465_ = _res.v1;
}
lean_dec_ref(v___y_455_);
lean_dec_ref(v___y_454_);
struct lean_results_1 _res = {v___y_464_, v___y_465_};
return _res;
}
v___jp_466_:
{
lean_object* v___x_474_; double v___x_475_; double v___x_476_; double v___x_477_; double v___x_478_; double v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___y_484_; uint8_t v___y_485_; 
v___x_474_ = lean_io_mono_nanos_now();
v___x_475_ = lean_float_of_nat(v___y_471_);
lean_dec(v___y_471_);
v___x_476_ = lean_float_of_bits(4741671816366391296ULL);
v___x_477_ = lean_float_div(v___x_475_, v___x_476_);
v___x_478_ = lean_float_of_nat(v___x_474_);
lean_dec(v___x_474_);
v___x_479_ = lean_float_div(v___x_478_, v___x_476_);
v___x_480_ = lean_box_float(v___x_477_);
v___x_481_ = lean_box_float(v___x_479_);
v___x_482_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_482_, 0, v___x_480_);
lean_ctor_set(v___x_482_, 1, v___x_481_);
v___x_483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_483_, 0, v_a_473_);
lean_ctor_set(v___x_483_, 1, v___x_482_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4(v___x_440_, v___x_441_, v___x_442_, v___y_470_, v___y_467_, v___y_468_, v___f_443_, v___x_483_, v___y_472_, v___y_469_);
v___y_484_ = _res.v0;
v___y_485_ = _res.v1;
}
lean_dec_ref(v___y_472_);
lean_dec_ref(v___y_470_);
struct lean_results_1 _res = {v___y_484_, v___y_485_};
return _res;
}
v___jp_486_:
{
lean_object* v___y_491_; uint8_t v___y_492_; lean_object* v___x_493_; uint8_t v___x_494_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Compiler_compile_spec__2___redArg(v___y_488_);
v___y_491_ = _res.v0;
v___y_492_ = _res.v1;
}
v___x_493_ = l_Lean_trace_profiler_useHeartbeats;
v___x_494_ = l_Lean_Option_get___at___00Lean_Compiler_compile_spec__3(v___y_489_, v___x_493_);
if (v___x_494_ == 0)
{
lean_object* v___x_495_; lean_object* v___y_496_; uint8_t v___y_497_; 
v___x_495_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_main(v_declNames_444_, v___x_445_, v___y_490_, v___y_488_);
v___y_496_ = _res.v0;
v___y_497_ = _res.v1;
}
if (v___y_497_ == 0)
{
lean_object* v___x_498_; 
v___x_498_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_498_, 0, v___y_496_);
v___y_467_ = v___y_487_;
v___y_468_ = v___y_491_;
v___y_469_ = v___y_488_;
v___y_470_ = v___y_489_;
v___y_471_ = v___x_495_;
v___y_472_ = v___y_490_;
v_a_473_ = v___x_498_;
goto v___jp_466_;
}
else
{
lean_object* v___x_499_; 
v___x_499_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_499_, 0, v___y_496_);
v___y_467_ = v___y_487_;
v___y_468_ = v___y_491_;
v___y_469_ = v___y_488_;
v___y_470_ = v___y_489_;
v___y_471_ = v___x_495_;
v___y_472_ = v___y_490_;
v_a_473_ = v___x_499_;
goto v___jp_466_;
}
}
else
{
lean_object* v___x_500_; lean_object* v___y_501_; uint8_t v___y_502_; 
v___x_500_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_main(v_declNames_444_, v___x_445_, v___y_490_, v___y_488_);
v___y_501_ = _res.v0;
v___y_502_ = _res.v1;
}
if (v___y_502_ == 0)
{
lean_object* v___x_503_; 
v___x_503_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_503_, 0, v___y_501_);
v___y_450_ = v___y_487_;
v___y_451_ = v___y_491_;
v___y_452_ = v___y_488_;
v___y_453_ = v___x_500_;
v___y_454_ = v___y_489_;
v___y_455_ = v___y_490_;
v_a_456_ = v___x_503_;
goto v___jp_449_;
}
else
{
lean_object* v___x_504_; 
v___x_504_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_504_, 0, v___y_501_);
v___y_450_ = v___y_487_;
v___y_451_ = v___y_491_;
v___y_452_ = v___y_488_;
v___y_453_ = v___x_500_;
v___y_454_ = v___y_489_;
v___y_455_ = v___y_490_;
v_a_456_ = v___x_504_;
goto v___jp_449_;
}
}
}
v___jp_505_:
{
uint8_t v_hasTrace_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; 
v_hasTrace_524_ = lean_ctor_get_uint8(v___y_507_, sizeof(void*)*1);
v___x_525_ = l_Lean_maxRecDepth;
v___x_526_ = l_Lean_Option_get___at___00Lean_Compiler_compile_spec__1(v___y_507_, v___x_525_);
lean_inc_ref(v_inheritedTraceOptions_517_);
lean_inc_ref(v___y_507_);
v___x_527_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_527_, 0, v_fileName_508_);
lean_ctor_set(v___x_527_, 1, v_fileMap_509_);
lean_ctor_set(v___x_527_, 2, v___y_507_);
lean_ctor_set(v___x_527_, 3, v___x_526_);
lean_ctor_set(v___x_527_, 4, v_currNamespace_510_);
lean_ctor_set(v___x_527_, 5, v_openDecls_511_);
lean_ctor_set(v___x_527_, 6, v_initHeartbeats_512_);
lean_ctor_set(v___x_527_, 7, v_maxHeartbeats_513_);
lean_ctor_set(v___x_527_, 8, v_quotContext_514_);
lean_ctor_set(v___x_527_, 9, v_currMacroScope_515_);
lean_ctor_set(v___x_527_, 10, v_cancelTk_x3f_516_);
lean_ctor_set(v___x_527_, 11, v_inheritedTraceOptions_517_);
v___x_528_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_528_, 0, v___x_527_);
lean_ctor_set(v___x_528_, 1, v_currRecDepth_518_);
lean_ctor_set(v___x_528_, 2, v_ref_519_);
lean_ctor_set_uint16(v___x_528_, sizeof(void*)*3, v___y_506_);
lean_ctor_set_uint8(v___x_528_, sizeof(void*)*3 + 2, v_suppressElabErrors_520_);
lean_ctor_set_uint8(v___x_528_, sizeof(void*)*3 + 3, v_checkDeprecated_521_);
lean_ctor_set_uint8(v___x_528_, sizeof(void*)*3 + 4, v_isRecordingDeps_522_);
if (v_hasTrace_524_ == 0)
{
lean_object* v___y_529_; uint8_t v___y_530_; 
lean_dec_ref(v_inheritedTraceOptions_517_);
lean_dec_ref(v___y_507_);
lean_dec_ref(v___f_443_);
lean_dec_ref(v___x_442_);
lean_dec(v___x_440_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_main(v_declNames_444_, v___x_445_, v___x_528_, v___y_523_);
v___y_529_ = _res.v0;
v___y_530_ = _res.v1;
}
lean_dec_ref_known(v___x_528_, 3);
struct lean_results_1 _res = {v___y_529_, v___y_530_};
return _res;
}
else
{
lean_object* v___x_531_; lean_object* v___x_532_; uint8_t v___x_533_; 
v___x_531_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_compile_spec__5_spec__8___closed__1));
lean_inc(v___x_440_);
v___x_532_ = l_Lean_Name_append(v___x_531_, v___x_440_);
v___x_533_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_517_, v___y_507_, v___x_532_);
lean_dec(v___x_532_);
lean_dec_ref(v_inheritedTraceOptions_517_);
if (v___x_533_ == 0)
{
lean_object* v___x_534_; uint8_t v___x_535_; 
v___x_534_ = l_Lean_trace_profiler;
v___x_535_ = l_Lean_Option_get___at___00Lean_Compiler_compile_spec__3(v___y_507_, v___x_534_);
if (v___x_535_ == 0)
{
lean_object* v___y_536_; uint8_t v___y_537_; 
lean_dec_ref(v___y_507_);
lean_dec_ref(v___f_443_);
lean_dec_ref(v___x_442_);
lean_dec(v___x_440_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_main(v_declNames_444_, v___x_445_, v___x_528_, v___y_523_);
v___y_536_ = _res.v0;
v___y_537_ = _res.v1;
}
lean_dec_ref_known(v___x_528_, 3);
struct lean_results_1 _res = {v___y_536_, v___y_537_};
return _res;
}
else
{
v___y_487_ = v___x_533_;
v___y_488_ = v___y_523_;
v___y_489_ = v___y_507_;
v___y_490_ = v___x_528_;
goto v___jp_486_;
}
}
else
{
v___y_487_ = v___x_533_;
v___y_488_ = v___y_523_;
v___y_489_ = v___y_507_;
v___y_490_ = v___x_528_;
goto v___jp_486_;
}
}
}
v___jp_555_:
{
lean_object* v___x_559_; lean_object* v_env_560_; lean_object* v_nextMacroScope_561_; lean_object* v_ngen_562_; lean_object* v_auxDeclNGen_563_; lean_object* v_traceState_564_; lean_object* v_recordedDeps_565_; lean_object* v_messages_566_; lean_object* v_infoState_567_; lean_object* v_snapshotTasks_568_; lean_object* v___x_570_; uint8_t v_isShared_571_; uint8_t v_isSharedCheck_578_; 
v___x_559_ = lean_st_ref_take(v___y_447_);
v_env_560_ = lean_ctor_get(v___x_559_, 0);
v_nextMacroScope_561_ = lean_ctor_get(v___x_559_, 1);
v_ngen_562_ = lean_ctor_get(v___x_559_, 2);
v_auxDeclNGen_563_ = lean_ctor_get(v___x_559_, 3);
v_traceState_564_ = lean_ctor_get(v___x_559_, 4);
v_recordedDeps_565_ = lean_ctor_get(v___x_559_, 6);
v_messages_566_ = lean_ctor_get(v___x_559_, 7);
v_infoState_567_ = lean_ctor_get(v___x_559_, 8);
v_snapshotTasks_568_ = lean_ctor_get(v___x_559_, 9);
v_isSharedCheck_578_ = !lean_is_exclusive(v___x_559_);
if (v_isSharedCheck_578_ == 0)
{
lean_object* v_unused_579_; 
v_unused_579_ = lean_ctor_get(v___x_559_, 5);
lean_dec(v_unused_579_);
v___x_570_ = v___x_559_;
v_isShared_571_ = v_isSharedCheck_578_;
goto v_resetjp_569_;
}
else
{
lean_inc(v_snapshotTasks_568_);
lean_inc(v_infoState_567_);
lean_inc(v_messages_566_);
lean_inc(v_recordedDeps_565_);
lean_inc(v_traceState_564_);
lean_inc(v_auxDeclNGen_563_);
lean_inc(v_ngen_562_);
lean_inc(v_nextMacroScope_561_);
lean_inc(v_env_560_);
lean_dec(v___x_559_);
v___x_570_ = lean_box(0);
v_isShared_571_ = v_isSharedCheck_578_;
goto v_resetjp_569_;
}
v_resetjp_569_:
{
lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_575_; 
v___x_572_ = l_Lean_Kernel_enableDiag(v_env_560_, v___y_558_);
v___x_573_ = lean_obj_once(&l_Lean_Compiler_compile___lam__1___closed__1, &l_Lean_Compiler_compile___lam__1___closed__1_once, _init_l_Lean_Compiler_compile___lam__1___closed__1);
if (v_isShared_571_ == 0)
{
lean_ctor_set(v___x_570_, 5, v___x_573_);
lean_ctor_set(v___x_570_, 0, v___x_572_);
v___x_575_ = v___x_570_;
goto v_reusejp_574_;
}
else
{
lean_object* v_reuseFailAlloc_577_; 
v_reuseFailAlloc_577_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_577_, 0, v___x_572_);
lean_ctor_set(v_reuseFailAlloc_577_, 1, v_nextMacroScope_561_);
lean_ctor_set(v_reuseFailAlloc_577_, 2, v_ngen_562_);
lean_ctor_set(v_reuseFailAlloc_577_, 3, v_auxDeclNGen_563_);
lean_ctor_set(v_reuseFailAlloc_577_, 4, v_traceState_564_);
lean_ctor_set(v_reuseFailAlloc_577_, 5, v___x_573_);
lean_ctor_set(v_reuseFailAlloc_577_, 6, v_recordedDeps_565_);
lean_ctor_set(v_reuseFailAlloc_577_, 7, v_messages_566_);
lean_ctor_set(v_reuseFailAlloc_577_, 8, v_infoState_567_);
lean_ctor_set(v_reuseFailAlloc_577_, 9, v_snapshotTasks_568_);
v___x_575_ = v_reuseFailAlloc_577_;
goto v_reusejp_574_;
}
v_reusejp_574_:
{
lean_object* v___x_576_; 
v___x_576_ = lean_st_ref_put(v___y_447_, v___x_575_);
v___y_506_ = v___y_556_;
v___y_507_ = v___y_557_;
v_fileName_508_ = v_fileName_544_;
v_fileMap_509_ = v_fileMap_545_;
v_currNamespace_510_ = v_currNamespace_547_;
v_openDecls_511_ = v_openDecls_548_;
v_initHeartbeats_512_ = v_initHeartbeats_549_;
v_maxHeartbeats_513_ = v_maxHeartbeats_550_;
v_quotContext_514_ = v_quotContext_551_;
v_currMacroScope_515_ = v_currMacroScope_552_;
v_cancelTk_x3f_516_ = v_cancelTk_x3f_553_;
v_inheritedTraceOptions_517_ = v_inheritedTraceOptions_554_;
v_currRecDepth_518_ = v_currRecDepth_539_;
v_ref_519_ = v_ref_540_;
v_suppressElabErrors_520_ = v_suppressElabErrors_541_;
v_checkDeprecated_521_ = v_checkDeprecated_542_;
v_isRecordingDeps_522_ = v_isRecordingDeps_543_;
v___y_523_ = v___y_447_;
goto v___jp_505_;
}
}
}
v___jp_580_:
{
uint16_t v___x_582_; lean_object* v___x_583_; lean_object* v_env_584_; uint8_t v___x_585_; uint16_t v___x_586_; uint16_t v___x_587_; uint16_t v___x_588_; uint8_t v___x_589_; 
v___x_582_ = l_Lean_OptionFlags_ofOptions(v___y_581_);
v___x_583_ = lean_st_ref_get(v___y_447_);
v_env_584_ = lean_ctor_get(v___x_583_, 0);
lean_inc_ref(v_env_584_);
lean_dec(v___x_583_);
v___x_585_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_584_);
lean_dec_ref(v_env_584_);
v___x_586_ = 512;
v___x_587_ = lean_uint16_land(v___x_582_, v___x_586_);
v___x_588_ = 0;
v___x_589_ = lean_uint16_dec_eq(v___x_587_, v___x_588_);
if (v___x_589_ == 0)
{
if (v___x_585_ == 0)
{
v___y_556_ = v___x_582_;
v___y_557_ = v___y_581_;
v___y_558_ = v___x_441_;
goto v___jp_555_;
}
else
{
v___y_506_ = v___x_582_;
v___y_507_ = v___y_581_;
v_fileName_508_ = v_fileName_544_;
v_fileMap_509_ = v_fileMap_545_;
v_currNamespace_510_ = v_currNamespace_547_;
v_openDecls_511_ = v_openDecls_548_;
v_initHeartbeats_512_ = v_initHeartbeats_549_;
v_maxHeartbeats_513_ = v_maxHeartbeats_550_;
v_quotContext_514_ = v_quotContext_551_;
v_currMacroScope_515_ = v_currMacroScope_552_;
v_cancelTk_x3f_516_ = v_cancelTk_x3f_553_;
v_inheritedTraceOptions_517_ = v_inheritedTraceOptions_554_;
v_currRecDepth_518_ = v_currRecDepth_539_;
v_ref_519_ = v_ref_540_;
v_suppressElabErrors_520_ = v_suppressElabErrors_541_;
v_checkDeprecated_521_ = v_checkDeprecated_542_;
v_isRecordingDeps_522_ = v_isRecordingDeps_543_;
v___y_523_ = v___y_447_;
goto v___jp_505_;
}
}
else
{
if (v___x_585_ == 0)
{
v___y_506_ = v___x_582_;
v___y_507_ = v___y_581_;
v_fileName_508_ = v_fileName_544_;
v_fileMap_509_ = v_fileMap_545_;
v_currNamespace_510_ = v_currNamespace_547_;
v_openDecls_511_ = v_openDecls_548_;
v_initHeartbeats_512_ = v_initHeartbeats_549_;
v_maxHeartbeats_513_ = v_maxHeartbeats_550_;
v_quotContext_514_ = v_quotContext_551_;
v_currMacroScope_515_ = v_currMacroScope_552_;
v_cancelTk_x3f_516_ = v_cancelTk_x3f_553_;
v_inheritedTraceOptions_517_ = v_inheritedTraceOptions_554_;
v_currRecDepth_518_ = v_currRecDepth_539_;
v_ref_519_ = v_ref_540_;
v_suppressElabErrors_520_ = v_suppressElabErrors_541_;
v_checkDeprecated_521_ = v_checkDeprecated_542_;
v_isRecordingDeps_522_ = v_isRecordingDeps_543_;
v___y_523_ = v___y_447_;
goto v___jp_505_;
}
else
{
uint8_t v___x_590_; 
v___x_590_ = 0;
v___y_556_ = v___x_582_;
v___y_557_ = v___y_581_;
v___y_558_ = v___x_590_;
goto v___jp_555_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_compile___lam__1___boxed(lean_object* v___x_594_, lean_object* v___x_595_, lean_object* v___x_596_, lean_object* v___f_597_, lean_object* v_declNames_598_, lean_object* v___x_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_){
_start:
{
uint8_t v___x_6337__boxed_603_; lean_object* v_res_604_; 
v___x_6337__boxed_603_ = lean_unbox(v___x_595_);
{
struct lean_results_1 _res = l_Lean_Compiler_compile___lam__1(v___x_594_, v___x_6337__boxed_603_, v___x_596_, v___f_597_, v_declNames_598_, v___x_599_, v___y_600_, v___y_601_);
v_res_604_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_604_, 0, _res.v0);
}
lean_dec(v___y_601_);
return v_res_604_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_compile(lean_object* v_declNames_610_, lean_object* v_a_611_, lean_object* v_a_612_){
_start:
{
lean_object* v___f_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; uint8_t v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___f_622_; lean_object* v___x_623_; lean_object* v___y_624_; uint8_t v___y_625_; 
lean_inc_ref(v_declNames_610_);
v___f_614_ = lean_alloc_closure((void*)(l_Lean_Compiler_compile___lam__0___boxed), 5, 1);
lean_closure_set(v___f_614_, 0, v_declNames_610_);
v___x_615_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_611_);
v___x_616_ = ((lean_object*)(l_Lean_Compiler_compile___closed__0));
v___x_617_ = ((lean_object*)(l_Lean_Compiler_compile___closed__2));
v___x_618_ = l_Lean_Options_empty;
v___x_619_ = 1;
v___x_620_ = ((lean_object*)(l_Lean_Compiler_compile___closed__3));
v___x_621_ = lean_box(v___x_619_);
v___f_622_ = lean_alloc_closure((void*)(l_Lean_Compiler_compile___lam__1___boxed), 9, 6);
lean_closure_set(v___f_622_, 0, v___x_617_);
lean_closure_set(v___f_622_, 1, v___x_621_);
lean_closure_set(v___f_622_, 2, v___x_620_);
lean_closure_set(v___f_622_, 3, v___f_614_);
lean_closure_set(v___f_622_, 4, v_declNames_610_);
lean_closure_set(v___f_622_, 5, v___x_618_);
v___x_623_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_profileitM___at___00Lean_Compiler_compile_spec__6___redArg(v___x_616_, v___x_615_, v___f_622_, v___x_623_, v_a_611_, v_a_612_);
v___y_624_ = _res.v0;
v___y_625_ = _res.v1;
}
lean_dec_ref(v___x_615_);
struct lean_results_1 _res = {v___y_624_, v___y_625_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_compile___boxed(lean_object* v_declNames_626_, lean_object* v_a_627_, lean_object* v_a_628_, lean_object* v_a_629_){
_start:
{
lean_object* v_res_630_; 
{
struct lean_results_1 _res = l_Lean_Compiler_compile(v_declNames_626_, v_a_627_, v_a_628_);
v_res_630_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_630_, 0, _res.v0);
}
lean_dec(v_a_628_);
lean_dec_ref(v_a_627_);
return v_res_630_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__5(lean_object* v_00_u03b1_631_, lean_object* v_x_632_, lean_object* v___y_633_, lean_object* v___y_634_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__5___redArg(v_x_632_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__5___boxed(lean_object* v_00_u03b1_638_, lean_object* v_x_639_, lean_object* v___y_640_, lean_object* v___y_641_, lean_object* v___y_642_){
_start:
{
lean_object* v_res_643_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Compiler_compile_spec__4_spec__5(v_00_u03b1_638_, v_x_639_, v___y_640_, v___y_641_);
v_res_643_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_643_, 0, _res.v0);
}
lean_dec(v___y_641_);
lean_dec_ref(v___y_640_);
lean_dec_ref(v_x_639_);
return v_res_643_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_704_; uint8_t v___x_705_; lean_object* v___x_706_; lean_object* v___y_707_; uint8_t v___y_708_; 
v___x_704_ = ((lean_object*)(l_Lean_Compiler_compile___closed__2));
v___x_705_ = 0;
v___x_706_ = ((lean_object*)(l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__22_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_));
{
struct lean_results_1 _res = l_Lean_registerTraceClass(v___x_704_, v___x_705_, v___x_706_);
v___y_707_ = _res.v0;
v___y_708_ = _res.v1;
}
if (v___y_708_ == 0)
{
lean_object* v___x_709_; 
lean_dec(v___y_707_);
v___x_709_ = ((lean_object*)(l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn___closed__24_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_709_, v___x_705_, v___x_706_);
}
else
{
struct lean_results_1 _res = {v___y_707_, v___y_708_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2____boxed(lean_object* v_a_712_){
_start:
{
lean_object* v_res_713_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2_();
v_res_713_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_713_, 0, _res.v0);
}
return v_res_713_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_Options(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_Main(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_Options(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Compiler_Main_0__Lean_Compiler_initFn_00___x40_Lean_Compiler_Main_509999922____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_Main(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF(uint8_t builtin);
lean_object* initialize_Lean_Compiler_Options(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_Main(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_Options(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_Main(builtin);
}
#ifdef __cplusplus
}
#endif
