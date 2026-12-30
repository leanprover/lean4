// Lean compiler output
// Module: Lean.ReservedNameAction
// Imports: public import Init.Control.Do public import Lean.CoreM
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
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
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
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_expr_dbg_to_string(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_ResolveName_resolveGlobalName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_ResolveName_backward_privateInPublic_warn;
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
extern lean_object* l_Lean_warningAsError;
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_mono_nanos_now();
lean_object* lean_io_get_num_heartbeats();
uint8_t l_Lean_Environment_containsOnBranch(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
uint8_t l_Lean_Environment_isImportedConst(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_formatStx(lean_object*, lean_object*, uint8_t);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_array_to_list(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
uint8_t l_Lean_initializing();
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
static const lean_array_object l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__0_00___x40_Lean_ReservedNameAction_2721971034____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__0_00___x40_Lean_ReservedNameAction_2721971034____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__0_00___x40_Lean_ReservedNameAction_2721971034____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_ReservedNameAction_0__Lean_initFn_00___x40_Lean_ReservedNameAction_2721971034____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_ReservedNameAction_0__Lean_initFn_00___x40_Lean_ReservedNameAction_2721971034____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ReservedNameAction_0__Lean_reservedNameActionsRef;
static const lean_string_object l_Lean_registerReservedNameAction___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 109, .m_capacity = 109, .m_length = 108, .m_data = "failed to register reserved name action, this kind of extension can only be registered during initialization"};
static const lean_object* l_Lean_registerReservedNameAction___closed__0 = (const lean_object*)&l_Lean_registerReservedNameAction___closed__0_value;
static lean_once_cell_t l_Lean_registerReservedNameAction___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_registerReservedNameAction___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_registerReservedNameAction(lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerReservedNameAction___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_executeReservedNameAction_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_executeReservedNameAction_spec__1___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_executeReservedNameAction_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_executeReservedNameAction_spec__1___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_executeReservedNameAction_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_executeReservedNameAction_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_executeReservedNameAction_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_executeReservedNameAction_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_executeReservedNameAction_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_executeReservedNameAction_spec__2___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_executeReservedNameAction___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "executeReservedNameAction for "};
static const lean_object* l_Lean_executeReservedNameAction___lam__0___closed__0 = (const lean_object*)&l_Lean_executeReservedNameAction___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_executeReservedNameAction___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_executeReservedNameAction___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_executeReservedNameAction___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_executeReservedNameAction___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__6___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__5___boxed(lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_executeReservedNameAction_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_executeReservedNameAction_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_executeReservedNameAction___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "ReservedNameAction"};
static const lean_object* l_Lean_executeReservedNameAction___closed__0 = (const lean_object*)&l_Lean_executeReservedNameAction___closed__0_value;
static const lean_ctor_object l_Lean_executeReservedNameAction___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_executeReservedNameAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 245, 189, 90, 36, 141, 82, 229)}};
static const lean_object* l_Lean_executeReservedNameAction___closed__1 = (const lean_object*)&l_Lean_executeReservedNameAction___closed__1_value;
static const lean_string_object l_Lean_executeReservedNameAction___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_executeReservedNameAction___closed__2 = (const lean_object*)&l_Lean_executeReservedNameAction___closed__2_value;
static const lean_string_object l_Lean_executeReservedNameAction___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_executeReservedNameAction___closed__3 = (const lean_object*)&l_Lean_executeReservedNameAction___closed__3_value;
static const lean_ctor_object l_Lean_executeReservedNameAction___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_executeReservedNameAction___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_executeReservedNameAction___closed__4 = (const lean_object*)&l_Lean_executeReservedNameAction___closed__4_value;
static lean_once_cell_t l_Lean_executeReservedNameAction___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_executeReservedNameAction___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_executeReservedNameAction(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_executeReservedNameAction___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___closed__6_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logError___at___00Lean_realizeGlobalName_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_realizeGlobalName_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_filterAuxM___at___00Lean_realizeGlobalName_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Failed to realize constant "};
static const lean_object* l_List_filterAuxM___at___00Lean_realizeGlobalName_spec__2___closed__0 = (const lean_object*)&l_List_filterAuxM___at___00Lean_realizeGlobalName_spec__2___closed__0_value;
static lean_once_cell_t l_List_filterAuxM___at___00Lean_realizeGlobalName_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_filterAuxM___at___00Lean_realizeGlobalName_spec__2___closed__1;
static const lean_string_object l_List_filterAuxM___at___00Lean_realizeGlobalName_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l_List_filterAuxM___at___00Lean_realizeGlobalName_spec__2___closed__2 = (const lean_object*)&l_List_filterAuxM___at___00Lean_realizeGlobalName_spec__2___closed__2_value;
static lean_once_cell_t l_List_filterAuxM___at___00Lean_realizeGlobalName_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_filterAuxM___at___00Lean_realizeGlobalName_spec__2___closed__3;
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00Lean_realizeGlobalName_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Lean_realizeGlobalName_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__2___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Private declaration `"};
static const lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3___closed__0 = (const lean_object*)&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3___closed__0_value;
static lean_once_cell_t l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3___closed__1;
static const lean_string_object l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 167, .m_capacity = 167, .m_length = 166, .m_data = "` accessed publicly; this is allowed only because the `backward.privateInPublic` option is enabled. \n\nDisable `backward.privateInPublic.warn` to silence this warning."};
static const lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3___closed__2 = (const lean_object*)&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3___closed__2_value;
static lean_once_cell_t l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_realizeGlobalName(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_realizeGlobalName___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__5_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__0 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__0_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__1;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__2 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__2_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__3;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__4 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__4_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__21;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_realizeGlobalConstCore(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_realizeGlobalConstCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Ambiguous identifier `"};
static const lean_object* l_Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0___closed__0 = (const lean_object*)&l_Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0___closed__0_value;
static lean_once_cell_t l_Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0___closed__1;
static const lean_string_object l_Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "`; possible interpretations: "};
static const lean_object* l_Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0___closed__2 = (const lean_object*)&l_Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0___closed__2_value;
static lean_once_cell_t l_Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_realizeGlobalConstNoOverloadCore(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_realizeGlobalConstNoOverloadCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_realizeGlobalConst_spec__0_spec__0(lean_object*, lean_object*);
static const lean_array_object l_Lean_preprocessSyntaxAndResolve___at___00Lean_realizeGlobalConst_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_preprocessSyntaxAndResolve___at___00Lean_realizeGlobalConst_spec__0___closed__0 = (const lean_object*)&l_Lean_preprocessSyntaxAndResolve___at___00Lean_realizeGlobalConst_spec__0___closed__0_value;
static const lean_string_object l_Lean_preprocessSyntaxAndResolve___at___00Lean_realizeGlobalConst_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "expected identifier"};
static const lean_object* l_Lean_preprocessSyntaxAndResolve___at___00Lean_realizeGlobalConst_spec__0___closed__1 = (const lean_object*)&l_Lean_preprocessSyntaxAndResolve___at___00Lean_realizeGlobalConst_spec__0___closed__1_value;
static const lean_ctor_object l_Lean_preprocessSyntaxAndResolve___at___00Lean_realizeGlobalConst_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_preprocessSyntaxAndResolve___at___00Lean_realizeGlobalConst_spec__0___closed__1_value)}};
static const lean_object* l_Lean_preprocessSyntaxAndResolve___at___00Lean_realizeGlobalConst_spec__0___closed__2 = (const lean_object*)&l_Lean_preprocessSyntaxAndResolve___at___00Lean_realizeGlobalConst_spec__0___closed__2_value;
static const lean_ctor_object l_Lean_preprocessSyntaxAndResolve___at___00Lean_realizeGlobalConst_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_preprocessSyntaxAndResolve___at___00Lean_realizeGlobalConst_spec__0___closed__2_value)}};
static const lean_object* l_Lean_preprocessSyntaxAndResolve___at___00Lean_realizeGlobalConst_spec__0___closed__3 = (const lean_object*)&l_Lean_preprocessSyntaxAndResolve___at___00Lean_realizeGlobalConst_spec__0___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_preprocessSyntaxAndResolve___at___00Lean_realizeGlobalConst_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___at___00Lean_realizeGlobalConst_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_realizeGlobalConst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_realizeGlobalConstCore___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_realizeGlobalConst___closed__0 = (const lean_object*)&l_Lean_realizeGlobalConst___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_realizeGlobalConst(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_realizeGlobalConst___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__0___closed__0;
static const lean_closure_object l_panic___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__0___closed__1 = (const lean_object*)&l_panic___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__0___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__0___closed__2 = (const lean_object*)&l_panic___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_foldl___at___00List_toString___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__1_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_List_foldl___at___00List_toString___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__1_spec__2___closed__0 = (const lean_object*)&l_List_foldl___at___00List_toString___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__1_spec__2___closed__0_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*);
static const lean_string_object l_List_toString___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "[]"};
static const lean_object* l_List_toString___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__1___closed__0 = (const lean_object*)&l_List_toString___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__1___closed__0_value;
static const lean_string_object l_List_toString___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_List_toString___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__1___closed__1 = (const lean_object*)&l_List_toString___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__1___closed__1_value;
static const lean_string_object l_List_toString___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_List_toString___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__1___closed__2 = (const lean_object*)&l_List_toString___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__1___closed__2_value;
LEAN_EXPORT lean_object* l_List_toString___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_List_toString___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__1___boxed(lean_object*);
static const lean_string_object l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Lean.ResolveName"};
static const lean_object* l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0___closed__0 = (const lean_object*)&l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0___closed__0_value;
static const lean_string_object l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.ensureNonAmbiguous"};
static const lean_object* l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0___closed__1 = (const lean_object*)&l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0___closed__1_value;
static const lean_string_object l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0___closed__2 = (const lean_object*)&l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0___closed__2_value;
static lean_once_cell_t l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0___closed__3;
static const lean_string_object l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "ambiguous identifier `"};
static const lean_object* l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0___closed__4 = (const lean_object*)&l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0___closed__4_value;
static const lean_string_object l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "`, possible interpretations: "};
static const lean_object* l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0___closed__5 = (const lean_object*)&l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_realizeGlobalConstNoOverload(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_realizeGlobalConstNoOverload___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__0_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__0_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__0_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__1_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__0_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__1_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__1_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__2_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__2_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__2_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__3_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__1_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__2_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__3_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__3_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__4_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__3_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value),((lean_object*)&l_Lean_executeReservedNameAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(122, 77, 113, 63, 96, 174, 5, 36)}};
static const lean_object* l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__4_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__4_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__5_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__4_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(27, 134, 188, 99, 68, 49, 54, 53)}};
static const lean_object* l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__5_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__5_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__6_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__5_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__2_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(38, 68, 123, 165, 47, 200, 95, 7)}};
static const lean_object* l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__6_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__6_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__7_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__7_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__7_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__8_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__6_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__7_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(235, 190, 58, 198, 41, 48, 224, 245)}};
static const lean_object* l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__8_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__8_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__9_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__9_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__9_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__10_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__8_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__9_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(46, 56, 43, 39, 224, 149, 205, 64)}};
static const lean_object* l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__10_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__10_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__11_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__10_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__2_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(87, 237, 47, 226, 18, 254, 185, 143)}};
static const lean_object* l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__11_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__11_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__12_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__11_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value),((lean_object*)&l_Lean_executeReservedNameAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(11, 211, 52, 116, 118, 178, 20, 72)}};
static const lean_object* l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__12_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__12_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__13_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__13_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__14_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__14_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__14_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__15_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__15_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__16_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__16_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__16_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__17_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__17_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__18_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__18_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_ReservedNameAction_0__Lean_initFn_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_ReservedNameAction_0__Lean_initFn_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_ReservedNameAction_0__Lean_initFn_00___x40_Lean_ReservedNameAction_2721971034____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; uint8_t v_tag_6_; 
v___x_4_ = ((lean_object*)(l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__0_00___x40_Lean_ReservedNameAction_2721971034____hygCtx___hyg_2_));
v___x_5_ = lean_st_mk_ref(v___x_4_);
v_tag_6_ = 0;
struct lean_results_1 _res = {v___x_5_, v_tag_6_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ReservedNameAction_0__Lean_initFn_00___x40_Lean_ReservedNameAction_2721971034____hygCtx___hyg_2____boxed(lean_object* v_a_7_){
_start:
{
lean_object* v_res_8_; 
{
struct lean_results_1 _res = l___private_Lean_ReservedNameAction_0__Lean_initFn_00___x40_Lean_ReservedNameAction_2721971034____hygCtx___hyg_2_();
v_res_8_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_8_, 0, _res.v0);
}
return v_res_8_;
}
}
static lean_object* _init_l_Lean_registerReservedNameAction___closed__1(void){
_start:
{
lean_object* v___x_10_; lean_object* v___x_11_; 
v___x_10_ = ((lean_object*)(l_Lean_registerReservedNameAction___closed__0));
v___x_11_ = lean_mk_io_user_error(v___x_10_);
return v___x_11_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_registerReservedNameAction(lean_object* v_act_12_){
_start:
{
uint8_t v___x_14_; 
v___x_14_ = l_Lean_initializing();
if (v___x_14_ == 0)
{
lean_object* v___x_15_; uint8_t v_tag_16_; 
lean_dec_ref(v_act_12_);
v___x_15_ = lean_obj_once(&l_Lean_registerReservedNameAction___closed__1, &l_Lean_registerReservedNameAction___closed__1_once, _init_l_Lean_registerReservedNameAction___closed__1);
v_tag_16_ = 1;
struct lean_results_1 _res = {v___x_15_, v_tag_16_};
return _res;
}
else
{
lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; uint8_t v_tag_21_; 
v___x_17_ = l___private_Lean_ReservedNameAction_0__Lean_reservedNameActionsRef;
v___x_18_ = lean_st_ref_take(v___x_17_);
v___x_19_ = lean_array_push(v___x_18_, v_act_12_);
v___x_20_ = lean_st_ref_put(v___x_17_, v___x_19_);
v_tag_21_ = 0;
struct lean_results_1 _res = {v___x_20_, v_tag_21_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerReservedNameAction___boxed(lean_object* v_act_22_, lean_object* v_a_23_){
_start:
{
lean_object* v_res_24_; 
{
struct lean_results_1 _res = l_Lean_registerReservedNameAction(v_act_22_);
v_res_24_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_24_, 0, _res.v0);
}
return v_res_24_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_executeReservedNameAction_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; 
v___x_25_ = lean_unsigned_to_nat(32u);
v___x_26_ = lean_mk_empty_array_with_capacity(v___x_25_);
v___x_27_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_27_, 0, v___x_26_);
return v___x_27_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_executeReservedNameAction_spec__1___redArg___closed__1(void){
_start:
{
size_t v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; 
v___x_28_ = ((size_t)5ULL);
v___x_29_ = lean_unsigned_to_nat(0u);
v___x_30_ = lean_unsigned_to_nat(32u);
v___x_31_ = lean_mk_empty_array_with_capacity(v___x_30_);
v___x_32_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_executeReservedNameAction_spec__1___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_executeReservedNameAction_spec__1___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_executeReservedNameAction_spec__1___redArg___closed__0);
v___x_33_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_33_, 0, v___x_32_);
lean_ctor_set(v___x_33_, 1, v___x_31_);
lean_ctor_set(v___x_33_, 2, v___x_29_);
lean_ctor_set(v___x_33_, 3, v___x_29_);
lean_ctor_set_usize(v___x_33_, 4, v___x_28_);
return v___x_33_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_executeReservedNameAction_spec__1___redArg(lean_object* v___y_34_){
_start:
{
lean_object* v___x_36_; lean_object* v_traceState_37_; lean_object* v_traces_38_; lean_object* v___x_39_; lean_object* v_traceState_40_; lean_object* v_env_41_; lean_object* v_nextMacroScope_42_; lean_object* v_ngen_43_; lean_object* v_auxDeclNGen_44_; lean_object* v_cache_45_; lean_object* v_recordedDeps_46_; lean_object* v_messages_47_; lean_object* v_infoState_48_; lean_object* v_snapshotTasks_49_; lean_object* v___x_51_; uint8_t v_isShared_52_; uint8_t v_isSharedCheck_68_; 
v___x_36_ = lean_st_ref_get(v___y_34_);
v_traceState_37_ = lean_ctor_get(v___x_36_, 4);
lean_inc_ref(v_traceState_37_);
lean_dec(v___x_36_);
v_traces_38_ = lean_ctor_get(v_traceState_37_, 0);
lean_inc_ref(v_traces_38_);
lean_dec_ref(v_traceState_37_);
v___x_39_ = lean_st_ref_take(v___y_34_);
v_traceState_40_ = lean_ctor_get(v___x_39_, 4);
v_env_41_ = lean_ctor_get(v___x_39_, 0);
v_nextMacroScope_42_ = lean_ctor_get(v___x_39_, 1);
v_ngen_43_ = lean_ctor_get(v___x_39_, 2);
v_auxDeclNGen_44_ = lean_ctor_get(v___x_39_, 3);
v_cache_45_ = lean_ctor_get(v___x_39_, 5);
v_recordedDeps_46_ = lean_ctor_get(v___x_39_, 6);
v_messages_47_ = lean_ctor_get(v___x_39_, 7);
v_infoState_48_ = lean_ctor_get(v___x_39_, 8);
v_snapshotTasks_49_ = lean_ctor_get(v___x_39_, 9);
v_isSharedCheck_68_ = !lean_is_exclusive(v___x_39_);
if (v_isSharedCheck_68_ == 0)
{
v___x_51_ = v___x_39_;
v_isShared_52_ = v_isSharedCheck_68_;
goto v_resetjp_50_;
}
else
{
lean_inc(v_snapshotTasks_49_);
lean_inc(v_infoState_48_);
lean_inc(v_messages_47_);
lean_inc(v_recordedDeps_46_);
lean_inc(v_cache_45_);
lean_inc(v_traceState_40_);
lean_inc(v_auxDeclNGen_44_);
lean_inc(v_ngen_43_);
lean_inc(v_nextMacroScope_42_);
lean_inc(v_env_41_);
lean_dec(v___x_39_);
v___x_51_ = lean_box(0);
v_isShared_52_ = v_isSharedCheck_68_;
goto v_resetjp_50_;
}
v_resetjp_50_:
{
uint64_t v_tid_53_; lean_object* v___x_55_; uint8_t v_isShared_56_; uint8_t v_isSharedCheck_66_; 
v_tid_53_ = lean_ctor_get_uint64(v_traceState_40_, sizeof(void*)*1);
v_isSharedCheck_66_ = !lean_is_exclusive(v_traceState_40_);
if (v_isSharedCheck_66_ == 0)
{
lean_object* v_unused_67_; 
v_unused_67_ = lean_ctor_get(v_traceState_40_, 0);
lean_dec(v_unused_67_);
v___x_55_ = v_traceState_40_;
v_isShared_56_ = v_isSharedCheck_66_;
goto v_resetjp_54_;
}
else
{
lean_dec(v_traceState_40_);
v___x_55_ = lean_box(0);
v_isShared_56_ = v_isSharedCheck_66_;
goto v_resetjp_54_;
}
v_resetjp_54_:
{
lean_object* v___x_57_; lean_object* v___x_59_; 
v___x_57_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_executeReservedNameAction_spec__1___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_executeReservedNameAction_spec__1___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_executeReservedNameAction_spec__1___redArg___closed__1);
if (v_isShared_56_ == 0)
{
lean_ctor_set(v___x_55_, 0, v___x_57_);
v___x_59_ = v___x_55_;
goto v_reusejp_58_;
}
else
{
lean_object* v_reuseFailAlloc_65_; 
v_reuseFailAlloc_65_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_65_, 0, v___x_57_);
lean_ctor_set_uint64(v_reuseFailAlloc_65_, sizeof(void*)*1, v_tid_53_);
v___x_59_ = v_reuseFailAlloc_65_;
goto v_reusejp_58_;
}
v_reusejp_58_:
{
lean_object* v___x_61_; 
if (v_isShared_52_ == 0)
{
lean_ctor_set(v___x_51_, 4, v___x_59_);
v___x_61_ = v___x_51_;
goto v_reusejp_60_;
}
else
{
lean_object* v_reuseFailAlloc_64_; 
v_reuseFailAlloc_64_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_64_, 0, v_env_41_);
lean_ctor_set(v_reuseFailAlloc_64_, 1, v_nextMacroScope_42_);
lean_ctor_set(v_reuseFailAlloc_64_, 2, v_ngen_43_);
lean_ctor_set(v_reuseFailAlloc_64_, 3, v_auxDeclNGen_44_);
lean_ctor_set(v_reuseFailAlloc_64_, 4, v___x_59_);
lean_ctor_set(v_reuseFailAlloc_64_, 5, v_cache_45_);
lean_ctor_set(v_reuseFailAlloc_64_, 6, v_recordedDeps_46_);
lean_ctor_set(v_reuseFailAlloc_64_, 7, v_messages_47_);
lean_ctor_set(v_reuseFailAlloc_64_, 8, v_infoState_48_);
lean_ctor_set(v_reuseFailAlloc_64_, 9, v_snapshotTasks_49_);
v___x_61_ = v_reuseFailAlloc_64_;
goto v_reusejp_60_;
}
v_reusejp_60_:
{
lean_object* v___x_62_; uint8_t v_tag_63_; 
v___x_62_ = lean_st_ref_put(v___y_34_, v___x_61_);
v_tag_63_ = 0;
struct lean_results_1 _res = {v_traces_38_, v_tag_63_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_executeReservedNameAction_spec__1___redArg___boxed(lean_object* v___y_69_, lean_object* v___y_70_){
_start:
{
lean_object* v_res_71_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_executeReservedNameAction_spec__1___redArg(v___y_69_);
v_res_71_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_71_, 0, _res.v0);
}
lean_dec(v___y_69_);
return v_res_71_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_executeReservedNameAction_spec__1(lean_object* v___y_72_, lean_object* v___y_73_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_executeReservedNameAction_spec__1___redArg(v___y_73_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_executeReservedNameAction_spec__1___boxed(lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_){
_start:
{
lean_object* v_res_80_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_executeReservedNameAction_spec__1(v___y_77_, v___y_78_);
v_res_80_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_80_, 0, _res.v0);
}
lean_dec(v___y_78_);
lean_dec_ref(v___y_77_);
return v_res_80_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_executeReservedNameAction_spec__2(lean_object* v_opts_81_, lean_object* v_opt_82_){
_start:
{
lean_object* v_name_83_; lean_object* v_defValue_84_; lean_object* v_map_85_; lean_object* v___x_86_; 
v_name_83_ = lean_ctor_get(v_opt_82_, 0);
v_defValue_84_ = lean_ctor_get(v_opt_82_, 1);
v_map_85_ = lean_ctor_get(v_opts_81_, 0);
v___x_86_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_85_, v_name_83_);
if (!lean_is_scalar(v___x_86_))
{
lean_object* v_val_88_; 
v_val_88_ = lean_ctor_get(v___x_86_, 0);
lean_inc(v_val_88_);
lean_dec_ref_known(v___x_86_, 1);
if (lean_obj_tag(v_val_88_) == 1)
{
uint8_t v_v_89_; 
v_v_89_ = lean_ctor_get_uint8(v_val_88_, 0);
lean_dec_ref_known(v_val_88_, 0);
return v_v_89_;
}
else
{
uint8_t v___x_90_; 
lean_dec(v_val_88_);
v___x_90_ = lean_unbox(v_defValue_84_);
return v___x_90_;
}
}
else
{
uint8_t v___x_87_; 
v___x_87_ = lean_unbox(v_defValue_84_);
return v___x_87_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_executeReservedNameAction_spec__2___boxed(lean_object* v_opts_91_, lean_object* v_opt_92_){
_start:
{
uint8_t v_res_93_; lean_object* v_r_94_; 
v_res_93_ = l_Lean_Option_get___at___00Lean_executeReservedNameAction_spec__2(v_opts_91_, v_opt_92_);
lean_dec_ref(v_opt_92_);
lean_dec_ref(v_opts_91_);
v_r_94_ = lean_box(v_res_93_);
return v_r_94_;
}
}
static lean_object* _init_l_Lean_executeReservedNameAction___lam__0___closed__1(void){
_start:
{
lean_object* v___x_96_; lean_object* v___x_97_; 
v___x_96_ = ((lean_object*)(l_Lean_executeReservedNameAction___lam__0___closed__0));
v___x_97_ = l_Lean_stringToMessageData(v___x_96_);
return v___x_97_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_executeReservedNameAction___lam__0(lean_object* v_name_98_, lean_object* v_x_99_, lean_object* v___y_100_, lean_object* v___y_101_){
_start:
{
lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; uint8_t v_tag_106_; 
v___x_103_ = lean_obj_once(&l_Lean_executeReservedNameAction___lam__0___closed__1, &l_Lean_executeReservedNameAction___lam__0___closed__1_once, _init_l_Lean_executeReservedNameAction___lam__0___closed__1);
v___x_104_ = l_Lean_MessageData_ofName(v_name_98_);
v___x_105_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_105_, 0, v___x_103_);
lean_ctor_set(v___x_105_, 1, v___x_104_);
v_tag_106_ = 0;
struct lean_results_1 _res = {v___x_105_, v_tag_106_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_executeReservedNameAction___lam__0___boxed(lean_object* v_name_107_, lean_object* v_x_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_){
_start:
{
lean_object* v_res_112_; 
{
struct lean_results_1 _res = l_Lean_executeReservedNameAction___lam__0(v_name_107_, v_x_108_, v___y_109_, v___y_110_);
v_res_112_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_112_, 0, _res.v0);
}
lean_dec(v___y_110_);
lean_dec_ref(v___y_109_);
lean_dec_ref(v_x_108_);
return v_res_112_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__6(lean_object* v_opts_113_, lean_object* v_opt_114_){
_start:
{
lean_object* v_name_115_; lean_object* v_defValue_116_; lean_object* v_map_117_; lean_object* v___x_118_; 
v_name_115_ = lean_ctor_get(v_opt_114_, 0);
v_defValue_116_ = lean_ctor_get(v_opt_114_, 1);
v_map_117_ = lean_ctor_get(v_opts_113_, 0);
v___x_118_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_117_, v_name_115_);
if (!lean_is_scalar(v___x_118_))
{
lean_object* v_val_119_; 
v_val_119_ = lean_ctor_get(v___x_118_, 0);
lean_inc(v_val_119_);
lean_dec_ref_known(v___x_118_, 1);
if (lean_obj_tag(v_val_119_) == 3)
{
lean_object* v_v_120_; 
v_v_120_ = lean_ctor_get(v_val_119_, 0);
lean_inc(v_v_120_);
lean_dec_ref_known(v_val_119_, 1);
return v_v_120_;
}
else
{
lean_dec(v_val_119_);
lean_inc(v_defValue_116_);
return v_defValue_116_;
}
}
else
{
lean_inc(v_defValue_116_);
return v_defValue_116_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__6___boxed(lean_object* v_opts_121_, lean_object* v_opt_122_){
_start:
{
lean_object* v_res_123_; 
v_res_123_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__6(v_opts_121_, v_opt_122_);
lean_dec_ref(v_opt_122_);
lean_dec_ref(v_opts_121_);
return v_res_123_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__0(void){
_start:
{
lean_object* v___x_124_; 
v___x_124_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_124_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__1(void){
_start:
{
lean_object* v___x_125_; lean_object* v___x_126_; 
v___x_125_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__0, &l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__0);
v___x_126_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_126_, 0, v___x_125_);
return v___x_126_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__2(void){
_start:
{
lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; 
v___x_127_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__1, &l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__1);
v___x_128_ = lean_unsigned_to_nat(0u);
v___x_129_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_129_, 0, v___x_128_);
lean_ctor_set(v___x_129_, 1, v___x_128_);
lean_ctor_set(v___x_129_, 2, v___x_128_);
lean_ctor_set(v___x_129_, 3, v___x_128_);
lean_ctor_set(v___x_129_, 4, v___x_127_);
lean_ctor_set(v___x_129_, 5, v___x_127_);
lean_ctor_set(v___x_129_, 6, v___x_127_);
lean_ctor_set(v___x_129_, 7, v___x_127_);
lean_ctor_set(v___x_129_, 8, v___x_127_);
lean_ctor_set(v___x_129_, 9, v___x_127_);
lean_ctor_set(v___x_129_, 10, v___x_127_);
return v___x_129_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__3(void){
_start:
{
lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; 
v___x_130_ = lean_unsigned_to_nat(32u);
v___x_131_ = lean_mk_empty_array_with_capacity(v___x_130_);
v___x_132_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_132_, 0, v___x_131_);
return v___x_132_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__4(void){
_start:
{
size_t v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; 
v___x_133_ = ((size_t)5ULL);
v___x_134_ = lean_unsigned_to_nat(0u);
v___x_135_ = lean_unsigned_to_nat(32u);
v___x_136_ = lean_mk_empty_array_with_capacity(v___x_135_);
v___x_137_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__3, &l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__3);
v___x_138_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_138_, 0, v___x_137_);
lean_ctor_set(v___x_138_, 1, v___x_136_);
lean_ctor_set(v___x_138_, 2, v___x_134_);
lean_ctor_set(v___x_138_, 3, v___x_134_);
lean_ctor_set_usize(v___x_138_, 4, v___x_133_);
return v___x_138_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__5(void){
_start:
{
lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; 
v___x_139_ = lean_box(1);
v___x_140_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__4, &l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__4);
v___x_141_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__1, &l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__1);
v___x_142_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_142_, 0, v___x_141_);
lean_ctor_set(v___x_142_, 1, v___x_140_);
lean_ctor_set(v___x_142_, 2, v___x_139_);
return v___x_142_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5(lean_object* v_msgData_143_, lean_object* v___y_144_, lean_object* v___y_145_){
_start:
{
lean_object* v___x_147_; lean_object* v_toCold_148_; lean_object* v_env_149_; lean_object* v_options_150_; uint8_t v___x_151_; lean_object* v_env_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; uint8_t v_tag_157_; 
v___x_147_ = lean_st_ref_get(v___y_145_);
v_toCold_148_ = lean_ctor_get(v___y_144_, 0);
v_env_149_ = lean_ctor_get(v___x_147_, 0);
lean_inc_ref(v_env_149_);
lean_dec(v___x_147_);
v_options_150_ = lean_ctor_get(v_toCold_148_, 2);
v___x_151_ = 0;
v_env_152_ = l_Lean_Environment_setRecordingDeps(v_env_149_, v___x_151_);
v___x_153_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__2, &l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__2);
v___x_154_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__5, &l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__5);
lean_inc_ref(v_options_150_);
v___x_155_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_155_, 0, v_env_152_);
lean_ctor_set(v___x_155_, 1, v___x_153_);
lean_ctor_set(v___x_155_, 2, v___x_154_);
lean_ctor_set(v___x_155_, 3, v_options_150_);
v___x_156_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_156_, 0, v___x_155_);
lean_ctor_set(v___x_156_, 1, v_msgData_143_);
v_tag_157_ = 0;
struct lean_results_1 _res = {v___x_156_, v_tag_157_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___boxed(lean_object* v_msgData_158_, lean_object* v___y_159_, lean_object* v___y_160_, lean_object* v___y_161_){
_start:
{
lean_object* v_res_162_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5(v_msgData_158_, v___y_159_, v___y_160_);
v_res_162_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_162_, 0, _res.v0);
}
lean_dec(v___y_160_);
lean_dec_ref(v___y_159_);
return v_res_162_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__4(size_t v_sz_163_, size_t v_i_164_, lean_object* v_bs_165_){
_start:
{
uint8_t v___x_166_; 
v___x_166_ = lean_usize_dec_lt(v_i_164_, v_sz_163_);
if (v___x_166_ == 0)
{
return v_bs_165_;
}
else
{
lean_object* v_v_167_; lean_object* v_msg_168_; lean_object* v___x_169_; lean_object* v_bs_x27_170_; size_t v___x_171_; size_t v___x_172_; lean_object* v___x_173_; 
v_v_167_ = lean_array_uget_borrowed(v_bs_165_, v_i_164_);
v_msg_168_ = lean_ctor_get(v_v_167_, 1);
lean_inc_ref(v_msg_168_);
v___x_169_ = lean_unsigned_to_nat(0u);
v_bs_x27_170_ = lean_array_uset(v_bs_165_, v_i_164_, v___x_169_);
v___x_171_ = ((size_t)1ULL);
v___x_172_ = lean_usize_add(v_i_164_, v___x_171_);
v___x_173_ = lean_array_uset(v_bs_x27_170_, v_i_164_, v_msg_168_);
v_i_164_ = v___x_172_;
v_bs_165_ = v___x_173_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__4___boxed(lean_object* v_sz_175_, lean_object* v_i_176_, lean_object* v_bs_177_){
_start:
{
size_t v_sz_boxed_178_; size_t v_i_boxed_179_; lean_object* v_res_180_; 
v_sz_boxed_178_ = lean_unbox_usize(v_sz_175_);
lean_dec(v_sz_175_);
v_i_boxed_179_ = lean_unbox_usize(v_i_176_);
lean_dec(v_i_176_);
v_res_180_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__4(v_sz_boxed_178_, v_i_boxed_179_, v_bs_177_);
return v_res_180_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3(lean_object* v_oldTraces_181_, lean_object* v_data_182_, lean_object* v_ref_183_, lean_object* v_msg_184_, lean_object* v___y_185_, lean_object* v___y_186_){
_start:
{
lean_object* v_toCold_188_; lean_object* v_currRecDepth_189_; lean_object* v_ref_190_; uint16_t v_optionFlags_191_; uint8_t v_suppressElabErrors_192_; uint8_t v_checkDeprecated_193_; uint8_t v_isRecordingDeps_194_; lean_object* v_ref_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v_traceState_198_; lean_object* v_traces_199_; lean_object* v___x_200_; size_t v_sz_201_; size_t v___x_202_; lean_object* v___x_203_; lean_object* v_msg_204_; lean_object* v___y_205_; uint8_t v___y_206_; lean_object* v___x_207_; lean_object* v_traceState_208_; lean_object* v_env_209_; lean_object* v_nextMacroScope_210_; lean_object* v_ngen_211_; lean_object* v_auxDeclNGen_212_; lean_object* v_cache_213_; lean_object* v_recordedDeps_214_; lean_object* v_messages_215_; lean_object* v_infoState_216_; lean_object* v_snapshotTasks_217_; lean_object* v___x_219_; uint8_t v_isShared_220_; uint8_t v_isSharedCheck_238_; 
v_toCold_188_ = lean_ctor_get(v___y_185_, 0);
v_currRecDepth_189_ = lean_ctor_get(v___y_185_, 1);
v_ref_190_ = lean_ctor_get(v___y_185_, 2);
v_optionFlags_191_ = lean_ctor_get_uint16(v___y_185_, sizeof(void*)*3);
v_suppressElabErrors_192_ = lean_ctor_get_uint8(v___y_185_, sizeof(void*)*3 + 2);
v_checkDeprecated_193_ = lean_ctor_get_uint8(v___y_185_, sizeof(void*)*3 + 3);
v_isRecordingDeps_194_ = lean_ctor_get_uint8(v___y_185_, sizeof(void*)*3 + 4);
v_ref_195_ = l_Lean_replaceRef(v_ref_183_, v_ref_190_);
lean_inc(v_currRecDepth_189_);
lean_inc_ref(v_toCold_188_);
v___x_196_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_196_, 0, v_toCold_188_);
lean_ctor_set(v___x_196_, 1, v_currRecDepth_189_);
lean_ctor_set(v___x_196_, 2, v_ref_195_);
lean_ctor_set_uint16(v___x_196_, sizeof(void*)*3, v_optionFlags_191_);
lean_ctor_set_uint8(v___x_196_, sizeof(void*)*3 + 2, v_suppressElabErrors_192_);
lean_ctor_set_uint8(v___x_196_, sizeof(void*)*3 + 3, v_checkDeprecated_193_);
lean_ctor_set_uint8(v___x_196_, sizeof(void*)*3 + 4, v_isRecordingDeps_194_);
v___x_197_ = lean_st_ref_get(v___y_186_);
v_traceState_198_ = lean_ctor_get(v___x_197_, 4);
lean_inc_ref(v_traceState_198_);
lean_dec(v___x_197_);
v_traces_199_ = lean_ctor_get(v_traceState_198_, 0);
lean_inc_ref(v_traces_199_);
lean_dec_ref(v_traceState_198_);
v___x_200_ = l_Lean_PersistentArray_toArray___redArg(v_traces_199_);
lean_dec_ref(v_traces_199_);
v_sz_201_ = lean_array_size(v___x_200_);
v___x_202_ = ((size_t)0ULL);
v___x_203_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__4(v_sz_201_, v___x_202_, v___x_200_);
v_msg_204_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_204_, 0, v_data_182_);
lean_ctor_set(v_msg_204_, 1, v_msg_184_);
lean_ctor_set(v_msg_204_, 2, v___x_203_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5(v_msg_204_, v___x_196_, v___y_186_);
v___y_205_ = _res.v0;
v___y_206_ = _res.v1;
}
lean_dec_ref_known(v___x_196_, 3);
v___x_207_ = lean_st_ref_take(v___y_186_);
v_traceState_208_ = lean_ctor_get(v___x_207_, 4);
v_env_209_ = lean_ctor_get(v___x_207_, 0);
v_nextMacroScope_210_ = lean_ctor_get(v___x_207_, 1);
v_ngen_211_ = lean_ctor_get(v___x_207_, 2);
v_auxDeclNGen_212_ = lean_ctor_get(v___x_207_, 3);
v_cache_213_ = lean_ctor_get(v___x_207_, 5);
v_recordedDeps_214_ = lean_ctor_get(v___x_207_, 6);
v_messages_215_ = lean_ctor_get(v___x_207_, 7);
v_infoState_216_ = lean_ctor_get(v___x_207_, 8);
v_snapshotTasks_217_ = lean_ctor_get(v___x_207_, 9);
v_isSharedCheck_238_ = !lean_is_exclusive(v___x_207_);
if (v_isSharedCheck_238_ == 0)
{
v___x_219_ = v___x_207_;
v_isShared_220_ = v_isSharedCheck_238_;
goto v_resetjp_218_;
}
else
{
lean_inc(v_snapshotTasks_217_);
lean_inc(v_infoState_216_);
lean_inc(v_messages_215_);
lean_inc(v_recordedDeps_214_);
lean_inc(v_cache_213_);
lean_inc(v_traceState_208_);
lean_inc(v_auxDeclNGen_212_);
lean_inc(v_ngen_211_);
lean_inc(v_nextMacroScope_210_);
lean_inc(v_env_209_);
lean_dec(v___x_207_);
v___x_219_ = lean_box(0);
v_isShared_220_ = v_isSharedCheck_238_;
goto v_resetjp_218_;
}
v_resetjp_218_:
{
uint64_t v_tid_221_; lean_object* v___x_223_; uint8_t v_isShared_224_; uint8_t v_isSharedCheck_236_; 
v_tid_221_ = lean_ctor_get_uint64(v_traceState_208_, sizeof(void*)*1);
v_isSharedCheck_236_ = !lean_is_exclusive(v_traceState_208_);
if (v_isSharedCheck_236_ == 0)
{
lean_object* v_unused_237_; 
v_unused_237_ = lean_ctor_get(v_traceState_208_, 0);
lean_dec(v_unused_237_);
v___x_223_ = v_traceState_208_;
v_isShared_224_ = v_isSharedCheck_236_;
goto v_resetjp_222_;
}
else
{
lean_dec(v_traceState_208_);
v___x_223_ = lean_box(0);
v_isShared_224_ = v_isSharedCheck_236_;
goto v_resetjp_222_;
}
v_resetjp_222_:
{
lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_229_; 
v___x_225_ = lean_box(0);
v___x_226_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_226_, 0, v_ref_183_);
lean_ctor_set(v___x_226_, 1, v___y_205_);
v___x_227_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_181_, v___x_226_);
if (v_isShared_224_ == 0)
{
lean_ctor_set(v___x_223_, 0, v___x_227_);
v___x_229_ = v___x_223_;
goto v_reusejp_228_;
}
else
{
lean_object* v_reuseFailAlloc_235_; 
v_reuseFailAlloc_235_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_235_, 0, v___x_227_);
lean_ctor_set_uint64(v_reuseFailAlloc_235_, sizeof(void*)*1, v_tid_221_);
v___x_229_ = v_reuseFailAlloc_235_;
goto v_reusejp_228_;
}
v_reusejp_228_:
{
lean_object* v___x_231_; 
if (v_isShared_220_ == 0)
{
lean_ctor_set(v___x_219_, 4, v___x_229_);
v___x_231_ = v___x_219_;
goto v_reusejp_230_;
}
else
{
lean_object* v_reuseFailAlloc_234_; 
v_reuseFailAlloc_234_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_234_, 0, v_env_209_);
lean_ctor_set(v_reuseFailAlloc_234_, 1, v_nextMacroScope_210_);
lean_ctor_set(v_reuseFailAlloc_234_, 2, v_ngen_211_);
lean_ctor_set(v_reuseFailAlloc_234_, 3, v_auxDeclNGen_212_);
lean_ctor_set(v_reuseFailAlloc_234_, 4, v___x_229_);
lean_ctor_set(v_reuseFailAlloc_234_, 5, v_cache_213_);
lean_ctor_set(v_reuseFailAlloc_234_, 6, v_recordedDeps_214_);
lean_ctor_set(v_reuseFailAlloc_234_, 7, v_messages_215_);
lean_ctor_set(v_reuseFailAlloc_234_, 8, v_infoState_216_);
lean_ctor_set(v_reuseFailAlloc_234_, 9, v_snapshotTasks_217_);
v___x_231_ = v_reuseFailAlloc_234_;
goto v_reusejp_230_;
}
v_reusejp_230_:
{
lean_object* v___x_232_; uint8_t v_tag_233_; 
v___x_232_ = lean_st_ref_put(v___y_186_, v___x_231_);
v_tag_233_ = 0;
struct lean_results_1 _res = {v___x_225_, v_tag_233_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3___boxed(lean_object* v_oldTraces_239_, lean_object* v_data_240_, lean_object* v_ref_241_, lean_object* v_msg_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_){
_start:
{
lean_object* v_res_246_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3(v_oldTraces_239_, v_data_240_, v_ref_241_, v_msg_242_, v___y_243_, v___y_244_);
v_res_246_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_246_, 0, _res.v0);
}
lean_dec(v___y_244_);
lean_dec_ref(v___y_243_);
return v_res_246_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__4___redArg(lean_object* v_x_247_){
_start:
{
if (lean_ptr_tag(v_x_247_) == 0)
{
lean_object* v_a_249_; uint8_t v_tag_250_; 
v_a_249_ = lean_ctor_get(v_x_247_, 0);
v_tag_250_ = 1;
lean_inc(v_a_249_);
struct lean_results_1 _res = {v_a_249_, v_tag_250_};
return _res;
}
else
{
lean_object* v_a_251_; uint8_t v_tag_252_; 
v_a_251_ = lean_ctor_get(v_x_247_, 0);
v_tag_252_ = 0;
lean_inc(v_a_251_);
struct lean_results_1 _res = {v_a_251_, v_tag_252_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__4___redArg___boxed(lean_object* v_x_253_, lean_object* v___y_254_){
_start:
{
lean_object* v_res_255_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__4___redArg(v_x_253_);
v_res_255_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_255_, 0, _res.v0);
}
lean_dec_ref(v_x_253_);
return v_res_255_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__5(lean_object* v_e_256_){
_start:
{
if (lean_ptr_tag(v_e_256_) == 0)
{
uint8_t v___x_257_; 
v___x_257_ = 2;
return v___x_257_;
}
else
{
lean_object* v_a_258_; uint8_t v___x_259_; 
v_a_258_ = lean_ctor_get(v_e_256_, 0);
v___x_259_ = lean_unbox(v_a_258_);
if (v___x_259_ == 0)
{
uint8_t v___x_260_; 
v___x_260_ = 1;
return v___x_260_;
}
else
{
uint8_t v___x_261_; 
v___x_261_ = 0;
return v___x_261_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__5___boxed(lean_object* v_e_262_){
_start:
{
uint8_t v_res_263_; lean_object* v_r_264_; 
v_res_263_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__5(v_e_262_);
lean_dec_ref(v_e_262_);
v_r_264_ = lean_box(v_res_263_);
return v_r_264_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3___closed__1(void){
_start:
{
lean_object* v___x_266_; lean_object* v___x_267_; 
v___x_266_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3___closed__0));
v___x_267_ = l_Lean_stringToMessageData(v___x_266_);
return v___x_267_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3(lean_object* v_cls_268_, uint8_t v_collapsed_269_, lean_object* v_tag_270_, lean_object* v_opts_271_, uint8_t v_clsEnabled_272_, lean_object* v_oldTraces_273_, lean_object* v_msg_274_, lean_object* v_resStartStop_275_, lean_object* v___y_276_, lean_object* v___y_277_){
_start:
{
lean_object* v_fst_279_; lean_object* v_snd_280_; lean_object* v___y_282_; lean_object* v___y_283_; lean_object* v_data_284_; lean_object* v_fst_290_; lean_object* v_snd_291_; lean_object* v___x_292_; uint8_t v___x_293_; lean_object* v___y_295_; lean_object* v_a_296_; uint8_t v___y_311_; double v___y_344_; 
v_fst_279_ = lean_ctor_get(v_resStartStop_275_, 0);
lean_inc(v_fst_279_);
v_snd_280_ = lean_ctor_get(v_resStartStop_275_, 1);
lean_inc(v_snd_280_);
lean_dec_ref(v_resStartStop_275_);
v_fst_290_ = lean_ctor_get(v_snd_280_, 0);
lean_inc(v_fst_290_);
v_snd_291_ = lean_ctor_get(v_snd_280_, 1);
lean_inc(v_snd_291_);
lean_dec(v_snd_280_);
v___x_292_ = l_Lean_trace_profiler;
v___x_293_ = l_Lean_Option_get___at___00Lean_executeReservedNameAction_spec__2(v_opts_271_, v___x_292_);
if (v___x_293_ == 0)
{
v___y_311_ = v___x_293_;
goto v___jp_310_;
}
else
{
lean_object* v___x_349_; uint8_t v___x_350_; 
v___x_349_ = l_Lean_trace_profiler_useHeartbeats;
v___x_350_ = l_Lean_Option_get___at___00Lean_executeReservedNameAction_spec__2(v_opts_271_, v___x_349_);
if (v___x_350_ == 0)
{
lean_object* v___x_351_; lean_object* v___x_352_; double v___x_353_; double v___x_354_; double v___x_355_; 
v___x_351_ = l_Lean_trace_profiler_threshold;
v___x_352_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__6(v_opts_271_, v___x_351_);
v___x_353_ = lean_float_of_nat(v___x_352_);
lean_dec(v___x_352_);
v___x_354_ = lean_float_of_bits(4652007308841189376ULL);
v___x_355_ = lean_float_div(v___x_353_, v___x_354_);
v___y_344_ = v___x_355_;
goto v___jp_343_;
}
else
{
lean_object* v___x_356_; lean_object* v___x_357_; double v___x_358_; 
v___x_356_ = l_Lean_trace_profiler_threshold;
v___x_357_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__6(v_opts_271_, v___x_356_);
v___x_358_ = lean_float_of_nat(v___x_357_);
lean_dec(v___x_357_);
v___y_344_ = v___x_358_;
goto v___jp_343_;
}
}
v___jp_281_:
{
lean_object* v___y_285_; uint8_t v___y_286_; 
lean_inc(v___y_283_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3(v_oldTraces_273_, v_data_284_, v___y_283_, v___y_282_, v___y_276_, v___y_277_);
v___y_285_ = _res.v0;
v___y_286_ = _res.v1;
}
if (v___y_286_ == 0)
{
lean_object* v___y_287_; uint8_t v___y_288_; 
lean_dec(v___y_285_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__4___redArg(v_fst_279_);
v___y_287_ = _res.v0;
v___y_288_ = _res.v1;
}
lean_dec(v_fst_279_);
struct lean_results_1 _res = {v___y_287_, v___y_288_};
return _res;
}
else
{
uint8_t v_tag_289_; 
lean_dec(v_fst_279_);
v_tag_289_ = 1;
struct lean_results_1 _res = {v___y_285_, v_tag_289_};
return _res;
}
}
v___jp_294_:
{
uint8_t v_result_297_; lean_object* v___x_298_; lean_object* v___x_299_; double v___x_300_; lean_object* v_data_301_; 
v_result_297_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__5(v_fst_279_);
v___x_298_ = lean_box(v_result_297_);
v___x_299_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_299_, 0, v___x_298_);
v___x_300_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_270_);
lean_inc_ref(v___x_299_);
lean_inc(v_cls_268_);
v_data_301_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_301_, 0, v_cls_268_);
lean_ctor_set(v_data_301_, 1, v___x_299_);
lean_ctor_set(v_data_301_, 2, v_tag_270_);
lean_ctor_set_float(v_data_301_, sizeof(void*)*3, v___x_300_);
lean_ctor_set_float(v_data_301_, sizeof(void*)*3 + 8, v___x_300_);
lean_ctor_set_uint8(v_data_301_, sizeof(void*)*3 + 16, v_collapsed_269_);
if (v___x_293_ == 0)
{
lean_dec_ref_known(v___x_299_, 1);
lean_dec(v_snd_291_);
lean_dec(v_fst_290_);
lean_dec_ref(v_tag_270_);
lean_dec(v_cls_268_);
v___y_282_ = v_a_296_;
v___y_283_ = v___y_295_;
v_data_284_ = v_data_301_;
goto v___jp_281_;
}
else
{
lean_object* v_data_302_; double v___x_303_; double v___x_304_; 
lean_dec_ref_known(v_data_301_, 3);
v_data_302_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_302_, 0, v_cls_268_);
lean_ctor_set(v_data_302_, 1, v___x_299_);
lean_ctor_set(v_data_302_, 2, v_tag_270_);
v___x_303_ = lean_unbox_float(v_fst_290_);
lean_dec(v_fst_290_);
lean_ctor_set_float(v_data_302_, sizeof(void*)*3, v___x_303_);
v___x_304_ = lean_unbox_float(v_snd_291_);
lean_dec(v_snd_291_);
lean_ctor_set_float(v_data_302_, sizeof(void*)*3 + 8, v___x_304_);
lean_ctor_set_uint8(v_data_302_, sizeof(void*)*3 + 16, v_collapsed_269_);
v___y_282_ = v_a_296_;
v___y_283_ = v___y_295_;
v_data_284_ = v_data_302_;
goto v___jp_281_;
}
}
v___jp_305_:
{
lean_object* v_ref_306_; lean_object* v___x_307_; 
v_ref_306_ = lean_ctor_get(v___y_276_, 2);
lean_inc(v___y_277_);
lean_inc_ref(v___y_276_);
lean_inc(v_fst_279_);
v___x_307_ = lean_apply_4(v_msg_274_, v_fst_279_, v___y_276_, v___y_277_, lean_box(0));
if (lean_ptr_tag(v___x_307_) == 0)
{
lean_object* v_a_308_; 
v_a_308_ = lean_ctor_get(v___x_307_, 0);
lean_inc(v_a_308_);
lean_dec_ref_known(v___x_307_, 1);
v___y_295_ = v_ref_306_;
v_a_296_ = v_a_308_;
goto v___jp_294_;
}
else
{
lean_object* v___x_309_; 
lean_dec_ref_known(v___x_307_, 1);
v___x_309_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3___closed__1);
v___y_295_ = v_ref_306_;
v_a_296_ = v___x_309_;
goto v___jp_294_;
}
}
v___jp_310_:
{
if (v_clsEnabled_272_ == 0)
{
if (v___y_311_ == 0)
{
lean_object* v___x_312_; lean_object* v_traceState_313_; lean_object* v_env_314_; lean_object* v_nextMacroScope_315_; lean_object* v_ngen_316_; lean_object* v_auxDeclNGen_317_; lean_object* v_cache_318_; lean_object* v_recordedDeps_319_; lean_object* v_messages_320_; lean_object* v_infoState_321_; lean_object* v_snapshotTasks_322_; lean_object* v___x_324_; uint8_t v_isShared_325_; uint8_t v_isSharedCheck_342_; 
lean_dec(v_snd_291_);
lean_dec(v_fst_290_);
lean_dec_ref(v_msg_274_);
lean_dec_ref(v_tag_270_);
lean_dec(v_cls_268_);
v___x_312_ = lean_st_ref_take(v___y_277_);
v_traceState_313_ = lean_ctor_get(v___x_312_, 4);
v_env_314_ = lean_ctor_get(v___x_312_, 0);
v_nextMacroScope_315_ = lean_ctor_get(v___x_312_, 1);
v_ngen_316_ = lean_ctor_get(v___x_312_, 2);
v_auxDeclNGen_317_ = lean_ctor_get(v___x_312_, 3);
v_cache_318_ = lean_ctor_get(v___x_312_, 5);
v_recordedDeps_319_ = lean_ctor_get(v___x_312_, 6);
v_messages_320_ = lean_ctor_get(v___x_312_, 7);
v_infoState_321_ = lean_ctor_get(v___x_312_, 8);
v_snapshotTasks_322_ = lean_ctor_get(v___x_312_, 9);
v_isSharedCheck_342_ = !lean_is_exclusive(v___x_312_);
if (v_isSharedCheck_342_ == 0)
{
v___x_324_ = v___x_312_;
v_isShared_325_ = v_isSharedCheck_342_;
goto v_resetjp_323_;
}
else
{
lean_inc(v_snapshotTasks_322_);
lean_inc(v_infoState_321_);
lean_inc(v_messages_320_);
lean_inc(v_recordedDeps_319_);
lean_inc(v_cache_318_);
lean_inc(v_traceState_313_);
lean_inc(v_auxDeclNGen_317_);
lean_inc(v_ngen_316_);
lean_inc(v_nextMacroScope_315_);
lean_inc(v_env_314_);
lean_dec(v___x_312_);
v___x_324_ = lean_box(0);
v_isShared_325_ = v_isSharedCheck_342_;
goto v_resetjp_323_;
}
v_resetjp_323_:
{
uint64_t v_tid_326_; lean_object* v_traces_327_; lean_object* v___x_329_; uint8_t v_isShared_330_; uint8_t v_isSharedCheck_341_; 
v_tid_326_ = lean_ctor_get_uint64(v_traceState_313_, sizeof(void*)*1);
v_traces_327_ = lean_ctor_get(v_traceState_313_, 0);
v_isSharedCheck_341_ = !lean_is_exclusive(v_traceState_313_);
if (v_isSharedCheck_341_ == 0)
{
v___x_329_ = v_traceState_313_;
v_isShared_330_ = v_isSharedCheck_341_;
goto v_resetjp_328_;
}
else
{
lean_inc(v_traces_327_);
lean_dec(v_traceState_313_);
v___x_329_ = lean_box(0);
v_isShared_330_ = v_isSharedCheck_341_;
goto v_resetjp_328_;
}
v_resetjp_328_:
{
lean_object* v___x_331_; lean_object* v___x_333_; 
v___x_331_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_273_, v_traces_327_);
lean_dec_ref(v_traces_327_);
if (v_isShared_330_ == 0)
{
lean_ctor_set(v___x_329_, 0, v___x_331_);
v___x_333_ = v___x_329_;
goto v_reusejp_332_;
}
else
{
lean_object* v_reuseFailAlloc_340_; 
v_reuseFailAlloc_340_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_340_, 0, v___x_331_);
lean_ctor_set_uint64(v_reuseFailAlloc_340_, sizeof(void*)*1, v_tid_326_);
v___x_333_ = v_reuseFailAlloc_340_;
goto v_reusejp_332_;
}
v_reusejp_332_:
{
lean_object* v___x_335_; 
if (v_isShared_325_ == 0)
{
lean_ctor_set(v___x_324_, 4, v___x_333_);
v___x_335_ = v___x_324_;
goto v_reusejp_334_;
}
else
{
lean_object* v_reuseFailAlloc_339_; 
v_reuseFailAlloc_339_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_339_, 0, v_env_314_);
lean_ctor_set(v_reuseFailAlloc_339_, 1, v_nextMacroScope_315_);
lean_ctor_set(v_reuseFailAlloc_339_, 2, v_ngen_316_);
lean_ctor_set(v_reuseFailAlloc_339_, 3, v_auxDeclNGen_317_);
lean_ctor_set(v_reuseFailAlloc_339_, 4, v___x_333_);
lean_ctor_set(v_reuseFailAlloc_339_, 5, v_cache_318_);
lean_ctor_set(v_reuseFailAlloc_339_, 6, v_recordedDeps_319_);
lean_ctor_set(v_reuseFailAlloc_339_, 7, v_messages_320_);
lean_ctor_set(v_reuseFailAlloc_339_, 8, v_infoState_321_);
lean_ctor_set(v_reuseFailAlloc_339_, 9, v_snapshotTasks_322_);
v___x_335_ = v_reuseFailAlloc_339_;
goto v_reusejp_334_;
}
v_reusejp_334_:
{
lean_object* v___x_336_; lean_object* v___y_337_; uint8_t v___y_338_; 
v___x_336_ = lean_st_ref_put(v___y_277_, v___x_335_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__4___redArg(v_fst_279_);
v___y_337_ = _res.v0;
v___y_338_ = _res.v1;
}
lean_dec(v_fst_279_);
struct lean_results_1 _res = {v___y_337_, v___y_338_};
return _res;
}
}
}
}
}
else
{
goto v___jp_305_;
}
}
else
{
goto v___jp_305_;
}
}
v___jp_343_:
{
double v___x_345_; double v___x_346_; double v___x_347_; uint8_t v___x_348_; 
v___x_345_ = lean_unbox_float(v_snd_291_);
v___x_346_ = lean_unbox_float(v_fst_290_);
v___x_347_ = lean_float_sub(v___x_345_, v___x_346_);
v___x_348_ = lean_float_decLt(v___y_344_, v___x_347_);
v___y_311_ = v___x_348_;
goto v___jp_310_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3___boxed(lean_object* v_cls_359_, lean_object* v_collapsed_360_, lean_object* v_tag_361_, lean_object* v_opts_362_, lean_object* v_clsEnabled_363_, lean_object* v_oldTraces_364_, lean_object* v_msg_365_, lean_object* v_resStartStop_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_){
_start:
{
uint8_t v_collapsed_boxed_370_; uint8_t v_clsEnabled_boxed_371_; lean_object* v_res_372_; 
v_collapsed_boxed_370_ = lean_unbox(v_collapsed_360_);
v_clsEnabled_boxed_371_ = lean_unbox(v_clsEnabled_363_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3(v_cls_359_, v_collapsed_boxed_370_, v_tag_361_, v_opts_362_, v_clsEnabled_boxed_371_, v_oldTraces_364_, v_msg_365_, v_resStartStop_366_, v___y_367_, v___y_368_);
v_res_372_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_372_, 0, _res.v0);
}
lean_dec(v___y_368_);
lean_dec_ref(v___y_367_);
lean_dec_ref(v_opts_362_);
return v_res_372_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_executeReservedNameAction_spec__0(lean_object* v_name_373_, lean_object* v_as_374_, size_t v_i_375_, size_t v_stop_376_, lean_object* v___y_377_, lean_object* v___y_378_){
_start:
{
uint8_t v___x_380_; 
v___x_380_ = lean_usize_dec_eq(v_i_375_, v_stop_376_);
if (v___x_380_ == 0)
{
uint8_t v___x_381_; lean_object* v___x_4706__overap_382_; lean_object* v___x_383_; 
v___x_381_ = 1;
v___x_4706__overap_382_ = lean_array_uget_borrowed(v_as_374_, v_i_375_);
lean_inc(v___x_4706__overap_382_);
lean_inc(v___y_378_);
lean_inc_ref(v___y_377_);
lean_inc(v_name_373_);
v___x_383_ = lean_apply_4(v___x_4706__overap_382_, v_name_373_, v___y_377_, v___y_378_, lean_box(0));
if (lean_ptr_tag(v___x_383_) == 0)
{
lean_object* v_a_384_; uint8_t v___x_385_; 
v_a_384_ = lean_ctor_get(v___x_383_, 0);
lean_inc(v_a_384_);
lean_dec_ref_known(v___x_383_, 1);
v___x_385_ = lean_unbox(v_a_384_);
lean_dec(v_a_384_);
if (v___x_385_ == 0)
{
size_t v___x_386_; size_t v___x_387_; 
v___x_386_ = ((size_t)1ULL);
v___x_387_ = lean_usize_add(v_i_375_, v___x_386_);
v_i_375_ = v___x_387_;
goto _start;
}
else
{
uint8_t v_tag_390_; lean_object* v___x_391_; 
lean_dec(v_name_373_);
v_tag_390_ = 0;
v___x_391_ = lean_box(v___x_381_);
struct lean_results_1 _res = {v___x_391_, v_tag_390_};
return _res;
}
}
else
{
lean_dec(v_name_373_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_383_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_383_);
lean_dec_ref(v___x_383_);
return _res;
}
}
else
{
uint8_t v___x_392_; uint8_t v_tag_393_; lean_object* v___x_394_; 
lean_dec(v_name_373_);
v___x_392_ = 0;
v_tag_393_ = 0;
v___x_394_ = lean_box(v___x_392_);
struct lean_results_1 _res = {v___x_394_, v_tag_393_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_executeReservedNameAction_spec__0___boxed(lean_object* v_name_395_, lean_object* v_as_396_, lean_object* v_i_397_, lean_object* v_stop_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_){
_start:
{
size_t v_i_boxed_402_; size_t v_stop_boxed_403_; lean_object* v_res_404_; 
v_i_boxed_402_ = lean_unbox_usize(v_i_397_);
lean_dec(v_i_397_);
v_stop_boxed_403_ = lean_unbox_usize(v_stop_398_);
lean_dec(v_stop_398_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_executeReservedNameAction_spec__0(v_name_395_, v_as_396_, v_i_boxed_402_, v_stop_boxed_403_, v___y_399_, v___y_400_);
v_res_404_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_404_, 0, _res.v0);
}
lean_dec(v___y_400_);
lean_dec_ref(v___y_399_);
lean_dec_ref(v_as_396_);
return v_res_404_;
}
}
static lean_object* _init_l_Lean_executeReservedNameAction___closed__5(void){
_start:
{
lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; 
v___x_412_ = ((lean_object*)(l_Lean_executeReservedNameAction___closed__1));
v___x_413_ = ((lean_object*)(l_Lean_executeReservedNameAction___closed__4));
v___x_414_ = l_Lean_Name_append(v___x_413_, v___x_412_);
return v___x_414_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_executeReservedNameAction(lean_object* v_name_415_, lean_object* v_a_416_, lean_object* v_a_417_){
_start:
{
lean_object* v_toCold_419_; lean_object* v_options_420_; lean_object* v_inheritedTraceOptions_421_; uint8_t v_hasTrace_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___y_426_; 
v_toCold_419_ = lean_ctor_get(v_a_416_, 0);
v_options_420_ = lean_ctor_get(v_toCold_419_, 2);
v_inheritedTraceOptions_421_ = lean_ctor_get(v_toCold_419_, 11);
v_hasTrace_422_ = lean_ctor_get_uint8(v_options_420_, sizeof(void*)*1);
v___x_423_ = l___private_Lean_ReservedNameAction_0__Lean_reservedNameActionsRef;
v___x_424_ = lean_box(0);
if (v_hasTrace_422_ == 0)
{
lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; uint8_t v___x_433_; 
v___x_430_ = lean_st_ref_get(v___x_423_);
v___x_431_ = lean_unsigned_to_nat(0u);
v___x_432_ = lean_array_get_size(v___x_430_);
v___x_433_ = lean_nat_dec_lt(v___x_431_, v___x_432_);
if (v___x_433_ == 0)
{
uint8_t v_tag_434_; 
lean_dec(v___x_430_);
lean_dec(v_name_415_);
v_tag_434_ = 0;
struct lean_results_1 _res = {v___x_424_, v_tag_434_};
return _res;
}
else
{
if (v___x_433_ == 0)
{
uint8_t v_tag_435_; 
lean_dec(v___x_430_);
lean_dec(v_name_415_);
v_tag_435_ = 0;
struct lean_results_1 _res = {v___x_424_, v_tag_435_};
return _res;
}
else
{
size_t v___x_436_; size_t v___x_437_; lean_object* v___x_438_; 
v___x_436_ = ((size_t)0ULL);
v___x_437_ = lean_usize_of_nat(v___x_432_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_executeReservedNameAction_spec__0(v_name_415_, v___x_430_, v___x_436_, v___x_437_, v_a_416_, v_a_417_);
v___x_438_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_438_, 0, _res.v0);
}
lean_dec(v___x_430_);
v___y_426_ = v___x_438_;
goto v___jp_425_;
}
}
}
else
{
lean_object* v___f_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; uint8_t v___x_443_; lean_object* v___y_445_; lean_object* v___y_446_; lean_object* v_a_447_; lean_object* v___y_460_; lean_object* v___y_461_; uint8_t v_a_462_; lean_object* v___y_466_; lean_object* v___y_467_; lean_object* v_a_468_; lean_object* v___y_478_; lean_object* v___y_479_; uint8_t v_a_480_; 
lean_inc(v_name_415_);
v___f_439_ = lean_alloc_closure((void*)(l_Lean_executeReservedNameAction___lam__0___boxed), 5, 1);
lean_closure_set(v___f_439_, 0, v_name_415_);
v___x_440_ = ((lean_object*)(l_Lean_executeReservedNameAction___closed__1));
v___x_441_ = ((lean_object*)(l_Lean_executeReservedNameAction___closed__2));
v___x_442_ = lean_obj_once(&l_Lean_executeReservedNameAction___closed__5, &l_Lean_executeReservedNameAction___closed__5_once, _init_l_Lean_executeReservedNameAction___closed__5);
v___x_443_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_421_, v_options_420_, v___x_442_);
if (v___x_443_ == 0)
{
lean_object* v___x_510_; uint8_t v___x_511_; 
v___x_510_ = l_Lean_trace_profiler;
v___x_511_ = l_Lean_Option_get___at___00Lean_executeReservedNameAction_spec__2(v_options_420_, v___x_510_);
if (v___x_511_ == 0)
{
lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; uint8_t v___x_515_; 
lean_dec_ref(v___f_439_);
v___x_512_ = lean_st_ref_get(v___x_423_);
v___x_513_ = lean_unsigned_to_nat(0u);
v___x_514_ = lean_array_get_size(v___x_512_);
v___x_515_ = lean_nat_dec_lt(v___x_513_, v___x_514_);
if (v___x_515_ == 0)
{
uint8_t v_tag_516_; 
lean_dec(v___x_512_);
lean_dec(v_name_415_);
v_tag_516_ = 0;
struct lean_results_1 _res = {v___x_424_, v_tag_516_};
return _res;
}
else
{
if (v___x_515_ == 0)
{
uint8_t v_tag_517_; 
lean_dec(v___x_512_);
lean_dec(v_name_415_);
v_tag_517_ = 0;
struct lean_results_1 _res = {v___x_424_, v_tag_517_};
return _res;
}
else
{
size_t v___x_518_; size_t v___x_519_; lean_object* v___x_520_; 
v___x_518_ = ((size_t)0ULL);
v___x_519_ = lean_usize_of_nat(v___x_514_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_executeReservedNameAction_spec__0(v_name_415_, v___x_512_, v___x_518_, v___x_519_, v_a_416_, v_a_417_);
v___x_520_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_520_, 0, _res.v0);
}
lean_dec(v___x_512_);
v___y_426_ = v___x_520_;
goto v___jp_425_;
}
}
}
else
{
goto v___jp_483_;
}
}
else
{
goto v___jp_483_;
}
v___jp_444_:
{
lean_object* v___x_448_; double v___x_449_; double v___x_450_; double v___x_451_; double v___x_452_; double v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; 
v___x_448_ = lean_io_mono_nanos_now();
v___x_449_ = lean_float_of_nat(v___y_445_);
lean_dec(v___y_445_);
v___x_450_ = lean_float_of_bits(4741671816366391296ULL);
v___x_451_ = lean_float_div(v___x_449_, v___x_450_);
v___x_452_ = lean_float_of_nat(v___x_448_);
lean_dec(v___x_448_);
v___x_453_ = lean_float_div(v___x_452_, v___x_450_);
v___x_454_ = lean_box_float(v___x_451_);
v___x_455_ = lean_box_float(v___x_453_);
v___x_456_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_456_, 0, v___x_454_);
lean_ctor_set(v___x_456_, 1, v___x_455_);
v___x_457_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_457_, 0, v_a_447_);
lean_ctor_set(v___x_457_, 1, v___x_456_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3(v___x_440_, v_hasTrace_422_, v___x_441_, v_options_420_, v___x_443_, v___y_446_, v___f_439_, v___x_457_, v_a_416_, v_a_417_);
v___x_458_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_458_, 0, _res.v0);
}
v___y_426_ = v___x_458_;
goto v___jp_425_;
}
v___jp_459_:
{
lean_object* v___x_463_; lean_object* v___x_464_; 
v___x_463_ = lean_box(v_a_462_);
v___x_464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_464_, 0, v___x_463_);
v___y_445_ = v___y_460_;
v___y_446_ = v___y_461_;
v_a_447_ = v___x_464_;
goto v___jp_444_;
}
v___jp_465_:
{
lean_object* v___x_469_; double v___x_470_; double v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; 
v___x_469_ = lean_io_get_num_heartbeats();
v___x_470_ = lean_float_of_nat(v___y_467_);
lean_dec(v___y_467_);
v___x_471_ = lean_float_of_nat(v___x_469_);
lean_dec(v___x_469_);
v___x_472_ = lean_box_float(v___x_470_);
v___x_473_ = lean_box_float(v___x_471_);
v___x_474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_474_, 0, v___x_472_);
lean_ctor_set(v___x_474_, 1, v___x_473_);
v___x_475_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_475_, 0, v_a_468_);
lean_ctor_set(v___x_475_, 1, v___x_474_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3(v___x_440_, v_hasTrace_422_, v___x_441_, v_options_420_, v___x_443_, v___y_466_, v___f_439_, v___x_475_, v_a_416_, v_a_417_);
v___x_476_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_476_, 0, _res.v0);
}
v___y_426_ = v___x_476_;
goto v___jp_425_;
}
v___jp_477_:
{
lean_object* v___x_481_; lean_object* v___x_482_; 
v___x_481_ = lean_box(v_a_480_);
v___x_482_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_482_, 0, v___x_481_);
v___y_466_ = v___y_478_;
v___y_467_ = v___y_479_;
v_a_468_ = v___x_482_;
goto v___jp_465_;
}
v___jp_483_:
{
lean_object* v___y_484_; uint8_t v___y_485_; lean_object* v___x_486_; uint8_t v___x_487_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_executeReservedNameAction_spec__1___redArg(v_a_417_);
v___y_484_ = _res.v0;
v___y_485_ = _res.v1;
}
v___x_486_ = l_Lean_trace_profiler_useHeartbeats;
v___x_487_ = l_Lean_Option_get___at___00Lean_executeReservedNameAction_spec__2(v_options_420_, v___x_486_);
if (v___x_487_ == 0)
{
lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; uint8_t v___x_492_; 
v___x_488_ = lean_io_mono_nanos_now();
v___x_489_ = lean_st_ref_get(v___x_423_);
v___x_490_ = lean_unsigned_to_nat(0u);
v___x_491_ = lean_array_get_size(v___x_489_);
v___x_492_ = lean_nat_dec_lt(v___x_490_, v___x_491_);
if (v___x_492_ == 0)
{
lean_dec(v___x_489_);
lean_dec(v_name_415_);
v___y_460_ = v___x_488_;
v___y_461_ = v___y_484_;
v_a_462_ = v___x_492_;
goto v___jp_459_;
}
else
{
if (v___x_492_ == 0)
{
lean_dec(v___x_489_);
lean_dec(v_name_415_);
v___y_460_ = v___x_488_;
v___y_461_ = v___y_484_;
v_a_462_ = v___x_492_;
goto v___jp_459_;
}
else
{
size_t v___x_493_; size_t v___x_494_; lean_object* v___y_495_; uint8_t v___y_496_; 
v___x_493_ = ((size_t)0ULL);
v___x_494_ = lean_usize_of_nat(v___x_491_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_executeReservedNameAction_spec__0(v_name_415_, v___x_489_, v___x_493_, v___x_494_, v_a_416_, v_a_417_);
v___y_495_ = _res.v0;
v___y_496_ = _res.v1;
}
lean_dec(v___x_489_);
if (v___y_496_ == 0)
{
uint8_t v___x_497_; 
v___x_497_ = lean_unbox(v___y_495_);
lean_dec(v___y_495_);
v___y_460_ = v___x_488_;
v___y_461_ = v___y_484_;
v_a_462_ = v___x_497_;
goto v___jp_459_;
}
else
{
lean_object* v___x_498_; 
v___x_498_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_498_, 0, v___y_495_);
v___y_445_ = v___x_488_;
v___y_446_ = v___y_484_;
v_a_447_ = v___x_498_;
goto v___jp_444_;
}
}
}
}
else
{
lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; uint8_t v___x_503_; 
v___x_499_ = lean_io_get_num_heartbeats();
v___x_500_ = lean_st_ref_get(v___x_423_);
v___x_501_ = lean_unsigned_to_nat(0u);
v___x_502_ = lean_array_get_size(v___x_500_);
v___x_503_ = lean_nat_dec_lt(v___x_501_, v___x_502_);
if (v___x_503_ == 0)
{
lean_dec(v___x_500_);
lean_dec(v_name_415_);
v___y_478_ = v___y_484_;
v___y_479_ = v___x_499_;
v_a_480_ = v___x_503_;
goto v___jp_477_;
}
else
{
if (v___x_503_ == 0)
{
lean_dec(v___x_500_);
lean_dec(v_name_415_);
v___y_478_ = v___y_484_;
v___y_479_ = v___x_499_;
v_a_480_ = v___x_503_;
goto v___jp_477_;
}
else
{
size_t v___x_504_; size_t v___x_505_; lean_object* v___y_506_; uint8_t v___y_507_; 
v___x_504_ = ((size_t)0ULL);
v___x_505_ = lean_usize_of_nat(v___x_502_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_executeReservedNameAction_spec__0(v_name_415_, v___x_500_, v___x_504_, v___x_505_, v_a_416_, v_a_417_);
v___y_506_ = _res.v0;
v___y_507_ = _res.v1;
}
lean_dec(v___x_500_);
if (v___y_507_ == 0)
{
uint8_t v___x_508_; 
v___x_508_ = lean_unbox(v___y_506_);
lean_dec(v___y_506_);
v___y_478_ = v___y_484_;
v___y_479_ = v___x_499_;
v_a_480_ = v___x_508_;
goto v___jp_477_;
}
else
{
lean_object* v___x_509_; 
v___x_509_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_509_, 0, v___y_506_);
v___y_466_ = v___y_484_;
v___y_467_ = v___x_499_;
v_a_468_ = v___x_509_;
goto v___jp_465_;
}
}
}
}
}
}
v___jp_425_:
{
if (lean_ptr_tag(v___y_426_) == 0)
{
uint8_t v_tag_427_; 
lean_dec_ref_known(v___y_426_, 1);
v_tag_427_ = 0;
struct lean_results_1 _res = {v___x_424_, v_tag_427_};
return _res;
}
else
{
lean_object* v_a_428_; uint8_t v_tag_429_; 
v_a_428_ = lean_ctor_get(v___y_426_, 0);
lean_inc(v_a_428_);
lean_dec_ref_known(v___y_426_, 1);
v_tag_429_ = 1;
struct lean_results_1 _res = {v_a_428_, v_tag_429_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_executeReservedNameAction___boxed(lean_object* v_name_521_, lean_object* v_a_522_, lean_object* v_a_523_, lean_object* v_a_524_){
_start:
{
lean_object* v_res_525_; 
{
struct lean_results_1 _res = l_Lean_executeReservedNameAction(v_name_521_, v_a_522_, v_a_523_);
v_res_525_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_525_, 0, _res.v0);
}
lean_dec(v_a_523_);
lean_dec_ref(v_a_522_);
return v_res_525_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__4(lean_object* v_00_u03b1_526_, lean_object* v_x_527_, lean_object* v___y_528_, lean_object* v___y_529_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__4___redArg(v_x_527_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__4___boxed(lean_object* v_00_u03b1_533_, lean_object* v_x_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v___y_537_){
_start:
{
lean_object* v_res_538_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__4(v_00_u03b1_533_, v_x_534_, v___y_535_, v___y_536_);
v_res_538_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_538_, 0, _res.v0);
}
lean_dec(v___y_536_);
lean_dec_ref(v___y_535_);
lean_dec_ref(v_x_534_);
return v_res_538_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0(uint8_t v_suppressElabErrors_546_, lean_object* v_x_547_){
_start:
{
if (lean_obj_tag(v_x_547_) == 1)
{
lean_object* v_pre_548_; 
v_pre_548_ = lean_ctor_get(v_x_547_, 0);
switch(lean_obj_tag(v_pre_548_))
{
case 1:
{
lean_object* v_pre_549_; 
v_pre_549_ = lean_ctor_get(v_pre_548_, 0);
switch(lean_obj_tag(v_pre_549_))
{
case 0:
{
lean_object* v_str_550_; lean_object* v_str_551_; lean_object* v___x_552_; uint8_t v___x_553_; 
v_str_550_ = lean_ctor_get(v_x_547_, 1);
v_str_551_ = lean_ctor_get(v_pre_548_, 1);
v___x_552_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___closed__0));
v___x_553_ = lean_string_dec_eq(v_str_551_, v___x_552_);
if (v___x_553_ == 0)
{
lean_object* v___x_554_; uint8_t v___x_555_; 
v___x_554_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___closed__1));
v___x_555_ = lean_string_dec_eq(v_str_551_, v___x_554_);
if (v___x_555_ == 0)
{
return v___x_555_;
}
else
{
lean_object* v___x_556_; uint8_t v___x_557_; 
v___x_556_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___closed__2));
v___x_557_ = lean_string_dec_eq(v_str_550_, v___x_556_);
if (v___x_557_ == 0)
{
return v___x_557_;
}
else
{
return v_suppressElabErrors_546_;
}
}
}
else
{
lean_object* v___x_558_; uint8_t v___x_559_; 
v___x_558_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___closed__3));
v___x_559_ = lean_string_dec_eq(v_str_550_, v___x_558_);
if (v___x_559_ == 0)
{
return v___x_559_;
}
else
{
return v_suppressElabErrors_546_;
}
}
}
case 1:
{
lean_object* v_pre_560_; 
v_pre_560_ = lean_ctor_get(v_pre_549_, 0);
if (lean_obj_tag(v_pre_560_) == 0)
{
lean_object* v_str_561_; lean_object* v_str_562_; lean_object* v_str_563_; lean_object* v___x_564_; uint8_t v___x_565_; 
v_str_561_ = lean_ctor_get(v_x_547_, 1);
v_str_562_ = lean_ctor_get(v_pre_548_, 1);
v_str_563_ = lean_ctor_get(v_pre_549_, 1);
v___x_564_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___closed__4));
v___x_565_ = lean_string_dec_eq(v_str_563_, v___x_564_);
if (v___x_565_ == 0)
{
return v___x_565_;
}
else
{
lean_object* v___x_566_; uint8_t v___x_567_; 
v___x_566_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___closed__5));
v___x_567_ = lean_string_dec_eq(v_str_562_, v___x_566_);
if (v___x_567_ == 0)
{
return v___x_567_;
}
else
{
lean_object* v___x_568_; uint8_t v___x_569_; 
v___x_568_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___closed__6));
v___x_569_ = lean_string_dec_eq(v_str_561_, v___x_568_);
if (v___x_569_ == 0)
{
return v___x_569_;
}
else
{
return v_suppressElabErrors_546_;
}
}
}
}
else
{
uint8_t v___x_570_; 
v___x_570_ = 0;
return v___x_570_;
}
}
default: 
{
uint8_t v___x_571_; 
v___x_571_ = 0;
return v___x_571_;
}
}
}
case 0:
{
lean_object* v_str_572_; lean_object* v___x_573_; uint8_t v___x_574_; 
v_str_572_ = lean_ctor_get(v_x_547_, 1);
v___x_573_ = ((lean_object*)(l_Lean_executeReservedNameAction___closed__3));
v___x_574_ = lean_string_dec_eq(v_str_572_, v___x_573_);
if (v___x_574_ == 0)
{
return v___x_574_;
}
else
{
return v_suppressElabErrors_546_;
}
}
default: 
{
uint8_t v___x_575_; 
v___x_575_ = 0;
return v___x_575_;
}
}
}
else
{
uint8_t v___x_576_; 
v___x_576_ = 0;
return v___x_576_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___boxed(lean_object* v_suppressElabErrors_577_, lean_object* v_x_578_){
_start:
{
uint8_t v_suppressElabErrors_boxed_579_; uint8_t v_res_580_; lean_object* v_r_581_; 
v_suppressElabErrors_boxed_579_ = lean_unbox(v_suppressElabErrors_577_);
v_res_580_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0(v_suppressElabErrors_boxed_579_, v_x_578_);
lean_dec(v_x_578_);
v_r_581_ = lean_box(v_res_580_);
return v_r_581_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1(lean_object* v_ref_582_, lean_object* v_msgData_583_, uint8_t v_severity_584_, uint8_t v_isSilent_585_, lean_object* v___y_586_, lean_object* v___y_587_){
_start:
{
lean_object* v___y_590_; lean_object* v___y_591_; lean_object* v___y_592_; lean_object* v___y_593_; lean_object* v___y_594_; uint8_t v___y_595_; uint8_t v___y_596_; lean_object* v_toCold_597_; lean_object* v___y_598_; lean_object* v___y_627_; lean_object* v___y_628_; lean_object* v___y_629_; lean_object* v___y_630_; uint8_t v___y_631_; uint8_t v___y_632_; uint8_t v___y_633_; lean_object* v___y_634_; lean_object* v___y_648_; uint8_t v___y_649_; lean_object* v___y_650_; lean_object* v___y_651_; uint8_t v___y_652_; uint8_t v___y_653_; lean_object* v___y_654_; uint8_t v___y_658_; uint8_t v___y_659_; uint8_t v___x_669_; uint8_t v___y_671_; uint8_t v___x_677_; 
v___x_669_ = 2;
v___x_677_ = l_Lean_instBEqMessageSeverity_beq(v_severity_584_, v___x_669_);
if (v___x_677_ == 0)
{
v___y_671_ = v___x_677_;
goto v___jp_670_;
}
else
{
uint8_t v___x_678_; 
lean_inc_ref(v_msgData_583_);
v___x_678_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_583_);
if (v___x_678_ == 0)
{
v___y_671_ = v___x_678_;
goto v___jp_670_;
}
else
{
lean_object* v___x_679_; uint8_t v_tag_680_; 
lean_dec_ref(v_msgData_583_);
v___x_679_ = lean_box(0);
v_tag_680_ = 0;
struct lean_results_1 _res = {v___x_679_, v_tag_680_};
return _res;
}
}
v___jp_589_:
{
lean_object* v_currNamespace_599_; lean_object* v_openDecls_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v_env_605_; lean_object* v_nextMacroScope_606_; lean_object* v_ngen_607_; lean_object* v_auxDeclNGen_608_; lean_object* v_traceState_609_; lean_object* v_cache_610_; lean_object* v_recordedDeps_611_; lean_object* v_messages_612_; lean_object* v_infoState_613_; lean_object* v_snapshotTasks_614_; lean_object* v___x_616_; uint8_t v_isShared_617_; uint8_t v_isSharedCheck_625_; 
v_currNamespace_599_ = lean_ctor_get(v_toCold_597_, 4);
v_openDecls_600_ = lean_ctor_get(v_toCold_597_, 5);
lean_inc(v_openDecls_600_);
lean_inc(v_currNamespace_599_);
v___x_601_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_601_, 0, v_currNamespace_599_);
lean_ctor_set(v___x_601_, 1, v_openDecls_600_);
v___x_602_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_602_, 0, v___x_601_);
lean_ctor_set(v___x_602_, 1, v___y_594_);
lean_inc_ref(v___y_590_);
lean_inc_ref(v___y_593_);
v___x_603_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_603_, 0, v___y_593_);
lean_ctor_set(v___x_603_, 1, v___y_591_);
lean_ctor_set(v___x_603_, 2, v___y_592_);
lean_ctor_set(v___x_603_, 3, v___y_590_);
lean_ctor_set(v___x_603_, 4, v___x_602_);
lean_ctor_set_uint8(v___x_603_, sizeof(void*)*5, v___y_596_);
lean_ctor_set_uint8(v___x_603_, sizeof(void*)*5 + 1, v___y_595_);
lean_ctor_set_uint8(v___x_603_, sizeof(void*)*5 + 2, v_isSilent_585_);
v___x_604_ = lean_st_ref_take(v___y_598_);
v_env_605_ = lean_ctor_get(v___x_604_, 0);
v_nextMacroScope_606_ = lean_ctor_get(v___x_604_, 1);
v_ngen_607_ = lean_ctor_get(v___x_604_, 2);
v_auxDeclNGen_608_ = lean_ctor_get(v___x_604_, 3);
v_traceState_609_ = lean_ctor_get(v___x_604_, 4);
v_cache_610_ = lean_ctor_get(v___x_604_, 5);
v_recordedDeps_611_ = lean_ctor_get(v___x_604_, 6);
v_messages_612_ = lean_ctor_get(v___x_604_, 7);
v_infoState_613_ = lean_ctor_get(v___x_604_, 8);
v_snapshotTasks_614_ = lean_ctor_get(v___x_604_, 9);
v_isSharedCheck_625_ = !lean_is_exclusive(v___x_604_);
if (v_isSharedCheck_625_ == 0)
{
v___x_616_ = v___x_604_;
v_isShared_617_ = v_isSharedCheck_625_;
goto v_resetjp_615_;
}
else
{
lean_inc(v_snapshotTasks_614_);
lean_inc(v_infoState_613_);
lean_inc(v_messages_612_);
lean_inc(v_recordedDeps_611_);
lean_inc(v_cache_610_);
lean_inc(v_traceState_609_);
lean_inc(v_auxDeclNGen_608_);
lean_inc(v_ngen_607_);
lean_inc(v_nextMacroScope_606_);
lean_inc(v_env_605_);
lean_dec(v___x_604_);
v___x_616_ = lean_box(0);
v_isShared_617_ = v_isSharedCheck_625_;
goto v_resetjp_615_;
}
v_resetjp_615_:
{
lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_621_; 
v___x_618_ = lean_box(0);
v___x_619_ = l_Lean_MessageLog_add(v___x_603_, v_messages_612_);
if (v_isShared_617_ == 0)
{
lean_ctor_set(v___x_616_, 7, v___x_619_);
v___x_621_ = v___x_616_;
goto v_reusejp_620_;
}
else
{
lean_object* v_reuseFailAlloc_624_; 
v_reuseFailAlloc_624_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_624_, 0, v_env_605_);
lean_ctor_set(v_reuseFailAlloc_624_, 1, v_nextMacroScope_606_);
lean_ctor_set(v_reuseFailAlloc_624_, 2, v_ngen_607_);
lean_ctor_set(v_reuseFailAlloc_624_, 3, v_auxDeclNGen_608_);
lean_ctor_set(v_reuseFailAlloc_624_, 4, v_traceState_609_);
lean_ctor_set(v_reuseFailAlloc_624_, 5, v_cache_610_);
lean_ctor_set(v_reuseFailAlloc_624_, 6, v_recordedDeps_611_);
lean_ctor_set(v_reuseFailAlloc_624_, 7, v___x_619_);
lean_ctor_set(v_reuseFailAlloc_624_, 8, v_infoState_613_);
lean_ctor_set(v_reuseFailAlloc_624_, 9, v_snapshotTasks_614_);
v___x_621_ = v_reuseFailAlloc_624_;
goto v_reusejp_620_;
}
v_reusejp_620_:
{
lean_object* v___x_622_; uint8_t v_tag_623_; 
v___x_622_ = lean_st_ref_put(v___y_598_, v___x_621_);
v_tag_623_ = 0;
struct lean_results_1 _res = {v___x_618_, v_tag_623_};
return _res;
}
}
}
v___jp_626_:
{
lean_object* v_fileName_635_; lean_object* v_fileMap_636_; lean_object* v___x_637_; lean_object* v___y_638_; uint8_t v___y_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; 
v_fileName_635_ = lean_ctor_get(v___y_630_, 0);
v_fileMap_636_ = lean_ctor_get(v___y_630_, 1);
v___x_637_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_583_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5(v___x_637_, v___y_586_, v___y_587_);
v___y_638_ = _res.v0;
v___y_639_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_636_, 2);
v___x_640_ = l_Lean_FileMap_toPosition(v_fileMap_636_, v___y_629_);
lean_dec(v___y_629_);
v___x_641_ = l_Lean_FileMap_toPosition(v_fileMap_636_, v___y_634_);
lean_dec(v___y_634_);
v___x_642_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_642_, 0, v___x_641_);
v___x_643_ = ((lean_object*)(l_Lean_executeReservedNameAction___closed__2));
if (v___y_631_ == 0)
{
lean_dec_ref(v___y_628_);
v___y_590_ = v___x_643_;
v___y_591_ = v___x_640_;
v___y_592_ = v___x_642_;
v___y_593_ = v_fileName_635_;
v___y_594_ = v___y_638_;
v___y_595_ = v___y_632_;
v___y_596_ = v___y_633_;
v_toCold_597_ = v___y_627_;
v___y_598_ = v___y_587_;
goto v___jp_589_;
}
else
{
uint8_t v___x_644_; 
lean_inc(v___y_638_);
v___x_644_ = l_Lean_MessageData_hasTag(v___y_628_, v___y_638_);
if (v___x_644_ == 0)
{
lean_object* v___x_645_; uint8_t v_tag_646_; 
lean_dec_ref_known(v___x_642_, 1);
lean_dec_ref(v___x_640_);
lean_dec(v___y_638_);
v___x_645_ = lean_box(0);
v_tag_646_ = 0;
struct lean_results_1 _res = {v___x_645_, v_tag_646_};
return _res;
}
else
{
v___y_590_ = v___x_643_;
v___y_591_ = v___x_640_;
v___y_592_ = v___x_642_;
v___y_593_ = v_fileName_635_;
v___y_594_ = v___y_638_;
v___y_595_ = v___y_632_;
v___y_596_ = v___y_633_;
v_toCold_597_ = v___y_627_;
v___y_598_ = v___y_587_;
goto v___jp_589_;
}
}
}
v___jp_647_:
{
lean_object* v___x_655_; 
v___x_655_ = l_Lean_Syntax_getTailPos_x3f(v___y_651_, v___y_653_);
lean_dec(v___y_651_);
if (!lean_is_scalar(v___x_655_))
{
lean_object* v_val_656_; 
v_val_656_ = lean_ctor_get(v___x_655_, 0);
lean_inc(v_val_656_);
lean_dec_ref_known(v___x_655_, 1);
v___y_627_ = v___y_648_;
v___y_628_ = v___y_650_;
v___y_629_ = v___y_654_;
v___y_630_ = v___y_648_;
v___y_631_ = v___y_649_;
v___y_632_ = v___y_652_;
v___y_633_ = v___y_653_;
v___y_634_ = v_val_656_;
goto v___jp_626_;
}
else
{
lean_inc(v___y_654_);
v___y_627_ = v___y_648_;
v___y_628_ = v___y_650_;
v___y_629_ = v___y_654_;
v___y_630_ = v___y_648_;
v___y_631_ = v___y_649_;
v___y_632_ = v___y_652_;
v___y_633_ = v___y_653_;
v___y_634_ = v___y_654_;
goto v___jp_626_;
}
}
v___jp_657_:
{
lean_object* v_toCold_660_; lean_object* v_ref_661_; uint8_t v_suppressElabErrors_662_; lean_object* v___x_663_; lean_object* v___f_664_; lean_object* v_ref_665_; lean_object* v___x_666_; 
v_toCold_660_ = lean_ctor_get(v___y_586_, 0);
v_ref_661_ = lean_ctor_get(v___y_586_, 2);
v_suppressElabErrors_662_ = lean_ctor_get_uint8(v___y_586_, sizeof(void*)*3 + 2);
v___x_663_ = lean_box(v_suppressElabErrors_662_);
v___f_664_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___lam__0___boxed), 2, 1);
lean_closure_set(v___f_664_, 0, v___x_663_);
v_ref_665_ = l_Lean_replaceRef(v_ref_582_, v_ref_661_);
v___x_666_ = l_Lean_Syntax_getPos_x3f(v_ref_665_, v___y_658_);
if (!lean_is_scalar(v___x_666_))
{
lean_object* v_val_668_; 
v_val_668_ = lean_ctor_get(v___x_666_, 0);
lean_inc(v_val_668_);
lean_dec_ref_known(v___x_666_, 1);
v___y_648_ = v_toCold_660_;
v___y_649_ = v_suppressElabErrors_662_;
v___y_650_ = v___f_664_;
v___y_651_ = v_ref_665_;
v___y_652_ = v___y_659_;
v___y_653_ = v___y_658_;
v___y_654_ = v_val_668_;
goto v___jp_647_;
}
else
{
lean_object* v___x_667_; 
v___x_667_ = lean_unsigned_to_nat(0u);
v___y_648_ = v_toCold_660_;
v___y_649_ = v_suppressElabErrors_662_;
v___y_650_ = v___f_664_;
v___y_651_ = v_ref_665_;
v___y_652_ = v___y_659_;
v___y_653_ = v___y_658_;
v___y_654_ = v___x_667_;
goto v___jp_647_;
}
}
v___jp_670_:
{
uint8_t v___x_672_; uint8_t v___x_673_; 
v___x_672_ = 1;
v___x_673_ = l_Lean_instBEqMessageSeverity_beq(v_severity_584_, v___x_672_);
if (v___x_673_ == 0)
{
v___y_658_ = v___y_671_;
v___y_659_ = v_severity_584_;
goto v___jp_657_;
}
else
{
lean_object* v___x_674_; lean_object* v___x_675_; uint8_t v___x_676_; 
v___x_674_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_586_);
v___x_675_ = l_Lean_warningAsError;
v___x_676_ = l_Lean_Option_get___at___00Lean_executeReservedNameAction_spec__2(v___x_674_, v___x_675_);
lean_dec_ref(v___x_674_);
if (v___x_676_ == 0)
{
v___y_658_ = v___y_671_;
v___y_659_ = v_severity_584_;
goto v___jp_657_;
}
else
{
v___y_658_ = v___y_671_;
v___y_659_ = v___x_669_;
goto v___jp_657_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1___boxed(lean_object* v_ref_681_, lean_object* v_msgData_682_, lean_object* v_severity_683_, lean_object* v_isSilent_684_, lean_object* v___y_685_, lean_object* v___y_686_, lean_object* v___y_687_){
_start:
{
uint8_t v_severity_boxed_688_; uint8_t v_isSilent_boxed_689_; lean_object* v_res_690_; 
v_severity_boxed_688_ = lean_unbox(v_severity_683_);
v_isSilent_boxed_689_ = lean_unbox(v_isSilent_684_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1(v_ref_681_, v_msgData_682_, v_severity_boxed_688_, v_isSilent_boxed_689_, v___y_685_, v___y_686_);
v_res_690_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_690_, 0, _res.v0);
}
lean_dec(v___y_686_);
lean_dec_ref(v___y_685_);
lean_dec(v_ref_681_);
return v_res_690_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0(lean_object* v_msgData_691_, uint8_t v_severity_692_, uint8_t v_isSilent_693_, lean_object* v___y_694_, lean_object* v___y_695_){
_start:
{
lean_object* v_ref_697_; 
v_ref_697_ = lean_ctor_get(v___y_694_, 2);
return l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0_spec__1(v_ref_697_, v_msgData_691_, v_severity_692_, v_isSilent_693_, v___y_694_, v___y_695_);
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0___boxed(lean_object* v_msgData_700_, lean_object* v_severity_701_, lean_object* v_isSilent_702_, lean_object* v___y_703_, lean_object* v___y_704_, lean_object* v___y_705_){
_start:
{
uint8_t v_severity_boxed_706_; uint8_t v_isSilent_boxed_707_; lean_object* v_res_708_; 
v_severity_boxed_706_ = lean_unbox(v_severity_701_);
v_isSilent_boxed_707_ = lean_unbox(v_isSilent_702_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0(v_msgData_700_, v_severity_boxed_706_, v_isSilent_boxed_707_, v___y_703_, v___y_704_);
v_res_708_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_708_, 0, _res.v0);
}
lean_dec(v___y_704_);
lean_dec_ref(v___y_703_);
return v_res_708_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logError___at___00Lean_realizeGlobalName_spec__0(lean_object* v_msgData_709_, lean_object* v___y_710_, lean_object* v___y_711_){
_start:
{
uint8_t v___x_713_; uint8_t v___x_714_; 
v___x_713_ = 2;
v___x_714_ = 0;
return l_Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0(v_msgData_709_, v___x_713_, v___x_714_, v___y_710_, v___y_711_);
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_realizeGlobalName_spec__0___boxed(lean_object* v_msgData_717_, lean_object* v___y_718_, lean_object* v___y_719_, lean_object* v___y_720_){
_start:
{
lean_object* v_res_721_; 
{
struct lean_results_1 _res = l_Lean_logError___at___00Lean_realizeGlobalName_spec__0(v_msgData_717_, v___y_718_, v___y_719_);
v_res_721_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_721_, 0, _res.v0);
}
lean_dec(v___y_719_);
lean_dec_ref(v___y_718_);
return v_res_721_;
}
}
static lean_object* _init_l_List_filterAuxM___at___00Lean_realizeGlobalName_spec__2___closed__1(void){
_start:
{
lean_object* v___x_723_; lean_object* v___x_724_; 
v___x_723_ = ((lean_object*)(l_List_filterAuxM___at___00Lean_realizeGlobalName_spec__2___closed__0));
v___x_724_ = l_Lean_stringToMessageData(v___x_723_);
return v___x_724_;
}
}
static lean_object* _init_l_List_filterAuxM___at___00Lean_realizeGlobalName_spec__2___closed__3(void){
_start:
{
lean_object* v___x_726_; lean_object* v___x_727_; 
v___x_726_ = ((lean_object*)(l_List_filterAuxM___at___00Lean_realizeGlobalName_spec__2___closed__2));
v___x_727_ = l_Lean_stringToMessageData(v___x_726_);
return v___x_727_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00Lean_realizeGlobalName_spec__2(lean_object* v_id_728_, lean_object* v_x_729_, lean_object* v_x_730_, lean_object* v___y_731_, lean_object* v___y_732_){
_start:
{
if (!lean_is_scalar(v_x_729_))
{
lean_object* v_head_735_; lean_object* v_tail_736_; lean_object* v___x_738_; uint8_t v_isShared_739_; uint8_t v_isSharedCheck_782_; 
v_head_735_ = lean_ctor_get(v_x_729_, 0);
v_tail_736_ = lean_ctor_get(v_x_729_, 1);
v_isSharedCheck_782_ = !lean_is_exclusive(v_x_729_);
if (v_isSharedCheck_782_ == 0)
{
v___x_738_ = v_x_729_;
v_isShared_739_ = v_isSharedCheck_782_;
goto v_resetjp_737_;
}
else
{
lean_inc(v_tail_736_);
lean_inc(v_head_735_);
lean_dec(v_x_729_);
v___x_738_ = lean_box(0);
v_isShared_739_ = v_isSharedCheck_782_;
goto v_resetjp_737_;
}
v_resetjp_737_:
{
uint8_t v_a_747_; lean_object* v_fst_750_; uint8_t v___x_751_; lean_object* v___x_752_; uint8_t v___y_754_; lean_object* v_env_775_; uint8_t v___x_776_; 
v_fst_750_ = lean_ctor_get(v_head_735_, 0);
v___x_751_ = 1;
v___x_752_ = lean_st_ref_get(v___y_732_);
v_env_775_ = lean_ctor_get(v___x_752_, 0);
lean_inc_ref(v_env_775_);
lean_dec(v___x_752_);
v___x_776_ = l_Lean_Environment_contains(v_env_775_, v_fst_750_, v___x_751_);
if (v___x_776_ == 0)
{
uint8_t v_isExporting_777_; 
v_isExporting_777_ = lean_ctor_get_uint8(v_env_775_, sizeof(void*)*13);
if (v_isExporting_777_ == 0)
{
lean_dec_ref(v_env_775_);
v___y_754_ = v___x_776_;
goto v___jp_753_;
}
else
{
lean_object* v___x_778_; uint8_t v___x_779_; 
v___x_778_ = l_Lean_Environment_setExporting(v_env_775_, v___x_776_);
v___x_779_ = l_Lean_Environment_isImportedConst(v___x_778_, v_fst_750_);
lean_dec_ref(v___x_778_);
if (v___x_779_ == 0)
{
v___y_754_ = v___x_779_;
goto v___jp_753_;
}
else
{
lean_del_object(v___x_738_);
lean_dec(v_head_735_);
v_x_729_ = v_tail_736_;
goto _start;
}
}
}
else
{
lean_dec_ref(v_env_775_);
goto v___jp_740_;
}
v___jp_740_:
{
lean_object* v___x_742_; 
if (v_isShared_739_ == 0)
{
lean_ctor_set(v___x_738_, 1, v_x_730_);
v___x_742_ = v___x_738_;
goto v_reusejp_741_;
}
else
{
lean_object* v_reuseFailAlloc_745_; 
v_reuseFailAlloc_745_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_745_, 0, v_head_735_);
lean_ctor_set(v_reuseFailAlloc_745_, 1, v_x_730_);
v___x_742_ = v_reuseFailAlloc_745_;
goto v_reusejp_741_;
}
v_reusejp_741_:
{
v_x_729_ = v_tail_736_;
v_x_730_ = v___x_742_;
goto _start;
}
}
v___jp_746_:
{
if (v_a_747_ == 0)
{
lean_del_object(v___x_738_);
lean_dec(v_head_735_);
v_x_729_ = v_tail_736_;
goto _start;
}
else
{
goto v___jp_740_;
}
}
v___jp_753_:
{
lean_object* v___y_755_; uint8_t v___y_756_; 
lean_inc(v_fst_750_);
{
struct lean_results_1 _res = l_Lean_executeReservedNameAction(v_fst_750_, v___y_731_, v___y_732_);
v___y_755_ = _res.v0;
v___y_756_ = _res.v1;
}
if (v___y_756_ == 0)
{
lean_object* v___x_757_; lean_object* v_env_758_; uint8_t v___x_759_; 
lean_dec(v___y_755_);
v___x_757_ = lean_st_ref_get(v___y_732_);
v_env_758_ = lean_ctor_get(v___x_757_, 0);
lean_inc_ref(v_env_758_);
lean_dec(v___x_757_);
v___x_759_ = l_Lean_Environment_containsOnBranch(v_env_758_, v_fst_750_);
lean_dec_ref(v_env_758_);
v_a_747_ = v___x_759_;
goto v___jp_746_;
}
else
{
uint8_t v___x_760_; 
v___x_760_ = l_Lean_Exception_isInterrupt(v___y_755_);
if (v___x_760_ == 0)
{
uint8_t v___x_761_; 
lean_inc(v___y_755_);
v___x_761_ = l_Lean_Exception_isRuntime(v___y_755_);
if (v___x_761_ == 0)
{
lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___y_770_; uint8_t v___y_771_; 
v___x_762_ = lean_obj_once(&l_List_filterAuxM___at___00Lean_realizeGlobalName_spec__2___closed__1, &l_List_filterAuxM___at___00Lean_realizeGlobalName_spec__2___closed__1_once, _init_l_List_filterAuxM___at___00Lean_realizeGlobalName_spec__2___closed__1);
lean_inc(v_id_728_);
v___x_763_ = l_Lean_MessageData_ofName(v_id_728_);
v___x_764_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_764_, 0, v___x_762_);
lean_ctor_set(v___x_764_, 1, v___x_763_);
v___x_765_ = lean_obj_once(&l_List_filterAuxM___at___00Lean_realizeGlobalName_spec__2___closed__3, &l_List_filterAuxM___at___00Lean_realizeGlobalName_spec__2___closed__3_once, _init_l_List_filterAuxM___at___00Lean_realizeGlobalName_spec__2___closed__3);
v___x_766_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_766_, 0, v___x_764_);
lean_ctor_set(v___x_766_, 1, v___x_765_);
v___x_767_ = l_Lean_Exception_toMessageData(v___y_755_);
lean_dec(v___y_755_);
v___x_768_ = l_Lean_indentD(v___x_767_);
v___x_769_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_769_, 0, v___x_766_);
lean_ctor_set(v___x_769_, 1, v___x_768_);
{
struct lean_results_1 _res = l_Lean_logError___at___00Lean_realizeGlobalName_spec__0(v___x_769_, v___y_731_, v___y_732_);
v___y_770_ = _res.v0;
v___y_771_ = _res.v1;
}
if (v___y_771_ == 0)
{
lean_dec(v___y_770_);
v_a_747_ = v___y_754_;
goto v___jp_746_;
}
else
{
uint8_t v_tag_772_; 
lean_del_object(v___x_738_);
lean_dec(v_tail_736_);
lean_dec(v_head_735_);
lean_dec(v_x_730_);
lean_dec(v_id_728_);
v_tag_772_ = 1;
struct lean_results_1 _res = {v___y_770_, v_tag_772_};
return _res;
}
}
else
{
uint8_t v_tag_773_; 
lean_del_object(v___x_738_);
lean_dec(v_tail_736_);
lean_dec(v_head_735_);
lean_dec(v_x_730_);
lean_dec(v_id_728_);
v_tag_773_ = 1;
struct lean_results_1 _res = {v___y_755_, v_tag_773_};
return _res;
}
}
else
{
uint8_t v_tag_774_; 
lean_del_object(v___x_738_);
lean_dec(v_tail_736_);
lean_dec(v_head_735_);
lean_dec(v_x_730_);
lean_dec(v_id_728_);
v_tag_774_ = 1;
struct lean_results_1 _res = {v___y_755_, v_tag_774_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_734_; 
lean_dec(v_id_728_);
v_tag_734_ = 0;
struct lean_results_1 _res = {v_x_730_, v_tag_734_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Lean_realizeGlobalName_spec__2___boxed(lean_object* v_id_783_, lean_object* v_x_784_, lean_object* v_x_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_){
_start:
{
lean_object* v_res_789_; 
{
struct lean_results_1 _res = l_List_filterAuxM___at___00Lean_realizeGlobalName_spec__2(v_id_783_, v_x_784_, v_x_785_, v___y_786_, v___y_787_);
v_res_789_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_789_, 0, _res.v0);
}
lean_dec(v___y_787_);
lean_dec_ref(v___y_786_);
return v_res_789_;
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__2(lean_object* v_x_790_){
_start:
{
if (!lean_is_scalar(v_x_790_))
{
lean_object* v_head_792_; lean_object* v_tail_793_; lean_object* v_fst_794_; uint8_t v___x_795_; 
v_head_792_ = lean_ctor_get(v_x_790_, 0);
v_tail_793_ = lean_ctor_get(v_x_790_, 1);
v_fst_794_ = lean_ctor_get(v_head_792_, 0);
v___x_795_ = l_Lean_isPrivateName(v_fst_794_);
if (v___x_795_ == 0)
{
v_x_790_ = v_tail_793_;
goto _start;
}
else
{
lean_object* v___x_797_; 
lean_inc(v_head_792_);
v___x_797_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_797_, 0, v_head_792_);
return v___x_797_;
}
}
else
{
lean_object* v___x_791_; 
v___x_791_ = lean_box(0);
return v___x_791_;
}
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__2___boxed(lean_object* v_x_798_){
_start:
{
lean_object* v_res_799_; 
v_res_799_ = l_List_find_x3f___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__2(v_x_798_);
lean_dec(v_x_798_);
return v_res_799_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3_spec__6(lean_object* v_msgData_800_, lean_object* v___y_801_, lean_object* v___y_802_){
_start:
{
uint8_t v___x_804_; uint8_t v___x_805_; 
v___x_804_ = 1;
v___x_805_ = 0;
return l_Lean_log___at___00Lean_logError___at___00Lean_realizeGlobalName_spec__0_spec__0(v_msgData_800_, v___x_804_, v___x_805_, v___y_801_, v___y_802_);
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3_spec__6___boxed(lean_object* v_msgData_808_, lean_object* v___y_809_, lean_object* v___y_810_, lean_object* v___y_811_){
_start:
{
lean_object* v_res_812_; 
{
struct lean_results_1 _res = l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3_spec__6(v_msgData_808_, v___y_809_, v___y_810_);
v_res_812_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_812_, 0, _res.v0);
}
lean_dec(v___y_810_);
lean_dec_ref(v___y_809_);
return v_res_812_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3_spec__5___redArg(lean_object* v_opt_813_, lean_object* v___y_814_){
_start:
{
lean_object* v___x_816_; uint8_t v___x_817_; uint8_t v_tag_818_; lean_object* v___x_819_; 
v___x_816_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_814_);
v___x_817_ = l_Lean_Option_get___at___00Lean_executeReservedNameAction_spec__2(v___x_816_, v_opt_813_);
lean_dec_ref(v___x_816_);
v_tag_818_ = 0;
v___x_819_ = lean_box(v___x_817_);
struct lean_results_1 _res = {v___x_819_, v_tag_818_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3_spec__5___redArg___boxed(lean_object* v_opt_820_, lean_object* v___y_821_, lean_object* v___y_822_){
_start:
{
lean_object* v_res_823_; 
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3_spec__5___redArg(v_opt_820_, v___y_821_);
v_res_823_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_823_, 0, _res.v0);
}
lean_dec_ref(v___y_821_);
lean_dec_ref(v_opt_820_);
return v_res_823_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3___closed__1(void){
_start:
{
lean_object* v___x_825_; lean_object* v___x_826_; 
v___x_825_ = ((lean_object*)(l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3___closed__0));
v___x_826_ = l_Lean_stringToMessageData(v___x_825_);
return v___x_826_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3___closed__3(void){
_start:
{
lean_object* v___x_828_; lean_object* v___x_829_; 
v___x_828_ = ((lean_object*)(l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3___closed__2));
v___x_829_ = l_Lean_stringToMessageData(v___x_828_);
return v___x_829_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3(lean_object* v_id_830_, lean_object* v___y_831_, lean_object* v___y_832_){
_start:
{
lean_object* v___x_834_; lean_object* v_env_835_; lean_object* v___x_836_; lean_object* v___y_837_; uint8_t v___y_838_; uint8_t v_isExporting_842_; 
v___x_834_ = lean_st_ref_get(v___y_832_);
v_env_835_ = lean_ctor_get(v___x_834_, 0);
lean_inc_ref(v_env_835_);
lean_dec(v___x_834_);
v___x_836_ = l_Lean_ResolveName_backward_privateInPublic_warn;
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3_spec__5___redArg(v___x_836_, v___y_831_);
v___y_837_ = _res.v0;
v___y_838_ = _res.v1;
}
v_isExporting_842_ = lean_ctor_get_uint8(v_env_835_, sizeof(void*)*13);
lean_dec_ref(v_env_835_);
if (v_isExporting_842_ == 0)
{
lean_dec(v___y_837_);
lean_dec(v_id_830_);
goto v___jp_839_;
}
else
{
uint8_t v___x_843_; 
v___x_843_ = l_Lean_isPrivateName(v_id_830_);
if (v___x_843_ == 0)
{
lean_dec(v___y_837_);
lean_dec(v_id_830_);
goto v___jp_839_;
}
else
{
uint8_t v___x_844_; 
v___x_844_ = lean_unbox(v___y_837_);
lean_dec(v___y_837_);
if (v___x_844_ == 0)
{
lean_dec(v_id_830_);
goto v___jp_839_;
}
else
{
lean_object* v___x_845_; uint8_t v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; 
v___x_845_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3___closed__1, &l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3___closed__1_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3___closed__1);
v___x_846_ = 0;
v___x_847_ = l_Lean_MessageData_ofConstName(v_id_830_, v___x_846_);
v___x_848_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_848_, 0, v___x_845_);
lean_ctor_set(v___x_848_, 1, v___x_847_);
v___x_849_ = lean_obj_once(&l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3___closed__3, &l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3___closed__3_once, _init_l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3___closed__3);
v___x_850_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_850_, 0, v___x_848_);
lean_ctor_set(v___x_850_, 1, v___x_849_);
return l_Lean_logWarning___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3_spec__6(v___x_850_, v___y_831_, v___y_832_);
}
}
}
v___jp_839_:
{
lean_object* v___x_840_; uint8_t v_tag_841_; 
v___x_840_ = lean_box(0);
v_tag_841_ = 0;
struct lean_results_1 _res = {v___x_840_, v_tag_841_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3___boxed(lean_object* v_id_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_){
_start:
{
lean_object* v_res_857_; 
{
struct lean_results_1 _res = l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3(v_id_853_, v___y_854_, v___y_855_);
v_res_857_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_857_, 0, _res.v0);
}
lean_dec(v___y_855_);
lean_dec_ref(v___y_854_);
return v_res_857_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1(lean_object* v_id_858_, uint8_t v_enableLog_859_, lean_object* v___y_860_, lean_object* v___y_861_){
_start:
{
lean_object* v___x_863_; lean_object* v_toCold_864_; lean_object* v_env_865_; lean_object* v_currNamespace_866_; lean_object* v_openDecls_867_; lean_object* v___x_868_; lean_object* v_res_869_; lean_object* v___x_870_; 
v___x_863_ = lean_st_ref_get(v___y_861_);
v_toCold_864_ = lean_ctor_get(v___y_860_, 0);
v_env_865_ = lean_ctor_get(v___x_863_, 0);
lean_inc_ref(v_env_865_);
lean_dec(v___x_863_);
v_currNamespace_866_ = lean_ctor_get(v_toCold_864_, 4);
v_openDecls_867_ = lean_ctor_get(v_toCold_864_, 5);
v___x_868_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_860_);
lean_inc(v_openDecls_867_);
lean_inc(v_currNamespace_866_);
v_res_869_ = l_Lean_ResolveName_resolveGlobalName(v_env_865_, v___x_868_, v_currNamespace_866_, v_openDecls_867_, v_id_858_);
lean_dec_ref(v___x_868_);
lean_dec_ref(v_env_865_);
v___x_870_ = lean_st_ref_get(v___y_861_);
if (v_enableLog_859_ == 0)
{
uint8_t v_tag_871_; 
lean_dec(v___x_870_);
v_tag_871_ = 0;
struct lean_results_1 _res = {v_res_869_, v_tag_871_};
return _res;
}
else
{
lean_object* v_env_872_; uint8_t v_isExporting_873_; 
v_env_872_ = lean_ctor_get(v___x_870_, 0);
lean_inc_ref(v_env_872_);
lean_dec(v___x_870_);
v_isExporting_873_ = lean_ctor_get_uint8(v_env_872_, sizeof(void*)*13);
lean_dec_ref(v_env_872_);
if (v_isExporting_873_ == 0)
{
uint8_t v_tag_874_; 
v_tag_874_ = 0;
struct lean_results_1 _res = {v_res_869_, v_tag_874_};
return _res;
}
else
{
lean_object* v___x_875_; 
v___x_875_ = l_List_find_x3f___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__2(v_res_869_);
if (lean_obj_tag(v___x_875_) == 1)
{
lean_object* v_val_876_; lean_object* v_fst_877_; lean_object* v___y_878_; uint8_t v___y_879_; 
v_val_876_ = lean_ctor_get(v___x_875_, 0);
lean_inc(v_val_876_);
lean_dec_ref_known(v___x_875_, 1);
v_fst_877_ = lean_ctor_get(v_val_876_, 0);
lean_inc(v_fst_877_);
lean_dec(v_val_876_);
{
struct lean_results_1 _res = l_Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3(v_fst_877_, v___y_860_, v___y_861_);
v___y_878_ = _res.v0;
v___y_879_ = _res.v1;
}
if (v___y_879_ == 0)
{
uint8_t v_tag_880_; 
lean_dec(v___y_878_);
v_tag_880_ = 0;
struct lean_results_1 _res = {v_res_869_, v_tag_880_};
return _res;
}
else
{
uint8_t v_tag_881_; 
lean_dec(v_res_869_);
v_tag_881_ = 1;
struct lean_results_1 _res = {v___y_878_, v_tag_881_};
return _res;
}
}
else
{
uint8_t v_tag_882_; 
lean_dec(v___x_875_);
v_tag_882_ = 0;
struct lean_results_1 _res = {v_res_869_, v_tag_882_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1___boxed(lean_object* v_id_883_, lean_object* v_enableLog_884_, lean_object* v___y_885_, lean_object* v___y_886_, lean_object* v___y_887_){
_start:
{
uint8_t v_enableLog_boxed_888_; lean_object* v_res_889_; 
v_enableLog_boxed_888_ = lean_unbox(v_enableLog_884_);
{
struct lean_results_1 _res = l_Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1(v_id_883_, v_enableLog_boxed_888_, v___y_885_, v___y_886_);
v_res_889_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_889_, 0, _res.v0);
}
lean_dec(v___y_886_);
lean_dec_ref(v___y_885_);
return v_res_889_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_realizeGlobalName(lean_object* v_id_890_, lean_object* v_a_891_, lean_object* v_a_892_){
_start:
{
uint8_t v___x_894_; lean_object* v___y_895_; uint8_t v___y_896_; 
v___x_894_ = 1;
lean_inc(v_id_890_);
{
struct lean_results_1 _res = l_Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1(v_id_890_, v___x_894_, v_a_891_, v_a_892_);
v___y_895_ = _res.v0;
v___y_896_ = _res.v1;
}
if (v___y_896_ == 0)
{
lean_object* v___x_897_; lean_object* v___y_898_; uint8_t v___y_899_; 
v___x_897_ = lean_box(0);
{
struct lean_results_1 _res = l_List_filterAuxM___at___00Lean_realizeGlobalName_spec__2(v_id_890_, v___y_895_, v___x_897_, v_a_891_, v_a_892_);
v___y_898_ = _res.v0;
v___y_899_ = _res.v1;
}
if (v___y_899_ == 0)
{
lean_object* v___x_900_; uint8_t v_tag_901_; 
v___x_900_ = l_List_reverse___redArg(v___y_898_);
v_tag_901_ = 0;
struct lean_results_1 _res = {v___x_900_, v_tag_901_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_898_, v___y_899_};
return _res;
}
}
else
{
lean_dec(v_id_890_);
struct lean_results_1 _res = {v___y_895_, v___y_896_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_realizeGlobalName___boxed(lean_object* v_id_902_, lean_object* v_a_903_, lean_object* v_a_904_, lean_object* v_a_905_){
_start:
{
lean_object* v_res_906_; 
{
struct lean_results_1 _res = l_Lean_realizeGlobalName(v_id_902_, v_a_903_, v_a_904_);
v_res_906_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_906_, 0, _res.v0);
}
lean_dec(v_a_904_);
lean_dec_ref(v_a_903_);
return v_res_906_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3_spec__5(lean_object* v_opt_907_, lean_object* v___y_908_, lean_object* v___y_909_){
_start:
{
return l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3_spec__5___redArg(v_opt_907_, v___y_908_);
}
}
LEAN_EXPORT lean_object* l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3_spec__5___boxed(lean_object* v_opt_913_, lean_object* v___y_914_, lean_object* v___y_915_, lean_object* v___y_916_){
_start:
{
lean_object* v_res_917_; 
{
struct lean_results_1 _res = l_Lean_Option_getM___at___00Lean_checkPrivateInPublic___at___00Lean_resolveGlobalName___at___00Lean_realizeGlobalName_spec__1_spec__3_spec__5(v_opt_913_, v___y_914_, v___y_915_);
v_res_917_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_917_, 0, _res.v0);
}
lean_dec(v___y_915_);
lean_dec_ref(v___y_914_);
lean_dec_ref(v_opt_913_);
return v_res_917_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__1(lean_object* v_a_918_, lean_object* v_a_919_){
_start:
{
if (!lean_is_scalar(v_a_918_))
{
lean_object* v_head_921_; lean_object* v_tail_922_; lean_object* v___x_924_; uint8_t v_isShared_925_; uint8_t v_isSharedCheck_931_; 
v_head_921_ = lean_ctor_get(v_a_918_, 0);
v_tail_922_ = lean_ctor_get(v_a_918_, 1);
v_isSharedCheck_931_ = !lean_is_exclusive(v_a_918_);
if (v_isSharedCheck_931_ == 0)
{
v___x_924_ = v_a_918_;
v_isShared_925_ = v_isSharedCheck_931_;
goto v_resetjp_923_;
}
else
{
lean_inc(v_tail_922_);
lean_inc(v_head_921_);
lean_dec(v_a_918_);
v___x_924_ = lean_box(0);
v_isShared_925_ = v_isSharedCheck_931_;
goto v_resetjp_923_;
}
v_resetjp_923_:
{
lean_object* v_fst_926_; lean_object* v___x_928_; 
v_fst_926_ = lean_ctor_get(v_head_921_, 0);
lean_inc(v_fst_926_);
lean_dec(v_head_921_);
if (v_isShared_925_ == 0)
{
lean_ctor_set(v___x_924_, 1, v_a_919_);
lean_ctor_set(v___x_924_, 0, v_fst_926_);
v___x_928_ = v___x_924_;
goto v_reusejp_927_;
}
else
{
lean_object* v_reuseFailAlloc_930_; 
v_reuseFailAlloc_930_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_930_, 0, v_fst_926_);
lean_ctor_set(v_reuseFailAlloc_930_, 1, v_a_919_);
v___x_928_ = v_reuseFailAlloc_930_;
goto v_reusejp_927_;
}
v_reusejp_927_:
{
v_a_918_ = v_tail_922_;
v_a_919_ = v___x_928_;
goto _start;
}
}
}
else
{
lean_object* v___x_920_; 
v___x_920_ = l_List_reverse___redArg(v_a_919_);
return v___x_920_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__5_spec__7___redArg(lean_object* v_msg_932_, lean_object* v___y_933_, lean_object* v___y_934_){
_start:
{
lean_object* v_ref_936_; lean_object* v___y_937_; uint8_t v___y_938_; lean_object* v___x_939_; uint8_t v_tag_940_; 
v_ref_936_ = lean_ctor_get(v___y_933_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5(v_msg_932_, v___y_933_, v___y_934_);
v___y_937_ = _res.v0;
v___y_938_ = _res.v1;
}
lean_inc(v_ref_936_);
v___x_939_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_939_, 0, v_ref_936_);
lean_ctor_set(v___x_939_, 1, v___y_937_);
v_tag_940_ = 1;
struct lean_results_1 _res = {v___x_939_, v_tag_940_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__5_spec__7___redArg___boxed(lean_object* v_msg_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_){
_start:
{
lean_object* v_res_945_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__5_spec__7___redArg(v_msg_941_, v___y_942_, v___y_943_);
v_res_945_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_945_, 0, _res.v0);
}
lean_dec(v___y_943_);
lean_dec_ref(v___y_942_);
return v_res_945_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__5___redArg(lean_object* v_ref_946_, lean_object* v_msg_947_, lean_object* v___y_948_, lean_object* v___y_949_){
_start:
{
lean_object* v_toCold_951_; lean_object* v_currRecDepth_952_; lean_object* v_ref_953_; uint16_t v_optionFlags_954_; uint8_t v_suppressElabErrors_955_; uint8_t v_checkDeprecated_956_; uint8_t v_isRecordingDeps_957_; lean_object* v_ref_958_; lean_object* v___x_959_; lean_object* v___y_960_; uint8_t v___y_961_; 
v_toCold_951_ = lean_ctor_get(v___y_948_, 0);
v_currRecDepth_952_ = lean_ctor_get(v___y_948_, 1);
v_ref_953_ = lean_ctor_get(v___y_948_, 2);
v_optionFlags_954_ = lean_ctor_get_uint16(v___y_948_, sizeof(void*)*3);
v_suppressElabErrors_955_ = lean_ctor_get_uint8(v___y_948_, sizeof(void*)*3 + 2);
v_checkDeprecated_956_ = lean_ctor_get_uint8(v___y_948_, sizeof(void*)*3 + 3);
v_isRecordingDeps_957_ = lean_ctor_get_uint8(v___y_948_, sizeof(void*)*3 + 4);
v_ref_958_ = l_Lean_replaceRef(v_ref_946_, v_ref_953_);
lean_inc(v_currRecDepth_952_);
lean_inc_ref(v_toCold_951_);
v___x_959_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_959_, 0, v_toCold_951_);
lean_ctor_set(v___x_959_, 1, v_currRecDepth_952_);
lean_ctor_set(v___x_959_, 2, v_ref_958_);
lean_ctor_set_uint16(v___x_959_, sizeof(void*)*3, v_optionFlags_954_);
lean_ctor_set_uint8(v___x_959_, sizeof(void*)*3 + 2, v_suppressElabErrors_955_);
lean_ctor_set_uint8(v___x_959_, sizeof(void*)*3 + 3, v_checkDeprecated_956_);
lean_ctor_set_uint8(v___x_959_, sizeof(void*)*3 + 4, v_isRecordingDeps_957_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__5_spec__7___redArg(v_msg_947_, v___x_959_, v___y_949_);
v___y_960_ = _res.v0;
v___y_961_ = _res.v1;
}
lean_dec_ref_known(v___x_959_, 3);
struct lean_results_1 _res = {v___y_960_, v___y_961_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__5___redArg___boxed(lean_object* v_ref_962_, lean_object* v_msg_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_){
_start:
{
lean_object* v_res_967_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__5___redArg(v_ref_962_, v_msg_963_, v___y_964_, v___y_965_);
v_res_967_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_967_, 0, _res.v0);
}
lean_dec(v___y_965_);
lean_dec_ref(v___y_964_);
lean_dec(v_ref_962_);
return v_res_967_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_969_; lean_object* v___x_970_; 
v___x_969_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__0));
v___x_970_ = l_Lean_stringToMessageData(v___x_969_);
return v___x_970_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__3(void){
_start:
{
lean_object* v___x_972_; lean_object* v___x_973_; 
v___x_972_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__2));
v___x_973_ = l_Lean_stringToMessageData(v___x_972_);
return v___x_973_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__5(void){
_start:
{
lean_object* v___x_975_; lean_object* v___x_976_; 
v___x_975_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__4));
v___x_976_ = l_Lean_stringToMessageData(v___x_975_);
return v___x_976_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__7(void){
_start:
{
lean_object* v___x_978_; lean_object* v___x_979_; 
v___x_978_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__6));
v___x_979_ = l_Lean_stringToMessageData(v___x_978_);
return v___x_979_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__9(void){
_start:
{
lean_object* v___x_981_; lean_object* v___x_982_; 
v___x_981_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__8));
v___x_982_ = l_Lean_stringToMessageData(v___x_981_);
return v___x_982_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__11(void){
_start:
{
lean_object* v___x_984_; lean_object* v___x_985_; 
v___x_984_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__10));
v___x_985_ = l_Lean_stringToMessageData(v___x_984_);
return v___x_985_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__13(void){
_start:
{
lean_object* v___x_987_; lean_object* v___x_988_; 
v___x_987_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__12));
v___x_988_ = l_Lean_stringToMessageData(v___x_987_);
return v___x_988_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__15(void){
_start:
{
lean_object* v___x_990_; lean_object* v___x_991_; 
v___x_990_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__14));
v___x_991_ = l_Lean_stringToMessageData(v___x_990_);
return v___x_991_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__17(void){
_start:
{
lean_object* v___x_993_; lean_object* v___x_994_; 
v___x_993_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__16));
v___x_994_ = l_Lean_stringToMessageData(v___x_993_);
return v___x_994_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__19(void){
_start:
{
lean_object* v___x_996_; lean_object* v___x_997_; 
v___x_996_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__18));
v___x_997_ = l_Lean_stringToMessageData(v___x_996_);
return v___x_997_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__21(void){
_start:
{
lean_object* v___x_999_; lean_object* v___x_1000_; 
v___x_999_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__20));
v___x_1000_ = l_Lean_stringToMessageData(v___x_999_);
return v___x_1000_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg(lean_object* v_msg_1001_, lean_object* v_declHint_1002_, lean_object* v___y_1003_){
_start:
{
lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v_env_1007_; uint8_t v___x_1008_; 
v___x_1005_ = lean_box(0);
v___x_1006_ = lean_st_ref_get(v___y_1003_);
v_env_1007_ = lean_ctor_get(v___x_1006_, 0);
lean_inc_ref(v_env_1007_);
lean_dec(v___x_1006_);
v___x_1008_ = l_Lean_Name_isAnonymous(v_declHint_1002_);
if (v___x_1008_ == 0)
{
uint8_t v_isExporting_1009_; 
v_isExporting_1009_ = lean_ctor_get_uint8(v_env_1007_, sizeof(void*)*13);
if (v_isExporting_1009_ == 0)
{
uint8_t v_tag_1010_; 
lean_dec_ref(v_env_1007_);
lean_dec(v_declHint_1002_);
v_tag_1010_ = 0;
struct lean_results_1 _res = {v_msg_1001_, v_tag_1010_};
return _res;
}
else
{
lean_object* v___x_1011_; uint8_t v___x_1012_; 
lean_inc_ref(v_env_1007_);
v___x_1011_ = l_Lean_Environment_setExporting(v_env_1007_, v___x_1008_);
v___x_1012_ = l_Lean_Environment_contains(v___x_1011_, v_declHint_1002_, v_isExporting_1009_);
if (v___x_1012_ == 0)
{
uint8_t v_tag_1013_; 
lean_dec_ref(v___x_1011_);
lean_dec_ref(v_env_1007_);
lean_dec(v_declHint_1002_);
v_tag_1013_ = 0;
struct lean_results_1 _res = {v_msg_1001_, v_tag_1013_};
return _res;
}
else
{
lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v_c_1019_; lean_object* v___x_1020_; 
v___x_1014_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__2, &l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__2);
v___x_1015_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__5, &l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_executeReservedNameAction_spec__3_spec__3_spec__5___closed__5);
v___x_1016_ = l_Lean_Options_empty;
lean_inc_ref(v___x_1011_);
v___x_1017_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1017_, 0, v___x_1011_);
lean_ctor_set(v___x_1017_, 1, v___x_1014_);
lean_ctor_set(v___x_1017_, 2, v___x_1015_);
lean_ctor_set(v___x_1017_, 3, v___x_1016_);
lean_inc(v_declHint_1002_);
v___x_1018_ = l_Lean_MessageData_ofConstName(v_declHint_1002_, v___x_1008_);
v_c_1019_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_1019_, 0, v___x_1017_);
lean_ctor_set(v_c_1019_, 1, v___x_1018_);
v___x_1020_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_1011_, v_declHint_1002_);
lean_dec_ref(v___x_1011_);
if (!lean_is_scalar(v___x_1020_))
{
lean_object* v_val_1028_; lean_object* v___x_1029_; lean_object* v_modules_1030_; lean_object* v_moduleNames_1031_; lean_object* v_mod_1032_; uint8_t v___x_1045_; 
v_val_1028_ = lean_ctor_get(v___x_1020_, 0);
lean_inc(v_val_1028_);
lean_dec_ref_known(v___x_1020_, 1);
v___x_1029_ = l_Lean_Environment_header(v_env_1007_);
lean_dec_ref(v_env_1007_);
v_modules_1030_ = lean_ctor_get(v___x_1029_, 3);
lean_inc_ref(v_modules_1030_);
v_moduleNames_1031_ = lean_ctor_get(v___x_1029_, 4);
lean_inc_ref(v_moduleNames_1031_);
lean_dec_ref(v___x_1029_);
v_mod_1032_ = lean_array_get(v___x_1005_, v_moduleNames_1031_, v_val_1028_);
lean_dec_ref(v_moduleNames_1031_);
v___x_1045_ = l_Lean_isPrivateName(v_declHint_1002_);
lean_dec(v_declHint_1002_);
if (v___x_1045_ == 0)
{
lean_object* v___x_1046_; uint8_t v___x_1047_; 
v___x_1046_ = lean_array_get_size(v_modules_1030_);
v___x_1047_ = lean_nat_dec_lt(v_val_1028_, v___x_1046_);
if (v___x_1047_ == 0)
{
lean_dec_ref(v_modules_1030_);
lean_dec(v_val_1028_);
goto v___jp_1033_;
}
else
{
lean_object* v___x_1048_; lean_object* v_toImport_1049_; uint8_t v_isExported_1050_; 
v___x_1048_ = lean_array_fget(v_modules_1030_, v_val_1028_);
lean_dec(v_val_1028_);
lean_dec_ref(v_modules_1030_);
v_toImport_1049_ = lean_ctor_get(v___x_1048_, 0);
lean_inc_ref(v_toImport_1049_);
lean_dec(v___x_1048_);
v_isExported_1050_ = lean_ctor_get_uint8(v_toImport_1049_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1049_);
if (v_isExported_1050_ == 0)
{
goto v___jp_1033_;
}
else
{
lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; uint8_t v_tag_1064_; 
v___x_1051_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__11);
v___x_1052_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1052_, 0, v___x_1051_);
lean_ctor_set(v___x_1052_, 1, v_c_1019_);
v___x_1053_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__13);
v___x_1054_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1054_, 0, v___x_1052_);
lean_ctor_set(v___x_1054_, 1, v___x_1053_);
v___x_1055_ = l_Lean_MessageData_ofName(v_mod_1032_);
lean_inc_ref(v___x_1055_);
v___x_1056_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1056_, 0, v___x_1054_);
lean_ctor_set(v___x_1056_, 1, v___x_1055_);
v___x_1057_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__15);
v___x_1058_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1058_, 0, v___x_1056_);
lean_ctor_set(v___x_1058_, 1, v___x_1057_);
v___x_1059_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1059_, 0, v___x_1058_);
lean_ctor_set(v___x_1059_, 1, v___x_1055_);
v___x_1060_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__17);
v___x_1061_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1061_, 0, v___x_1059_);
lean_ctor_set(v___x_1061_, 1, v___x_1060_);
v___x_1062_ = l_Lean_MessageData_note(v___x_1061_);
v___x_1063_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1063_, 0, v_msg_1001_);
lean_ctor_set(v___x_1063_, 1, v___x_1062_);
v_tag_1064_ = 0;
struct lean_results_1 _res = {v___x_1063_, v_tag_1064_};
return _res;
}
}
}
else
{
lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; uint8_t v_tag_1075_; 
lean_dec_ref(v_modules_1030_);
lean_dec(v_val_1028_);
v___x_1065_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__1);
v___x_1066_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1066_, 0, v___x_1065_);
lean_ctor_set(v___x_1066_, 1, v_c_1019_);
v___x_1067_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__19);
v___x_1068_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1068_, 0, v___x_1066_);
lean_ctor_set(v___x_1068_, 1, v___x_1067_);
v___x_1069_ = l_Lean_MessageData_ofName(v_mod_1032_);
v___x_1070_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1070_, 0, v___x_1068_);
lean_ctor_set(v___x_1070_, 1, v___x_1069_);
v___x_1071_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__21);
v___x_1072_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1072_, 0, v___x_1070_);
lean_ctor_set(v___x_1072_, 1, v___x_1071_);
v___x_1073_ = l_Lean_MessageData_note(v___x_1072_);
v___x_1074_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1074_, 0, v_msg_1001_);
lean_ctor_set(v___x_1074_, 1, v___x_1073_);
v_tag_1075_ = 0;
struct lean_results_1 _res = {v___x_1074_, v_tag_1075_};
return _res;
}
v___jp_1033_:
{
lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; uint8_t v_tag_1044_; 
v___x_1034_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__5);
v___x_1035_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1035_, 0, v___x_1034_);
lean_ctor_set(v___x_1035_, 1, v_c_1019_);
v___x_1036_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__7);
v___x_1037_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1037_, 0, v___x_1035_);
lean_ctor_set(v___x_1037_, 1, v___x_1036_);
v___x_1038_ = l_Lean_MessageData_ofName(v_mod_1032_);
v___x_1039_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1039_, 0, v___x_1037_);
lean_ctor_set(v___x_1039_, 1, v___x_1038_);
v___x_1040_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__9);
v___x_1041_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1041_, 0, v___x_1039_);
lean_ctor_set(v___x_1041_, 1, v___x_1040_);
v___x_1042_ = l_Lean_MessageData_note(v___x_1041_);
v___x_1043_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1043_, 0, v_msg_1001_);
lean_ctor_set(v___x_1043_, 1, v___x_1042_);
v_tag_1044_ = 0;
struct lean_results_1 _res = {v___x_1043_, v_tag_1044_};
return _res;
}
}
else
{
lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; uint8_t v_tag_1027_; 
lean_dec_ref(v_env_1007_);
lean_dec(v_declHint_1002_);
v___x_1021_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__1);
v___x_1022_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1022_, 0, v___x_1021_);
lean_ctor_set(v___x_1022_, 1, v_c_1019_);
v___x_1023_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___closed__3);
v___x_1024_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1024_, 0, v___x_1022_);
lean_ctor_set(v___x_1024_, 1, v___x_1023_);
v___x_1025_ = l_Lean_MessageData_note(v___x_1024_);
v___x_1026_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1026_, 0, v_msg_1001_);
lean_ctor_set(v___x_1026_, 1, v___x_1025_);
v_tag_1027_ = 0;
struct lean_results_1 _res = {v___x_1026_, v_tag_1027_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1076_; 
lean_dec_ref(v_env_1007_);
lean_dec(v_declHint_1002_);
v_tag_1076_ = 0;
struct lean_results_1 _res = {v_msg_1001_, v_tag_1076_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg___boxed(lean_object* v_msg_1077_, lean_object* v_declHint_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_){
_start:
{
lean_object* v_res_1081_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg(v_msg_1077_, v_declHint_1078_, v___y_1079_);
v_res_1081_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1081_, 0, _res.v0);
}
lean_dec(v___y_1079_);
return v_res_1081_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4(lean_object* v_msg_1082_, lean_object* v_declHint_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_){
_start:
{
lean_object* v___y_1087_; uint8_t v___y_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; uint8_t v_tag_1091_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg(v_msg_1082_, v_declHint_1083_, v___y_1085_);
v___y_1087_ = _res.v0;
v___y_1088_ = _res.v1;
}
v___x_1089_ = l_Lean_unknownIdentifierMessageTag;
v___x_1090_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1090_, 0, v___x_1089_);
lean_ctor_set(v___x_1090_, 1, v___y_1087_);
v_tag_1091_ = 0;
struct lean_results_1 _res = {v___x_1090_, v_tag_1091_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4___boxed(lean_object* v_msg_1092_, lean_object* v_declHint_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_){
_start:
{
lean_object* v_res_1097_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4(v_msg_1092_, v_declHint_1093_, v___y_1094_, v___y_1095_);
v_res_1097_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1097_, 0, _res.v0);
}
lean_dec(v___y_1095_);
lean_dec_ref(v___y_1094_);
return v_res_1097_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3___redArg(lean_object* v_ref_1098_, lean_object* v_msg_1099_, lean_object* v_declHint_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_){
_start:
{
lean_object* v___y_1104_; uint8_t v___y_1105_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4(v_msg_1099_, v_declHint_1100_, v___y_1101_, v___y_1102_);
v___y_1104_ = _res.v0;
v___y_1105_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__5___redArg(v_ref_1098_, v___y_1104_, v___y_1101_, v___y_1102_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3___redArg___boxed(lean_object* v_ref_1108_, lean_object* v_msg_1109_, lean_object* v_declHint_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_){
_start:
{
lean_object* v_res_1114_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3___redArg(v_ref_1108_, v_msg_1109_, v_declHint_1110_, v___y_1111_, v___y_1112_);
v_res_1114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1114_, 0, _res.v0);
}
lean_dec(v___y_1112_);
lean_dec_ref(v___y_1111_);
lean_dec(v_ref_1108_);
return v_res_1114_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_1116_; lean_object* v___x_1117_; 
v___x_1116_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2___redArg___closed__0));
v___x_1117_ = l_Lean_stringToMessageData(v___x_1116_);
return v___x_1117_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2___redArg___closed__3(void){
_start:
{
lean_object* v___x_1119_; lean_object* v___x_1120_; 
v___x_1119_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2___redArg___closed__2));
v___x_1120_ = l_Lean_stringToMessageData(v___x_1119_);
return v___x_1120_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2___redArg(lean_object* v_ref_1121_, lean_object* v_constName_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_){
_start:
{
lean_object* v___x_1126_; uint8_t v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; 
v___x_1126_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2___redArg___closed__1);
v___x_1127_ = 0;
lean_inc(v_constName_1122_);
v___x_1128_ = l_Lean_MessageData_ofConstName(v_constName_1122_, v___x_1127_);
v___x_1129_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1129_, 0, v___x_1126_);
lean_ctor_set(v___x_1129_, 1, v___x_1128_);
v___x_1130_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2___redArg___closed__3);
v___x_1131_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1131_, 0, v___x_1129_);
lean_ctor_set(v___x_1131_, 1, v___x_1130_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3___redArg(v_ref_1121_, v___x_1131_, v_constName_1122_, v___y_1123_, v___y_1124_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2___redArg___boxed(lean_object* v_ref_1134_, lean_object* v_constName_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_){
_start:
{
lean_object* v_res_1139_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2___redArg(v_ref_1134_, v_constName_1135_, v___y_1136_, v___y_1137_);
v_res_1139_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1139_, 0, _res.v0);
}
lean_dec(v___y_1137_);
lean_dec_ref(v___y_1136_);
lean_dec(v_ref_1134_);
return v_res_1139_;
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__0(lean_object* v_a_1140_, lean_object* v_a_1141_){
_start:
{
if (!lean_is_scalar(v_a_1140_))
{
lean_object* v_head_1143_; lean_object* v_tail_1144_; lean_object* v___x_1146_; uint8_t v_isShared_1147_; uint8_t v_isSharedCheck_1155_; 
v_head_1143_ = lean_ctor_get(v_a_1140_, 0);
v_tail_1144_ = lean_ctor_get(v_a_1140_, 1);
v_isSharedCheck_1155_ = !lean_is_exclusive(v_a_1140_);
if (v_isSharedCheck_1155_ == 0)
{
v___x_1146_ = v_a_1140_;
v_isShared_1147_ = v_isSharedCheck_1155_;
goto v_resetjp_1145_;
}
else
{
lean_inc(v_tail_1144_);
lean_inc(v_head_1143_);
lean_dec(v_a_1140_);
v___x_1146_ = lean_box(0);
v_isShared_1147_ = v_isSharedCheck_1155_;
goto v_resetjp_1145_;
}
v_resetjp_1145_:
{
lean_object* v_snd_1148_; uint8_t v___x_1149_; 
v_snd_1148_ = lean_ctor_get(v_head_1143_, 1);
v___x_1149_ = l_List_isEmpty___redArg(v_snd_1148_);
if (v___x_1149_ == 0)
{
lean_del_object(v___x_1146_);
lean_dec(v_head_1143_);
v_a_1140_ = v_tail_1144_;
goto _start;
}
else
{
lean_object* v___x_1152_; 
if (v_isShared_1147_ == 0)
{
lean_ctor_set(v___x_1146_, 1, v_a_1141_);
v___x_1152_ = v___x_1146_;
goto v_reusejp_1151_;
}
else
{
lean_object* v_reuseFailAlloc_1154_; 
v_reuseFailAlloc_1154_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1154_, 0, v_head_1143_);
lean_ctor_set(v_reuseFailAlloc_1154_, 1, v_a_1141_);
v___x_1152_ = v_reuseFailAlloc_1154_;
goto v_reusejp_1151_;
}
v_reusejp_1151_:
{
v_a_1140_ = v_tail_1144_;
v_a_1141_ = v___x_1152_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_1142_; 
v___x_1142_ = l_List_reverse___redArg(v_a_1141_);
return v___x_1142_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0(lean_object* v_n_1156_, lean_object* v_cs_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_){
_start:
{
lean_object* v___x_1161_; lean_object* v_cs_1162_; uint8_t v___x_1166_; 
v___x_1161_ = lean_box(0);
v_cs_1162_ = l_List_filterTR_loop___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__0(v_cs_1157_, v___x_1161_);
v___x_1166_ = l_List_isEmpty___redArg(v_cs_1162_);
if (v___x_1166_ == 0)
{
lean_dec(v_n_1156_);
goto v___jp_1163_;
}
else
{
lean_object* v_ref_1167_; lean_object* v___y_1168_; uint8_t v___y_1169_; uint8_t v_tag_1170_; 
lean_dec(v_cs_1162_);
v_ref_1167_ = lean_ctor_get(v___y_1158_, 2);
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2___redArg(v_ref_1167_, v_n_1156_, v___y_1158_, v___y_1159_);
v___y_1168_ = _res.v0;
v___y_1169_ = _res.v1;
}
v_tag_1170_ = 1;
struct lean_results_1 _res = {v___y_1168_, v_tag_1170_};
return _res;
}
v___jp_1163_:
{
lean_object* v___x_1164_; uint8_t v_tag_1165_; 
v___x_1164_ = l_List_mapTR_loop___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__1(v_cs_1162_, v___x_1161_);
v_tag_1165_ = 0;
struct lean_results_1 _res = {v___x_1164_, v_tag_1165_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0___boxed(lean_object* v_n_1171_, lean_object* v_cs_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_){
_start:
{
lean_object* v_res_1176_; 
{
struct lean_results_1 _res = l_Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0(v_n_1171_, v_cs_1172_, v___y_1173_, v___y_1174_);
v_res_1176_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1176_, 0, _res.v0);
}
lean_dec(v___y_1174_);
lean_dec_ref(v___y_1173_);
return v_res_1176_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_realizeGlobalConstCore(lean_object* v_n_1177_, lean_object* v_a_1178_, lean_object* v_a_1179_){
_start:
{
lean_object* v___y_1181_; uint8_t v___y_1182_; 
lean_inc(v_n_1177_);
{
struct lean_results_1 _res = l_Lean_realizeGlobalName(v_n_1177_, v_a_1178_, v_a_1179_);
v___y_1181_ = _res.v0;
v___y_1182_ = _res.v1;
}
if (v___y_1182_ == 0)
{
return l_Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0(v_n_1177_, v___y_1181_, v_a_1178_, v_a_1179_);
}
else
{
uint8_t v_tag_1185_; 
lean_dec(v_n_1177_);
v_tag_1185_ = 1;
struct lean_results_1 _res = {v___y_1181_, v_tag_1185_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_realizeGlobalConstCore___boxed(lean_object* v_n_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_){
_start:
{
lean_object* v_res_1190_; 
{
struct lean_results_1 _res = l_Lean_realizeGlobalConstCore(v_n_1186_, v_a_1187_, v_a_1188_);
v_res_1190_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1190_, 0, _res.v0);
}
lean_dec(v_a_1188_);
lean_dec_ref(v_a_1187_);
return v_res_1190_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2(lean_object* v_00_u03b1_1191_, lean_object* v_ref_1192_, lean_object* v_constName_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2___redArg(v_ref_1192_, v_constName_1193_, v___y_1194_, v___y_1195_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2___boxed(lean_object* v_00_u03b1_1199_, lean_object* v_ref_1200_, lean_object* v_constName_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_){
_start:
{
lean_object* v_res_1205_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2(v_00_u03b1_1199_, v_ref_1200_, v_constName_1201_, v___y_1202_, v___y_1203_);
v_res_1205_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1205_, 0, _res.v0);
}
lean_dec(v___y_1203_);
lean_dec_ref(v___y_1202_);
lean_dec(v_ref_1200_);
return v_res_1205_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3(lean_object* v_00_u03b1_1206_, lean_object* v_ref_1207_, lean_object* v_msg_1208_, lean_object* v_declHint_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3___redArg(v_ref_1207_, v_msg_1208_, v_declHint_1209_, v___y_1210_, v___y_1211_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3___boxed(lean_object* v_00_u03b1_1215_, lean_object* v_ref_1216_, lean_object* v_msg_1217_, lean_object* v_declHint_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_){
_start:
{
lean_object* v_res_1222_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3(v_00_u03b1_1215_, v_ref_1216_, v_msg_1217_, v_declHint_1218_, v___y_1219_, v___y_1220_);
v_res_1222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1222_, 0, _res.v0);
}
lean_dec(v___y_1220_);
lean_dec_ref(v___y_1219_);
lean_dec(v_ref_1216_);
return v_res_1222_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5(lean_object* v_msg_1223_, lean_object* v_declHint_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___redArg(v_msg_1223_, v_declHint_1224_, v___y_1226_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5___boxed(lean_object* v_msg_1230_, lean_object* v_declHint_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_){
_start:
{
lean_object* v_res_1235_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__4_spec__5(v_msg_1230_, v_declHint_1231_, v___y_1232_, v___y_1233_);
v_res_1235_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1235_, 0, _res.v0);
}
lean_dec(v___y_1233_);
lean_dec_ref(v___y_1232_);
return v_res_1235_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__5(lean_object* v_00_u03b1_1236_, lean_object* v_ref_1237_, lean_object* v_msg_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__5___redArg(v_ref_1237_, v_msg_1238_, v___y_1239_, v___y_1240_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__5___boxed(lean_object* v_00_u03b1_1244_, lean_object* v_ref_1245_, lean_object* v_msg_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_){
_start:
{
lean_object* v_res_1250_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__5(v_00_u03b1_1244_, v_ref_1245_, v_msg_1246_, v___y_1247_, v___y_1248_);
v_res_1250_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1250_, 0, _res.v0);
}
lean_dec(v___y_1248_);
lean_dec_ref(v___y_1247_);
lean_dec(v_ref_1245_);
return v_res_1250_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__5_spec__7(lean_object* v_00_u03b1_1251_, lean_object* v_msg_1252_, lean_object* v___y_1253_, lean_object* v___y_1254_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__5_spec__7___redArg(v_msg_1252_, v___y_1253_, v___y_1254_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__5_spec__7___boxed(lean_object* v_00_u03b1_1258_, lean_object* v_msg_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_){
_start:
{
lean_object* v_res_1263_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__5_spec__7(v_00_u03b1_1258_, v_msg_1259_, v___y_1260_, v___y_1261_);
v_res_1263_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1263_, 0, _res.v0);
}
lean_dec(v___y_1261_);
lean_dec_ref(v___y_1260_);
return v_res_1263_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0_spec__1(lean_object* v_a_1264_, lean_object* v_a_1265_){
_start:
{
if (!lean_is_scalar(v_a_1264_))
{
lean_object* v_head_1267_; lean_object* v_tail_1268_; lean_object* v___x_1270_; uint8_t v_isShared_1271_; uint8_t v_isSharedCheck_1277_; 
v_head_1267_ = lean_ctor_get(v_a_1264_, 0);
v_tail_1268_ = lean_ctor_get(v_a_1264_, 1);
v_isSharedCheck_1277_ = !lean_is_exclusive(v_a_1264_);
if (v_isSharedCheck_1277_ == 0)
{
v___x_1270_ = v_a_1264_;
v_isShared_1271_ = v_isSharedCheck_1277_;
goto v_resetjp_1269_;
}
else
{
lean_inc(v_tail_1268_);
lean_inc(v_head_1267_);
lean_dec(v_a_1264_);
v___x_1270_ = lean_box(0);
v_isShared_1271_ = v_isSharedCheck_1277_;
goto v_resetjp_1269_;
}
v_resetjp_1269_:
{
lean_object* v___x_1272_; lean_object* v___x_1274_; 
v___x_1272_ = l_Lean_MessageData_ofExpr(v_head_1267_);
if (v_isShared_1271_ == 0)
{
lean_ctor_set(v___x_1270_, 1, v_a_1265_);
lean_ctor_set(v___x_1270_, 0, v___x_1272_);
v___x_1274_ = v___x_1270_;
goto v_reusejp_1273_;
}
else
{
lean_object* v_reuseFailAlloc_1276_; 
v_reuseFailAlloc_1276_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1276_, 0, v___x_1272_);
lean_ctor_set(v_reuseFailAlloc_1276_, 1, v_a_1265_);
v___x_1274_ = v_reuseFailAlloc_1276_;
goto v_reusejp_1273_;
}
v_reusejp_1273_:
{
v_a_1264_ = v_tail_1268_;
v_a_1265_ = v___x_1274_;
goto _start;
}
}
}
else
{
lean_object* v___x_1266_; 
v___x_1266_ = l_List_reverse___redArg(v_a_1265_);
return v___x_1266_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0_spec__0(lean_object* v_a_1278_, lean_object* v_a_1279_){
_start:
{
if (!lean_is_scalar(v_a_1278_))
{
lean_object* v_head_1281_; lean_object* v_tail_1282_; lean_object* v___x_1284_; uint8_t v_isShared_1285_; uint8_t v_isSharedCheck_1292_; 
v_head_1281_ = lean_ctor_get(v_a_1278_, 0);
v_tail_1282_ = lean_ctor_get(v_a_1278_, 1);
v_isSharedCheck_1292_ = !lean_is_exclusive(v_a_1278_);
if (v_isSharedCheck_1292_ == 0)
{
v___x_1284_ = v_a_1278_;
v_isShared_1285_ = v_isSharedCheck_1292_;
goto v_resetjp_1283_;
}
else
{
lean_inc(v_tail_1282_);
lean_inc(v_head_1281_);
lean_dec(v_a_1278_);
v___x_1284_ = lean_box(0);
v_isShared_1285_ = v_isSharedCheck_1292_;
goto v_resetjp_1283_;
}
v_resetjp_1283_:
{
lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1289_; 
v___x_1286_ = lean_box(0);
v___x_1287_ = l_Lean_mkConst(v_head_1281_, v___x_1286_);
if (v_isShared_1285_ == 0)
{
lean_ctor_set(v___x_1284_, 1, v_a_1279_);
lean_ctor_set(v___x_1284_, 0, v___x_1287_);
v___x_1289_ = v___x_1284_;
goto v_reusejp_1288_;
}
else
{
lean_object* v_reuseFailAlloc_1291_; 
v_reuseFailAlloc_1291_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1291_, 0, v___x_1287_);
lean_ctor_set(v_reuseFailAlloc_1291_, 1, v_a_1279_);
v___x_1289_ = v_reuseFailAlloc_1291_;
goto v_reusejp_1288_;
}
v_reusejp_1288_:
{
v_a_1278_ = v_tail_1282_;
v_a_1279_ = v___x_1289_;
goto _start;
}
}
}
else
{
lean_object* v___x_1280_; 
v___x_1280_ = l_List_reverse___redArg(v_a_1279_);
return v___x_1280_;
}
}
}
static lean_object* _init_l_Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1294_; lean_object* v___x_1295_; 
v___x_1294_ = ((lean_object*)(l_Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0___closed__0));
v___x_1295_ = l_Lean_stringToMessageData(v___x_1294_);
return v___x_1295_;
}
}
static lean_object* _init_l_Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0___closed__3(void){
_start:
{
lean_object* v___x_1297_; lean_object* v___x_1298_; 
v___x_1297_ = ((lean_object*)(l_Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0___closed__2));
v___x_1298_ = l_Lean_stringToMessageData(v___x_1297_);
return v___x_1298_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0(lean_object* v_n_1299_, lean_object* v_cs_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_){
_start:
{
if (lean_obj_tag(v_cs_1300_) == 1)
{
lean_object* v_tail_1317_; 
v_tail_1317_ = lean_ctor_get(v_cs_1300_, 1);
if (lean_obj_tag(v_tail_1317_) == 0)
{
lean_object* v_head_1318_; uint8_t v_tag_1319_; 
lean_dec(v_n_1299_);
v_head_1318_ = lean_ctor_get(v_cs_1300_, 0);
lean_inc(v_head_1318_);
lean_dec_ref_known(v_cs_1300_, 2);
v_tag_1319_ = 0;
struct lean_results_1 _res = {v_head_1318_, v_tag_1319_};
return _res;
}
else
{
goto v___jp_1304_;
}
}
else
{
goto v___jp_1304_;
}
v___jp_1304_:
{
lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; 
v___x_1305_ = lean_obj_once(&l_Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0___closed__1, &l_Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0___closed__1_once, _init_l_Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0___closed__1);
v___x_1306_ = l_Lean_MessageData_ofName(v_n_1299_);
v___x_1307_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1307_, 0, v___x_1305_);
lean_ctor_set(v___x_1307_, 1, v___x_1306_);
v___x_1308_ = lean_obj_once(&l_Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0___closed__3, &l_Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0___closed__3_once, _init_l_Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0___closed__3);
v___x_1309_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1309_, 0, v___x_1307_);
lean_ctor_set(v___x_1309_, 1, v___x_1308_);
v___x_1310_ = lean_box(0);
v___x_1311_ = l_List_mapTR_loop___at___00Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0_spec__0(v_cs_1300_, v___x_1310_);
v___x_1312_ = l_List_mapTR_loop___at___00Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0_spec__1(v___x_1311_, v___x_1310_);
v___x_1313_ = l_Lean_MessageData_ofList(v___x_1312_);
v___x_1314_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1314_, 0, v___x_1309_);
lean_ctor_set(v___x_1314_, 1, v___x_1313_);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__5_spec__7___redArg(v___x_1314_, v___y_1301_, v___y_1302_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0___boxed(lean_object* v_n_1320_, lean_object* v_cs_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_){
_start:
{
lean_object* v_res_1325_; 
{
struct lean_results_1 _res = l_Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0(v_n_1320_, v_cs_1321_, v___y_1322_, v___y_1323_);
v_res_1325_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1325_, 0, _res.v0);
}
lean_dec(v___y_1323_);
lean_dec_ref(v___y_1322_);
return v_res_1325_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_realizeGlobalConstNoOverloadCore(lean_object* v_n_1326_, lean_object* v_a_1327_, lean_object* v_a_1328_){
_start:
{
lean_object* v___y_1330_; uint8_t v___y_1331_; 
lean_inc(v_n_1326_);
{
struct lean_results_1 _res = l_Lean_realizeGlobalConstCore(v_n_1326_, v_a_1327_, v_a_1328_);
v___y_1330_ = _res.v0;
v___y_1331_ = _res.v1;
}
if (v___y_1331_ == 0)
{
return l_Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0(v_n_1326_, v___y_1330_, v_a_1327_, v_a_1328_);
}
else
{
uint8_t v_tag_1334_; 
lean_dec(v_n_1326_);
v_tag_1334_ = 1;
struct lean_results_1 _res = {v___y_1330_, v_tag_1334_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_realizeGlobalConstNoOverloadCore___boxed(lean_object* v_n_1335_, lean_object* v_a_1336_, lean_object* v_a_1337_, lean_object* v_a_1338_){
_start:
{
lean_object* v_res_1339_; 
{
struct lean_results_1 _res = l_Lean_realizeGlobalConstNoOverloadCore(v_n_1335_, v_a_1336_, v_a_1337_);
v_res_1339_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1339_, 0, _res.v0);
}
lean_dec(v_a_1337_);
lean_dec_ref(v_a_1336_);
return v_res_1339_;
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_realizeGlobalConst_spec__0_spec__0(lean_object* v_a_1340_, lean_object* v_a_1341_){
_start:
{
if (!lean_is_scalar(v_a_1340_))
{
lean_object* v_head_1343_; 
v_head_1343_ = lean_ctor_get(v_a_1340_, 0);
if (lean_obj_tag(v_head_1343_) == 1)
{
lean_object* v_fields_1344_; 
v_fields_1344_ = lean_ctor_get(v_head_1343_, 1);
if (lean_obj_tag(v_fields_1344_) == 0)
{
lean_object* v_tail_1345_; lean_object* v_n_1346_; lean_object* v___x_1347_; 
lean_inc_ref(v_head_1343_);
v_tail_1345_ = lean_ctor_get(v_a_1340_, 1);
lean_inc(v_tail_1345_);
lean_dec_ref_known(v_a_1340_, 2);
v_n_1346_ = lean_ctor_get(v_head_1343_, 0);
lean_inc(v_n_1346_);
lean_dec_ref_known(v_head_1343_, 2);
v___x_1347_ = lean_array_push(v_a_1341_, v_n_1346_);
v_a_1340_ = v_tail_1345_;
v_a_1341_ = v___x_1347_;
goto _start;
}
else
{
lean_object* v_tail_1349_; 
v_tail_1349_ = lean_ctor_get(v_a_1340_, 1);
lean_inc(v_tail_1349_);
lean_dec_ref_known(v_a_1340_, 2);
v_a_1340_ = v_tail_1349_;
goto _start;
}
}
else
{
lean_object* v_tail_1351_; 
v_tail_1351_ = lean_ctor_get(v_a_1340_, 1);
lean_inc(v_tail_1351_);
lean_dec_ref_known(v_a_1340_, 2);
v_a_1340_ = v_tail_1351_;
goto _start;
}
}
else
{
lean_object* v___x_1342_; 
v___x_1342_ = lean_array_to_list(v_a_1341_);
return v___x_1342_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_preprocessSyntaxAndResolve___at___00Lean_realizeGlobalConst_spec__0(lean_object* v_stx_1360_, lean_object* v_k_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_){
_start:
{
if (lean_obj_tag(v_stx_1360_) == 3)
{
lean_object* v_val_1365_; lean_object* v_preresolved_1366_; lean_object* v___x_1367_; lean_object* v_pre_1368_; uint8_t v___x_1369_; 
v_val_1365_ = lean_ctor_get(v_stx_1360_, 2);
lean_inc(v_val_1365_);
v_preresolved_1366_ = lean_ctor_get(v_stx_1360_, 3);
v___x_1367_ = ((lean_object*)(l_Lean_preprocessSyntaxAndResolve___at___00Lean_realizeGlobalConst_spec__0___closed__0));
lean_inc(v_preresolved_1366_);
v_pre_1368_ = l_List_filterMapTR_go___at___00Lean_preprocessSyntaxAndResolve___at___00Lean_realizeGlobalConst_spec__0_spec__0(v_preresolved_1366_, v___x_1367_);
v___x_1369_ = l_List_isEmpty___redArg(v_pre_1368_);
if (v___x_1369_ == 0)
{
uint8_t v_tag_1370_; 
lean_dec_ref_known(v_stx_1360_, 4);
lean_dec(v_val_1365_);
lean_dec_ref(v_k_1361_);
v_tag_1370_ = 0;
struct lean_results_1 _res = {v_pre_1368_, v_tag_1370_};
return _res;
}
else
{
lean_object* v_toCold_1371_; lean_object* v_currRecDepth_1372_; lean_object* v_ref_1373_; uint16_t v_optionFlags_1374_; uint8_t v_suppressElabErrors_1375_; uint8_t v_checkDeprecated_1376_; uint8_t v_isRecordingDeps_1377_; lean_object* v_ref_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; 
lean_dec(v_pre_1368_);
v_toCold_1371_ = lean_ctor_get(v___y_1362_, 0);
v_currRecDepth_1372_ = lean_ctor_get(v___y_1362_, 1);
v_ref_1373_ = lean_ctor_get(v___y_1362_, 2);
v_optionFlags_1374_ = lean_ctor_get_uint16(v___y_1362_, sizeof(void*)*3);
v_suppressElabErrors_1375_ = lean_ctor_get_uint8(v___y_1362_, sizeof(void*)*3 + 2);
v_checkDeprecated_1376_ = lean_ctor_get_uint8(v___y_1362_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1377_ = lean_ctor_get_uint8(v___y_1362_, sizeof(void*)*3 + 4);
v_ref_1378_ = l_Lean_replaceRef(v_stx_1360_, v_ref_1373_);
lean_dec_ref_known(v_stx_1360_, 4);
lean_inc(v_currRecDepth_1372_);
lean_inc_ref(v_toCold_1371_);
v___x_1379_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1379_, 0, v_toCold_1371_);
lean_ctor_set(v___x_1379_, 1, v_currRecDepth_1372_);
lean_ctor_set(v___x_1379_, 2, v_ref_1378_);
lean_ctor_set_uint16(v___x_1379_, sizeof(void*)*3, v_optionFlags_1374_);
lean_ctor_set_uint8(v___x_1379_, sizeof(void*)*3 + 2, v_suppressElabErrors_1375_);
lean_ctor_set_uint8(v___x_1379_, sizeof(void*)*3 + 3, v_checkDeprecated_1376_);
lean_ctor_set_uint8(v___x_1379_, sizeof(void*)*3 + 4, v_isRecordingDeps_1377_);
lean_inc(v___y_1363_);
v___x_1380_ = lean_apply_4(v_k_1361_, v_val_1365_, v___x_1379_, v___y_1363_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1380_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1380_);
lean_dec_ref(v___x_1380_);
return _res;
}
}
else
{
lean_object* v___x_1381_; lean_object* v___y_1382_; uint8_t v___y_1383_; 
lean_dec_ref(v_k_1361_);
v___x_1381_ = ((lean_object*)(l_Lean_preprocessSyntaxAndResolve___at___00Lean_realizeGlobalConst_spec__0___closed__3));
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__5___redArg(v_stx_1360_, v___x_1381_, v___y_1362_, v___y_1363_);
v___y_1382_ = _res.v0;
v___y_1383_ = _res.v1;
}
lean_dec(v_stx_1360_);
struct lean_results_1 _res = {v___y_1382_, v___y_1383_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___at___00Lean_realizeGlobalConst_spec__0___boxed(lean_object* v_stx_1384_, lean_object* v_k_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_){
_start:
{
lean_object* v_res_1389_; 
{
struct lean_results_1 _res = l_Lean_preprocessSyntaxAndResolve___at___00Lean_realizeGlobalConst_spec__0(v_stx_1384_, v_k_1385_, v___y_1386_, v___y_1387_);
v_res_1389_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1389_, 0, _res.v0);
}
lean_dec(v___y_1387_);
lean_dec_ref(v___y_1386_);
return v_res_1389_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_realizeGlobalConst(lean_object* v_stx_1391_, lean_object* v_a_1392_, lean_object* v_a_1393_){
_start:
{
lean_object* v_toCold_1395_; lean_object* v_currRecDepth_1396_; lean_object* v_ref_1397_; uint16_t v_optionFlags_1398_; uint8_t v_suppressElabErrors_1399_; uint8_t v_checkDeprecated_1400_; uint8_t v_isRecordingDeps_1401_; lean_object* v___x_1402_; lean_object* v_ref_1403_; lean_object* v___x_1404_; lean_object* v___y_1405_; uint8_t v___y_1406_; 
v_toCold_1395_ = lean_ctor_get(v_a_1392_, 0);
v_currRecDepth_1396_ = lean_ctor_get(v_a_1392_, 1);
v_ref_1397_ = lean_ctor_get(v_a_1392_, 2);
v_optionFlags_1398_ = lean_ctor_get_uint16(v_a_1392_, sizeof(void*)*3);
v_suppressElabErrors_1399_ = lean_ctor_get_uint8(v_a_1392_, sizeof(void*)*3 + 2);
v_checkDeprecated_1400_ = lean_ctor_get_uint8(v_a_1392_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1401_ = lean_ctor_get_uint8(v_a_1392_, sizeof(void*)*3 + 4);
v___x_1402_ = ((lean_object*)(l_Lean_realizeGlobalConst___closed__0));
v_ref_1403_ = l_Lean_replaceRef(v_stx_1391_, v_ref_1397_);
lean_inc(v_currRecDepth_1396_);
lean_inc_ref(v_toCold_1395_);
v___x_1404_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1404_, 0, v_toCold_1395_);
lean_ctor_set(v___x_1404_, 1, v_currRecDepth_1396_);
lean_ctor_set(v___x_1404_, 2, v_ref_1403_);
lean_ctor_set_uint16(v___x_1404_, sizeof(void*)*3, v_optionFlags_1398_);
lean_ctor_set_uint8(v___x_1404_, sizeof(void*)*3 + 2, v_suppressElabErrors_1399_);
lean_ctor_set_uint8(v___x_1404_, sizeof(void*)*3 + 3, v_checkDeprecated_1400_);
lean_ctor_set_uint8(v___x_1404_, sizeof(void*)*3 + 4, v_isRecordingDeps_1401_);
{
struct lean_results_1 _res = l_Lean_preprocessSyntaxAndResolve___at___00Lean_realizeGlobalConst_spec__0(v_stx_1391_, v___x_1402_, v___x_1404_, v_a_1393_);
v___y_1405_ = _res.v0;
v___y_1406_ = _res.v1;
}
lean_dec_ref_known(v___x_1404_, 3);
struct lean_results_1 _res = {v___y_1405_, v___y_1406_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_realizeGlobalConst___boxed(lean_object* v_stx_1407_, lean_object* v_a_1408_, lean_object* v_a_1409_, lean_object* v_a_1410_){
_start:
{
lean_object* v_res_1411_; 
{
struct lean_results_1 _res = l_Lean_realizeGlobalConst(v_stx_1407_, v_a_1408_, v_a_1409_);
v_res_1411_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1411_, 0, _res.v0);
}
lean_dec(v_a_1409_);
lean_dec_ref(v_a_1408_);
return v_res_1411_;
}
}
static lean_object* _init_l_panic___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1412_; 
v___x_1412_ = l_instMonadEIO___redArg();
return v___x_1412_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__0(lean_object* v_msg_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_){
_start:
{
lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v_toApplicative_1421_; lean_object* v___x_1423_; uint8_t v_isShared_1424_; uint8_t v_isSharedCheck_1452_; 
v___x_1419_ = lean_obj_once(&l_panic___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__0___closed__0, &l_panic___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__0___closed__0_once, _init_l_panic___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__0___closed__0);
v___x_1420_ = l_StateRefT_x27_instMonad___redArg(v___x_1419_);
v_toApplicative_1421_ = lean_ctor_get(v___x_1420_, 0);
v_isSharedCheck_1452_ = !lean_is_exclusive(v___x_1420_);
if (v_isSharedCheck_1452_ == 0)
{
lean_object* v_unused_1453_; 
v_unused_1453_ = lean_ctor_get(v___x_1420_, 1);
lean_dec(v_unused_1453_);
v___x_1423_ = v___x_1420_;
v_isShared_1424_ = v_isSharedCheck_1452_;
goto v_resetjp_1422_;
}
else
{
lean_inc(v_toApplicative_1421_);
lean_dec(v___x_1420_);
v___x_1423_ = lean_box(0);
v_isShared_1424_ = v_isSharedCheck_1452_;
goto v_resetjp_1422_;
}
v_resetjp_1422_:
{
lean_object* v_toFunctor_1425_; lean_object* v_toSeq_1426_; lean_object* v_toSeqLeft_1427_; lean_object* v_toSeqRight_1428_; lean_object* v___x_1430_; uint8_t v_isShared_1431_; uint8_t v_isSharedCheck_1450_; 
v_toFunctor_1425_ = lean_ctor_get(v_toApplicative_1421_, 0);
v_toSeq_1426_ = lean_ctor_get(v_toApplicative_1421_, 2);
v_toSeqLeft_1427_ = lean_ctor_get(v_toApplicative_1421_, 3);
v_toSeqRight_1428_ = lean_ctor_get(v_toApplicative_1421_, 4);
v_isSharedCheck_1450_ = !lean_is_exclusive(v_toApplicative_1421_);
if (v_isSharedCheck_1450_ == 0)
{
lean_object* v_unused_1451_; 
v_unused_1451_ = lean_ctor_get(v_toApplicative_1421_, 1);
lean_dec(v_unused_1451_);
v___x_1430_ = v_toApplicative_1421_;
v_isShared_1431_ = v_isSharedCheck_1450_;
goto v_resetjp_1429_;
}
else
{
lean_inc(v_toSeqRight_1428_);
lean_inc(v_toSeqLeft_1427_);
lean_inc(v_toSeq_1426_);
lean_inc(v_toFunctor_1425_);
lean_dec(v_toApplicative_1421_);
v___x_1430_ = lean_box(0);
v_isShared_1431_ = v_isSharedCheck_1450_;
goto v_resetjp_1429_;
}
v_resetjp_1429_:
{
lean_object* v___f_1432_; lean_object* v___f_1433_; lean_object* v___f_1434_; lean_object* v___f_1435_; lean_object* v___x_1436_; lean_object* v___f_1437_; lean_object* v___f_1438_; lean_object* v___f_1439_; lean_object* v___x_1441_; 
v___f_1432_ = ((lean_object*)(l_panic___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__0___closed__1));
v___f_1433_ = ((lean_object*)(l_panic___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__0___closed__2));
lean_inc_ref(v_toFunctor_1425_);
v___f_1434_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1434_, 0, v_toFunctor_1425_);
v___f_1435_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1435_, 0, v_toFunctor_1425_);
v___x_1436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1436_, 0, v___f_1434_);
lean_ctor_set(v___x_1436_, 1, v___f_1435_);
v___f_1437_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1437_, 0, v_toSeqRight_1428_);
v___f_1438_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1438_, 0, v_toSeqLeft_1427_);
v___f_1439_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1439_, 0, v_toSeq_1426_);
if (v_isShared_1431_ == 0)
{
lean_ctor_set(v___x_1430_, 4, v___f_1437_);
lean_ctor_set(v___x_1430_, 3, v___f_1438_);
lean_ctor_set(v___x_1430_, 2, v___f_1439_);
lean_ctor_set(v___x_1430_, 1, v___f_1432_);
lean_ctor_set(v___x_1430_, 0, v___x_1436_);
v___x_1441_ = v___x_1430_;
goto v_reusejp_1440_;
}
else
{
lean_object* v_reuseFailAlloc_1449_; 
v_reuseFailAlloc_1449_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1449_, 0, v___x_1436_);
lean_ctor_set(v_reuseFailAlloc_1449_, 1, v___f_1432_);
lean_ctor_set(v_reuseFailAlloc_1449_, 2, v___f_1439_);
lean_ctor_set(v_reuseFailAlloc_1449_, 3, v___f_1438_);
lean_ctor_set(v_reuseFailAlloc_1449_, 4, v___f_1437_);
v___x_1441_ = v_reuseFailAlloc_1449_;
goto v_reusejp_1440_;
}
v_reusejp_1440_:
{
lean_object* v___x_1443_; 
if (v_isShared_1424_ == 0)
{
lean_ctor_set(v___x_1423_, 1, v___f_1433_);
lean_ctor_set(v___x_1423_, 0, v___x_1441_);
v___x_1443_ = v___x_1423_;
goto v_reusejp_1442_;
}
else
{
lean_object* v_reuseFailAlloc_1448_; 
v_reuseFailAlloc_1448_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1448_, 0, v___x_1441_);
lean_ctor_set(v_reuseFailAlloc_1448_, 1, v___f_1433_);
v___x_1443_ = v_reuseFailAlloc_1448_;
goto v_reusejp_1442_;
}
v_reusejp_1442_:
{
lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_156__overap_1446_; lean_object* v___x_1447_; 
v___x_1444_ = lean_box(0);
v___x_1445_ = l_instInhabitedOfMonad___redArg(v___x_1443_, v___x_1444_);
v___x_156__overap_1446_ = lean_panic_fn_borrowed(v___x_1445_, v_msg_1415_);
lean_dec(v___x_1445_);
lean_inc(v___y_1417_);
lean_inc_ref(v___y_1416_);
v___x_1447_ = lean_apply_3(v___x_156__overap_1446_, v___y_1416_, v___y_1417_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1447_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1447_);
lean_dec_ref(v___x_1447_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__0___boxed(lean_object* v_msg_1454_, lean_object* v___y_1455_, lean_object* v___y_1456_, lean_object* v___y_1457_){
_start:
{
lean_object* v_res_1458_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__0(v_msg_1454_, v___y_1455_, v___y_1456_);
v_res_1458_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1458_, 0, _res.v0);
}
lean_dec(v___y_1456_);
lean_dec_ref(v___y_1455_);
return v_res_1458_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__1_spec__2(lean_object* v_x_1460_, lean_object* v_x_1461_){
_start:
{
if (!lean_is_scalar(v_x_1461_))
{
lean_object* v_head_1462_; lean_object* v_tail_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; 
v_head_1462_ = lean_ctor_get(v_x_1461_, 0);
v_tail_1463_ = lean_ctor_get(v_x_1461_, 1);
v___x_1464_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__1_spec__2___closed__0));
v___x_1465_ = lean_string_append(v_x_1460_, v___x_1464_);
v___x_1466_ = lean_expr_dbg_to_string(v_head_1462_);
v___x_1467_ = lean_string_append(v___x_1465_, v___x_1466_);
lean_dec_ref(v___x_1466_);
v_x_1460_ = v___x_1467_;
v_x_1461_ = v_tail_1463_;
goto _start;
}
else
{
return v_x_1460_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__1_spec__2___boxed(lean_object* v_x_1469_, lean_object* v_x_1470_){
_start:
{
lean_object* v_res_1471_; 
v_res_1471_ = l_List_foldl___at___00List_toString___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__1_spec__2(v_x_1469_, v_x_1470_);
lean_dec(v_x_1470_);
return v_res_1471_;
}
}
LEAN_EXPORT lean_object* l_List_toString___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__1(lean_object* v_x_1475_){
_start:
{
if (!lean_is_scalar(v_x_1475_))
{
lean_object* v_tail_1477_; 
v_tail_1477_ = lean_ctor_get(v_x_1475_, 1);
if (!lean_is_scalar(v_tail_1477_))
{
lean_object* v_head_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; uint32_t v___x_1489_; lean_object* v___x_1490_; 
v_head_1484_ = lean_ctor_get(v_x_1475_, 0);
v___x_1485_ = ((lean_object*)(l_List_toString___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__1___closed__1));
v___x_1486_ = lean_expr_dbg_to_string(v_head_1484_);
v___x_1487_ = lean_string_append(v___x_1485_, v___x_1486_);
lean_dec_ref(v___x_1486_);
v___x_1488_ = l_List_foldl___at___00List_toString___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__1_spec__2(v___x_1487_, v_tail_1477_);
v___x_1489_ = 93;
v___x_1490_ = lean_string_push(v___x_1488_, v___x_1489_);
return v___x_1490_;
}
else
{
lean_object* v_head_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; 
v_head_1478_ = lean_ctor_get(v_x_1475_, 0);
v___x_1479_ = ((lean_object*)(l_List_toString___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__1___closed__1));
v___x_1480_ = lean_expr_dbg_to_string(v_head_1478_);
v___x_1481_ = lean_string_append(v___x_1479_, v___x_1480_);
lean_dec_ref(v___x_1480_);
v___x_1482_ = ((lean_object*)(l_List_toString___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__1___closed__2));
v___x_1483_ = lean_string_append(v___x_1481_, v___x_1482_);
return v___x_1483_;
}
}
else
{
lean_object* v___x_1476_; 
v___x_1476_ = ((lean_object*)(l_List_toString___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__1___closed__0));
return v___x_1476_;
}
}
}
LEAN_EXPORT lean_object* l_List_toString___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__1___boxed(lean_object* v_x_1491_){
_start:
{
lean_object* v_res_1492_; 
v_res_1492_ = l_List_toString___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__1(v_x_1491_);
lean_dec(v_x_1491_);
return v_res_1492_;
}
}
static lean_object* _init_l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0___closed__3(void){
_start:
{
lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; 
v___x_1496_ = ((lean_object*)(l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0___closed__2));
v___x_1497_ = lean_unsigned_to_nat(11u);
v___x_1498_ = lean_unsigned_to_nat(457u);
v___x_1499_ = ((lean_object*)(l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0___closed__1));
v___x_1500_ = ((lean_object*)(l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0___closed__0));
v___x_1501_ = l_mkPanicMessageWithDecl(v___x_1500_, v___x_1499_, v___x_1498_, v___x_1497_, v___x_1496_);
return v___x_1501_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0(lean_object* v_id_1504_, lean_object* v_cs_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_){
_start:
{
if (!lean_is_scalar(v_cs_1505_))
{
lean_object* v_tail_1512_; 
v_tail_1512_ = lean_ctor_get(v_cs_1505_, 1);
if (lean_obj_tag(v_tail_1512_) == 0)
{
lean_object* v_head_1513_; uint8_t v_tag_1514_; 
lean_dec(v_id_1504_);
v_head_1513_ = lean_ctor_get(v_cs_1505_, 0);
lean_inc(v_head_1513_);
lean_dec_ref_known(v_cs_1505_, 2);
v_tag_1514_ = 0;
struct lean_results_1 _res = {v_head_1513_, v_tag_1514_};
return _res;
}
else
{
lean_object* v___x_1515_; lean_object* v___x_1516_; uint8_t v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___y_1531_; uint8_t v___y_1532_; 
v___x_1515_ = ((lean_object*)(l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0___closed__4));
v___x_1516_ = lean_box(0);
v___x_1517_ = 0;
lean_inc(v_id_1504_);
v___x_1518_ = l_Lean_Syntax_formatStx(v_id_1504_, v___x_1516_, v___x_1517_);
v___x_1519_ = l_Std_Format_defWidth;
v___x_1520_ = lean_unsigned_to_nat(0u);
v___x_1521_ = l_Std_Format_pretty(v___x_1518_, v___x_1519_, v___x_1520_, v___x_1520_);
v___x_1522_ = lean_string_append(v___x_1515_, v___x_1521_);
lean_dec_ref(v___x_1521_);
v___x_1523_ = ((lean_object*)(l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0___closed__5));
v___x_1524_ = lean_string_append(v___x_1522_, v___x_1523_);
v___x_1525_ = lean_box(0);
v___x_1526_ = l_List_mapTR_loop___at___00Lean_ensureNoOverload___at___00Lean_realizeGlobalConstNoOverloadCore_spec__0_spec__0(v_cs_1505_, v___x_1525_);
v___x_1527_ = l_List_toString___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__1(v___x_1526_);
lean_dec(v___x_1526_);
v___x_1528_ = lean_string_append(v___x_1524_, v___x_1527_);
lean_dec_ref(v___x_1527_);
v___x_1529_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1529_, 0, v___x_1528_);
v___x_1530_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1530_, 0, v___x_1529_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_filterFieldList___at___00Lean_realizeGlobalConstCore_spec__0_spec__2_spec__3_spec__5___redArg(v_id_1504_, v___x_1530_, v___y_1506_, v___y_1507_);
v___y_1531_ = _res.v0;
v___y_1532_ = _res.v1;
}
lean_dec(v_id_1504_);
struct lean_results_1 _res = {v___y_1531_, v___y_1532_};
return _res;
}
}
else
{
lean_object* v___x_1509_; 
lean_dec(v_id_1504_);
v___x_1509_ = lean_obj_once(&l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0___closed__3, &l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0___closed__3_once, _init_l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0___closed__3);
return l_panic___at___00Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0_spec__0(v___x_1509_, v___y_1506_, v___y_1507_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0___boxed(lean_object* v_id_1533_, lean_object* v_cs_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_){
_start:
{
lean_object* v_res_1538_; 
{
struct lean_results_1 _res = l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0(v_id_1533_, v_cs_1534_, v___y_1535_, v___y_1536_);
v_res_1538_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1538_, 0, _res.v0);
}
lean_dec(v___y_1536_);
lean_dec_ref(v___y_1535_);
return v_res_1538_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_realizeGlobalConstNoOverload(lean_object* v_id_1539_, lean_object* v_a_1540_, lean_object* v_a_1541_){
_start:
{
lean_object* v___y_1543_; uint8_t v___y_1544_; 
lean_inc(v_id_1539_);
{
struct lean_results_1 _res = l_Lean_realizeGlobalConst(v_id_1539_, v_a_1540_, v_a_1541_);
v___y_1543_ = _res.v0;
v___y_1544_ = _res.v1;
}
if (v___y_1544_ == 0)
{
return l_Lean_ensureNonAmbiguous___at___00Lean_realizeGlobalConstNoOverload_spec__0(v_id_1539_, v___y_1543_, v_a_1540_, v_a_1541_);
}
else
{
uint8_t v_tag_1547_; 
lean_dec(v_id_1539_);
v_tag_1547_ = 1;
struct lean_results_1 _res = {v___y_1543_, v_tag_1547_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_realizeGlobalConstNoOverload___boxed(lean_object* v_id_1548_, lean_object* v_a_1549_, lean_object* v_a_1550_, lean_object* v_a_1551_){
_start:
{
lean_object* v_res_1552_; 
{
struct lean_results_1 _res = l_Lean_realizeGlobalConstNoOverload(v_id_1548_, v_a_1549_, v_a_1550_);
v_res_1552_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1552_, 0, _res.v0);
}
lean_dec(v_a_1550_);
lean_dec_ref(v_a_1549_);
return v_res_1552_;
}
}
static lean_object* _init_l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__13_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; 
v___x_1584_ = lean_unsigned_to_nat(3863082579u);
v___x_1585_ = ((lean_object*)(l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__12_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_));
v___x_1586_ = l_Lean_Name_num___override(v___x_1585_, v___x_1584_);
return v___x_1586_;
}
}
static lean_object* _init_l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__15_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; 
v___x_1588_ = ((lean_object*)(l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__14_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_));
v___x_1589_ = lean_obj_once(&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__13_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_, &l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__13_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__once, _init_l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__13_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_);
v___x_1590_ = l_Lean_Name_str___override(v___x_1589_, v___x_1588_);
return v___x_1590_;
}
}
static lean_object* _init_l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__17_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; 
v___x_1592_ = ((lean_object*)(l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__16_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_));
v___x_1593_ = lean_obj_once(&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__15_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_, &l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__15_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__once, _init_l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__15_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_);
v___x_1594_ = l_Lean_Name_str___override(v___x_1593_, v___x_1592_);
return v___x_1594_;
}
}
static lean_object* _init_l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__18_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; 
v___x_1595_ = lean_unsigned_to_nat(2u);
v___x_1596_ = lean_obj_once(&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__17_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_, &l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__17_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__once, _init_l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__17_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_);
v___x_1597_ = l_Lean_Name_num___override(v___x_1596_, v___x_1595_);
return v___x_1597_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ReservedNameAction_0__Lean_initFn_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1599_; uint8_t v___x_1600_; lean_object* v___x_1601_; 
v___x_1599_ = ((lean_object*)(l_Lean_executeReservedNameAction___closed__1));
v___x_1600_ = 0;
v___x_1601_ = lean_obj_once(&l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__18_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_, &l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__18_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2__once, _init_l___private_Lean_ReservedNameAction_0__Lean_initFn___closed__18_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_1599_, v___x_1600_, v___x_1601_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_ReservedNameAction_0__Lean_initFn_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2____boxed(lean_object* v_a_1604_){
_start:
{
lean_object* v_res_1605_; 
{
struct lean_results_1 _res = l___private_Lean_ReservedNameAction_0__Lean_initFn_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2_();
v_res_1605_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1605_, 0, _res.v0);
}
return v_res_1605_;
}
}
lean_object* runtime_initialize_Init_Control_Do(uint8_t builtin);
lean_object* runtime_initialize_Lean_CoreM(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_ReservedNameAction(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Control_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_CoreM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_ReservedNameAction_0__Lean_initFn_00___x40_Lean_ReservedNameAction_2721971034____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_ReservedNameAction_0__Lean_reservedNameActionsRef = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_ReservedNameAction_0__Lean_reservedNameActionsRef);
lean_dec_ref(res);
res = l___private_Lean_ReservedNameAction_0__Lean_initFn_00___x40_Lean_ReservedNameAction_3863082579____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_ReservedNameAction(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Control_Do(uint8_t builtin);
lean_object* initialize_Lean_CoreM(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_ReservedNameAction(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Control_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_CoreM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_ReservedNameAction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_ReservedNameAction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_ReservedNameAction(builtin);
}
#ifdef __cplusplus
}
#endif
