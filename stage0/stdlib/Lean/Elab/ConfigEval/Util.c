// Lean compiler output
// Module: Lean.Elab.ConfigEval.Util
// Imports: public import Lean.Elab.Command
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
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
extern lean_object* l_Lean_Elab_Command_instInhabitedScope_default;
lean_object* l_List_head_x21___redArg(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Term_synthesizeInstMVarCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_SynthInstance_getInstances(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_forallMetaTelescopeReducing(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_getRef___redArg(lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_mkStrLit(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_withFreshMacroScope___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
struct lean_results_1 l_Lean_Elab_Command_liftTermElabM___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_elabCommand(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_inheritedTraceOptions;
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
lean_object* lean_io_mono_nanos_now();
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
lean_object* lean_io_get_num_heartbeats();
uint8_t lean_string_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "termIfThenElse"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(225, 209, 193, 165, 165, 31, 104, 198)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "if"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "term_==_"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__3_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(25, 251, 60, 160, 118, 54, 158, 27)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__4_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "=="};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__5_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "then"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__6_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "else"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__7_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build___closed__0 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build___closed__1 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build___closed__1_value;
static const lean_string_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "term_<_"};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build___closed__2 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build___closed__2_value),LEAN_SCALAR_PTR_LITERAL(192, 242, 106, 74, 199, 131, 133, 95)}};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build___closed__3 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build___closed__3_value;
static const lean_string_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "<"};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build___closed__4 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_ConfigEval_makeStringMatcher___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_makeStringMatcher___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_ConfigEval_makeStringMatcher_spec__0___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_ConfigEval_makeStringMatcher_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_ConfigEval_makeStringMatcher___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_ConfigEval_makeStringMatcher___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_makeStringMatcher___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_makeStringMatcher___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_makeStringMatcher(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_makeStringMatcher___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_ConfigEval_makeStringMatcher_spec__0(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_ConfigEval_makeStringMatcher_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__16___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__16___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__16___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__16(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__15(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__10___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__12___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__12___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__13(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__11_spec__14_spec__26___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__11_spec__14___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__11___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__10(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__21___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__22___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__22___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__22___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__22___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__22___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__22___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__22___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__22___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__22___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__22___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__22___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__22___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__22___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__22___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__22(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__5(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__2(lean_object*, lean_object*);
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__18___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__18___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__20_spec__25(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__20_spec__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__20(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__20___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "failed"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__21___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__21___redArg___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__21___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__21___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__21___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__19(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "cyclic dependency on "};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes___closed__0 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes___closed__1;
static const lean_array_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes___closed__2 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes___closed__2_value;
static const lean_string_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "dependency has metavariables: "};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes___closed__3 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes___closed__3_value;
static lean_once_cell_t l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "ConfigEval"};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__1 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__1_value;
static const lean_string_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__0 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__0_value),LEAN_SCALAR_PTR_LITERAL(13, 84, 199, 228, 250, 36, 60, 178)}};
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 88, 216, 244, 195, 195, 232, 169)}};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__2 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__1___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__3;
static const lean_string_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "inst for `"};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__4 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__5;
static const lean_string_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "` deps: "};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__6 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__6_value;
static lean_once_cell_t l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__7;
static const lean_string_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "inst: "};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__8 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__8_value;
static lean_once_cell_t l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__9;
static const lean_string_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__10 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__10_value;
static lean_once_cell_t l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__11;
static const lean_string_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "tryInst "};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__12 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__12_value;
static lean_once_cell_t l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__13;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "extra deps for `"};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__0 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__1;
static const lean_string_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "`: "};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__2 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__3;
static const lean_string_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "num insts for `"};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__4 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__5;
static const lean_string_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = ", type: "};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__6 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__6_value;
static lean_once_cell_t l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__7;
static const lean_string_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "plan: "};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__8 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__8_value;
static lean_once_cell_t l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__9;
static const lean_string_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = ", processing: "};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__10 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__10_value;
static lean_once_cell_t l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__11;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__12(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__12___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__10___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__11(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__11_spec__14(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__11_spec__14_spec__26(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__0___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__0___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "derivation plan `"};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___lam__0___closed__1;
static const lean_string_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "` for `"};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___lam__0___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___lam__0___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__3(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__3___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__1_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___closed__0;
static lean_once_cell_t l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0_spec__1___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0_spec__1___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0_spec__1___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__1___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__0;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__1;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__2;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__3;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__4;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__5;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__6;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "failure deriving instance for `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___lam__0___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "added instance of "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = " for  `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__3;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__4_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_withClassInstDeps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_withClassInstDeps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__1(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0(lean_object*);
static const lean_string_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__0_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__0_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__0_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__1_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__0_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__1_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__1_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__2_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__2_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__2_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__3_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__1_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__2_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__3_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__3_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__4_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__3_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 59, 67, 7, 118, 215, 141, 75)}};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__4_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__4_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__5_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__4_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__1_value),LEAN_SCALAR_PTR_LITERAL(49, 58, 181, 5, 236, 53, 126, 112)}};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__5_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__5_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__6_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Util"};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__6_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__6_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__7_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__5_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__6_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(99, 244, 102, 227, 17, 49, 93, 235)}};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__7_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__7_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__8_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__7_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(46, 86, 175, 20, 156, 39, 237, 63)}};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__8_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__8_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__9_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__8_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__2_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(87, 99, 187, 26, 97, 148, 46, 129)}};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__9_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__9_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__10_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__9_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__0_value),LEAN_SCALAR_PTR_LITERAL(25, 196, 28, 65, 54, 184, 83, 124)}};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__10_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__10_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__11_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__10_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__1_value),LEAN_SCALAR_PTR_LITERAL(92, 149, 234, 220, 176, 158, 110, 35)}};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__11_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__11_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__12_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__12_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__12_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__13_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__11_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__12_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(233, 146, 233, 85, 230, 183, 29, 31)}};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__13_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__13_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__14_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__14_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__14_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__15_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__13_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__14_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(4, 25, 214, 139, 169, 123, 212, 253)}};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__15_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__15_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__16_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__15_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__2_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(229, 143, 223, 156, 141, 74, 141, 210)}};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__16_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__16_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__17_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__16_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__0_value),LEAN_SCALAR_PTR_LITERAL(211, 9, 137, 19, 191, 230, 38, 77)}};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__17_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__17_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__18_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__17_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__1_value),LEAN_SCALAR_PTR_LITERAL(30, 189, 234, 214, 39, 149, 2, 26)}};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__18_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__18_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__19_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__18_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__6_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(152, 163, 164, 122, 24, 133, 22, 124)}};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__19_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__19_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__20_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__19_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value),((lean_object*)(((size_t)(1975219684) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(164, 217, 39, 207, 160, 189, 162, 71)}};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__20_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__20_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__21_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__21_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__21_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__22_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__20_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__21_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(11, 204, 139, 154, 41, 189, 163, 36)}};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__22_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__22_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__23_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__23_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__23_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__24_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__22_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__23_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(75, 127, 153, 141, 44, 255, 172, 234)}};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__24_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__24_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__25_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__24_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(94, 92, 131, 114, 55, 232, 140, 2)}};
static const lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__25_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__25_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg(lean_object* v_discr_11_, lean_object* v_as_12_, size_t v_i_13_, size_t v_stop_14_, lean_object* v_b_15_, lean_object* v___y_16_){
_start:
{
uint8_t v___x_18_; 
v___x_18_ = lean_usize_dec_eq(v_i_13_, v_stop_14_);
if (v___x_18_ == 0)
{
size_t v___x_19_; size_t v___x_20_; lean_object* v___x_21_; lean_object* v_fst_22_; lean_object* v_snd_23_; lean_object* v___x_25_; uint8_t v_isShared_26_; uint8_t v_isSharedCheck_47_; 
v___x_19_ = ((size_t)1ULL);
v___x_20_ = lean_usize_sub(v_i_13_, v___x_19_);
v___x_21_ = lean_array_uget(v_as_12_, v___x_20_);
v_fst_22_ = lean_ctor_get(v___x_21_, 0);
v_snd_23_ = lean_ctor_get(v___x_21_, 1);
v_isSharedCheck_47_ = !lean_is_exclusive(v___x_21_);
if (v_isSharedCheck_47_ == 0)
{
v___x_25_ = v___x_21_;
v_isShared_26_ = v_isSharedCheck_47_;
goto v_resetjp_24_;
}
else
{
lean_inc(v_snd_23_);
lean_inc(v_fst_22_);
lean_dec(v___x_21_);
v___x_25_ = lean_box(0);
v_isShared_26_ = v_isSharedCheck_47_;
goto v_resetjp_24_;
}
v_resetjp_24_:
{
lean_object* v_ref_27_; lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_32_; 
v_ref_27_ = lean_ctor_get(v___y_16_, 2);
v___x_28_ = l_Lean_SourceInfo_fromRef(v_ref_27_, v___x_18_);
v___x_29_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__1));
v___x_30_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__2));
lean_inc(v___x_28_);
if (v_isShared_26_ == 0)
{
lean_ctor_set_tag(v___x_25_, 2);
lean_ctor_set(v___x_25_, 1, v___x_30_);
lean_ctor_set(v___x_25_, 0, v___x_28_);
v___x_32_ = v___x_25_;
goto v_reusejp_31_;
}
else
{
lean_object* v_reuseFailAlloc_46_; 
v_reuseFailAlloc_46_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_46_, 0, v___x_28_);
lean_ctor_set(v_reuseFailAlloc_46_, 1, v___x_30_);
v___x_32_ = v_reuseFailAlloc_46_;
goto v_reusejp_31_;
}
v_reusejp_31_:
{
lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; 
v___x_33_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__4));
v___x_34_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__5));
lean_inc_n(v___x_28_, 4);
v___x_35_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_35_, 0, v___x_28_);
lean_ctor_set(v___x_35_, 1, v___x_34_);
v___x_36_ = lean_box(2);
v___x_37_ = l_Lean_Syntax_mkStrLit(v_fst_22_, v___x_36_);
lean_inc(v_discr_11_);
v___x_38_ = l_Lean_Syntax_node3(v___x_28_, v___x_33_, v_discr_11_, v___x_35_, v___x_37_);
v___x_39_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__6));
v___x_40_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_40_, 0, v___x_28_);
lean_ctor_set(v___x_40_, 1, v___x_39_);
v___x_41_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__7));
v___x_42_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_42_, 0, v___x_28_);
lean_ctor_set(v___x_42_, 1, v___x_41_);
v___x_43_ = l_Lean_Syntax_node6(v___x_28_, v___x_29_, v___x_32_, v___x_38_, v___x_40_, v_snd_23_, v___x_42_, v_b_15_);
v_i_13_ = v___x_20_;
v_b_15_ = v___x_43_;
goto _start;
}
}
}
else
{
uint8_t v_tag_48_; 
lean_dec(v_discr_11_);
v_tag_48_ = 0;
struct lean_results_1 _res = {v_b_15_, v_tag_48_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___boxed(lean_object* v_discr_49_, lean_object* v_as_50_, lean_object* v_i_51_, lean_object* v_stop_52_, lean_object* v_b_53_, lean_object* v___y_54_, lean_object* v___y_55_){
_start:
{
size_t v_i_boxed_56_; size_t v_stop_boxed_57_; lean_object* v_res_58_; 
v_i_boxed_56_ = lean_unbox_usize(v_i_51_);
lean_dec(v_i_51_);
v_stop_boxed_57_ = lean_unbox_usize(v_stop_52_);
lean_dec(v_stop_52_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg(v_discr_49_, v_as_50_, v_i_boxed_56_, v_stop_boxed_57_, v_b_53_, v___y_54_);
v_res_58_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_58_, 0, _res.v0);
}
lean_dec_ref(v___y_54_);
lean_dec_ref(v_as_50_);
return v_res_58_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build(lean_object* v_discr_67_, lean_object* v_onFail_68_, lean_object* v_start_69_, lean_object* v_stop_70_, lean_object* v_cases_71_, lean_object* v_a_72_, lean_object* v_a_73_, lean_object* v_a_74_, lean_object* v_a_75_, lean_object* v_a_76_, lean_object* v_a_77_){
_start:
{
lean_object* v___x_79_; lean_object* v___x_80_; uint8_t v___x_81_; 
v___x_79_ = lean_nat_sub(v_stop_70_, v_start_69_);
v___x_80_ = lean_unsigned_to_nat(5u);
v___x_81_ = lean_nat_dec_le(v___x_79_, v___x_80_);
lean_dec(v___x_79_);
if (v___x_81_ == 0)
{
lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v_mid_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v_fst_87_; lean_object* v___x_89_; uint8_t v_isShared_90_; uint8_t v_isSharedCheck_114_; 
v___x_82_ = lean_nat_add(v_start_69_, v_stop_70_);
v___x_83_ = lean_unsigned_to_nat(1u);
v_mid_84_ = lean_nat_shiftr(v___x_82_, v___x_83_);
lean_dec(v___x_82_);
v___x_85_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build___closed__1));
v___x_86_ = lean_array_get(v___x_85_, v_cases_71_, v_mid_84_);
v_fst_87_ = lean_ctor_get(v___x_86_, 0);
v_isSharedCheck_114_ = !lean_is_exclusive(v___x_86_);
if (v_isSharedCheck_114_ == 0)
{
lean_object* v_unused_115_; 
v_unused_115_ = lean_ctor_get(v___x_86_, 1);
lean_dec(v_unused_115_);
v___x_89_ = v___x_86_;
v_isShared_90_ = v_isSharedCheck_114_;
goto v_resetjp_88_;
}
else
{
lean_inc(v_fst_87_);
lean_dec(v___x_86_);
v___x_89_ = lean_box(0);
v_isShared_90_ = v_isSharedCheck_114_;
goto v_resetjp_88_;
}
v_resetjp_88_:
{
lean_object* v___y_91_; uint8_t v___y_92_; 
lean_inc_ref(v_cases_71_);
lean_inc(v_mid_84_);
lean_inc(v_onFail_68_);
lean_inc(v_discr_67_);
{
struct lean_results_1 _res = l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build(v_discr_67_, v_onFail_68_, v_start_69_, v_mid_84_, v_cases_71_, v_a_72_, v_a_73_, v_a_74_, v_a_75_, v_a_76_, v_a_77_);
v___y_91_ = _res.v0;
v___y_92_ = _res.v1;
}
if (v___y_92_ == 0)
{
lean_object* v___y_93_; uint8_t v___y_94_; 
lean_inc(v_discr_67_);
{
struct lean_results_1 _res = l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build(v_discr_67_, v_onFail_68_, v_mid_84_, v_stop_70_, v_cases_71_, v_a_72_, v_a_73_, v_a_74_, v_a_75_, v_a_76_, v_a_77_);
v___y_93_ = _res.v0;
v___y_94_ = _res.v1;
}
if (v___y_94_ == 0)
{
lean_object* v_ref_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_100_; 
v_ref_95_ = lean_ctor_get(v_a_76_, 2);
v___x_96_ = l_Lean_SourceInfo_fromRef(v_ref_95_, v___x_81_);
v___x_97_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__1));
v___x_98_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__2));
lean_inc(v___x_96_);
if (v_isShared_90_ == 0)
{
lean_ctor_set_tag(v___x_89_, 2);
lean_ctor_set(v___x_89_, 1, v___x_98_);
lean_ctor_set(v___x_89_, 0, v___x_96_);
v___x_100_ = v___x_89_;
goto v_reusejp_99_;
}
else
{
lean_object* v_reuseFailAlloc_113_; 
v_reuseFailAlloc_113_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_113_, 0, v___x_96_);
lean_ctor_set(v_reuseFailAlloc_113_, 1, v___x_98_);
v___x_100_ = v_reuseFailAlloc_113_;
goto v_reusejp_99_;
}
v_reusejp_99_:
{
lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; uint8_t v_tag_112_; 
v___x_101_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build___closed__3));
v___x_102_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build___closed__4));
lean_inc_n(v___x_96_, 4);
v___x_103_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_103_, 0, v___x_96_);
lean_ctor_set(v___x_103_, 1, v___x_102_);
v___x_104_ = lean_box(2);
v___x_105_ = l_Lean_Syntax_mkStrLit(v_fst_87_, v___x_104_);
v___x_106_ = l_Lean_Syntax_node3(v___x_96_, v___x_101_, v_discr_67_, v___x_103_, v___x_105_);
v___x_107_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__6));
v___x_108_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_108_, 0, v___x_96_);
lean_ctor_set(v___x_108_, 1, v___x_107_);
v___x_109_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg___closed__7));
v___x_110_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_110_, 0, v___x_96_);
lean_ctor_set(v___x_110_, 1, v___x_109_);
v___x_111_ = l_Lean_Syntax_node6(v___x_96_, v___x_97_, v___x_100_, v___x_106_, v___x_108_, v___y_91_, v___x_110_, v___y_93_);
v_tag_112_ = 0;
struct lean_results_1 _res = {v___x_111_, v_tag_112_};
return _res;
}
}
else
{
lean_dec(v___y_91_);
lean_del_object(v___x_89_);
lean_dec(v_fst_87_);
lean_dec(v_discr_67_);
struct lean_results_1 _res = {v___y_93_, v___y_94_};
return _res;
}
}
else
{
lean_del_object(v___x_89_);
lean_dec(v_fst_87_);
lean_dec(v_mid_84_);
lean_dec_ref(v_cases_71_);
lean_dec(v_stop_70_);
lean_dec(v_onFail_68_);
lean_dec(v_discr_67_);
struct lean_results_1 _res = {v___y_91_, v___y_92_};
return _res;
}
}
}
else
{
lean_object* v___x_116_; lean_object* v_array_117_; lean_object* v_start_118_; lean_object* v_stop_119_; lean_object* v___x_120_; uint8_t v___x_121_; 
v___x_116_ = l_Array_toSubarray___redArg(v_cases_71_, v_start_69_, v_stop_70_);
v_array_117_ = lean_ctor_get(v___x_116_, 0);
lean_inc_ref(v_array_117_);
v_start_118_ = lean_ctor_get(v___x_116_, 1);
lean_inc(v_start_118_);
v_stop_119_ = lean_ctor_get(v___x_116_, 2);
lean_inc(v_stop_119_);
lean_dec_ref(v___x_116_);
v___x_120_ = lean_array_get_size(v_array_117_);
v___x_121_ = lean_nat_dec_le(v_stop_119_, v___x_120_);
if (v___x_121_ == 0)
{
uint8_t v___x_122_; 
lean_dec(v_stop_119_);
v___x_122_ = lean_nat_dec_lt(v_start_118_, v___x_120_);
if (v___x_122_ == 0)
{
uint8_t v_tag_123_; 
lean_dec(v_start_118_);
lean_dec_ref(v_array_117_);
lean_dec(v_discr_67_);
v_tag_123_ = 0;
struct lean_results_1 _res = {v_onFail_68_, v_tag_123_};
return _res;
}
else
{
size_t v___x_124_; size_t v___x_125_; lean_object* v___y_126_; uint8_t v___y_127_; 
v___x_124_ = lean_usize_of_nat(v___x_120_);
v___x_125_ = lean_usize_of_nat(v_start_118_);
lean_dec(v_start_118_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg(v_discr_67_, v_array_117_, v___x_124_, v___x_125_, v_onFail_68_, v_a_76_);
v___y_126_ = _res.v0;
v___y_127_ = _res.v1;
}
lean_dec_ref(v_array_117_);
struct lean_results_1 _res = {v___y_126_, v___y_127_};
return _res;
}
}
else
{
uint8_t v___x_128_; 
v___x_128_ = lean_nat_dec_lt(v_start_118_, v_stop_119_);
if (v___x_128_ == 0)
{
uint8_t v_tag_129_; 
lean_dec(v_stop_119_);
lean_dec(v_start_118_);
lean_dec_ref(v_array_117_);
lean_dec(v_discr_67_);
v_tag_129_ = 0;
struct lean_results_1 _res = {v_onFail_68_, v_tag_129_};
return _res;
}
else
{
size_t v___x_130_; size_t v___x_131_; lean_object* v___y_132_; uint8_t v___y_133_; 
v___x_130_ = lean_usize_of_nat(v_stop_119_);
lean_dec(v_stop_119_);
v___x_131_ = lean_usize_of_nat(v_start_118_);
lean_dec(v_start_118_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg(v_discr_67_, v_array_117_, v___x_130_, v___x_131_, v_onFail_68_, v_a_76_);
v___y_132_ = _res.v0;
v___y_133_ = _res.v1;
}
lean_dec_ref(v_array_117_);
struct lean_results_1 _res = {v___y_132_, v___y_133_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build___boxed(lean_object* v_discr_134_, lean_object* v_onFail_135_, lean_object* v_start_136_, lean_object* v_stop_137_, lean_object* v_cases_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_){
_start:
{
lean_object* v_res_146_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build(v_discr_134_, v_onFail_135_, v_start_136_, v_stop_137_, v_cases_138_, v_a_139_, v_a_140_, v_a_141_, v_a_142_, v_a_143_, v_a_144_);
v_res_146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_146_, 0, _res.v0);
}
lean_dec(v_a_144_);
lean_dec_ref(v_a_143_);
lean_dec(v_a_142_);
lean_dec_ref(v_a_141_);
lean_dec(v_a_140_);
lean_dec_ref(v_a_139_);
return v_res_146_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0(lean_object* v_discr_147_, lean_object* v_as_148_, size_t v_i_149_, size_t v_stop_150_, lean_object* v_b_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___redArg(v_discr_147_, v_as_148_, v_i_149_, v_stop_150_, v_b_151_, v___y_156_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0___boxed(lean_object* v_discr_161_, lean_object* v_as_162_, lean_object* v_i_163_, lean_object* v_stop_164_, lean_object* v_b_165_, lean_object* v___y_166_, lean_object* v___y_167_, lean_object* v___y_168_, lean_object* v___y_169_, lean_object* v___y_170_, lean_object* v___y_171_, lean_object* v___y_172_){
_start:
{
size_t v_i_boxed_173_; size_t v_stop_boxed_174_; lean_object* v_res_175_; 
v_i_boxed_173_ = lean_unbox_usize(v_i_163_);
lean_dec(v_i_163_);
v_stop_boxed_174_ = lean_unbox_usize(v_stop_164_);
lean_dec(v_stop_164_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build_spec__0(v_discr_161_, v_as_162_, v_i_boxed_173_, v_stop_boxed_174_, v_b_165_, v___y_166_, v___y_167_, v___y_168_, v___y_169_, v___y_170_, v___y_171_);
v_res_175_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_175_, 0, _res.v0);
}
lean_dec(v___y_171_);
lean_dec_ref(v___y_170_);
lean_dec(v___y_169_);
lean_dec_ref(v___y_168_);
lean_dec(v___y_167_);
lean_dec_ref(v___y_166_);
lean_dec_ref(v_as_162_);
return v_res_175_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_ConfigEval_makeStringMatcher___lam__0(lean_object* v_c_176_, lean_object* v_c_x27_177_){
_start:
{
lean_object* v_fst_178_; lean_object* v_fst_179_; uint8_t v___x_180_; 
v_fst_178_ = lean_ctor_get(v_c_176_, 0);
v_fst_179_ = lean_ctor_get(v_c_x27_177_, 0);
v___x_180_ = lean_string_dec_lt(v_fst_178_, v_fst_179_);
return v___x_180_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_makeStringMatcher___lam__0___boxed(lean_object* v_c_181_, lean_object* v_c_x27_182_){
_start:
{
uint8_t v_res_183_; lean_object* v_r_184_; 
v_res_183_ = l_Lean_Elab_ConfigEval_makeStringMatcher___lam__0(v_c_181_, v_c_x27_182_);
lean_dec_ref(v_c_x27_182_);
lean_dec_ref(v_c_181_);
v_r_184_ = lean_box(v_res_183_);
return v_r_184_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_ConfigEval_makeStringMatcher_spec__0___redArg(lean_object* v_as_185_, size_t v_lo_186_, size_t v_hi_187_, size_t v_i_188_, size_t v_k_189_){
_start:
{
uint8_t v___x_190_; 
v___x_190_ = lean_usize_dec_lt(v_k_189_, v_hi_187_);
if (v___x_190_ == 0)
{
uint8_t v___x_191_; 
v___x_191_ = lean_usize_dec_eq(v_lo_186_, v_hi_187_);
if (v___x_191_ == 0)
{
lean_object* v_as_192_; uint8_t v___x_193_; 
v_as_192_ = lean_array_uswap(v_as_185_, v_i_188_, v_hi_187_);
v___x_193_ = lean_usize_dec_le(v_hi_187_, v_i_188_);
if (v___x_193_ == 0)
{
lean_object* v___x_194_; size_t v___x_195_; size_t v___x_196_; 
v___x_194_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_ConfigEval_makeStringMatcher_spec__0___redArg(v_as_192_, v_lo_186_, v_i_188_, v_lo_186_, v_lo_186_);
v___x_195_ = ((size_t)1ULL);
v___x_196_ = lean_usize_add(v_i_188_, v___x_195_);
v_as_185_ = v___x_194_;
v_lo_186_ = v___x_196_;
v_i_188_ = v___x_196_;
v_k_189_ = v___x_196_;
goto _start;
}
else
{
return v_as_192_;
}
}
else
{
return v_as_185_;
}
}
else
{
lean_object* v___y_199_; uint8_t v___x_211_; 
v___x_211_ = lean_usize_dec_eq(v_k_189_, v_lo_186_);
if (v___x_211_ == 0)
{
v___y_199_ = v_as_185_;
goto v___jp_198_;
}
else
{
size_t v___x_212_; size_t v___x_213_; size_t v___x_214_; size_t v_mid_215_; lean_object* v___y_217_; lean_object* v___y_223_; lean_object* v___x_228_; lean_object* v___x_229_; uint8_t v___x_230_; 
v___x_212_ = lean_usize_sub(v_hi_187_, v_lo_186_);
v___x_213_ = ((size_t)1ULL);
v___x_214_ = lean_usize_shift_right(v___x_212_, v___x_213_);
v_mid_215_ = lean_usize_add(v_lo_186_, v___x_214_);
v___x_228_ = lean_array_uget_borrowed(v_as_185_, v_mid_215_);
v___x_229_ = lean_array_uget_borrowed(v_as_185_, v_lo_186_);
v___x_230_ = l_Lean_Elab_ConfigEval_makeStringMatcher___lam__0(v___x_228_, v___x_229_);
if (v___x_230_ == 0)
{
v___y_223_ = v_as_185_;
goto v___jp_222_;
}
else
{
lean_object* v___x_231_; 
v___x_231_ = lean_array_uswap(v_as_185_, v_lo_186_, v_mid_215_);
v___y_223_ = v___x_231_;
goto v___jp_222_;
}
v___jp_216_:
{
lean_object* v___x_218_; lean_object* v___x_219_; uint8_t v___x_220_; 
v___x_218_ = lean_array_uget_borrowed(v___y_217_, v_mid_215_);
v___x_219_ = lean_array_uget_borrowed(v___y_217_, v_hi_187_);
v___x_220_ = l_Lean_Elab_ConfigEval_makeStringMatcher___lam__0(v___x_218_, v___x_219_);
if (v___x_220_ == 0)
{
v___y_199_ = v___y_217_;
goto v___jp_198_;
}
else
{
lean_object* v___x_221_; 
v___x_221_ = lean_array_uswap(v___y_217_, v_mid_215_, v_hi_187_);
v___y_199_ = v___x_221_;
goto v___jp_198_;
}
}
v___jp_222_:
{
lean_object* v___x_224_; lean_object* v___x_225_; uint8_t v___x_226_; 
v___x_224_ = lean_array_uget_borrowed(v___y_223_, v_hi_187_);
v___x_225_ = lean_array_uget_borrowed(v___y_223_, v_lo_186_);
v___x_226_ = l_Lean_Elab_ConfigEval_makeStringMatcher___lam__0(v___x_224_, v___x_225_);
if (v___x_226_ == 0)
{
v___y_217_ = v___y_223_;
goto v___jp_216_;
}
else
{
lean_object* v___x_227_; 
v___x_227_ = lean_array_uswap(v___y_223_, v_lo_186_, v_hi_187_);
v___y_217_ = v___x_227_;
goto v___jp_216_;
}
}
}
v___jp_198_:
{
lean_object* v___x_200_; lean_object* v___x_201_; uint8_t v___x_202_; 
v___x_200_ = lean_array_uget_borrowed(v___y_199_, v_k_189_);
v___x_201_ = lean_array_uget_borrowed(v___y_199_, v_hi_187_);
v___x_202_ = l_Lean_Elab_ConfigEval_makeStringMatcher___lam__0(v___x_200_, v___x_201_);
if (v___x_202_ == 0)
{
size_t v___x_203_; size_t v___x_204_; 
v___x_203_ = ((size_t)1ULL);
v___x_204_ = lean_usize_add(v_k_189_, v___x_203_);
v_as_185_ = v___y_199_;
v_k_189_ = v___x_204_;
goto _start;
}
else
{
lean_object* v___x_206_; size_t v___x_207_; size_t v___x_208_; size_t v___x_209_; 
v___x_206_ = lean_array_uswap(v___y_199_, v_i_188_, v_k_189_);
v___x_207_ = ((size_t)1ULL);
v___x_208_ = lean_usize_add(v_i_188_, v___x_207_);
v___x_209_ = lean_usize_add(v_k_189_, v___x_207_);
v_as_185_ = v___x_206_;
v_i_188_ = v___x_208_;
v_k_189_ = v___x_209_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_ConfigEval_makeStringMatcher_spec__0___redArg___boxed(lean_object* v_as_232_, lean_object* v_lo_233_, lean_object* v_hi_234_, lean_object* v_i_235_, lean_object* v_k_236_){
_start:
{
size_t v_lo_boxed_237_; size_t v_hi_boxed_238_; size_t v_i_boxed_239_; size_t v_k_boxed_240_; lean_object* v_res_241_; 
v_lo_boxed_237_ = lean_unbox_usize(v_lo_233_);
lean_dec(v_lo_233_);
v_hi_boxed_238_ = lean_unbox_usize(v_hi_234_);
lean_dec(v_hi_234_);
v_i_boxed_239_ = lean_unbox_usize(v_i_235_);
lean_dec(v_i_235_);
v_k_boxed_240_ = lean_unbox_usize(v_k_236_);
lean_dec(v_k_236_);
v_res_241_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_ConfigEval_makeStringMatcher_spec__0___redArg(v_as_232_, v_lo_boxed_237_, v_hi_boxed_238_, v_i_boxed_239_, v_k_boxed_240_);
return v_res_241_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_makeStringMatcher(lean_object* v_discr_243_, lean_object* v_cases_244_, lean_object* v_onFail_245_, lean_object* v_a_246_, lean_object* v_a_247_, lean_object* v_a_248_, lean_object* v_a_249_, lean_object* v_a_250_, lean_object* v_a_251_){
_start:
{
lean_object* v___x_253_; lean_object* v___y_255_; lean_object* v___x_259_; uint8_t v___x_260_; 
v___x_253_ = lean_unsigned_to_nat(0u);
v___x_259_ = lean_array_get_size(v_cases_244_);
v___x_260_ = lean_nat_dec_eq(v___x_259_, v___x_253_);
if (v___x_260_ == 0)
{
lean_object* v___f_261_; lean_object* v___y_263_; lean_object* v___y_264_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___y_275_; uint8_t v___x_277_; 
v___f_261_ = ((lean_object*)(l_Lean_Elab_ConfigEval_makeStringMatcher___closed__0));
v___x_272_ = lean_unsigned_to_nat(1u);
v___x_273_ = lean_nat_sub(v___x_259_, v___x_272_);
v___x_277_ = lean_nat_dec_le(v___x_253_, v___x_273_);
if (v___x_277_ == 0)
{
lean_inc(v___x_273_);
v___y_275_ = v___x_273_;
goto v___jp_274_;
}
else
{
v___y_275_ = v___x_253_;
goto v___jp_274_;
}
v___jp_262_:
{
size_t v___x_265_; lean_object* v___x_266_; uint8_t v___x_267_; 
v___x_265_ = lean_usize_of_nat(v___x_259_);
v___x_266_ = lean_usize_to_nat(v___x_265_);
v___x_267_ = lean_nat_dec_eq(v___x_266_, v___x_259_);
lean_dec(v___x_266_);
if (v___x_267_ == 0)
{
lean_object* v___x_268_; 
v___x_268_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_261_, v___x_259_, v_cases_244_, v___y_263_, v___y_264_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_264_);
v___y_255_ = v___x_268_;
goto v___jp_254_;
}
else
{
size_t v_lo_269_; size_t v_hi_270_; lean_object* v___x_271_; 
v_lo_269_ = lean_usize_of_nat(v___y_263_);
lean_dec(v___y_263_);
v_hi_270_ = lean_usize_of_nat(v___y_264_);
lean_dec(v___y_264_);
v___x_271_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_ConfigEval_makeStringMatcher_spec__0___redArg(v_cases_244_, v_lo_269_, v_hi_270_, v_lo_269_, v_lo_269_);
v___y_255_ = v___x_271_;
goto v___jp_254_;
}
}
v___jp_274_:
{
uint8_t v___x_276_; 
v___x_276_ = lean_nat_dec_le(v___y_275_, v___x_273_);
if (v___x_276_ == 0)
{
lean_dec(v___x_273_);
lean_inc(v___y_275_);
v___y_263_ = v___y_275_;
v___y_264_ = v___y_275_;
goto v___jp_262_;
}
else
{
v___y_263_ = v___y_275_;
v___y_264_ = v___x_273_;
goto v___jp_262_;
}
}
}
else
{
v___y_255_ = v_cases_244_;
goto v___jp_254_;
}
v___jp_254_:
{
lean_object* v___x_256_; 
v___x_256_ = lean_array_get_size(v___y_255_);
return l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build(v_discr_243_, v_onFail_245_, v___x_253_, v___x_256_, v___y_255_, v_a_246_, v_a_247_, v_a_248_, v_a_249_, v_a_250_, v_a_251_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_makeStringMatcher___boxed(lean_object* v_discr_278_, lean_object* v_cases_279_, lean_object* v_onFail_280_, lean_object* v_a_281_, lean_object* v_a_282_, lean_object* v_a_283_, lean_object* v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_){
_start:
{
lean_object* v_res_288_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_makeStringMatcher(v_discr_278_, v_cases_279_, v_onFail_280_, v_a_281_, v_a_282_, v_a_283_, v_a_284_, v_a_285_, v_a_286_);
v_res_288_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_288_, 0, _res.v0);
}
lean_dec(v_a_286_);
lean_dec_ref(v_a_285_);
lean_dec(v_a_284_);
lean_dec_ref(v_a_283_);
lean_dec(v_a_282_);
lean_dec_ref(v_a_281_);
return v_res_288_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_ConfigEval_makeStringMatcher_spec__0(lean_object* v_n_289_, lean_object* v_as_290_, size_t v_lo_291_, size_t v_hi_292_, size_t v_i_293_, size_t v_k_294_, lean_object* v_hli_295_, lean_object* v_hik_296_, lean_object* v_hkh_297_, lean_object* v_hhn_298_){
_start:
{
lean_object* v___x_299_; 
v___x_299_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_ConfigEval_makeStringMatcher_spec__0___redArg(v_as_290_, v_lo_291_, v_hi_292_, v_i_293_, v_k_294_);
return v___x_299_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_ConfigEval_makeStringMatcher_spec__0___boxed(lean_object* v_n_300_, lean_object* v_as_301_, lean_object* v_lo_302_, lean_object* v_hi_303_, lean_object* v_i_304_, lean_object* v_k_305_, lean_object* v_hli_306_, lean_object* v_hik_307_, lean_object* v_hkh_308_, lean_object* v_hhn_309_){
_start:
{
size_t v_lo_boxed_310_; size_t v_hi_boxed_311_; size_t v_i_boxed_312_; size_t v_k_boxed_313_; lean_object* v_res_314_; 
v_lo_boxed_310_ = lean_unbox_usize(v_lo_302_);
lean_dec(v_lo_302_);
v_hi_boxed_311_ = lean_unbox_usize(v_hi_303_);
lean_dec(v_hi_303_);
v_i_boxed_312_ = lean_unbox_usize(v_i_304_);
lean_dec(v_i_304_);
v_k_boxed_313_ = lean_unbox_usize(v_k_305_);
lean_dec(v_k_305_);
v_res_314_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_ConfigEval_makeStringMatcher_spec__0(v_n_300_, v_as_301_, v_lo_boxed_310_, v_hi_boxed_311_, v_i_boxed_312_, v_k_boxed_313_, v_hli_306_, v_hik_307_, v_hkh_308_, v_hhn_309_);
lean_dec(v_n_300_);
return v_res_314_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__3(void){
_start:
{
lean_object* v___x_320_; lean_object* v___x_321_; 
v___x_320_ = l_Lean_maxRecDepthErrorMessage;
v___x_321_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_321_, 0, v___x_320_);
return v___x_321_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__4(void){
_start:
{
lean_object* v___x_322_; lean_object* v___x_323_; 
v___x_322_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__3);
v___x_323_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_323_, 0, v___x_322_);
return v___x_323_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__5(void){
_start:
{
lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; 
v___x_324_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__4);
v___x_325_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__2));
v___x_326_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_326_, 0, v___x_325_);
lean_ctor_set(v___x_326_, 1, v___x_324_);
return v___x_326_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg(lean_object* v_ref_327_){
_start:
{
lean_object* v___x_329_; lean_object* v___x_330_; uint8_t v_tag_331_; 
v___x_329_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___closed__5);
v___x_330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_330_, 0, v_ref_327_);
lean_ctor_set(v___x_330_, 1, v___x_329_);
v_tag_331_ = 1;
struct lean_results_1 _res = {v___x_330_, v_tag_331_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg___boxed(lean_object* v_ref_332_, lean_object* v___y_333_){
_start:
{
lean_object* v_res_334_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg(v_ref_332_);
v_res_334_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_334_, 0, _res.v0);
}
return v_res_334_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6(lean_object* v_00_u03b1_335_, lean_object* v_ref_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg(v_ref_336_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___boxed(lean_object* v_00_u03b1_346_, lean_object* v_ref_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_){
_start:
{
lean_object* v_res_355_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6(v_00_u03b1_346_, v_ref_347_, v___y_348_, v___y_349_, v___y_350_, v___y_351_, v___y_352_, v___y_353_);
v_res_355_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_355_, 0, _res.v0);
}
lean_dec(v___y_353_);
lean_dec_ref(v___y_352_);
lean_dec(v___y_351_);
lean_dec_ref(v___y_350_);
lean_dec(v___y_349_);
lean_dec_ref(v___y_348_);
return v_res_355_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___lam__0(lean_object* v_cls_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_){
_start:
{
lean_object* v_toCold_367_; lean_object* v_options_368_; uint8_t v_hasTrace_369_; 
v_toCold_367_ = lean_ctor_get(v___y_364_, 0);
v_options_368_ = lean_ctor_get(v_toCold_367_, 2);
v_hasTrace_369_ = lean_ctor_get_uint8(v_options_368_, sizeof(void*)*1);
if (v_hasTrace_369_ == 0)
{
uint8_t v_tag_370_; lean_object* v___x_371_; 
lean_dec(v_cls_359_);
v_tag_370_ = 0;
v___x_371_ = lean_box(v_hasTrace_369_);
struct lean_results_1 _res = {v___x_371_, v_tag_370_};
return _res;
}
else
{
lean_object* v_inheritedTraceOptions_372_; lean_object* v___x_373_; lean_object* v___x_374_; uint8_t v___x_375_; uint8_t v_tag_376_; lean_object* v___x_377_; 
v_inheritedTraceOptions_372_ = lean_ctor_get(v_toCold_367_, 11);
v___x_373_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___lam__0___closed__1));
v___x_374_ = l_Lean_Name_append(v___x_373_, v_cls_359_);
v___x_375_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_372_, v_options_368_, v___x_374_);
lean_dec(v___x_374_);
v_tag_376_ = 0;
v___x_377_ = lean_box(v___x_375_);
struct lean_results_1 _res = {v___x_377_, v_tag_376_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___lam__0___boxed(lean_object* v_cls_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_, lean_object* v___y_385_){
_start:
{
lean_object* v_res_386_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___lam__0(v_cls_378_, v___y_379_, v___y_380_, v___y_381_, v___y_382_, v___y_383_, v___y_384_);
v_res_386_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_386_, 0, _res.v0);
}
lean_dec(v___y_384_);
lean_dec_ref(v___y_383_);
lean_dec(v___y_382_);
lean_dec_ref(v___y_381_);
lean_dec(v___y_380_);
lean_dec_ref(v___y_379_);
return v_res_386_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__16(lean_object* v_as_390_, size_t v_sz_391_, size_t v_i_392_, lean_object* v_b_393_){
_start:
{
uint8_t v___x_394_; 
v___x_394_ = lean_usize_dec_lt(v_i_392_, v_sz_391_);
if (v___x_394_ == 0)
{
lean_inc_ref(v_b_393_);
return v_b_393_;
}
else
{
lean_object* v___x_395_; lean_object* v_a_396_; uint8_t v___x_397_; 
v___x_395_ = lean_box(0);
v_a_396_ = lean_array_uget_borrowed(v_as_390_, v_i_392_);
v___x_397_ = l_Lean_Expr_hasMVar(v_a_396_);
if (v___x_397_ == 0)
{
lean_object* v___x_398_; size_t v___x_399_; size_t v___x_400_; 
v___x_398_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__16___closed__0));
v___x_399_ = ((size_t)1ULL);
v___x_400_ = lean_usize_add(v_i_392_, v___x_399_);
v_i_392_ = v___x_400_;
v_b_393_ = v___x_398_;
goto _start;
}
else
{
lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; 
lean_inc(v_a_396_);
v___x_402_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_402_, 0, v_a_396_);
v___x_403_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_403_, 0, v___x_402_);
v___x_404_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_404_, 0, v___x_403_);
lean_ctor_set(v___x_404_, 1, v___x_395_);
return v___x_404_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__16___boxed(lean_object* v_as_405_, lean_object* v_sz_406_, lean_object* v_i_407_, lean_object* v_b_408_){
_start:
{
size_t v_sz_boxed_409_; size_t v_i_boxed_410_; lean_object* v_res_411_; 
v_sz_boxed_409_ = lean_unbox_usize(v_sz_406_);
lean_dec(v_sz_406_);
v_i_boxed_410_ = lean_unbox_usize(v_i_407_);
lean_dec(v_i_407_);
v_res_411_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__16(v_as_405_, v_sz_boxed_409_, v_i_boxed_410_, v_b_408_);
lean_dec_ref(v_b_408_);
lean_dec_ref(v_as_405_);
return v_res_411_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__0_spec__0(lean_object* v_a_412_, lean_object* v_as_413_, size_t v_i_414_, size_t v_stop_415_){
_start:
{
uint8_t v___x_416_; 
v___x_416_ = lean_usize_dec_eq(v_i_414_, v_stop_415_);
if (v___x_416_ == 0)
{
lean_object* v___x_417_; uint8_t v___x_418_; 
v___x_417_ = lean_array_uget_borrowed(v_as_413_, v_i_414_);
v___x_418_ = lean_expr_eqv(v_a_412_, v___x_417_);
if (v___x_418_ == 0)
{
size_t v___x_419_; size_t v___x_420_; 
v___x_419_ = ((size_t)1ULL);
v___x_420_ = lean_usize_add(v_i_414_, v___x_419_);
v_i_414_ = v___x_420_;
goto _start;
}
else
{
return v___x_418_;
}
}
else
{
uint8_t v___x_422_; 
v___x_422_ = 0;
return v___x_422_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__0_spec__0___boxed(lean_object* v_a_423_, lean_object* v_as_424_, lean_object* v_i_425_, lean_object* v_stop_426_){
_start:
{
size_t v_i_boxed_427_; size_t v_stop_boxed_428_; uint8_t v_res_429_; lean_object* v_r_430_; 
v_i_boxed_427_ = lean_unbox_usize(v_i_425_);
lean_dec(v_i_425_);
v_stop_boxed_428_ = lean_unbox_usize(v_stop_426_);
lean_dec(v_stop_426_);
v_res_429_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__0_spec__0(v_a_423_, v_as_424_, v_i_boxed_427_, v_stop_boxed_428_);
lean_dec_ref(v_as_424_);
lean_dec_ref(v_a_423_);
v_r_430_ = lean_box(v_res_429_);
return v_r_430_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__0(lean_object* v_as_431_, lean_object* v_a_432_){
_start:
{
lean_object* v___x_433_; lean_object* v___x_434_; uint8_t v___x_435_; 
v___x_433_ = lean_unsigned_to_nat(0u);
v___x_434_ = lean_array_get_size(v_as_431_);
v___x_435_ = lean_nat_dec_lt(v___x_433_, v___x_434_);
if (v___x_435_ == 0)
{
return v___x_435_;
}
else
{
size_t v___x_436_; size_t v___x_437_; uint8_t v___x_438_; 
v___x_436_ = ((size_t)0ULL);
v___x_437_ = lean_usize_of_nat(v___x_434_);
v___x_438_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__0_spec__0(v_a_432_, v_as_431_, v___x_436_, v___x_437_);
return v___x_438_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__0___boxed(lean_object* v_as_439_, lean_object* v_a_440_){
_start:
{
uint8_t v_res_441_; lean_object* v_r_442_; 
v_res_441_ = l_Array_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__0(v_as_439_, v_a_440_);
lean_dec_ref(v_a_440_);
lean_dec_ref(v_as_439_);
v_r_442_ = lean_box(v_res_441_);
return v_r_442_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__15(lean_object* v_plan_443_, lean_object* v_as_444_, size_t v_i_445_, size_t v_stop_446_, lean_object* v_b_447_){
_start:
{
lean_object* v___y_449_; uint8_t v___x_453_; 
v___x_453_ = lean_usize_dec_eq(v_i_445_, v_stop_446_);
if (v___x_453_ == 0)
{
lean_object* v___x_454_; uint8_t v___x_455_; 
v___x_454_ = lean_array_uget_borrowed(v_as_444_, v_i_445_);
v___x_455_ = l_Array_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__0(v_plan_443_, v___x_454_);
if (v___x_455_ == 0)
{
lean_object* v___x_456_; 
lean_inc(v___x_454_);
v___x_456_ = lean_array_push(v_b_447_, v___x_454_);
v___y_449_ = v___x_456_;
goto v___jp_448_;
}
else
{
v___y_449_ = v_b_447_;
goto v___jp_448_;
}
}
else
{
return v_b_447_;
}
v___jp_448_:
{
size_t v___x_450_; size_t v___x_451_; 
v___x_450_ = ((size_t)1ULL);
v___x_451_ = lean_usize_add(v_i_445_, v___x_450_);
v_i_445_ = v___x_451_;
v_b_447_ = v___y_449_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__15___boxed(lean_object* v_plan_457_, lean_object* v_as_458_, lean_object* v_i_459_, lean_object* v_stop_460_, lean_object* v_b_461_){
_start:
{
size_t v_i_boxed_462_; size_t v_stop_boxed_463_; lean_object* v_res_464_; 
v_i_boxed_462_ = lean_unbox_usize(v_i_459_);
lean_dec(v_i_459_);
v_stop_boxed_463_ = lean_unbox_usize(v_stop_460_);
lean_dec(v_stop_460_);
v_res_464_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__15(v_plan_457_, v_as_458_, v_i_boxed_462_, v_stop_boxed_463_, v_b_461_);
lean_dec_ref(v_as_458_);
lean_dec_ref(v_plan_457_);
return v_res_464_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__10___redArg(lean_object* v_a_465_, lean_object* v_x_466_){
_start:
{
if (!lean_is_scalar(v_x_466_))
{
lean_object* v_key_468_; lean_object* v_tail_469_; uint8_t v___x_470_; 
v_key_468_ = lean_ctor_get(v_x_466_, 0);
v_tail_469_ = lean_ctor_get(v_x_466_, 2);
v___x_470_ = lean_expr_eqv(v_key_468_, v_a_465_);
if (v___x_470_ == 0)
{
v_x_466_ = v_tail_469_;
goto _start;
}
else
{
return v___x_470_;
}
}
else
{
uint8_t v___x_467_; 
v___x_467_ = 0;
return v___x_467_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__10___redArg___boxed(lean_object* v_a_472_, lean_object* v_x_473_){
_start:
{
uint8_t v_res_474_; lean_object* v_r_475_; 
v_res_474_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__10___redArg(v_a_472_, v_x_473_);
lean_dec(v_x_473_);
lean_dec_ref(v_a_472_);
v_r_475_ = lean_box(v_res_474_);
return v_r_475_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__12___redArg(lean_object* v_m_476_, lean_object* v_a_477_){
_start:
{
lean_object* v_buckets_478_; lean_object* v___x_479_; uint64_t v___x_480_; uint64_t v___x_481_; uint64_t v___x_482_; uint64_t v_fold_483_; uint64_t v___x_484_; uint64_t v___x_485_; uint64_t v___x_486_; size_t v___x_487_; size_t v___x_488_; size_t v___x_489_; size_t v___x_490_; size_t v___x_491_; lean_object* v___x_492_; uint8_t v___x_493_; 
v_buckets_478_ = lean_ctor_get(v_m_476_, 1);
v___x_479_ = lean_array_get_size(v_buckets_478_);
v___x_480_ = l_Lean_Expr_hash(v_a_477_);
v___x_481_ = 32ULL;
v___x_482_ = lean_uint64_shift_right(v___x_480_, v___x_481_);
v_fold_483_ = lean_uint64_xor(v___x_480_, v___x_482_);
v___x_484_ = 16ULL;
v___x_485_ = lean_uint64_shift_right(v_fold_483_, v___x_484_);
v___x_486_ = lean_uint64_xor(v_fold_483_, v___x_485_);
v___x_487_ = lean_uint64_to_usize(v___x_486_);
v___x_488_ = lean_usize_of_nat(v___x_479_);
v___x_489_ = ((size_t)1ULL);
v___x_490_ = lean_usize_sub(v___x_488_, v___x_489_);
v___x_491_ = lean_usize_land(v___x_487_, v___x_490_);
v___x_492_ = lean_array_uget_borrowed(v_buckets_478_, v___x_491_);
v___x_493_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__10___redArg(v_a_477_, v___x_492_);
return v___x_493_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__12___redArg___boxed(lean_object* v_m_494_, lean_object* v_a_495_){
_start:
{
uint8_t v_res_496_; lean_object* v_r_497_; 
v_res_496_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__12___redArg(v_m_494_, v_a_495_);
lean_dec_ref(v_a_495_);
lean_dec_ref(v_m_494_);
v_r_497_ = lean_box(v_res_496_);
return v_r_497_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__13(lean_object* v_processing_498_, lean_object* v_as_499_, size_t v_sz_500_, size_t v_i_501_, lean_object* v_b_502_){
_start:
{
uint8_t v___x_503_; 
v___x_503_ = lean_usize_dec_lt(v_i_501_, v_sz_500_);
if (v___x_503_ == 0)
{
lean_inc_ref(v_b_502_);
return v_b_502_;
}
else
{
lean_object* v___x_504_; lean_object* v_a_505_; uint8_t v___x_506_; 
v___x_504_ = lean_box(0);
v_a_505_ = lean_array_uget_borrowed(v_as_499_, v_i_501_);
v___x_506_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__12___redArg(v_processing_498_, v_a_505_);
if (v___x_506_ == 0)
{
lean_object* v___x_507_; size_t v___x_508_; size_t v___x_509_; 
v___x_507_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__16___closed__0));
v___x_508_ = ((size_t)1ULL);
v___x_509_ = lean_usize_add(v_i_501_, v___x_508_);
v_i_501_ = v___x_509_;
v_b_502_ = v___x_507_;
goto _start;
}
else
{
lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; 
lean_inc(v_a_505_);
v___x_511_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_511_, 0, v_a_505_);
v___x_512_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_512_, 0, v___x_511_);
v___x_513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_513_, 0, v___x_512_);
lean_ctor_set(v___x_513_, 1, v___x_504_);
return v___x_513_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__13___boxed(lean_object* v_processing_514_, lean_object* v_as_515_, lean_object* v_sz_516_, lean_object* v_i_517_, lean_object* v_b_518_){
_start:
{
size_t v_sz_boxed_519_; size_t v_i_boxed_520_; lean_object* v_res_521_; 
v_sz_boxed_519_ = lean_unbox_usize(v_sz_516_);
lean_dec(v_sz_516_);
v_i_boxed_520_ = lean_unbox_usize(v_i_517_);
lean_dec(v_i_517_);
v_res_521_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__13(v_processing_514_, v_as_515_, v_sz_boxed_519_, v_i_boxed_520_, v_b_518_);
lean_dec_ref(v_b_518_);
lean_dec_ref(v_as_515_);
lean_dec_ref(v_processing_514_);
return v_res_521_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__11_spec__14_spec__26___redArg(lean_object* v_x_522_, lean_object* v_x_523_){
_start:
{
if (!lean_is_scalar(v_x_523_))
{
lean_object* v_key_524_; lean_object* v_value_525_; lean_object* v_tail_526_; lean_object* v___x_528_; uint8_t v_isShared_529_; uint8_t v_isSharedCheck_549_; 
v_key_524_ = lean_ctor_get(v_x_523_, 0);
v_value_525_ = lean_ctor_get(v_x_523_, 1);
v_tail_526_ = lean_ctor_get(v_x_523_, 2);
v_isSharedCheck_549_ = !lean_is_exclusive(v_x_523_);
if (v_isSharedCheck_549_ == 0)
{
v___x_528_ = v_x_523_;
v_isShared_529_ = v_isSharedCheck_549_;
goto v_resetjp_527_;
}
else
{
lean_inc(v_tail_526_);
lean_inc(v_value_525_);
lean_inc(v_key_524_);
lean_dec(v_x_523_);
v___x_528_ = lean_box(0);
v_isShared_529_ = v_isSharedCheck_549_;
goto v_resetjp_527_;
}
v_resetjp_527_:
{
lean_object* v___x_530_; uint64_t v___x_531_; uint64_t v___x_532_; uint64_t v___x_533_; uint64_t v_fold_534_; uint64_t v___x_535_; uint64_t v___x_536_; uint64_t v___x_537_; size_t v___x_538_; size_t v___x_539_; size_t v___x_540_; size_t v___x_541_; size_t v___x_542_; lean_object* v___x_543_; lean_object* v___x_545_; 
v___x_530_ = lean_array_get_size(v_x_522_);
v___x_531_ = l_Lean_Expr_hash(v_key_524_);
v___x_532_ = 32ULL;
v___x_533_ = lean_uint64_shift_right(v___x_531_, v___x_532_);
v_fold_534_ = lean_uint64_xor(v___x_531_, v___x_533_);
v___x_535_ = 16ULL;
v___x_536_ = lean_uint64_shift_right(v_fold_534_, v___x_535_);
v___x_537_ = lean_uint64_xor(v_fold_534_, v___x_536_);
v___x_538_ = lean_uint64_to_usize(v___x_537_);
v___x_539_ = lean_usize_of_nat(v___x_530_);
v___x_540_ = ((size_t)1ULL);
v___x_541_ = lean_usize_sub(v___x_539_, v___x_540_);
v___x_542_ = lean_usize_land(v___x_538_, v___x_541_);
v___x_543_ = lean_array_uget_borrowed(v_x_522_, v___x_542_);
lean_inc(v___x_543_);
if (v_isShared_529_ == 0)
{
lean_ctor_set(v___x_528_, 2, v___x_543_);
v___x_545_ = v___x_528_;
goto v_reusejp_544_;
}
else
{
lean_object* v_reuseFailAlloc_548_; 
v_reuseFailAlloc_548_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_548_, 0, v_key_524_);
lean_ctor_set(v_reuseFailAlloc_548_, 1, v_value_525_);
lean_ctor_set(v_reuseFailAlloc_548_, 2, v___x_543_);
v___x_545_ = v_reuseFailAlloc_548_;
goto v_reusejp_544_;
}
v_reusejp_544_:
{
lean_object* v___x_546_; 
v___x_546_ = lean_array_uset(v_x_522_, v___x_542_, v___x_545_);
v_x_522_ = v___x_546_;
v_x_523_ = v_tail_526_;
goto _start;
}
}
}
else
{
return v_x_522_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__11_spec__14___redArg(lean_object* v_i_550_, lean_object* v_source_551_, lean_object* v_target_552_){
_start:
{
lean_object* v___x_553_; uint8_t v___x_554_; 
v___x_553_ = lean_array_get_size(v_source_551_);
v___x_554_ = lean_nat_dec_lt(v_i_550_, v___x_553_);
if (v___x_554_ == 0)
{
lean_dec_ref(v_source_551_);
lean_dec(v_i_550_);
return v_target_552_;
}
else
{
lean_object* v_xs_555_; lean_object* v_es_556_; lean_object* v___x_557_; lean_object* v_source_558_; lean_object* v_target_559_; lean_object* v___x_560_; lean_object* v___x_561_; 
v_xs_555_ = lean_ensure_exclusive_array(v_source_551_);
v_es_556_ = lean_array_fget_borrowed(v_xs_555_, v_i_550_);
v___x_557_ = lean_box(0);
v_source_558_ = lean_array_fset_exclusive_no_dec(v_xs_555_, v_i_550_, v___x_557_);
v_target_559_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__11_spec__14_spec__26___redArg(v_target_552_, v_es_556_);
v___x_560_ = lean_unsigned_to_nat(1u);
v___x_561_ = lean_nat_add(v_i_550_, v___x_560_);
lean_dec(v_i_550_);
v_i_550_ = v___x_561_;
v_source_551_ = v_source_558_;
v_target_552_ = v_target_559_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__11___redArg(lean_object* v_data_563_){
_start:
{
lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v_nbuckets_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; 
v___x_564_ = lean_array_get_size(v_data_563_);
v___x_565_ = lean_unsigned_to_nat(2u);
v_nbuckets_566_ = lean_nat_mul(v___x_564_, v___x_565_);
v___x_567_ = lean_unsigned_to_nat(0u);
v___x_568_ = lean_box(0);
v___x_569_ = lean_mk_array(v_nbuckets_566_, v___x_568_);
v___x_570_ = lean_array_propagate_mark(v_data_563_, v___x_569_);
v___x_571_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__11_spec__14___redArg(v___x_567_, v_data_563_, v___x_570_);
return v___x_571_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8___redArg(lean_object* v_m_572_, lean_object* v_a_573_, lean_object* v_b_574_){
_start:
{
lean_object* v_size_575_; lean_object* v_buckets_576_; lean_object* v___x_577_; uint64_t v___x_578_; uint64_t v___x_579_; uint64_t v___x_580_; uint64_t v_fold_581_; uint64_t v___x_582_; uint64_t v___x_583_; uint64_t v___x_584_; size_t v___x_585_; size_t v___x_586_; size_t v___x_587_; size_t v___x_588_; size_t v___x_589_; lean_object* v_bkt_590_; uint8_t v___x_591_; 
v_size_575_ = lean_ctor_get(v_m_572_, 0);
v_buckets_576_ = lean_ctor_get(v_m_572_, 1);
v___x_577_ = lean_array_get_size(v_buckets_576_);
v___x_578_ = l_Lean_Expr_hash(v_a_573_);
v___x_579_ = 32ULL;
v___x_580_ = lean_uint64_shift_right(v___x_578_, v___x_579_);
v_fold_581_ = lean_uint64_xor(v___x_578_, v___x_580_);
v___x_582_ = 16ULL;
v___x_583_ = lean_uint64_shift_right(v_fold_581_, v___x_582_);
v___x_584_ = lean_uint64_xor(v_fold_581_, v___x_583_);
v___x_585_ = lean_uint64_to_usize(v___x_584_);
v___x_586_ = lean_usize_of_nat(v___x_577_);
v___x_587_ = ((size_t)1ULL);
v___x_588_ = lean_usize_sub(v___x_586_, v___x_587_);
v___x_589_ = lean_usize_land(v___x_585_, v___x_588_);
v_bkt_590_ = lean_array_uget_borrowed(v_buckets_576_, v___x_589_);
v___x_591_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__10___redArg(v_a_573_, v_bkt_590_);
if (v___x_591_ == 0)
{
lean_object* v___x_593_; uint8_t v_isShared_594_; uint8_t v_isSharedCheck_612_; 
lean_inc_ref(v_buckets_576_);
lean_inc(v_size_575_);
v_isSharedCheck_612_ = !lean_is_exclusive(v_m_572_);
if (v_isSharedCheck_612_ == 0)
{
lean_object* v_unused_613_; lean_object* v_unused_614_; 
v_unused_613_ = lean_ctor_get(v_m_572_, 1);
lean_dec(v_unused_613_);
v_unused_614_ = lean_ctor_get(v_m_572_, 0);
lean_dec(v_unused_614_);
v___x_593_ = v_m_572_;
v_isShared_594_ = v_isSharedCheck_612_;
goto v_resetjp_592_;
}
else
{
lean_dec(v_m_572_);
v___x_593_ = lean_box(0);
v_isShared_594_ = v_isSharedCheck_612_;
goto v_resetjp_592_;
}
v_resetjp_592_:
{
lean_object* v___x_595_; lean_object* v_size_x27_596_; lean_object* v___x_597_; lean_object* v_buckets_x27_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; uint8_t v___x_604_; 
v___x_595_ = lean_unsigned_to_nat(1u);
v_size_x27_596_ = lean_nat_add(v_size_575_, v___x_595_);
lean_dec(v_size_575_);
lean_inc(v_bkt_590_);
v___x_597_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_597_, 0, v_a_573_);
lean_ctor_set(v___x_597_, 1, v_b_574_);
lean_ctor_set(v___x_597_, 2, v_bkt_590_);
v_buckets_x27_598_ = lean_array_uset(v_buckets_576_, v___x_589_, v___x_597_);
v___x_599_ = lean_unsigned_to_nat(4u);
v___x_600_ = lean_nat_mul(v_size_x27_596_, v___x_599_);
v___x_601_ = lean_unsigned_to_nat(3u);
v___x_602_ = lean_nat_div(v___x_600_, v___x_601_);
lean_dec(v___x_600_);
v___x_603_ = lean_array_get_size(v_buckets_x27_598_);
v___x_604_ = lean_nat_dec_le(v___x_602_, v___x_603_);
lean_dec(v___x_602_);
if (v___x_604_ == 0)
{
lean_object* v_val_605_; lean_object* v___x_607_; 
v_val_605_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__11___redArg(v_buckets_x27_598_);
if (v_isShared_594_ == 0)
{
lean_ctor_set(v___x_593_, 1, v_val_605_);
lean_ctor_set(v___x_593_, 0, v_size_x27_596_);
v___x_607_ = v___x_593_;
goto v_reusejp_606_;
}
else
{
lean_object* v_reuseFailAlloc_608_; 
v_reuseFailAlloc_608_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_608_, 0, v_size_x27_596_);
lean_ctor_set(v_reuseFailAlloc_608_, 1, v_val_605_);
v___x_607_ = v_reuseFailAlloc_608_;
goto v_reusejp_606_;
}
v_reusejp_606_:
{
return v___x_607_;
}
}
else
{
lean_object* v___x_610_; 
if (v_isShared_594_ == 0)
{
lean_ctor_set(v___x_593_, 1, v_buckets_x27_598_);
lean_ctor_set(v___x_593_, 0, v_size_x27_596_);
v___x_610_ = v___x_593_;
goto v_reusejp_609_;
}
else
{
lean_object* v_reuseFailAlloc_611_; 
v_reuseFailAlloc_611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_611_, 0, v_size_x27_596_);
lean_ctor_set(v_reuseFailAlloc_611_, 1, v_buckets_x27_598_);
v___x_610_ = v_reuseFailAlloc_611_;
goto v_reusejp_609_;
}
v_reusejp_609_:
{
return v___x_610_;
}
}
}
}
else
{
lean_dec(v_b_574_);
lean_dec_ref(v_a_573_);
return v_m_572_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__9___redArg(lean_object* v_e_615_, lean_object* v___y_616_){
_start:
{
uint8_t v___x_618_; 
v___x_618_ = l_Lean_Expr_hasMVar(v_e_615_);
if (v___x_618_ == 0)
{
uint8_t v_tag_619_; 
v_tag_619_ = 0;
struct lean_results_1 _res = {v_e_615_, v_tag_619_};
return _res;
}
else
{
lean_object* v___x_620_; lean_object* v_mctx_621_; lean_object* v___x_622_; lean_object* v_fst_623_; lean_object* v_snd_624_; lean_object* v___x_625_; lean_object* v_cache_626_; lean_object* v_zetaDeltaFVarIds_627_; lean_object* v_postponed_628_; lean_object* v_diag_629_; lean_object* v___x_631_; uint8_t v_isShared_632_; uint8_t v_isSharedCheck_638_; 
v___x_620_ = lean_st_ref_get(v___y_616_);
v_mctx_621_ = lean_ctor_get(v___x_620_, 0);
lean_inc_ref(v_mctx_621_);
lean_dec(v___x_620_);
v___x_622_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_615_, v_mctx_621_);
v_fst_623_ = lean_ctor_get(v___x_622_, 0);
lean_inc(v_fst_623_);
v_snd_624_ = lean_ctor_get(v___x_622_, 1);
lean_inc(v_snd_624_);
lean_dec_ref(v___x_622_);
v___x_625_ = lean_st_ref_take(v___y_616_);
v_cache_626_ = lean_ctor_get(v___x_625_, 1);
v_zetaDeltaFVarIds_627_ = lean_ctor_get(v___x_625_, 2);
v_postponed_628_ = lean_ctor_get(v___x_625_, 3);
v_diag_629_ = lean_ctor_get(v___x_625_, 4);
v_isSharedCheck_638_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_638_ == 0)
{
lean_object* v_unused_639_; 
v_unused_639_ = lean_ctor_get(v___x_625_, 0);
lean_dec(v_unused_639_);
v___x_631_ = v___x_625_;
v_isShared_632_ = v_isSharedCheck_638_;
goto v_resetjp_630_;
}
else
{
lean_inc(v_diag_629_);
lean_inc(v_postponed_628_);
lean_inc(v_zetaDeltaFVarIds_627_);
lean_inc(v_cache_626_);
lean_dec(v___x_625_);
v___x_631_ = lean_box(0);
v_isShared_632_ = v_isSharedCheck_638_;
goto v_resetjp_630_;
}
v_resetjp_630_:
{
lean_object* v___x_634_; 
if (v_isShared_632_ == 0)
{
lean_ctor_set(v___x_631_, 0, v_snd_624_);
v___x_634_ = v___x_631_;
goto v_reusejp_633_;
}
else
{
lean_object* v_reuseFailAlloc_637_; 
v_reuseFailAlloc_637_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_637_, 0, v_snd_624_);
lean_ctor_set(v_reuseFailAlloc_637_, 1, v_cache_626_);
lean_ctor_set(v_reuseFailAlloc_637_, 2, v_zetaDeltaFVarIds_627_);
lean_ctor_set(v_reuseFailAlloc_637_, 3, v_postponed_628_);
lean_ctor_set(v_reuseFailAlloc_637_, 4, v_diag_629_);
v___x_634_ = v_reuseFailAlloc_637_;
goto v_reusejp_633_;
}
v_reusejp_633_:
{
lean_object* v___x_635_; uint8_t v_tag_636_; 
v___x_635_ = lean_st_ref_put(v___y_616_, v___x_634_);
v_tag_636_ = 0;
struct lean_results_1 _res = {v_fst_623_, v_tag_636_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__9___redArg___boxed(lean_object* v_e_640_, lean_object* v___y_641_, lean_object* v___y_642_){
_start:
{
lean_object* v_res_643_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__9___redArg(v_e_640_, v___y_641_);
v_res_643_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_643_, 0, _res.v0);
}
lean_dec(v___y_641_);
return v_res_643_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__10(size_t v_sz_644_, size_t v_i_645_, lean_object* v_bs_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_, lean_object* v___y_652_){
_start:
{
uint8_t v___x_654_; 
v___x_654_ = lean_usize_dec_lt(v_i_645_, v_sz_644_);
if (v___x_654_ == 0)
{
uint8_t v_tag_655_; 
v_tag_655_ = 0;
struct lean_results_1 _res = {v_bs_646_, v_tag_655_};
return _res;
}
else
{
lean_object* v_v_656_; lean_object* v___x_657_; lean_object* v_bs_x27_658_; lean_object* v___y_659_; uint8_t v___y_660_; 
v_v_656_ = lean_array_uget(v_bs_646_, v_i_645_);
v___x_657_ = lean_unsigned_to_nat(0u);
v_bs_x27_658_ = lean_array_uset(v_bs_646_, v_i_645_, v___x_657_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__9___redArg(v_v_656_, v___y_650_);
v___y_659_ = _res.v0;
v___y_660_ = _res.v1;
}
if (v___y_660_ == 0)
{
size_t v___x_661_; size_t v___x_662_; lean_object* v___x_663_; 
v___x_661_ = ((size_t)1ULL);
v___x_662_ = lean_usize_add(v_i_645_, v___x_661_);
v___x_663_ = lean_array_uset(v_bs_x27_658_, v_i_645_, v___y_659_);
v_i_645_ = v___x_662_;
v_bs_646_ = v___x_663_;
goto _start;
}
else
{
uint8_t v_tag_666_; 
lean_dec_ref(v_bs_x27_658_);
v_tag_666_ = 1;
struct lean_results_1 _res = {v___y_659_, v_tag_666_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__10___boxed(lean_object* v_sz_667_, lean_object* v_i_668_, lean_object* v_bs_669_, lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_){
_start:
{
size_t v_sz_boxed_677_; size_t v_i_boxed_678_; lean_object* v_res_679_; 
v_sz_boxed_677_ = lean_unbox_usize(v_sz_667_);
lean_dec(v_sz_667_);
v_i_boxed_678_ = lean_unbox_usize(v_i_668_);
lean_dec(v_i_668_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__10(v_sz_boxed_677_, v_i_boxed_678_, v_bs_669_, v___y_670_, v___y_671_, v___y_672_, v___y_673_, v___y_674_, v___y_675_);
v_res_679_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_679_, 0, _res.v0);
}
lean_dec(v___y_675_);
lean_dec_ref(v___y_674_);
lean_dec(v___y_673_);
lean_dec_ref(v___y_672_);
lean_dec(v___y_671_);
lean_dec_ref(v___y_670_);
return v_res_679_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__21(lean_object* v_opts_680_, lean_object* v_opt_681_){
_start:
{
lean_object* v_name_682_; lean_object* v_defValue_683_; lean_object* v_map_684_; lean_object* v___x_685_; 
v_name_682_ = lean_ctor_get(v_opt_681_, 0);
v_defValue_683_ = lean_ctor_get(v_opt_681_, 1);
v_map_684_ = lean_ctor_get(v_opts_680_, 0);
v___x_685_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_684_, v_name_682_);
if (!lean_is_scalar(v___x_685_))
{
lean_object* v_val_687_; 
v_val_687_ = lean_ctor_get(v___x_685_, 0);
lean_inc(v_val_687_);
lean_dec_ref_known(v___x_685_, 1);
if (lean_obj_tag(v_val_687_) == 1)
{
uint8_t v_v_688_; 
v_v_688_ = lean_ctor_get_uint8(v_val_687_, 0);
lean_dec_ref_known(v_val_687_, 0);
return v_v_688_;
}
else
{
uint8_t v___x_689_; 
lean_dec(v_val_687_);
v___x_689_ = lean_unbox(v_defValue_683_);
return v___x_689_;
}
}
else
{
uint8_t v___x_686_; 
v___x_686_ = lean_unbox(v_defValue_683_);
return v___x_686_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__21___boxed(lean_object* v_opts_690_, lean_object* v_opt_691_){
_start:
{
uint8_t v_res_692_; lean_object* v_r_693_; 
v_res_692_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__21(v_opts_690_, v_opt_691_);
lean_dec_ref(v_opt_691_);
lean_dec_ref(v_opts_690_);
v_r_693_ = lean_box(v_res_692_);
return v_r_693_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__22(lean_object* v_x_701_, lean_object* v_x_702_){
_start:
{
if (!lean_is_scalar(v_x_702_))
{
lean_object* v_head_703_; lean_object* v_tail_704_; lean_object* v___x_706_; uint8_t v_isShared_707_; uint8_t v_isSharedCheck_726_; 
v_head_703_ = lean_ctor_get(v_x_702_, 0);
v_tail_704_ = lean_ctor_get(v_x_702_, 1);
v_isSharedCheck_726_ = !lean_is_exclusive(v_x_702_);
if (v_isSharedCheck_726_ == 0)
{
v___x_706_ = v_x_702_;
v_isShared_707_ = v_isSharedCheck_726_;
goto v_resetjp_705_;
}
else
{
lean_inc(v_tail_704_);
lean_inc(v_head_703_);
lean_dec(v_x_702_);
v___x_706_ = lean_box(0);
v_isShared_707_ = v_isSharedCheck_726_;
goto v_resetjp_705_;
}
v_resetjp_705_:
{
lean_object* v_before_708_; lean_object* v___x_710_; uint8_t v_isShared_711_; uint8_t v_isSharedCheck_724_; 
v_before_708_ = lean_ctor_get(v_head_703_, 0);
v_isSharedCheck_724_ = !lean_is_exclusive(v_head_703_);
if (v_isSharedCheck_724_ == 0)
{
lean_object* v_unused_725_; 
v_unused_725_ = lean_ctor_get(v_head_703_, 1);
lean_dec(v_unused_725_);
v___x_710_ = v_head_703_;
v_isShared_711_ = v_isSharedCheck_724_;
goto v_resetjp_709_;
}
else
{
lean_inc(v_before_708_);
lean_dec(v_head_703_);
v___x_710_ = lean_box(0);
v_isShared_711_ = v_isSharedCheck_724_;
goto v_resetjp_709_;
}
v_resetjp_709_:
{
lean_object* v___x_712_; lean_object* v___x_714_; 
v___x_712_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__22___closed__0));
if (v_isShared_711_ == 0)
{
lean_ctor_set_tag(v___x_710_, 8);
lean_ctor_set(v___x_710_, 1, v___x_712_);
lean_ctor_set(v___x_710_, 0, v_x_701_);
v___x_714_ = v___x_710_;
goto v_reusejp_713_;
}
else
{
lean_object* v_reuseFailAlloc_723_; 
v_reuseFailAlloc_723_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_723_, 0, v_x_701_);
lean_ctor_set(v_reuseFailAlloc_723_, 1, v___x_712_);
v___x_714_ = v_reuseFailAlloc_723_;
goto v_reusejp_713_;
}
v_reusejp_713_:
{
lean_object* v___x_715_; lean_object* v___x_717_; 
v___x_715_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__22___closed__3));
if (v_isShared_707_ == 0)
{
lean_ctor_set_tag(v___x_706_, 8);
lean_ctor_set(v___x_706_, 1, v___x_715_);
lean_ctor_set(v___x_706_, 0, v___x_714_);
v___x_717_ = v___x_706_;
goto v_reusejp_716_;
}
else
{
lean_object* v_reuseFailAlloc_722_; 
v_reuseFailAlloc_722_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_722_, 0, v___x_714_);
lean_ctor_set(v_reuseFailAlloc_722_, 1, v___x_715_);
v___x_717_ = v_reuseFailAlloc_722_;
goto v_reusejp_716_;
}
v_reusejp_716_:
{
lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; 
v___x_718_ = l_Lean_MessageData_ofSyntax(v_before_708_);
v___x_719_ = l_Lean_indentD(v___x_718_);
v___x_720_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_720_, 0, v___x_717_);
lean_ctor_set(v___x_720_, 1, v___x_719_);
v_x_701_ = v___x_720_;
v_x_702_ = v_tail_704_;
goto _start;
}
}
}
}
}
else
{
return v_x_701_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18___redArg(lean_object* v_msgData_732_, lean_object* v_macroStack_733_, lean_object* v___y_734_){
_start:
{
lean_object* v___x_736_; lean_object* v___x_737_; uint8_t v___x_738_; 
v___x_736_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_734_);
v___x_737_ = l_Lean_Elab_pp_macroStack;
v___x_738_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__21(v___x_736_, v___x_737_);
lean_dec_ref(v___x_736_);
if (v___x_738_ == 0)
{
uint8_t v_tag_739_; 
lean_dec(v_macroStack_733_);
v_tag_739_ = 0;
struct lean_results_1 _res = {v_msgData_732_, v_tag_739_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_733_))
{
lean_object* v_head_741_; lean_object* v_after_742_; lean_object* v___x_744_; uint8_t v_isShared_745_; uint8_t v_isSharedCheck_757_; 
v_head_741_ = lean_ctor_get(v_macroStack_733_, 0);
lean_inc(v_head_741_);
v_after_742_ = lean_ctor_get(v_head_741_, 1);
v_isSharedCheck_757_ = !lean_is_exclusive(v_head_741_);
if (v_isSharedCheck_757_ == 0)
{
lean_object* v_unused_758_; 
v_unused_758_ = lean_ctor_get(v_head_741_, 0);
lean_dec(v_unused_758_);
v___x_744_ = v_head_741_;
v_isShared_745_ = v_isSharedCheck_757_;
goto v_resetjp_743_;
}
else
{
lean_inc(v_after_742_);
lean_dec(v_head_741_);
v___x_744_ = lean_box(0);
v_isShared_745_ = v_isSharedCheck_757_;
goto v_resetjp_743_;
}
v_resetjp_743_:
{
lean_object* v___x_746_; lean_object* v___x_748_; 
v___x_746_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__22___closed__0));
if (v_isShared_745_ == 0)
{
lean_ctor_set_tag(v___x_744_, 8);
lean_ctor_set(v___x_744_, 1, v___x_746_);
lean_ctor_set(v___x_744_, 0, v_msgData_732_);
v___x_748_ = v___x_744_;
goto v_reusejp_747_;
}
else
{
lean_object* v_reuseFailAlloc_756_; 
v_reuseFailAlloc_756_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_756_, 0, v_msgData_732_);
lean_ctor_set(v_reuseFailAlloc_756_, 1, v___x_746_);
v___x_748_ = v_reuseFailAlloc_756_;
goto v_reusejp_747_;
}
v_reusejp_747_:
{
lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v_msgData_753_; lean_object* v___x_754_; uint8_t v_tag_755_; 
v___x_749_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18___redArg___closed__2));
v___x_750_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_750_, 0, v___x_748_);
lean_ctor_set(v___x_750_, 1, v___x_749_);
v___x_751_ = l_Lean_MessageData_ofSyntax(v_after_742_);
v___x_752_ = l_Lean_indentD(v___x_751_);
v_msgData_753_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_753_, 0, v___x_750_);
lean_ctor_set(v_msgData_753_, 1, v___x_752_);
v___x_754_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__22(v_msgData_753_, v_macroStack_733_);
v_tag_755_ = 0;
struct lean_results_1 _res = {v___x_754_, v_tag_755_};
return _res;
}
}
}
else
{
uint8_t v_tag_740_; 
v_tag_740_ = 0;
struct lean_results_1 _res = {v_msgData_732_, v_tag_740_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18___redArg___boxed(lean_object* v_msgData_759_, lean_object* v_macroStack_760_, lean_object* v___y_761_, lean_object* v___y_762_){
_start:
{
lean_object* v_res_763_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18___redArg(v_msgData_759_, v_macroStack_760_, v___y_761_);
v_res_763_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_763_, 0, _res.v0);
}
lean_dec_ref(v___y_761_);
return v_res_763_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3_spec__4(lean_object* v_msgData_764_, lean_object* v___y_765_, lean_object* v___y_766_, lean_object* v___y_767_, lean_object* v___y_768_){
_start:
{
lean_object* v___x_770_; lean_object* v_env_771_; uint8_t v___x_772_; lean_object* v_env_773_; lean_object* v___x_774_; lean_object* v_toCold_775_; lean_object* v_mctx_776_; lean_object* v_lctx_777_; lean_object* v_options_778_; lean_object* v___x_779_; lean_object* v___x_780_; uint8_t v_tag_781_; 
v___x_770_ = lean_st_ref_get(v___y_768_);
v_env_771_ = lean_ctor_get(v___x_770_, 0);
lean_inc_ref(v_env_771_);
lean_dec(v___x_770_);
v___x_772_ = 0;
v_env_773_ = l_Lean_Environment_setRecordingDeps(v_env_771_, v___x_772_);
v___x_774_ = lean_st_ref_get(v___y_766_);
v_toCold_775_ = lean_ctor_get(v___y_767_, 0);
v_mctx_776_ = lean_ctor_get(v___x_774_, 0);
lean_inc_ref(v_mctx_776_);
lean_dec(v___x_774_);
v_lctx_777_ = lean_ctor_get(v___y_765_, 2);
v_options_778_ = lean_ctor_get(v_toCold_775_, 2);
lean_inc_ref(v_options_778_);
lean_inc_ref(v_lctx_777_);
v___x_779_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_779_, 0, v_env_773_);
lean_ctor_set(v___x_779_, 1, v_mctx_776_);
lean_ctor_set(v___x_779_, 2, v_lctx_777_);
lean_ctor_set(v___x_779_, 3, v_options_778_);
v___x_780_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_780_, 0, v___x_779_);
lean_ctor_set(v___x_780_, 1, v_msgData_764_);
v_tag_781_ = 0;
struct lean_results_1 _res = {v___x_780_, v_tag_781_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3_spec__4___boxed(lean_object* v_msgData_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_, lean_object* v___y_787_){
_start:
{
lean_object* v_res_788_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3_spec__4(v_msgData_782_, v___y_783_, v___y_784_, v___y_785_, v___y_786_);
v_res_788_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_788_, 0, _res.v0);
}
lean_dec(v___y_786_);
lean_dec_ref(v___y_785_);
lean_dec(v___y_784_);
lean_dec_ref(v___y_783_);
return v_res_788_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14___redArg(lean_object* v_msg_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_, lean_object* v___y_795_){
_start:
{
lean_object* v_ref_797_; lean_object* v_macroStack_798_; lean_object* v___x_799_; lean_object* v___y_800_; uint8_t v___y_801_; lean_object* v___y_802_; uint8_t v___y_803_; lean_object* v___x_804_; uint8_t v_tag_805_; 
v_ref_797_ = lean_ctor_get(v___y_794_, 2);
v_macroStack_798_ = lean_ctor_get(v___y_790_, 1);
v___x_799_ = l_Lean_Elab_getBetterRef(v_ref_797_, v_macroStack_798_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3_spec__4(v_msg_789_, v___y_792_, v___y_793_, v___y_794_, v___y_795_);
v___y_800_ = _res.v0;
v___y_801_ = _res.v1;
}
lean_inc(v_macroStack_798_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18___redArg(v___y_800_, v_macroStack_798_, v___y_794_);
v___y_802_ = _res.v0;
v___y_803_ = _res.v1;
}
v___x_804_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_804_, 0, v___x_799_);
lean_ctor_set(v___x_804_, 1, v___y_802_);
v_tag_805_ = 1;
struct lean_results_1 _res = {v___x_804_, v_tag_805_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14___redArg___boxed(lean_object* v_msg_806_, lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_, lean_object* v___y_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v___y_813_){
_start:
{
lean_object* v_res_814_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14___redArg(v_msg_806_, v___y_807_, v___y_808_, v___y_809_, v___y_810_, v___y_811_, v___y_812_);
v_res_814_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_814_, 0, _res.v0);
}
lean_dec(v___y_812_);
lean_dec_ref(v___y_811_);
lean_dec(v___y_810_);
lean_dec_ref(v___y_809_);
lean_dec(v___y_808_);
lean_dec_ref(v___y_807_);
return v_res_814_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__4(lean_object* v_x_815_, lean_object* v_x_816_){
_start:
{
if (!lean_is_scalar(v_x_816_))
{
lean_object* v_key_817_; lean_object* v_tail_818_; lean_object* v___x_819_; lean_object* v___x_820_; 
v_key_817_ = lean_ctor_get(v_x_816_, 0);
v_tail_818_ = lean_ctor_get(v_x_816_, 2);
v___x_819_ = l_Std_DHashMap_Internal_AssocList_foldrM___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__4(v_x_815_, v_tail_818_);
lean_inc(v_key_817_);
v___x_820_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_820_, 0, v_key_817_);
lean_ctor_set(v___x_820_, 1, v___x_819_);
return v___x_820_;
}
else
{
lean_inc(v_x_815_);
return v_x_815_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__4___boxed(lean_object* v_x_821_, lean_object* v_x_822_){
_start:
{
lean_object* v_res_823_; 
v_res_823_ = l_Std_DHashMap_Internal_AssocList_foldrM___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__4(v_x_821_, v_x_822_);
lean_dec(v_x_822_);
lean_dec(v_x_821_);
return v_res_823_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__5(lean_object* v_as_824_, size_t v_i_825_, size_t v_stop_826_, lean_object* v_b_827_){
_start:
{
uint8_t v___x_828_; 
v___x_828_ = lean_usize_dec_eq(v_i_825_, v_stop_826_);
if (v___x_828_ == 0)
{
size_t v___x_829_; size_t v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; 
v___x_829_ = ((size_t)1ULL);
v___x_830_ = lean_usize_sub(v_i_825_, v___x_829_);
v___x_831_ = lean_array_uget_borrowed(v_as_824_, v___x_830_);
v___x_832_ = l_Std_DHashMap_Internal_AssocList_foldrM___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__4(v_b_827_, v___x_831_);
lean_dec(v_b_827_);
v_i_825_ = v___x_830_;
v_b_827_ = v___x_832_;
goto _start;
}
else
{
return v_b_827_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__5___boxed(lean_object* v_as_834_, lean_object* v_i_835_, lean_object* v_stop_836_, lean_object* v_b_837_){
_start:
{
size_t v_i_boxed_838_; size_t v_stop_boxed_839_; lean_object* v_res_840_; 
v_i_boxed_838_ = lean_unbox_usize(v_i_835_);
lean_dec(v_i_835_);
v_stop_boxed_839_ = lean_unbox_usize(v_stop_836_);
lean_dec(v_stop_836_);
v_res_840_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__5(v_as_834_, v_i_boxed_838_, v_stop_boxed_839_, v_b_837_);
lean_dec_ref(v_as_834_);
return v_res_840_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__2(lean_object* v_a_841_, lean_object* v_a_842_){
_start:
{
if (!lean_is_scalar(v_a_841_))
{
lean_object* v_head_844_; lean_object* v_tail_845_; lean_object* v___x_847_; uint8_t v_isShared_848_; uint8_t v_isSharedCheck_854_; 
v_head_844_ = lean_ctor_get(v_a_841_, 0);
v_tail_845_ = lean_ctor_get(v_a_841_, 1);
v_isSharedCheck_854_ = !lean_is_exclusive(v_a_841_);
if (v_isSharedCheck_854_ == 0)
{
v___x_847_ = v_a_841_;
v_isShared_848_ = v_isSharedCheck_854_;
goto v_resetjp_846_;
}
else
{
lean_inc(v_tail_845_);
lean_inc(v_head_844_);
lean_dec(v_a_841_);
v___x_847_ = lean_box(0);
v_isShared_848_ = v_isSharedCheck_854_;
goto v_resetjp_846_;
}
v_resetjp_846_:
{
lean_object* v___x_849_; lean_object* v___x_851_; 
v___x_849_ = l_Lean_MessageData_ofExpr(v_head_844_);
if (v_isShared_848_ == 0)
{
lean_ctor_set(v___x_847_, 1, v_a_842_);
lean_ctor_set(v___x_847_, 0, v___x_849_);
v___x_851_ = v___x_847_;
goto v_reusejp_850_;
}
else
{
lean_object* v_reuseFailAlloc_853_; 
v_reuseFailAlloc_853_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_853_, 0, v___x_849_);
lean_ctor_set(v_reuseFailAlloc_853_, 1, v_a_842_);
v___x_851_ = v_reuseFailAlloc_853_;
goto v_reusejp_850_;
}
v_reusejp_850_:
{
v_a_841_ = v_tail_845_;
v_a_842_ = v___x_851_;
goto _start;
}
}
}
else
{
lean_object* v___x_843_; 
v___x_843_ = l_List_reverse___redArg(v_a_842_);
return v___x_843_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3___redArg(lean_object* v_cls_857_, lean_object* v_msg_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_){
_start:
{
lean_object* v_ref_864_; lean_object* v___y_865_; uint8_t v___y_866_; lean_object* v___x_867_; lean_object* v_traceState_868_; lean_object* v_env_869_; lean_object* v_nextMacroScope_870_; lean_object* v_ngen_871_; lean_object* v_auxDeclNGen_872_; lean_object* v_cache_873_; lean_object* v_recordedDeps_874_; lean_object* v_messages_875_; lean_object* v_infoState_876_; lean_object* v_snapshotTasks_877_; lean_object* v___x_879_; uint8_t v_isShared_880_; uint8_t v_isSharedCheck_905_; 
v_ref_864_ = lean_ctor_get(v___y_861_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3_spec__4(v_msg_858_, v___y_859_, v___y_860_, v___y_861_, v___y_862_);
v___y_865_ = _res.v0;
v___y_866_ = _res.v1;
}
v___x_867_ = lean_st_ref_take(v___y_862_);
v_traceState_868_ = lean_ctor_get(v___x_867_, 4);
v_env_869_ = lean_ctor_get(v___x_867_, 0);
v_nextMacroScope_870_ = lean_ctor_get(v___x_867_, 1);
v_ngen_871_ = lean_ctor_get(v___x_867_, 2);
v_auxDeclNGen_872_ = lean_ctor_get(v___x_867_, 3);
v_cache_873_ = lean_ctor_get(v___x_867_, 5);
v_recordedDeps_874_ = lean_ctor_get(v___x_867_, 6);
v_messages_875_ = lean_ctor_get(v___x_867_, 7);
v_infoState_876_ = lean_ctor_get(v___x_867_, 8);
v_snapshotTasks_877_ = lean_ctor_get(v___x_867_, 9);
v_isSharedCheck_905_ = !lean_is_exclusive(v___x_867_);
if (v_isSharedCheck_905_ == 0)
{
v___x_879_ = v___x_867_;
v_isShared_880_ = v_isSharedCheck_905_;
goto v_resetjp_878_;
}
else
{
lean_inc(v_snapshotTasks_877_);
lean_inc(v_infoState_876_);
lean_inc(v_messages_875_);
lean_inc(v_recordedDeps_874_);
lean_inc(v_cache_873_);
lean_inc(v_traceState_868_);
lean_inc(v_auxDeclNGen_872_);
lean_inc(v_ngen_871_);
lean_inc(v_nextMacroScope_870_);
lean_inc(v_env_869_);
lean_dec(v___x_867_);
v___x_879_ = lean_box(0);
v_isShared_880_ = v_isSharedCheck_905_;
goto v_resetjp_878_;
}
v_resetjp_878_:
{
uint64_t v_tid_881_; lean_object* v_traces_882_; lean_object* v___x_884_; uint8_t v_isShared_885_; uint8_t v_isSharedCheck_904_; 
v_tid_881_ = lean_ctor_get_uint64(v_traceState_868_, sizeof(void*)*1);
v_traces_882_ = lean_ctor_get(v_traceState_868_, 0);
v_isSharedCheck_904_ = !lean_is_exclusive(v_traceState_868_);
if (v_isSharedCheck_904_ == 0)
{
v___x_884_ = v_traceState_868_;
v_isShared_885_ = v_isSharedCheck_904_;
goto v_resetjp_883_;
}
else
{
lean_inc(v_traces_882_);
lean_dec(v_traceState_868_);
v___x_884_ = lean_box(0);
v_isShared_885_ = v_isSharedCheck_904_;
goto v_resetjp_883_;
}
v_resetjp_883_:
{
lean_object* v___x_886_; lean_object* v___x_887_; double v___x_888_; uint8_t v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_897_; 
v___x_886_ = lean_box(0);
v___x_887_ = lean_box(0);
v___x_888_ = lean_float_of_bits(0ULL);
v___x_889_ = 0;
v___x_890_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build___closed__0));
v___x_891_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_891_, 0, v_cls_857_);
lean_ctor_set(v___x_891_, 1, v___x_887_);
lean_ctor_set(v___x_891_, 2, v___x_890_);
lean_ctor_set_float(v___x_891_, sizeof(void*)*3, v___x_888_);
lean_ctor_set_float(v___x_891_, sizeof(void*)*3 + 8, v___x_888_);
lean_ctor_set_uint8(v___x_891_, sizeof(void*)*3 + 16, v___x_889_);
v___x_892_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3___redArg___closed__0));
v___x_893_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_893_, 0, v___x_891_);
lean_ctor_set(v___x_893_, 1, v___y_865_);
lean_ctor_set(v___x_893_, 2, v___x_892_);
lean_inc(v_ref_864_);
v___x_894_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_894_, 0, v_ref_864_);
lean_ctor_set(v___x_894_, 1, v___x_893_);
v___x_895_ = l_Lean_PersistentArray_push___redArg(v_traces_882_, v___x_894_);
if (v_isShared_885_ == 0)
{
lean_ctor_set(v___x_884_, 0, v___x_895_);
v___x_897_ = v___x_884_;
goto v_reusejp_896_;
}
else
{
lean_object* v_reuseFailAlloc_903_; 
v_reuseFailAlloc_903_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_903_, 0, v___x_895_);
lean_ctor_set_uint64(v_reuseFailAlloc_903_, sizeof(void*)*1, v_tid_881_);
v___x_897_ = v_reuseFailAlloc_903_;
goto v_reusejp_896_;
}
v_reusejp_896_:
{
lean_object* v___x_899_; 
if (v_isShared_880_ == 0)
{
lean_ctor_set(v___x_879_, 4, v___x_897_);
v___x_899_ = v___x_879_;
goto v_reusejp_898_;
}
else
{
lean_object* v_reuseFailAlloc_902_; 
v_reuseFailAlloc_902_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_902_, 0, v_env_869_);
lean_ctor_set(v_reuseFailAlloc_902_, 1, v_nextMacroScope_870_);
lean_ctor_set(v_reuseFailAlloc_902_, 2, v_ngen_871_);
lean_ctor_set(v_reuseFailAlloc_902_, 3, v_auxDeclNGen_872_);
lean_ctor_set(v_reuseFailAlloc_902_, 4, v___x_897_);
lean_ctor_set(v_reuseFailAlloc_902_, 5, v_cache_873_);
lean_ctor_set(v_reuseFailAlloc_902_, 6, v_recordedDeps_874_);
lean_ctor_set(v_reuseFailAlloc_902_, 7, v_messages_875_);
lean_ctor_set(v_reuseFailAlloc_902_, 8, v_infoState_876_);
lean_ctor_set(v_reuseFailAlloc_902_, 9, v_snapshotTasks_877_);
v___x_899_ = v_reuseFailAlloc_902_;
goto v_reusejp_898_;
}
v_reusejp_898_:
{
lean_object* v___x_900_; uint8_t v_tag_901_; 
v___x_900_ = lean_st_ref_put(v___y_862_, v___x_899_);
v_tag_901_ = 0;
struct lean_results_1 _res = {v___x_886_, v_tag_901_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3___redArg___boxed(lean_object* v_cls_906_, lean_object* v_msg_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_){
_start:
{
lean_object* v_res_913_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3___redArg(v_cls_906_, v_msg_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_);
v_res_913_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_913_, 0, _res.v0);
}
lean_dec(v___y_911_);
lean_dec_ref(v___y_910_);
lean_dec(v___y_909_);
lean_dec_ref(v___y_908_);
return v_res_913_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__18___redArg(lean_object* v_msg_914_, lean_object* v___y_915_, lean_object* v___y_916_, lean_object* v___y_917_, lean_object* v___y_918_){
_start:
{
lean_object* v_ref_920_; lean_object* v___y_921_; uint8_t v___y_922_; lean_object* v___x_923_; uint8_t v_tag_924_; 
v_ref_920_ = lean_ctor_get(v___y_917_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3_spec__4(v_msg_914_, v___y_915_, v___y_916_, v___y_917_, v___y_918_);
v___y_921_ = _res.v0;
v___y_922_ = _res.v1;
}
lean_inc(v_ref_920_);
v___x_923_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_923_, 0, v_ref_920_);
lean_ctor_set(v___x_923_, 1, v___y_921_);
v_tag_924_ = 1;
struct lean_results_1 _res = {v___x_923_, v_tag_924_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__18___redArg___boxed(lean_object* v_msg_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_){
_start:
{
lean_object* v_res_931_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__18___redArg(v_msg_925_, v___y_926_, v___y_927_, v___y_928_, v___y_929_);
v_res_931_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_931_, 0, _res.v0);
}
lean_dec(v___y_929_);
lean_dec_ref(v___y_928_);
lean_dec(v___y_927_);
lean_dec_ref(v___y_926_);
return v_res_931_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__20_spec__25(lean_object* v_a_932_, lean_object* v_as_933_, size_t v_i_934_, size_t v_stop_935_){
_start:
{
uint8_t v___x_936_; 
v___x_936_ = lean_usize_dec_eq(v_i_934_, v_stop_935_);
if (v___x_936_ == 0)
{
lean_object* v___x_937_; uint8_t v___x_938_; 
v___x_937_ = lean_array_uget_borrowed(v_as_933_, v_i_934_);
v___x_938_ = lean_nat_dec_eq(v_a_932_, v___x_937_);
if (v___x_938_ == 0)
{
size_t v___x_939_; size_t v___x_940_; 
v___x_939_ = ((size_t)1ULL);
v___x_940_ = lean_usize_add(v_i_934_, v___x_939_);
v_i_934_ = v___x_940_;
goto _start;
}
else
{
return v___x_938_;
}
}
else
{
uint8_t v___x_942_; 
v___x_942_ = 0;
return v___x_942_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__20_spec__25___boxed(lean_object* v_a_943_, lean_object* v_as_944_, lean_object* v_i_945_, lean_object* v_stop_946_){
_start:
{
size_t v_i_boxed_947_; size_t v_stop_boxed_948_; uint8_t v_res_949_; lean_object* v_r_950_; 
v_i_boxed_947_ = lean_unbox_usize(v_i_945_);
lean_dec(v_i_945_);
v_stop_boxed_948_ = lean_unbox_usize(v_stop_946_);
lean_dec(v_stop_946_);
v_res_949_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__20_spec__25(v_a_943_, v_as_944_, v_i_boxed_947_, v_stop_boxed_948_);
lean_dec_ref(v_as_944_);
lean_dec(v_a_943_);
v_r_950_ = lean_box(v_res_949_);
return v_r_950_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__20(lean_object* v_as_951_, lean_object* v_a_952_){
_start:
{
lean_object* v___x_953_; lean_object* v___x_954_; uint8_t v___x_955_; 
v___x_953_ = lean_unsigned_to_nat(0u);
v___x_954_ = lean_array_get_size(v_as_951_);
v___x_955_ = lean_nat_dec_lt(v___x_953_, v___x_954_);
if (v___x_955_ == 0)
{
return v___x_955_;
}
else
{
size_t v___x_956_; size_t v___x_957_; uint8_t v___x_958_; 
v___x_956_ = ((size_t)0ULL);
v___x_957_ = lean_usize_of_nat(v___x_954_);
v___x_958_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__20_spec__25(v_a_952_, v_as_951_, v___x_956_, v___x_957_);
return v___x_958_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__20___boxed(lean_object* v_as_959_, lean_object* v_a_960_){
_start:
{
uint8_t v_res_961_; lean_object* v_r_962_; 
v_res_961_ = l_Array_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__20(v_as_959_, v_a_960_);
lean_dec(v_a_960_);
lean_dec_ref(v_as_959_);
v_r_962_ = lean_box(v_res_961_);
return v_r_962_;
}
}
static lean_object* _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__21___redArg___closed__1(void){
_start:
{
lean_object* v___x_964_; lean_object* v___x_965_; 
v___x_964_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__21___redArg___closed__0));
v___x_965_ = l_Lean_stringToMessageData(v___x_964_);
return v___x_965_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__21___redArg(lean_object* v___x_966_, lean_object* v_fst_967_, lean_object* v_range_968_, lean_object* v_b_969_, lean_object* v_i_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_, lean_object* v___y_976_){
_start:
{
lean_object* v_stop_978_; lean_object* v_step_979_; uint8_t v___x_980_; 
v_stop_978_ = lean_ctor_get(v_range_968_, 1);
v_step_979_ = lean_ctor_get(v_range_968_, 2);
v___x_980_ = lean_nat_dec_lt(v_i_970_, v_stop_978_);
if (v___x_980_ == 0)
{
uint8_t v_tag_981_; 
lean_dec(v_i_970_);
v_tag_981_ = 0;
struct lean_results_1 _res = {v_b_969_, v_tag_981_};
return _res;
}
else
{
lean_object* v___x_982_; uint8_t v___x_987_; 
v___x_982_ = lean_box(0);
v___x_987_ = l_Array_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__20(v___x_966_, v_i_970_);
if (v___x_987_ == 0)
{
lean_object* v___x_988_; lean_object* v___y_989_; uint8_t v___y_990_; uint8_t v___x_991_; 
v___x_988_ = lean_array_fget_borrowed(v_fst_967_, v_i_970_);
lean_inc(v___x_988_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__9___redArg(v___x_988_, v___y_974_);
v___y_989_ = _res.v0;
v___y_990_ = _res.v1;
}
v___x_991_ = l_Lean_Expr_hasMVar(v___y_989_);
lean_dec(v___y_989_);
if (v___x_991_ == 0)
{
goto v___jp_983_;
}
else
{
lean_object* v___x_992_; 
lean_dec(v_i_970_);
v___x_992_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__21___redArg___closed__1, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__21___redArg___closed__1_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__21___redArg___closed__1);
return l_Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__18___redArg(v___x_992_, v___y_973_, v___y_974_, v___y_975_, v___y_976_);
}
}
else
{
goto v___jp_983_;
}
v___jp_983_:
{
lean_object* v___x_984_; 
v___x_984_ = lean_nat_add(v_i_970_, v_step_979_);
lean_dec(v_i_970_);
v_b_969_ = v___x_982_;
v_i_970_ = v___x_984_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__21___redArg___boxed(lean_object* v___x_995_, lean_object* v_fst_996_, lean_object* v_range_997_, lean_object* v_b_998_, lean_object* v_i_999_, lean_object* v___y_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_){
_start:
{
lean_object* v_res_1007_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__21___redArg(v___x_995_, v_fst_996_, v_range_997_, v_b_998_, v_i_999_, v___y_1000_, v___y_1001_, v___y_1002_, v___y_1003_, v___y_1004_, v___y_1005_);
v_res_1007_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1007_, 0, _res.v0);
}
lean_dec(v___y_1005_);
lean_dec_ref(v___y_1004_);
lean_dec(v___y_1003_);
lean_dec_ref(v___y_1002_);
lean_dec(v___y_1001_);
lean_dec_ref(v___y_1000_);
lean_dec_ref(v_range_997_);
lean_dec_ref(v_fst_996_);
lean_dec_ref(v___x_995_);
return v_res_1007_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__19(lean_object* v_fst_1008_, lean_object* v_className_1009_, lean_object* v_as_1010_, size_t v_sz_1011_, size_t v_i_1012_, lean_object* v_b_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_){
_start:
{
lean_object* v_a_1022_; uint8_t v___x_1027_; 
v___x_1027_ = lean_usize_dec_lt(v_i_1012_, v_sz_1011_);
if (v___x_1027_ == 0)
{
uint8_t v_tag_1028_; 
v_tag_1028_ = 0;
struct lean_results_1 _res = {v_b_1013_, v_tag_1028_};
return _res;
}
else
{
lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v_a_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; 
v___x_1029_ = l_Lean_instInhabitedExpr;
v___x_1030_ = lean_box(0);
v_a_1031_ = lean_array_uget_borrowed(v_as_1010_, v_i_1012_);
v___x_1032_ = lean_array_get_borrowed(v___x_1029_, v_fst_1008_, v_a_1031_);
lean_inc(v___x_1032_);
v___x_1033_ = lean_infer_type(v___x_1032_, v___y_1016_, v___y_1017_, v___y_1018_, v___y_1019_);
if (lean_ptr_tag(v___x_1033_) == 0)
{
lean_object* v_a_1034_; lean_object* v___x_1035_; 
v_a_1034_ = lean_ctor_get(v___x_1033_, 0);
lean_inc(v_a_1034_);
lean_dec_ref_known(v___x_1033_, 1);
v___x_1035_ = lean_whnf(v_a_1034_, v___y_1016_, v___y_1017_, v___y_1018_, v___y_1019_);
if (lean_ptr_tag(v___x_1035_) == 0)
{
lean_object* v_a_1036_; lean_object* v___y_1037_; uint8_t v___y_1038_; 
v_a_1036_ = lean_ctor_get(v___x_1035_, 0);
lean_inc(v_a_1036_);
lean_dec_ref_known(v___x_1035_, 1);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__9___redArg(v_a_1036_, v___y_1017_);
v___y_1037_ = _res.v0;
v___y_1038_ = _res.v1;
}
if (v___y_1038_ == 0)
{
lean_object* v___x_1039_; uint8_t v___x_1040_; 
v___x_1039_ = lean_unsigned_to_nat(1u);
v___x_1040_ = l_Lean_Expr_isAppOfArity(v___y_1037_, v_className_1009_, v___x_1039_);
if (v___x_1040_ == 0)
{
lean_object* v___x_1041_; lean_object* v___y_1042_; uint8_t v___y_1043_; 
lean_dec(v___y_1037_);
v___x_1041_ = l_Lean_Expr_mvarId_x21(v___x_1032_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_synthesizeInstMVarCore(v___x_1041_, v___x_1030_, v___x_1030_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_, v___y_1019_);
v___y_1042_ = _res.v0;
v___y_1043_ = _res.v1;
}
if (v___y_1043_ == 0)
{
uint8_t v___x_1044_; 
v___x_1044_ = lean_unbox(v___y_1042_);
lean_dec(v___y_1042_);
if (v___x_1044_ == 0)
{
lean_object* v___x_1045_; lean_object* v___y_1046_; uint8_t v___y_1047_; 
v___x_1045_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__21___redArg___closed__1, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__21___redArg___closed__1_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__21___redArg___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__18___redArg(v___x_1045_, v___y_1016_, v___y_1017_, v___y_1018_, v___y_1019_);
v___y_1046_ = _res.v0;
v___y_1047_ = _res.v1;
}
if (v___y_1047_ == 0)
{
lean_dec(v___y_1046_);
v_a_1022_ = v_b_1013_;
goto v___jp_1021_;
}
else
{
uint8_t v_tag_1048_; 
lean_dec_ref(v_b_1013_);
v_tag_1048_ = 1;
struct lean_results_1 _res = {v___y_1046_, v_tag_1048_};
return _res;
}
}
else
{
v_a_1022_ = v_b_1013_;
goto v___jp_1021_;
}
}
else
{
uint8_t v_tag_1049_; 
lean_dec_ref(v_b_1013_);
v_tag_1049_ = 1;
struct lean_results_1 _res = {v___y_1042_, v_tag_1049_};
return _res;
}
}
else
{
lean_object* v___x_1050_; lean_object* v___x_1051_; 
v___x_1050_ = l_Lean_Expr_appArg_x21(v___y_1037_);
lean_dec(v___y_1037_);
v___x_1051_ = lean_array_push(v_b_1013_, v___x_1050_);
v_a_1022_ = v___x_1051_;
goto v___jp_1021_;
}
}
else
{
uint8_t v_tag_1052_; 
lean_dec_ref(v_b_1013_);
v_tag_1052_ = 1;
struct lean_results_1 _res = {v___y_1037_, v_tag_1052_};
return _res;
}
}
else
{
lean_object* v_a_1053_; uint8_t v_tag_1054_; 
lean_dec_ref(v_b_1013_);
v_a_1053_ = lean_ctor_get(v___x_1035_, 0);
lean_inc(v_a_1053_);
lean_dec_ref_known(v___x_1035_, 1);
v_tag_1054_ = 1;
struct lean_results_1 _res = {v_a_1053_, v_tag_1054_};
return _res;
}
}
else
{
lean_object* v_a_1055_; uint8_t v_tag_1056_; 
lean_dec_ref(v_b_1013_);
v_a_1055_ = lean_ctor_get(v___x_1033_, 0);
lean_inc(v_a_1055_);
lean_dec_ref_known(v___x_1033_, 1);
v_tag_1056_ = 1;
struct lean_results_1 _res = {v_a_1055_, v_tag_1056_};
return _res;
}
}
v___jp_1021_:
{
size_t v___x_1023_; size_t v___x_1024_; 
v___x_1023_ = ((size_t)1ULL);
v___x_1024_ = lean_usize_add(v_i_1012_, v___x_1023_);
v_i_1012_ = v___x_1024_;
v_b_1013_ = v_a_1022_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__19___boxed(lean_object* v_fst_1057_, lean_object* v_className_1058_, lean_object* v_as_1059_, lean_object* v_sz_1060_, lean_object* v_i_1061_, lean_object* v_b_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_){
_start:
{
size_t v_sz_boxed_1070_; size_t v_i_boxed_1071_; lean_object* v_res_1072_; 
v_sz_boxed_1070_ = lean_unbox_usize(v_sz_1060_);
lean_dec(v_sz_1060_);
v_i_boxed_1071_ = lean_unbox_usize(v_i_1061_);
lean_dec(v_i_1061_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__19(v_fst_1057_, v_className_1058_, v_as_1059_, v_sz_boxed_1070_, v_i_boxed_1071_, v_b_1062_, v___y_1063_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_);
v_res_1072_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1072_, 0, _res.v0);
}
lean_dec(v___y_1068_);
lean_dec_ref(v___y_1067_);
lean_dec(v___y_1066_);
lean_dec_ref(v___y_1065_);
lean_dec(v___y_1064_);
lean_dec_ref(v___y_1063_);
lean_dec_ref(v_as_1059_);
lean_dec(v_className_1058_);
lean_dec_ref(v_fst_1057_);
return v_res_1072_;
}
}
static lean_object* _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes___closed__1(void){
_start:
{
lean_object* v___x_1074_; lean_object* v___x_1075_; 
v___x_1074_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes___closed__0));
v___x_1075_ = l_Lean_stringToMessageData(v___x_1074_);
return v___x_1075_;
}
}
static lean_object* _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes___closed__4(void){
_start:
{
lean_object* v___x_1079_; lean_object* v___x_1080_; 
v___x_1079_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes___closed__3));
v___x_1080_ = l_Lean_stringToMessageData(v___x_1079_);
return v___x_1080_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes(lean_object* v_className_1081_, lean_object* v_extraDeps_1082_, lean_object* v_plan_1083_, lean_object* v_processing_1084_, lean_object* v_depTypes_1085_, lean_object* v_a_1086_, lean_object* v_a_1087_, lean_object* v_a_1088_, lean_object* v_a_1089_, lean_object* v_a_1090_, lean_object* v_a_1091_){
_start:
{
size_t v_sz_1093_; size_t v___x_1094_; lean_object* v___y_1096_; lean_object* v___y_1097_; lean_object* v___y_1098_; lean_object* v___y_1099_; lean_object* v___y_1100_; lean_object* v___y_1101_; lean_object* v___y_1102_; lean_object* v___y_1107_; lean_object* v___y_1108_; lean_object* v___y_1109_; lean_object* v___y_1110_; lean_object* v___y_1111_; lean_object* v___y_1112_; lean_object* v___y_1113_; lean_object* v___y_1133_; uint8_t v___y_1134_; 
v_sz_1093_ = lean_array_size(v_depTypes_1085_);
v___x_1094_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__10(v_sz_1093_, v___x_1094_, v_depTypes_1085_, v_a_1086_, v_a_1087_, v_a_1088_, v_a_1089_, v_a_1090_, v_a_1091_);
v___y_1133_ = _res.v0;
v___y_1134_ = _res.v1;
}
if (v___y_1134_ == 0)
{
lean_object* v___y_1136_; lean_object* v___y_1137_; lean_object* v___y_1138_; lean_object* v___y_1139_; lean_object* v___y_1140_; lean_object* v___y_1141_; lean_object* v___x_1148_; size_t v_sz_1149_; lean_object* v___x_1150_; lean_object* v_fst_1151_; lean_object* v___x_1153_; uint8_t v_isShared_1154_; uint8_t v_isSharedCheck_1165_; 
v___x_1148_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__16___closed__0));
v_sz_1149_ = lean_array_size(v___y_1133_);
v___x_1150_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__16(v___y_1133_, v_sz_1149_, v___x_1094_, v___x_1148_);
v_fst_1151_ = lean_ctor_get(v___x_1150_, 0);
v_isSharedCheck_1165_ = !lean_is_exclusive(v___x_1150_);
if (v_isSharedCheck_1165_ == 0)
{
lean_object* v_unused_1166_; 
v_unused_1166_ = lean_ctor_get(v___x_1150_, 1);
lean_dec(v_unused_1166_);
v___x_1153_ = v___x_1150_;
v_isShared_1154_ = v_isSharedCheck_1165_;
goto v_resetjp_1152_;
}
else
{
lean_inc(v_fst_1151_);
lean_dec(v___x_1150_);
v___x_1153_ = lean_box(0);
v_isShared_1154_ = v_isSharedCheck_1165_;
goto v_resetjp_1152_;
}
v___jp_1135_:
{
lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; uint8_t v___x_1145_; 
v___x_1142_ = lean_unsigned_to_nat(0u);
v___x_1143_ = lean_array_get_size(v___y_1133_);
v___x_1144_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes___closed__2));
v___x_1145_ = lean_nat_dec_lt(v___x_1142_, v___x_1143_);
if (v___x_1145_ == 0)
{
lean_dec(v___y_1133_);
v___y_1107_ = v___y_1140_;
v___y_1108_ = v___y_1137_;
v___y_1109_ = v___y_1138_;
v___y_1110_ = v___y_1141_;
v___y_1111_ = v___y_1136_;
v___y_1112_ = v___y_1139_;
v___y_1113_ = v___x_1144_;
goto v___jp_1106_;
}
else
{
size_t v___x_1146_; lean_object* v___x_1147_; 
v___x_1146_ = lean_usize_of_nat(v___x_1143_);
v___x_1147_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__15(v_plan_1083_, v___y_1133_, v___x_1094_, v___x_1146_, v___x_1144_);
lean_dec(v___y_1133_);
v___y_1107_ = v___y_1140_;
v___y_1108_ = v___y_1137_;
v___y_1109_ = v___y_1138_;
v___y_1110_ = v___y_1141_;
v___y_1111_ = v___y_1136_;
v___y_1112_ = v___y_1139_;
v___y_1113_ = v___x_1147_;
goto v___jp_1106_;
}
}
v_resetjp_1152_:
{
if (!lean_is_scalar(v_fst_1151_))
{
lean_object* v_val_1155_; 
v_val_1155_ = lean_ctor_get(v_fst_1151_, 0);
lean_inc(v_val_1155_);
lean_dec_ref_known(v_fst_1151_, 1);
if (lean_obj_tag(v_val_1155_) == 1)
{
lean_object* v_val_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1160_; 
v_val_1156_ = lean_ctor_get(v_val_1155_, 0);
lean_inc(v_val_1156_);
lean_dec_ref_known(v_val_1155_, 1);
v___x_1157_ = lean_obj_once(&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes___closed__4, &l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes___closed__4_once, _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes___closed__4);
v___x_1158_ = l_Lean_MessageData_ofExpr(v_val_1156_);
if (v_isShared_1154_ == 0)
{
lean_ctor_set_tag(v___x_1153_, 8);
lean_ctor_set(v___x_1153_, 1, v___x_1158_);
lean_ctor_set(v___x_1153_, 0, v___x_1157_);
v___x_1160_ = v___x_1153_;
goto v_reusejp_1159_;
}
else
{
lean_object* v_reuseFailAlloc_1164_; 
v_reuseFailAlloc_1164_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1164_, 0, v___x_1157_);
lean_ctor_set(v_reuseFailAlloc_1164_, 1, v___x_1158_);
v___x_1160_ = v_reuseFailAlloc_1164_;
goto v_reusejp_1159_;
}
v_reusejp_1159_:
{
lean_object* v___y_1161_; uint8_t v___y_1162_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14___redArg(v___x_1160_, v_a_1086_, v_a_1087_, v_a_1088_, v_a_1089_, v_a_1090_, v_a_1091_);
v___y_1161_ = _res.v0;
v___y_1162_ = _res.v1;
}
if (v___y_1162_ == 0)
{
lean_dec(v___y_1161_);
v___y_1136_ = v_a_1086_;
v___y_1137_ = v_a_1087_;
v___y_1138_ = v_a_1088_;
v___y_1139_ = v_a_1089_;
v___y_1140_ = v_a_1090_;
v___y_1141_ = v_a_1091_;
goto v___jp_1135_;
}
else
{
uint8_t v_tag_1163_; 
lean_dec(v___y_1133_);
lean_dec_ref(v_processing_1084_);
lean_dec_ref(v_plan_1083_);
lean_dec_ref(v_extraDeps_1082_);
lean_dec(v_className_1081_);
v_tag_1163_ = 1;
struct lean_results_1 _res = {v___y_1161_, v_tag_1163_};
return _res;
}
}
}
else
{
lean_dec(v_val_1155_);
lean_del_object(v___x_1153_);
v___y_1136_ = v_a_1086_;
v___y_1137_ = v_a_1087_;
v___y_1138_ = v_a_1088_;
v___y_1139_ = v_a_1089_;
v___y_1140_ = v_a_1090_;
v___y_1141_ = v_a_1091_;
goto v___jp_1135_;
}
}
else
{
lean_del_object(v___x_1153_);
v___y_1136_ = v_a_1086_;
v___y_1137_ = v_a_1087_;
v___y_1138_ = v_a_1088_;
v___y_1139_ = v_a_1089_;
v___y_1140_ = v_a_1090_;
v___y_1141_ = v_a_1091_;
goto v___jp_1135_;
}
}
}
else
{
lean_dec_ref(v_processing_1084_);
lean_dec_ref(v_plan_1083_);
lean_dec_ref(v_extraDeps_1082_);
lean_dec(v_className_1081_);
struct lean_results_1 _res = {v___y_1133_, v___y_1134_};
return _res;
}
v___jp_1095_:
{
size_t v_sz_1103_; lean_object* v___y_1104_; uint8_t v___y_1105_; 
v_sz_1103_ = lean_array_size(v___y_1096_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__11(v_processing_1084_, v_className_1081_, v_extraDeps_1082_, v___y_1096_, v_sz_1103_, v___x_1094_, v_plan_1083_, v___y_1097_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_);
v___y_1104_ = _res.v0;
v___y_1105_ = _res.v1;
}
lean_dec_ref(v___y_1096_);
struct lean_results_1 _res = {v___y_1104_, v___y_1105_};
return _res;
}
v___jp_1106_:
{
lean_object* v___x_1114_; size_t v_sz_1115_; lean_object* v___x_1116_; lean_object* v_fst_1117_; lean_object* v___x_1119_; uint8_t v_isShared_1120_; uint8_t v_isSharedCheck_1131_; 
v___x_1114_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__16___closed__0));
v_sz_1115_ = lean_array_size(v___y_1113_);
v___x_1116_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__13(v_processing_1084_, v___y_1113_, v_sz_1115_, v___x_1094_, v___x_1114_);
v_fst_1117_ = lean_ctor_get(v___x_1116_, 0);
v_isSharedCheck_1131_ = !lean_is_exclusive(v___x_1116_);
if (v_isSharedCheck_1131_ == 0)
{
lean_object* v_unused_1132_; 
v_unused_1132_ = lean_ctor_get(v___x_1116_, 1);
lean_dec(v_unused_1132_);
v___x_1119_ = v___x_1116_;
v_isShared_1120_ = v_isSharedCheck_1131_;
goto v_resetjp_1118_;
}
else
{
lean_inc(v_fst_1117_);
lean_dec(v___x_1116_);
v___x_1119_ = lean_box(0);
v_isShared_1120_ = v_isSharedCheck_1131_;
goto v_resetjp_1118_;
}
v_resetjp_1118_:
{
if (!lean_is_scalar(v_fst_1117_))
{
lean_object* v_val_1121_; 
v_val_1121_ = lean_ctor_get(v_fst_1117_, 0);
lean_inc(v_val_1121_);
lean_dec_ref_known(v_fst_1117_, 1);
if (lean_obj_tag(v_val_1121_) == 1)
{
lean_object* v_val_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1126_; 
v_val_1122_ = lean_ctor_get(v_val_1121_, 0);
lean_inc(v_val_1122_);
lean_dec_ref_known(v_val_1121_, 1);
v___x_1123_ = lean_obj_once(&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes___closed__1, &l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes___closed__1_once, _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes___closed__1);
v___x_1124_ = l_Lean_MessageData_ofExpr(v_val_1122_);
if (v_isShared_1120_ == 0)
{
lean_ctor_set_tag(v___x_1119_, 8);
lean_ctor_set(v___x_1119_, 1, v___x_1124_);
lean_ctor_set(v___x_1119_, 0, v___x_1123_);
v___x_1126_ = v___x_1119_;
goto v_reusejp_1125_;
}
else
{
lean_object* v_reuseFailAlloc_1130_; 
v_reuseFailAlloc_1130_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1130_, 0, v___x_1123_);
lean_ctor_set(v_reuseFailAlloc_1130_, 1, v___x_1124_);
v___x_1126_ = v_reuseFailAlloc_1130_;
goto v_reusejp_1125_;
}
v_reusejp_1125_:
{
lean_object* v___y_1127_; uint8_t v___y_1128_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14___redArg(v___x_1126_, v___y_1111_, v___y_1108_, v___y_1109_, v___y_1112_, v___y_1107_, v___y_1110_);
v___y_1127_ = _res.v0;
v___y_1128_ = _res.v1;
}
if (v___y_1128_ == 0)
{
lean_dec(v___y_1127_);
v___y_1096_ = v___y_1113_;
v___y_1097_ = v___y_1111_;
v___y_1098_ = v___y_1108_;
v___y_1099_ = v___y_1109_;
v___y_1100_ = v___y_1112_;
v___y_1101_ = v___y_1107_;
v___y_1102_ = v___y_1110_;
goto v___jp_1095_;
}
else
{
uint8_t v_tag_1129_; 
lean_dec_ref(v___y_1113_);
lean_dec_ref(v_processing_1084_);
lean_dec_ref(v_plan_1083_);
lean_dec_ref(v_extraDeps_1082_);
lean_dec(v_className_1081_);
v_tag_1129_ = 1;
struct lean_results_1 _res = {v___y_1127_, v_tag_1129_};
return _res;
}
}
}
else
{
lean_dec(v_val_1121_);
lean_del_object(v___x_1119_);
v___y_1096_ = v___y_1113_;
v___y_1097_ = v___y_1111_;
v___y_1098_ = v___y_1108_;
v___y_1099_ = v___y_1109_;
v___y_1100_ = v___y_1112_;
v___y_1101_ = v___y_1107_;
v___y_1102_ = v___y_1110_;
goto v___jp_1095_;
}
}
else
{
lean_del_object(v___x_1119_);
v___y_1096_ = v___y_1113_;
v___y_1097_ = v___y_1111_;
v___y_1098_ = v___y_1108_;
v___y_1099_ = v___y_1109_;
v___y_1100_ = v___y_1112_;
v___y_1101_ = v___y_1107_;
v___y_1102_ = v___y_1110_;
goto v___jp_1095_;
}
}
}
}
}
static lean_object* _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__3(void){
_start:
{
lean_object* v_cls_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; 
v_cls_1175_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__2));
v___x_1176_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___lam__0___closed__1));
v___x_1177_ = l_Lean_Name_append(v___x_1176_, v_cls_1175_);
return v___x_1177_;
}
}
static lean_object* _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__5(void){
_start:
{
lean_object* v___x_1179_; lean_object* v___x_1180_; 
v___x_1179_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__4));
v___x_1180_ = l_Lean_stringToMessageData(v___x_1179_);
return v___x_1180_;
}
}
static lean_object* _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__7(void){
_start:
{
lean_object* v___x_1182_; lean_object* v___x_1183_; 
v___x_1182_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__6));
v___x_1183_ = l_Lean_stringToMessageData(v___x_1182_);
return v___x_1183_;
}
}
static lean_object* _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__9(void){
_start:
{
lean_object* v___x_1185_; lean_object* v___x_1186_; 
v___x_1185_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__8));
v___x_1186_ = l_Lean_stringToMessageData(v___x_1185_);
return v___x_1186_;
}
}
static lean_object* _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__11(void){
_start:
{
lean_object* v___x_1188_; lean_object* v___x_1189_; 
v___x_1188_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__10));
v___x_1189_ = l_Lean_stringToMessageData(v___x_1188_);
return v___x_1189_;
}
}
static lean_object* _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__13(void){
_start:
{
lean_object* v___x_1191_; lean_object* v___x_1192_; 
v___x_1191_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__12));
v___x_1192_ = l_Lean_stringToMessageData(v___x_1191_);
return v___x_1192_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst(lean_object* v_className_1193_, lean_object* v_extraDeps_1194_, lean_object* v_plan_1195_, lean_object* v_processing_1196_, lean_object* v_cls_1197_, lean_object* v_inst_1198_, lean_object* v_a_1199_, lean_object* v_a_1200_, lean_object* v_a_1201_, lean_object* v_a_1202_, lean_object* v_a_1203_, lean_object* v_a_1204_){
_start:
{
lean_object* v_cls_1206_; lean_object* v___y_1208_; lean_object* v___y_1209_; lean_object* v___y_1210_; lean_object* v___y_1211_; lean_object* v___y_1212_; lean_object* v___y_1213_; lean_object* v___y_1214_; lean_object* v___y_1215_; lean_object* v___y_1255_; lean_object* v___y_1256_; lean_object* v___y_1257_; lean_object* v___y_1258_; lean_object* v___y_1259_; lean_object* v___y_1260_; lean_object* v___y_1261_; lean_object* v___y_1262_; lean_object* v___y_1263_; lean_object* v___y_1273_; lean_object* v___y_1274_; lean_object* v___y_1275_; lean_object* v___y_1276_; lean_object* v___y_1277_; lean_object* v___y_1278_; lean_object* v___y_1323_; uint8_t v___y_1324_; 
v_cls_1206_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__2));
{
struct lean_results_1 _res = l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___lam__0(v_cls_1206_, v_a_1199_, v_a_1200_, v_a_1201_, v_a_1202_, v_a_1203_, v_a_1204_);
v___y_1323_ = _res.v0;
v___y_1324_ = _res.v1;
}
if (v___y_1324_ == 0)
{
uint8_t v___x_1325_; 
v___x_1325_ = lean_unbox(v___y_1323_);
lean_dec(v___y_1323_);
if (v___x_1325_ == 0)
{
v___y_1273_ = v_a_1199_;
v___y_1274_ = v_a_1200_;
v___y_1275_ = v_a_1201_;
v___y_1276_ = v_a_1202_;
v___y_1277_ = v_a_1203_;
v___y_1278_ = v_a_1204_;
goto v___jp_1272_;
}
else
{
lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___y_1329_; uint8_t v___y_1330_; 
v___x_1326_ = lean_obj_once(&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__13, &l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__13_once, _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__13);
lean_inc_ref(v_cls_1197_);
v___x_1327_ = l_Lean_MessageData_ofExpr(v_cls_1197_);
v___x_1328_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1328_, 0, v___x_1326_);
lean_ctor_set(v___x_1328_, 1, v___x_1327_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3___redArg(v_cls_1206_, v___x_1328_, v_a_1201_, v_a_1202_, v_a_1203_, v_a_1204_);
v___y_1329_ = _res.v0;
v___y_1330_ = _res.v1;
}
if (v___y_1330_ == 0)
{
lean_dec(v___y_1329_);
v___y_1273_ = v_a_1199_;
v___y_1274_ = v_a_1200_;
v___y_1275_ = v_a_1201_;
v___y_1276_ = v_a_1202_;
v___y_1277_ = v_a_1203_;
v___y_1278_ = v_a_1204_;
goto v___jp_1272_;
}
else
{
uint8_t v_tag_1331_; 
lean_dec_ref(v_inst_1198_);
lean_dec_ref(v_cls_1197_);
lean_dec_ref(v_processing_1196_);
lean_dec_ref(v_plan_1195_);
lean_dec_ref(v_extraDeps_1194_);
lean_dec(v_className_1193_);
v_tag_1331_ = 1;
struct lean_results_1 _res = {v___y_1329_, v_tag_1331_};
return _res;
}
}
}
else
{
uint8_t v_tag_1332_; 
lean_dec_ref(v_inst_1198_);
lean_dec_ref(v_cls_1197_);
lean_dec_ref(v_processing_1196_);
lean_dec_ref(v_plan_1195_);
lean_dec_ref(v_extraDeps_1194_);
lean_dec(v_className_1193_);
v_tag_1332_ = 1;
struct lean_results_1 _res = {v___y_1323_, v_tag_1332_};
return _res;
}
v___jp_1207_:
{
lean_object* v___x_1216_; lean_object* v___x_1217_; size_t v_sz_1218_; size_t v___x_1219_; lean_object* v___y_1220_; uint8_t v___y_1221_; 
v___x_1216_ = lean_unsigned_to_nat(0u);
v___x_1217_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes___closed__2));
v_sz_1218_ = lean_array_size(v___y_1210_);
v___x_1219_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__19(v___y_1209_, v_className_1193_, v___y_1210_, v_sz_1218_, v___x_1219_, v___x_1217_, v___y_1213_, v___y_1215_, v___y_1212_, v___y_1208_, v___y_1214_, v___y_1211_);
v___y_1220_ = _res.v0;
v___y_1221_ = _res.v1;
}
if (v___y_1221_ == 0)
{
lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___y_1226_; uint8_t v___y_1227_; 
v___x_1222_ = lean_array_get_size(v___y_1209_);
v___x_1223_ = lean_unsigned_to_nat(1u);
v___x_1224_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1224_, 0, v___x_1216_);
lean_ctor_set(v___x_1224_, 1, v___x_1222_);
lean_ctor_set(v___x_1224_, 2, v___x_1223_);
v___x_1225_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__21___redArg(v___y_1210_, v___y_1209_, v___x_1224_, v___x_1225_, v___x_1216_, v___y_1213_, v___y_1215_, v___y_1212_, v___y_1208_, v___y_1214_, v___y_1211_);
v___y_1226_ = _res.v0;
v___y_1227_ = _res.v1;
}
lean_dec_ref_known(v___x_1224_, 3);
lean_dec_ref(v___y_1209_);
lean_dec_ref(v___y_1210_);
if (v___y_1227_ == 0)
{
lean_object* v_toCold_1228_; lean_object* v_options_1229_; uint8_t v_hasTrace_1230_; 
lean_dec(v___y_1226_);
v_toCold_1228_ = lean_ctor_get(v___y_1214_, 0);
v_options_1229_ = lean_ctor_get(v_toCold_1228_, 2);
v_hasTrace_1230_ = lean_ctor_get_uint8(v_options_1229_, sizeof(void*)*1);
if (v_hasTrace_1230_ == 0)
{
lean_dec_ref(v_cls_1197_);
return l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes(v_className_1193_, v_extraDeps_1194_, v_plan_1195_, v_processing_1196_, v___y_1220_, v___y_1213_, v___y_1215_, v___y_1212_, v___y_1208_, v___y_1214_, v___y_1211_);
}
else
{
lean_object* v_inheritedTraceOptions_1233_; lean_object* v___x_1234_; uint8_t v___x_1235_; 
v_inheritedTraceOptions_1233_ = lean_ctor_get(v_toCold_1228_, 11);
v___x_1234_ = lean_obj_once(&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__3, &l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__3_once, _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__3);
v___x_1235_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1233_, v_options_1229_, v___x_1234_);
if (v___x_1235_ == 0)
{
lean_dec_ref(v_cls_1197_);
return l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes(v_className_1193_, v_extraDeps_1194_, v_plan_1195_, v_processing_1196_, v___y_1220_, v___y_1213_, v___y_1215_, v___y_1212_, v___y_1208_, v___y_1214_, v___y_1211_);
}
else
{
lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___y_1248_; uint8_t v___y_1249_; 
v___x_1238_ = lean_obj_once(&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__5, &l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__5_once, _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__5);
v___x_1239_ = l_Lean_MessageData_ofExpr(v_cls_1197_);
v___x_1240_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1240_, 0, v___x_1238_);
lean_ctor_set(v___x_1240_, 1, v___x_1239_);
v___x_1241_ = lean_obj_once(&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__7, &l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__7_once, _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__7);
v___x_1242_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1242_, 0, v___x_1240_);
lean_ctor_set(v___x_1242_, 1, v___x_1241_);
lean_inc(v___y_1220_);
v___x_1243_ = lean_array_to_list(v___y_1220_);
v___x_1244_ = lean_box(0);
v___x_1245_ = l_List_mapTR_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__2(v___x_1243_, v___x_1244_);
v___x_1246_ = l_Lean_MessageData_ofList(v___x_1245_);
v___x_1247_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1247_, 0, v___x_1242_);
lean_ctor_set(v___x_1247_, 1, v___x_1246_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3___redArg(v_cls_1206_, v___x_1247_, v___y_1212_, v___y_1208_, v___y_1214_, v___y_1211_);
v___y_1248_ = _res.v0;
v___y_1249_ = _res.v1;
}
if (v___y_1249_ == 0)
{
lean_dec(v___y_1248_);
return l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes(v_className_1193_, v_extraDeps_1194_, v_plan_1195_, v_processing_1196_, v___y_1220_, v___y_1213_, v___y_1215_, v___y_1212_, v___y_1208_, v___y_1214_, v___y_1211_);
}
else
{
uint8_t v_tag_1252_; 
lean_dec(v___y_1220_);
lean_dec_ref(v_processing_1196_);
lean_dec_ref(v_plan_1195_);
lean_dec_ref(v_extraDeps_1194_);
lean_dec(v_className_1193_);
v_tag_1252_ = 1;
struct lean_results_1 _res = {v___y_1248_, v_tag_1252_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1253_; 
lean_dec(v___y_1220_);
lean_dec_ref(v_cls_1197_);
lean_dec_ref(v_processing_1196_);
lean_dec_ref(v_plan_1195_);
lean_dec_ref(v_extraDeps_1194_);
lean_dec(v_className_1193_);
v_tag_1253_ = 1;
struct lean_results_1 _res = {v___y_1226_, v_tag_1253_};
return _res;
}
}
else
{
lean_dec_ref(v___y_1210_);
lean_dec_ref(v___y_1209_);
lean_dec_ref(v_cls_1197_);
lean_dec_ref(v_processing_1196_);
lean_dec_ref(v_plan_1195_);
lean_dec_ref(v_extraDeps_1194_);
lean_dec(v_className_1193_);
struct lean_results_1 _res = {v___y_1220_, v___y_1221_};
return _res;
}
}
v___jp_1254_:
{
lean_object* v___y_1264_; uint8_t v___y_1265_; 
lean_inc_ref(v_cls_1197_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_cls_1197_, v___y_1255_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1263_);
v___y_1264_ = _res.v0;
v___y_1265_ = _res.v1;
}
if (v___y_1265_ == 0)
{
uint8_t v___x_1266_; 
v___x_1266_ = lean_unbox(v___y_1264_);
lean_dec(v___y_1264_);
if (v___x_1266_ == 0)
{
lean_object* v___x_1267_; lean_object* v___y_1268_; uint8_t v___y_1269_; 
v___x_1267_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__21___redArg___closed__1, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__21___redArg___closed__1_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__21___redArg___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__18___redArg(v___x_1267_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1263_);
v___y_1268_ = _res.v0;
v___y_1269_ = _res.v1;
}
if (v___y_1269_ == 0)
{
lean_dec(v___y_1268_);
v___y_1208_ = v___y_1261_;
v___y_1209_ = v___y_1257_;
v___y_1210_ = v___y_1256_;
v___y_1211_ = v___y_1263_;
v___y_1212_ = v___y_1260_;
v___y_1213_ = v___y_1258_;
v___y_1214_ = v___y_1262_;
v___y_1215_ = v___y_1259_;
goto v___jp_1207_;
}
else
{
uint8_t v_tag_1270_; 
lean_dec_ref(v___y_1257_);
lean_dec_ref(v___y_1256_);
lean_dec_ref(v_cls_1197_);
lean_dec_ref(v_processing_1196_);
lean_dec_ref(v_plan_1195_);
lean_dec_ref(v_extraDeps_1194_);
lean_dec(v_className_1193_);
v_tag_1270_ = 1;
struct lean_results_1 _res = {v___y_1268_, v_tag_1270_};
return _res;
}
}
else
{
v___y_1208_ = v___y_1261_;
v___y_1209_ = v___y_1257_;
v___y_1210_ = v___y_1256_;
v___y_1211_ = v___y_1263_;
v___y_1212_ = v___y_1260_;
v___y_1213_ = v___y_1258_;
v___y_1214_ = v___y_1262_;
v___y_1215_ = v___y_1259_;
goto v___jp_1207_;
}
}
else
{
uint8_t v_tag_1271_; 
lean_dec_ref(v___y_1257_);
lean_dec_ref(v___y_1256_);
lean_dec_ref(v_cls_1197_);
lean_dec_ref(v_processing_1196_);
lean_dec_ref(v_plan_1195_);
lean_dec_ref(v_extraDeps_1194_);
lean_dec(v_className_1193_);
v_tag_1271_ = 1;
struct lean_results_1 _res = {v___y_1264_, v_tag_1271_};
return _res;
}
}
v___jp_1272_:
{
lean_object* v_val_1279_; lean_object* v_synthOrder_1280_; lean_object* v___x_1281_; 
v_val_1279_ = lean_ctor_get(v_inst_1198_, 0);
lean_inc_ref(v_val_1279_);
v_synthOrder_1280_ = lean_ctor_get(v_inst_1198_, 1);
lean_inc_ref(v_synthOrder_1280_);
lean_dec_ref(v_inst_1198_);
v___x_1281_ = lean_infer_type(v_val_1279_, v___y_1275_, v___y_1276_, v___y_1277_, v___y_1278_);
if (lean_ptr_tag(v___x_1281_) == 0)
{
lean_object* v_a_1282_; lean_object* v___x_1283_; uint8_t v___x_1284_; lean_object* v___y_1285_; uint8_t v___y_1286_; 
v_a_1282_ = lean_ctor_get(v___x_1281_, 0);
lean_inc(v_a_1282_);
lean_dec_ref_known(v___x_1281_, 1);
v___x_1283_ = lean_box(0);
v___x_1284_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallMetaTelescopeReducing(v_a_1282_, v___x_1283_, v___x_1284_, v___y_1275_, v___y_1276_, v___y_1277_, v___y_1278_);
v___y_1285_ = _res.v0;
v___y_1286_ = _res.v1;
}
if (v___y_1286_ == 0)
{
lean_object* v_snd_1287_; lean_object* v_fst_1288_; lean_object* v___x_1290_; uint8_t v_isShared_1291_; uint8_t v_isSharedCheck_1319_; 
v_snd_1287_ = lean_ctor_get(v___y_1285_, 1);
v_fst_1288_ = lean_ctor_get(v___y_1285_, 0);
v_isSharedCheck_1319_ = !lean_is_exclusive(v___y_1285_);
if (v_isSharedCheck_1319_ == 0)
{
v___x_1290_ = v___y_1285_;
v_isShared_1291_ = v_isSharedCheck_1319_;
goto v_resetjp_1289_;
}
else
{
lean_inc(v_snd_1287_);
lean_inc(v_fst_1288_);
lean_dec(v___y_1285_);
v___x_1290_ = lean_box(0);
v_isShared_1291_ = v_isSharedCheck_1319_;
goto v_resetjp_1289_;
}
v_resetjp_1289_:
{
lean_object* v_snd_1292_; lean_object* v___x_1294_; uint8_t v_isShared_1295_; uint8_t v_isSharedCheck_1317_; 
v_snd_1292_ = lean_ctor_get(v_snd_1287_, 1);
v_isSharedCheck_1317_ = !lean_is_exclusive(v_snd_1287_);
if (v_isSharedCheck_1317_ == 0)
{
lean_object* v_unused_1318_; 
v_unused_1318_ = lean_ctor_get(v_snd_1287_, 0);
lean_dec(v_unused_1318_);
v___x_1294_ = v_snd_1287_;
v_isShared_1295_ = v_isSharedCheck_1317_;
goto v_resetjp_1293_;
}
else
{
lean_inc(v_snd_1292_);
lean_dec(v_snd_1287_);
v___x_1294_ = lean_box(0);
v_isShared_1295_ = v_isSharedCheck_1317_;
goto v_resetjp_1293_;
}
v_resetjp_1293_:
{
lean_object* v___y_1296_; uint8_t v___y_1297_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___lam__0(v_cls_1206_, v___y_1273_, v___y_1274_, v___y_1275_, v___y_1276_, v___y_1277_, v___y_1278_);
v___y_1296_ = _res.v0;
v___y_1297_ = _res.v1;
}
if (v___y_1297_ == 0)
{
uint8_t v___x_1298_; 
v___x_1298_ = lean_unbox(v___y_1296_);
lean_dec(v___y_1296_);
if (v___x_1298_ == 0)
{
lean_del_object(v___x_1294_);
lean_del_object(v___x_1290_);
v___y_1255_ = v_snd_1292_;
v___y_1256_ = v_synthOrder_1280_;
v___y_1257_ = v_fst_1288_;
v___y_1258_ = v___y_1273_;
v___y_1259_ = v___y_1274_;
v___y_1260_ = v___y_1275_;
v___y_1261_ = v___y_1276_;
v___y_1262_ = v___y_1277_;
v___y_1263_ = v___y_1278_;
goto v___jp_1254_;
}
else
{
lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1305_; 
v___x_1299_ = lean_obj_once(&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__9, &l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__9_once, _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__9);
lean_inc(v_fst_1288_);
v___x_1300_ = lean_array_to_list(v_fst_1288_);
v___x_1301_ = lean_box(0);
v___x_1302_ = l_List_mapTR_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__2(v___x_1300_, v___x_1301_);
v___x_1303_ = l_Lean_MessageData_ofList(v___x_1302_);
if (v_isShared_1295_ == 0)
{
lean_ctor_set_tag(v___x_1294_, 8);
lean_ctor_set(v___x_1294_, 1, v___x_1303_);
lean_ctor_set(v___x_1294_, 0, v___x_1299_);
v___x_1305_ = v___x_1294_;
goto v_reusejp_1304_;
}
else
{
lean_object* v_reuseFailAlloc_1315_; 
v_reuseFailAlloc_1315_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1315_, 0, v___x_1299_);
lean_ctor_set(v_reuseFailAlloc_1315_, 1, v___x_1303_);
v___x_1305_ = v_reuseFailAlloc_1315_;
goto v_reusejp_1304_;
}
v_reusejp_1304_:
{
lean_object* v___x_1306_; lean_object* v___x_1308_; 
v___x_1306_ = lean_obj_once(&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__11, &l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__11_once, _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__11);
if (v_isShared_1291_ == 0)
{
lean_ctor_set_tag(v___x_1290_, 8);
lean_ctor_set(v___x_1290_, 1, v___x_1306_);
lean_ctor_set(v___x_1290_, 0, v___x_1305_);
v___x_1308_ = v___x_1290_;
goto v_reusejp_1307_;
}
else
{
lean_object* v_reuseFailAlloc_1314_; 
v_reuseFailAlloc_1314_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1314_, 0, v___x_1305_);
lean_ctor_set(v_reuseFailAlloc_1314_, 1, v___x_1306_);
v___x_1308_ = v_reuseFailAlloc_1314_;
goto v_reusejp_1307_;
}
v_reusejp_1307_:
{
lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___y_1311_; uint8_t v___y_1312_; 
lean_inc(v_snd_1292_);
v___x_1309_ = l_Lean_MessageData_ofExpr(v_snd_1292_);
v___x_1310_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1310_, 0, v___x_1308_);
lean_ctor_set(v___x_1310_, 1, v___x_1309_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3___redArg(v_cls_1206_, v___x_1310_, v___y_1275_, v___y_1276_, v___y_1277_, v___y_1278_);
v___y_1311_ = _res.v0;
v___y_1312_ = _res.v1;
}
if (v___y_1312_ == 0)
{
lean_dec(v___y_1311_);
v___y_1255_ = v_snd_1292_;
v___y_1256_ = v_synthOrder_1280_;
v___y_1257_ = v_fst_1288_;
v___y_1258_ = v___y_1273_;
v___y_1259_ = v___y_1274_;
v___y_1260_ = v___y_1275_;
v___y_1261_ = v___y_1276_;
v___y_1262_ = v___y_1277_;
v___y_1263_ = v___y_1278_;
goto v___jp_1254_;
}
else
{
uint8_t v_tag_1313_; 
lean_dec(v_snd_1292_);
lean_dec(v_fst_1288_);
lean_dec_ref(v_synthOrder_1280_);
lean_dec_ref(v_cls_1197_);
lean_dec_ref(v_processing_1196_);
lean_dec_ref(v_plan_1195_);
lean_dec_ref(v_extraDeps_1194_);
lean_dec(v_className_1193_);
v_tag_1313_ = 1;
struct lean_results_1 _res = {v___y_1311_, v_tag_1313_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1316_; 
lean_del_object(v___x_1294_);
lean_dec(v_snd_1292_);
lean_del_object(v___x_1290_);
lean_dec(v_fst_1288_);
lean_dec_ref(v_synthOrder_1280_);
lean_dec_ref(v_cls_1197_);
lean_dec_ref(v_processing_1196_);
lean_dec_ref(v_plan_1195_);
lean_dec_ref(v_extraDeps_1194_);
lean_dec(v_className_1193_);
v_tag_1316_ = 1;
struct lean_results_1 _res = {v___y_1296_, v_tag_1316_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1320_; 
lean_dec_ref(v_synthOrder_1280_);
lean_dec_ref(v_cls_1197_);
lean_dec_ref(v_processing_1196_);
lean_dec_ref(v_plan_1195_);
lean_dec_ref(v_extraDeps_1194_);
lean_dec(v_className_1193_);
v_tag_1320_ = 1;
struct lean_results_1 _res = {v___y_1285_, v_tag_1320_};
return _res;
}
}
else
{
lean_object* v_a_1321_; uint8_t v_tag_1322_; 
lean_dec_ref(v_synthOrder_1280_);
lean_dec_ref(v_cls_1197_);
lean_dec_ref(v_processing_1196_);
lean_dec_ref(v_plan_1195_);
lean_dec_ref(v_extraDeps_1194_);
lean_dec(v_className_1193_);
v_a_1321_ = lean_ctor_get(v___x_1281_, 0);
lean_inc(v_a_1321_);
lean_dec_ref_known(v___x_1281_, 1);
v_tag_1322_ = 1;
struct lean_results_1 _res = {v_a_1321_, v_tag_1322_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__1(lean_object* v_className_1333_, lean_object* v_extraDeps_1334_, lean_object* v_plan_1335_, lean_object* v_processing_1336_, lean_object* v_a_1337_, lean_object* v_as_1338_, size_t v_sz_1339_, size_t v_i_1340_, lean_object* v_b_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_){
_start:
{
uint8_t v___x_1349_; 
v___x_1349_ = lean_usize_dec_lt(v_i_1340_, v_sz_1339_);
if (v___x_1349_ == 0)
{
uint8_t v_tag_1350_; 
lean_dec_ref(v_a_1337_);
lean_dec_ref(v_processing_1336_);
lean_dec_ref(v_plan_1335_);
lean_dec_ref(v_extraDeps_1334_);
lean_dec(v_className_1333_);
v_tag_1350_ = 0;
struct lean_results_1 _res = {v_b_1341_, v_tag_1350_};
return _res;
}
else
{
lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v_a_1353_; lean_object* v___y_1354_; uint8_t v___y_1355_; 
lean_dec_ref(v_b_1341_);
v___x_1351_ = lean_box(0);
v___x_1352_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__1___closed__0));
v_a_1353_ = lean_array_uget_borrowed(v_as_1338_, v_i_1340_);
lean_inc(v_a_1353_);
lean_inc_ref(v_a_1337_);
lean_inc_ref(v_processing_1336_);
lean_inc_ref(v_plan_1335_);
lean_inc_ref(v_extraDeps_1334_);
lean_inc(v_className_1333_);
{
struct lean_results_1 _res = l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst(v_className_1333_, v_extraDeps_1334_, v_plan_1335_, v_processing_1336_, v_a_1337_, v_a_1353_, v___y_1342_, v___y_1343_, v___y_1344_, v___y_1345_, v___y_1346_, v___y_1347_);
v___y_1354_ = _res.v0;
v___y_1355_ = _res.v1;
}
if (v___y_1355_ == 0)
{
lean_object* v___x_1356_; lean_object* v___x_1357_; uint8_t v_tag_1358_; 
lean_dec_ref(v_a_1337_);
lean_dec_ref(v_processing_1336_);
lean_dec_ref(v_plan_1335_);
lean_dec_ref(v_extraDeps_1334_);
lean_dec(v_className_1333_);
v___x_1356_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1356_, 0, v___y_1354_);
v___x_1357_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1357_, 0, v___x_1356_);
lean_ctor_set(v___x_1357_, 1, v___x_1351_);
v_tag_1358_ = 0;
struct lean_results_1 _res = {v___x_1357_, v_tag_1358_};
return _res;
}
else
{
uint8_t v___x_1359_; 
v___x_1359_ = l_Lean_Exception_isInterrupt(v___y_1354_);
if (v___x_1359_ == 0)
{
uint8_t v___x_1360_; 
lean_inc(v___y_1354_);
v___x_1360_ = l_Lean_Exception_isRuntime(v___y_1354_);
if (v___x_1360_ == 0)
{
size_t v___x_1361_; size_t v___x_1362_; 
lean_dec(v___y_1354_);
v___x_1361_ = ((size_t)1ULL);
v___x_1362_ = lean_usize_add(v_i_1340_, v___x_1361_);
v_i_1340_ = v___x_1362_;
v_b_1341_ = v___x_1352_;
goto _start;
}
else
{
uint8_t v_tag_1365_; 
lean_dec_ref(v_a_1337_);
lean_dec_ref(v_processing_1336_);
lean_dec_ref(v_plan_1335_);
lean_dec_ref(v_extraDeps_1334_);
lean_dec(v_className_1333_);
v_tag_1365_ = 1;
struct lean_results_1 _res = {v___y_1354_, v_tag_1365_};
return _res;
}
}
else
{
uint8_t v_tag_1366_; 
lean_dec_ref(v_a_1337_);
lean_dec_ref(v_processing_1336_);
lean_dec_ref(v_plan_1335_);
lean_dec_ref(v_extraDeps_1334_);
lean_dec(v_className_1333_);
v_tag_1366_ = 1;
struct lean_results_1 _res = {v___y_1354_, v_tag_1366_};
return _res;
}
}
}
}
}
static lean_object* _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__1(void){
_start:
{
lean_object* v___x_1368_; lean_object* v___x_1369_; 
v___x_1368_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__0));
v___x_1369_ = l_Lean_stringToMessageData(v___x_1368_);
return v___x_1369_;
}
}
static lean_object* _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__3(void){
_start:
{
lean_object* v___x_1371_; lean_object* v___x_1372_; 
v___x_1371_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__2));
v___x_1372_ = l_Lean_stringToMessageData(v___x_1371_);
return v___x_1372_;
}
}
static lean_object* _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__5(void){
_start:
{
lean_object* v___x_1374_; lean_object* v___x_1375_; 
v___x_1374_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__4));
v___x_1375_ = l_Lean_stringToMessageData(v___x_1374_);
return v___x_1375_;
}
}
static lean_object* _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__7(void){
_start:
{
lean_object* v___x_1377_; lean_object* v___x_1378_; 
v___x_1377_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__6));
v___x_1378_ = l_Lean_stringToMessageData(v___x_1377_);
return v___x_1378_;
}
}
static lean_object* _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__9(void){
_start:
{
lean_object* v___x_1380_; lean_object* v___x_1381_; 
v___x_1380_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__8));
v___x_1381_ = l_Lean_stringToMessageData(v___x_1380_);
return v___x_1381_;
}
}
static lean_object* _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__11(void){
_start:
{
lean_object* v___x_1383_; lean_object* v___x_1384_; 
v___x_1383_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__10));
v___x_1384_ = l_Lean_stringToMessageData(v___x_1383_);
return v___x_1384_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go(lean_object* v_className_1385_, lean_object* v_extraDeps_1386_, lean_object* v_plan_1387_, lean_object* v_processing_1388_, lean_object* v_type_1389_, lean_object* v_a_1390_, lean_object* v_a_1391_, lean_object* v_a_1392_, lean_object* v_a_1393_, lean_object* v_a_1394_, lean_object* v_a_1395_){
_start:
{
lean_object* v___y_1398_; lean_object* v___y_1399_; lean_object* v___y_1400_; lean_object* v___y_1401_; lean_object* v___y_1402_; lean_object* v___y_1403_; lean_object* v___y_1404_; lean_object* v_toCold_1409_; lean_object* v_currRecDepth_1410_; lean_object* v_ref_1411_; uint16_t v_optionFlags_1412_; uint8_t v_suppressElabErrors_1413_; uint8_t v_checkDeprecated_1414_; uint8_t v_isRecordingDeps_1415_; lean_object* v_maxRecDepth_1416_; lean_object* v_cls_1417_; lean_object* v___y_1419_; lean_object* v___y_1420_; lean_object* v___y_1421_; lean_object* v___y_1422_; lean_object* v___y_1423_; lean_object* v___y_1424_; lean_object* v___y_1425_; lean_object* v___y_1426_; lean_object* v___y_1466_; lean_object* v___y_1467_; lean_object* v___y_1468_; lean_object* v___y_1469_; lean_object* v___y_1470_; lean_object* v___y_1471_; lean_object* v___y_1501_; lean_object* v___y_1502_; lean_object* v___y_1503_; lean_object* v___y_1504_; lean_object* v___x_1538_; uint8_t v___x_1539_; 
v_toCold_1409_ = lean_ctor_get(v_a_1394_, 0);
v_currRecDepth_1410_ = lean_ctor_get(v_a_1394_, 1);
v_ref_1411_ = lean_ctor_get(v_a_1394_, 2);
v_optionFlags_1412_ = lean_ctor_get_uint16(v_a_1394_, sizeof(void*)*3);
v_suppressElabErrors_1413_ = lean_ctor_get_uint8(v_a_1394_, sizeof(void*)*3 + 2);
v_checkDeprecated_1414_ = lean_ctor_get_uint8(v_a_1394_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1415_ = lean_ctor_get_uint8(v_a_1394_, sizeof(void*)*3 + 4);
v_maxRecDepth_1416_ = lean_ctor_get(v_toCold_1409_, 3);
v_cls_1417_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__2));
v___x_1538_ = lean_unsigned_to_nat(0u);
v___x_1539_ = lean_nat_dec_eq(v_maxRecDepth_1416_, v___x_1538_);
if (v___x_1539_ == 0)
{
uint8_t v___x_1540_; 
v___x_1540_ = lean_nat_dec_eq(v_currRecDepth_1410_, v_maxRecDepth_1416_);
if (v___x_1540_ == 0)
{
goto v___jp_1515_;
}
else
{
lean_dec_ref(v_type_1389_);
lean_dec_ref(v_processing_1388_);
lean_dec_ref(v_plan_1387_);
lean_dec_ref(v_extraDeps_1386_);
lean_dec(v_className_1385_);
lean_inc(v_ref_1411_);
return l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__6___redArg(v_ref_1411_);
}
}
else
{
goto v___jp_1515_;
}
v___jp_1397_:
{
lean_object* v___y_1405_; uint8_t v___y_1406_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes(v_className_1385_, v_extraDeps_1386_, v_plan_1387_, v_processing_1388_, v___y_1398_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_, v___y_1403_, v___y_1404_);
v___y_1405_ = _res.v0;
v___y_1406_ = _res.v1;
}
lean_dec_ref(v___y_1403_);
if (v___y_1406_ == 0)
{
lean_object* v___x_1407_; uint8_t v_tag_1408_; 
v___x_1407_ = lean_array_push(v___y_1405_, v_type_1389_);
v_tag_1408_ = 0;
struct lean_results_1 _res = {v___x_1407_, v_tag_1408_};
return _res;
}
else
{
lean_dec_ref(v_type_1389_);
struct lean_results_1 _res = {v___y_1405_, v___y_1406_};
return _res;
}
}
v___jp_1418_:
{
lean_object* v___x_1427_; size_t v_sz_1428_; size_t v___x_1429_; lean_object* v___y_1430_; uint8_t v___y_1431_; 
v___x_1427_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__1___closed__0));
v_sz_1428_ = lean_array_size(v___y_1419_);
v___x_1429_ = ((size_t)0ULL);
lean_inc_ref(v_processing_1388_);
lean_inc_ref(v_plan_1387_);
lean_inc_ref(v_extraDeps_1386_);
lean_inc(v_className_1385_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__1(v_className_1385_, v_extraDeps_1386_, v_plan_1387_, v_processing_1388_, v___y_1420_, v___y_1419_, v_sz_1428_, v___x_1429_, v___x_1427_, v___y_1421_, v___y_1422_, v___y_1423_, v___y_1424_, v___y_1425_, v___y_1426_);
v___y_1430_ = _res.v0;
v___y_1431_ = _res.v1;
}
lean_dec_ref(v___y_1419_);
if (v___y_1431_ == 0)
{
lean_object* v_fst_1432_; lean_object* v___x_1434_; uint8_t v_isShared_1435_; uint8_t v_isSharedCheck_1462_; 
v_fst_1432_ = lean_ctor_get(v___y_1430_, 0);
v_isSharedCheck_1462_ = !lean_is_exclusive(v___y_1430_);
if (v_isSharedCheck_1462_ == 0)
{
lean_object* v_unused_1463_; 
v_unused_1463_ = lean_ctor_get(v___y_1430_, 1);
lean_dec(v_unused_1463_);
v___x_1434_ = v___y_1430_;
v_isShared_1435_ = v_isSharedCheck_1462_;
goto v_resetjp_1433_;
}
else
{
lean_inc(v_fst_1432_);
lean_dec(v___y_1430_);
v___x_1434_ = lean_box(0);
v_isShared_1435_ = v_isSharedCheck_1462_;
goto v_resetjp_1433_;
}
v_resetjp_1433_:
{
if (!lean_is_scalar(v_fst_1432_))
{
lean_object* v_val_1460_; uint8_t v_tag_1461_; 
lean_del_object(v___x_1434_);
lean_dec_ref(v___y_1425_);
lean_dec_ref(v_type_1389_);
lean_dec_ref(v_processing_1388_);
lean_dec_ref(v_plan_1387_);
lean_dec_ref(v_extraDeps_1386_);
lean_dec(v_className_1385_);
v_val_1460_ = lean_ctor_get(v_fst_1432_, 0);
lean_inc(v_val_1460_);
lean_dec_ref_known(v_fst_1432_, 1);
v_tag_1461_ = 0;
struct lean_results_1 _res = {v_val_1460_, v_tag_1461_};
return _res;
}
else
{
lean_object* v___x_1436_; 
lean_inc_ref(v_extraDeps_1386_);
lean_inc(v___y_1426_);
lean_inc_ref(v___y_1425_);
lean_inc(v___y_1424_);
lean_inc_ref(v___y_1423_);
lean_inc(v___y_1422_);
lean_inc_ref(v___y_1421_);
lean_inc_ref(v_type_1389_);
v___x_1436_ = lean_apply_8(v_extraDeps_1386_, v_type_1389_, v___y_1421_, v___y_1422_, v___y_1423_, v___y_1424_, v___y_1425_, v___y_1426_, lean_box(0));
if (lean_ptr_tag(v___x_1436_) == 0)
{
lean_object* v_toCold_1437_; lean_object* v_options_1438_; uint8_t v_hasTrace_1439_; 
v_toCold_1437_ = lean_ctor_get(v___y_1425_, 0);
v_options_1438_ = lean_ctor_get(v_toCold_1437_, 2);
v_hasTrace_1439_ = lean_ctor_get_uint8(v_options_1438_, sizeof(void*)*1);
if (v_hasTrace_1439_ == 0)
{
lean_object* v_a_1440_; 
lean_del_object(v___x_1434_);
v_a_1440_ = lean_ctor_get(v___x_1436_, 0);
lean_inc(v_a_1440_);
lean_dec_ref_known(v___x_1436_, 1);
v___y_1398_ = v_a_1440_;
v___y_1399_ = v___y_1421_;
v___y_1400_ = v___y_1422_;
v___y_1401_ = v___y_1423_;
v___y_1402_ = v___y_1424_;
v___y_1403_ = v___y_1425_;
v___y_1404_ = v___y_1426_;
goto v___jp_1397_;
}
else
{
lean_object* v_a_1441_; lean_object* v_inheritedTraceOptions_1442_; lean_object* v___x_1443_; uint8_t v___x_1444_; 
v_a_1441_ = lean_ctor_get(v___x_1436_, 0);
lean_inc(v_a_1441_);
lean_dec_ref_known(v___x_1436_, 1);
v_inheritedTraceOptions_1442_ = lean_ctor_get(v_toCold_1437_, 11);
v___x_1443_ = lean_obj_once(&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__3, &l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__3_once, _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__3);
v___x_1444_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1442_, v_options_1438_, v___x_1443_);
if (v___x_1444_ == 0)
{
lean_del_object(v___x_1434_);
v___y_1398_ = v_a_1441_;
v___y_1399_ = v___y_1421_;
v___y_1400_ = v___y_1422_;
v___y_1401_ = v___y_1423_;
v___y_1402_ = v___y_1424_;
v___y_1403_ = v___y_1425_;
v___y_1404_ = v___y_1426_;
goto v___jp_1397_;
}
else
{
lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1448_; 
v___x_1445_ = lean_obj_once(&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__1, &l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__1_once, _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__1);
lean_inc_ref(v_type_1389_);
v___x_1446_ = l_Lean_MessageData_ofExpr(v_type_1389_);
if (v_isShared_1435_ == 0)
{
lean_ctor_set_tag(v___x_1434_, 8);
lean_ctor_set(v___x_1434_, 1, v___x_1446_);
lean_ctor_set(v___x_1434_, 0, v___x_1445_);
v___x_1448_ = v___x_1434_;
goto v_reusejp_1447_;
}
else
{
lean_object* v_reuseFailAlloc_1459_; 
v_reuseFailAlloc_1459_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1459_, 0, v___x_1445_);
lean_ctor_set(v_reuseFailAlloc_1459_, 1, v___x_1446_);
v___x_1448_ = v_reuseFailAlloc_1459_;
goto v_reusejp_1447_;
}
v_reusejp_1447_:
{
lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___y_1456_; uint8_t v___y_1457_; 
v___x_1449_ = lean_obj_once(&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__3, &l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__3_once, _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__3);
v___x_1450_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1450_, 0, v___x_1448_);
lean_ctor_set(v___x_1450_, 1, v___x_1449_);
lean_inc(v_a_1441_);
v___x_1451_ = lean_array_to_list(v_a_1441_);
v___x_1452_ = lean_box(0);
v___x_1453_ = l_List_mapTR_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__2(v___x_1451_, v___x_1452_);
v___x_1454_ = l_Lean_MessageData_ofList(v___x_1453_);
v___x_1455_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1455_, 0, v___x_1450_);
lean_ctor_set(v___x_1455_, 1, v___x_1454_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3___redArg(v_cls_1417_, v___x_1455_, v___y_1423_, v___y_1424_, v___y_1425_, v___y_1426_);
v___y_1456_ = _res.v0;
v___y_1457_ = _res.v1;
}
if (v___y_1457_ == 0)
{
lean_dec(v___y_1456_);
v___y_1398_ = v_a_1441_;
v___y_1399_ = v___y_1421_;
v___y_1400_ = v___y_1422_;
v___y_1401_ = v___y_1423_;
v___y_1402_ = v___y_1424_;
v___y_1403_ = v___y_1425_;
v___y_1404_ = v___y_1426_;
goto v___jp_1397_;
}
else
{
uint8_t v_tag_1458_; 
lean_dec(v_a_1441_);
lean_dec_ref(v___y_1425_);
lean_dec_ref(v_type_1389_);
lean_dec_ref(v_processing_1388_);
lean_dec_ref(v_plan_1387_);
lean_dec_ref(v_extraDeps_1386_);
lean_dec(v_className_1385_);
v_tag_1458_ = 1;
struct lean_results_1 _res = {v___y_1456_, v_tag_1458_};
return _res;
}
}
}
}
}
else
{
lean_del_object(v___x_1434_);
lean_dec_ref(v___y_1425_);
lean_dec_ref(v_type_1389_);
lean_dec_ref(v_processing_1388_);
lean_dec_ref(v_plan_1387_);
lean_dec_ref(v_extraDeps_1386_);
lean_dec(v_className_1385_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1436_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1436_);
lean_dec_ref(v___x_1436_);
return _res;
}
}
}
}
else
{
uint8_t v_tag_1464_; 
lean_dec_ref(v___y_1425_);
lean_dec_ref(v_type_1389_);
lean_dec_ref(v_processing_1388_);
lean_dec_ref(v_plan_1387_);
lean_dec_ref(v_extraDeps_1386_);
lean_dec(v_className_1385_);
v_tag_1464_ = 1;
struct lean_results_1 _res = {v___y_1430_, v_tag_1464_};
return _res;
}
}
v___jp_1465_:
{
uint8_t v___x_1472_; 
v___x_1472_ = l_Array_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__0(v_plan_1387_, v_type_1389_);
if (v___x_1472_ == 0)
{
lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___y_1476_; uint8_t v___y_1477_; 
v___x_1473_ = lean_unsigned_to_nat(1u);
v___x_1474_ = lean_mk_empty_array_with_capacity(v___x_1473_);
lean_inc_ref(v_type_1389_);
v___x_1475_ = lean_array_push(v___x_1474_, v_type_1389_);
lean_inc(v_className_1385_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v_className_1385_, v___x_1475_, v___y_1468_, v___y_1469_, v___y_1470_, v___y_1471_);
v___y_1476_ = _res.v0;
v___y_1477_ = _res.v1;
}
if (v___y_1477_ == 0)
{
lean_object* v___y_1478_; uint8_t v___y_1479_; 
lean_inc(v___y_1476_);
{
struct lean_results_1 _res = l_Lean_Meta_SynthInstance_getInstances(v___y_1476_, v___y_1468_, v___y_1469_, v___y_1470_, v___y_1471_);
v___y_1478_ = _res.v0;
v___y_1479_ = _res.v1;
}
if (v___y_1479_ == 0)
{
lean_object* v___y_1480_; uint8_t v___y_1481_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___lam__0(v_cls_1417_, v___y_1466_, v___y_1467_, v___y_1468_, v___y_1469_, v___y_1470_, v___y_1471_);
v___y_1480_ = _res.v0;
v___y_1481_ = _res.v1;
}
if (v___y_1481_ == 0)
{
uint8_t v___x_1482_; 
v___x_1482_ = lean_unbox(v___y_1480_);
lean_dec(v___y_1480_);
if (v___x_1482_ == 0)
{
v___y_1419_ = v___y_1478_;
v___y_1420_ = v___y_1476_;
v___y_1421_ = v___y_1466_;
v___y_1422_ = v___y_1467_;
v___y_1423_ = v___y_1468_;
v___y_1424_ = v___y_1469_;
v___y_1425_ = v___y_1470_;
v___y_1426_ = v___y_1471_;
goto v___jp_1418_;
}
else
{
lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___y_1493_; uint8_t v___y_1494_; 
v___x_1483_ = lean_obj_once(&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__5, &l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__5_once, _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__5);
lean_inc(v___y_1476_);
v___x_1484_ = l_Lean_MessageData_ofExpr(v___y_1476_);
v___x_1485_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1485_, 0, v___x_1483_);
lean_ctor_set(v___x_1485_, 1, v___x_1484_);
v___x_1486_ = lean_obj_once(&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__3, &l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__3_once, _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__3);
v___x_1487_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1487_, 0, v___x_1485_);
lean_ctor_set(v___x_1487_, 1, v___x_1486_);
v___x_1488_ = lean_array_get_size(v___y_1478_);
v___x_1489_ = l_Nat_reprFast(v___x_1488_);
v___x_1490_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1490_, 0, v___x_1489_);
v___x_1491_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1491_, 0, v___x_1490_);
v___x_1492_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1492_, 0, v___x_1487_);
lean_ctor_set(v___x_1492_, 1, v___x_1491_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3___redArg(v_cls_1417_, v___x_1492_, v___y_1468_, v___y_1469_, v___y_1470_, v___y_1471_);
v___y_1493_ = _res.v0;
v___y_1494_ = _res.v1;
}
if (v___y_1494_ == 0)
{
lean_dec(v___y_1493_);
v___y_1419_ = v___y_1478_;
v___y_1420_ = v___y_1476_;
v___y_1421_ = v___y_1466_;
v___y_1422_ = v___y_1467_;
v___y_1423_ = v___y_1468_;
v___y_1424_ = v___y_1469_;
v___y_1425_ = v___y_1470_;
v___y_1426_ = v___y_1471_;
goto v___jp_1418_;
}
else
{
uint8_t v_tag_1495_; 
lean_dec(v___y_1478_);
lean_dec(v___y_1476_);
lean_dec_ref(v___y_1470_);
lean_dec_ref(v_type_1389_);
lean_dec_ref(v_processing_1388_);
lean_dec_ref(v_plan_1387_);
lean_dec_ref(v_extraDeps_1386_);
lean_dec(v_className_1385_);
v_tag_1495_ = 1;
struct lean_results_1 _res = {v___y_1493_, v_tag_1495_};
return _res;
}
}
}
else
{
uint8_t v_tag_1496_; 
lean_dec(v___y_1478_);
lean_dec(v___y_1476_);
lean_dec_ref(v___y_1470_);
lean_dec_ref(v_type_1389_);
lean_dec_ref(v_processing_1388_);
lean_dec_ref(v_plan_1387_);
lean_dec_ref(v_extraDeps_1386_);
lean_dec(v_className_1385_);
v_tag_1496_ = 1;
struct lean_results_1 _res = {v___y_1480_, v_tag_1496_};
return _res;
}
}
else
{
uint8_t v_tag_1497_; 
lean_dec(v___y_1476_);
lean_dec_ref(v___y_1470_);
lean_dec_ref(v_type_1389_);
lean_dec_ref(v_processing_1388_);
lean_dec_ref(v_plan_1387_);
lean_dec_ref(v_extraDeps_1386_);
lean_dec(v_className_1385_);
v_tag_1497_ = 1;
struct lean_results_1 _res = {v___y_1478_, v_tag_1497_};
return _res;
}
}
else
{
uint8_t v_tag_1498_; 
lean_dec_ref(v___y_1470_);
lean_dec_ref(v_type_1389_);
lean_dec_ref(v_processing_1388_);
lean_dec_ref(v_plan_1387_);
lean_dec_ref(v_extraDeps_1386_);
lean_dec(v_className_1385_);
v_tag_1498_ = 1;
struct lean_results_1 _res = {v___y_1476_, v_tag_1498_};
return _res;
}
}
else
{
uint8_t v_tag_1499_; 
lean_dec_ref(v___y_1470_);
lean_dec_ref(v_type_1389_);
lean_dec_ref(v_processing_1388_);
lean_dec_ref(v_extraDeps_1386_);
lean_dec(v_className_1385_);
v_tag_1499_ = 0;
struct lean_results_1 _res = {v_plan_1387_, v_tag_1499_};
return _res;
}
}
v___jp_1500_:
{
lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___y_1512_; uint8_t v___y_1513_; 
v___x_1505_ = l_List_mapTR_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__2(v___y_1504_, v___y_1503_);
v___x_1506_ = l_Lean_MessageData_ofList(v___x_1505_);
v___x_1507_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1507_, 0, v___y_1501_);
lean_ctor_set(v___x_1507_, 1, v___x_1506_);
v___x_1508_ = lean_obj_once(&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__7, &l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__7_once, _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__7);
v___x_1509_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1509_, 0, v___x_1507_);
lean_ctor_set(v___x_1509_, 1, v___x_1508_);
lean_inc_ref(v_type_1389_);
v___x_1510_ = l_Lean_MessageData_ofExpr(v_type_1389_);
v___x_1511_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1511_, 0, v___x_1509_);
lean_ctor_set(v___x_1511_, 1, v___x_1510_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3___redArg(v_cls_1417_, v___x_1511_, v_a_1392_, v_a_1393_, v___y_1502_, v_a_1395_);
v___y_1512_ = _res.v0;
v___y_1513_ = _res.v1;
}
if (v___y_1513_ == 0)
{
lean_dec(v___y_1512_);
v___y_1466_ = v_a_1390_;
v___y_1467_ = v_a_1391_;
v___y_1468_ = v_a_1392_;
v___y_1469_ = v_a_1393_;
v___y_1470_ = v___y_1502_;
v___y_1471_ = v_a_1395_;
goto v___jp_1465_;
}
else
{
uint8_t v_tag_1514_; 
lean_dec_ref(v___y_1502_);
lean_dec_ref(v_type_1389_);
lean_dec_ref(v_processing_1388_);
lean_dec_ref(v_plan_1387_);
lean_dec_ref(v_extraDeps_1386_);
lean_dec(v_className_1385_);
v_tag_1514_ = 1;
struct lean_results_1 _res = {v___y_1512_, v_tag_1514_};
return _res;
}
}
v___jp_1515_:
{
lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___y_1519_; uint8_t v___y_1520_; 
v___x_1516_ = lean_unsigned_to_nat(1u);
v___x_1517_ = lean_nat_add(v_currRecDepth_1410_, v___x_1516_);
lean_inc(v_ref_1411_);
lean_inc_ref(v_toCold_1409_);
v___x_1518_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1518_, 0, v_toCold_1409_);
lean_ctor_set(v___x_1518_, 1, v___x_1517_);
lean_ctor_set(v___x_1518_, 2, v_ref_1411_);
lean_ctor_set_uint16(v___x_1518_, sizeof(void*)*3, v_optionFlags_1412_);
lean_ctor_set_uint8(v___x_1518_, sizeof(void*)*3 + 2, v_suppressElabErrors_1413_);
lean_ctor_set_uint8(v___x_1518_, sizeof(void*)*3 + 3, v_checkDeprecated_1414_);
lean_ctor_set_uint8(v___x_1518_, sizeof(void*)*3 + 4, v_isRecordingDeps_1415_);
{
struct lean_results_1 _res = l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___lam__0(v_cls_1417_, v_a_1390_, v_a_1391_, v_a_1392_, v_a_1393_, v___x_1518_, v_a_1395_);
v___y_1519_ = _res.v0;
v___y_1520_ = _res.v1;
}
if (v___y_1520_ == 0)
{
uint8_t v___x_1521_; 
v___x_1521_ = lean_unbox(v___y_1519_);
lean_dec(v___y_1519_);
if (v___x_1521_ == 0)
{
v___y_1466_ = v_a_1390_;
v___y_1467_ = v_a_1391_;
v___y_1468_ = v_a_1392_;
v___y_1469_ = v_a_1393_;
v___y_1470_ = v___x_1518_;
v___y_1471_ = v_a_1395_;
goto v___jp_1465_;
}
else
{
lean_object* v_buckets_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; uint8_t v___x_1533_; 
v_buckets_1522_ = lean_ctor_get(v_processing_1388_, 1);
v___x_1523_ = lean_obj_once(&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__9, &l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__9_once, _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__9);
lean_inc_ref(v_plan_1387_);
v___x_1524_ = lean_array_to_list(v_plan_1387_);
v___x_1525_ = lean_box(0);
v___x_1526_ = l_List_mapTR_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__2(v___x_1524_, v___x_1525_);
v___x_1527_ = l_Lean_MessageData_ofList(v___x_1526_);
v___x_1528_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1528_, 0, v___x_1523_);
lean_ctor_set(v___x_1528_, 1, v___x_1527_);
v___x_1529_ = lean_obj_once(&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__11, &l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__11_once, _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__11);
v___x_1530_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1530_, 0, v___x_1528_);
lean_ctor_set(v___x_1530_, 1, v___x_1529_);
v___x_1531_ = lean_array_get_size(v_buckets_1522_);
v___x_1532_ = lean_unsigned_to_nat(0u);
v___x_1533_ = lean_nat_dec_lt(v___x_1532_, v___x_1531_);
if (v___x_1533_ == 0)
{
v___y_1501_ = v___x_1530_;
v___y_1502_ = v___x_1518_;
v___y_1503_ = v___x_1525_;
v___y_1504_ = v___x_1525_;
goto v___jp_1500_;
}
else
{
size_t v___x_1534_; size_t v___x_1535_; lean_object* v___x_1536_; 
v___x_1534_ = lean_usize_of_nat(v___x_1531_);
v___x_1535_ = ((size_t)0ULL);
v___x_1536_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__5(v_buckets_1522_, v___x_1534_, v___x_1535_, v___x_1525_);
v___y_1501_ = v___x_1530_;
v___y_1502_ = v___x_1518_;
v___y_1503_ = v___x_1525_;
v___y_1504_ = v___x_1536_;
goto v___jp_1500_;
}
}
}
else
{
uint8_t v_tag_1537_; 
lean_dec_ref_known(v___x_1518_, 3);
lean_dec_ref(v_type_1389_);
lean_dec_ref(v_processing_1388_);
lean_dec_ref(v_plan_1387_);
lean_dec_ref(v_extraDeps_1386_);
lean_dec(v_className_1385_);
v_tag_1537_ = 1;
struct lean_results_1 _res = {v___y_1519_, v_tag_1537_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__11(lean_object* v_processing_1543_, lean_object* v_className_1544_, lean_object* v_extraDeps_1545_, lean_object* v_as_1546_, size_t v_sz_1547_, size_t v_i_1548_, lean_object* v_b_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_){
_start:
{
uint8_t v___x_1557_; 
v___x_1557_ = lean_usize_dec_lt(v_i_1548_, v_sz_1547_);
if (v___x_1557_ == 0)
{
uint8_t v_tag_1558_; 
lean_dec_ref(v_extraDeps_1545_);
lean_dec(v_className_1544_);
lean_dec_ref(v_processing_1543_);
v_tag_1558_ = 0;
struct lean_results_1 _res = {v_b_1549_, v_tag_1558_};
return _res;
}
else
{
lean_object* v_a_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___y_1562_; uint8_t v___y_1563_; 
v_a_1559_ = lean_array_uget_borrowed(v_as_1546_, v_i_1548_);
v___x_1560_ = lean_box(0);
lean_inc_n(v_a_1559_, 2);
lean_inc_ref(v_processing_1543_);
v___x_1561_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8___redArg(v_processing_1543_, v_a_1559_, v___x_1560_);
lean_inc_ref(v_extraDeps_1545_);
lean_inc(v_className_1544_);
{
struct lean_results_1 _res = l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go(v_className_1544_, v_extraDeps_1545_, v_b_1549_, v___x_1561_, v_a_1559_, v___y_1550_, v___y_1551_, v___y_1552_, v___y_1553_, v___y_1554_, v___y_1555_);
v___y_1562_ = _res.v0;
v___y_1563_ = _res.v1;
}
if (v___y_1563_ == 0)
{
size_t v___x_1564_; size_t v___x_1565_; 
v___x_1564_ = ((size_t)1ULL);
v___x_1565_ = lean_usize_add(v_i_1548_, v___x_1564_);
v_i_1548_ = v___x_1565_;
v_b_1549_ = v___y_1562_;
goto _start;
}
else
{
lean_dec_ref(v_extraDeps_1545_);
lean_dec(v_className_1544_);
lean_dec_ref(v_processing_1543_);
struct lean_results_1 _res = {v___y_1562_, v___y_1563_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__11___boxed(lean_object* v_processing_1568_, lean_object* v_className_1569_, lean_object* v_extraDeps_1570_, lean_object* v_as_1571_, lean_object* v_sz_1572_, lean_object* v_i_1573_, lean_object* v_b_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_, lean_object* v___y_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_, lean_object* v___y_1581_){
_start:
{
size_t v_sz_boxed_1582_; size_t v_i_boxed_1583_; lean_object* v_res_1584_; 
v_sz_boxed_1582_ = lean_unbox_usize(v_sz_1572_);
lean_dec(v_sz_1572_);
v_i_boxed_1583_ = lean_unbox_usize(v_i_1573_);
lean_dec(v_i_1573_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__11(v_processing_1568_, v_className_1569_, v_extraDeps_1570_, v_as_1571_, v_sz_boxed_1582_, v_i_boxed_1583_, v_b_1574_, v___y_1575_, v___y_1576_, v___y_1577_, v___y_1578_, v___y_1579_, v___y_1580_);
v_res_1584_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1584_, 0, _res.v0);
}
lean_dec(v___y_1580_);
lean_dec_ref(v___y_1579_);
lean_dec(v___y_1578_);
lean_dec_ref(v___y_1577_);
lean_dec(v___y_1576_);
lean_dec_ref(v___y_1575_);
lean_dec_ref(v_as_1571_);
return v_res_1584_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__1___boxed(lean_object* v_className_1585_, lean_object* v_extraDeps_1586_, lean_object* v_plan_1587_, lean_object* v_processing_1588_, lean_object* v_a_1589_, lean_object* v_as_1590_, lean_object* v_sz_1591_, lean_object* v_i_1592_, lean_object* v_b_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_, lean_object* v___y_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_){
_start:
{
size_t v_sz_boxed_1601_; size_t v_i_boxed_1602_; lean_object* v_res_1603_; 
v_sz_boxed_1601_ = lean_unbox_usize(v_sz_1591_);
lean_dec(v_sz_1591_);
v_i_boxed_1602_ = lean_unbox_usize(v_i_1592_);
lean_dec(v_i_1592_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__1(v_className_1585_, v_extraDeps_1586_, v_plan_1587_, v_processing_1588_, v_a_1589_, v_as_1590_, v_sz_boxed_1601_, v_i_boxed_1602_, v_b_1593_, v___y_1594_, v___y_1595_, v___y_1596_, v___y_1597_, v___y_1598_, v___y_1599_);
v_res_1603_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1603_, 0, _res.v0);
}
lean_dec(v___y_1599_);
lean_dec_ref(v___y_1598_);
lean_dec(v___y_1597_);
lean_dec_ref(v___y_1596_);
lean_dec(v___y_1595_);
lean_dec_ref(v___y_1594_);
lean_dec_ref(v_as_1590_);
return v_res_1603_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes___boxed(lean_object* v_className_1604_, lean_object* v_extraDeps_1605_, lean_object* v_plan_1606_, lean_object* v_processing_1607_, lean_object* v_depTypes_1608_, lean_object* v_a_1609_, lean_object* v_a_1610_, lean_object* v_a_1611_, lean_object* v_a_1612_, lean_object* v_a_1613_, lean_object* v_a_1614_, lean_object* v_a_1615_){
_start:
{
lean_object* v_res_1616_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes(v_className_1604_, v_extraDeps_1605_, v_plan_1606_, v_processing_1607_, v_depTypes_1608_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_, v_a_1613_, v_a_1614_);
v_res_1616_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1616_, 0, _res.v0);
}
lean_dec(v_a_1614_);
lean_dec_ref(v_a_1613_);
lean_dec(v_a_1612_);
lean_dec_ref(v_a_1611_);
lean_dec(v_a_1610_);
lean_dec_ref(v_a_1609_);
return v_res_1616_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___boxed(lean_object* v_className_1617_, lean_object* v_extraDeps_1618_, lean_object* v_plan_1619_, lean_object* v_processing_1620_, lean_object* v_cls_1621_, lean_object* v_inst_1622_, lean_object* v_a_1623_, lean_object* v_a_1624_, lean_object* v_a_1625_, lean_object* v_a_1626_, lean_object* v_a_1627_, lean_object* v_a_1628_, lean_object* v_a_1629_){
_start:
{
lean_object* v_res_1630_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst(v_className_1617_, v_extraDeps_1618_, v_plan_1619_, v_processing_1620_, v_cls_1621_, v_inst_1622_, v_a_1623_, v_a_1624_, v_a_1625_, v_a_1626_, v_a_1627_, v_a_1628_);
v_res_1630_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1630_, 0, _res.v0);
}
lean_dec(v_a_1628_);
lean_dec_ref(v_a_1627_);
lean_dec(v_a_1626_);
lean_dec_ref(v_a_1625_);
lean_dec(v_a_1624_);
lean_dec_ref(v_a_1623_);
return v_res_1630_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___boxed(lean_object* v_className_1631_, lean_object* v_extraDeps_1632_, lean_object* v_plan_1633_, lean_object* v_processing_1634_, lean_object* v_type_1635_, lean_object* v_a_1636_, lean_object* v_a_1637_, lean_object* v_a_1638_, lean_object* v_a_1639_, lean_object* v_a_1640_, lean_object* v_a_1641_, lean_object* v_a_1642_){
_start:
{
lean_object* v_res_1643_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go(v_className_1631_, v_extraDeps_1632_, v_plan_1633_, v_processing_1634_, v_type_1635_, v_a_1636_, v_a_1637_, v_a_1638_, v_a_1639_, v_a_1640_, v_a_1641_);
v_res_1643_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1643_, 0, _res.v0);
}
lean_dec(v_a_1641_);
lean_dec_ref(v_a_1640_);
lean_dec(v_a_1639_);
lean_dec_ref(v_a_1638_);
lean_dec(v_a_1637_);
lean_dec_ref(v_a_1636_);
return v_res_1643_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__9(lean_object* v_e_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__9___redArg(v_e_1644_, v___y_1648_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__9___boxed(lean_object* v_e_1654_, lean_object* v___y_1655_, lean_object* v___y_1656_, lean_object* v___y_1657_, lean_object* v___y_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_){
_start:
{
lean_object* v_res_1662_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__9(v_e_1654_, v___y_1655_, v___y_1656_, v___y_1657_, v___y_1658_, v___y_1659_, v___y_1660_);
v_res_1662_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1662_, 0, _res.v0);
}
lean_dec(v___y_1660_);
lean_dec_ref(v___y_1659_);
lean_dec(v___y_1658_);
lean_dec_ref(v___y_1657_);
lean_dec(v___y_1656_);
lean_dec_ref(v___y_1655_);
return v_res_1662_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3(lean_object* v_cls_1663_, lean_object* v_msg_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3___redArg(v_cls_1663_, v_msg_1664_, v___y_1667_, v___y_1668_, v___y_1669_, v___y_1670_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3___boxed(lean_object* v_cls_1674_, lean_object* v_msg_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_){
_start:
{
lean_object* v_res_1683_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3(v_cls_1674_, v_msg_1675_, v___y_1676_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_);
v_res_1683_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1683_, 0, _res.v0);
}
lean_dec(v___y_1681_);
lean_dec_ref(v___y_1680_);
lean_dec(v___y_1679_);
lean_dec_ref(v___y_1678_);
lean_dec(v___y_1677_);
lean_dec_ref(v___y_1676_);
return v_res_1683_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8(lean_object* v_00_u03b2_1684_, lean_object* v_m_1685_, lean_object* v_a_1686_, lean_object* v_b_1687_){
_start:
{
lean_object* v___x_1688_; 
v___x_1688_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8___redArg(v_m_1685_, v_a_1686_, v_b_1687_);
return v___x_1688_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__12(lean_object* v_00_u03b2_1689_, lean_object* v_m_1690_, lean_object* v_a_1691_){
_start:
{
uint8_t v___x_1692_; 
v___x_1692_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__12___redArg(v_m_1690_, v_a_1691_);
return v___x_1692_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__12___boxed(lean_object* v_00_u03b2_1693_, lean_object* v_m_1694_, lean_object* v_a_1695_){
_start:
{
uint8_t v_res_1696_; lean_object* v_r_1697_; 
v_res_1696_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__12(v_00_u03b2_1693_, v_m_1694_, v_a_1695_);
lean_dec_ref(v_a_1695_);
lean_dec_ref(v_m_1694_);
v_r_1697_ = lean_box(v_res_1696_);
return v_r_1697_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14(lean_object* v_00_u03b1_1698_, lean_object* v_msg_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14___redArg(v_msg_1699_, v___y_1700_, v___y_1701_, v___y_1702_, v___y_1703_, v___y_1704_, v___y_1705_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14___boxed(lean_object* v_00_u03b1_1709_, lean_object* v_msg_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_){
_start:
{
lean_object* v_res_1718_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14(v_00_u03b1_1709_, v_msg_1710_, v___y_1711_, v___y_1712_, v___y_1713_, v___y_1714_, v___y_1715_, v___y_1716_);
v_res_1718_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1718_, 0, _res.v0);
}
lean_dec(v___y_1716_);
lean_dec_ref(v___y_1715_);
lean_dec(v___y_1714_);
lean_dec_ref(v___y_1713_);
lean_dec(v___y_1712_);
lean_dec_ref(v___y_1711_);
return v_res_1718_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__18(lean_object* v_00_u03b1_1719_, lean_object* v_msg_1720_, lean_object* v___y_1721_, lean_object* v___y_1722_, lean_object* v___y_1723_, lean_object* v___y_1724_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__18___redArg(v_msg_1720_, v___y_1721_, v___y_1722_, v___y_1723_, v___y_1724_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__18___boxed(lean_object* v_00_u03b1_1728_, lean_object* v_msg_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_){
_start:
{
lean_object* v_res_1735_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__18(v_00_u03b1_1728_, v_msg_1729_, v___y_1730_, v___y_1731_, v___y_1732_, v___y_1733_);
v_res_1735_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1735_, 0, _res.v0);
}
lean_dec(v___y_1733_);
lean_dec_ref(v___y_1732_);
lean_dec(v___y_1731_);
lean_dec_ref(v___y_1730_);
return v_res_1735_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__21(lean_object* v___x_1736_, lean_object* v_fst_1737_, lean_object* v_range_1738_, lean_object* v_b_1739_, lean_object* v_i_1740_, lean_object* v_hs_1741_, lean_object* v_hl_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_){
_start:
{
return l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__21___redArg(v___x_1736_, v_fst_1737_, v_range_1738_, v_b_1739_, v_i_1740_, v___y_1743_, v___y_1744_, v___y_1745_, v___y_1746_, v___y_1747_, v___y_1748_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__21___boxed(lean_object* v___x_1752_, lean_object* v_fst_1753_, lean_object* v_range_1754_, lean_object* v_b_1755_, lean_object* v_i_1756_, lean_object* v_hs_1757_, lean_object* v_hl_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_, lean_object* v___y_1764_, lean_object* v___y_1765_){
_start:
{
lean_object* v_res_1766_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst_spec__21(v___x_1752_, v_fst_1753_, v_range_1754_, v_b_1755_, v_i_1756_, v_hs_1757_, v_hl_1758_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_);
v_res_1766_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1766_, 0, _res.v0);
}
lean_dec(v___y_1764_);
lean_dec_ref(v___y_1763_);
lean_dec(v___y_1762_);
lean_dec_ref(v___y_1761_);
lean_dec(v___y_1760_);
lean_dec_ref(v___y_1759_);
lean_dec_ref(v_range_1754_);
lean_dec_ref(v_fst_1753_);
lean_dec_ref(v___x_1752_);
return v_res_1766_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__10(lean_object* v_00_u03b2_1767_, lean_object* v_a_1768_, lean_object* v_x_1769_){
_start:
{
uint8_t v___x_1770_; 
v___x_1770_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__10___redArg(v_a_1768_, v_x_1769_);
return v___x_1770_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__10___boxed(lean_object* v_00_u03b2_1771_, lean_object* v_a_1772_, lean_object* v_x_1773_){
_start:
{
uint8_t v_res_1774_; lean_object* v_r_1775_; 
v_res_1774_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__10(v_00_u03b2_1771_, v_a_1772_, v_x_1773_);
lean_dec(v_x_1773_);
lean_dec_ref(v_a_1772_);
v_r_1775_ = lean_box(v_res_1774_);
return v_r_1775_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__11(lean_object* v_00_u03b2_1776_, lean_object* v_data_1777_){
_start:
{
lean_object* v___x_1778_; 
v___x_1778_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__11___redArg(v_data_1777_);
return v___x_1778_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18(lean_object* v_msgData_1779_, lean_object* v_macroStack_1780_, lean_object* v___y_1781_, lean_object* v___y_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_, lean_object* v___y_1785_, lean_object* v___y_1786_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18___redArg(v_msgData_1779_, v_macroStack_1780_, v___y_1785_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18___boxed(lean_object* v_msgData_1790_, lean_object* v_macroStack_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_){
_start:
{
lean_object* v_res_1799_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18(v_msgData_1790_, v_macroStack_1791_, v___y_1792_, v___y_1793_, v___y_1794_, v___y_1795_, v___y_1796_, v___y_1797_);
v_res_1799_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1799_, 0, _res.v0);
}
lean_dec(v___y_1797_);
lean_dec_ref(v___y_1796_);
lean_dec(v___y_1795_);
lean_dec_ref(v___y_1794_);
lean_dec(v___y_1793_);
lean_dec_ref(v___y_1792_);
return v_res_1799_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__11_spec__14(lean_object* v_00_u03b2_1800_, lean_object* v_i_1801_, lean_object* v_source_1802_, lean_object* v_target_1803_){
_start:
{
lean_object* v___x_1804_; 
v___x_1804_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__11_spec__14___redArg(v_i_1801_, v_source_1802_, v_target_1803_);
return v___x_1804_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__11_spec__14_spec__26(lean_object* v_00_u03b2_1805_, lean_object* v_x_1806_, lean_object* v_x_1807_){
_start:
{
lean_object* v___x_1808_; 
v___x_1808_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8_spec__11_spec__14_spec__26___redArg(v_x_1806_, v_x_1807_);
return v___x_1808_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; 
v___x_1809_ = lean_unsigned_to_nat(32u);
v___x_1810_ = lean_mk_empty_array_with_capacity(v___x_1809_);
v___x_1811_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1811_, 0, v___x_1810_);
return v___x_1811_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__0___redArg___closed__1(void){
_start:
{
size_t v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; 
v___x_1812_ = ((size_t)5ULL);
v___x_1813_ = lean_unsigned_to_nat(0u);
v___x_1814_ = lean_unsigned_to_nat(32u);
v___x_1815_ = lean_mk_empty_array_with_capacity(v___x_1814_);
v___x_1816_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__0___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__0___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__0___redArg___closed__0);
v___x_1817_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1817_, 0, v___x_1816_);
lean_ctor_set(v___x_1817_, 1, v___x_1815_);
lean_ctor_set(v___x_1817_, 2, v___x_1813_);
lean_ctor_set(v___x_1817_, 3, v___x_1813_);
lean_ctor_set_usize(v___x_1817_, 4, v___x_1812_);
return v___x_1817_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__0___redArg(lean_object* v___y_1818_){
_start:
{
lean_object* v___x_1820_; lean_object* v_traceState_1821_; lean_object* v_traces_1822_; lean_object* v___x_1823_; lean_object* v_traceState_1824_; lean_object* v_env_1825_; lean_object* v_nextMacroScope_1826_; lean_object* v_ngen_1827_; lean_object* v_auxDeclNGen_1828_; lean_object* v_cache_1829_; lean_object* v_recordedDeps_1830_; lean_object* v_messages_1831_; lean_object* v_infoState_1832_; lean_object* v_snapshotTasks_1833_; lean_object* v___x_1835_; uint8_t v_isShared_1836_; uint8_t v_isSharedCheck_1852_; 
v___x_1820_ = lean_st_ref_get(v___y_1818_);
v_traceState_1821_ = lean_ctor_get(v___x_1820_, 4);
lean_inc_ref(v_traceState_1821_);
lean_dec(v___x_1820_);
v_traces_1822_ = lean_ctor_get(v_traceState_1821_, 0);
lean_inc_ref(v_traces_1822_);
lean_dec_ref(v_traceState_1821_);
v___x_1823_ = lean_st_ref_take(v___y_1818_);
v_traceState_1824_ = lean_ctor_get(v___x_1823_, 4);
v_env_1825_ = lean_ctor_get(v___x_1823_, 0);
v_nextMacroScope_1826_ = lean_ctor_get(v___x_1823_, 1);
v_ngen_1827_ = lean_ctor_get(v___x_1823_, 2);
v_auxDeclNGen_1828_ = lean_ctor_get(v___x_1823_, 3);
v_cache_1829_ = lean_ctor_get(v___x_1823_, 5);
v_recordedDeps_1830_ = lean_ctor_get(v___x_1823_, 6);
v_messages_1831_ = lean_ctor_get(v___x_1823_, 7);
v_infoState_1832_ = lean_ctor_get(v___x_1823_, 8);
v_snapshotTasks_1833_ = lean_ctor_get(v___x_1823_, 9);
v_isSharedCheck_1852_ = !lean_is_exclusive(v___x_1823_);
if (v_isSharedCheck_1852_ == 0)
{
v___x_1835_ = v___x_1823_;
v_isShared_1836_ = v_isSharedCheck_1852_;
goto v_resetjp_1834_;
}
else
{
lean_inc(v_snapshotTasks_1833_);
lean_inc(v_infoState_1832_);
lean_inc(v_messages_1831_);
lean_inc(v_recordedDeps_1830_);
lean_inc(v_cache_1829_);
lean_inc(v_traceState_1824_);
lean_inc(v_auxDeclNGen_1828_);
lean_inc(v_ngen_1827_);
lean_inc(v_nextMacroScope_1826_);
lean_inc(v_env_1825_);
lean_dec(v___x_1823_);
v___x_1835_ = lean_box(0);
v_isShared_1836_ = v_isSharedCheck_1852_;
goto v_resetjp_1834_;
}
v_resetjp_1834_:
{
uint64_t v_tid_1837_; lean_object* v___x_1839_; uint8_t v_isShared_1840_; uint8_t v_isSharedCheck_1850_; 
v_tid_1837_ = lean_ctor_get_uint64(v_traceState_1824_, sizeof(void*)*1);
v_isSharedCheck_1850_ = !lean_is_exclusive(v_traceState_1824_);
if (v_isSharedCheck_1850_ == 0)
{
lean_object* v_unused_1851_; 
v_unused_1851_ = lean_ctor_get(v_traceState_1824_, 0);
lean_dec(v_unused_1851_);
v___x_1839_ = v_traceState_1824_;
v_isShared_1840_ = v_isSharedCheck_1850_;
goto v_resetjp_1838_;
}
else
{
lean_dec(v_traceState_1824_);
v___x_1839_ = lean_box(0);
v_isShared_1840_ = v_isSharedCheck_1850_;
goto v_resetjp_1838_;
}
v_resetjp_1838_:
{
lean_object* v___x_1841_; lean_object* v___x_1843_; 
v___x_1841_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__0___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__0___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__0___redArg___closed__1);
if (v_isShared_1840_ == 0)
{
lean_ctor_set(v___x_1839_, 0, v___x_1841_);
v___x_1843_ = v___x_1839_;
goto v_reusejp_1842_;
}
else
{
lean_object* v_reuseFailAlloc_1849_; 
v_reuseFailAlloc_1849_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1849_, 0, v___x_1841_);
lean_ctor_set_uint64(v_reuseFailAlloc_1849_, sizeof(void*)*1, v_tid_1837_);
v___x_1843_ = v_reuseFailAlloc_1849_;
goto v_reusejp_1842_;
}
v_reusejp_1842_:
{
lean_object* v___x_1845_; 
if (v_isShared_1836_ == 0)
{
lean_ctor_set(v___x_1835_, 4, v___x_1843_);
v___x_1845_ = v___x_1835_;
goto v_reusejp_1844_;
}
else
{
lean_object* v_reuseFailAlloc_1848_; 
v_reuseFailAlloc_1848_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1848_, 0, v_env_1825_);
lean_ctor_set(v_reuseFailAlloc_1848_, 1, v_nextMacroScope_1826_);
lean_ctor_set(v_reuseFailAlloc_1848_, 2, v_ngen_1827_);
lean_ctor_set(v_reuseFailAlloc_1848_, 3, v_auxDeclNGen_1828_);
lean_ctor_set(v_reuseFailAlloc_1848_, 4, v___x_1843_);
lean_ctor_set(v_reuseFailAlloc_1848_, 5, v_cache_1829_);
lean_ctor_set(v_reuseFailAlloc_1848_, 6, v_recordedDeps_1830_);
lean_ctor_set(v_reuseFailAlloc_1848_, 7, v_messages_1831_);
lean_ctor_set(v_reuseFailAlloc_1848_, 8, v_infoState_1832_);
lean_ctor_set(v_reuseFailAlloc_1848_, 9, v_snapshotTasks_1833_);
v___x_1845_ = v_reuseFailAlloc_1848_;
goto v_reusejp_1844_;
}
v_reusejp_1844_:
{
lean_object* v___x_1846_; uint8_t v_tag_1847_; 
v___x_1846_ = lean_st_ref_put(v___y_1818_, v___x_1845_);
v_tag_1847_ = 0;
struct lean_results_1 _res = {v_traces_1822_, v_tag_1847_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__0___redArg___boxed(lean_object* v___y_1853_, lean_object* v___y_1854_){
_start:
{
lean_object* v_res_1855_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__0___redArg(v___y_1853_);
v_res_1855_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1855_, 0, _res.v0);
}
lean_dec(v___y_1853_);
return v_res_1855_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__0(lean_object* v___y_1856_, lean_object* v___y_1857_, lean_object* v___y_1858_, lean_object* v___y_1859_, lean_object* v___y_1860_, lean_object* v___y_1861_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__0___redArg(v___y_1861_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__0___boxed(lean_object* v___y_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_){
_start:
{
lean_object* v_res_1872_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__0(v___y_1865_, v___y_1866_, v___y_1867_, v___y_1868_, v___y_1869_, v___y_1870_);
v_res_1872_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1872_, 0, _res.v0);
}
lean_dec(v___y_1870_);
lean_dec_ref(v___y_1869_);
lean_dec(v___y_1868_);
lean_dec_ref(v___y_1867_);
lean_dec(v___y_1866_);
lean_dec_ref(v___y_1865_);
return v_res_1872_;
}
}
static lean_object* _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1874_; lean_object* v___x_1875_; 
v___x_1874_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___lam__0___closed__0));
v___x_1875_ = l_Lean_stringToMessageData(v___x_1874_);
return v___x_1875_;
}
}
static lean_object* _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1877_; lean_object* v___x_1878_; 
v___x_1877_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___lam__0___closed__2));
v___x_1878_ = l_Lean_stringToMessageData(v___x_1877_);
return v___x_1878_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___lam__0(lean_object* v_className_1879_, lean_object* v_type_1880_, lean_object* v_r_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_){
_start:
{
lean_object* v___x_1889_; uint8_t v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___y_1900_; 
v___x_1889_ = lean_obj_once(&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___lam__0___closed__1, &l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___lam__0___closed__1_once, _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___lam__0___closed__1);
v___x_1890_ = 0;
v___x_1891_ = l_Lean_MessageData_ofConstName(v_className_1879_, v___x_1890_);
v___x_1892_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1892_, 0, v___x_1889_);
lean_ctor_set(v___x_1892_, 1, v___x_1891_);
v___x_1893_ = lean_obj_once(&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___lam__0___closed__3, &l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___lam__0___closed__3_once, _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___lam__0___closed__3);
v___x_1894_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1894_, 0, v___x_1892_);
lean_ctor_set(v___x_1894_, 1, v___x_1893_);
v___x_1895_ = l_Lean_MessageData_ofExpr(v_type_1880_);
v___x_1896_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1896_, 0, v___x_1894_);
lean_ctor_set(v___x_1896_, 1, v___x_1895_);
v___x_1897_ = lean_obj_once(&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__3, &l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__3_once, _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__3);
v___x_1898_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1898_, 0, v___x_1896_);
lean_ctor_set(v___x_1898_, 1, v___x_1897_);
if (lean_ptr_tag(v_r_1881_) == 0)
{
lean_object* v_a_1903_; lean_object* v___x_1904_; 
v_a_1903_ = lean_ctor_get(v_r_1881_, 0);
lean_inc(v_a_1903_);
lean_dec_ref_known(v_r_1881_, 1);
v___x_1904_ = l_Lean_Exception_toMessageData(v_a_1903_);
lean_dec(v_a_1903_);
v___y_1900_ = v___x_1904_;
goto v___jp_1899_;
}
else
{
lean_object* v_a_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; 
v_a_1905_ = lean_ctor_get(v_r_1881_, 0);
lean_inc(v_a_1905_);
lean_dec_ref_known(v_r_1881_, 1);
v___x_1906_ = lean_array_to_list(v_a_1905_);
v___x_1907_ = lean_box(0);
v___x_1908_ = l_List_mapTR_loop___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__2(v___x_1906_, v___x_1907_);
v___x_1909_ = l_Lean_MessageData_ofList(v___x_1908_);
v___y_1900_ = v___x_1909_;
goto v___jp_1899_;
}
v___jp_1899_:
{
lean_object* v___x_1901_; uint8_t v_tag_1902_; 
v___x_1901_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1901_, 0, v___x_1898_);
lean_ctor_set(v___x_1901_, 1, v___y_1900_);
v_tag_1902_ = 0;
struct lean_results_1 _res = {v___x_1901_, v_tag_1902_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___lam__0___boxed(lean_object* v_className_1910_, lean_object* v_type_1911_, lean_object* v_r_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_, lean_object* v___y_1916_, lean_object* v___y_1917_, lean_object* v___y_1918_, lean_object* v___y_1919_){
_start:
{
lean_object* v_res_1920_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___lam__0(v_className_1910_, v_type_1911_, v_r_1912_, v___y_1913_, v___y_1914_, v___y_1915_, v___y_1916_, v___y_1917_, v___y_1918_);
v_res_1920_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1920_, 0, _res.v0);
}
lean_dec(v___y_1918_);
lean_dec_ref(v___y_1917_);
lean_dec(v___y_1916_);
lean_dec_ref(v___y_1915_);
lean_dec(v___y_1914_);
lean_dec_ref(v___y_1913_);
return v_res_1920_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__4(lean_object* v_opts_1921_, lean_object* v_opt_1922_){
_start:
{
lean_object* v_name_1923_; lean_object* v_defValue_1924_; lean_object* v_map_1925_; lean_object* v___x_1926_; 
v_name_1923_ = lean_ctor_get(v_opt_1922_, 0);
v_defValue_1924_ = lean_ctor_get(v_opt_1922_, 1);
v_map_1925_ = lean_ctor_get(v_opts_1921_, 0);
v___x_1926_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1925_, v_name_1923_);
if (!lean_is_scalar(v___x_1926_))
{
lean_object* v_val_1927_; 
v_val_1927_ = lean_ctor_get(v___x_1926_, 0);
lean_inc(v_val_1927_);
lean_dec_ref_known(v___x_1926_, 1);
if (lean_obj_tag(v_val_1927_) == 3)
{
lean_object* v_v_1928_; 
v_v_1928_ = lean_ctor_get(v_val_1927_, 0);
lean_inc(v_v_1928_);
lean_dec_ref_known(v_val_1927_, 1);
return v_v_1928_;
}
else
{
lean_dec(v_val_1927_);
lean_inc(v_defValue_1924_);
return v_defValue_1924_;
}
}
else
{
lean_inc(v_defValue_1924_);
return v_defValue_1924_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__4___boxed(lean_object* v_opts_1929_, lean_object* v_opt_1930_){
_start:
{
lean_object* v_res_1931_; 
v_res_1931_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__4(v_opts_1929_, v_opt_1930_);
lean_dec_ref(v_opt_1930_);
lean_dec_ref(v_opts_1929_);
return v_res_1931_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__3(lean_object* v_e_1932_){
_start:
{
if (lean_ptr_tag(v_e_1932_) == 0)
{
uint8_t v___x_1933_; 
v___x_1933_ = 2;
return v___x_1933_;
}
else
{
uint8_t v___x_1934_; 
v___x_1934_ = 0;
return v___x_1934_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__3___boxed(lean_object* v_e_1935_){
_start:
{
uint8_t v_res_1936_; lean_object* v_r_1937_; 
v_res_1936_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__3(v_e_1935_);
lean_dec_ref(v_e_1935_);
v_r_1937_ = lean_box(v_res_1936_);
return v_r_1937_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__2___redArg(lean_object* v_x_1938_){
_start:
{
if (lean_ptr_tag(v_x_1938_) == 0)
{
lean_object* v_a_1940_; uint8_t v_tag_1941_; 
v_a_1940_ = lean_ctor_get(v_x_1938_, 0);
v_tag_1941_ = 1;
lean_inc(v_a_1940_);
struct lean_results_1 _res = {v_a_1940_, v_tag_1941_};
return _res;
}
else
{
lean_object* v_a_1942_; uint8_t v_tag_1943_; 
v_a_1942_ = lean_ctor_get(v_x_1938_, 0);
v_tag_1943_ = 0;
lean_inc(v_a_1942_);
struct lean_results_1 _res = {v_a_1942_, v_tag_1943_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__2___redArg___boxed(lean_object* v_x_1944_, lean_object* v___y_1945_){
_start:
{
lean_object* v_res_1946_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__2___redArg(v_x_1944_);
v_res_1946_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1946_, 0, _res.v0);
}
lean_dec_ref(v_x_1944_);
return v_res_1946_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__1_spec__2(size_t v_sz_1947_, size_t v_i_1948_, lean_object* v_bs_1949_){
_start:
{
uint8_t v___x_1950_; 
v___x_1950_ = lean_usize_dec_lt(v_i_1948_, v_sz_1947_);
if (v___x_1950_ == 0)
{
return v_bs_1949_;
}
else
{
lean_object* v_v_1951_; lean_object* v_msg_1952_; lean_object* v___x_1953_; lean_object* v_bs_x27_1954_; size_t v___x_1955_; size_t v___x_1956_; lean_object* v___x_1957_; 
v_v_1951_ = lean_array_uget_borrowed(v_bs_1949_, v_i_1948_);
v_msg_1952_ = lean_ctor_get(v_v_1951_, 1);
lean_inc_ref(v_msg_1952_);
v___x_1953_ = lean_unsigned_to_nat(0u);
v_bs_x27_1954_ = lean_array_uset(v_bs_1949_, v_i_1948_, v___x_1953_);
v___x_1955_ = ((size_t)1ULL);
v___x_1956_ = lean_usize_add(v_i_1948_, v___x_1955_);
v___x_1957_ = lean_array_uset(v_bs_x27_1954_, v_i_1948_, v_msg_1952_);
v_i_1948_ = v___x_1956_;
v_bs_1949_ = v___x_1957_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__1_spec__2___boxed(lean_object* v_sz_1959_, lean_object* v_i_1960_, lean_object* v_bs_1961_){
_start:
{
size_t v_sz_boxed_1962_; size_t v_i_boxed_1963_; lean_object* v_res_1964_; 
v_sz_boxed_1962_ = lean_unbox_usize(v_sz_1959_);
lean_dec(v_sz_1959_);
v_i_boxed_1963_ = lean_unbox_usize(v_i_1960_);
lean_dec(v_i_1960_);
v_res_1964_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__1_spec__2(v_sz_boxed_1962_, v_i_boxed_1963_, v_bs_1961_);
return v_res_1964_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__1___redArg(lean_object* v_oldTraces_1965_, lean_object* v_data_1966_, lean_object* v_ref_1967_, lean_object* v_msg_1968_, lean_object* v___y_1969_, lean_object* v___y_1970_, lean_object* v___y_1971_, lean_object* v___y_1972_){
_start:
{
lean_object* v_toCold_1974_; lean_object* v_currRecDepth_1975_; lean_object* v_ref_1976_; uint16_t v_optionFlags_1977_; uint8_t v_suppressElabErrors_1978_; uint8_t v_checkDeprecated_1979_; uint8_t v_isRecordingDeps_1980_; lean_object* v_ref_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v_traceState_1984_; lean_object* v_traces_1985_; lean_object* v___x_1986_; size_t v_sz_1987_; size_t v___x_1988_; lean_object* v___x_1989_; lean_object* v_msg_1990_; lean_object* v___y_1991_; uint8_t v___y_1992_; lean_object* v___x_1993_; lean_object* v_traceState_1994_; lean_object* v_env_1995_; lean_object* v_nextMacroScope_1996_; lean_object* v_ngen_1997_; lean_object* v_auxDeclNGen_1998_; lean_object* v_cache_1999_; lean_object* v_recordedDeps_2000_; lean_object* v_messages_2001_; lean_object* v_infoState_2002_; lean_object* v_snapshotTasks_2003_; lean_object* v___x_2005_; uint8_t v_isShared_2006_; uint8_t v_isSharedCheck_2024_; 
v_toCold_1974_ = lean_ctor_get(v___y_1971_, 0);
v_currRecDepth_1975_ = lean_ctor_get(v___y_1971_, 1);
v_ref_1976_ = lean_ctor_get(v___y_1971_, 2);
v_optionFlags_1977_ = lean_ctor_get_uint16(v___y_1971_, sizeof(void*)*3);
v_suppressElabErrors_1978_ = lean_ctor_get_uint8(v___y_1971_, sizeof(void*)*3 + 2);
v_checkDeprecated_1979_ = lean_ctor_get_uint8(v___y_1971_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1980_ = lean_ctor_get_uint8(v___y_1971_, sizeof(void*)*3 + 4);
v_ref_1981_ = l_Lean_replaceRef(v_ref_1967_, v_ref_1976_);
lean_inc(v_currRecDepth_1975_);
lean_inc_ref(v_toCold_1974_);
v___x_1982_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1982_, 0, v_toCold_1974_);
lean_ctor_set(v___x_1982_, 1, v_currRecDepth_1975_);
lean_ctor_set(v___x_1982_, 2, v_ref_1981_);
lean_ctor_set_uint16(v___x_1982_, sizeof(void*)*3, v_optionFlags_1977_);
lean_ctor_set_uint8(v___x_1982_, sizeof(void*)*3 + 2, v_suppressElabErrors_1978_);
lean_ctor_set_uint8(v___x_1982_, sizeof(void*)*3 + 3, v_checkDeprecated_1979_);
lean_ctor_set_uint8(v___x_1982_, sizeof(void*)*3 + 4, v_isRecordingDeps_1980_);
v___x_1983_ = lean_st_ref_get(v___y_1972_);
v_traceState_1984_ = lean_ctor_get(v___x_1983_, 4);
lean_inc_ref(v_traceState_1984_);
lean_dec(v___x_1983_);
v_traces_1985_ = lean_ctor_get(v_traceState_1984_, 0);
lean_inc_ref(v_traces_1985_);
lean_dec_ref(v_traceState_1984_);
v___x_1986_ = l_Lean_PersistentArray_toArray___redArg(v_traces_1985_);
lean_dec_ref(v_traces_1985_);
v_sz_1987_ = lean_array_size(v___x_1986_);
v___x_1988_ = ((size_t)0ULL);
v___x_1989_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__1_spec__2(v_sz_1987_, v___x_1988_, v___x_1986_);
v_msg_1990_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_1990_, 0, v_data_1966_);
lean_ctor_set(v_msg_1990_, 1, v_msg_1968_);
lean_ctor_set(v_msg_1990_, 2, v___x_1989_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3_spec__4(v_msg_1990_, v___y_1969_, v___y_1970_, v___x_1982_, v___y_1972_);
v___y_1991_ = _res.v0;
v___y_1992_ = _res.v1;
}
lean_dec_ref_known(v___x_1982_, 3);
v___x_1993_ = lean_st_ref_take(v___y_1972_);
v_traceState_1994_ = lean_ctor_get(v___x_1993_, 4);
v_env_1995_ = lean_ctor_get(v___x_1993_, 0);
v_nextMacroScope_1996_ = lean_ctor_get(v___x_1993_, 1);
v_ngen_1997_ = lean_ctor_get(v___x_1993_, 2);
v_auxDeclNGen_1998_ = lean_ctor_get(v___x_1993_, 3);
v_cache_1999_ = lean_ctor_get(v___x_1993_, 5);
v_recordedDeps_2000_ = lean_ctor_get(v___x_1993_, 6);
v_messages_2001_ = lean_ctor_get(v___x_1993_, 7);
v_infoState_2002_ = lean_ctor_get(v___x_1993_, 8);
v_snapshotTasks_2003_ = lean_ctor_get(v___x_1993_, 9);
v_isSharedCheck_2024_ = !lean_is_exclusive(v___x_1993_);
if (v_isSharedCheck_2024_ == 0)
{
v___x_2005_ = v___x_1993_;
v_isShared_2006_ = v_isSharedCheck_2024_;
goto v_resetjp_2004_;
}
else
{
lean_inc(v_snapshotTasks_2003_);
lean_inc(v_infoState_2002_);
lean_inc(v_messages_2001_);
lean_inc(v_recordedDeps_2000_);
lean_inc(v_cache_1999_);
lean_inc(v_traceState_1994_);
lean_inc(v_auxDeclNGen_1998_);
lean_inc(v_ngen_1997_);
lean_inc(v_nextMacroScope_1996_);
lean_inc(v_env_1995_);
lean_dec(v___x_1993_);
v___x_2005_ = lean_box(0);
v_isShared_2006_ = v_isSharedCheck_2024_;
goto v_resetjp_2004_;
}
v_resetjp_2004_:
{
uint64_t v_tid_2007_; lean_object* v___x_2009_; uint8_t v_isShared_2010_; uint8_t v_isSharedCheck_2022_; 
v_tid_2007_ = lean_ctor_get_uint64(v_traceState_1994_, sizeof(void*)*1);
v_isSharedCheck_2022_ = !lean_is_exclusive(v_traceState_1994_);
if (v_isSharedCheck_2022_ == 0)
{
lean_object* v_unused_2023_; 
v_unused_2023_ = lean_ctor_get(v_traceState_1994_, 0);
lean_dec(v_unused_2023_);
v___x_2009_ = v_traceState_1994_;
v_isShared_2010_ = v_isSharedCheck_2022_;
goto v_resetjp_2008_;
}
else
{
lean_dec(v_traceState_1994_);
v___x_2009_ = lean_box(0);
v_isShared_2010_ = v_isSharedCheck_2022_;
goto v_resetjp_2008_;
}
v_resetjp_2008_:
{
lean_object* v___x_2011_; lean_object* v___x_2012_; lean_object* v___x_2013_; lean_object* v___x_2015_; 
v___x_2011_ = lean_box(0);
v___x_2012_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2012_, 0, v_ref_1967_);
lean_ctor_set(v___x_2012_, 1, v___y_1991_);
v___x_2013_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_1965_, v___x_2012_);
if (v_isShared_2010_ == 0)
{
lean_ctor_set(v___x_2009_, 0, v___x_2013_);
v___x_2015_ = v___x_2009_;
goto v_reusejp_2014_;
}
else
{
lean_object* v_reuseFailAlloc_2021_; 
v_reuseFailAlloc_2021_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2021_, 0, v___x_2013_);
lean_ctor_set_uint64(v_reuseFailAlloc_2021_, sizeof(void*)*1, v_tid_2007_);
v___x_2015_ = v_reuseFailAlloc_2021_;
goto v_reusejp_2014_;
}
v_reusejp_2014_:
{
lean_object* v___x_2017_; 
if (v_isShared_2006_ == 0)
{
lean_ctor_set(v___x_2005_, 4, v___x_2015_);
v___x_2017_ = v___x_2005_;
goto v_reusejp_2016_;
}
else
{
lean_object* v_reuseFailAlloc_2020_; 
v_reuseFailAlloc_2020_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2020_, 0, v_env_1995_);
lean_ctor_set(v_reuseFailAlloc_2020_, 1, v_nextMacroScope_1996_);
lean_ctor_set(v_reuseFailAlloc_2020_, 2, v_ngen_1997_);
lean_ctor_set(v_reuseFailAlloc_2020_, 3, v_auxDeclNGen_1998_);
lean_ctor_set(v_reuseFailAlloc_2020_, 4, v___x_2015_);
lean_ctor_set(v_reuseFailAlloc_2020_, 5, v_cache_1999_);
lean_ctor_set(v_reuseFailAlloc_2020_, 6, v_recordedDeps_2000_);
lean_ctor_set(v_reuseFailAlloc_2020_, 7, v_messages_2001_);
lean_ctor_set(v_reuseFailAlloc_2020_, 8, v_infoState_2002_);
lean_ctor_set(v_reuseFailAlloc_2020_, 9, v_snapshotTasks_2003_);
v___x_2017_ = v_reuseFailAlloc_2020_;
goto v_reusejp_2016_;
}
v_reusejp_2016_:
{
lean_object* v___x_2018_; uint8_t v_tag_2019_; 
v___x_2018_ = lean_st_ref_put(v___y_1972_, v___x_2017_);
v_tag_2019_ = 0;
struct lean_results_1 _res = {v___x_2011_, v_tag_2019_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__1___redArg___boxed(lean_object* v_oldTraces_2025_, lean_object* v_data_2026_, lean_object* v_ref_2027_, lean_object* v_msg_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_){
_start:
{
lean_object* v_res_2034_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__1___redArg(v_oldTraces_2025_, v_data_2026_, v_ref_2027_, v_msg_2028_, v___y_2029_, v___y_2030_, v___y_2031_, v___y_2032_);
v_res_2034_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2034_, 0, _res.v0);
}
lean_dec(v___y_2032_);
lean_dec_ref(v___y_2031_);
lean_dec(v___y_2030_);
lean_dec_ref(v___y_2029_);
return v_res_2034_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1___closed__1(void){
_start:
{
lean_object* v___x_2036_; lean_object* v___x_2037_; 
v___x_2036_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1___closed__0));
v___x_2037_ = l_Lean_stringToMessageData(v___x_2036_);
return v___x_2037_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1(lean_object* v_cls_2038_, uint8_t v_collapsed_2039_, lean_object* v_tag_2040_, lean_object* v_opts_2041_, uint8_t v_clsEnabled_2042_, lean_object* v_oldTraces_2043_, lean_object* v_msg_2044_, lean_object* v_resStartStop_2045_, lean_object* v___y_2046_, lean_object* v___y_2047_, lean_object* v___y_2048_, lean_object* v___y_2049_, lean_object* v___y_2050_, lean_object* v___y_2051_){
_start:
{
lean_object* v_fst_2053_; lean_object* v_snd_2054_; lean_object* v___y_2056_; lean_object* v___y_2057_; lean_object* v_data_2058_; lean_object* v_fst_2064_; lean_object* v_snd_2065_; lean_object* v___x_2066_; uint8_t v___x_2067_; lean_object* v___y_2069_; lean_object* v_a_2070_; uint8_t v___y_2085_; double v___y_2118_; 
v_fst_2053_ = lean_ctor_get(v_resStartStop_2045_, 0);
lean_inc(v_fst_2053_);
v_snd_2054_ = lean_ctor_get(v_resStartStop_2045_, 1);
lean_inc(v_snd_2054_);
lean_dec_ref(v_resStartStop_2045_);
v_fst_2064_ = lean_ctor_get(v_snd_2054_, 0);
lean_inc(v_fst_2064_);
v_snd_2065_ = lean_ctor_get(v_snd_2054_, 1);
lean_inc(v_snd_2065_);
lean_dec(v_snd_2054_);
v___x_2066_ = l_Lean_trace_profiler;
v___x_2067_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__21(v_opts_2041_, v___x_2066_);
if (v___x_2067_ == 0)
{
v___y_2085_ = v___x_2067_;
goto v___jp_2084_;
}
else
{
lean_object* v___x_2123_; uint8_t v___x_2124_; 
v___x_2123_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2124_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__21(v_opts_2041_, v___x_2123_);
if (v___x_2124_ == 0)
{
lean_object* v___x_2125_; lean_object* v___x_2126_; double v___x_2127_; double v___x_2128_; double v___x_2129_; 
v___x_2125_ = l_Lean_trace_profiler_threshold;
v___x_2126_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__4(v_opts_2041_, v___x_2125_);
v___x_2127_ = lean_float_of_nat(v___x_2126_);
lean_dec(v___x_2126_);
v___x_2128_ = lean_float_of_bits(4652007308841189376ULL);
v___x_2129_ = lean_float_div(v___x_2127_, v___x_2128_);
v___y_2118_ = v___x_2129_;
goto v___jp_2117_;
}
else
{
lean_object* v___x_2130_; lean_object* v___x_2131_; double v___x_2132_; 
v___x_2130_ = l_Lean_trace_profiler_threshold;
v___x_2131_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__4(v_opts_2041_, v___x_2130_);
v___x_2132_ = lean_float_of_nat(v___x_2131_);
lean_dec(v___x_2131_);
v___y_2118_ = v___x_2132_;
goto v___jp_2117_;
}
}
v___jp_2055_:
{
lean_object* v___y_2059_; uint8_t v___y_2060_; 
lean_inc(v___y_2057_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__1___redArg(v_oldTraces_2043_, v_data_2058_, v___y_2057_, v___y_2056_, v___y_2048_, v___y_2049_, v___y_2050_, v___y_2051_);
v___y_2059_ = _res.v0;
v___y_2060_ = _res.v1;
}
if (v___y_2060_ == 0)
{
lean_object* v___y_2061_; uint8_t v___y_2062_; 
lean_dec(v___y_2059_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__2___redArg(v_fst_2053_);
v___y_2061_ = _res.v0;
v___y_2062_ = _res.v1;
}
lean_dec(v_fst_2053_);
struct lean_results_1 _res = {v___y_2061_, v___y_2062_};
return _res;
}
else
{
uint8_t v_tag_2063_; 
lean_dec(v_fst_2053_);
v_tag_2063_ = 1;
struct lean_results_1 _res = {v___y_2059_, v_tag_2063_};
return _res;
}
}
v___jp_2068_:
{
uint8_t v_result_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; double v___x_2074_; lean_object* v_data_2075_; 
v_result_2071_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__3(v_fst_2053_);
v___x_2072_ = lean_box(v_result_2071_);
v___x_2073_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2073_, 0, v___x_2072_);
v___x_2074_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_2040_);
lean_inc_ref(v___x_2073_);
lean_inc(v_cls_2038_);
v_data_2075_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2075_, 0, v_cls_2038_);
lean_ctor_set(v_data_2075_, 1, v___x_2073_);
lean_ctor_set(v_data_2075_, 2, v_tag_2040_);
lean_ctor_set_float(v_data_2075_, sizeof(void*)*3, v___x_2074_);
lean_ctor_set_float(v_data_2075_, sizeof(void*)*3 + 8, v___x_2074_);
lean_ctor_set_uint8(v_data_2075_, sizeof(void*)*3 + 16, v_collapsed_2039_);
if (v___x_2067_ == 0)
{
lean_dec_ref_known(v___x_2073_, 1);
lean_dec(v_snd_2065_);
lean_dec(v_fst_2064_);
lean_dec_ref(v_tag_2040_);
lean_dec(v_cls_2038_);
v___y_2056_ = v_a_2070_;
v___y_2057_ = v___y_2069_;
v_data_2058_ = v_data_2075_;
goto v___jp_2055_;
}
else
{
lean_object* v_data_2076_; double v___x_2077_; double v___x_2078_; 
lean_dec_ref_known(v_data_2075_, 3);
v_data_2076_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2076_, 0, v_cls_2038_);
lean_ctor_set(v_data_2076_, 1, v___x_2073_);
lean_ctor_set(v_data_2076_, 2, v_tag_2040_);
v___x_2077_ = lean_unbox_float(v_fst_2064_);
lean_dec(v_fst_2064_);
lean_ctor_set_float(v_data_2076_, sizeof(void*)*3, v___x_2077_);
v___x_2078_ = lean_unbox_float(v_snd_2065_);
lean_dec(v_snd_2065_);
lean_ctor_set_float(v_data_2076_, sizeof(void*)*3 + 8, v___x_2078_);
lean_ctor_set_uint8(v_data_2076_, sizeof(void*)*3 + 16, v_collapsed_2039_);
v___y_2056_ = v_a_2070_;
v___y_2057_ = v___y_2069_;
v_data_2058_ = v_data_2076_;
goto v___jp_2055_;
}
}
v___jp_2079_:
{
lean_object* v_ref_2080_; lean_object* v___x_2081_; 
v_ref_2080_ = lean_ctor_get(v___y_2050_, 2);
lean_inc(v___y_2051_);
lean_inc_ref(v___y_2050_);
lean_inc(v___y_2049_);
lean_inc_ref(v___y_2048_);
lean_inc(v___y_2047_);
lean_inc_ref(v___y_2046_);
lean_inc(v_fst_2053_);
v___x_2081_ = lean_apply_8(v_msg_2044_, v_fst_2053_, v___y_2046_, v___y_2047_, v___y_2048_, v___y_2049_, v___y_2050_, v___y_2051_, lean_box(0));
if (lean_ptr_tag(v___x_2081_) == 0)
{
lean_object* v_a_2082_; 
v_a_2082_ = lean_ctor_get(v___x_2081_, 0);
lean_inc(v_a_2082_);
lean_dec_ref_known(v___x_2081_, 1);
v___y_2069_ = v_ref_2080_;
v_a_2070_ = v_a_2082_;
goto v___jp_2068_;
}
else
{
lean_object* v___x_2083_; 
lean_dec_ref_known(v___x_2081_, 1);
v___x_2083_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1___closed__1);
v___y_2069_ = v_ref_2080_;
v_a_2070_ = v___x_2083_;
goto v___jp_2068_;
}
}
v___jp_2084_:
{
if (v_clsEnabled_2042_ == 0)
{
if (v___y_2085_ == 0)
{
lean_object* v___x_2086_; lean_object* v_traceState_2087_; lean_object* v_env_2088_; lean_object* v_nextMacroScope_2089_; lean_object* v_ngen_2090_; lean_object* v_auxDeclNGen_2091_; lean_object* v_cache_2092_; lean_object* v_recordedDeps_2093_; lean_object* v_messages_2094_; lean_object* v_infoState_2095_; lean_object* v_snapshotTasks_2096_; lean_object* v___x_2098_; uint8_t v_isShared_2099_; uint8_t v_isSharedCheck_2116_; 
lean_dec(v_snd_2065_);
lean_dec(v_fst_2064_);
lean_dec_ref(v_msg_2044_);
lean_dec_ref(v_tag_2040_);
lean_dec(v_cls_2038_);
v___x_2086_ = lean_st_ref_take(v___y_2051_);
v_traceState_2087_ = lean_ctor_get(v___x_2086_, 4);
v_env_2088_ = lean_ctor_get(v___x_2086_, 0);
v_nextMacroScope_2089_ = lean_ctor_get(v___x_2086_, 1);
v_ngen_2090_ = lean_ctor_get(v___x_2086_, 2);
v_auxDeclNGen_2091_ = lean_ctor_get(v___x_2086_, 3);
v_cache_2092_ = lean_ctor_get(v___x_2086_, 5);
v_recordedDeps_2093_ = lean_ctor_get(v___x_2086_, 6);
v_messages_2094_ = lean_ctor_get(v___x_2086_, 7);
v_infoState_2095_ = lean_ctor_get(v___x_2086_, 8);
v_snapshotTasks_2096_ = lean_ctor_get(v___x_2086_, 9);
v_isSharedCheck_2116_ = !lean_is_exclusive(v___x_2086_);
if (v_isSharedCheck_2116_ == 0)
{
v___x_2098_ = v___x_2086_;
v_isShared_2099_ = v_isSharedCheck_2116_;
goto v_resetjp_2097_;
}
else
{
lean_inc(v_snapshotTasks_2096_);
lean_inc(v_infoState_2095_);
lean_inc(v_messages_2094_);
lean_inc(v_recordedDeps_2093_);
lean_inc(v_cache_2092_);
lean_inc(v_traceState_2087_);
lean_inc(v_auxDeclNGen_2091_);
lean_inc(v_ngen_2090_);
lean_inc(v_nextMacroScope_2089_);
lean_inc(v_env_2088_);
lean_dec(v___x_2086_);
v___x_2098_ = lean_box(0);
v_isShared_2099_ = v_isSharedCheck_2116_;
goto v_resetjp_2097_;
}
v_resetjp_2097_:
{
uint64_t v_tid_2100_; lean_object* v_traces_2101_; lean_object* v___x_2103_; uint8_t v_isShared_2104_; uint8_t v_isSharedCheck_2115_; 
v_tid_2100_ = lean_ctor_get_uint64(v_traceState_2087_, sizeof(void*)*1);
v_traces_2101_ = lean_ctor_get(v_traceState_2087_, 0);
v_isSharedCheck_2115_ = !lean_is_exclusive(v_traceState_2087_);
if (v_isSharedCheck_2115_ == 0)
{
v___x_2103_ = v_traceState_2087_;
v_isShared_2104_ = v_isSharedCheck_2115_;
goto v_resetjp_2102_;
}
else
{
lean_inc(v_traces_2101_);
lean_dec(v_traceState_2087_);
v___x_2103_ = lean_box(0);
v_isShared_2104_ = v_isSharedCheck_2115_;
goto v_resetjp_2102_;
}
v_resetjp_2102_:
{
lean_object* v___x_2105_; lean_object* v___x_2107_; 
v___x_2105_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_2043_, v_traces_2101_);
lean_dec_ref(v_traces_2101_);
if (v_isShared_2104_ == 0)
{
lean_ctor_set(v___x_2103_, 0, v___x_2105_);
v___x_2107_ = v___x_2103_;
goto v_reusejp_2106_;
}
else
{
lean_object* v_reuseFailAlloc_2114_; 
v_reuseFailAlloc_2114_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2114_, 0, v___x_2105_);
lean_ctor_set_uint64(v_reuseFailAlloc_2114_, sizeof(void*)*1, v_tid_2100_);
v___x_2107_ = v_reuseFailAlloc_2114_;
goto v_reusejp_2106_;
}
v_reusejp_2106_:
{
lean_object* v___x_2109_; 
if (v_isShared_2099_ == 0)
{
lean_ctor_set(v___x_2098_, 4, v___x_2107_);
v___x_2109_ = v___x_2098_;
goto v_reusejp_2108_;
}
else
{
lean_object* v_reuseFailAlloc_2113_; 
v_reuseFailAlloc_2113_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2113_, 0, v_env_2088_);
lean_ctor_set(v_reuseFailAlloc_2113_, 1, v_nextMacroScope_2089_);
lean_ctor_set(v_reuseFailAlloc_2113_, 2, v_ngen_2090_);
lean_ctor_set(v_reuseFailAlloc_2113_, 3, v_auxDeclNGen_2091_);
lean_ctor_set(v_reuseFailAlloc_2113_, 4, v___x_2107_);
lean_ctor_set(v_reuseFailAlloc_2113_, 5, v_cache_2092_);
lean_ctor_set(v_reuseFailAlloc_2113_, 6, v_recordedDeps_2093_);
lean_ctor_set(v_reuseFailAlloc_2113_, 7, v_messages_2094_);
lean_ctor_set(v_reuseFailAlloc_2113_, 8, v_infoState_2095_);
lean_ctor_set(v_reuseFailAlloc_2113_, 9, v_snapshotTasks_2096_);
v___x_2109_ = v_reuseFailAlloc_2113_;
goto v_reusejp_2108_;
}
v_reusejp_2108_:
{
lean_object* v___x_2110_; lean_object* v___y_2111_; uint8_t v___y_2112_; 
v___x_2110_ = lean_st_ref_put(v___y_2051_, v___x_2109_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__2___redArg(v_fst_2053_);
v___y_2111_ = _res.v0;
v___y_2112_ = _res.v1;
}
lean_dec(v_fst_2053_);
struct lean_results_1 _res = {v___y_2111_, v___y_2112_};
return _res;
}
}
}
}
}
else
{
goto v___jp_2079_;
}
}
else
{
goto v___jp_2079_;
}
}
v___jp_2117_:
{
double v___x_2119_; double v___x_2120_; double v___x_2121_; uint8_t v___x_2122_; 
v___x_2119_ = lean_unbox_float(v_snd_2065_);
v___x_2120_ = lean_unbox_float(v_fst_2064_);
v___x_2121_ = lean_float_sub(v___x_2119_, v___x_2120_);
v___x_2122_ = lean_float_decLt(v___y_2118_, v___x_2121_);
v___y_2085_ = v___x_2122_;
goto v___jp_2084_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1___boxed(lean_object* v_cls_2133_, lean_object* v_collapsed_2134_, lean_object* v_tag_2135_, lean_object* v_opts_2136_, lean_object* v_clsEnabled_2137_, lean_object* v_oldTraces_2138_, lean_object* v_msg_2139_, lean_object* v_resStartStop_2140_, lean_object* v___y_2141_, lean_object* v___y_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_){
_start:
{
uint8_t v_collapsed_boxed_2148_; uint8_t v_clsEnabled_boxed_2149_; lean_object* v_res_2150_; 
v_collapsed_boxed_2148_ = lean_unbox(v_collapsed_2134_);
v_clsEnabled_boxed_2149_ = lean_unbox(v_clsEnabled_2137_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1(v_cls_2133_, v_collapsed_boxed_2148_, v_tag_2135_, v_opts_2136_, v_clsEnabled_boxed_2149_, v_oldTraces_2138_, v_msg_2139_, v_resStartStop_2140_, v___y_2141_, v___y_2142_, v___y_2143_, v___y_2144_, v___y_2145_, v___y_2146_);
v_res_2150_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2150_, 0, _res.v0);
}
lean_dec(v___y_2146_);
lean_dec_ref(v___y_2145_);
lean_dec(v___y_2144_);
lean_dec_ref(v___y_2143_);
lean_dec(v___y_2142_);
lean_dec_ref(v___y_2141_);
lean_dec_ref(v_opts_2136_);
return v_res_2150_;
}
}
static lean_object* _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___closed__0(void){
_start:
{
lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; 
v___x_2151_ = lean_box(0);
v___x_2152_ = lean_unsigned_to_nat(16u);
v___x_2153_ = lean_mk_array(v___x_2152_, v___x_2151_);
return v___x_2153_;
}
}
static lean_object* _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___closed__1(void){
_start:
{
lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; 
v___x_2154_ = lean_obj_once(&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___closed__0, &l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___closed__0_once, _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___closed__0);
v___x_2155_ = lean_unsigned_to_nat(0u);
v___x_2156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2156_, 0, v___x_2155_);
lean_ctor_set(v___x_2156_, 1, v___x_2154_);
return v___x_2156_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation(lean_object* v_className_2157_, lean_object* v_type_2158_, lean_object* v_extraDeps_2159_, lean_object* v_a_2160_, lean_object* v_a_2161_, lean_object* v_a_2162_, lean_object* v_a_2163_, lean_object* v_a_2164_, lean_object* v_a_2165_){
_start:
{
lean_object* v_toCold_2167_; lean_object* v_options_2168_; lean_object* v_inheritedTraceOptions_2169_; uint8_t v_hasTrace_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v___x_2173_; lean_object* v___x_2174_; 
v_toCold_2167_ = lean_ctor_get(v_a_2164_, 0);
v_options_2168_ = lean_ctor_get(v_toCold_2167_, 2);
v_inheritedTraceOptions_2169_ = lean_ctor_get(v_toCold_2167_, 11);
v_hasTrace_2170_ = lean_ctor_get_uint8(v_options_2168_, sizeof(void*)*1);
v___x_2171_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes___closed__2));
v___x_2172_ = lean_obj_once(&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___closed__1, &l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___closed__1_once, _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___closed__1);
v___x_2173_ = lean_box(0);
lean_inc_ref(v_type_2158_);
v___x_2174_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__8___redArg(v___x_2172_, v_type_2158_, v___x_2173_);
if (v_hasTrace_2170_ == 0)
{
return l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go(v_className_2157_, v_extraDeps_2159_, v___x_2171_, v___x_2174_, v_type_2158_, v_a_2160_, v_a_2161_, v_a_2162_, v_a_2163_, v_a_2164_, v_a_2165_);
}
else
{
lean_object* v___f_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; uint8_t v___x_2181_; lean_object* v___y_2183_; lean_object* v___y_2184_; lean_object* v_a_2185_; lean_object* v___y_2199_; lean_object* v___y_2200_; lean_object* v_a_2201_; 
lean_inc_ref(v_type_2158_);
lean_inc(v_className_2157_);
v___f_2177_ = lean_alloc_closure((void*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___lam__0___boxed), 10, 2);
lean_closure_set(v___f_2177_, 0, v_className_2157_);
lean_closure_set(v___f_2177_, 1, v_type_2158_);
v___x_2178_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__2));
v___x_2179_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build___closed__0));
v___x_2180_ = lean_obj_once(&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__3, &l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__3_once, _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__3);
v___x_2181_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2169_, v_options_2168_, v___x_2180_);
if (v___x_2181_ == 0)
{
lean_object* v___x_2226_; uint8_t v___x_2227_; 
v___x_2226_ = l_Lean_trace_profiler;
v___x_2227_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__21(v_options_2168_, v___x_2226_);
if (v___x_2227_ == 0)
{
lean_dec_ref(v___f_2177_);
return l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go(v_className_2157_, v_extraDeps_2159_, v___x_2171_, v___x_2174_, v_type_2158_, v_a_2160_, v_a_2161_, v_a_2162_, v_a_2163_, v_a_2164_, v_a_2165_);
}
else
{
goto v___jp_2211_;
}
}
else
{
goto v___jp_2211_;
}
v___jp_2182_:
{
lean_object* v___x_2186_; double v___x_2187_; double v___x_2188_; double v___x_2189_; double v___x_2190_; double v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___x_2194_; lean_object* v___x_2195_; 
v___x_2186_ = lean_io_mono_nanos_now();
v___x_2187_ = lean_float_of_nat(v___y_2184_);
lean_dec(v___y_2184_);
v___x_2188_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2189_ = lean_float_div(v___x_2187_, v___x_2188_);
v___x_2190_ = lean_float_of_nat(v___x_2186_);
lean_dec(v___x_2186_);
v___x_2191_ = lean_float_div(v___x_2190_, v___x_2188_);
v___x_2192_ = lean_box_float(v___x_2189_);
v___x_2193_ = lean_box_float(v___x_2191_);
v___x_2194_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2194_, 0, v___x_2192_);
lean_ctor_set(v___x_2194_, 1, v___x_2193_);
v___x_2195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2195_, 0, v_a_2185_);
lean_ctor_set(v___x_2195_, 1, v___x_2194_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1(v___x_2178_, v_hasTrace_2170_, v___x_2179_, v_options_2168_, v___x_2181_, v___y_2183_, v___f_2177_, v___x_2195_, v_a_2160_, v_a_2161_, v_a_2162_, v_a_2163_, v_a_2164_, v_a_2165_);
}
v___jp_2198_:
{
lean_object* v___x_2202_; double v___x_2203_; double v___x_2204_; lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; 
v___x_2202_ = lean_io_get_num_heartbeats();
v___x_2203_ = lean_float_of_nat(v___y_2199_);
lean_dec(v___y_2199_);
v___x_2204_ = lean_float_of_nat(v___x_2202_);
lean_dec(v___x_2202_);
v___x_2205_ = lean_box_float(v___x_2203_);
v___x_2206_ = lean_box_float(v___x_2204_);
v___x_2207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2207_, 0, v___x_2205_);
lean_ctor_set(v___x_2207_, 1, v___x_2206_);
v___x_2208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2208_, 0, v_a_2201_);
lean_ctor_set(v___x_2208_, 1, v___x_2207_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1(v___x_2178_, v_hasTrace_2170_, v___x_2179_, v_options_2168_, v___x_2181_, v___y_2200_, v___f_2177_, v___x_2208_, v_a_2160_, v_a_2161_, v_a_2162_, v_a_2163_, v_a_2164_, v_a_2165_);
}
v___jp_2211_:
{
lean_object* v___y_2212_; uint8_t v___y_2213_; lean_object* v___x_2214_; uint8_t v___x_2215_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__0___redArg(v_a_2165_);
v___y_2212_ = _res.v0;
v___y_2213_ = _res.v1;
}
v___x_2214_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2215_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_useDepTypes_spec__14_spec__18_spec__21(v_options_2168_, v___x_2214_);
if (v___x_2215_ == 0)
{
lean_object* v___x_2216_; lean_object* v___y_2217_; uint8_t v___y_2218_; 
v___x_2216_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go(v_className_2157_, v_extraDeps_2159_, v___x_2171_, v___x_2174_, v_type_2158_, v_a_2160_, v_a_2161_, v_a_2162_, v_a_2163_, v_a_2164_, v_a_2165_);
v___y_2217_ = _res.v0;
v___y_2218_ = _res.v1;
}
if (v___y_2218_ == 0)
{
lean_object* v___x_2219_; 
v___x_2219_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2219_, 0, v___y_2217_);
v___y_2183_ = v___y_2212_;
v___y_2184_ = v___x_2216_;
v_a_2185_ = v___x_2219_;
goto v___jp_2182_;
}
else
{
lean_object* v___x_2220_; 
v___x_2220_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2220_, 0, v___y_2217_);
v___y_2183_ = v___y_2212_;
v___y_2184_ = v___x_2216_;
v_a_2185_ = v___x_2220_;
goto v___jp_2182_;
}
}
else
{
lean_object* v___x_2221_; lean_object* v___y_2222_; uint8_t v___y_2223_; 
v___x_2221_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go(v_className_2157_, v_extraDeps_2159_, v___x_2171_, v___x_2174_, v_type_2158_, v_a_2160_, v_a_2161_, v_a_2162_, v_a_2163_, v_a_2164_, v_a_2165_);
v___y_2222_ = _res.v0;
v___y_2223_ = _res.v1;
}
if (v___y_2223_ == 0)
{
lean_object* v___x_2224_; 
v___x_2224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2224_, 0, v___y_2222_);
v___y_2199_ = v___x_2221_;
v___y_2200_ = v___y_2212_;
v_a_2201_ = v___x_2224_;
goto v___jp_2198_;
}
else
{
lean_object* v___x_2225_; 
v___x_2225_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2225_, 0, v___y_2222_);
v___y_2199_ = v___x_2221_;
v___y_2200_ = v___y_2212_;
v_a_2201_ = v___x_2225_;
goto v___jp_2198_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___boxed(lean_object* v_className_2230_, lean_object* v_type_2231_, lean_object* v_extraDeps_2232_, lean_object* v_a_2233_, lean_object* v_a_2234_, lean_object* v_a_2235_, lean_object* v_a_2236_, lean_object* v_a_2237_, lean_object* v_a_2238_, lean_object* v_a_2239_){
_start:
{
lean_object* v_res_2240_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation(v_className_2230_, v_type_2231_, v_extraDeps_2232_, v_a_2233_, v_a_2234_, v_a_2235_, v_a_2236_, v_a_2237_, v_a_2238_);
v_res_2240_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2240_, 0, _res.v0);
}
lean_dec(v_a_2238_);
lean_dec_ref(v_a_2237_);
lean_dec(v_a_2236_);
lean_dec_ref(v_a_2235_);
lean_dec(v_a_2234_);
lean_dec_ref(v_a_2233_);
return v_res_2240_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__2(lean_object* v_00_u03b1_2241_, lean_object* v_x_2242_, lean_object* v___y_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__2___redArg(v_x_2242_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__2___boxed(lean_object* v_00_u03b1_2252_, lean_object* v_x_2253_, lean_object* v___y_2254_, lean_object* v___y_2255_, lean_object* v___y_2256_, lean_object* v___y_2257_, lean_object* v___y_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_){
_start:
{
lean_object* v_res_2261_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__2(v_00_u03b1_2252_, v_x_2253_, v___y_2254_, v___y_2255_, v___y_2256_, v___y_2257_, v___y_2258_, v___y_2259_);
v_res_2261_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2261_, 0, _res.v0);
}
lean_dec(v___y_2259_);
lean_dec_ref(v___y_2258_);
lean_dec(v___y_2257_);
lean_dec_ref(v___y_2256_);
lean_dec(v___y_2255_);
lean_dec_ref(v___y_2254_);
lean_dec_ref(v_x_2253_);
return v_res_2261_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__1(lean_object* v_oldTraces_2262_, lean_object* v_data_2263_, lean_object* v_ref_2264_, lean_object* v_msg_2265_, lean_object* v___y_2266_, lean_object* v___y_2267_, lean_object* v___y_2268_, lean_object* v___y_2269_, lean_object* v___y_2270_, lean_object* v___y_2271_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__1___redArg(v_oldTraces_2262_, v_data_2263_, v_ref_2264_, v_msg_2265_, v___y_2268_, v___y_2269_, v___y_2270_, v___y_2271_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__1___boxed(lean_object* v_oldTraces_2275_, lean_object* v_data_2276_, lean_object* v_ref_2277_, lean_object* v_msg_2278_, lean_object* v___y_2279_, lean_object* v___y_2280_, lean_object* v___y_2281_, lean_object* v___y_2282_, lean_object* v___y_2283_, lean_object* v___y_2284_, lean_object* v___y_2285_){
_start:
{
lean_object* v_res_2286_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_spec__1_spec__1(v_oldTraces_2275_, v_data_2276_, v_ref_2277_, v_msg_2278_, v___y_2279_, v___y_2280_, v___y_2281_, v___y_2282_, v___y_2283_, v___y_2284_);
v_res_2286_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2286_, 0, _res.v0);
}
lean_dec(v___y_2284_);
lean_dec_ref(v___y_2283_);
lean_dec(v___y_2282_);
lean_dec_ref(v___y_2281_);
lean_dec(v___y_2280_);
lean_dec_ref(v___y_2279_);
return v_res_2286_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_2287_; 
v___x_2287_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_2287_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_2288_; lean_object* v___x_2289_; 
v___x_2288_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0_spec__1___redArg___closed__0);
v___x_2289_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2289_, 0, v___x_2288_);
return v___x_2289_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0_spec__1___redArg(){
_start:
{
lean_object* v___x_2291_; 
v___x_2291_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0_spec__1___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0_spec__1___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0_spec__1___redArg___closed__1);
return v___x_2291_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v___dummy_2292_){
_start:
{
lean_object* v_res_2293_; 
v_res_2293_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0_spec__1___redArg();
return v_res_2293_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_2294_; lean_object* v___x_2295_; 
v___x_2294_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0_spec__1___redArg___closed__0);
v___x_2295_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2295_, 0, v___x_2294_);
return v___x_2295_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__1___redArg(){
_start:
{
lean_object* v___x_2297_; 
v___x_2297_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__1___redArg___closed__0);
return v___x_2297_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__1___redArg___boxed(lean_object* v___dummy_2298_){
_start:
{
lean_object* v_res_2299_; 
v_res_2299_ = l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__1___redArg();
return v_res_2299_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_2300_; lean_object* v___x_2301_; 
v___x_2300_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0_spec__1___redArg___closed__0);
v___x_2301_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2301_, 0, v___x_2300_);
return v___x_2301_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_2302_; lean_object* v___x_2303_; 
v___x_2302_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__0, &l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__0);
v___x_2303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2303_, 0, v___x_2302_);
lean_ctor_set(v___x_2303_, 1, v___x_2302_);
return v___x_2303_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_2304_; 
v___x_2304_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0_spec__1___redArg();
return v___x_2304_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_2305_; lean_object* v___x_2306_; 
v___x_2305_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__0, &l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__0);
v___x_2306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2306_, 0, v___x_2305_);
lean_ctor_set(v___x_2306_, 1, v___x_2305_);
return v___x_2306_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_2307_; lean_object* v___x_2308_; lean_object* v___x_2309_; 
v___x_2307_ = lean_unsigned_to_nat(0u);
v___x_2308_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__0, &l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__0);
v___x_2309_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2309_, 0, v___x_2308_);
lean_ctor_set(v___x_2309_, 1, v___x_2308_);
lean_ctor_set(v___x_2309_, 2, v___x_2307_);
return v___x_2309_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__5(void){
_start:
{
lean_object* v___x_2310_; 
v___x_2310_ = l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__1___redArg();
return v___x_2310_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__6(void){
_start:
{
lean_object* v___x_2311_; lean_object* v___x_2312_; 
v___x_2311_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__5, &l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__5_once, _init_l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__5);
v___x_2312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2312_, 0, v___x_2311_);
lean_ctor_set(v___x_2312_, 1, v___x_2311_);
return v___x_2312_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__7(void){
_start:
{
lean_object* v___x_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; 
v___x_2313_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__5, &l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__5_once, _init_l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__5);
v___x_2314_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__6, &l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__6_once, _init_l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__6);
v___x_2315_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__4, &l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__4_once, _init_l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__4);
v___x_2316_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__3, &l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__3_once, _init_l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__3);
v___x_2317_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__0, &l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__0);
v___x_2318_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__2, &l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__2);
v___x_2319_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_2319_, 0, v___x_2318_);
lean_ctor_set(v___x_2319_, 1, v___x_2317_);
lean_ctor_set(v___x_2319_, 2, v___x_2316_);
lean_ctor_set(v___x_2319_, 3, v___x_2317_);
lean_ctor_set(v___x_2319_, 4, v___x_2317_);
lean_ctor_set(v___x_2319_, 5, v___x_2317_);
lean_ctor_set(v___x_2319_, 6, v___x_2315_);
lean_ctor_set(v___x_2319_, 7, v___x_2314_);
lean_ctor_set(v___x_2319_, 8, v___x_2313_);
return v___x_2319_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg(lean_object* v_env_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_){
_start:
{
lean_object* v___x_2324_; lean_object* v_nextMacroScope_2325_; lean_object* v_ngen_2326_; lean_object* v_auxDeclNGen_2327_; lean_object* v_traceState_2328_; lean_object* v_recordedDeps_2329_; lean_object* v_messages_2330_; lean_object* v_infoState_2331_; lean_object* v_snapshotTasks_2332_; lean_object* v___x_2334_; uint8_t v_isShared_2335_; uint8_t v_isSharedCheck_2358_; 
v___x_2324_ = lean_st_ref_take(v___y_2322_);
v_nextMacroScope_2325_ = lean_ctor_get(v___x_2324_, 1);
v_ngen_2326_ = lean_ctor_get(v___x_2324_, 2);
v_auxDeclNGen_2327_ = lean_ctor_get(v___x_2324_, 3);
v_traceState_2328_ = lean_ctor_get(v___x_2324_, 4);
v_recordedDeps_2329_ = lean_ctor_get(v___x_2324_, 6);
v_messages_2330_ = lean_ctor_get(v___x_2324_, 7);
v_infoState_2331_ = lean_ctor_get(v___x_2324_, 8);
v_snapshotTasks_2332_ = lean_ctor_get(v___x_2324_, 9);
v_isSharedCheck_2358_ = !lean_is_exclusive(v___x_2324_);
if (v_isSharedCheck_2358_ == 0)
{
lean_object* v_unused_2359_; lean_object* v_unused_2360_; 
v_unused_2359_ = lean_ctor_get(v___x_2324_, 5);
lean_dec(v_unused_2359_);
v_unused_2360_ = lean_ctor_get(v___x_2324_, 0);
lean_dec(v_unused_2360_);
v___x_2334_ = v___x_2324_;
v_isShared_2335_ = v_isSharedCheck_2358_;
goto v_resetjp_2333_;
}
else
{
lean_inc(v_snapshotTasks_2332_);
lean_inc(v_infoState_2331_);
lean_inc(v_messages_2330_);
lean_inc(v_recordedDeps_2329_);
lean_inc(v_traceState_2328_);
lean_inc(v_auxDeclNGen_2327_);
lean_inc(v_ngen_2326_);
lean_inc(v_nextMacroScope_2325_);
lean_dec(v___x_2324_);
v___x_2334_ = lean_box(0);
v_isShared_2335_ = v_isSharedCheck_2358_;
goto v_resetjp_2333_;
}
v_resetjp_2333_:
{
lean_object* v___x_2336_; lean_object* v___x_2338_; 
v___x_2336_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__1, &l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__1_once, _init_l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__1);
if (v_isShared_2335_ == 0)
{
lean_ctor_set(v___x_2334_, 5, v___x_2336_);
lean_ctor_set(v___x_2334_, 0, v_env_2320_);
v___x_2338_ = v___x_2334_;
goto v_reusejp_2337_;
}
else
{
lean_object* v_reuseFailAlloc_2357_; 
v_reuseFailAlloc_2357_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2357_, 0, v_env_2320_);
lean_ctor_set(v_reuseFailAlloc_2357_, 1, v_nextMacroScope_2325_);
lean_ctor_set(v_reuseFailAlloc_2357_, 2, v_ngen_2326_);
lean_ctor_set(v_reuseFailAlloc_2357_, 3, v_auxDeclNGen_2327_);
lean_ctor_set(v_reuseFailAlloc_2357_, 4, v_traceState_2328_);
lean_ctor_set(v_reuseFailAlloc_2357_, 5, v___x_2336_);
lean_ctor_set(v_reuseFailAlloc_2357_, 6, v_recordedDeps_2329_);
lean_ctor_set(v_reuseFailAlloc_2357_, 7, v_messages_2330_);
lean_ctor_set(v_reuseFailAlloc_2357_, 8, v_infoState_2331_);
lean_ctor_set(v_reuseFailAlloc_2357_, 9, v_snapshotTasks_2332_);
v___x_2338_ = v_reuseFailAlloc_2357_;
goto v_reusejp_2337_;
}
v_reusejp_2337_:
{
lean_object* v___x_2339_; lean_object* v___x_2340_; lean_object* v_mctx_2341_; lean_object* v_zetaDeltaFVarIds_2342_; lean_object* v_postponed_2343_; lean_object* v_diag_2344_; lean_object* v___x_2346_; uint8_t v_isShared_2347_; uint8_t v_isSharedCheck_2355_; 
v___x_2339_ = lean_st_ref_put(v___y_2322_, v___x_2338_);
v___x_2340_ = lean_st_ref_take(v___y_2321_);
v_mctx_2341_ = lean_ctor_get(v___x_2340_, 0);
v_zetaDeltaFVarIds_2342_ = lean_ctor_get(v___x_2340_, 2);
v_postponed_2343_ = lean_ctor_get(v___x_2340_, 3);
v_diag_2344_ = lean_ctor_get(v___x_2340_, 4);
v_isSharedCheck_2355_ = !lean_is_exclusive(v___x_2340_);
if (v_isSharedCheck_2355_ == 0)
{
lean_object* v_unused_2356_; 
v_unused_2356_ = lean_ctor_get(v___x_2340_, 1);
lean_dec(v_unused_2356_);
v___x_2346_ = v___x_2340_;
v_isShared_2347_ = v_isSharedCheck_2355_;
goto v_resetjp_2345_;
}
else
{
lean_inc(v_diag_2344_);
lean_inc(v_postponed_2343_);
lean_inc(v_zetaDeltaFVarIds_2342_);
lean_inc(v_mctx_2341_);
lean_dec(v___x_2340_);
v___x_2346_ = lean_box(0);
v_isShared_2347_ = v_isSharedCheck_2355_;
goto v_resetjp_2345_;
}
v_resetjp_2345_:
{
lean_object* v___x_2348_; lean_object* v___x_2349_; lean_object* v___x_2351_; 
v___x_2348_ = lean_box(0);
v___x_2349_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__7, &l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__7_once, _init_l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__7);
if (v_isShared_2347_ == 0)
{
lean_ctor_set(v___x_2346_, 1, v___x_2349_);
v___x_2351_ = v___x_2346_;
goto v_reusejp_2350_;
}
else
{
lean_object* v_reuseFailAlloc_2354_; 
v_reuseFailAlloc_2354_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2354_, 0, v_mctx_2341_);
lean_ctor_set(v_reuseFailAlloc_2354_, 1, v___x_2349_);
lean_ctor_set(v_reuseFailAlloc_2354_, 2, v_zetaDeltaFVarIds_2342_);
lean_ctor_set(v_reuseFailAlloc_2354_, 3, v_postponed_2343_);
lean_ctor_set(v_reuseFailAlloc_2354_, 4, v_diag_2344_);
v___x_2351_ = v_reuseFailAlloc_2354_;
goto v_reusejp_2350_;
}
v_reusejp_2350_:
{
lean_object* v___x_2352_; uint8_t v_tag_2353_; 
v___x_2352_ = lean_st_ref_put(v___y_2321_, v___x_2351_);
v_tag_2353_ = 0;
struct lean_results_1 _res = {v___x_2348_, v_tag_2353_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___boxed(lean_object* v_env_2361_, lean_object* v___y_2362_, lean_object* v___y_2363_, lean_object* v___y_2364_){
_start:
{
lean_object* v_res_2365_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg(v_env_2361_, v___y_2362_, v___y_2363_);
v_res_2365_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2365_, 0, _res.v0);
}
lean_dec(v___y_2363_);
lean_dec(v___y_2362_);
return v_res_2365_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2367_; lean_object* v___x_2368_; 
v___x_2367_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___lam__0___closed__0));
v___x_2368_ = l_Lean_stringToMessageData(v___x_2367_);
return v___x_2368_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___lam__0(lean_object* v_mkCmd_2369_, lean_object* v_a_2370_, lean_object* v___x_2371_, lean_object* v___y_2372_, lean_object* v___y_2373_, lean_object* v___y_2374_, lean_object* v___y_2375_, lean_object* v___y_2376_, lean_object* v___y_2377_){
_start:
{
lean_object* v___x_2379_; lean_object* v___y_2380_; uint8_t v___y_2381_; 
lean_inc(v___y_2375_);
lean_inc_ref(v___y_2374_);
lean_inc(v___y_2373_);
lean_inc_ref(v___y_2372_);
lean_inc_ref(v_a_2370_);
v___x_2379_ = lean_apply_5(v_mkCmd_2369_, v_a_2370_, v___y_2372_, v___y_2373_, v___y_2374_, v___y_2375_);
{
struct lean_results_1 _res = l_Lean_Core_withFreshMacroScope___redArg(v___x_2379_, v___y_2376_, v___y_2377_);
v___y_2380_ = _res.v0;
v___y_2381_ = _res.v1;
}
if (v___y_2381_ == 0)
{
lean_dec_ref(v___y_2372_);
lean_dec_ref(v___x_2371_);
lean_dec_ref(v_a_2370_);
struct lean_results_1 _res = {v___y_2380_, v___y_2381_};
return _res;
}
else
{
lean_object* v___y_2383_; lean_object* v___y_2384_; lean_object* v___y_2385_; lean_object* v___y_2386_; lean_object* v___y_2387_; lean_object* v___y_2388_; uint8_t v___x_2393_; 
v___x_2393_ = l_Lean_Exception_isInterrupt(v___y_2380_);
if (v___x_2393_ == 0)
{
uint8_t v___x_2394_; 
lean_inc(v___y_2380_);
v___x_2394_ = l_Lean_Exception_isRuntime(v___y_2380_);
if (v___x_2394_ == 0)
{
lean_object* v_toCold_2395_; lean_object* v_options_2396_; uint8_t v_hasTrace_2397_; 
v_toCold_2395_ = lean_ctor_get(v___y_2376_, 0);
v_options_2396_ = lean_ctor_get(v_toCold_2395_, 2);
v_hasTrace_2397_ = lean_ctor_get_uint8(v_options_2396_, sizeof(void*)*1);
if (v_hasTrace_2397_ == 0)
{
lean_dec_ref(v_a_2370_);
v___y_2383_ = v___y_2372_;
v___y_2384_ = v___y_2373_;
v___y_2385_ = v___y_2374_;
v___y_2386_ = v___y_2375_;
v___y_2387_ = v___y_2376_;
v___y_2388_ = v___y_2377_;
goto v___jp_2382_;
}
else
{
lean_object* v_inheritedTraceOptions_2398_; lean_object* v___x_2399_; lean_object* v___x_2400_; uint8_t v___x_2401_; 
v_inheritedTraceOptions_2398_ = lean_ctor_get(v_toCold_2395_, 11);
v___x_2399_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__2));
v___x_2400_ = lean_obj_once(&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__3, &l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__3_once, _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__3);
v___x_2401_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2398_, v_options_2396_, v___x_2400_);
if (v___x_2401_ == 0)
{
lean_dec_ref(v_a_2370_);
v___y_2383_ = v___y_2372_;
v___y_2384_ = v___y_2373_;
v___y_2385_ = v___y_2374_;
v___y_2386_ = v___y_2375_;
v___y_2387_ = v___y_2376_;
v___y_2388_ = v___y_2377_;
goto v___jp_2382_;
}
else
{
lean_object* v___x_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; lean_object* v___y_2409_; uint8_t v___y_2410_; 
v___x_2402_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___lam__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___lam__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___lam__0___closed__1);
v___x_2403_ = l_Lean_MessageData_ofExpr(v_a_2370_);
v___x_2404_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2404_, 0, v___x_2402_);
lean_ctor_set(v___x_2404_, 1, v___x_2403_);
v___x_2405_ = lean_obj_once(&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__3, &l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__3_once, _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go___closed__3);
v___x_2406_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2406_, 0, v___x_2404_);
lean_ctor_set(v___x_2406_, 1, v___x_2405_);
v___x_2407_ = l_Lean_Exception_toMessageData(v___y_2380_);
v___x_2408_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2408_, 0, v___x_2406_);
lean_ctor_set(v___x_2408_, 1, v___x_2407_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3___redArg(v___x_2399_, v___x_2408_, v___y_2374_, v___y_2375_, v___y_2376_, v___y_2377_);
v___y_2409_ = _res.v0;
v___y_2410_ = _res.v1;
}
if (v___y_2410_ == 0)
{
lean_dec(v___y_2409_);
v___y_2383_ = v___y_2372_;
v___y_2384_ = v___y_2373_;
v___y_2385_ = v___y_2374_;
v___y_2386_ = v___y_2375_;
v___y_2387_ = v___y_2376_;
v___y_2388_ = v___y_2377_;
goto v___jp_2382_;
}
else
{
uint8_t v_tag_2411_; 
lean_dec(v___y_2380_);
lean_dec_ref(v___y_2372_);
lean_dec_ref(v___x_2371_);
v_tag_2411_ = 1;
struct lean_results_1 _res = {v___y_2409_, v_tag_2411_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v___y_2372_);
lean_dec_ref(v___x_2371_);
lean_dec_ref(v_a_2370_);
struct lean_results_1 _res = {v___y_2380_, v___y_2381_};
return _res;
}
}
else
{
lean_dec_ref(v___y_2372_);
lean_dec_ref(v___x_2371_);
lean_dec_ref(v_a_2370_);
struct lean_results_1 _res = {v___y_2380_, v___y_2381_};
return _res;
}
v___jp_2382_:
{
lean_object* v___y_2389_; uint8_t v___y_2390_; 
lean_dec_ref(v___y_2383_);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg(v___x_2371_, v___y_2386_, v___y_2388_);
v___y_2389_ = _res.v0;
v___y_2390_ = _res.v1;
}
if (v___y_2390_ == 0)
{
uint8_t v_tag_2391_; 
lean_dec(v___y_2389_);
v_tag_2391_ = 1;
struct lean_results_1 _res = {v___y_2380_, v_tag_2391_};
return _res;
}
else
{
uint8_t v_tag_2392_; 
lean_dec(v___y_2380_);
v_tag_2392_ = 1;
struct lean_results_1 _res = {v___y_2389_, v_tag_2392_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___lam__0___boxed(lean_object* v_mkCmd_2412_, lean_object* v_a_2413_, lean_object* v___x_2414_, lean_object* v___y_2415_, lean_object* v___y_2416_, lean_object* v___y_2417_, lean_object* v___y_2418_, lean_object* v___y_2419_, lean_object* v___y_2420_, lean_object* v___y_2421_){
_start:
{
lean_object* v_res_2422_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___lam__0(v_mkCmd_2412_, v_a_2413_, v___x_2414_, v___y_2415_, v___y_2416_, v___y_2417_, v___y_2418_, v___y_2419_, v___y_2420_);
v_res_2422_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2422_, 0, _res.v0);
}
lean_dec(v___y_2420_);
lean_dec_ref(v___y_2419_);
lean_dec(v___y_2418_);
lean_dec_ref(v___y_2417_);
lean_dec(v___y_2416_);
return v_res_2422_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_2423_; lean_object* v___x_2424_; 
v___x_2423_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0_spec__1___redArg___closed__0);
v___x_2424_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2424_, 0, v___x_2423_);
return v___x_2424_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_2425_; lean_object* v___x_2426_; lean_object* v___x_2427_; 
v___x_2425_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__0);
v___x_2426_ = lean_unsigned_to_nat(0u);
v___x_2427_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_2427_, 0, v___x_2426_);
lean_ctor_set(v___x_2427_, 1, v___x_2426_);
lean_ctor_set(v___x_2427_, 2, v___x_2426_);
lean_ctor_set(v___x_2427_, 3, v___x_2426_);
lean_ctor_set(v___x_2427_, 4, v___x_2425_);
lean_ctor_set(v___x_2427_, 5, v___x_2425_);
lean_ctor_set(v___x_2427_, 6, v___x_2425_);
lean_ctor_set(v___x_2427_, 7, v___x_2425_);
lean_ctor_set(v___x_2427_, 8, v___x_2425_);
lean_ctor_set(v___x_2427_, 9, v___x_2425_);
lean_ctor_set(v___x_2427_, 10, v___x_2425_);
return v___x_2427_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__2(void){
_start:
{
lean_object* v___x_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; 
v___x_2428_ = lean_unsigned_to_nat(32u);
v___x_2429_ = lean_mk_empty_array_with_capacity(v___x_2428_);
v___x_2430_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2430_, 0, v___x_2429_);
return v___x_2430_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__3(void){
_start:
{
size_t v___x_2431_; lean_object* v___x_2432_; lean_object* v___x_2433_; lean_object* v___x_2434_; lean_object* v___x_2435_; lean_object* v___x_2436_; 
v___x_2431_ = ((size_t)5ULL);
v___x_2432_ = lean_unsigned_to_nat(0u);
v___x_2433_ = lean_unsigned_to_nat(32u);
v___x_2434_ = lean_mk_empty_array_with_capacity(v___x_2433_);
v___x_2435_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__2);
v___x_2436_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2436_, 0, v___x_2435_);
lean_ctor_set(v___x_2436_, 1, v___x_2434_);
lean_ctor_set(v___x_2436_, 2, v___x_2432_);
lean_ctor_set(v___x_2436_, 3, v___x_2432_);
lean_ctor_set_usize(v___x_2436_, 4, v___x_2431_);
return v___x_2436_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__4(void){
_start:
{
lean_object* v___x_2437_; lean_object* v___x_2438_; lean_object* v___x_2439_; lean_object* v___x_2440_; 
v___x_2437_ = lean_box(1);
v___x_2438_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__3);
v___x_2439_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__0);
v___x_2440_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2440_, 0, v___x_2439_);
lean_ctor_set(v___x_2440_, 1, v___x_2438_);
lean_ctor_set(v___x_2440_, 2, v___x_2437_);
return v___x_2440_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg(lean_object* v_msgData_2441_, lean_object* v___y_2442_){
_start:
{
lean_object* v___x_2444_; lean_object* v_env_2445_; uint8_t v___x_2446_; lean_object* v_env_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; lean_object* v_scopes_2450_; lean_object* v___x_2451_; lean_object* v_opts_2452_; lean_object* v___x_2453_; lean_object* v___x_2454_; lean_object* v___x_2455_; lean_object* v___x_2456_; uint8_t v_tag_2457_; 
v___x_2444_ = lean_st_ref_get(v___y_2442_);
v_env_2445_ = lean_ctor_get(v___x_2444_, 0);
lean_inc_ref(v_env_2445_);
lean_dec(v___x_2444_);
v___x_2446_ = 0;
v_env_2447_ = l_Lean_Environment_setRecordingDeps(v_env_2445_, v___x_2446_);
v___x_2448_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_2449_ = lean_st_ref_get(v___y_2442_);
v_scopes_2450_ = lean_ctor_get(v___x_2449_, 2);
lean_inc(v_scopes_2450_);
lean_dec(v___x_2449_);
v___x_2451_ = l_List_head_x21___redArg(v___x_2448_, v_scopes_2450_);
lean_dec(v_scopes_2450_);
v_opts_2452_ = lean_ctor_get(v___x_2451_, 1);
lean_inc_ref(v_opts_2452_);
lean_dec(v___x_2451_);
v___x_2453_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__1);
v___x_2454_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___closed__4);
v___x_2455_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2455_, 0, v_env_2447_);
lean_ctor_set(v___x_2455_, 1, v___x_2453_);
lean_ctor_set(v___x_2455_, 2, v___x_2454_);
lean_ctor_set(v___x_2455_, 3, v_opts_2452_);
v___x_2456_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2456_, 0, v___x_2455_);
lean_ctor_set(v___x_2456_, 1, v_msgData_2441_);
v_tag_2457_ = 0;
struct lean_results_1 _res = {v___x_2456_, v_tag_2457_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg___boxed(lean_object* v_msgData_2458_, lean_object* v___y_2459_, lean_object* v___y_2460_){
_start:
{
lean_object* v_res_2461_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg(v_msgData_2458_, v___y_2459_);
v_res_2461_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2461_, 0, _res.v0);
}
lean_dec(v___y_2459_);
return v_res_2461_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1(lean_object* v_cls_2462_, lean_object* v_msg_2463_, lean_object* v___y_2464_, lean_object* v___y_2465_){
_start:
{
lean_object* v___y_2467_; uint8_t v___y_2468_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_2464_);
v___y_2467_ = _res.v0;
v___y_2468_ = _res.v1;
}
if (v___y_2468_ == 0)
{
lean_object* v___y_2469_; uint8_t v___y_2470_; lean_object* v___x_2471_; lean_object* v_traceState_2472_; lean_object* v_env_2473_; lean_object* v_messages_2474_; lean_object* v_scopes_2475_; lean_object* v_usedQuotCtxts_2476_; lean_object* v_nextMacroScope_2477_; lean_object* v_maxRecDepth_2478_; lean_object* v_ngen_2479_; lean_object* v_auxDeclNGen_2480_; lean_object* v_infoState_2481_; lean_object* v_snapshotTasks_2482_; lean_object* v_prevLinterStates_2483_; lean_object* v_codeQualityEntryTasks_2484_; lean_object* v___x_2486_; uint8_t v_isShared_2487_; uint8_t v_isSharedCheck_2512_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg(v_msg_2463_, v___y_2465_);
v___y_2469_ = _res.v0;
v___y_2470_ = _res.v1;
}
v___x_2471_ = lean_st_ref_take(v___y_2465_);
v_traceState_2472_ = lean_ctor_get(v___x_2471_, 9);
v_env_2473_ = lean_ctor_get(v___x_2471_, 0);
v_messages_2474_ = lean_ctor_get(v___x_2471_, 1);
v_scopes_2475_ = lean_ctor_get(v___x_2471_, 2);
v_usedQuotCtxts_2476_ = lean_ctor_get(v___x_2471_, 3);
v_nextMacroScope_2477_ = lean_ctor_get(v___x_2471_, 4);
v_maxRecDepth_2478_ = lean_ctor_get(v___x_2471_, 5);
v_ngen_2479_ = lean_ctor_get(v___x_2471_, 6);
v_auxDeclNGen_2480_ = lean_ctor_get(v___x_2471_, 7);
v_infoState_2481_ = lean_ctor_get(v___x_2471_, 8);
v_snapshotTasks_2482_ = lean_ctor_get(v___x_2471_, 10);
v_prevLinterStates_2483_ = lean_ctor_get(v___x_2471_, 11);
v_codeQualityEntryTasks_2484_ = lean_ctor_get(v___x_2471_, 12);
v_isSharedCheck_2512_ = !lean_is_exclusive(v___x_2471_);
if (v_isSharedCheck_2512_ == 0)
{
v___x_2486_ = v___x_2471_;
v_isShared_2487_ = v_isSharedCheck_2512_;
goto v_resetjp_2485_;
}
else
{
lean_inc(v_codeQualityEntryTasks_2484_);
lean_inc(v_prevLinterStates_2483_);
lean_inc(v_snapshotTasks_2482_);
lean_inc(v_traceState_2472_);
lean_inc(v_infoState_2481_);
lean_inc(v_auxDeclNGen_2480_);
lean_inc(v_ngen_2479_);
lean_inc(v_maxRecDepth_2478_);
lean_inc(v_nextMacroScope_2477_);
lean_inc(v_usedQuotCtxts_2476_);
lean_inc(v_scopes_2475_);
lean_inc(v_messages_2474_);
lean_inc(v_env_2473_);
lean_dec(v___x_2471_);
v___x_2486_ = lean_box(0);
v_isShared_2487_ = v_isSharedCheck_2512_;
goto v_resetjp_2485_;
}
v_resetjp_2485_:
{
uint64_t v_tid_2488_; lean_object* v_traces_2489_; lean_object* v___x_2491_; uint8_t v_isShared_2492_; uint8_t v_isSharedCheck_2511_; 
v_tid_2488_ = lean_ctor_get_uint64(v_traceState_2472_, sizeof(void*)*1);
v_traces_2489_ = lean_ctor_get(v_traceState_2472_, 0);
v_isSharedCheck_2511_ = !lean_is_exclusive(v_traceState_2472_);
if (v_isSharedCheck_2511_ == 0)
{
v___x_2491_ = v_traceState_2472_;
v_isShared_2492_ = v_isSharedCheck_2511_;
goto v_resetjp_2490_;
}
else
{
lean_inc(v_traces_2489_);
lean_dec(v_traceState_2472_);
v___x_2491_ = lean_box(0);
v_isShared_2492_ = v_isSharedCheck_2511_;
goto v_resetjp_2490_;
}
v_resetjp_2490_:
{
lean_object* v___x_2493_; lean_object* v___x_2494_; double v___x_2495_; uint8_t v___x_2496_; lean_object* v___x_2497_; lean_object* v___x_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2504_; 
v___x_2493_ = lean_box(0);
v___x_2494_ = lean_box(0);
v___x_2495_ = lean_float_of_bits(0ULL);
v___x_2496_ = 0;
v___x_2497_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_makeStringMatcher_build___closed__0));
v___x_2498_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2498_, 0, v_cls_2462_);
lean_ctor_set(v___x_2498_, 1, v___x_2494_);
lean_ctor_set(v___x_2498_, 2, v___x_2497_);
lean_ctor_set_float(v___x_2498_, sizeof(void*)*3, v___x_2495_);
lean_ctor_set_float(v___x_2498_, sizeof(void*)*3 + 8, v___x_2495_);
lean_ctor_set_uint8(v___x_2498_, sizeof(void*)*3 + 16, v___x_2496_);
v___x_2499_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_go_spec__3___redArg___closed__0));
v___x_2500_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2500_, 0, v___x_2498_);
lean_ctor_set(v___x_2500_, 1, v___y_2469_);
lean_ctor_set(v___x_2500_, 2, v___x_2499_);
v___x_2501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2501_, 0, v___y_2467_);
lean_ctor_set(v___x_2501_, 1, v___x_2500_);
v___x_2502_ = l_Lean_PersistentArray_push___redArg(v_traces_2489_, v___x_2501_);
if (v_isShared_2492_ == 0)
{
lean_ctor_set(v___x_2491_, 0, v___x_2502_);
v___x_2504_ = v___x_2491_;
goto v_reusejp_2503_;
}
else
{
lean_object* v_reuseFailAlloc_2510_; 
v_reuseFailAlloc_2510_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2510_, 0, v___x_2502_);
lean_ctor_set_uint64(v_reuseFailAlloc_2510_, sizeof(void*)*1, v_tid_2488_);
v___x_2504_ = v_reuseFailAlloc_2510_;
goto v_reusejp_2503_;
}
v_reusejp_2503_:
{
lean_object* v___x_2506_; 
if (v_isShared_2487_ == 0)
{
lean_ctor_set(v___x_2486_, 9, v___x_2504_);
v___x_2506_ = v___x_2486_;
goto v_reusejp_2505_;
}
else
{
lean_object* v_reuseFailAlloc_2509_; 
v_reuseFailAlloc_2509_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_2509_, 0, v_env_2473_);
lean_ctor_set(v_reuseFailAlloc_2509_, 1, v_messages_2474_);
lean_ctor_set(v_reuseFailAlloc_2509_, 2, v_scopes_2475_);
lean_ctor_set(v_reuseFailAlloc_2509_, 3, v_usedQuotCtxts_2476_);
lean_ctor_set(v_reuseFailAlloc_2509_, 4, v_nextMacroScope_2477_);
lean_ctor_set(v_reuseFailAlloc_2509_, 5, v_maxRecDepth_2478_);
lean_ctor_set(v_reuseFailAlloc_2509_, 6, v_ngen_2479_);
lean_ctor_set(v_reuseFailAlloc_2509_, 7, v_auxDeclNGen_2480_);
lean_ctor_set(v_reuseFailAlloc_2509_, 8, v_infoState_2481_);
lean_ctor_set(v_reuseFailAlloc_2509_, 9, v___x_2504_);
lean_ctor_set(v_reuseFailAlloc_2509_, 10, v_snapshotTasks_2482_);
lean_ctor_set(v_reuseFailAlloc_2509_, 11, v_prevLinterStates_2483_);
lean_ctor_set(v_reuseFailAlloc_2509_, 12, v_codeQualityEntryTasks_2484_);
v___x_2506_ = v_reuseFailAlloc_2509_;
goto v_reusejp_2505_;
}
v_reusejp_2505_:
{
lean_object* v___x_2507_; uint8_t v_tag_2508_; 
v___x_2507_ = lean_st_ref_put(v___y_2465_, v___x_2506_);
v_tag_2508_ = 0;
struct lean_results_1 _res = {v___x_2493_, v_tag_2508_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_2513_; 
lean_dec_ref(v_msg_2463_);
lean_dec(v_cls_2462_);
v_tag_2513_ = 1;
struct lean_results_1 _res = {v___y_2467_, v_tag_2513_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1___boxed(lean_object* v_cls_2514_, lean_object* v_msg_2515_, lean_object* v___y_2516_, lean_object* v___y_2517_, lean_object* v___y_2518_){
_start:
{
lean_object* v_res_2519_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1(v_cls_2514_, v_msg_2515_, v___y_2516_, v___y_2517_);
v_res_2519_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2519_, 0, _res.v0);
}
lean_dec(v___y_2517_);
lean_dec_ref(v___y_2516_);
return v_res_2519_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__1(void){
_start:
{
lean_object* v___x_2521_; lean_object* v___x_2522_; 
v___x_2521_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__0));
v___x_2522_ = l_Lean_stringToMessageData(v___x_2521_);
return v___x_2522_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__3(void){
_start:
{
lean_object* v___x_2524_; lean_object* v___x_2525_; 
v___x_2524_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__2));
v___x_2525_ = l_Lean_stringToMessageData(v___x_2524_);
return v___x_2525_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__5(void){
_start:
{
lean_object* v___x_2527_; lean_object* v___x_2528_; 
v___x_2527_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__4));
v___x_2528_ = l_Lean_stringToMessageData(v___x_2527_);
return v___x_2528_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2(lean_object* v_mkCmd_2529_, lean_object* v___x_2530_, lean_object* v_className_2531_, lean_object* v_as_2532_, size_t v_sz_2533_, size_t v_i_2534_, lean_object* v_b_2535_, lean_object* v___y_2536_, lean_object* v___y_2537_){
_start:
{
lean_object* v_a_2540_; uint8_t v___x_2545_; 
v___x_2545_ = lean_usize_dec_lt(v_i_2534_, v_sz_2533_);
if (v___x_2545_ == 0)
{
uint8_t v_tag_2546_; 
lean_dec(v_className_2531_);
lean_dec_ref(v___x_2530_);
lean_dec_ref(v_mkCmd_2529_);
v_tag_2546_ = 0;
struct lean_results_1 _res = {v_b_2535_, v_tag_2546_};
return _res;
}
else
{
lean_object* v___x_2547_; lean_object* v_a_2548_; lean_object* v___f_2549_; lean_object* v___y_2550_; uint8_t v___y_2551_; 
v___x_2547_ = lean_box(0);
v_a_2548_ = lean_array_uget_borrowed(v_as_2532_, v_i_2534_);
lean_inc_ref(v___x_2530_);
lean_inc(v_a_2548_);
lean_inc_ref(v_mkCmd_2529_);
v___f_2549_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___lam__0___boxed), 10, 3);
lean_closure_set(v___f_2549_, 0, v_mkCmd_2529_);
lean_closure_set(v___f_2549_, 1, v_a_2548_);
lean_closure_set(v___f_2549_, 2, v___x_2530_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_liftTermElabM___redArg(v___f_2549_, v___y_2536_, v___y_2537_);
v___y_2550_ = _res.v0;
v___y_2551_ = _res.v1;
}
if (v___y_2551_ == 0)
{
lean_object* v_fileName_2552_; lean_object* v_fileMap_2553_; lean_object* v_currRecDepth_2554_; lean_object* v_cmdPos_2555_; lean_object* v_macroStack_2556_; lean_object* v_quotContext_x3f_2557_; lean_object* v_currMacroScope_2558_; lean_object* v_ref_2559_; lean_object* v_snap_x3f_2560_; lean_object* v_cancelTk_x3f_2561_; uint8_t v_suppressElabErrors_2562_; uint8_t v___x_2563_; lean_object* v___x_2564_; lean_object* v___y_2565_; uint8_t v___y_2566_; 
v_fileName_2552_ = lean_ctor_get(v___y_2536_, 0);
v_fileMap_2553_ = lean_ctor_get(v___y_2536_, 1);
v_currRecDepth_2554_ = lean_ctor_get(v___y_2536_, 2);
v_cmdPos_2555_ = lean_ctor_get(v___y_2536_, 3);
v_macroStack_2556_ = lean_ctor_get(v___y_2536_, 4);
v_quotContext_x3f_2557_ = lean_ctor_get(v___y_2536_, 5);
v_currMacroScope_2558_ = lean_ctor_get(v___y_2536_, 6);
v_ref_2559_ = lean_ctor_get(v___y_2536_, 7);
v_snap_x3f_2560_ = lean_ctor_get(v___y_2536_, 8);
v_cancelTk_x3f_2561_ = lean_ctor_get(v___y_2536_, 9);
v_suppressElabErrors_2562_ = lean_ctor_get_uint8(v___y_2536_, sizeof(void*)*10);
v___x_2563_ = 2;
lean_inc(v_cancelTk_x3f_2561_);
lean_inc(v_snap_x3f_2560_);
lean_inc(v_ref_2559_);
lean_inc(v_currMacroScope_2558_);
lean_inc(v_quotContext_x3f_2557_);
lean_inc(v_macroStack_2556_);
lean_inc(v_cmdPos_2555_);
lean_inc(v_currRecDepth_2554_);
lean_inc_ref(v_fileMap_2553_);
lean_inc_ref(v_fileName_2552_);
v___x_2564_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_2564_, 0, v_fileName_2552_);
lean_ctor_set(v___x_2564_, 1, v_fileMap_2553_);
lean_ctor_set(v___x_2564_, 2, v_currRecDepth_2554_);
lean_ctor_set(v___x_2564_, 3, v_cmdPos_2555_);
lean_ctor_set(v___x_2564_, 4, v_macroStack_2556_);
lean_ctor_set(v___x_2564_, 5, v_quotContext_x3f_2557_);
lean_ctor_set(v___x_2564_, 6, v_currMacroScope_2558_);
lean_ctor_set(v___x_2564_, 7, v_ref_2559_);
lean_ctor_set(v___x_2564_, 8, v_snap_x3f_2560_);
lean_ctor_set(v___x_2564_, 9, v_cancelTk_x3f_2561_);
lean_ctor_set_uint8(v___x_2564_, sizeof(void*)*10, v_suppressElabErrors_2562_);
lean_ctor_set_uint8(v___x_2564_, sizeof(void*)*10 + 1, v___x_2563_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_elabCommand(v___y_2550_, v___x_2564_, v___y_2537_);
v___y_2565_ = _res.v0;
v___y_2566_ = _res.v1;
}
lean_dec_ref_known(v___x_2564_, 10);
if (v___y_2566_ == 0)
{
lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; lean_object* v_scopes_2572_; lean_object* v___x_2573_; lean_object* v_opts_2574_; uint8_t v_hasTrace_2575_; 
lean_dec(v___y_2565_);
v___x_2567_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__2));
v___x_2568_ = l_Lean_inheritedTraceOptions;
v___x_2569_ = lean_st_ref_get(v___x_2568_);
v___x_2570_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_2571_ = lean_st_ref_get(v___y_2537_);
v_scopes_2572_ = lean_ctor_get(v___x_2571_, 2);
lean_inc(v_scopes_2572_);
lean_dec(v___x_2571_);
v___x_2573_ = l_List_head_x21___redArg(v___x_2570_, v_scopes_2572_);
lean_dec(v_scopes_2572_);
v_opts_2574_ = lean_ctor_get(v___x_2573_, 1);
lean_inc_ref(v_opts_2574_);
lean_dec(v___x_2573_);
v_hasTrace_2575_ = lean_ctor_get_uint8(v_opts_2574_, sizeof(void*)*1);
if (v_hasTrace_2575_ == 0)
{
lean_dec_ref(v_opts_2574_);
lean_dec(v___x_2569_);
v_a_2540_ = v___x_2547_;
goto v___jp_2539_;
}
else
{
lean_object* v___x_2576_; uint8_t v___x_2577_; 
v___x_2576_ = lean_obj_once(&l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__3, &l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__3_once, _init_l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__3);
v___x_2577_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___x_2569_, v_opts_2574_, v___x_2576_);
lean_dec_ref(v_opts_2574_);
lean_dec(v___x_2569_);
if (v___x_2577_ == 0)
{
v_a_2540_ = v___x_2547_;
goto v___jp_2539_;
}
else
{
lean_object* v___x_2578_; uint8_t v___x_2579_; lean_object* v___x_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; lean_object* v___x_2583_; lean_object* v___x_2584_; lean_object* v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2587_; lean_object* v___y_2588_; uint8_t v___y_2589_; 
v___x_2578_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__1);
v___x_2579_ = 0;
lean_inc(v_className_2531_);
v___x_2580_ = l_Lean_MessageData_ofConstName(v_className_2531_, v___x_2579_);
v___x_2581_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2581_, 0, v___x_2578_);
lean_ctor_set(v___x_2581_, 1, v___x_2580_);
v___x_2582_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__3);
v___x_2583_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2583_, 0, v___x_2581_);
lean_ctor_set(v___x_2583_, 1, v___x_2582_);
lean_inc(v_a_2548_);
v___x_2584_ = l_Lean_MessageData_ofExpr(v_a_2548_);
v___x_2585_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2585_, 0, v___x_2583_);
lean_ctor_set(v___x_2585_, 1, v___x_2584_);
v___x_2586_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___closed__5);
v___x_2587_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2587_, 0, v___x_2585_);
lean_ctor_set(v___x_2587_, 1, v___x_2586_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1(v___x_2567_, v___x_2587_, v___y_2536_, v___y_2537_);
v___y_2588_ = _res.v0;
v___y_2589_ = _res.v1;
}
if (v___y_2589_ == 0)
{
lean_dec(v___y_2588_);
v_a_2540_ = v___x_2547_;
goto v___jp_2539_;
}
else
{
lean_dec(v_className_2531_);
lean_dec_ref(v___x_2530_);
lean_dec_ref(v_mkCmd_2529_);
struct lean_results_1 _res = {v___y_2588_, v___y_2589_};
return _res;
}
}
}
}
else
{
lean_dec(v_className_2531_);
lean_dec_ref(v___x_2530_);
lean_dec_ref(v_mkCmd_2529_);
struct lean_results_1 _res = {v___y_2565_, v___y_2566_};
return _res;
}
}
else
{
uint8_t v_tag_2590_; 
lean_dec(v_className_2531_);
lean_dec_ref(v___x_2530_);
lean_dec_ref(v_mkCmd_2529_);
v_tag_2590_ = 1;
struct lean_results_1 _res = {v___y_2550_, v_tag_2590_};
return _res;
}
}
v___jp_2539_:
{
size_t v___x_2541_; size_t v___x_2542_; 
v___x_2541_ = ((size_t)1ULL);
v___x_2542_ = lean_usize_add(v_i_2534_, v___x_2541_);
v_i_2534_ = v___x_2542_;
v_b_2535_ = v_a_2540_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2___boxed(lean_object* v_mkCmd_2591_, lean_object* v___x_2592_, lean_object* v_className_2593_, lean_object* v_as_2594_, lean_object* v_sz_2595_, lean_object* v_i_2596_, lean_object* v_b_2597_, lean_object* v___y_2598_, lean_object* v___y_2599_, lean_object* v___y_2600_){
_start:
{
size_t v_sz_boxed_2601_; size_t v_i_boxed_2602_; lean_object* v_res_2603_; 
v_sz_boxed_2601_ = lean_unbox_usize(v_sz_2595_);
lean_dec(v_sz_2595_);
v_i_boxed_2602_ = lean_unbox_usize(v_i_2596_);
lean_dec(v_i_2596_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2(v_mkCmd_2591_, v___x_2592_, v_className_2593_, v_as_2594_, v_sz_boxed_2601_, v_i_boxed_2602_, v_b_2597_, v___y_2598_, v___y_2599_);
v_res_2603_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2603_, 0, _res.v0);
}
lean_dec(v___y_2599_);
lean_dec_ref(v___y_2598_);
lean_dec_ref(v_as_2594_);
return v_res_2603_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_withClassInstDeps(lean_object* v_className_2604_, lean_object* v_type_2605_, lean_object* v_extraDeps_2606_, lean_object* v_mkCmd_2607_, lean_object* v_a_2608_, lean_object* v_a_2609_){
_start:
{
lean_object* v___x_2611_; lean_object* v___y_2612_; uint8_t v___y_2613_; 
lean_inc(v_className_2604_);
v___x_2611_ = lean_alloc_closure((void*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation___boxed), 10, 3);
lean_closure_set(v___x_2611_, 0, v_className_2604_);
lean_closure_set(v___x_2611_, 1, v_type_2605_);
lean_closure_set(v___x_2611_, 2, v_extraDeps_2606_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_liftTermElabM___redArg(v___x_2611_, v_a_2608_, v_a_2609_);
v___y_2612_ = _res.v0;
v___y_2613_ = _res.v1;
}
if (v___y_2613_ == 0)
{
lean_object* v___x_2614_; lean_object* v_env_2615_; lean_object* v___x_2616_; size_t v_sz_2617_; size_t v___x_2618_; lean_object* v___y_2619_; uint8_t v___y_2620_; 
v___x_2614_ = lean_st_ref_get(v_a_2609_);
v_env_2615_ = lean_ctor_get(v___x_2614_, 0);
lean_inc_ref(v_env_2615_);
lean_dec(v___x_2614_);
v___x_2616_ = lean_box(0);
v_sz_2617_ = lean_array_size(v___y_2612_);
v___x_2618_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__2(v_mkCmd_2607_, v_env_2615_, v_className_2604_, v___y_2612_, v_sz_2617_, v___x_2618_, v___x_2616_, v_a_2608_, v_a_2609_);
v___y_2619_ = _res.v0;
v___y_2620_ = _res.v1;
}
lean_dec(v___y_2612_);
if (v___y_2620_ == 0)
{
uint8_t v_tag_2621_; 
lean_dec(v___y_2619_);
v_tag_2621_ = 0;
struct lean_results_1 _res = {v___x_2616_, v_tag_2621_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2619_, v___y_2620_};
return _res;
}
}
else
{
uint8_t v_tag_2622_; 
lean_dec_ref(v_mkCmd_2607_);
lean_dec(v_className_2604_);
v_tag_2622_ = 1;
struct lean_results_1 _res = {v___y_2612_, v_tag_2622_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_withClassInstDeps___boxed(lean_object* v_className_2623_, lean_object* v_type_2624_, lean_object* v_extraDeps_2625_, lean_object* v_mkCmd_2626_, lean_object* v_a_2627_, lean_object* v_a_2628_, lean_object* v_a_2629_){
_start:
{
lean_object* v_res_2630_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_withClassInstDeps(v_className_2623_, v_type_2624_, v_extraDeps_2625_, v_mkCmd_2626_, v_a_2627_, v_a_2628_);
v_res_2630_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2630_, 0, _res.v0);
}
lean_dec(v_a_2628_);
lean_dec_ref(v_a_2627_);
return v_res_2630_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__1(lean_object* v_00_u03b2_2631_){
_start:
{
lean_object* v___x_2632_; 
v___x_2632_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__5, &l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__5_once, _init_l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__5);
return v___x_2632_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0(lean_object* v_env_2633_, lean_object* v___y_2634_, lean_object* v___y_2635_, lean_object* v___y_2636_, lean_object* v___y_2637_, lean_object* v___y_2638_, lean_object* v___y_2639_){
_start:
{
return l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg(v_env_2633_, v___y_2637_, v___y_2639_);
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___boxed(lean_object* v_env_2643_, lean_object* v___y_2644_, lean_object* v___y_2645_, lean_object* v___y_2646_, lean_object* v___y_2647_, lean_object* v___y_2648_, lean_object* v___y_2649_, lean_object* v___y_2650_){
_start:
{
lean_object* v_res_2651_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0(v_env_2643_, v___y_2644_, v___y_2645_, v___y_2646_, v___y_2647_, v___y_2648_, v___y_2649_);
v_res_2651_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2651_, 0, _res.v0);
}
lean_dec(v___y_2649_);
lean_dec_ref(v___y_2648_);
lean_dec(v___y_2647_);
lean_dec_ref(v___y_2646_);
lean_dec(v___y_2645_);
lean_dec_ref(v___y_2644_);
return v_res_2651_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3(lean_object* v_msgData_2652_, lean_object* v___y_2653_, lean_object* v___y_2654_){
_start:
{
return l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___redArg(v_msgData_2652_, v___y_2654_);
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3___boxed(lean_object* v_msgData_2658_, lean_object* v___y_2659_, lean_object* v___y_2660_, lean_object* v___y_2661_){
_start:
{
lean_object* v_res_2662_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__1_spec__3(v_msgData_2658_, v___y_2659_, v___y_2660_);
v_res_2662_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2662_, 0, _res.v0);
}
lean_dec(v___y_2660_);
lean_dec_ref(v___y_2659_);
return v_res_2662_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_2663_){
_start:
{
lean_object* v___x_2664_; 
v___x_2664_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__2, &l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__2);
return v___x_2664_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0___redArg(){
_start:
{
lean_object* v___x_2666_; 
v___x_2666_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__2, &l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__2);
return v___x_2666_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0___redArg___boxed(lean_object* v___dummy_2667_){
_start:
{
lean_object* v_res_2668_; 
v_res_2668_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0___redArg();
return v_res_2668_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0_spec__0(lean_object* v_00_u03b2_2669_){
_start:
{
lean_object* v___x_2670_; 
v___x_2670_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__2, &l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_Elab_ConfigEval_withClassInstDeps_spec__0___redArg___closed__2);
return v___x_2670_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2736_; uint8_t v___x_2737_; lean_object* v___x_2738_; 
v___x_2736_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_planDerivation_tryInst___closed__2));
v___x_2737_ = 0;
v___x_2738_ = ((lean_object*)(l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn___closed__25_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_2736_, v___x_2737_, v___x_2738_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2____boxed(lean_object* v_a_2741_){
_start:
{
lean_object* v_res_2742_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2_();
v_res_2742_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2742_, 0, _res.v0);
}
return v_res_2742_;
}
}
lean_object* runtime_initialize_Lean_Elab_Command(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_ConfigEval_Util(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_ConfigEval_Util_0__Lean_Elab_ConfigEval_initFn_00___x40_Lean_Elab_ConfigEval_Util_1975219684____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_ConfigEval_Util(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Command(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_ConfigEval_Util(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_ConfigEval_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_ConfigEval_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_ConfigEval_Util(builtin);
}
#ifdef __cplusplus
}
#endif
