// Lean compiler output
// Module: Lean.Meta.SplitSparseCasesOn
// Imports: public import Lean.Meta.Basic import Lean.Meta.Tactic.Rewrite import Lean.Meta.Constructions.SparseCasesOn import Lean.Meta.Constructions.SparseCasesOnEq import Lean.Meta.HasNotBit import Lean.Meta.Tactic.Cases import Lean.Meta.Tactic.Replace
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
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_MVarId_cases(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Meta_unfoldDefinition___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_rewrite(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_replaceTargetEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getSparseCasesOnEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_matchEqHEqLHS_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 l_Lean_MVarId_modifyTargetEqLHS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t l_Lean_Expr_isFVar(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Environment_findAsync_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_AsyncConstantInfo_toConstantInfo(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_io_get_num_heartbeats();
double lean_float_of_nat(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
double lean_float_div(double, double);
lean_object* lean_io_mono_nanos_now();
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getSparseCasesOnInfo___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isConstructorApp_x27_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_mkRawNatLit(lean_object*);
struct lean_results_1 l_Lean_mkHasNotBitProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(2, 1, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq___closed__0 = (const lean_object*)&l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_reduceSparseCasesOn_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_reduceSparseCasesOn_spec__5___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_reduceSparseCasesOn___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "splitSparseCasesOn"};
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_reduceSparseCasesOn___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_reduceSparseCasesOn___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_reduceSparseCasesOn_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_reduceSparseCasesOn_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Meta_reduceSparseCasesOn_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Meta_reduceSparseCasesOn_spec__1___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__0;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__1 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__2 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__3 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__4 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__0 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__1;
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "` is not a constructor"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__2 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__2_value;
static lean_once_cell_t l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__3;
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Lean.MonadEnv"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__4 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__4_value;
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Lean.isCtor\?"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__5 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__5_value;
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__6 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__6_value;
static lean_once_cell_t l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_reduceSparseCasesOn_spec__2(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_reduceSparseCasesOn_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__0_value;
static const lean_string_object l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "Major premise is not a constructor application:"};
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__1 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__1_value;
static lean_once_cell_t l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_reduceSparseCasesOn___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = "Not enough arguments for sparse casesOn application"};
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__0_value;
static lean_once_cell_t l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_reduceSparseCasesOn___lam__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__11(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__11___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__12(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__12___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__9_spec__10(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__9_spec__10___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_reduceSparseCasesOn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_unfoldDefinition___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__0 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__0_value;
static const lean_closure_object l_Lean_Meta_reduceSparseCasesOn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_reduceSparseCasesOn___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__1 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__1_value;
static const lean_string_object l_Lean_Meta_reduceSparseCasesOn___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__2 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__2_value;
static const lean_string_object l_Lean_Meta_reduceSparseCasesOn___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Match"};
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__3 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__3_value;
static const lean_string_object l_Lean_Meta_reduceSparseCasesOn___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "matchEqs"};
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__4 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__4_value;
static const lean_ctor_object l_Lean_Meta_reduceSparseCasesOn___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__2_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l_Lean_Meta_reduceSparseCasesOn___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__3_value),LEAN_SCALAR_PTR_LITERAL(250, 1, 225, 180, 135, 246, 184, 244)}};
static const lean_ctor_object l_Lean_Meta_reduceSparseCasesOn___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__4_value),LEAN_SCALAR_PTR_LITERAL(142, 18, 82, 91, 15, 164, 75, 57)}};
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__5 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__5_value;
static const lean_string_object l_Lean_Meta_reduceSparseCasesOn___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__6 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__6_value;
static const lean_string_object l_Lean_Meta_reduceSparseCasesOn___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__7 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__7_value;
static const lean_ctor_object l_Lean_Meta_reduceSparseCasesOn___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__7_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__8 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__8_value;
static lean_once_cell_t l_Lean_Meta_reduceSparseCasesOn___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__9;
static const lean_string_object l_Lean_Meta_reduceSparseCasesOn___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Not a sparse casesOn application"};
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__10 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__10_value;
static lean_once_cell_t l_Lean_Meta_reduceSparseCasesOn___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__11;
static const lean_string_object l_Lean_Meta_reduceSparseCasesOn___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Not a const application"};
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__12 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__12_value;
static lean_once_cell_t l_Lean_Meta_reduceSparseCasesOn___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__13;
static const lean_string_object l_Lean_Meta_reduceSparseCasesOn___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Target not an equality"};
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__14 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__14_value;
static lean_once_cell_t l_Lean_Meta_reduceSparseCasesOn___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__15;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_reduceSparseCasesOn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_reduceSparseCasesOn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_splitSparseCasesOn___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_splitSparseCasesOn_spec__1(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 50, .m_data = "Unexpected number of fields for catch-all branch: "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5(lean_object*, lean_object*, uint8_t, uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_splitSparseCasesOn___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_splitSparseCasesOn___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_splitSparseCasesOn___lam__0___closed__0_value;
static const lean_string_object l_Lean_Meta_splitSparseCasesOn___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Major premise is not a free variable:"};
static const lean_object* l_Lean_Meta_splitSparseCasesOn___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_splitSparseCasesOn___lam__0___closed__1_value;
static lean_once_cell_t l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_splitSparseCasesOn___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4(lean_object*, lean_object*, uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_splitSparseCasesOn___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3(lean_object*, lean_object*, uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_splitSparseCasesOn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "splitSparseCasesOn failed"};
static const lean_object* l_Lean_Meta_splitSparseCasesOn___closed__0 = (const lean_object*)&l_Lean_Meta_splitSparseCasesOn___closed__0_value;
static lean_once_cell_t l_Lean_Meta_splitSparseCasesOn___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_splitSparseCasesOn___closed__1;
static const lean_string_object l_Lean_Meta_splitSparseCasesOn___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "splitSparseCasesOn running on\n"};
static const lean_object* l_Lean_Meta_splitSparseCasesOn___closed__2 = (const lean_object*)&l_Lean_Meta_splitSparseCasesOn___closed__2_value;
static lean_once_cell_t l_Lean_Meta_splitSparseCasesOn___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_splitSparseCasesOn___closed__3;
static const lean_closure_object l_Lean_Meta_splitSparseCasesOn___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_splitSparseCasesOn___lam__1___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__5_value)} };
static const lean_object* l_Lean_Meta_splitSparseCasesOn___closed__4 = (const lean_object*)&l_Lean_Meta_splitSparseCasesOn___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_splitSparseCasesOn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq(lean_object* v_goal_6_, lean_object* v_eq_7_, uint8_t v_symm_8_, lean_object* v_a_9_, lean_object* v_a_10_, lean_object* v_a_11_, lean_object* v_a_12_){
_start:
{
lean_object* v___y_14_; uint8_t v___y_15_; 
lean_inc(v_goal_6_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_goal_6_, v_a_9_, v_a_10_, v_a_11_, v_a_12_);
v___y_14_ = _res.v0;
v___y_15_ = _res.v1;
}
if (v___y_15_ == 0)
{
lean_object* v___x_16_; lean_object* v___y_17_; uint8_t v___y_18_; 
v___x_16_ = ((lean_object*)(l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq___closed__0));
lean_inc(v_goal_6_);
{
struct lean_results_1 _res = l_Lean_MVarId_rewrite(v_goal_6_, v___y_14_, v_eq_7_, v_symm_8_, v___x_16_, v_a_9_, v_a_10_, v_a_11_, v_a_12_);
v___y_17_ = _res.v0;
v___y_18_ = _res.v1;
}
if (v___y_18_ == 0)
{
lean_object* v_eNew_19_; lean_object* v_eqProof_20_; 
v_eNew_19_ = lean_ctor_get(v___y_17_, 0);
lean_inc_ref(v_eNew_19_);
v_eqProof_20_ = lean_ctor_get(v___y_17_, 1);
lean_inc_ref(v_eqProof_20_);
lean_dec(v___y_17_);
return l_Lean_MVarId_replaceTargetEq(v_goal_6_, v_eNew_19_, v_eqProof_20_, v_a_9_, v_a_10_, v_a_11_, v_a_12_);
}
else
{
uint8_t v_tag_23_; 
lean_dec(v_goal_6_);
v_tag_23_ = 1;
struct lean_results_1 _res = {v___y_17_, v_tag_23_};
return _res;
}
}
else
{
uint8_t v_tag_24_; 
lean_dec_ref(v_eq_7_);
lean_dec(v_goal_6_);
v_tag_24_ = 1;
struct lean_results_1 _res = {v___y_14_, v_tag_24_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq___boxed(lean_object* v_goal_25_, lean_object* v_eq_26_, lean_object* v_symm_27_, lean_object* v_a_28_, lean_object* v_a_29_, lean_object* v_a_30_, lean_object* v_a_31_, lean_object* v_a_32_){
_start:
{
uint8_t v_symm_boxed_33_; lean_object* v_res_34_; 
v_symm_boxed_33_ = lean_unbox(v_symm_27_);
{
struct lean_results_1 _res = l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq(v_goal_25_, v_eq_26_, v_symm_boxed_33_, v_a_28_, v_a_29_, v_a_30_, v_a_31_);
v_res_34_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_34_, 0, _res.v0);
}
lean_dec(v_a_31_);
lean_dec_ref(v_a_30_);
lean_dec(v_a_29_);
lean_dec_ref(v_a_28_);
return v_res_34_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; 
v___x_35_ = lean_unsigned_to_nat(32u);
v___x_36_ = lean_mk_empty_array_with_capacity(v___x_35_);
v___x_37_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_37_, 0, v___x_36_);
return v___x_37_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg___closed__1(void){
_start:
{
size_t v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; 
v___x_38_ = ((size_t)5ULL);
v___x_39_ = lean_unsigned_to_nat(0u);
v___x_40_ = lean_unsigned_to_nat(32u);
v___x_41_ = lean_mk_empty_array_with_capacity(v___x_40_);
v___x_42_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg___closed__0);
v___x_43_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_43_, 0, v___x_42_);
lean_ctor_set(v___x_43_, 1, v___x_41_);
lean_ctor_set(v___x_43_, 2, v___x_39_);
lean_ctor_set(v___x_43_, 3, v___x_39_);
lean_ctor_set_usize(v___x_43_, 4, v___x_38_);
return v___x_43_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg(lean_object* v___y_44_){
_start:
{
lean_object* v___x_46_; lean_object* v_traceState_47_; lean_object* v_traces_48_; lean_object* v___x_49_; lean_object* v_traceState_50_; lean_object* v_env_51_; lean_object* v_nextMacroScope_52_; lean_object* v_ngen_53_; lean_object* v_auxDeclNGen_54_; lean_object* v_cache_55_; lean_object* v_recordedDeps_56_; lean_object* v_messages_57_; lean_object* v_infoState_58_; lean_object* v_snapshotTasks_59_; lean_object* v___x_61_; uint8_t v_isShared_62_; uint8_t v_isSharedCheck_78_; 
v___x_46_ = lean_st_ref_get(v___y_44_);
v_traceState_47_ = lean_ctor_get(v___x_46_, 4);
lean_inc_ref(v_traceState_47_);
lean_dec(v___x_46_);
v_traces_48_ = lean_ctor_get(v_traceState_47_, 0);
lean_inc_ref(v_traces_48_);
lean_dec_ref(v_traceState_47_);
v___x_49_ = lean_st_ref_take(v___y_44_);
v_traceState_50_ = lean_ctor_get(v___x_49_, 4);
v_env_51_ = lean_ctor_get(v___x_49_, 0);
v_nextMacroScope_52_ = lean_ctor_get(v___x_49_, 1);
v_ngen_53_ = lean_ctor_get(v___x_49_, 2);
v_auxDeclNGen_54_ = lean_ctor_get(v___x_49_, 3);
v_cache_55_ = lean_ctor_get(v___x_49_, 5);
v_recordedDeps_56_ = lean_ctor_get(v___x_49_, 6);
v_messages_57_ = lean_ctor_get(v___x_49_, 7);
v_infoState_58_ = lean_ctor_get(v___x_49_, 8);
v_snapshotTasks_59_ = lean_ctor_get(v___x_49_, 9);
v_isSharedCheck_78_ = !lean_is_exclusive(v___x_49_);
if (v_isSharedCheck_78_ == 0)
{
v___x_61_ = v___x_49_;
v_isShared_62_ = v_isSharedCheck_78_;
goto v_resetjp_60_;
}
else
{
lean_inc(v_snapshotTasks_59_);
lean_inc(v_infoState_58_);
lean_inc(v_messages_57_);
lean_inc(v_recordedDeps_56_);
lean_inc(v_cache_55_);
lean_inc(v_traceState_50_);
lean_inc(v_auxDeclNGen_54_);
lean_inc(v_ngen_53_);
lean_inc(v_nextMacroScope_52_);
lean_inc(v_env_51_);
lean_dec(v___x_49_);
v___x_61_ = lean_box(0);
v_isShared_62_ = v_isSharedCheck_78_;
goto v_resetjp_60_;
}
v_resetjp_60_:
{
uint64_t v_tid_63_; lean_object* v___x_65_; uint8_t v_isShared_66_; uint8_t v_isSharedCheck_76_; 
v_tid_63_ = lean_ctor_get_uint64(v_traceState_50_, sizeof(void*)*1);
v_isSharedCheck_76_ = !lean_is_exclusive(v_traceState_50_);
if (v_isSharedCheck_76_ == 0)
{
lean_object* v_unused_77_; 
v_unused_77_ = lean_ctor_get(v_traceState_50_, 0);
lean_dec(v_unused_77_);
v___x_65_ = v_traceState_50_;
v_isShared_66_ = v_isSharedCheck_76_;
goto v_resetjp_64_;
}
else
{
lean_dec(v_traceState_50_);
v___x_65_ = lean_box(0);
v_isShared_66_ = v_isSharedCheck_76_;
goto v_resetjp_64_;
}
v_resetjp_64_:
{
lean_object* v___x_67_; lean_object* v___x_69_; 
v___x_67_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg___closed__1);
if (v_isShared_66_ == 0)
{
lean_ctor_set(v___x_65_, 0, v___x_67_);
v___x_69_ = v___x_65_;
goto v_reusejp_68_;
}
else
{
lean_object* v_reuseFailAlloc_75_; 
v_reuseFailAlloc_75_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_75_, 0, v___x_67_);
lean_ctor_set_uint64(v_reuseFailAlloc_75_, sizeof(void*)*1, v_tid_63_);
v___x_69_ = v_reuseFailAlloc_75_;
goto v_reusejp_68_;
}
v_reusejp_68_:
{
lean_object* v___x_71_; 
if (v_isShared_62_ == 0)
{
lean_ctor_set(v___x_61_, 4, v___x_69_);
v___x_71_ = v___x_61_;
goto v_reusejp_70_;
}
else
{
lean_object* v_reuseFailAlloc_74_; 
v_reuseFailAlloc_74_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_74_, 0, v_env_51_);
lean_ctor_set(v_reuseFailAlloc_74_, 1, v_nextMacroScope_52_);
lean_ctor_set(v_reuseFailAlloc_74_, 2, v_ngen_53_);
lean_ctor_set(v_reuseFailAlloc_74_, 3, v_auxDeclNGen_54_);
lean_ctor_set(v_reuseFailAlloc_74_, 4, v___x_69_);
lean_ctor_set(v_reuseFailAlloc_74_, 5, v_cache_55_);
lean_ctor_set(v_reuseFailAlloc_74_, 6, v_recordedDeps_56_);
lean_ctor_set(v_reuseFailAlloc_74_, 7, v_messages_57_);
lean_ctor_set(v_reuseFailAlloc_74_, 8, v_infoState_58_);
lean_ctor_set(v_reuseFailAlloc_74_, 9, v_snapshotTasks_59_);
v___x_71_ = v_reuseFailAlloc_74_;
goto v_reusejp_70_;
}
v_reusejp_70_:
{
lean_object* v___x_72_; uint8_t v_tag_73_; 
v___x_72_ = lean_st_ref_put(v___y_44_, v___x_71_);
v_tag_73_ = 0;
struct lean_results_1 _res = {v_traces_48_, v_tag_73_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg___boxed(lean_object* v___y_79_, lean_object* v___y_80_){
_start:
{
lean_object* v_res_81_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg(v___y_79_);
v_res_81_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_81_, 0, _res.v0);
}
lean_dec(v___y_79_);
return v_res_81_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4(lean_object* v___y_82_, lean_object* v___y_83_, lean_object* v___y_84_, lean_object* v___y_85_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg(v___y_85_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___boxed(lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_){
_start:
{
lean_object* v_res_94_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4(v___y_89_, v___y_90_, v___y_91_, v___y_92_);
v_res_94_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_94_, 0, _res.v0);
}
lean_dec(v___y_92_);
lean_dec_ref(v___y_91_);
lean_dec(v___y_90_);
lean_dec_ref(v___y_89_);
return v_res_94_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_reduceSparseCasesOn_spec__5(lean_object* v_opts_95_, lean_object* v_opt_96_){
_start:
{
lean_object* v_name_97_; lean_object* v_defValue_98_; lean_object* v_map_99_; lean_object* v___x_100_; 
v_name_97_ = lean_ctor_get(v_opt_96_, 0);
v_defValue_98_ = lean_ctor_get(v_opt_96_, 1);
v_map_99_ = lean_ctor_get(v_opts_95_, 0);
v___x_100_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_99_, v_name_97_);
if (!lean_is_scalar(v___x_100_))
{
lean_object* v_val_102_; 
v_val_102_ = lean_ctor_get(v___x_100_, 0);
lean_inc(v_val_102_);
lean_dec_ref_known(v___x_100_, 1);
if (lean_obj_tag(v_val_102_) == 1)
{
uint8_t v_v_103_; 
v_v_103_ = lean_ctor_get_uint8(v_val_102_, 0);
lean_dec_ref_known(v_val_102_, 0);
return v_v_103_;
}
else
{
uint8_t v___x_104_; 
lean_dec(v_val_102_);
v___x_104_ = lean_unbox(v_defValue_98_);
return v___x_104_;
}
}
else
{
uint8_t v___x_101_; 
v___x_101_ = lean_unbox(v_defValue_98_);
return v___x_101_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_reduceSparseCasesOn_spec__5___boxed(lean_object* v_opts_105_, lean_object* v_opt_106_){
_start:
{
uint8_t v_res_107_; lean_object* v_r_108_; 
v_res_107_ = l_Lean_Option_get___at___00Lean_Meta_reduceSparseCasesOn_spec__5(v_opts_105_, v_opt_106_);
lean_dec_ref(v_opt_106_);
lean_dec_ref(v_opts_105_);
v_r_108_ = lean_box(v_res_107_);
return v_r_108_;
}
}
static lean_object* _init_l_Lean_Meta_reduceSparseCasesOn___lam__0___closed__1(void){
_start:
{
lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_110_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___lam__0___closed__0));
v___x_111_ = l_Lean_stringToMessageData(v___x_110_);
return v___x_111_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_reduceSparseCasesOn___lam__0(lean_object* v_x_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_){
_start:
{
lean_object* v___x_118_; uint8_t v_tag_119_; 
v___x_118_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___lam__0___closed__1, &l_Lean_Meta_reduceSparseCasesOn___lam__0___closed__1_once, _init_l_Lean_Meta_reduceSparseCasesOn___lam__0___closed__1);
v_tag_119_ = 0;
struct lean_results_1 _res = {v___x_118_, v_tag_119_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__0___boxed(lean_object* v_x_120_, lean_object* v___y_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_){
_start:
{
lean_object* v_res_126_; 
{
struct lean_results_1 _res = l_Lean_Meta_reduceSparseCasesOn___lam__0(v_x_120_, v___y_121_, v___y_122_, v___y_123_, v___y_124_);
v_res_126_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_126_, 0, _res.v0);
}
lean_dec(v___y_124_);
lean_dec_ref(v___y_123_);
lean_dec(v___y_122_);
lean_dec_ref(v___y_121_);
lean_dec_ref(v_x_120_);
return v_res_126_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_reduceSparseCasesOn_spec__1_spec__2(lean_object* v_a_127_, lean_object* v_as_128_, size_t v_i_129_, size_t v_stop_130_){
_start:
{
uint8_t v___x_131_; 
v___x_131_ = lean_usize_dec_eq(v_i_129_, v_stop_130_);
if (v___x_131_ == 0)
{
lean_object* v___x_132_; uint8_t v___x_133_; 
v___x_132_ = lean_array_uget_borrowed(v_as_128_, v_i_129_);
v___x_133_ = lean_name_eq(v_a_127_, v___x_132_);
if (v___x_133_ == 0)
{
size_t v___x_134_; size_t v___x_135_; 
v___x_134_ = ((size_t)1ULL);
v___x_135_ = lean_usize_add(v_i_129_, v___x_134_);
v_i_129_ = v___x_135_;
goto _start;
}
else
{
return v___x_133_;
}
}
else
{
uint8_t v___x_137_; 
v___x_137_ = 0;
return v___x_137_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_reduceSparseCasesOn_spec__1_spec__2___boxed(lean_object* v_a_138_, lean_object* v_as_139_, lean_object* v_i_140_, lean_object* v_stop_141_){
_start:
{
size_t v_i_boxed_142_; size_t v_stop_boxed_143_; uint8_t v_res_144_; lean_object* v_r_145_; 
v_i_boxed_142_ = lean_unbox_usize(v_i_140_);
lean_dec(v_i_140_);
v_stop_boxed_143_ = lean_unbox_usize(v_stop_141_);
lean_dec(v_stop_141_);
v_res_144_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_reduceSparseCasesOn_spec__1_spec__2(v_a_138_, v_as_139_, v_i_boxed_142_, v_stop_boxed_143_);
lean_dec_ref(v_as_139_);
lean_dec(v_a_138_);
v_r_145_ = lean_box(v_res_144_);
return v_r_145_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Meta_reduceSparseCasesOn_spec__1(lean_object* v_as_146_, lean_object* v_a_147_){
_start:
{
lean_object* v___x_148_; lean_object* v___x_149_; uint8_t v___x_150_; 
v___x_148_ = lean_unsigned_to_nat(0u);
v___x_149_ = lean_array_get_size(v_as_146_);
v___x_150_ = lean_nat_dec_lt(v___x_148_, v___x_149_);
if (v___x_150_ == 0)
{
return v___x_150_;
}
else
{
size_t v___x_151_; size_t v___x_152_; uint8_t v___x_153_; 
v___x_151_ = ((size_t)0ULL);
v___x_152_ = lean_usize_of_nat(v___x_149_);
v___x_153_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_reduceSparseCasesOn_spec__1_spec__2(v_a_147_, v_as_146_, v___x_151_, v___x_152_);
return v___x_153_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Meta_reduceSparseCasesOn_spec__1___boxed(lean_object* v_as_154_, lean_object* v_a_155_){
_start:
{
uint8_t v_res_156_; lean_object* v_r_157_; 
v_res_156_ = l_Array_contains___at___00Lean_Meta_reduceSparseCasesOn_spec__1(v_as_154_, v_a_155_);
lean_dec(v_a_155_);
lean_dec_ref(v_as_154_);
v_r_157_ = lean_box(v_res_156_);
return v_r_157_;
}
}
static lean_object* _init_l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_158_; 
v___x_158_ = l_instMonadEIO___redArg();
return v___x_158_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0(lean_object* v_msg_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_){
_start:
{
lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v_toApplicative_171_; lean_object* v___x_173_; uint8_t v_isShared_174_; uint8_t v_isSharedCheck_232_; 
v___x_169_ = lean_obj_once(&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__0, &l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__0_once, _init_l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__0);
v___x_170_ = l_StateRefT_x27_instMonad___redArg(v___x_169_);
v_toApplicative_171_ = lean_ctor_get(v___x_170_, 0);
v_isSharedCheck_232_ = !lean_is_exclusive(v___x_170_);
if (v_isSharedCheck_232_ == 0)
{
lean_object* v_unused_233_; 
v_unused_233_ = lean_ctor_get(v___x_170_, 1);
lean_dec(v_unused_233_);
v___x_173_ = v___x_170_;
v_isShared_174_ = v_isSharedCheck_232_;
goto v_resetjp_172_;
}
else
{
lean_inc(v_toApplicative_171_);
lean_dec(v___x_170_);
v___x_173_ = lean_box(0);
v_isShared_174_ = v_isSharedCheck_232_;
goto v_resetjp_172_;
}
v_resetjp_172_:
{
lean_object* v_toFunctor_175_; lean_object* v_toSeq_176_; lean_object* v_toSeqLeft_177_; lean_object* v_toSeqRight_178_; lean_object* v___x_180_; uint8_t v_isShared_181_; uint8_t v_isSharedCheck_230_; 
v_toFunctor_175_ = lean_ctor_get(v_toApplicative_171_, 0);
v_toSeq_176_ = lean_ctor_get(v_toApplicative_171_, 2);
v_toSeqLeft_177_ = lean_ctor_get(v_toApplicative_171_, 3);
v_toSeqRight_178_ = lean_ctor_get(v_toApplicative_171_, 4);
v_isSharedCheck_230_ = !lean_is_exclusive(v_toApplicative_171_);
if (v_isSharedCheck_230_ == 0)
{
lean_object* v_unused_231_; 
v_unused_231_ = lean_ctor_get(v_toApplicative_171_, 1);
lean_dec(v_unused_231_);
v___x_180_ = v_toApplicative_171_;
v_isShared_181_ = v_isSharedCheck_230_;
goto v_resetjp_179_;
}
else
{
lean_inc(v_toSeqRight_178_);
lean_inc(v_toSeqLeft_177_);
lean_inc(v_toSeq_176_);
lean_inc(v_toFunctor_175_);
lean_dec(v_toApplicative_171_);
v___x_180_ = lean_box(0);
v_isShared_181_ = v_isSharedCheck_230_;
goto v_resetjp_179_;
}
v_resetjp_179_:
{
lean_object* v___f_182_; lean_object* v___f_183_; lean_object* v___f_184_; lean_object* v___f_185_; lean_object* v___x_186_; lean_object* v___f_187_; lean_object* v___f_188_; lean_object* v___f_189_; lean_object* v___x_191_; 
v___f_182_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__1));
v___f_183_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__2));
lean_inc_ref(v_toFunctor_175_);
v___f_184_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_184_, 0, v_toFunctor_175_);
v___f_185_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_185_, 0, v_toFunctor_175_);
v___x_186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_186_, 0, v___f_184_);
lean_ctor_set(v___x_186_, 1, v___f_185_);
v___f_187_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_187_, 0, v_toSeqRight_178_);
v___f_188_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_188_, 0, v_toSeqLeft_177_);
v___f_189_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_189_, 0, v_toSeq_176_);
if (v_isShared_181_ == 0)
{
lean_ctor_set(v___x_180_, 4, v___f_187_);
lean_ctor_set(v___x_180_, 3, v___f_188_);
lean_ctor_set(v___x_180_, 2, v___f_189_);
lean_ctor_set(v___x_180_, 1, v___f_182_);
lean_ctor_set(v___x_180_, 0, v___x_186_);
v___x_191_ = v___x_180_;
goto v_reusejp_190_;
}
else
{
lean_object* v_reuseFailAlloc_229_; 
v_reuseFailAlloc_229_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_229_, 0, v___x_186_);
lean_ctor_set(v_reuseFailAlloc_229_, 1, v___f_182_);
lean_ctor_set(v_reuseFailAlloc_229_, 2, v___f_189_);
lean_ctor_set(v_reuseFailAlloc_229_, 3, v___f_188_);
lean_ctor_set(v_reuseFailAlloc_229_, 4, v___f_187_);
v___x_191_ = v_reuseFailAlloc_229_;
goto v_reusejp_190_;
}
v_reusejp_190_:
{
lean_object* v___x_193_; 
if (v_isShared_174_ == 0)
{
lean_ctor_set(v___x_173_, 1, v___f_183_);
lean_ctor_set(v___x_173_, 0, v___x_191_);
v___x_193_ = v___x_173_;
goto v_reusejp_192_;
}
else
{
lean_object* v_reuseFailAlloc_228_; 
v_reuseFailAlloc_228_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_228_, 0, v___x_191_);
lean_ctor_set(v_reuseFailAlloc_228_, 1, v___f_183_);
v___x_193_ = v_reuseFailAlloc_228_;
goto v_reusejp_192_;
}
v_reusejp_192_:
{
lean_object* v___x_194_; lean_object* v_toApplicative_195_; lean_object* v___x_197_; uint8_t v_isShared_198_; uint8_t v_isSharedCheck_226_; 
v___x_194_ = l_StateRefT_x27_instMonad___redArg(v___x_193_);
v_toApplicative_195_ = lean_ctor_get(v___x_194_, 0);
v_isSharedCheck_226_ = !lean_is_exclusive(v___x_194_);
if (v_isSharedCheck_226_ == 0)
{
lean_object* v_unused_227_; 
v_unused_227_ = lean_ctor_get(v___x_194_, 1);
lean_dec(v_unused_227_);
v___x_197_ = v___x_194_;
v_isShared_198_ = v_isSharedCheck_226_;
goto v_resetjp_196_;
}
else
{
lean_inc(v_toApplicative_195_);
lean_dec(v___x_194_);
v___x_197_ = lean_box(0);
v_isShared_198_ = v_isSharedCheck_226_;
goto v_resetjp_196_;
}
v_resetjp_196_:
{
lean_object* v_toFunctor_199_; lean_object* v_toSeq_200_; lean_object* v_toSeqLeft_201_; lean_object* v_toSeqRight_202_; lean_object* v___x_204_; uint8_t v_isShared_205_; uint8_t v_isSharedCheck_224_; 
v_toFunctor_199_ = lean_ctor_get(v_toApplicative_195_, 0);
v_toSeq_200_ = lean_ctor_get(v_toApplicative_195_, 2);
v_toSeqLeft_201_ = lean_ctor_get(v_toApplicative_195_, 3);
v_toSeqRight_202_ = lean_ctor_get(v_toApplicative_195_, 4);
v_isSharedCheck_224_ = !lean_is_exclusive(v_toApplicative_195_);
if (v_isSharedCheck_224_ == 0)
{
lean_object* v_unused_225_; 
v_unused_225_ = lean_ctor_get(v_toApplicative_195_, 1);
lean_dec(v_unused_225_);
v___x_204_ = v_toApplicative_195_;
v_isShared_205_ = v_isSharedCheck_224_;
goto v_resetjp_203_;
}
else
{
lean_inc(v_toSeqRight_202_);
lean_inc(v_toSeqLeft_201_);
lean_inc(v_toSeq_200_);
lean_inc(v_toFunctor_199_);
lean_dec(v_toApplicative_195_);
v___x_204_ = lean_box(0);
v_isShared_205_ = v_isSharedCheck_224_;
goto v_resetjp_203_;
}
v_resetjp_203_:
{
lean_object* v___f_206_; lean_object* v___f_207_; lean_object* v___f_208_; lean_object* v___f_209_; lean_object* v___x_210_; lean_object* v___f_211_; lean_object* v___f_212_; lean_object* v___f_213_; lean_object* v___x_215_; 
v___f_206_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__3));
v___f_207_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__4));
lean_inc_ref(v_toFunctor_199_);
v___f_208_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_208_, 0, v_toFunctor_199_);
v___f_209_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_209_, 0, v_toFunctor_199_);
v___x_210_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_210_, 0, v___f_208_);
lean_ctor_set(v___x_210_, 1, v___f_209_);
v___f_211_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_211_, 0, v_toSeqRight_202_);
v___f_212_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_212_, 0, v_toSeqLeft_201_);
v___f_213_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_213_, 0, v_toSeq_200_);
if (v_isShared_205_ == 0)
{
lean_ctor_set(v___x_204_, 4, v___f_211_);
lean_ctor_set(v___x_204_, 3, v___f_212_);
lean_ctor_set(v___x_204_, 2, v___f_213_);
lean_ctor_set(v___x_204_, 1, v___f_206_);
lean_ctor_set(v___x_204_, 0, v___x_210_);
v___x_215_ = v___x_204_;
goto v_reusejp_214_;
}
else
{
lean_object* v_reuseFailAlloc_223_; 
v_reuseFailAlloc_223_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_223_, 0, v___x_210_);
lean_ctor_set(v_reuseFailAlloc_223_, 1, v___f_206_);
lean_ctor_set(v_reuseFailAlloc_223_, 2, v___f_213_);
lean_ctor_set(v_reuseFailAlloc_223_, 3, v___f_212_);
lean_ctor_set(v_reuseFailAlloc_223_, 4, v___f_211_);
v___x_215_ = v_reuseFailAlloc_223_;
goto v_reusejp_214_;
}
v_reusejp_214_:
{
lean_object* v___x_217_; 
if (v_isShared_198_ == 0)
{
lean_ctor_set(v___x_197_, 1, v___f_207_);
lean_ctor_set(v___x_197_, 0, v___x_215_);
v___x_217_ = v___x_197_;
goto v_reusejp_216_;
}
else
{
lean_object* v_reuseFailAlloc_222_; 
v_reuseFailAlloc_222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_222_, 0, v___x_215_);
lean_ctor_set(v_reuseFailAlloc_222_, 1, v___f_207_);
v___x_217_ = v_reuseFailAlloc_222_;
goto v_reusejp_216_;
}
v_reusejp_216_:
{
lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_9151__overap_220_; lean_object* v___x_221_; 
v___x_218_ = lean_box(0);
v___x_219_ = l_instInhabitedOfMonad___redArg(v___x_217_, v___x_218_);
v___x_9151__overap_220_ = lean_panic_fn_borrowed(v___x_219_, v_msg_163_);
lean_dec(v___x_219_);
lean_inc(v___y_167_);
lean_inc_ref(v___y_166_);
lean_inc(v___y_165_);
lean_inc_ref(v___y_164_);
v___x_221_ = lean_apply_5(v___x_9151__overap_220_, v___y_164_, v___y_165_, v___y_166_, v___y_167_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_221_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_221_);
lean_dec_ref(v___x_221_);
return _res;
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___boxed(lean_object* v_msg_234_, lean_object* v___y_235_, lean_object* v___y_236_, lean_object* v___y_237_, lean_object* v___y_238_, lean_object* v___y_239_){
_start:
{
lean_object* v_res_240_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0(v_msg_234_, v___y_235_, v___y_236_, v___y_237_, v___y_238_);
v_res_240_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_240_, 0, _res.v0);
}
lean_dec(v___y_238_);
lean_dec_ref(v___y_237_);
lean_dec(v___y_236_);
lean_dec_ref(v___y_235_);
return v_res_240_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3_spec__5(lean_object* v_msgData_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_){
_start:
{
lean_object* v___x_247_; lean_object* v_env_248_; uint8_t v___x_249_; lean_object* v_env_250_; lean_object* v___x_251_; lean_object* v_toCold_252_; lean_object* v_mctx_253_; lean_object* v_lctx_254_; lean_object* v_options_255_; lean_object* v___x_256_; lean_object* v___x_257_; uint8_t v_tag_258_; 
v___x_247_ = lean_st_ref_get(v___y_245_);
v_env_248_ = lean_ctor_get(v___x_247_, 0);
lean_inc_ref(v_env_248_);
lean_dec(v___x_247_);
v___x_249_ = 0;
v_env_250_ = l_Lean_Environment_setRecordingDeps(v_env_248_, v___x_249_);
v___x_251_ = lean_st_ref_get(v___y_243_);
v_toCold_252_ = lean_ctor_get(v___y_244_, 0);
v_mctx_253_ = lean_ctor_get(v___x_251_, 0);
lean_inc_ref(v_mctx_253_);
lean_dec(v___x_251_);
v_lctx_254_ = lean_ctor_get(v___y_242_, 2);
v_options_255_ = lean_ctor_get(v_toCold_252_, 2);
lean_inc_ref(v_options_255_);
lean_inc_ref(v_lctx_254_);
v___x_256_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_256_, 0, v_env_250_);
lean_ctor_set(v___x_256_, 1, v_mctx_253_);
lean_ctor_set(v___x_256_, 2, v_lctx_254_);
lean_ctor_set(v___x_256_, 3, v_options_255_);
v___x_257_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_257_, 0, v___x_256_);
lean_ctor_set(v___x_257_, 1, v_msgData_241_);
v_tag_258_ = 0;
struct lean_results_1 _res = {v___x_257_, v_tag_258_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3_spec__5___boxed(lean_object* v_msgData_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_){
_start:
{
lean_object* v_res_265_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3_spec__5(v_msgData_259_, v___y_260_, v___y_261_, v___y_262_, v___y_263_);
v_res_265_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_265_, 0, _res.v0);
}
lean_dec(v___y_263_);
lean_dec_ref(v___y_262_);
lean_dec(v___y_261_);
lean_dec_ref(v___y_260_);
return v_res_265_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(lean_object* v_msg_266_, lean_object* v___y_267_, lean_object* v___y_268_, lean_object* v___y_269_, lean_object* v___y_270_){
_start:
{
lean_object* v_ref_272_; lean_object* v___y_273_; uint8_t v___y_274_; lean_object* v___x_275_; uint8_t v_tag_276_; 
v_ref_272_ = lean_ctor_get(v___y_269_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3_spec__5(v_msg_266_, v___y_267_, v___y_268_, v___y_269_, v___y_270_);
v___y_273_ = _res.v0;
v___y_274_ = _res.v1;
}
lean_inc(v_ref_272_);
v___x_275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_275_, 0, v_ref_272_);
lean_ctor_set(v___x_275_, 1, v___y_273_);
v_tag_276_ = 1;
struct lean_results_1 _res = {v___x_275_, v_tag_276_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg___boxed(lean_object* v_msg_277_, lean_object* v___y_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_, lean_object* v___y_282_){
_start:
{
lean_object* v_res_283_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v_msg_277_, v___y_278_, v___y_279_, v___y_280_, v___y_281_);
v_res_283_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_283_, 0, _res.v0);
}
lean_dec(v___y_281_);
lean_dec_ref(v___y_280_);
lean_dec(v___y_279_);
lean_dec_ref(v___y_278_);
return v_res_283_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__1(void){
_start:
{
lean_object* v___x_285_; lean_object* v___x_286_; 
v___x_285_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__0));
v___x_286_ = l_Lean_stringToMessageData(v___x_285_);
return v___x_286_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__3(void){
_start:
{
lean_object* v___x_288_; lean_object* v___x_289_; 
v___x_288_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__2));
v___x_289_ = l_Lean_stringToMessageData(v___x_288_);
return v___x_289_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__7(void){
_start:
{
lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; 
v___x_293_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__6));
v___x_294_ = lean_unsigned_to_nat(11u);
v___x_295_ = lean_unsigned_to_nat(122u);
v___x_296_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__5));
v___x_297_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__4));
v___x_298_ = l_mkPanicMessageWithDecl(v___x_297_, v___x_296_, v___x_295_, v___x_294_, v___x_293_);
return v___x_298_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0(lean_object* v_constName_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_, lean_object* v___y_303_){
_start:
{
lean_object* v___x_314_; lean_object* v_env_315_; uint8_t v___x_316_; lean_object* v___x_317_; 
v___x_314_ = lean_st_ref_get(v___y_303_);
v_env_315_ = lean_ctor_get(v___x_314_, 0);
lean_inc_ref(v_env_315_);
lean_dec(v___x_314_);
v___x_316_ = 0;
v___x_317_ = l_Lean_Environment_findAsync_x3f(v_env_315_, v_constName_299_, v___x_316_);
lean_dec_ref(v_env_315_);
if (lean_obj_tag(v___x_317_) == 1)
{
lean_object* v_val_318_; uint8_t v_kind_319_; 
v_val_318_ = lean_ctor_get(v___x_317_, 0);
lean_inc(v_val_318_);
lean_dec_ref_known(v___x_317_, 1);
v_kind_319_ = lean_ctor_get_uint8(v_val_318_, sizeof(void*)*3);
if (v_kind_319_ == 6)
{
lean_object* v___x_320_; 
v___x_320_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_318_);
if (lean_ptr_tag(v___x_320_) == 6)
{
lean_object* v_val_321_; uint8_t v_tag_322_; 
lean_dec(v_constName_299_);
v_val_321_ = lean_ctor_get(v___x_320_, 0);
lean_inc_ref(v_val_321_);
lean_dec_ref_known(v___x_320_, 1);
v_tag_322_ = 0;
struct lean_results_1 _res = {v_val_321_, v_tag_322_};
return _res;
}
else
{
lean_object* v___x_323_; lean_object* v___y_324_; uint8_t v___y_325_; 
lean_dec_ref(v___x_320_);
v___x_323_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__7, &l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__7_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__7);
{
struct lean_results_1 _res = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0(v___x_323_, v___y_300_, v___y_301_, v___y_302_, v___y_303_);
v___y_324_ = _res.v0;
v___y_325_ = _res.v1;
}
if (v___y_325_ == 0)
{
if (!lean_is_scalar(v___y_324_))
{
lean_object* v_val_326_; uint8_t v_tag_327_; 
lean_dec(v_constName_299_);
v_val_326_ = lean_ctor_get(v___y_324_, 0);
lean_inc(v_val_326_);
lean_dec_ref_known(v___y_324_, 1);
v_tag_327_ = 0;
struct lean_results_1 _res = {v_val_326_, v_tag_327_};
return _res;
}
else
{
goto v___jp_305_;
}
}
else
{
uint8_t v_tag_328_; 
lean_dec(v_constName_299_);
v_tag_328_ = 1;
struct lean_results_1 _res = {v___y_324_, v_tag_328_};
return _res;
}
}
}
else
{
lean_dec(v_val_318_);
goto v___jp_305_;
}
}
else
{
lean_dec(v___x_317_);
goto v___jp_305_;
}
v___jp_305_:
{
lean_object* v___x_306_; uint8_t v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; 
v___x_306_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__1, &l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__1_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__1);
v___x_307_ = 0;
v___x_308_ = l_Lean_MessageData_ofConstName(v_constName_299_, v___x_307_);
v___x_309_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_309_, 0, v___x_306_);
lean_ctor_set(v___x_309_, 1, v___x_308_);
v___x_310_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__3, &l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__3_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__3);
v___x_311_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_311_, 0, v___x_309_);
lean_ctor_set(v___x_311_, 1, v___x_310_);
return l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_311_, v___y_300_, v___y_301_, v___y_302_, v___y_303_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___boxed(lean_object* v_constName_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_){
_start:
{
lean_object* v_res_335_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0(v_constName_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_);
v_res_335_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_335_, 0, _res.v0);
}
lean_dec(v___y_333_);
lean_dec_ref(v___y_332_);
lean_dec(v___y_331_);
lean_dec_ref(v___y_330_);
return v_res_335_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_reduceSparseCasesOn_spec__2(size_t v_sz_336_, size_t v_i_337_, lean_object* v_bs_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_){
_start:
{
uint8_t v___x_344_; 
v___x_344_ = lean_usize_dec_lt(v_i_337_, v_sz_336_);
if (v___x_344_ == 0)
{
uint8_t v_tag_345_; 
v_tag_345_ = 0;
struct lean_results_1 _res = {v_bs_338_, v_tag_345_};
return _res;
}
else
{
lean_object* v_v_346_; lean_object* v___x_347_; lean_object* v_bs_x27_348_; lean_object* v___y_349_; uint8_t v___y_350_; 
v_v_346_ = lean_array_uget(v_bs_338_, v_i_337_);
v___x_347_ = lean_unsigned_to_nat(0u);
v_bs_x27_348_ = lean_array_uset(v_bs_338_, v_i_337_, v___x_347_);
{
struct lean_results_1 _res = l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0(v_v_346_, v___y_339_, v___y_340_, v___y_341_, v___y_342_);
v___y_349_ = _res.v0;
v___y_350_ = _res.v1;
}
if (v___y_350_ == 0)
{
lean_object* v_cidx_351_; size_t v___x_352_; size_t v___x_353_; lean_object* v___x_354_; 
v_cidx_351_ = lean_ctor_get(v___y_349_, 2);
lean_inc(v_cidx_351_);
lean_dec(v___y_349_);
v___x_352_ = ((size_t)1ULL);
v___x_353_ = lean_usize_add(v_i_337_, v___x_352_);
v___x_354_ = lean_array_uset(v_bs_x27_348_, v_i_337_, v_cidx_351_);
v_i_337_ = v___x_353_;
v_bs_338_ = v___x_354_;
goto _start;
}
else
{
uint8_t v_tag_357_; 
lean_dec_ref(v_bs_x27_348_);
v_tag_357_ = 1;
struct lean_results_1 _res = {v___y_349_, v_tag_357_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_reduceSparseCasesOn_spec__2___boxed(lean_object* v_sz_358_, lean_object* v_i_359_, lean_object* v_bs_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_){
_start:
{
size_t v_sz_boxed_366_; size_t v_i_boxed_367_; lean_object* v_res_368_; 
v_sz_boxed_366_ = lean_unbox_usize(v_sz_358_);
lean_dec(v_sz_358_);
v_i_boxed_367_ = lean_unbox_usize(v_i_359_);
lean_dec(v_i_359_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_reduceSparseCasesOn_spec__2(v_sz_boxed_366_, v_i_boxed_367_, v_bs_360_, v___y_361_, v___y_362_, v___y_363_, v___y_364_);
v_res_368_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_368_, 0, _res.v0);
}
lean_dec(v___y_364_);
lean_dec_ref(v___y_363_);
lean_dec(v___y_362_);
lean_dec_ref(v___y_361_);
return v_res_368_;
}
}
static lean_object* _init_l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__2(void){
_start:
{
lean_object* v___x_372_; lean_object* v___x_373_; 
v___x_372_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__1));
v___x_373_ = l_Lean_stringToMessageData(v___x_372_);
return v___x_373_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_reduceSparseCasesOn___lam__1(lean_object* v___x_374_, lean_object* v_xs_375_, lean_object* v_majorPos_376_, lean_object* v_insterestingCtors_377_, lean_object* v_declName_378_, lean_object* v_snd_379_, lean_object* v_arity_380_, lean_object* v_mvarId_381_, lean_object* v___f_382_, lean_object* v_____r_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_){
_start:
{
lean_object* v___x_389_; lean_object* v___y_390_; uint8_t v___y_391_; 
v___x_389_ = lean_array_get_borrowed(v___x_374_, v_xs_375_, v_majorPos_376_);
lean_inc(v___x_389_);
{
struct lean_results_1 _res = l_Lean_Meta_isConstructorApp_x27_x3f(v___x_389_, v___y_384_, v___y_385_, v___y_386_, v___y_387_);
v___y_390_ = _res.v0;
v___y_391_ = _res.v1;
}
if (v___y_391_ == 0)
{
if (lean_obj_tag(v___y_390_) == 1)
{
lean_object* v_val_392_; lean_object* v_toConstantVal_393_; lean_object* v_cidx_394_; lean_object* v_name_395_; uint8_t v___x_396_; 
v_val_392_ = lean_ctor_get(v___y_390_, 0);
lean_inc(v_val_392_);
lean_dec_ref_known(v___y_390_, 1);
v_toConstantVal_393_ = lean_ctor_get(v_val_392_, 0);
lean_inc_ref(v_toConstantVal_393_);
v_cidx_394_ = lean_ctor_get(v_val_392_, 2);
lean_inc(v_cidx_394_);
lean_dec(v_val_392_);
v_name_395_ = lean_ctor_get(v_toConstantVal_393_, 0);
lean_inc(v_name_395_);
lean_dec_ref(v_toConstantVal_393_);
v___x_396_ = l_Array_contains___at___00Lean_Meta_reduceSparseCasesOn_spec__1(v_insterestingCtors_377_, v_name_395_);
lean_dec(v_name_395_);
if (v___x_396_ == 0)
{
lean_object* v___y_397_; uint8_t v___y_398_; 
lean_dec_ref(v___f_382_);
{
struct lean_results_1 _res = l_Lean_Meta_getSparseCasesOnEq(v_declName_378_, v___y_384_, v___y_385_, v___y_386_, v___y_387_);
v___y_397_ = _res.v0;
v___y_398_ = _res.v1;
}
if (v___y_398_ == 0)
{
lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___y_403_; uint8_t v___x_425_; 
v___x_399_ = l_Lean_Expr_getAppFn(v_snd_379_);
v___x_400_ = l_Lean_Expr_constLevels_x21(v___x_399_);
lean_dec_ref(v___x_399_);
v___x_401_ = l_Lean_mkConst(v___y_397_, v___x_400_);
v___x_425_ = l_Lean_Expr_isApp(v_snd_379_);
if (v___x_425_ == 0)
{
lean_object* v___x_426_; 
v___x_426_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__0));
v___y_403_ = v___x_426_;
goto v___jp_402_;
}
else
{
lean_object* v___x_427_; lean_object* v___x_428_; 
v___x_427_ = l_Lean_Expr_getAppNumArgs(v_snd_379_);
v___x_428_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_427_, v_snd_379_);
lean_dec(v___x_427_);
v___y_403_ = v___x_428_;
goto v___jp_402_;
}
v___jp_402_:
{
lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; size_t v_sz_408_; size_t v___x_409_; lean_object* v___y_410_; uint8_t v___y_411_; 
v___x_404_ = lean_unsigned_to_nat(0u);
v___x_405_ = l_Array_toSubarray___redArg(v___y_403_, v___x_404_, v_arity_380_);
v___x_406_ = l_Subarray_copy___redArg(v___x_405_);
v___x_407_ = l_Lean_mkAppN(v___x_401_, v___x_406_);
lean_dec_ref(v___x_406_);
v_sz_408_ = lean_array_size(v_insterestingCtors_377_);
v___x_409_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_reduceSparseCasesOn_spec__2(v_sz_408_, v___x_409_, v_insterestingCtors_377_, v___y_384_, v___y_385_, v___y_386_, v___y_387_);
v___y_410_ = _res.v0;
v___y_411_ = _res.v1;
}
if (v___y_411_ == 0)
{
lean_object* v___x_412_; lean_object* v___y_413_; uint8_t v___y_414_; 
v___x_412_ = l_Lean_mkRawNatLit(v_cidx_394_);
{
struct lean_results_1 _res = l_Lean_mkHasNotBitProof(v___x_412_, v___y_410_, v___y_384_, v___y_385_, v___y_386_, v___y_387_);
v___y_413_ = _res.v0;
v___y_414_ = _res.v1;
}
lean_dec(v___y_410_);
if (v___y_414_ == 0)
{
lean_object* v___x_415_; lean_object* v___y_416_; uint8_t v___y_417_; 
v___x_415_ = l_Lean_Expr_app___override(v___x_407_, v___y_413_);
{
struct lean_results_1 _res = l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq(v_mvarId_381_, v___x_415_, v___x_396_, v___y_384_, v___y_385_, v___y_386_, v___y_387_);
v___y_416_ = _res.v0;
v___y_417_ = _res.v1;
}
if (v___y_417_ == 0)
{
lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; uint8_t v_tag_421_; 
v___x_418_ = lean_unsigned_to_nat(1u);
v___x_419_ = lean_mk_empty_array_with_capacity(v___x_418_);
v___x_420_ = lean_array_push(v___x_419_, v___y_416_);
v_tag_421_ = 0;
struct lean_results_1 _res = {v___x_420_, v_tag_421_};
return _res;
}
else
{
uint8_t v_tag_422_; 
v_tag_422_ = 1;
struct lean_results_1 _res = {v___y_416_, v_tag_422_};
return _res;
}
}
else
{
uint8_t v_tag_423_; 
lean_dec_ref(v___x_407_);
lean_dec(v_mvarId_381_);
v_tag_423_ = 1;
struct lean_results_1 _res = {v___y_413_, v_tag_423_};
return _res;
}
}
else
{
uint8_t v_tag_424_; 
lean_dec_ref(v___x_407_);
lean_dec(v_cidx_394_);
lean_dec(v_mvarId_381_);
v_tag_424_ = 1;
struct lean_results_1 _res = {v___y_410_, v_tag_424_};
return _res;
}
}
}
else
{
uint8_t v_tag_429_; 
lean_dec(v_cidx_394_);
lean_dec(v_mvarId_381_);
lean_dec(v_arity_380_);
lean_dec_ref(v_insterestingCtors_377_);
v_tag_429_ = 1;
struct lean_results_1 _res = {v___y_397_, v_tag_429_};
return _res;
}
}
else
{
lean_object* v___y_430_; uint8_t v___y_431_; 
lean_dec(v_cidx_394_);
lean_dec(v_arity_380_);
lean_dec(v_declName_378_);
lean_dec_ref(v_insterestingCtors_377_);
{
struct lean_results_1 _res = l_Lean_MVarId_modifyTargetEqLHS(v_mvarId_381_, v___f_382_, v___y_384_, v___y_385_, v___y_386_, v___y_387_);
v___y_430_ = _res.v0;
v___y_431_ = _res.v1;
}
if (v___y_431_ == 0)
{
lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; uint8_t v_tag_435_; 
v___x_432_ = lean_unsigned_to_nat(1u);
v___x_433_ = lean_mk_empty_array_with_capacity(v___x_432_);
v___x_434_ = lean_array_push(v___x_433_, v___y_430_);
v_tag_435_ = 0;
struct lean_results_1 _res = {v___x_434_, v_tag_435_};
return _res;
}
else
{
uint8_t v_tag_436_; 
v_tag_436_ = 1;
struct lean_results_1 _res = {v___y_430_, v_tag_436_};
return _res;
}
}
}
else
{
lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; 
lean_dec(v___y_390_);
lean_dec_ref(v___f_382_);
lean_dec(v_mvarId_381_);
lean_dec(v_arity_380_);
lean_dec(v_declName_378_);
lean_dec_ref(v_insterestingCtors_377_);
v___x_437_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__2, &l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__2_once, _init_l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__2);
lean_inc(v___x_389_);
v___x_438_ = l_Lean_indentExpr(v___x_389_);
v___x_439_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_439_, 0, v___x_437_);
lean_ctor_set(v___x_439_, 1, v___x_438_);
return l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_439_, v___y_384_, v___y_385_, v___y_386_, v___y_387_);
}
}
else
{
uint8_t v_tag_442_; 
lean_dec_ref(v___f_382_);
lean_dec(v_mvarId_381_);
lean_dec(v_arity_380_);
lean_dec(v_declName_378_);
lean_dec_ref(v_insterestingCtors_377_);
v_tag_442_ = 1;
struct lean_results_1 _res = {v___y_390_, v_tag_442_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__1___boxed(lean_object* v___x_443_, lean_object* v_xs_444_, lean_object* v_majorPos_445_, lean_object* v_insterestingCtors_446_, lean_object* v_declName_447_, lean_object* v_snd_448_, lean_object* v_arity_449_, lean_object* v_mvarId_450_, lean_object* v___f_451_, lean_object* v_____r_452_, lean_object* v___y_453_, lean_object* v___y_454_, lean_object* v___y_455_, lean_object* v___y_456_, lean_object* v___y_457_){
_start:
{
lean_object* v_res_458_; 
{
struct lean_results_1 _res = l_Lean_Meta_reduceSparseCasesOn___lam__1(v___x_443_, v_xs_444_, v_majorPos_445_, v_insterestingCtors_446_, v_declName_447_, v_snd_448_, v_arity_449_, v_mvarId_450_, v___f_451_, v_____r_452_, v___y_453_, v___y_454_, v___y_455_, v___y_456_);
v_res_458_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_458_, 0, _res.v0);
}
lean_dec(v___y_456_);
lean_dec_ref(v___y_455_);
lean_dec(v___y_454_);
lean_dec_ref(v___y_453_);
lean_dec_ref(v_snd_448_);
lean_dec(v_majorPos_445_);
lean_dec_ref(v_xs_444_);
lean_dec_ref(v___x_443_);
return v_res_458_;
}
}
static lean_object* _init_l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1(void){
_start:
{
lean_object* v___x_460_; lean_object* v___x_461_; 
v___x_460_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__0));
v___x_461_ = l_Lean_stringToMessageData(v___x_460_);
return v___x_461_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_reduceSparseCasesOn___lam__2(uint8_t v___x_462_, lean_object* v___f_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_){
_start:
{
if (v___x_462_ == 0)
{
lean_object* v___x_469_; lean_object* v___x_470_; 
v___x_469_ = lean_box(0);
lean_inc(v___y_467_);
lean_inc_ref(v___y_466_);
lean_inc(v___y_465_);
lean_inc_ref(v___y_464_);
v___x_470_ = lean_apply_6(v___f_463_, v___x_469_, v___y_464_, v___y_465_, v___y_466_, v___y_467_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_470_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_470_);
lean_dec_ref(v___x_470_);
return _res;
}
else
{
lean_object* v___x_471_; lean_object* v___y_472_; uint8_t v___y_473_; uint8_t v_tag_474_; 
lean_dec_ref(v___f_463_);
v___x_471_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1, &l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1_once, _init_l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_471_, v___y_464_, v___y_465_, v___y_466_, v___y_467_);
v___y_472_ = _res.v0;
v___y_473_ = _res.v1;
}
v_tag_474_ = 1;
struct lean_results_1 _res = {v___y_472_, v_tag_474_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__2___boxed(lean_object* v___x_475_, lean_object* v___f_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_){
_start:
{
uint8_t v___x_12061__boxed_482_; lean_object* v_res_483_; 
v___x_12061__boxed_482_ = lean_unbox(v___x_475_);
{
struct lean_results_1 _res = l_Lean_Meta_reduceSparseCasesOn___lam__2(v___x_12061__boxed_482_, v___f_476_, v___y_477_, v___y_478_, v___y_479_, v___y_480_);
v_res_483_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_483_, 0, _res.v0);
}
lean_dec(v___y_480_);
lean_dec_ref(v___y_479_);
lean_dec(v___y_478_);
lean_dec_ref(v___y_477_);
return v_res_483_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__11(lean_object* v_e_484_){
_start:
{
if (lean_ptr_tag(v_e_484_) == 0)
{
uint8_t v___x_485_; 
v___x_485_ = 2;
return v___x_485_;
}
else
{
uint8_t v___x_486_; 
v___x_486_ = 0;
return v___x_486_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__11___boxed(lean_object* v_e_487_){
_start:
{
uint8_t v_res_488_; lean_object* v_r_489_; 
v_res_488_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__11(v_e_487_);
lean_dec_ref(v_e_487_);
v_r_489_ = lean_box(v_res_488_);
return v_r_489_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__12(lean_object* v_opts_490_, lean_object* v_opt_491_){
_start:
{
lean_object* v_name_492_; lean_object* v_defValue_493_; lean_object* v_map_494_; lean_object* v___x_495_; 
v_name_492_ = lean_ctor_get(v_opt_491_, 0);
v_defValue_493_ = lean_ctor_get(v_opt_491_, 1);
v_map_494_ = lean_ctor_get(v_opts_490_, 0);
v___x_495_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_494_, v_name_492_);
if (!lean_is_scalar(v___x_495_))
{
lean_object* v_val_496_; 
v_val_496_ = lean_ctor_get(v___x_495_, 0);
lean_inc(v_val_496_);
lean_dec_ref_known(v___x_495_, 1);
if (lean_obj_tag(v_val_496_) == 3)
{
lean_object* v_v_497_; 
v_v_497_ = lean_ctor_get(v_val_496_, 0);
lean_inc(v_v_497_);
lean_dec_ref_known(v_val_496_, 1);
return v_v_497_;
}
else
{
lean_dec(v_val_496_);
lean_inc(v_defValue_493_);
return v_defValue_493_;
}
}
else
{
lean_inc(v_defValue_493_);
return v_defValue_493_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__12___boxed(lean_object* v_opts_498_, lean_object* v_opt_499_){
_start:
{
lean_object* v_res_500_; 
v_res_500_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__12(v_opts_498_, v_opt_499_);
lean_dec_ref(v_opt_499_);
lean_dec_ref(v_opts_498_);
return v_res_500_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10___redArg(lean_object* v_x_501_){
_start:
{
if (lean_ptr_tag(v_x_501_) == 0)
{
lean_object* v_a_503_; uint8_t v_tag_504_; 
v_a_503_ = lean_ctor_get(v_x_501_, 0);
v_tag_504_ = 1;
lean_inc(v_a_503_);
struct lean_results_1 _res = {v_a_503_, v_tag_504_};
return _res;
}
else
{
lean_object* v_a_505_; uint8_t v_tag_506_; 
v_a_505_ = lean_ctor_get(v_x_501_, 0);
v_tag_506_ = 0;
lean_inc(v_a_505_);
struct lean_results_1 _res = {v_a_505_, v_tag_506_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10___redArg___boxed(lean_object* v_x_507_, lean_object* v___y_508_){
_start:
{
lean_object* v_res_509_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10___redArg(v_x_507_);
v_res_509_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_509_, 0, _res.v0);
}
lean_dec_ref(v_x_507_);
return v_res_509_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__9_spec__10(size_t v_sz_510_, size_t v_i_511_, lean_object* v_bs_512_){
_start:
{
uint8_t v___x_513_; 
v___x_513_ = lean_usize_dec_lt(v_i_511_, v_sz_510_);
if (v___x_513_ == 0)
{
return v_bs_512_;
}
else
{
lean_object* v_v_514_; lean_object* v_msg_515_; lean_object* v___x_516_; lean_object* v_bs_x27_517_; size_t v___x_518_; size_t v___x_519_; lean_object* v___x_520_; 
v_v_514_ = lean_array_uget_borrowed(v_bs_512_, v_i_511_);
v_msg_515_ = lean_ctor_get(v_v_514_, 1);
lean_inc_ref(v_msg_515_);
v___x_516_ = lean_unsigned_to_nat(0u);
v_bs_x27_517_ = lean_array_uset(v_bs_512_, v_i_511_, v___x_516_);
v___x_518_ = ((size_t)1ULL);
v___x_519_ = lean_usize_add(v_i_511_, v___x_518_);
v___x_520_ = lean_array_uset(v_bs_x27_517_, v_i_511_, v_msg_515_);
v_i_511_ = v___x_519_;
v_bs_512_ = v___x_520_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__9_spec__10___boxed(lean_object* v_sz_522_, lean_object* v_i_523_, lean_object* v_bs_524_){
_start:
{
size_t v_sz_boxed_525_; size_t v_i_boxed_526_; lean_object* v_res_527_; 
v_sz_boxed_525_ = lean_unbox_usize(v_sz_522_);
lean_dec(v_sz_522_);
v_i_boxed_526_ = lean_unbox_usize(v_i_523_);
lean_dec(v_i_523_);
v_res_527_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__9_spec__10(v_sz_boxed_525_, v_i_boxed_526_, v_bs_524_);
return v_res_527_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__9(lean_object* v_oldTraces_528_, lean_object* v_data_529_, lean_object* v_ref_530_, lean_object* v_msg_531_, lean_object* v___y_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_){
_start:
{
lean_object* v_toCold_537_; lean_object* v_currRecDepth_538_; lean_object* v_ref_539_; uint16_t v_optionFlags_540_; uint8_t v_suppressElabErrors_541_; uint8_t v_checkDeprecated_542_; uint8_t v_isRecordingDeps_543_; lean_object* v_ref_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v_traceState_547_; lean_object* v_traces_548_; lean_object* v___x_549_; size_t v_sz_550_; size_t v___x_551_; lean_object* v___x_552_; lean_object* v_msg_553_; lean_object* v___y_554_; uint8_t v___y_555_; lean_object* v___x_556_; lean_object* v_traceState_557_; lean_object* v_env_558_; lean_object* v_nextMacroScope_559_; lean_object* v_ngen_560_; lean_object* v_auxDeclNGen_561_; lean_object* v_cache_562_; lean_object* v_recordedDeps_563_; lean_object* v_messages_564_; lean_object* v_infoState_565_; lean_object* v_snapshotTasks_566_; lean_object* v___x_568_; uint8_t v_isShared_569_; uint8_t v_isSharedCheck_587_; 
v_toCold_537_ = lean_ctor_get(v___y_534_, 0);
v_currRecDepth_538_ = lean_ctor_get(v___y_534_, 1);
v_ref_539_ = lean_ctor_get(v___y_534_, 2);
v_optionFlags_540_ = lean_ctor_get_uint16(v___y_534_, sizeof(void*)*3);
v_suppressElabErrors_541_ = lean_ctor_get_uint8(v___y_534_, sizeof(void*)*3 + 2);
v_checkDeprecated_542_ = lean_ctor_get_uint8(v___y_534_, sizeof(void*)*3 + 3);
v_isRecordingDeps_543_ = lean_ctor_get_uint8(v___y_534_, sizeof(void*)*3 + 4);
v_ref_544_ = l_Lean_replaceRef(v_ref_530_, v_ref_539_);
lean_inc(v_currRecDepth_538_);
lean_inc_ref(v_toCold_537_);
v___x_545_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_545_, 0, v_toCold_537_);
lean_ctor_set(v___x_545_, 1, v_currRecDepth_538_);
lean_ctor_set(v___x_545_, 2, v_ref_544_);
lean_ctor_set_uint16(v___x_545_, sizeof(void*)*3, v_optionFlags_540_);
lean_ctor_set_uint8(v___x_545_, sizeof(void*)*3 + 2, v_suppressElabErrors_541_);
lean_ctor_set_uint8(v___x_545_, sizeof(void*)*3 + 3, v_checkDeprecated_542_);
lean_ctor_set_uint8(v___x_545_, sizeof(void*)*3 + 4, v_isRecordingDeps_543_);
v___x_546_ = lean_st_ref_get(v___y_535_);
v_traceState_547_ = lean_ctor_get(v___x_546_, 4);
lean_inc_ref(v_traceState_547_);
lean_dec(v___x_546_);
v_traces_548_ = lean_ctor_get(v_traceState_547_, 0);
lean_inc_ref(v_traces_548_);
lean_dec_ref(v_traceState_547_);
v___x_549_ = l_Lean_PersistentArray_toArray___redArg(v_traces_548_);
lean_dec_ref(v_traces_548_);
v_sz_550_ = lean_array_size(v___x_549_);
v___x_551_ = ((size_t)0ULL);
v___x_552_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__9_spec__10(v_sz_550_, v___x_551_, v___x_549_);
v_msg_553_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_553_, 0, v_data_529_);
lean_ctor_set(v_msg_553_, 1, v_msg_531_);
lean_ctor_set(v_msg_553_, 2, v___x_552_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3_spec__5(v_msg_553_, v___y_532_, v___y_533_, v___x_545_, v___y_535_);
v___y_554_ = _res.v0;
v___y_555_ = _res.v1;
}
lean_dec_ref_known(v___x_545_, 3);
v___x_556_ = lean_st_ref_take(v___y_535_);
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
v_isSharedCheck_587_ = !lean_is_exclusive(v___x_556_);
if (v_isSharedCheck_587_ == 0)
{
v___x_568_ = v___x_556_;
v_isShared_569_ = v_isSharedCheck_587_;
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
v_isShared_569_ = v_isSharedCheck_587_;
goto v_resetjp_567_;
}
v_resetjp_567_:
{
uint64_t v_tid_570_; lean_object* v___x_572_; uint8_t v_isShared_573_; uint8_t v_isSharedCheck_585_; 
v_tid_570_ = lean_ctor_get_uint64(v_traceState_557_, sizeof(void*)*1);
v_isSharedCheck_585_ = !lean_is_exclusive(v_traceState_557_);
if (v_isSharedCheck_585_ == 0)
{
lean_object* v_unused_586_; 
v_unused_586_ = lean_ctor_get(v_traceState_557_, 0);
lean_dec(v_unused_586_);
v___x_572_ = v_traceState_557_;
v_isShared_573_ = v_isSharedCheck_585_;
goto v_resetjp_571_;
}
else
{
lean_dec(v_traceState_557_);
v___x_572_ = lean_box(0);
v_isShared_573_ = v_isSharedCheck_585_;
goto v_resetjp_571_;
}
v_resetjp_571_:
{
lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_578_; 
v___x_574_ = lean_box(0);
v___x_575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_575_, 0, v_ref_530_);
lean_ctor_set(v___x_575_, 1, v___y_554_);
v___x_576_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_528_, v___x_575_);
if (v_isShared_573_ == 0)
{
lean_ctor_set(v___x_572_, 0, v___x_576_);
v___x_578_ = v___x_572_;
goto v_reusejp_577_;
}
else
{
lean_object* v_reuseFailAlloc_584_; 
v_reuseFailAlloc_584_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_584_, 0, v___x_576_);
lean_ctor_set_uint64(v_reuseFailAlloc_584_, sizeof(void*)*1, v_tid_570_);
v___x_578_ = v_reuseFailAlloc_584_;
goto v_reusejp_577_;
}
v_reusejp_577_:
{
lean_object* v___x_580_; 
if (v_isShared_569_ == 0)
{
lean_ctor_set(v___x_568_, 4, v___x_578_);
v___x_580_ = v___x_568_;
goto v_reusejp_579_;
}
else
{
lean_object* v_reuseFailAlloc_583_; 
v_reuseFailAlloc_583_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_583_, 0, v_env_558_);
lean_ctor_set(v_reuseFailAlloc_583_, 1, v_nextMacroScope_559_);
lean_ctor_set(v_reuseFailAlloc_583_, 2, v_ngen_560_);
lean_ctor_set(v_reuseFailAlloc_583_, 3, v_auxDeclNGen_561_);
lean_ctor_set(v_reuseFailAlloc_583_, 4, v___x_578_);
lean_ctor_set(v_reuseFailAlloc_583_, 5, v_cache_562_);
lean_ctor_set(v_reuseFailAlloc_583_, 6, v_recordedDeps_563_);
lean_ctor_set(v_reuseFailAlloc_583_, 7, v_messages_564_);
lean_ctor_set(v_reuseFailAlloc_583_, 8, v_infoState_565_);
lean_ctor_set(v_reuseFailAlloc_583_, 9, v_snapshotTasks_566_);
v___x_580_ = v_reuseFailAlloc_583_;
goto v_reusejp_579_;
}
v_reusejp_579_:
{
lean_object* v___x_581_; uint8_t v_tag_582_; 
v___x_581_ = lean_st_ref_put(v___y_535_, v___x_580_);
v_tag_582_ = 0;
struct lean_results_1 _res = {v___x_574_, v_tag_582_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__9___boxed(lean_object* v_oldTraces_588_, lean_object* v_data_589_, lean_object* v_ref_590_, lean_object* v_msg_591_, lean_object* v___y_592_, lean_object* v___y_593_, lean_object* v___y_594_, lean_object* v___y_595_, lean_object* v___y_596_){
_start:
{
lean_object* v_res_597_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__9(v_oldTraces_588_, v_data_589_, v_ref_590_, v_msg_591_, v___y_592_, v___y_593_, v___y_594_, v___y_595_);
v_res_597_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_597_, 0, _res.v0);
}
lean_dec(v___y_595_);
lean_dec_ref(v___y_594_);
lean_dec(v___y_593_);
lean_dec_ref(v___y_592_);
return v_res_597_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__1(void){
_start:
{
lean_object* v___x_599_; lean_object* v___x_600_; 
v___x_599_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__0));
v___x_600_ = l_Lean_stringToMessageData(v___x_599_);
return v___x_600_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6(lean_object* v_cls_601_, uint8_t v_collapsed_602_, lean_object* v_tag_603_, lean_object* v_opts_604_, uint8_t v_clsEnabled_605_, lean_object* v_oldTraces_606_, lean_object* v_msg_607_, lean_object* v_resStartStop_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_){
_start:
{
lean_object* v_fst_614_; lean_object* v_snd_615_; lean_object* v___y_617_; lean_object* v___y_618_; lean_object* v_data_619_; lean_object* v_fst_625_; lean_object* v_snd_626_; lean_object* v___x_627_; uint8_t v___x_628_; lean_object* v___y_630_; lean_object* v_a_631_; uint8_t v___y_646_; double v___y_679_; 
v_fst_614_ = lean_ctor_get(v_resStartStop_608_, 0);
lean_inc(v_fst_614_);
v_snd_615_ = lean_ctor_get(v_resStartStop_608_, 1);
lean_inc(v_snd_615_);
lean_dec_ref(v_resStartStop_608_);
v_fst_625_ = lean_ctor_get(v_snd_615_, 0);
lean_inc(v_fst_625_);
v_snd_626_ = lean_ctor_get(v_snd_615_, 1);
lean_inc(v_snd_626_);
lean_dec(v_snd_615_);
v___x_627_ = l_Lean_trace_profiler;
v___x_628_ = l_Lean_Option_get___at___00Lean_Meta_reduceSparseCasesOn_spec__5(v_opts_604_, v___x_627_);
if (v___x_628_ == 0)
{
v___y_646_ = v___x_628_;
goto v___jp_645_;
}
else
{
lean_object* v___x_684_; uint8_t v___x_685_; 
v___x_684_ = l_Lean_trace_profiler_useHeartbeats;
v___x_685_ = l_Lean_Option_get___at___00Lean_Meta_reduceSparseCasesOn_spec__5(v_opts_604_, v___x_684_);
if (v___x_685_ == 0)
{
lean_object* v___x_686_; lean_object* v___x_687_; double v___x_688_; double v___x_689_; double v___x_690_; 
v___x_686_ = l_Lean_trace_profiler_threshold;
v___x_687_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__12(v_opts_604_, v___x_686_);
v___x_688_ = lean_float_of_nat(v___x_687_);
lean_dec(v___x_687_);
v___x_689_ = lean_float_of_bits(4652007308841189376ULL);
v___x_690_ = lean_float_div(v___x_688_, v___x_689_);
v___y_679_ = v___x_690_;
goto v___jp_678_;
}
else
{
lean_object* v___x_691_; lean_object* v___x_692_; double v___x_693_; 
v___x_691_ = l_Lean_trace_profiler_threshold;
v___x_692_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__12(v_opts_604_, v___x_691_);
v___x_693_ = lean_float_of_nat(v___x_692_);
lean_dec(v___x_692_);
v___y_679_ = v___x_693_;
goto v___jp_678_;
}
}
v___jp_616_:
{
lean_object* v___y_620_; uint8_t v___y_621_; 
lean_inc(v___y_617_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__9(v_oldTraces_606_, v_data_619_, v___y_617_, v___y_618_, v___y_609_, v___y_610_, v___y_611_, v___y_612_);
v___y_620_ = _res.v0;
v___y_621_ = _res.v1;
}
if (v___y_621_ == 0)
{
lean_object* v___y_622_; uint8_t v___y_623_; 
lean_dec(v___y_620_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10___redArg(v_fst_614_);
v___y_622_ = _res.v0;
v___y_623_ = _res.v1;
}
lean_dec(v_fst_614_);
struct lean_results_1 _res = {v___y_622_, v___y_623_};
return _res;
}
else
{
uint8_t v_tag_624_; 
lean_dec(v_fst_614_);
v_tag_624_ = 1;
struct lean_results_1 _res = {v___y_620_, v_tag_624_};
return _res;
}
}
v___jp_629_:
{
uint8_t v_result_632_; lean_object* v___x_633_; lean_object* v___x_634_; double v___x_635_; lean_object* v_data_636_; 
v_result_632_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__11(v_fst_614_);
v___x_633_ = lean_box(v_result_632_);
v___x_634_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_634_, 0, v___x_633_);
v___x_635_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_603_);
lean_inc_ref(v___x_634_);
lean_inc(v_cls_601_);
v_data_636_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_636_, 0, v_cls_601_);
lean_ctor_set(v_data_636_, 1, v___x_634_);
lean_ctor_set(v_data_636_, 2, v_tag_603_);
lean_ctor_set_float(v_data_636_, sizeof(void*)*3, v___x_635_);
lean_ctor_set_float(v_data_636_, sizeof(void*)*3 + 8, v___x_635_);
lean_ctor_set_uint8(v_data_636_, sizeof(void*)*3 + 16, v_collapsed_602_);
if (v___x_628_ == 0)
{
lean_dec_ref_known(v___x_634_, 1);
lean_dec(v_snd_626_);
lean_dec(v_fst_625_);
lean_dec_ref(v_tag_603_);
lean_dec(v_cls_601_);
v___y_617_ = v___y_630_;
v___y_618_ = v_a_631_;
v_data_619_ = v_data_636_;
goto v___jp_616_;
}
else
{
lean_object* v_data_637_; double v___x_638_; double v___x_639_; 
lean_dec_ref_known(v_data_636_, 3);
v_data_637_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_637_, 0, v_cls_601_);
lean_ctor_set(v_data_637_, 1, v___x_634_);
lean_ctor_set(v_data_637_, 2, v_tag_603_);
v___x_638_ = lean_unbox_float(v_fst_625_);
lean_dec(v_fst_625_);
lean_ctor_set_float(v_data_637_, sizeof(void*)*3, v___x_638_);
v___x_639_ = lean_unbox_float(v_snd_626_);
lean_dec(v_snd_626_);
lean_ctor_set_float(v_data_637_, sizeof(void*)*3 + 8, v___x_639_);
lean_ctor_set_uint8(v_data_637_, sizeof(void*)*3 + 16, v_collapsed_602_);
v___y_617_ = v___y_630_;
v___y_618_ = v_a_631_;
v_data_619_ = v_data_637_;
goto v___jp_616_;
}
}
v___jp_640_:
{
lean_object* v_ref_641_; lean_object* v___x_642_; 
v_ref_641_ = lean_ctor_get(v___y_611_, 2);
lean_inc(v___y_612_);
lean_inc_ref(v___y_611_);
lean_inc(v___y_610_);
lean_inc_ref(v___y_609_);
lean_inc(v_fst_614_);
v___x_642_ = lean_apply_6(v_msg_607_, v_fst_614_, v___y_609_, v___y_610_, v___y_611_, v___y_612_, lean_box(0));
if (lean_ptr_tag(v___x_642_) == 0)
{
lean_object* v_a_643_; 
v_a_643_ = lean_ctor_get(v___x_642_, 0);
lean_inc(v_a_643_);
lean_dec_ref_known(v___x_642_, 1);
v___y_630_ = v_ref_641_;
v_a_631_ = v_a_643_;
goto v___jp_629_;
}
else
{
lean_object* v___x_644_; 
lean_dec_ref_known(v___x_642_, 1);
v___x_644_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__1);
v___y_630_ = v_ref_641_;
v_a_631_ = v___x_644_;
goto v___jp_629_;
}
}
v___jp_645_:
{
if (v_clsEnabled_605_ == 0)
{
if (v___y_646_ == 0)
{
lean_object* v___x_647_; lean_object* v_traceState_648_; lean_object* v_env_649_; lean_object* v_nextMacroScope_650_; lean_object* v_ngen_651_; lean_object* v_auxDeclNGen_652_; lean_object* v_cache_653_; lean_object* v_recordedDeps_654_; lean_object* v_messages_655_; lean_object* v_infoState_656_; lean_object* v_snapshotTasks_657_; lean_object* v___x_659_; uint8_t v_isShared_660_; uint8_t v_isSharedCheck_677_; 
lean_dec(v_snd_626_);
lean_dec(v_fst_625_);
lean_dec_ref(v_msg_607_);
lean_dec_ref(v_tag_603_);
lean_dec(v_cls_601_);
v___x_647_ = lean_st_ref_take(v___y_612_);
v_traceState_648_ = lean_ctor_get(v___x_647_, 4);
v_env_649_ = lean_ctor_get(v___x_647_, 0);
v_nextMacroScope_650_ = lean_ctor_get(v___x_647_, 1);
v_ngen_651_ = lean_ctor_get(v___x_647_, 2);
v_auxDeclNGen_652_ = lean_ctor_get(v___x_647_, 3);
v_cache_653_ = lean_ctor_get(v___x_647_, 5);
v_recordedDeps_654_ = lean_ctor_get(v___x_647_, 6);
v_messages_655_ = lean_ctor_get(v___x_647_, 7);
v_infoState_656_ = lean_ctor_get(v___x_647_, 8);
v_snapshotTasks_657_ = lean_ctor_get(v___x_647_, 9);
v_isSharedCheck_677_ = !lean_is_exclusive(v___x_647_);
if (v_isSharedCheck_677_ == 0)
{
v___x_659_ = v___x_647_;
v_isShared_660_ = v_isSharedCheck_677_;
goto v_resetjp_658_;
}
else
{
lean_inc(v_snapshotTasks_657_);
lean_inc(v_infoState_656_);
lean_inc(v_messages_655_);
lean_inc(v_recordedDeps_654_);
lean_inc(v_cache_653_);
lean_inc(v_traceState_648_);
lean_inc(v_auxDeclNGen_652_);
lean_inc(v_ngen_651_);
lean_inc(v_nextMacroScope_650_);
lean_inc(v_env_649_);
lean_dec(v___x_647_);
v___x_659_ = lean_box(0);
v_isShared_660_ = v_isSharedCheck_677_;
goto v_resetjp_658_;
}
v_resetjp_658_:
{
uint64_t v_tid_661_; lean_object* v_traces_662_; lean_object* v___x_664_; uint8_t v_isShared_665_; uint8_t v_isSharedCheck_676_; 
v_tid_661_ = lean_ctor_get_uint64(v_traceState_648_, sizeof(void*)*1);
v_traces_662_ = lean_ctor_get(v_traceState_648_, 0);
v_isSharedCheck_676_ = !lean_is_exclusive(v_traceState_648_);
if (v_isSharedCheck_676_ == 0)
{
v___x_664_ = v_traceState_648_;
v_isShared_665_ = v_isSharedCheck_676_;
goto v_resetjp_663_;
}
else
{
lean_inc(v_traces_662_);
lean_dec(v_traceState_648_);
v___x_664_ = lean_box(0);
v_isShared_665_ = v_isSharedCheck_676_;
goto v_resetjp_663_;
}
v_resetjp_663_:
{
lean_object* v___x_666_; lean_object* v___x_668_; 
v___x_666_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_606_, v_traces_662_);
lean_dec_ref(v_traces_662_);
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 0, v___x_666_);
v___x_668_ = v___x_664_;
goto v_reusejp_667_;
}
else
{
lean_object* v_reuseFailAlloc_675_; 
v_reuseFailAlloc_675_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_675_, 0, v___x_666_);
lean_ctor_set_uint64(v_reuseFailAlloc_675_, sizeof(void*)*1, v_tid_661_);
v___x_668_ = v_reuseFailAlloc_675_;
goto v_reusejp_667_;
}
v_reusejp_667_:
{
lean_object* v___x_670_; 
if (v_isShared_660_ == 0)
{
lean_ctor_set(v___x_659_, 4, v___x_668_);
v___x_670_ = v___x_659_;
goto v_reusejp_669_;
}
else
{
lean_object* v_reuseFailAlloc_674_; 
v_reuseFailAlloc_674_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_674_, 0, v_env_649_);
lean_ctor_set(v_reuseFailAlloc_674_, 1, v_nextMacroScope_650_);
lean_ctor_set(v_reuseFailAlloc_674_, 2, v_ngen_651_);
lean_ctor_set(v_reuseFailAlloc_674_, 3, v_auxDeclNGen_652_);
lean_ctor_set(v_reuseFailAlloc_674_, 4, v___x_668_);
lean_ctor_set(v_reuseFailAlloc_674_, 5, v_cache_653_);
lean_ctor_set(v_reuseFailAlloc_674_, 6, v_recordedDeps_654_);
lean_ctor_set(v_reuseFailAlloc_674_, 7, v_messages_655_);
lean_ctor_set(v_reuseFailAlloc_674_, 8, v_infoState_656_);
lean_ctor_set(v_reuseFailAlloc_674_, 9, v_snapshotTasks_657_);
v___x_670_ = v_reuseFailAlloc_674_;
goto v_reusejp_669_;
}
v_reusejp_669_:
{
lean_object* v___x_671_; lean_object* v___y_672_; uint8_t v___y_673_; 
v___x_671_ = lean_st_ref_put(v___y_612_, v___x_670_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10___redArg(v_fst_614_);
v___y_672_ = _res.v0;
v___y_673_ = _res.v1;
}
lean_dec(v_fst_614_);
struct lean_results_1 _res = {v___y_672_, v___y_673_};
return _res;
}
}
}
}
}
else
{
goto v___jp_640_;
}
}
else
{
goto v___jp_640_;
}
}
v___jp_678_:
{
double v___x_680_; double v___x_681_; double v___x_682_; uint8_t v___x_683_; 
v___x_680_ = lean_unbox_float(v_snd_626_);
v___x_681_ = lean_unbox_float(v_fst_625_);
v___x_682_ = lean_float_sub(v___x_680_, v___x_681_);
v___x_683_ = lean_float_decLt(v___y_679_, v___x_682_);
v___y_646_ = v___x_683_;
goto v___jp_645_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___boxed(lean_object* v_cls_694_, lean_object* v_collapsed_695_, lean_object* v_tag_696_, lean_object* v_opts_697_, lean_object* v_clsEnabled_698_, lean_object* v_oldTraces_699_, lean_object* v_msg_700_, lean_object* v_resStartStop_701_, lean_object* v___y_702_, lean_object* v___y_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_){
_start:
{
uint8_t v_collapsed_boxed_707_; uint8_t v_clsEnabled_boxed_708_; lean_object* v_res_709_; 
v_collapsed_boxed_707_ = lean_unbox(v_collapsed_695_);
v_clsEnabled_boxed_708_ = lean_unbox(v_clsEnabled_698_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6(v_cls_694_, v_collapsed_boxed_707_, v_tag_696_, v_opts_697_, v_clsEnabled_boxed_708_, v_oldTraces_699_, v_msg_700_, v_resStartStop_701_, v___y_702_, v___y_703_, v___y_704_, v___y_705_);
v_res_709_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_709_, 0, _res.v0);
}
lean_dec(v___y_705_);
lean_dec_ref(v___y_704_);
lean_dec(v___y_703_);
lean_dec_ref(v___y_702_);
lean_dec_ref(v_opts_697_);
return v_res_709_;
}
}
static lean_object* _init_l_Lean_Meta_reduceSparseCasesOn___closed__9(void){
_start:
{
lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; 
v___x_723_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__5));
v___x_724_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__8));
v___x_725_ = l_Lean_Name_append(v___x_724_, v___x_723_);
return v___x_725_;
}
}
static lean_object* _init_l_Lean_Meta_reduceSparseCasesOn___closed__11(void){
_start:
{
lean_object* v___x_727_; lean_object* v___x_728_; 
v___x_727_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__10));
v___x_728_ = l_Lean_stringToMessageData(v___x_727_);
return v___x_728_;
}
}
static lean_object* _init_l_Lean_Meta_reduceSparseCasesOn___closed__13(void){
_start:
{
lean_object* v___x_730_; lean_object* v___x_731_; 
v___x_730_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__12));
v___x_731_ = l_Lean_stringToMessageData(v___x_730_);
return v___x_731_;
}
}
static lean_object* _init_l_Lean_Meta_reduceSparseCasesOn___closed__15(void){
_start:
{
lean_object* v___x_733_; lean_object* v___x_734_; 
v___x_733_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__14));
v___x_734_ = l_Lean_stringToMessageData(v___x_733_);
return v___x_734_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_reduceSparseCasesOn(lean_object* v_mvarId_735_, lean_object* v_a_736_, lean_object* v_a_737_, lean_object* v_a_738_, lean_object* v_a_739_){
_start:
{
lean_object* v___f_741_; lean_object* v___f_742_; lean_object* v___y_744_; uint8_t v___y_745_; uint8_t v___y_746_; lean_object* v___y_747_; lean_object* v___y_748_; lean_object* v___y_749_; lean_object* v___y_750_; lean_object* v___y_751_; lean_object* v___y_752_; lean_object* v___y_753_; lean_object* v___y_754_; lean_object* v_a_755_; lean_object* v___y_766_; uint8_t v___y_767_; uint8_t v___y_768_; lean_object* v___y_769_; lean_object* v___y_770_; lean_object* v___y_771_; lean_object* v___y_772_; lean_object* v___y_773_; lean_object* v___y_774_; lean_object* v___y_775_; lean_object* v___y_776_; lean_object* v_a_777_; lean_object* v___y_791_; uint8_t v___y_792_; uint8_t v___y_793_; lean_object* v___y_794_; lean_object* v___y_795_; lean_object* v___y_796_; lean_object* v___y_797_; lean_object* v___y_798_; lean_object* v___y_799_; lean_object* v___y_800_; lean_object* v___x_841_; lean_object* v___y_842_; uint8_t v___y_843_; 
v___f_741_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__0));
v___f_742_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__1));
v___x_841_ = l_Lean_instInhabitedExpr;
lean_inc(v_mvarId_735_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_735_, v_a_736_, v_a_737_, v_a_738_, v_a_739_);
v___y_842_ = _res.v0;
v___y_843_ = _res.v1;
}
if (v___y_843_ == 0)
{
lean_object* v___y_844_; uint8_t v___y_845_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchEqHEqLHS_x3f(v___y_842_, v_a_736_, v_a_737_, v_a_738_, v_a_739_);
v___y_844_ = _res.v0;
v___y_845_ = _res.v1;
}
if (v___y_845_ == 0)
{
if (lean_obj_tag(v___y_844_) == 1)
{
lean_object* v_val_846_; lean_object* v_snd_847_; lean_object* v_f_849_; lean_object* v_xs_850_; lean_object* v___y_851_; lean_object* v___y_852_; lean_object* v___y_853_; lean_object* v___y_854_; lean_object* v___x_888_; uint8_t v___x_889_; 
v_val_846_ = lean_ctor_get(v___y_844_, 0);
lean_inc(v_val_846_);
lean_dec_ref_known(v___y_844_, 1);
v_snd_847_ = lean_ctor_get(v_val_846_, 1);
lean_inc(v_snd_847_);
lean_dec(v_val_846_);
v___x_888_ = l_Lean_Expr_getAppFn(v_snd_847_);
v___x_889_ = l_Lean_Expr_isApp(v_snd_847_);
if (v___x_889_ == 0)
{
lean_object* v___x_890_; 
v___x_890_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__0));
v_f_849_ = v___x_888_;
v_xs_850_ = v___x_890_;
v___y_851_ = v_a_736_;
v___y_852_ = v_a_737_;
v___y_853_ = v_a_738_;
v___y_854_ = v_a_739_;
goto v___jp_848_;
}
else
{
lean_object* v___x_891_; lean_object* v___x_892_; 
v___x_891_ = l_Lean_Expr_getAppNumArgs(v_snd_847_);
v___x_892_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_891_, v_snd_847_);
lean_dec(v___x_891_);
v_f_849_ = v___x_888_;
v_xs_850_ = v___x_892_;
v___y_851_ = v_a_736_;
v___y_852_ = v_a_737_;
v___y_853_ = v_a_738_;
v___y_854_ = v_a_739_;
goto v___jp_848_;
}
v___jp_848_:
{
if (lean_ptr_tag(v_f_849_) == 4)
{
lean_object* v_declName_855_; lean_object* v___y_856_; uint8_t v___y_857_; 
v_declName_855_ = lean_ctor_get(v_f_849_, 0);
lean_inc_n(v_declName_855_, 2);
lean_dec_ref_known(v_f_849_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_getSparseCasesOnInfo___redArg(v_declName_855_, v___y_854_);
v___y_856_ = _res.v0;
v___y_857_ = _res.v1;
}
if (v___y_857_ == 0)
{
if (lean_obj_tag(v___y_856_) == 1)
{
lean_object* v_val_858_; lean_object* v_toCold_859_; lean_object* v_options_860_; lean_object* v_majorPos_861_; lean_object* v_arity_862_; lean_object* v_insterestingCtors_863_; lean_object* v_inheritedTraceOptions_864_; uint8_t v_hasTrace_865_; lean_object* v___f_866_; lean_object* v___x_867_; uint8_t v___x_868_; lean_object* v___x_869_; lean_object* v___y_870_; 
v_val_858_ = lean_ctor_get(v___y_856_, 0);
lean_inc(v_val_858_);
lean_dec_ref_known(v___y_856_, 1);
v_toCold_859_ = lean_ctor_get(v___y_853_, 0);
v_options_860_ = lean_ctor_get(v_toCold_859_, 2);
v_majorPos_861_ = lean_ctor_get(v_val_858_, 1);
lean_inc(v_majorPos_861_);
v_arity_862_ = lean_ctor_get(v_val_858_, 2);
lean_inc_n(v_arity_862_, 2);
v_insterestingCtors_863_ = lean_ctor_get(v_val_858_, 3);
lean_inc_ref(v_insterestingCtors_863_);
lean_dec(v_val_858_);
v_inheritedTraceOptions_864_ = lean_ctor_get(v_toCold_859_, 11);
v_hasTrace_865_ = lean_ctor_get_uint8(v_options_860_, sizeof(void*)*1);
lean_inc_ref(v_xs_850_);
v___f_866_ = lean_alloc_closure((void*)(l_Lean_Meta_reduceSparseCasesOn___lam__1___boxed), 15, 9);
lean_closure_set(v___f_866_, 0, v___x_841_);
lean_closure_set(v___f_866_, 1, v_xs_850_);
lean_closure_set(v___f_866_, 2, v_majorPos_861_);
lean_closure_set(v___f_866_, 3, v_insterestingCtors_863_);
lean_closure_set(v___f_866_, 4, v_declName_855_);
lean_closure_set(v___f_866_, 5, v_snd_847_);
lean_closure_set(v___f_866_, 6, v_arity_862_);
lean_closure_set(v___f_866_, 7, v_mvarId_735_);
lean_closure_set(v___f_866_, 8, v___f_741_);
v___x_867_ = lean_array_get_size(v_xs_850_);
lean_dec_ref(v_xs_850_);
v___x_868_ = lean_nat_dec_lt(v___x_867_, v_arity_862_);
lean_dec(v_arity_862_);
v___x_869_ = lean_box(v___x_868_);
lean_inc_ref(v___f_866_);
v___y_870_ = lean_alloc_closure((void*)(l_Lean_Meta_reduceSparseCasesOn___lam__2___boxed), 7, 2);
lean_closure_set(v___y_870_, 0, v___x_869_);
lean_closure_set(v___y_870_, 1, v___f_866_);
if (v_hasTrace_865_ == 0)
{
lean_dec_ref(v___y_870_);
return l_Lean_Meta_reduceSparseCasesOn___lam__2(v___x_868_, v___f_866_, v___y_851_, v___y_852_, v___y_853_, v___y_854_);
}
else
{
lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; uint8_t v___x_876_; 
v___x_873_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__5));
v___x_874_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__6));
v___x_875_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__9, &l_Lean_Meta_reduceSparseCasesOn___closed__9_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__9);
v___x_876_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_864_, v_options_860_, v___x_875_);
if (v___x_876_ == 0)
{
lean_object* v___x_877_; uint8_t v___x_878_; 
v___x_877_ = l_Lean_trace_profiler;
v___x_878_ = l_Lean_Option_get___at___00Lean_Meta_reduceSparseCasesOn_spec__5(v_options_860_, v___x_877_);
if (v___x_878_ == 0)
{
lean_dec_ref(v___y_870_);
return l_Lean_Meta_reduceSparseCasesOn___lam__2(v___x_868_, v___f_866_, v___y_851_, v___y_852_, v___y_853_, v___y_854_);
}
else
{
lean_dec_ref(v___f_866_);
v___y_791_ = v___y_851_;
v___y_792_ = v_hasTrace_865_;
v___y_793_ = v___x_876_;
v___y_794_ = v___y_852_;
v___y_795_ = v___x_873_;
v___y_796_ = v___y_853_;
v___y_797_ = v___y_870_;
v___y_798_ = v___x_874_;
v___y_799_ = v_options_860_;
v___y_800_ = v___y_854_;
goto v___jp_790_;
}
}
else
{
lean_dec_ref(v___f_866_);
v___y_791_ = v___y_851_;
v___y_792_ = v_hasTrace_865_;
v___y_793_ = v___x_876_;
v___y_794_ = v___y_852_;
v___y_795_ = v___x_873_;
v___y_796_ = v___y_853_;
v___y_797_ = v___y_870_;
v___y_798_ = v___x_874_;
v___y_799_ = v_options_860_;
v___y_800_ = v___y_854_;
goto v___jp_790_;
}
}
}
else
{
lean_object* v___x_881_; 
lean_dec(v___y_856_);
lean_dec(v_declName_855_);
lean_dec_ref(v_xs_850_);
lean_dec(v_snd_847_);
lean_dec(v_mvarId_735_);
v___x_881_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__11, &l_Lean_Meta_reduceSparseCasesOn___closed__11_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__11);
return l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_881_, v___y_851_, v___y_852_, v___y_853_, v___y_854_);
}
}
else
{
uint8_t v_tag_884_; 
lean_dec(v_declName_855_);
lean_dec_ref(v_xs_850_);
lean_dec(v_snd_847_);
lean_dec(v_mvarId_735_);
v_tag_884_ = 1;
struct lean_results_1 _res = {v___y_856_, v_tag_884_};
return _res;
}
}
else
{
lean_object* v___x_885_; 
lean_dec_ref(v_xs_850_);
lean_dec_ref(v_f_849_);
lean_dec(v_snd_847_);
lean_dec(v_mvarId_735_);
v___x_885_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__13, &l_Lean_Meta_reduceSparseCasesOn___closed__13_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__13);
return l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_885_, v___y_851_, v___y_852_, v___y_853_, v___y_854_);
}
}
}
else
{
lean_object* v___x_893_; 
lean_dec(v___y_844_);
lean_dec(v_mvarId_735_);
v___x_893_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__15, &l_Lean_Meta_reduceSparseCasesOn___closed__15_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__15);
return l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_893_, v_a_736_, v_a_737_, v_a_738_, v_a_739_);
}
}
else
{
uint8_t v_tag_896_; 
lean_dec(v_mvarId_735_);
v_tag_896_ = 1;
struct lean_results_1 _res = {v___y_844_, v_tag_896_};
return _res;
}
}
else
{
uint8_t v_tag_897_; 
lean_dec(v_mvarId_735_);
v_tag_897_ = 1;
struct lean_results_1 _res = {v___y_842_, v_tag_897_};
return _res;
}
v___jp_743_:
{
lean_object* v___x_756_; double v___x_757_; double v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; 
v___x_756_ = lean_io_get_num_heartbeats();
v___x_757_ = lean_float_of_nat(v___y_753_);
lean_dec(v___y_753_);
v___x_758_ = lean_float_of_nat(v___x_756_);
lean_dec(v___x_756_);
v___x_759_ = lean_box_float(v___x_757_);
v___x_760_ = lean_box_float(v___x_758_);
v___x_761_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_761_, 0, v___x_759_);
lean_ctor_set(v___x_761_, 1, v___x_760_);
v___x_762_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_762_, 0, v_a_755_);
lean_ctor_set(v___x_762_, 1, v___x_761_);
lean_inc_ref(v___y_751_);
lean_inc(v___y_748_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6(v___y_748_, v___y_746_, v___y_751_, v___y_752_, v___y_745_, v___y_750_, v___f_742_, v___x_762_, v___y_744_, v___y_747_, v___y_749_, v___y_754_);
}
v___jp_765_:
{
lean_object* v___x_778_; double v___x_779_; double v___x_780_; double v___x_781_; double v___x_782_; double v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; 
v___x_778_ = lean_io_mono_nanos_now();
v___x_779_ = lean_float_of_nat(v___y_776_);
lean_dec(v___y_776_);
v___x_780_ = lean_float_of_bits(4741671816366391296ULL);
v___x_781_ = lean_float_div(v___x_779_, v___x_780_);
v___x_782_ = lean_float_of_nat(v___x_778_);
lean_dec(v___x_778_);
v___x_783_ = lean_float_div(v___x_782_, v___x_780_);
v___x_784_ = lean_box_float(v___x_781_);
v___x_785_ = lean_box_float(v___x_783_);
v___x_786_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_786_, 0, v___x_784_);
lean_ctor_set(v___x_786_, 1, v___x_785_);
v___x_787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_787_, 0, v_a_777_);
lean_ctor_set(v___x_787_, 1, v___x_786_);
lean_inc_ref(v___y_773_);
lean_inc(v___y_770_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6(v___y_770_, v___y_768_, v___y_773_, v___y_774_, v___y_767_, v___y_772_, v___f_742_, v___x_787_, v___y_766_, v___y_769_, v___y_771_, v___y_775_);
}
v___jp_790_:
{
lean_object* v___y_801_; uint8_t v___y_802_; lean_object* v___x_803_; uint8_t v___x_804_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg(v___y_800_);
v___y_801_ = _res.v0;
v___y_802_ = _res.v1;
}
v___x_803_ = l_Lean_trace_profiler_useHeartbeats;
v___x_804_ = l_Lean_Option_get___at___00Lean_Meta_reduceSparseCasesOn_spec__5(v___y_799_, v___x_803_);
if (v___x_804_ == 0)
{
lean_object* v___x_805_; lean_object* v___x_806_; 
v___x_805_ = lean_io_mono_nanos_now();
lean_inc(v___y_800_);
lean_inc_ref(v___y_796_);
lean_inc(v___y_794_);
lean_inc_ref(v___y_791_);
v___x_806_ = lean_apply_5(v___y_797_, v___y_791_, v___y_794_, v___y_796_, v___y_800_, lean_box(0));
if (lean_ptr_tag(v___x_806_) == 0)
{
lean_object* v_a_807_; lean_object* v___x_809_; uint8_t v_isShared_810_; uint8_t v_isSharedCheck_814_; 
v_a_807_ = lean_ctor_get(v___x_806_, 0);
v_isSharedCheck_814_ = !lean_is_exclusive(v___x_806_);
if (v_isSharedCheck_814_ == 0)
{
v___x_809_ = v___x_806_;
v_isShared_810_ = v_isSharedCheck_814_;
goto v_resetjp_808_;
}
else
{
lean_inc(v_a_807_);
lean_dec(v___x_806_);
v___x_809_ = lean_box(0);
v_isShared_810_ = v_isSharedCheck_814_;
goto v_resetjp_808_;
}
v_resetjp_808_:
{
lean_object* v___x_812_; 
if (v_isShared_810_ == 0)
{
lean_ctor_set_tag(v___x_809_, 1);
v___x_812_ = v___x_809_;
goto v_reusejp_811_;
}
else
{
lean_object* v_reuseFailAlloc_813_; 
v_reuseFailAlloc_813_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_813_, 0, v_a_807_);
v___x_812_ = v_reuseFailAlloc_813_;
goto v_reusejp_811_;
}
v_reusejp_811_:
{
v___y_766_ = v___y_791_;
v___y_767_ = v___y_793_;
v___y_768_ = v___y_792_;
v___y_769_ = v___y_794_;
v___y_770_ = v___y_795_;
v___y_771_ = v___y_796_;
v___y_772_ = v___y_801_;
v___y_773_ = v___y_798_;
v___y_774_ = v___y_799_;
v___y_775_ = v___y_800_;
v___y_776_ = v___x_805_;
v_a_777_ = v___x_812_;
goto v___jp_765_;
}
}
}
else
{
lean_object* v_a_815_; lean_object* v___x_817_; uint8_t v_isShared_818_; uint8_t v_isSharedCheck_822_; 
v_a_815_ = lean_ctor_get(v___x_806_, 0);
v_isSharedCheck_822_ = !lean_is_exclusive(v___x_806_);
if (v_isSharedCheck_822_ == 0)
{
v___x_817_ = v___x_806_;
v_isShared_818_ = v_isSharedCheck_822_;
goto v_resetjp_816_;
}
else
{
lean_inc(v_a_815_);
lean_dec(v___x_806_);
v___x_817_ = lean_box(0);
v_isShared_818_ = v_isSharedCheck_822_;
goto v_resetjp_816_;
}
v_resetjp_816_:
{
lean_object* v___x_820_; 
if (v_isShared_818_ == 0)
{
lean_ctor_set_tag(v___x_817_, 0);
v___x_820_ = v___x_817_;
goto v_reusejp_819_;
}
else
{
lean_object* v_reuseFailAlloc_821_; 
v_reuseFailAlloc_821_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_821_, 0, v_a_815_);
v___x_820_ = v_reuseFailAlloc_821_;
goto v_reusejp_819_;
}
v_reusejp_819_:
{
v___y_766_ = v___y_791_;
v___y_767_ = v___y_793_;
v___y_768_ = v___y_792_;
v___y_769_ = v___y_794_;
v___y_770_ = v___y_795_;
v___y_771_ = v___y_796_;
v___y_772_ = v___y_801_;
v___y_773_ = v___y_798_;
v___y_774_ = v___y_799_;
v___y_775_ = v___y_800_;
v___y_776_ = v___x_805_;
v_a_777_ = v___x_820_;
goto v___jp_765_;
}
}
}
}
else
{
lean_object* v___x_823_; lean_object* v___x_824_; 
v___x_823_ = lean_io_get_num_heartbeats();
lean_inc(v___y_800_);
lean_inc_ref(v___y_796_);
lean_inc(v___y_794_);
lean_inc_ref(v___y_791_);
v___x_824_ = lean_apply_5(v___y_797_, v___y_791_, v___y_794_, v___y_796_, v___y_800_, lean_box(0));
if (lean_ptr_tag(v___x_824_) == 0)
{
lean_object* v_a_825_; lean_object* v___x_827_; uint8_t v_isShared_828_; uint8_t v_isSharedCheck_832_; 
v_a_825_ = lean_ctor_get(v___x_824_, 0);
v_isSharedCheck_832_ = !lean_is_exclusive(v___x_824_);
if (v_isSharedCheck_832_ == 0)
{
v___x_827_ = v___x_824_;
v_isShared_828_ = v_isSharedCheck_832_;
goto v_resetjp_826_;
}
else
{
lean_inc(v_a_825_);
lean_dec(v___x_824_);
v___x_827_ = lean_box(0);
v_isShared_828_ = v_isSharedCheck_832_;
goto v_resetjp_826_;
}
v_resetjp_826_:
{
lean_object* v___x_830_; 
if (v_isShared_828_ == 0)
{
lean_ctor_set_tag(v___x_827_, 1);
v___x_830_ = v___x_827_;
goto v_reusejp_829_;
}
else
{
lean_object* v_reuseFailAlloc_831_; 
v_reuseFailAlloc_831_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_831_, 0, v_a_825_);
v___x_830_ = v_reuseFailAlloc_831_;
goto v_reusejp_829_;
}
v_reusejp_829_:
{
v___y_744_ = v___y_791_;
v___y_745_ = v___y_793_;
v___y_746_ = v___y_792_;
v___y_747_ = v___y_794_;
v___y_748_ = v___y_795_;
v___y_749_ = v___y_796_;
v___y_750_ = v___y_801_;
v___y_751_ = v___y_798_;
v___y_752_ = v___y_799_;
v___y_753_ = v___x_823_;
v___y_754_ = v___y_800_;
v_a_755_ = v___x_830_;
goto v___jp_743_;
}
}
}
else
{
lean_object* v_a_833_; lean_object* v___x_835_; uint8_t v_isShared_836_; uint8_t v_isSharedCheck_840_; 
v_a_833_ = lean_ctor_get(v___x_824_, 0);
v_isSharedCheck_840_ = !lean_is_exclusive(v___x_824_);
if (v_isSharedCheck_840_ == 0)
{
v___x_835_ = v___x_824_;
v_isShared_836_ = v_isSharedCheck_840_;
goto v_resetjp_834_;
}
else
{
lean_inc(v_a_833_);
lean_dec(v___x_824_);
v___x_835_ = lean_box(0);
v_isShared_836_ = v_isSharedCheck_840_;
goto v_resetjp_834_;
}
v_resetjp_834_:
{
lean_object* v___x_838_; 
if (v_isShared_836_ == 0)
{
lean_ctor_set_tag(v___x_835_, 0);
v___x_838_ = v___x_835_;
goto v_reusejp_837_;
}
else
{
lean_object* v_reuseFailAlloc_839_; 
v_reuseFailAlloc_839_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_839_, 0, v_a_833_);
v___x_838_ = v_reuseFailAlloc_839_;
goto v_reusejp_837_;
}
v_reusejp_837_:
{
v___y_744_ = v___y_791_;
v___y_745_ = v___y_793_;
v___y_746_ = v___y_792_;
v___y_747_ = v___y_794_;
v___y_748_ = v___y_795_;
v___y_749_ = v___y_796_;
v___y_750_ = v___y_801_;
v___y_751_ = v___y_798_;
v___y_752_ = v___y_799_;
v___y_753_ = v___x_823_;
v___y_754_ = v___y_800_;
v_a_755_ = v___x_838_;
goto v___jp_743_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_reduceSparseCasesOn___boxed(lean_object* v_mvarId_898_, lean_object* v_a_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_, lean_object* v_a_903_){
_start:
{
lean_object* v_res_904_; 
{
struct lean_results_1 _res = l_Lean_Meta_reduceSparseCasesOn(v_mvarId_898_, v_a_899_, v_a_900_, v_a_901_, v_a_902_);
v_res_904_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_904_, 0, _res.v0);
}
lean_dec(v_a_902_);
lean_dec_ref(v_a_901_);
lean_dec(v_a_900_);
lean_dec_ref(v_a_899_);
return v_res_904_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3(lean_object* v_00_u03b1_905_, lean_object* v_msg_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v_msg_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___boxed(lean_object* v_00_u03b1_914_, lean_object* v_msg_915_, lean_object* v___y_916_, lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_, lean_object* v___y_920_){
_start:
{
lean_object* v_res_921_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3(v_00_u03b1_914_, v_msg_915_, v___y_916_, v___y_917_, v___y_918_, v___y_919_);
v_res_921_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_921_, 0, _res.v0);
}
lean_dec(v___y_919_);
lean_dec_ref(v___y_918_);
lean_dec(v___y_917_);
lean_dec_ref(v___y_916_);
return v_res_921_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10(lean_object* v_00_u03b1_922_, lean_object* v_x_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10___redArg(v_x_923_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10___boxed(lean_object* v_00_u03b1_931_, lean_object* v_x_932_, lean_object* v___y_933_, lean_object* v___y_934_, lean_object* v___y_935_, lean_object* v___y_936_, lean_object* v___y_937_){
_start:
{
lean_object* v_res_938_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10(v_00_u03b1_931_, v_x_932_, v___y_933_, v___y_934_, v___y_935_, v___y_936_);
v_res_938_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_938_, 0, _res.v0);
}
lean_dec(v___y_936_);
lean_dec_ref(v___y_935_);
lean_dec(v___y_934_);
lean_dec_ref(v___y_933_);
lean_dec_ref(v_x_932_);
return v_res_938_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___redArg(lean_object* v_mvarId_939_, lean_object* v_x_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_){
_start:
{
lean_object* v___y_946_; uint8_t v___y_947_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_939_, v_x_940_, v___y_941_, v___y_942_, v___y_943_, v___y_944_);
v___y_946_ = _res.v0;
v___y_947_ = _res.v1;
}
if (v___y_947_ == 0)
{
uint8_t v_tag_948_; 
v_tag_948_ = 0;
struct lean_results_1 _res = {v___y_946_, v_tag_948_};
return _res;
}
else
{
uint8_t v_tag_949_; 
v_tag_949_ = 1;
struct lean_results_1 _res = {v___y_946_, v_tag_949_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___redArg___boxed(lean_object* v_mvarId_950_, lean_object* v_x_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_){
_start:
{
lean_object* v_res_957_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___redArg(v_mvarId_950_, v_x_951_, v___y_952_, v___y_953_, v___y_954_, v___y_955_);
v_res_957_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_957_, 0, _res.v0);
}
lean_dec(v___y_955_);
lean_dec_ref(v___y_954_);
lean_dec(v___y_953_);
lean_dec_ref(v___y_952_);
return v_res_957_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2(lean_object* v_00_u03b1_958_, lean_object* v_mvarId_959_, lean_object* v_x_960_, lean_object* v___y_961_, lean_object* v___y_962_, lean_object* v___y_963_, lean_object* v___y_964_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___redArg(v_mvarId_959_, v_x_960_, v___y_961_, v___y_962_, v___y_963_, v___y_964_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___boxed(lean_object* v_00_u03b1_968_, lean_object* v_mvarId_969_, lean_object* v_x_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_){
_start:
{
lean_object* v_res_976_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2(v_00_u03b1_968_, v_mvarId_969_, v_x_970_, v___y_971_, v___y_972_, v___y_973_, v___y_974_);
v_res_976_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_976_, 0, _res.v0);
}
lean_dec(v___y_974_);
lean_dec_ref(v___y_973_);
lean_dec(v___y_972_);
lean_dec_ref(v___y_971_);
return v_res_976_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_splitSparseCasesOn___lam__1(lean_object* v___x_977_, lean_object* v___y_978_, lean_object* v___y_979_, lean_object* v___y_980_, lean_object* v___y_981_){
_start:
{
lean_object* v_toCold_983_; lean_object* v_options_984_; uint8_t v_hasTrace_985_; 
v_toCold_983_ = lean_ctor_get(v___y_980_, 0);
v_options_984_ = lean_ctor_get(v_toCold_983_, 2);
v_hasTrace_985_ = lean_ctor_get_uint8(v_options_984_, sizeof(void*)*1);
if (v_hasTrace_985_ == 0)
{
uint8_t v_tag_986_; lean_object* v___x_987_; 
lean_dec(v___x_977_);
v_tag_986_ = 0;
v___x_987_ = lean_box(v_hasTrace_985_);
struct lean_results_1 _res = {v___x_987_, v_tag_986_};
return _res;
}
else
{
lean_object* v_inheritedTraceOptions_988_; lean_object* v___x_989_; lean_object* v___x_990_; uint8_t v___x_991_; uint8_t v_tag_992_; lean_object* v___x_993_; 
v_inheritedTraceOptions_988_ = lean_ctor_get(v_toCold_983_, 11);
v___x_989_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__8));
v___x_990_ = l_Lean_Name_append(v___x_989_, v___x_977_);
v___x_991_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_988_, v_options_984_, v___x_990_);
lean_dec(v___x_990_);
v_tag_992_ = 0;
v___x_993_ = lean_box(v___x_991_);
struct lean_results_1 _res = {v___x_993_, v_tag_992_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___lam__1___boxed(lean_object* v___x_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_){
_start:
{
lean_object* v_res_1000_; 
{
struct lean_results_1 _res = l_Lean_Meta_splitSparseCasesOn___lam__1(v___x_994_, v___y_995_, v___y_996_, v___y_997_, v___y_998_);
v_res_1000_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1000_, 0, _res.v0);
}
lean_dec(v___y_998_);
lean_dec_ref(v___y_997_);
lean_dec(v___y_996_);
lean_dec_ref(v___y_995_);
return v_res_1000_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_splitSparseCasesOn_spec__1(lean_object* v_a_1001_, lean_object* v_a_1002_){
_start:
{
if (!lean_is_scalar(v_a_1001_))
{
lean_object* v_head_1004_; lean_object* v_tail_1005_; lean_object* v___x_1007_; uint8_t v_isShared_1008_; uint8_t v_isSharedCheck_1014_; 
v_head_1004_ = lean_ctor_get(v_a_1001_, 0);
v_tail_1005_ = lean_ctor_get(v_a_1001_, 1);
v_isSharedCheck_1014_ = !lean_is_exclusive(v_a_1001_);
if (v_isSharedCheck_1014_ == 0)
{
v___x_1007_ = v_a_1001_;
v_isShared_1008_ = v_isSharedCheck_1014_;
goto v_resetjp_1006_;
}
else
{
lean_inc(v_tail_1005_);
lean_inc(v_head_1004_);
lean_dec(v_a_1001_);
v___x_1007_ = lean_box(0);
v_isShared_1008_ = v_isSharedCheck_1014_;
goto v_resetjp_1006_;
}
v_resetjp_1006_:
{
lean_object* v___x_1009_; lean_object* v___x_1011_; 
v___x_1009_ = l_Lean_MessageData_ofExpr(v_head_1004_);
if (v_isShared_1008_ == 0)
{
lean_ctor_set(v___x_1007_, 1, v_a_1002_);
lean_ctor_set(v___x_1007_, 0, v___x_1009_);
v___x_1011_ = v___x_1007_;
goto v_reusejp_1010_;
}
else
{
lean_object* v_reuseFailAlloc_1013_; 
v_reuseFailAlloc_1013_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1013_, 0, v___x_1009_);
lean_ctor_set(v_reuseFailAlloc_1013_, 1, v_a_1002_);
v___x_1011_ = v_reuseFailAlloc_1013_;
goto v_reusejp_1010_;
}
v_reusejp_1010_:
{
v_a_1001_ = v_tail_1005_;
v_a_1002_ = v___x_1011_;
goto _start;
}
}
}
else
{
lean_object* v___x_1003_; 
v___x_1003_ = l_List_reverse___redArg(v_a_1002_);
return v___x_1003_;
}
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1016_; lean_object* v___x_1017_; 
v___x_1016_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__0));
v___x_1017_ = l_Lean_stringToMessageData(v___x_1016_);
return v___x_1017_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0(uint8_t v___y_1018_, lean_object* v_mvarId_1019_, lean_object* v___f_1020_, lean_object* v_val_1021_, lean_object* v___x_1022_, lean_object* v_fields_1023_, uint8_t v___x_1024_, lean_object* v_declName_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_){
_start:
{
lean_object* v___y_1032_; lean_object* v___y_1033_; lean_object* v___y_1034_; lean_object* v___y_1035_; lean_object* v___y_1036_; lean_object* v___y_1037_; lean_object* v___y_1048_; lean_object* v___y_1049_; lean_object* v___y_1050_; lean_object* v___y_1051_; 
if (v___y_1018_ == 0)
{
lean_dec(v_declName_1025_);
lean_dec_ref(v_fields_1023_);
lean_dec_ref(v_val_1021_);
return l_Lean_MVarId_modifyTargetEqLHS(v_mvarId_1019_, v___f_1020_, v___y_1026_, v___y_1027_, v___y_1028_, v___y_1029_);
}
else
{
lean_object* v___x_1075_; lean_object* v___x_1076_; uint8_t v___x_1077_; 
lean_dec_ref(v___f_1020_);
v___x_1075_ = lean_array_get_size(v_fields_1023_);
v___x_1076_ = lean_unsigned_to_nat(1u);
v___x_1077_ = lean_nat_dec_eq(v___x_1075_, v___x_1076_);
if (v___x_1077_ == 0)
{
lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___y_1084_; uint8_t v___y_1085_; 
v___x_1078_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1);
lean_inc_ref(v_fields_1023_);
v___x_1079_ = lean_array_to_list(v_fields_1023_);
v___x_1080_ = lean_box(0);
v___x_1081_ = l_List_mapTR_loop___at___00Lean_Meta_splitSparseCasesOn_spec__1(v___x_1079_, v___x_1080_);
v___x_1082_ = l_Lean_MessageData_ofList(v___x_1081_);
v___x_1083_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1083_, 0, v___x_1078_);
lean_ctor_set(v___x_1083_, 1, v___x_1082_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1083_, v___y_1026_, v___y_1027_, v___y_1028_, v___y_1029_);
v___y_1084_ = _res.v0;
v___y_1085_ = _res.v1;
}
if (v___y_1085_ == 0)
{
lean_dec(v___y_1084_);
v___y_1048_ = v___y_1026_;
v___y_1049_ = v___y_1027_;
v___y_1050_ = v___y_1028_;
v___y_1051_ = v___y_1029_;
goto v___jp_1047_;
}
else
{
uint8_t v_tag_1086_; 
lean_dec(v_declName_1025_);
lean_dec_ref(v_fields_1023_);
lean_dec_ref(v_val_1021_);
lean_dec(v_mvarId_1019_);
v_tag_1086_ = 1;
struct lean_results_1 _res = {v___y_1084_, v_tag_1086_};
return _res;
}
}
else
{
v___y_1048_ = v___y_1026_;
v___y_1049_ = v___y_1027_;
v___y_1050_ = v___y_1028_;
v___y_1051_ = v___y_1029_;
goto v___jp_1047_;
}
}
v___jp_1031_:
{
lean_object* v_arity_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; 
v_arity_1038_ = lean_ctor_get(v_val_1021_, 2);
lean_inc(v_arity_1038_);
lean_dec_ref(v_val_1021_);
v___x_1039_ = lean_unsigned_to_nat(0u);
v___x_1040_ = l_Array_toSubarray___redArg(v___y_1037_, v___x_1039_, v_arity_1038_);
v___x_1041_ = l_Subarray_copy___redArg(v___x_1040_);
v___x_1042_ = l_Lean_mkAppN(v___y_1035_, v___x_1041_);
lean_dec_ref(v___x_1041_);
v___x_1043_ = lean_array_get(v___x_1022_, v_fields_1023_, v___x_1039_);
lean_dec_ref(v_fields_1023_);
v___x_1044_ = l_Lean_Expr_app___override(v___x_1042_, v___x_1043_);
return l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq(v_mvarId_1019_, v___x_1044_, v___x_1024_, v___y_1032_, v___y_1033_, v___y_1036_, v___y_1034_);
}
v___jp_1047_:
{
lean_object* v___y_1052_; uint8_t v___y_1053_; 
{
struct lean_results_1 _res = l_Lean_Meta_getSparseCasesOnEq(v_declName_1025_, v___y_1048_, v___y_1049_, v___y_1050_, v___y_1051_);
v___y_1052_ = _res.v0;
v___y_1053_ = _res.v1;
}
if (v___y_1053_ == 0)
{
lean_object* v___y_1054_; uint8_t v___y_1055_; 
lean_inc(v_mvarId_1019_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_1019_, v___y_1048_, v___y_1049_, v___y_1050_, v___y_1051_);
v___y_1054_ = _res.v0;
v___y_1055_ = _res.v1;
}
if (v___y_1055_ == 0)
{
lean_object* v___y_1056_; uint8_t v___y_1057_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchEqHEqLHS_x3f(v___y_1054_, v___y_1048_, v___y_1049_, v___y_1050_, v___y_1051_);
v___y_1056_ = _res.v0;
v___y_1057_ = _res.v1;
}
if (v___y_1057_ == 0)
{
if (lean_obj_tag(v___y_1056_) == 1)
{
lean_object* v_val_1058_; lean_object* v_snd_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; uint8_t v___x_1063_; 
v_val_1058_ = lean_ctor_get(v___y_1056_, 0);
lean_inc(v_val_1058_);
lean_dec_ref_known(v___y_1056_, 1);
v_snd_1059_ = lean_ctor_get(v_val_1058_, 1);
lean_inc(v_snd_1059_);
lean_dec(v_val_1058_);
v___x_1060_ = l_Lean_Expr_getAppFn(v_snd_1059_);
v___x_1061_ = l_Lean_Expr_constLevels_x21(v___x_1060_);
lean_dec_ref(v___x_1060_);
v___x_1062_ = l_Lean_mkConst(v___y_1052_, v___x_1061_);
v___x_1063_ = l_Lean_Expr_isApp(v_snd_1059_);
if (v___x_1063_ == 0)
{
lean_object* v___x_1064_; 
lean_dec(v_snd_1059_);
v___x_1064_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__0));
v___y_1032_ = v___y_1048_;
v___y_1033_ = v___y_1049_;
v___y_1034_ = v___y_1051_;
v___y_1035_ = v___x_1062_;
v___y_1036_ = v___y_1050_;
v___y_1037_ = v___x_1064_;
goto v___jp_1031_;
}
else
{
lean_object* v___x_1065_; lean_object* v___x_1066_; 
v___x_1065_ = l_Lean_Expr_getAppNumArgs(v_snd_1059_);
v___x_1066_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1065_, v_snd_1059_);
lean_dec(v_snd_1059_);
lean_dec(v___x_1065_);
v___y_1032_ = v___y_1048_;
v___y_1033_ = v___y_1049_;
v___y_1034_ = v___y_1051_;
v___y_1035_ = v___x_1062_;
v___y_1036_ = v___y_1050_;
v___y_1037_ = v___x_1066_;
goto v___jp_1031_;
}
}
else
{
lean_object* v___x_1067_; 
lean_dec(v___y_1056_);
lean_dec(v___y_1052_);
lean_dec_ref(v_fields_1023_);
lean_dec_ref(v_val_1021_);
lean_dec(v_mvarId_1019_);
v___x_1067_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__15, &l_Lean_Meta_reduceSparseCasesOn___closed__15_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__15);
return l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1067_, v___y_1048_, v___y_1049_, v___y_1050_, v___y_1051_);
}
}
else
{
uint8_t v_tag_1070_; 
lean_dec(v___y_1052_);
lean_dec_ref(v_fields_1023_);
lean_dec_ref(v_val_1021_);
lean_dec(v_mvarId_1019_);
v_tag_1070_ = 1;
struct lean_results_1 _res = {v___y_1056_, v_tag_1070_};
return _res;
}
}
else
{
uint8_t v_tag_1071_; 
lean_dec(v___y_1052_);
lean_dec_ref(v_fields_1023_);
lean_dec_ref(v_val_1021_);
lean_dec(v_mvarId_1019_);
v_tag_1071_ = 1;
struct lean_results_1 _res = {v___y_1054_, v_tag_1071_};
return _res;
}
}
else
{
uint8_t v_tag_1072_; 
lean_dec_ref(v_fields_1023_);
lean_dec_ref(v_val_1021_);
lean_dec(v_mvarId_1019_);
v_tag_1072_ = 1;
struct lean_results_1 _res = {v___y_1052_, v_tag_1072_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___boxed(lean_object* v___y_1087_, lean_object* v_mvarId_1088_, lean_object* v___f_1089_, lean_object* v_val_1090_, lean_object* v___x_1091_, lean_object* v_fields_1092_, lean_object* v___x_1093_, lean_object* v_declName_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_){
_start:
{
uint8_t v___y_29340__boxed_1100_; uint8_t v___x_29344__boxed_1101_; lean_object* v_res_1102_; 
v___y_29340__boxed_1100_ = lean_unbox(v___y_1087_);
v___x_29344__boxed_1101_ = lean_unbox(v___x_1093_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0(v___y_29340__boxed_1100_, v_mvarId_1088_, v___f_1089_, v_val_1090_, v___x_1091_, v_fields_1092_, v___x_29344__boxed_1101_, v_declName_1094_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_);
v_res_1102_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1102_, 0, _res.v0);
}
lean_dec(v___y_1098_);
lean_dec_ref(v___y_1097_);
lean_dec(v___y_1096_);
lean_dec_ref(v___y_1095_);
lean_dec_ref(v___x_1091_);
return v_res_1102_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5(lean_object* v_declName_1103_, lean_object* v_val_1104_, uint8_t v___x_1105_, uint8_t v___x_1106_, size_t v_sz_1107_, size_t v_i_1108_, lean_object* v_bs_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_){
_start:
{
uint8_t v___x_1115_; 
v___x_1115_ = lean_usize_dec_lt(v_i_1108_, v_sz_1107_);
if (v___x_1115_ == 0)
{
uint8_t v_tag_1116_; 
lean_dec_ref(v_val_1104_);
lean_dec(v_declName_1103_);
v_tag_1116_ = 0;
struct lean_results_1 _res = {v_bs_1109_, v_tag_1116_};
return _res;
}
else
{
lean_object* v_v_1117_; lean_object* v_toInductionSubgoal_1118_; lean_object* v_ctorName_1119_; lean_object* v_mvarId_1120_; lean_object* v_fields_1121_; lean_object* v___f_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v_bs_x27_1125_; uint8_t v___y_1127_; 
v_v_1117_ = lean_array_uget_borrowed(v_bs_1109_, v_i_1108_);
v_toInductionSubgoal_1118_ = lean_ctor_get(v_v_1117_, 0);
v_ctorName_1119_ = lean_ctor_get(v_v_1117_, 1);
lean_inc(v_ctorName_1119_);
v_mvarId_1120_ = lean_ctor_get(v_toInductionSubgoal_1118_, 0);
lean_inc(v_mvarId_1120_);
v_fields_1121_ = lean_ctor_get(v_toInductionSubgoal_1118_, 1);
lean_inc_ref(v_fields_1121_);
v___f_1122_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__0));
v___x_1123_ = l_Lean_instInhabitedExpr;
v___x_1124_ = lean_unsigned_to_nat(0u);
v_bs_x27_1125_ = lean_array_uset(v_bs_1109_, v_i_1108_, v___x_1124_);
if (!lean_is_scalar(v_ctorName_1119_))
{
lean_dec_ref_known(v_ctorName_1119_, 1);
v___y_1127_ = v___x_1105_;
goto v___jp_1126_;
}
else
{
v___y_1127_ = v___x_1106_;
goto v___jp_1126_;
}
v___jp_1126_:
{
lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___y_1130_; lean_object* v___y_1131_; uint8_t v___y_1132_; 
v___x_1128_ = lean_box(v___y_1127_);
v___x_1129_ = lean_box(v___x_1105_);
lean_inc(v_declName_1103_);
lean_inc_ref(v_val_1104_);
lean_inc(v_mvarId_1120_);
v___y_1130_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___boxed), 13, 8);
lean_closure_set(v___y_1130_, 0, v___x_1128_);
lean_closure_set(v___y_1130_, 1, v_mvarId_1120_);
lean_closure_set(v___y_1130_, 2, v___f_1122_);
lean_closure_set(v___y_1130_, 3, v_val_1104_);
lean_closure_set(v___y_1130_, 4, v___x_1123_);
lean_closure_set(v___y_1130_, 5, v_fields_1121_);
lean_closure_set(v___y_1130_, 6, v___x_1129_);
lean_closure_set(v___y_1130_, 7, v_declName_1103_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___redArg(v_mvarId_1120_, v___y_1130_, v___y_1110_, v___y_1111_, v___y_1112_, v___y_1113_);
v___y_1131_ = _res.v0;
v___y_1132_ = _res.v1;
}
if (v___y_1132_ == 0)
{
size_t v___x_1133_; size_t v___x_1134_; lean_object* v___x_1135_; 
v___x_1133_ = ((size_t)1ULL);
v___x_1134_ = lean_usize_add(v_i_1108_, v___x_1133_);
v___x_1135_ = lean_array_uset(v_bs_x27_1125_, v_i_1108_, v___y_1131_);
v_i_1108_ = v___x_1134_;
v_bs_1109_ = v___x_1135_;
goto _start;
}
else
{
uint8_t v_tag_1138_; 
lean_dec_ref(v_bs_x27_1125_);
lean_dec_ref(v_val_1104_);
lean_dec(v_declName_1103_);
v_tag_1138_ = 1;
struct lean_results_1 _res = {v___y_1131_, v_tag_1138_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___boxed(lean_object* v_declName_1139_, lean_object* v_val_1140_, lean_object* v___x_1141_, lean_object* v___x_1142_, lean_object* v_sz_1143_, lean_object* v_i_1144_, lean_object* v_bs_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_){
_start:
{
uint8_t v___x_29496__boxed_1151_; uint8_t v___x_29497__boxed_1152_; size_t v_sz_boxed_1153_; size_t v_i_boxed_1154_; lean_object* v_res_1155_; 
v___x_29496__boxed_1151_ = lean_unbox(v___x_1141_);
v___x_29497__boxed_1152_ = lean_unbox(v___x_1142_);
v_sz_boxed_1153_ = lean_unbox_usize(v_sz_1143_);
lean_dec(v_sz_1143_);
v_i_boxed_1154_ = lean_unbox_usize(v_i_1144_);
lean_dec(v_i_1144_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5(v_declName_1139_, v_val_1140_, v___x_29496__boxed_1151_, v___x_29497__boxed_1152_, v_sz_boxed_1153_, v_i_boxed_1154_, v_bs_1145_, v___y_1146_, v___y_1147_, v___y_1148_, v___y_1149_);
v_res_1155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1155_, 0, _res.v0);
}
lean_dec(v___y_1149_);
lean_dec_ref(v___y_1148_);
lean_dec(v___y_1147_);
lean_dec_ref(v___y_1146_);
return v_res_1155_;
}
}
static lean_object* _init_l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2(void){
_start:
{
lean_object* v___x_1159_; lean_object* v___x_1160_; 
v___x_1159_ = ((lean_object*)(l_Lean_Meta_splitSparseCasesOn___lam__0___closed__1));
v___x_1160_ = l_Lean_stringToMessageData(v___x_1159_);
return v___x_1160_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_splitSparseCasesOn___lam__0(lean_object* v_val_1161_, lean_object* v___x_1162_, lean_object* v_xs_1163_, lean_object* v_mvarId_1164_, uint8_t v___x_1165_, lean_object* v_declName_1166_, uint8_t v_hasTrace_1167_, lean_object* v_____r_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_){
_start:
{
lean_object* v___y_1175_; lean_object* v___y_1176_; lean_object* v___y_1177_; lean_object* v___y_1178_; lean_object* v___y_1179_; lean_object* v___y_1180_; lean_object* v_majorPos_1192_; lean_object* v_arity_1193_; lean_object* v_insterestingCtors_1194_; lean_object* v___y_1196_; lean_object* v___y_1197_; lean_object* v___y_1198_; lean_object* v___y_1199_; lean_object* v___x_1208_; uint8_t v___x_1209_; 
v_majorPos_1192_ = lean_ctor_get(v_val_1161_, 1);
v_arity_1193_ = lean_ctor_get(v_val_1161_, 2);
v_insterestingCtors_1194_ = lean_ctor_get(v_val_1161_, 3);
v___x_1208_ = lean_array_get_size(v_xs_1163_);
v___x_1209_ = lean_nat_dec_lt(v___x_1208_, v_arity_1193_);
if (v___x_1209_ == 0)
{
v___y_1196_ = v___y_1169_;
v___y_1197_ = v___y_1170_;
v___y_1198_ = v___y_1171_;
v___y_1199_ = v___y_1172_;
goto v___jp_1195_;
}
else
{
lean_object* v___x_1210_; lean_object* v___y_1211_; uint8_t v___y_1212_; uint8_t v_tag_1213_; 
lean_dec(v_declName_1166_);
lean_dec(v_mvarId_1164_);
lean_dec_ref(v_val_1161_);
v___x_1210_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1, &l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1_once, _init_l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1210_, v___y_1169_, v___y_1170_, v___y_1171_, v___y_1172_);
v___y_1211_ = _res.v0;
v___y_1212_ = _res.v1;
}
v_tag_1213_ = 1;
struct lean_results_1 _res = {v___y_1211_, v_tag_1213_};
return _res;
}
v___jp_1174_:
{
lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v___y_1185_; uint8_t v___y_1186_; 
v___x_1181_ = lean_array_get_borrowed(v___x_1162_, v_xs_1163_, v___y_1175_);
lean_dec(v___y_1175_);
v___x_1182_ = l_Lean_Expr_fvarId_x21(v___x_1181_);
v___x_1183_ = ((lean_object*)(l_Lean_Meta_splitSparseCasesOn___lam__0___closed__0));
v___x_1184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1184_, 0, v___y_1176_);
{
struct lean_results_1 _res = l_Lean_MVarId_cases(v_mvarId_1164_, v___x_1182_, v___x_1183_, v___x_1165_, v___x_1184_, v___x_1165_, v___y_1177_, v___y_1178_, v___y_1179_, v___y_1180_);
v___y_1185_ = _res.v0;
v___y_1186_ = _res.v1;
}
if (v___y_1186_ == 0)
{
size_t v_sz_1187_; size_t v___x_1188_; 
v_sz_1187_ = lean_array_size(v___y_1185_);
v___x_1188_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5(v_declName_1166_, v_val_1161_, v___x_1165_, v_hasTrace_1167_, v_sz_1187_, v___x_1188_, v___y_1185_, v___y_1177_, v___y_1178_, v___y_1179_, v___y_1180_);
}
else
{
uint8_t v_tag_1191_; 
lean_dec(v_declName_1166_);
lean_dec_ref(v_val_1161_);
v_tag_1191_ = 1;
struct lean_results_1 _res = {v___y_1185_, v_tag_1191_};
return _res;
}
}
v___jp_1195_:
{
lean_object* v___x_1200_; uint8_t v___x_1201_; 
v___x_1200_ = lean_array_get_borrowed(v___x_1162_, v_xs_1163_, v_majorPos_1192_);
v___x_1201_ = l_Lean_Expr_isFVar(v___x_1200_);
if (v___x_1201_ == 0)
{
lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___y_1205_; uint8_t v___y_1206_; uint8_t v_tag_1207_; 
lean_dec(v_declName_1166_);
lean_dec(v_mvarId_1164_);
lean_dec_ref(v_val_1161_);
v___x_1202_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2, &l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2_once, _init_l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2);
lean_inc(v___x_1200_);
v___x_1203_ = l_Lean_indentExpr(v___x_1200_);
v___x_1204_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1204_, 0, v___x_1202_);
lean_ctor_set(v___x_1204_, 1, v___x_1203_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1204_, v___y_1196_, v___y_1197_, v___y_1198_, v___y_1199_);
v___y_1205_ = _res.v0;
v___y_1206_ = _res.v1;
}
v_tag_1207_ = 1;
struct lean_results_1 _res = {v___y_1205_, v_tag_1207_};
return _res;
}
else
{
lean_inc_ref(v_insterestingCtors_1194_);
lean_inc(v_majorPos_1192_);
v___y_1175_ = v_majorPos_1192_;
v___y_1176_ = v_insterestingCtors_1194_;
v___y_1177_ = v___y_1196_;
v___y_1178_ = v___y_1197_;
v___y_1179_ = v___y_1198_;
v___y_1180_ = v___y_1199_;
goto v___jp_1174_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___lam__0___boxed(lean_object* v_val_1214_, lean_object* v___x_1215_, lean_object* v_xs_1216_, lean_object* v_mvarId_1217_, lean_object* v___x_1218_, lean_object* v_declName_1219_, lean_object* v_hasTrace_1220_, lean_object* v_____r_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_){
_start:
{
uint8_t v___x_29584__boxed_1227_; uint8_t v_hasTrace_boxed_1228_; lean_object* v_res_1229_; 
v___x_29584__boxed_1227_ = lean_unbox(v___x_1218_);
v_hasTrace_boxed_1228_ = lean_unbox(v_hasTrace_1220_);
{
struct lean_results_1 _res = l_Lean_Meta_splitSparseCasesOn___lam__0(v_val_1214_, v___x_1215_, v_xs_1216_, v_mvarId_1217_, v___x_29584__boxed_1227_, v_declName_1219_, v_hasTrace_boxed_1228_, v_____r_1221_, v___y_1222_, v___y_1223_, v___y_1224_, v___y_1225_);
v_res_1229_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1229_, 0, _res.v0);
}
lean_dec(v___y_1225_);
lean_dec_ref(v___y_1224_);
lean_dec(v___y_1223_);
lean_dec_ref(v___y_1222_);
lean_dec_ref(v_xs_1216_);
lean_dec_ref(v___x_1215_);
return v_res_1229_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4___lam__0(uint8_t v___y_1230_, lean_object* v_mvarId_1231_, lean_object* v___f_1232_, lean_object* v_val_1233_, lean_object* v___x_1234_, lean_object* v_fields_1235_, uint8_t v___x_1236_, lean_object* v_declName_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_, lean_object* v___y_1241_){
_start:
{
lean_object* v___y_1244_; lean_object* v___y_1245_; lean_object* v___y_1246_; lean_object* v___y_1247_; lean_object* v___y_1248_; lean_object* v___y_1249_; lean_object* v___y_1260_; lean_object* v___y_1261_; lean_object* v___y_1262_; lean_object* v___y_1263_; 
if (v___y_1230_ == 0)
{
lean_dec(v_declName_1237_);
lean_dec_ref(v_fields_1235_);
lean_dec_ref(v_val_1233_);
return l_Lean_MVarId_modifyTargetEqLHS(v_mvarId_1231_, v___f_1232_, v___y_1238_, v___y_1239_, v___y_1240_, v___y_1241_);
}
else
{
lean_object* v___x_1287_; lean_object* v___x_1288_; uint8_t v___x_1289_; 
lean_dec_ref(v___f_1232_);
v___x_1287_ = lean_array_get_size(v_fields_1235_);
v___x_1288_ = lean_unsigned_to_nat(1u);
v___x_1289_ = lean_nat_dec_eq(v___x_1287_, v___x_1288_);
if (v___x_1289_ == 0)
{
lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___y_1296_; uint8_t v___y_1297_; 
v___x_1290_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1);
lean_inc_ref(v_fields_1235_);
v___x_1291_ = lean_array_to_list(v_fields_1235_);
v___x_1292_ = lean_box(0);
v___x_1293_ = l_List_mapTR_loop___at___00Lean_Meta_splitSparseCasesOn_spec__1(v___x_1291_, v___x_1292_);
v___x_1294_ = l_Lean_MessageData_ofList(v___x_1293_);
v___x_1295_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1295_, 0, v___x_1290_);
lean_ctor_set(v___x_1295_, 1, v___x_1294_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1295_, v___y_1238_, v___y_1239_, v___y_1240_, v___y_1241_);
v___y_1296_ = _res.v0;
v___y_1297_ = _res.v1;
}
if (v___y_1297_ == 0)
{
lean_dec(v___y_1296_);
v___y_1260_ = v___y_1238_;
v___y_1261_ = v___y_1239_;
v___y_1262_ = v___y_1240_;
v___y_1263_ = v___y_1241_;
goto v___jp_1259_;
}
else
{
uint8_t v_tag_1298_; 
lean_dec(v_declName_1237_);
lean_dec_ref(v_fields_1235_);
lean_dec_ref(v_val_1233_);
lean_dec(v_mvarId_1231_);
v_tag_1298_ = 1;
struct lean_results_1 _res = {v___y_1296_, v_tag_1298_};
return _res;
}
}
else
{
v___y_1260_ = v___y_1238_;
v___y_1261_ = v___y_1239_;
v___y_1262_ = v___y_1240_;
v___y_1263_ = v___y_1241_;
goto v___jp_1259_;
}
}
v___jp_1243_:
{
lean_object* v_arity_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; 
v_arity_1250_ = lean_ctor_get(v_val_1233_, 2);
lean_inc(v_arity_1250_);
lean_dec_ref(v_val_1233_);
v___x_1251_ = lean_unsigned_to_nat(0u);
v___x_1252_ = l_Array_toSubarray___redArg(v___y_1249_, v___x_1251_, v_arity_1250_);
v___x_1253_ = l_Subarray_copy___redArg(v___x_1252_);
v___x_1254_ = l_Lean_mkAppN(v___y_1246_, v___x_1253_);
lean_dec_ref(v___x_1253_);
v___x_1255_ = lean_array_get(v___x_1234_, v_fields_1235_, v___x_1251_);
lean_dec_ref(v_fields_1235_);
v___x_1256_ = l_Lean_Expr_app___override(v___x_1254_, v___x_1255_);
return l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq(v_mvarId_1231_, v___x_1256_, v___x_1236_, v___y_1245_, v___y_1247_, v___y_1248_, v___y_1244_);
}
v___jp_1259_:
{
lean_object* v___y_1264_; uint8_t v___y_1265_; 
{
struct lean_results_1 _res = l_Lean_Meta_getSparseCasesOnEq(v_declName_1237_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1263_);
v___y_1264_ = _res.v0;
v___y_1265_ = _res.v1;
}
if (v___y_1265_ == 0)
{
lean_object* v___y_1266_; uint8_t v___y_1267_; 
lean_inc(v_mvarId_1231_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_1231_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1263_);
v___y_1266_ = _res.v0;
v___y_1267_ = _res.v1;
}
if (v___y_1267_ == 0)
{
lean_object* v___y_1268_; uint8_t v___y_1269_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchEqHEqLHS_x3f(v___y_1266_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1263_);
v___y_1268_ = _res.v0;
v___y_1269_ = _res.v1;
}
if (v___y_1269_ == 0)
{
if (lean_obj_tag(v___y_1268_) == 1)
{
lean_object* v_val_1270_; lean_object* v_snd_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; uint8_t v___x_1275_; 
v_val_1270_ = lean_ctor_get(v___y_1268_, 0);
lean_inc(v_val_1270_);
lean_dec_ref_known(v___y_1268_, 1);
v_snd_1271_ = lean_ctor_get(v_val_1270_, 1);
lean_inc(v_snd_1271_);
lean_dec(v_val_1270_);
v___x_1272_ = l_Lean_Expr_getAppFn(v_snd_1271_);
v___x_1273_ = l_Lean_Expr_constLevels_x21(v___x_1272_);
lean_dec_ref(v___x_1272_);
v___x_1274_ = l_Lean_mkConst(v___y_1264_, v___x_1273_);
v___x_1275_ = l_Lean_Expr_isApp(v_snd_1271_);
if (v___x_1275_ == 0)
{
lean_object* v___x_1276_; 
lean_dec(v_snd_1271_);
v___x_1276_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__0));
v___y_1244_ = v___y_1263_;
v___y_1245_ = v___y_1260_;
v___y_1246_ = v___x_1274_;
v___y_1247_ = v___y_1261_;
v___y_1248_ = v___y_1262_;
v___y_1249_ = v___x_1276_;
goto v___jp_1243_;
}
else
{
lean_object* v___x_1277_; lean_object* v___x_1278_; 
v___x_1277_ = l_Lean_Expr_getAppNumArgs(v_snd_1271_);
v___x_1278_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1277_, v_snd_1271_);
lean_dec(v_snd_1271_);
lean_dec(v___x_1277_);
v___y_1244_ = v___y_1263_;
v___y_1245_ = v___y_1260_;
v___y_1246_ = v___x_1274_;
v___y_1247_ = v___y_1261_;
v___y_1248_ = v___y_1262_;
v___y_1249_ = v___x_1278_;
goto v___jp_1243_;
}
}
else
{
lean_object* v___x_1279_; 
lean_dec(v___y_1268_);
lean_dec(v___y_1264_);
lean_dec_ref(v_fields_1235_);
lean_dec_ref(v_val_1233_);
lean_dec(v_mvarId_1231_);
v___x_1279_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__15, &l_Lean_Meta_reduceSparseCasesOn___closed__15_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__15);
return l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1279_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1263_);
}
}
else
{
uint8_t v_tag_1282_; 
lean_dec(v___y_1264_);
lean_dec_ref(v_fields_1235_);
lean_dec_ref(v_val_1233_);
lean_dec(v_mvarId_1231_);
v_tag_1282_ = 1;
struct lean_results_1 _res = {v___y_1268_, v_tag_1282_};
return _res;
}
}
else
{
uint8_t v_tag_1283_; 
lean_dec(v___y_1264_);
lean_dec_ref(v_fields_1235_);
lean_dec_ref(v_val_1233_);
lean_dec(v_mvarId_1231_);
v_tag_1283_ = 1;
struct lean_results_1 _res = {v___y_1266_, v_tag_1283_};
return _res;
}
}
else
{
uint8_t v_tag_1284_; 
lean_dec_ref(v_fields_1235_);
lean_dec_ref(v_val_1233_);
lean_dec(v_mvarId_1231_);
v_tag_1284_ = 1;
struct lean_results_1 _res = {v___y_1264_, v_tag_1284_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4___lam__0___boxed(lean_object* v___y_1299_, lean_object* v_mvarId_1300_, lean_object* v___f_1301_, lean_object* v_val_1302_, lean_object* v___x_1303_, lean_object* v_fields_1304_, lean_object* v___x_1305_, lean_object* v_declName_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_){
_start:
{
uint8_t v___y_29715__boxed_1312_; uint8_t v___x_29719__boxed_1313_; lean_object* v_res_1314_; 
v___y_29715__boxed_1312_ = lean_unbox(v___y_1299_);
v___x_29719__boxed_1313_ = lean_unbox(v___x_1305_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4___lam__0(v___y_29715__boxed_1312_, v_mvarId_1300_, v___f_1301_, v_val_1302_, v___x_1303_, v_fields_1304_, v___x_29719__boxed_1313_, v_declName_1306_, v___y_1307_, v___y_1308_, v___y_1309_, v___y_1310_);
v_res_1314_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1314_, 0, _res.v0);
}
lean_dec(v___y_1310_);
lean_dec_ref(v___y_1309_);
lean_dec(v___y_1308_);
lean_dec_ref(v___y_1307_);
lean_dec_ref(v___x_1303_);
return v_res_1314_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4(lean_object* v_declName_1315_, lean_object* v_val_1316_, uint8_t v___x_1317_, size_t v_sz_1318_, size_t v_i_1319_, lean_object* v_bs_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_){
_start:
{
uint8_t v___x_1326_; 
v___x_1326_ = lean_usize_dec_lt(v_i_1319_, v_sz_1318_);
if (v___x_1326_ == 0)
{
uint8_t v_tag_1327_; 
lean_dec_ref(v_val_1316_);
lean_dec(v_declName_1315_);
v_tag_1327_ = 0;
struct lean_results_1 _res = {v_bs_1320_, v_tag_1327_};
return _res;
}
else
{
lean_object* v_v_1328_; lean_object* v_toInductionSubgoal_1329_; lean_object* v_ctorName_1330_; lean_object* v_mvarId_1331_; lean_object* v_fields_1332_; lean_object* v___f_1333_; lean_object* v___x_1334_; uint8_t v___x_1335_; lean_object* v___x_1336_; lean_object* v_bs_x27_1337_; uint8_t v___y_1339_; 
v_v_1328_ = lean_array_uget_borrowed(v_bs_1320_, v_i_1319_);
v_toInductionSubgoal_1329_ = lean_ctor_get(v_v_1328_, 0);
v_ctorName_1330_ = lean_ctor_get(v_v_1328_, 1);
lean_inc(v_ctorName_1330_);
v_mvarId_1331_ = lean_ctor_get(v_toInductionSubgoal_1329_, 0);
lean_inc(v_mvarId_1331_);
v_fields_1332_ = lean_ctor_get(v_toInductionSubgoal_1329_, 1);
lean_inc_ref(v_fields_1332_);
v___f_1333_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__0));
v___x_1334_ = l_Lean_instInhabitedExpr;
v___x_1335_ = 0;
v___x_1336_ = lean_unsigned_to_nat(0u);
v_bs_x27_1337_ = lean_array_uset(v_bs_1320_, v_i_1319_, v___x_1336_);
if (!lean_is_scalar(v_ctorName_1330_))
{
lean_dec_ref_known(v_ctorName_1330_, 1);
v___y_1339_ = v___x_1335_;
goto v___jp_1338_;
}
else
{
v___y_1339_ = v___x_1317_;
goto v___jp_1338_;
}
v___jp_1338_:
{
lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___y_1342_; lean_object* v___y_1343_; uint8_t v___y_1344_; 
v___x_1340_ = lean_box(v___y_1339_);
v___x_1341_ = lean_box(v___x_1335_);
lean_inc(v_declName_1315_);
lean_inc_ref(v_val_1316_);
lean_inc(v_mvarId_1331_);
v___y_1342_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4___lam__0___boxed), 13, 8);
lean_closure_set(v___y_1342_, 0, v___x_1340_);
lean_closure_set(v___y_1342_, 1, v_mvarId_1331_);
lean_closure_set(v___y_1342_, 2, v___f_1333_);
lean_closure_set(v___y_1342_, 3, v_val_1316_);
lean_closure_set(v___y_1342_, 4, v___x_1334_);
lean_closure_set(v___y_1342_, 5, v_fields_1332_);
lean_closure_set(v___y_1342_, 6, v___x_1341_);
lean_closure_set(v___y_1342_, 7, v_declName_1315_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___redArg(v_mvarId_1331_, v___y_1342_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_);
v___y_1343_ = _res.v0;
v___y_1344_ = _res.v1;
}
if (v___y_1344_ == 0)
{
size_t v___x_1345_; size_t v___x_1346_; lean_object* v___x_1347_; 
v___x_1345_ = ((size_t)1ULL);
v___x_1346_ = lean_usize_add(v_i_1319_, v___x_1345_);
v___x_1347_ = lean_array_uset(v_bs_x27_1337_, v_i_1319_, v___y_1343_);
v_i_1319_ = v___x_1346_;
v_bs_1320_ = v___x_1347_;
goto _start;
}
else
{
uint8_t v_tag_1350_; 
lean_dec_ref(v_bs_x27_1337_);
lean_dec_ref(v_val_1316_);
lean_dec(v_declName_1315_);
v_tag_1350_ = 1;
struct lean_results_1 _res = {v___y_1343_, v_tag_1350_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4___boxed(lean_object* v_declName_1351_, lean_object* v_val_1352_, lean_object* v___x_1353_, lean_object* v_sz_1354_, lean_object* v_i_1355_, lean_object* v_bs_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_){
_start:
{
uint8_t v___x_29871__boxed_1362_; size_t v_sz_boxed_1363_; size_t v_i_boxed_1364_; lean_object* v_res_1365_; 
v___x_29871__boxed_1362_ = lean_unbox(v___x_1353_);
v_sz_boxed_1363_ = lean_unbox_usize(v_sz_1354_);
lean_dec(v_sz_1354_);
v_i_boxed_1364_ = lean_unbox_usize(v_i_1355_);
lean_dec(v_i_1355_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4(v_declName_1351_, v_val_1352_, v___x_29871__boxed_1362_, v_sz_boxed_1363_, v_i_boxed_1364_, v_bs_1356_, v___y_1357_, v___y_1358_, v___y_1359_, v___y_1360_);
v_res_1365_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1365_, 0, _res.v0);
}
lean_dec(v___y_1360_);
lean_dec_ref(v___y_1359_);
lean_dec(v___y_1358_);
lean_dec_ref(v___y_1357_);
return v_res_1365_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_splitSparseCasesOn___lam__2(lean_object* v_val_1366_, lean_object* v___x_1367_, lean_object* v_xs_1368_, lean_object* v_mvarId_1369_, lean_object* v_declName_1370_, uint8_t v___x_1371_, lean_object* v_____r_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_){
_start:
{
lean_object* v___y_1379_; lean_object* v___y_1380_; lean_object* v___y_1381_; lean_object* v___y_1382_; lean_object* v___y_1383_; lean_object* v___y_1384_; lean_object* v_majorPos_1397_; lean_object* v_arity_1398_; lean_object* v_insterestingCtors_1399_; lean_object* v___y_1401_; lean_object* v___y_1402_; lean_object* v___y_1403_; lean_object* v___y_1404_; lean_object* v___x_1413_; uint8_t v___x_1414_; 
v_majorPos_1397_ = lean_ctor_get(v_val_1366_, 1);
v_arity_1398_ = lean_ctor_get(v_val_1366_, 2);
v_insterestingCtors_1399_ = lean_ctor_get(v_val_1366_, 3);
v___x_1413_ = lean_array_get_size(v_xs_1368_);
v___x_1414_ = lean_nat_dec_lt(v___x_1413_, v_arity_1398_);
if (v___x_1414_ == 0)
{
v___y_1401_ = v___y_1373_;
v___y_1402_ = v___y_1374_;
v___y_1403_ = v___y_1375_;
v___y_1404_ = v___y_1376_;
goto v___jp_1400_;
}
else
{
lean_object* v___x_1415_; lean_object* v___y_1416_; uint8_t v___y_1417_; uint8_t v_tag_1418_; 
lean_dec(v_declName_1370_);
lean_dec(v_mvarId_1369_);
lean_dec_ref(v_val_1366_);
v___x_1415_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1, &l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1_once, _init_l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1415_, v___y_1373_, v___y_1374_, v___y_1375_, v___y_1376_);
v___y_1416_ = _res.v0;
v___y_1417_ = _res.v1;
}
v_tag_1418_ = 1;
struct lean_results_1 _res = {v___y_1416_, v_tag_1418_};
return _res;
}
v___jp_1378_:
{
lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; uint8_t v___x_1388_; lean_object* v___x_1389_; lean_object* v___y_1390_; uint8_t v___y_1391_; 
v___x_1385_ = lean_array_get_borrowed(v___x_1367_, v_xs_1368_, v___y_1379_);
lean_dec(v___y_1379_);
v___x_1386_ = l_Lean_Expr_fvarId_x21(v___x_1385_);
v___x_1387_ = ((lean_object*)(l_Lean_Meta_splitSparseCasesOn___lam__0___closed__0));
v___x_1388_ = 0;
v___x_1389_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1389_, 0, v___y_1380_);
{
struct lean_results_1 _res = l_Lean_MVarId_cases(v_mvarId_1369_, v___x_1386_, v___x_1387_, v___x_1388_, v___x_1389_, v___x_1388_, v___y_1381_, v___y_1382_, v___y_1383_, v___y_1384_);
v___y_1390_ = _res.v0;
v___y_1391_ = _res.v1;
}
if (v___y_1391_ == 0)
{
size_t v_sz_1392_; size_t v___x_1393_; 
v_sz_1392_ = lean_array_size(v___y_1390_);
v___x_1393_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4(v_declName_1370_, v_val_1366_, v___x_1371_, v_sz_1392_, v___x_1393_, v___y_1390_, v___y_1381_, v___y_1382_, v___y_1383_, v___y_1384_);
}
else
{
uint8_t v_tag_1396_; 
lean_dec(v_declName_1370_);
lean_dec_ref(v_val_1366_);
v_tag_1396_ = 1;
struct lean_results_1 _res = {v___y_1390_, v_tag_1396_};
return _res;
}
}
v___jp_1400_:
{
lean_object* v___x_1405_; uint8_t v___x_1406_; 
v___x_1405_ = lean_array_get_borrowed(v___x_1367_, v_xs_1368_, v_majorPos_1397_);
v___x_1406_ = l_Lean_Expr_isFVar(v___x_1405_);
if (v___x_1406_ == 0)
{
lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___y_1410_; uint8_t v___y_1411_; uint8_t v_tag_1412_; 
lean_dec(v_declName_1370_);
lean_dec(v_mvarId_1369_);
lean_dec_ref(v_val_1366_);
v___x_1407_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2, &l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2_once, _init_l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2);
lean_inc(v___x_1405_);
v___x_1408_ = l_Lean_indentExpr(v___x_1405_);
v___x_1409_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1409_, 0, v___x_1407_);
lean_ctor_set(v___x_1409_, 1, v___x_1408_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1409_, v___y_1401_, v___y_1402_, v___y_1403_, v___y_1404_);
v___y_1410_ = _res.v0;
v___y_1411_ = _res.v1;
}
v_tag_1412_ = 1;
struct lean_results_1 _res = {v___y_1410_, v_tag_1412_};
return _res;
}
else
{
lean_inc_ref(v_insterestingCtors_1399_);
lean_inc(v_majorPos_1397_);
v___y_1379_ = v_majorPos_1397_;
v___y_1380_ = v_insterestingCtors_1399_;
v___y_1381_ = v___y_1401_;
v___y_1382_ = v___y_1402_;
v___y_1383_ = v___y_1403_;
v___y_1384_ = v___y_1404_;
goto v___jp_1378_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___lam__2___boxed(lean_object* v_val_1419_, lean_object* v___x_1420_, lean_object* v_xs_1421_, lean_object* v_mvarId_1422_, lean_object* v_declName_1423_, lean_object* v___x_1424_, lean_object* v_____r_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_){
_start:
{
uint8_t v___x_29954__boxed_1431_; lean_object* v_res_1432_; 
v___x_29954__boxed_1431_ = lean_unbox(v___x_1424_);
{
struct lean_results_1 _res = l_Lean_Meta_splitSparseCasesOn___lam__2(v_val_1419_, v___x_1420_, v_xs_1421_, v_mvarId_1422_, v_declName_1423_, v___x_29954__boxed_1431_, v_____r_1425_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_);
v_res_1432_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1432_, 0, _res.v0);
}
lean_dec(v___y_1429_);
lean_dec_ref(v___y_1428_);
lean_dec(v___y_1427_);
lean_dec_ref(v___y_1426_);
lean_dec_ref(v_xs_1421_);
lean_dec_ref(v___x_1420_);
return v_res_1432_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3___lam__0(uint8_t v___y_1433_, lean_object* v_mvarId_1434_, lean_object* v___f_1435_, lean_object* v_val_1436_, lean_object* v___x_1437_, lean_object* v_fields_1438_, uint8_t v___x_1439_, lean_object* v_declName_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_){
_start:
{
lean_object* v___y_1447_; lean_object* v___y_1448_; lean_object* v___y_1449_; lean_object* v___y_1450_; lean_object* v___y_1451_; lean_object* v___y_1452_; lean_object* v___y_1463_; lean_object* v___y_1464_; lean_object* v___y_1465_; lean_object* v___y_1466_; 
if (v___y_1433_ == 0)
{
lean_dec(v_declName_1440_);
lean_dec_ref(v_fields_1438_);
lean_dec_ref(v_val_1436_);
return l_Lean_MVarId_modifyTargetEqLHS(v_mvarId_1434_, v___f_1435_, v___y_1441_, v___y_1442_, v___y_1443_, v___y_1444_);
}
else
{
lean_object* v___x_1490_; lean_object* v___x_1491_; uint8_t v___x_1492_; 
lean_dec_ref(v___f_1435_);
v___x_1490_ = lean_array_get_size(v_fields_1438_);
v___x_1491_ = lean_unsigned_to_nat(1u);
v___x_1492_ = lean_nat_dec_eq(v___x_1490_, v___x_1491_);
if (v___x_1492_ == 0)
{
lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; lean_object* v___y_1499_; uint8_t v___y_1500_; 
v___x_1493_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1);
lean_inc_ref(v_fields_1438_);
v___x_1494_ = lean_array_to_list(v_fields_1438_);
v___x_1495_ = lean_box(0);
v___x_1496_ = l_List_mapTR_loop___at___00Lean_Meta_splitSparseCasesOn_spec__1(v___x_1494_, v___x_1495_);
v___x_1497_ = l_Lean_MessageData_ofList(v___x_1496_);
v___x_1498_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1498_, 0, v___x_1493_);
lean_ctor_set(v___x_1498_, 1, v___x_1497_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1498_, v___y_1441_, v___y_1442_, v___y_1443_, v___y_1444_);
v___y_1499_ = _res.v0;
v___y_1500_ = _res.v1;
}
if (v___y_1500_ == 0)
{
lean_dec(v___y_1499_);
v___y_1463_ = v___y_1441_;
v___y_1464_ = v___y_1442_;
v___y_1465_ = v___y_1443_;
v___y_1466_ = v___y_1444_;
goto v___jp_1462_;
}
else
{
uint8_t v_tag_1501_; 
lean_dec(v_declName_1440_);
lean_dec_ref(v_fields_1438_);
lean_dec_ref(v_val_1436_);
lean_dec(v_mvarId_1434_);
v_tag_1501_ = 1;
struct lean_results_1 _res = {v___y_1499_, v_tag_1501_};
return _res;
}
}
else
{
v___y_1463_ = v___y_1441_;
v___y_1464_ = v___y_1442_;
v___y_1465_ = v___y_1443_;
v___y_1466_ = v___y_1444_;
goto v___jp_1462_;
}
}
v___jp_1446_:
{
lean_object* v_arity_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; 
v_arity_1453_ = lean_ctor_get(v_val_1436_, 2);
lean_inc(v_arity_1453_);
lean_dec_ref(v_val_1436_);
v___x_1454_ = lean_unsigned_to_nat(0u);
v___x_1455_ = l_Array_toSubarray___redArg(v___y_1452_, v___x_1454_, v_arity_1453_);
v___x_1456_ = l_Subarray_copy___redArg(v___x_1455_);
v___x_1457_ = l_Lean_mkAppN(v___y_1450_, v___x_1456_);
lean_dec_ref(v___x_1456_);
v___x_1458_ = lean_array_get(v___x_1437_, v_fields_1438_, v___x_1454_);
lean_dec_ref(v_fields_1438_);
v___x_1459_ = l_Lean_Expr_app___override(v___x_1457_, v___x_1458_);
return l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq(v_mvarId_1434_, v___x_1459_, v___x_1439_, v___y_1447_, v___y_1451_, v___y_1448_, v___y_1449_);
}
v___jp_1462_:
{
lean_object* v___y_1467_; uint8_t v___y_1468_; 
{
struct lean_results_1 _res = l_Lean_Meta_getSparseCasesOnEq(v_declName_1440_, v___y_1463_, v___y_1464_, v___y_1465_, v___y_1466_);
v___y_1467_ = _res.v0;
v___y_1468_ = _res.v1;
}
if (v___y_1468_ == 0)
{
lean_object* v___y_1469_; uint8_t v___y_1470_; 
lean_inc(v_mvarId_1434_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_1434_, v___y_1463_, v___y_1464_, v___y_1465_, v___y_1466_);
v___y_1469_ = _res.v0;
v___y_1470_ = _res.v1;
}
if (v___y_1470_ == 0)
{
lean_object* v___y_1471_; uint8_t v___y_1472_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchEqHEqLHS_x3f(v___y_1469_, v___y_1463_, v___y_1464_, v___y_1465_, v___y_1466_);
v___y_1471_ = _res.v0;
v___y_1472_ = _res.v1;
}
if (v___y_1472_ == 0)
{
if (lean_obj_tag(v___y_1471_) == 1)
{
lean_object* v_val_1473_; lean_object* v_snd_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; uint8_t v___x_1478_; 
v_val_1473_ = lean_ctor_get(v___y_1471_, 0);
lean_inc(v_val_1473_);
lean_dec_ref_known(v___y_1471_, 1);
v_snd_1474_ = lean_ctor_get(v_val_1473_, 1);
lean_inc(v_snd_1474_);
lean_dec(v_val_1473_);
v___x_1475_ = l_Lean_Expr_getAppFn(v_snd_1474_);
v___x_1476_ = l_Lean_Expr_constLevels_x21(v___x_1475_);
lean_dec_ref(v___x_1475_);
v___x_1477_ = l_Lean_mkConst(v___y_1467_, v___x_1476_);
v___x_1478_ = l_Lean_Expr_isApp(v_snd_1474_);
if (v___x_1478_ == 0)
{
lean_object* v___x_1479_; 
lean_dec(v_snd_1474_);
v___x_1479_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__0));
v___y_1447_ = v___y_1463_;
v___y_1448_ = v___y_1465_;
v___y_1449_ = v___y_1466_;
v___y_1450_ = v___x_1477_;
v___y_1451_ = v___y_1464_;
v___y_1452_ = v___x_1479_;
goto v___jp_1446_;
}
else
{
lean_object* v___x_1480_; lean_object* v___x_1481_; 
v___x_1480_ = l_Lean_Expr_getAppNumArgs(v_snd_1474_);
v___x_1481_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1480_, v_snd_1474_);
lean_dec(v_snd_1474_);
lean_dec(v___x_1480_);
v___y_1447_ = v___y_1463_;
v___y_1448_ = v___y_1465_;
v___y_1449_ = v___y_1466_;
v___y_1450_ = v___x_1477_;
v___y_1451_ = v___y_1464_;
v___y_1452_ = v___x_1481_;
goto v___jp_1446_;
}
}
else
{
lean_object* v___x_1482_; 
lean_dec(v___y_1471_);
lean_dec(v___y_1467_);
lean_dec_ref(v_fields_1438_);
lean_dec_ref(v_val_1436_);
lean_dec(v_mvarId_1434_);
v___x_1482_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__15, &l_Lean_Meta_reduceSparseCasesOn___closed__15_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__15);
return l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1482_, v___y_1463_, v___y_1464_, v___y_1465_, v___y_1466_);
}
}
else
{
uint8_t v_tag_1485_; 
lean_dec(v___y_1467_);
lean_dec_ref(v_fields_1438_);
lean_dec_ref(v_val_1436_);
lean_dec(v_mvarId_1434_);
v_tag_1485_ = 1;
struct lean_results_1 _res = {v___y_1471_, v_tag_1485_};
return _res;
}
}
else
{
uint8_t v_tag_1486_; 
lean_dec(v___y_1467_);
lean_dec_ref(v_fields_1438_);
lean_dec_ref(v_val_1436_);
lean_dec(v_mvarId_1434_);
v_tag_1486_ = 1;
struct lean_results_1 _res = {v___y_1469_, v_tag_1486_};
return _res;
}
}
else
{
uint8_t v_tag_1487_; 
lean_dec_ref(v_fields_1438_);
lean_dec_ref(v_val_1436_);
lean_dec(v_mvarId_1434_);
v_tag_1487_ = 1;
struct lean_results_1 _res = {v___y_1467_, v_tag_1487_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3___lam__0___boxed(lean_object* v___y_1502_, lean_object* v_mvarId_1503_, lean_object* v___f_1504_, lean_object* v_val_1505_, lean_object* v___x_1506_, lean_object* v_fields_1507_, lean_object* v___x_1508_, lean_object* v_declName_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_){
_start:
{
uint8_t v___y_30084__boxed_1515_; uint8_t v___x_30088__boxed_1516_; lean_object* v_res_1517_; 
v___y_30084__boxed_1515_ = lean_unbox(v___y_1502_);
v___x_30088__boxed_1516_ = lean_unbox(v___x_1508_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3___lam__0(v___y_30084__boxed_1515_, v_mvarId_1503_, v___f_1504_, v_val_1505_, v___x_1506_, v_fields_1507_, v___x_30088__boxed_1516_, v_declName_1509_, v___y_1510_, v___y_1511_, v___y_1512_, v___y_1513_);
v_res_1517_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1517_, 0, _res.v0);
}
lean_dec(v___y_1513_);
lean_dec_ref(v___y_1512_);
lean_dec(v___y_1511_);
lean_dec_ref(v___y_1510_);
lean_dec_ref(v___x_1506_);
return v_res_1517_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3(lean_object* v_declName_1518_, lean_object* v_val_1519_, uint8_t v___x_1520_, size_t v_sz_1521_, size_t v_i_1522_, lean_object* v_bs_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_){
_start:
{
uint8_t v___x_1529_; 
v___x_1529_ = lean_usize_dec_lt(v_i_1522_, v_sz_1521_);
if (v___x_1529_ == 0)
{
uint8_t v_tag_1530_; 
lean_dec_ref(v_val_1519_);
lean_dec(v_declName_1518_);
v_tag_1530_ = 0;
struct lean_results_1 _res = {v_bs_1523_, v_tag_1530_};
return _res;
}
else
{
lean_object* v_v_1531_; lean_object* v_toInductionSubgoal_1532_; lean_object* v_ctorName_1533_; lean_object* v_mvarId_1534_; lean_object* v_fields_1535_; lean_object* v___f_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; lean_object* v_bs_x27_1539_; uint8_t v___y_1541_; 
v_v_1531_ = lean_array_uget_borrowed(v_bs_1523_, v_i_1522_);
v_toInductionSubgoal_1532_ = lean_ctor_get(v_v_1531_, 0);
v_ctorName_1533_ = lean_ctor_get(v_v_1531_, 1);
lean_inc(v_ctorName_1533_);
v_mvarId_1534_ = lean_ctor_get(v_toInductionSubgoal_1532_, 0);
lean_inc(v_mvarId_1534_);
v_fields_1535_ = lean_ctor_get(v_toInductionSubgoal_1532_, 1);
lean_inc_ref(v_fields_1535_);
v___f_1536_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__0));
v___x_1537_ = l_Lean_instInhabitedExpr;
v___x_1538_ = lean_unsigned_to_nat(0u);
v_bs_x27_1539_ = lean_array_uset(v_bs_1523_, v_i_1522_, v___x_1538_);
if (!lean_is_scalar(v_ctorName_1533_))
{
lean_dec_ref_known(v_ctorName_1533_, 1);
v___y_1541_ = v___x_1520_;
goto v___jp_1540_;
}
else
{
v___y_1541_ = v___x_1529_;
goto v___jp_1540_;
}
v___jp_1540_:
{
lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___y_1544_; lean_object* v___y_1545_; uint8_t v___y_1546_; 
v___x_1542_ = lean_box(v___y_1541_);
v___x_1543_ = lean_box(v___x_1520_);
lean_inc(v_declName_1518_);
lean_inc_ref(v_val_1519_);
lean_inc(v_mvarId_1534_);
v___y_1544_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3___lam__0___boxed), 13, 8);
lean_closure_set(v___y_1544_, 0, v___x_1542_);
lean_closure_set(v___y_1544_, 1, v_mvarId_1534_);
lean_closure_set(v___y_1544_, 2, v___f_1536_);
lean_closure_set(v___y_1544_, 3, v_val_1519_);
lean_closure_set(v___y_1544_, 4, v___x_1537_);
lean_closure_set(v___y_1544_, 5, v_fields_1535_);
lean_closure_set(v___y_1544_, 6, v___x_1543_);
lean_closure_set(v___y_1544_, 7, v_declName_1518_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___redArg(v_mvarId_1534_, v___y_1544_, v___y_1524_, v___y_1525_, v___y_1526_, v___y_1527_);
v___y_1545_ = _res.v0;
v___y_1546_ = _res.v1;
}
if (v___y_1546_ == 0)
{
size_t v___x_1547_; size_t v___x_1548_; lean_object* v___x_1549_; 
v___x_1547_ = ((size_t)1ULL);
v___x_1548_ = lean_usize_add(v_i_1522_, v___x_1547_);
v___x_1549_ = lean_array_uset(v_bs_x27_1539_, v_i_1522_, v___y_1545_);
v_i_1522_ = v___x_1548_;
v_bs_1523_ = v___x_1549_;
goto _start;
}
else
{
uint8_t v_tag_1552_; 
lean_dec_ref(v_bs_x27_1539_);
lean_dec_ref(v_val_1519_);
lean_dec(v_declName_1518_);
v_tag_1552_ = 1;
struct lean_results_1 _res = {v___y_1545_, v_tag_1552_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3___boxed(lean_object* v_declName_1553_, lean_object* v_val_1554_, lean_object* v___x_1555_, lean_object* v_sz_1556_, lean_object* v_i_1557_, lean_object* v_bs_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_){
_start:
{
uint8_t v___x_30240__boxed_1564_; size_t v_sz_boxed_1565_; size_t v_i_boxed_1566_; lean_object* v_res_1567_; 
v___x_30240__boxed_1564_ = lean_unbox(v___x_1555_);
v_sz_boxed_1565_ = lean_unbox_usize(v_sz_1556_);
lean_dec(v_sz_1556_);
v_i_boxed_1566_ = lean_unbox_usize(v_i_1557_);
lean_dec(v_i_1557_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3(v_declName_1553_, v_val_1554_, v___x_30240__boxed_1564_, v_sz_boxed_1565_, v_i_boxed_1566_, v_bs_1558_, v___y_1559_, v___y_1560_, v___y_1561_, v___y_1562_);
v_res_1567_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1567_, 0, _res.v0);
}
lean_dec(v___y_1562_);
lean_dec_ref(v___y_1561_);
lean_dec(v___y_1560_);
lean_dec_ref(v___y_1559_);
return v_res_1567_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0(lean_object* v_cls_1570_, lean_object* v_msg_1571_, lean_object* v___y_1572_, lean_object* v___y_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_){
_start:
{
lean_object* v_ref_1577_; lean_object* v___y_1578_; uint8_t v___y_1579_; lean_object* v___x_1580_; lean_object* v_traceState_1581_; lean_object* v_env_1582_; lean_object* v_nextMacroScope_1583_; lean_object* v_ngen_1584_; lean_object* v_auxDeclNGen_1585_; lean_object* v_cache_1586_; lean_object* v_recordedDeps_1587_; lean_object* v_messages_1588_; lean_object* v_infoState_1589_; lean_object* v_snapshotTasks_1590_; lean_object* v___x_1592_; uint8_t v_isShared_1593_; uint8_t v_isSharedCheck_1618_; 
v_ref_1577_ = lean_ctor_get(v___y_1574_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3_spec__5(v_msg_1571_, v___y_1572_, v___y_1573_, v___y_1574_, v___y_1575_);
v___y_1578_ = _res.v0;
v___y_1579_ = _res.v1;
}
v___x_1580_ = lean_st_ref_take(v___y_1575_);
v_traceState_1581_ = lean_ctor_get(v___x_1580_, 4);
v_env_1582_ = lean_ctor_get(v___x_1580_, 0);
v_nextMacroScope_1583_ = lean_ctor_get(v___x_1580_, 1);
v_ngen_1584_ = lean_ctor_get(v___x_1580_, 2);
v_auxDeclNGen_1585_ = lean_ctor_get(v___x_1580_, 3);
v_cache_1586_ = lean_ctor_get(v___x_1580_, 5);
v_recordedDeps_1587_ = lean_ctor_get(v___x_1580_, 6);
v_messages_1588_ = lean_ctor_get(v___x_1580_, 7);
v_infoState_1589_ = lean_ctor_get(v___x_1580_, 8);
v_snapshotTasks_1590_ = lean_ctor_get(v___x_1580_, 9);
v_isSharedCheck_1618_ = !lean_is_exclusive(v___x_1580_);
if (v_isSharedCheck_1618_ == 0)
{
v___x_1592_ = v___x_1580_;
v_isShared_1593_ = v_isSharedCheck_1618_;
goto v_resetjp_1591_;
}
else
{
lean_inc(v_snapshotTasks_1590_);
lean_inc(v_infoState_1589_);
lean_inc(v_messages_1588_);
lean_inc(v_recordedDeps_1587_);
lean_inc(v_cache_1586_);
lean_inc(v_traceState_1581_);
lean_inc(v_auxDeclNGen_1585_);
lean_inc(v_ngen_1584_);
lean_inc(v_nextMacroScope_1583_);
lean_inc(v_env_1582_);
lean_dec(v___x_1580_);
v___x_1592_ = lean_box(0);
v_isShared_1593_ = v_isSharedCheck_1618_;
goto v_resetjp_1591_;
}
v_resetjp_1591_:
{
uint64_t v_tid_1594_; lean_object* v_traces_1595_; lean_object* v___x_1597_; uint8_t v_isShared_1598_; uint8_t v_isSharedCheck_1617_; 
v_tid_1594_ = lean_ctor_get_uint64(v_traceState_1581_, sizeof(void*)*1);
v_traces_1595_ = lean_ctor_get(v_traceState_1581_, 0);
v_isSharedCheck_1617_ = !lean_is_exclusive(v_traceState_1581_);
if (v_isSharedCheck_1617_ == 0)
{
v___x_1597_ = v_traceState_1581_;
v_isShared_1598_ = v_isSharedCheck_1617_;
goto v_resetjp_1596_;
}
else
{
lean_inc(v_traces_1595_);
lean_dec(v_traceState_1581_);
v___x_1597_ = lean_box(0);
v_isShared_1598_ = v_isSharedCheck_1617_;
goto v_resetjp_1596_;
}
v_resetjp_1596_:
{
lean_object* v___x_1599_; lean_object* v___x_1600_; double v___x_1601_; uint8_t v___x_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1610_; 
v___x_1599_ = lean_box(0);
v___x_1600_ = lean_box(0);
v___x_1601_ = lean_float_of_bits(0ULL);
v___x_1602_ = 0;
v___x_1603_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__6));
v___x_1604_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1604_, 0, v_cls_1570_);
lean_ctor_set(v___x_1604_, 1, v___x_1600_);
lean_ctor_set(v___x_1604_, 2, v___x_1603_);
lean_ctor_set_float(v___x_1604_, sizeof(void*)*3, v___x_1601_);
lean_ctor_set_float(v___x_1604_, sizeof(void*)*3 + 8, v___x_1601_);
lean_ctor_set_uint8(v___x_1604_, sizeof(void*)*3 + 16, v___x_1602_);
v___x_1605_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0___closed__0));
v___x_1606_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1606_, 0, v___x_1604_);
lean_ctor_set(v___x_1606_, 1, v___y_1578_);
lean_ctor_set(v___x_1606_, 2, v___x_1605_);
lean_inc(v_ref_1577_);
v___x_1607_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1607_, 0, v_ref_1577_);
lean_ctor_set(v___x_1607_, 1, v___x_1606_);
v___x_1608_ = l_Lean_PersistentArray_push___redArg(v_traces_1595_, v___x_1607_);
if (v_isShared_1598_ == 0)
{
lean_ctor_set(v___x_1597_, 0, v___x_1608_);
v___x_1610_ = v___x_1597_;
goto v_reusejp_1609_;
}
else
{
lean_object* v_reuseFailAlloc_1616_; 
v_reuseFailAlloc_1616_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1616_, 0, v___x_1608_);
lean_ctor_set_uint64(v_reuseFailAlloc_1616_, sizeof(void*)*1, v_tid_1594_);
v___x_1610_ = v_reuseFailAlloc_1616_;
goto v_reusejp_1609_;
}
v_reusejp_1609_:
{
lean_object* v___x_1612_; 
if (v_isShared_1593_ == 0)
{
lean_ctor_set(v___x_1592_, 4, v___x_1610_);
v___x_1612_ = v___x_1592_;
goto v_reusejp_1611_;
}
else
{
lean_object* v_reuseFailAlloc_1615_; 
v_reuseFailAlloc_1615_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1615_, 0, v_env_1582_);
lean_ctor_set(v_reuseFailAlloc_1615_, 1, v_nextMacroScope_1583_);
lean_ctor_set(v_reuseFailAlloc_1615_, 2, v_ngen_1584_);
lean_ctor_set(v_reuseFailAlloc_1615_, 3, v_auxDeclNGen_1585_);
lean_ctor_set(v_reuseFailAlloc_1615_, 4, v___x_1610_);
lean_ctor_set(v_reuseFailAlloc_1615_, 5, v_cache_1586_);
lean_ctor_set(v_reuseFailAlloc_1615_, 6, v_recordedDeps_1587_);
lean_ctor_set(v_reuseFailAlloc_1615_, 7, v_messages_1588_);
lean_ctor_set(v_reuseFailAlloc_1615_, 8, v_infoState_1589_);
lean_ctor_set(v_reuseFailAlloc_1615_, 9, v_snapshotTasks_1590_);
v___x_1612_ = v_reuseFailAlloc_1615_;
goto v_reusejp_1611_;
}
v_reusejp_1611_:
{
lean_object* v___x_1613_; uint8_t v_tag_1614_; 
v___x_1613_ = lean_st_ref_put(v___y_1575_, v___x_1612_);
v_tag_1614_ = 0;
struct lean_results_1 _res = {v___x_1599_, v_tag_1614_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0___boxed(lean_object* v_cls_1619_, lean_object* v_msg_1620_, lean_object* v___y_1621_, lean_object* v___y_1622_, lean_object* v___y_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_){
_start:
{
lean_object* v_res_1626_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0(v_cls_1619_, v_msg_1620_, v___y_1621_, v___y_1622_, v___y_1623_, v___y_1624_);
v_res_1626_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1626_, 0, _res.v0);
}
lean_dec(v___y_1624_);
lean_dec_ref(v___y_1623_);
lean_dec(v___y_1622_);
lean_dec_ref(v___y_1621_);
return v_res_1626_;
}
}
static lean_object* _init_l_Lean_Meta_splitSparseCasesOn___closed__1(void){
_start:
{
lean_object* v___x_1628_; lean_object* v___x_1629_; 
v___x_1628_ = ((lean_object*)(l_Lean_Meta_splitSparseCasesOn___closed__0));
v___x_1629_ = l_Lean_stringToMessageData(v___x_1628_);
return v___x_1629_;
}
}
static lean_object* _init_l_Lean_Meta_splitSparseCasesOn___closed__3(void){
_start:
{
lean_object* v___x_1631_; lean_object* v___x_1632_; 
v___x_1631_ = ((lean_object*)(l_Lean_Meta_splitSparseCasesOn___closed__2));
v___x_1632_ = l_Lean_stringToMessageData(v___x_1631_);
return v___x_1632_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_splitSparseCasesOn(lean_object* v_mvarId_1635_, lean_object* v_a_1636_, lean_object* v_a_1637_, lean_object* v_a_1638_, lean_object* v_a_1639_){
_start:
{
lean_object* v___y_1642_; lean_object* v___y_1643_; lean_object* v___y_1644_; lean_object* v___y_1645_; lean_object* v___y_1646_; lean_object* v___y_1647_; lean_object* v___y_1648_; lean_object* v_a_1649_; lean_object* v___y_1667_; lean_object* v___y_1668_; lean_object* v___y_1669_; lean_object* v___y_1670_; lean_object* v___y_1671_; lean_object* v___y_1672_; lean_object* v___y_1673_; lean_object* v___y_1676_; lean_object* v___y_1677_; lean_object* v___y_1678_; lean_object* v___y_1679_; lean_object* v___y_1680_; lean_object* v___y_1681_; lean_object* v___y_1682_; lean_object* v_a_1683_; lean_object* v___f_1700_; lean_object* v___y_1702_; lean_object* v___y_1703_; lean_object* v___y_1704_; lean_object* v___y_1705_; lean_object* v___y_1706_; lean_object* v___y_1707_; lean_object* v___y_1708_; uint8_t v___y_1709_; lean_object* v___y_1710_; uint8_t v___y_1711_; lean_object* v___y_1712_; lean_object* v_a_1713_; lean_object* v___y_1724_; lean_object* v___y_1725_; lean_object* v___y_1726_; lean_object* v___y_1727_; lean_object* v___y_1728_; lean_object* v___y_1729_; lean_object* v___y_1730_; uint8_t v___y_1731_; uint8_t v___y_1732_; lean_object* v___y_1733_; lean_object* v___y_1734_; lean_object* v_a_1735_; lean_object* v___y_1738_; lean_object* v___y_1739_; lean_object* v___y_1740_; lean_object* v___y_1741_; lean_object* v___y_1742_; lean_object* v___y_1743_; lean_object* v___y_1744_; lean_object* v___y_1745_; uint8_t v___y_1746_; uint8_t v___y_1747_; lean_object* v___y_1748_; lean_object* v___y_1749_; lean_object* v_a_1750_; lean_object* v___y_1764_; lean_object* v___y_1765_; lean_object* v___y_1766_; lean_object* v___y_1767_; lean_object* v___y_1768_; lean_object* v___y_1769_; lean_object* v___y_1770_; lean_object* v___y_1771_; uint8_t v___y_1772_; uint8_t v___y_1773_; lean_object* v___y_1774_; lean_object* v___y_1775_; lean_object* v___y_1776_; lean_object* v___y_1787_; lean_object* v___y_1788_; lean_object* v___y_1789_; lean_object* v___y_1790_; lean_object* v___y_1791_; lean_object* v___y_1792_; lean_object* v___y_1793_; uint8_t v___y_1794_; lean_object* v___y_1795_; uint8_t v___y_1796_; lean_object* v___y_1797_; lean_object* v_a_1798_; lean_object* v___y_1812_; lean_object* v___y_1813_; lean_object* v___y_1814_; lean_object* v___y_1815_; lean_object* v___y_1816_; lean_object* v___y_1817_; lean_object* v___y_1818_; uint8_t v___y_1819_; uint8_t v___y_1820_; lean_object* v___y_1821_; lean_object* v___y_1822_; lean_object* v_a_1823_; lean_object* v___y_1826_; lean_object* v___y_1827_; lean_object* v___y_1828_; lean_object* v___y_1829_; lean_object* v___y_1830_; lean_object* v___y_1831_; lean_object* v___y_1832_; lean_object* v___y_1833_; uint8_t v___y_1834_; uint8_t v___y_1835_; lean_object* v___y_1836_; lean_object* v___y_1837_; lean_object* v_a_1838_; lean_object* v___y_1852_; lean_object* v___y_1853_; lean_object* v___y_1854_; lean_object* v___y_1855_; lean_object* v___y_1856_; lean_object* v___y_1857_; lean_object* v___y_1858_; lean_object* v___y_1859_; uint8_t v___y_1860_; uint8_t v___y_1861_; lean_object* v___y_1862_; lean_object* v___y_1863_; lean_object* v___y_1864_; lean_object* v___x_1874_; lean_object* v___y_1876_; uint8_t v___y_1877_; lean_object* v___y_1878_; lean_object* v___y_1879_; lean_object* v___y_1880_; lean_object* v___y_1881_; lean_object* v___y_1882_; lean_object* v___y_1883_; lean_object* v___y_1884_; lean_object* v___y_1885_; lean_object* v___y_1886_; uint8_t v___y_1887_; uint8_t v___y_1888_; lean_object* v___y_1889_; lean_object* v___y_1890_; lean_object* v___y_1920_; lean_object* v___y_1921_; lean_object* v___y_1922_; lean_object* v___y_1923_; lean_object* v___y_1924_; lean_object* v___y_1925_; lean_object* v___y_1926_; lean_object* v___y_1927_; uint8_t v___y_1928_; lean_object* v___y_1929_; lean_object* v___y_1930_; lean_object* v___y_1931_; lean_object* v___y_1932_; lean_object* v___y_1933_; lean_object* v___y_1934_; lean_object* v___y_1935_; lean_object* v___y_1948_; lean_object* v___y_1949_; lean_object* v___y_1950_; lean_object* v___y_1951_; lean_object* v_majorPos_1952_; lean_object* v_insterestingCtors_1953_; lean_object* v___y_1954_; lean_object* v___y_1955_; uint8_t v___y_1956_; lean_object* v___y_1957_; lean_object* v___y_1958_; lean_object* v___y_1959_; lean_object* v___y_1960_; lean_object* v___y_1961_; lean_object* v___y_1962_; lean_object* v___y_1963_; lean_object* v_f_1973_; lean_object* v_xs_1974_; lean_object* v___y_1975_; lean_object* v___y_1976_; lean_object* v___y_1977_; lean_object* v___y_1978_; lean_object* v___y_2027_; uint8_t v___y_2028_; 
v___f_1700_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__1));
v___x_1874_ = l_Lean_instInhabitedExpr;
lean_inc(v_mvarId_1635_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_1635_, v_a_1636_, v_a_1637_, v_a_1638_, v_a_1639_);
v___y_2027_ = _res.v0;
v___y_2028_ = _res.v1;
}
if (v___y_2028_ == 0)
{
lean_object* v___y_2029_; uint8_t v___y_2030_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchEqHEqLHS_x3f(v___y_2027_, v_a_1636_, v_a_1637_, v_a_1638_, v_a_1639_);
v___y_2029_ = _res.v0;
v___y_2030_ = _res.v1;
}
if (v___y_2030_ == 0)
{
if (lean_obj_tag(v___y_2029_) == 1)
{
lean_object* v_val_2031_; lean_object* v_snd_2032_; lean_object* v___x_2033_; uint8_t v___x_2034_; 
v_val_2031_ = lean_ctor_get(v___y_2029_, 0);
lean_inc(v_val_2031_);
lean_dec_ref_known(v___y_2029_, 1);
v_snd_2032_ = lean_ctor_get(v_val_2031_, 1);
lean_inc(v_snd_2032_);
lean_dec(v_val_2031_);
v___x_2033_ = l_Lean_Expr_getAppFn(v_snd_2032_);
v___x_2034_ = l_Lean_Expr_isApp(v_snd_2032_);
if (v___x_2034_ == 0)
{
lean_object* v___x_2035_; 
lean_dec(v_snd_2032_);
v___x_2035_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__0));
v_f_1973_ = v___x_2033_;
v_xs_1974_ = v___x_2035_;
v___y_1975_ = v_a_1636_;
v___y_1976_ = v_a_1637_;
v___y_1977_ = v_a_1638_;
v___y_1978_ = v_a_1639_;
goto v___jp_1972_;
}
else
{
lean_object* v___x_2036_; lean_object* v___x_2037_; 
v___x_2036_ = l_Lean_Expr_getAppNumArgs(v_snd_2032_);
v___x_2037_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2036_, v_snd_2032_);
lean_dec(v_snd_2032_);
lean_dec(v___x_2036_);
v_f_1973_ = v___x_2033_;
v_xs_1974_ = v___x_2037_;
v___y_1975_ = v_a_1636_;
v___y_1976_ = v_a_1637_;
v___y_1977_ = v_a_1638_;
v___y_1978_ = v_a_1639_;
goto v___jp_1972_;
}
}
else
{
lean_object* v___x_2038_; 
lean_dec(v___y_2029_);
lean_dec(v_mvarId_1635_);
v___x_2038_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__15, &l_Lean_Meta_reduceSparseCasesOn___closed__15_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__15);
return l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_2038_, v_a_1636_, v_a_1637_, v_a_1638_, v_a_1639_);
}
}
else
{
uint8_t v_tag_2041_; 
lean_dec(v_mvarId_1635_);
v_tag_2041_ = 1;
struct lean_results_1 _res = {v___y_2029_, v_tag_2041_};
return _res;
}
}
else
{
uint8_t v_tag_2042_; 
lean_dec(v_mvarId_1635_);
v_tag_2042_ = 1;
struct lean_results_1 _res = {v___y_2027_, v_tag_2042_};
return _res;
}
v___jp_1641_:
{
uint8_t v___x_1650_; 
v___x_1650_ = l_Lean_Exception_isInterrupt(v_a_1649_);
if (v___x_1650_ == 0)
{
uint8_t v___x_1651_; 
lean_inc_ref(v_a_1649_);
v___x_1651_ = l_Lean_Exception_isRuntime(v_a_1649_);
if (v___x_1651_ == 0)
{
lean_object* v___x_1652_; 
lean_dec_ref(v___y_1648_);
lean_inc_ref(v___y_1642_);
lean_inc(v___y_1643_);
lean_inc_ref(v___y_1644_);
lean_inc(v___y_1647_);
lean_inc_ref(v___y_1645_);
v___x_1652_ = lean_apply_5(v___y_1642_, v___y_1645_, v___y_1647_, v___y_1644_, v___y_1643_, lean_box(0));
if (lean_ptr_tag(v___x_1652_) == 0)
{
lean_object* v_a_1653_; uint8_t v___x_1654_; 
v_a_1653_ = lean_ctor_get(v___x_1652_, 0);
lean_inc(v_a_1653_);
lean_dec_ref_known(v___x_1652_, 1);
v___x_1654_ = lean_unbox(v_a_1653_);
lean_dec(v_a_1653_);
if (v___x_1654_ == 0)
{
uint8_t v_tag_1655_; 
lean_dec(v___y_1646_);
v_tag_1655_ = 1;
struct lean_results_1 _res = {v_a_1649_, v_tag_1655_};
return _res;
}
else
{
lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___y_1660_; uint8_t v___y_1661_; 
v___x_1656_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___closed__1, &l_Lean_Meta_splitSparseCasesOn___closed__1_once, _init_l_Lean_Meta_splitSparseCasesOn___closed__1);
v___x_1657_ = l_Lean_Exception_toMessageData(v_a_1649_);
v___x_1658_ = l_Lean_indentD(v___x_1657_);
v___x_1659_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1659_, 0, v___x_1656_);
lean_ctor_set(v___x_1659_, 1, v___x_1658_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0(v___y_1646_, v___x_1659_, v___y_1645_, v___y_1647_, v___y_1644_, v___y_1643_);
v___y_1660_ = _res.v0;
v___y_1661_ = _res.v1;
}
if (v___y_1661_ == 0)
{
uint8_t v_tag_1662_; 
lean_dec(v___y_1660_);
v_tag_1662_ = 1;
struct lean_results_1 _res = {v_a_1649_, v_tag_1662_};
return _res;
}
else
{
uint8_t v_tag_1663_; 
lean_dec_ref(v_a_1649_);
v_tag_1663_ = 1;
struct lean_results_1 _res = {v___y_1660_, v_tag_1663_};
return _res;
}
}
}
else
{
lean_object* v_a_1664_; uint8_t v_tag_1665_; 
lean_dec_ref(v_a_1649_);
lean_dec(v___y_1646_);
v_a_1664_ = lean_ctor_get(v___x_1652_, 0);
lean_inc(v_a_1664_);
lean_dec_ref_known(v___x_1652_, 1);
v_tag_1665_ = 1;
struct lean_results_1 _res = {v_a_1664_, v_tag_1665_};
return _res;
}
}
else
{
lean_dec_ref(v_a_1649_);
lean_dec(v___y_1646_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1648_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1648_);
lean_dec_ref(v___y_1648_);
return _res;
}
}
else
{
lean_dec_ref(v_a_1649_);
lean_dec(v___y_1646_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1648_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1648_);
lean_dec_ref(v___y_1648_);
return _res;
}
}
v___jp_1666_:
{
if (lean_ptr_tag(v___y_1673_) == 0)
{
lean_dec(v___y_1671_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1673_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1673_);
lean_dec_ref(v___y_1673_);
return _res;
}
else
{
lean_object* v_a_1674_; 
v_a_1674_ = lean_ctor_get(v___y_1673_, 0);
lean_inc(v_a_1674_);
v___y_1642_ = v___y_1667_;
v___y_1643_ = v___y_1669_;
v___y_1644_ = v___y_1668_;
v___y_1645_ = v___y_1670_;
v___y_1646_ = v___y_1671_;
v___y_1647_ = v___y_1672_;
v___y_1648_ = v___y_1673_;
v_a_1649_ = v_a_1674_;
goto v___jp_1641_;
}
}
v___jp_1675_:
{
uint8_t v___x_1684_; 
v___x_1684_ = l_Lean_Exception_isInterrupt(v_a_1683_);
if (v___x_1684_ == 0)
{
uint8_t v___x_1685_; 
lean_inc_ref(v_a_1683_);
v___x_1685_ = l_Lean_Exception_isRuntime(v_a_1683_);
if (v___x_1685_ == 0)
{
lean_object* v___x_1686_; 
lean_dec_ref(v___y_1682_);
lean_inc_ref(v___y_1676_);
lean_inc(v___y_1677_);
lean_inc_ref(v___y_1678_);
lean_inc(v___y_1681_);
lean_inc_ref(v___y_1679_);
v___x_1686_ = lean_apply_5(v___y_1676_, v___y_1679_, v___y_1681_, v___y_1678_, v___y_1677_, lean_box(0));
if (lean_ptr_tag(v___x_1686_) == 0)
{
lean_object* v_a_1687_; uint8_t v___x_1688_; 
v_a_1687_ = lean_ctor_get(v___x_1686_, 0);
lean_inc(v_a_1687_);
lean_dec_ref_known(v___x_1686_, 1);
v___x_1688_ = lean_unbox(v_a_1687_);
lean_dec(v_a_1687_);
if (v___x_1688_ == 0)
{
uint8_t v_tag_1689_; 
lean_dec(v___y_1680_);
v_tag_1689_ = 1;
struct lean_results_1 _res = {v_a_1683_, v_tag_1689_};
return _res;
}
else
{
lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___y_1694_; uint8_t v___y_1695_; 
v___x_1690_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___closed__1, &l_Lean_Meta_splitSparseCasesOn___closed__1_once, _init_l_Lean_Meta_splitSparseCasesOn___closed__1);
v___x_1691_ = l_Lean_Exception_toMessageData(v_a_1683_);
v___x_1692_ = l_Lean_indentD(v___x_1691_);
v___x_1693_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1693_, 0, v___x_1690_);
lean_ctor_set(v___x_1693_, 1, v___x_1692_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0(v___y_1680_, v___x_1693_, v___y_1679_, v___y_1681_, v___y_1678_, v___y_1677_);
v___y_1694_ = _res.v0;
v___y_1695_ = _res.v1;
}
if (v___y_1695_ == 0)
{
uint8_t v_tag_1696_; 
lean_dec(v___y_1694_);
v_tag_1696_ = 1;
struct lean_results_1 _res = {v_a_1683_, v_tag_1696_};
return _res;
}
else
{
uint8_t v_tag_1697_; 
lean_dec_ref(v_a_1683_);
v_tag_1697_ = 1;
struct lean_results_1 _res = {v___y_1694_, v_tag_1697_};
return _res;
}
}
}
else
{
lean_object* v_a_1698_; uint8_t v_tag_1699_; 
lean_dec_ref(v_a_1683_);
lean_dec(v___y_1680_);
v_a_1698_ = lean_ctor_get(v___x_1686_, 0);
lean_inc(v_a_1698_);
lean_dec_ref_known(v___x_1686_, 1);
v_tag_1699_ = 1;
struct lean_results_1 _res = {v_a_1698_, v_tag_1699_};
return _res;
}
}
else
{
lean_dec_ref(v_a_1683_);
lean_dec(v___y_1680_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1682_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1682_);
lean_dec_ref(v___y_1682_);
return _res;
}
}
else
{
lean_dec_ref(v_a_1683_);
lean_dec(v___y_1680_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1682_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1682_);
lean_dec_ref(v___y_1682_);
return _res;
}
}
v___jp_1701_:
{
lean_object* v___x_1714_; double v___x_1715_; double v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; 
v___x_1714_ = lean_io_get_num_heartbeats();
v___x_1715_ = lean_float_of_nat(v___y_1706_);
lean_dec(v___y_1706_);
v___x_1716_ = lean_float_of_nat(v___x_1714_);
lean_dec(v___x_1714_);
v___x_1717_ = lean_box_float(v___x_1715_);
v___x_1718_ = lean_box_float(v___x_1716_);
v___x_1719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1719_, 0, v___x_1717_);
lean_ctor_set(v___x_1719_, 1, v___x_1718_);
v___x_1720_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1720_, 0, v_a_1713_);
lean_ctor_set(v___x_1720_, 1, v___x_1719_);
lean_inc_ref(v___y_1705_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6(v___y_1708_, v___y_1709_, v___y_1705_, v___y_1712_, v___y_1711_, v___y_1702_, v___f_1700_, v___x_1720_, v___y_1707_, v___y_1710_, v___y_1704_, v___y_1703_);
}
v___jp_1723_:
{
lean_object* v___x_1736_; 
v___x_1736_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1736_, 0, v_a_1735_);
v___y_1702_ = v___y_1724_;
v___y_1703_ = v___y_1727_;
v___y_1704_ = v___y_1726_;
v___y_1705_ = v___y_1725_;
v___y_1706_ = v___y_1728_;
v___y_1707_ = v___y_1729_;
v___y_1708_ = v___y_1730_;
v___y_1709_ = v___y_1731_;
v___y_1710_ = v___y_1733_;
v___y_1711_ = v___y_1732_;
v___y_1712_ = v___y_1734_;
v_a_1713_ = v___x_1736_;
goto v___jp_1701_;
}
v___jp_1737_:
{
uint8_t v___x_1751_; 
v___x_1751_ = l_Lean_Exception_isInterrupt(v_a_1750_);
if (v___x_1751_ == 0)
{
uint8_t v___x_1752_; 
lean_inc_ref(v_a_1750_);
v___x_1752_ = l_Lean_Exception_isRuntime(v_a_1750_);
if (v___x_1752_ == 0)
{
lean_object* v___x_1753_; 
lean_inc_ref(v___y_1739_);
lean_inc(v___y_1741_);
lean_inc_ref(v___y_1742_);
lean_inc(v___y_1748_);
lean_inc_ref(v___y_1744_);
v___x_1753_ = lean_apply_5(v___y_1739_, v___y_1744_, v___y_1748_, v___y_1742_, v___y_1741_, lean_box(0));
if (lean_ptr_tag(v___x_1753_) == 0)
{
lean_object* v_a_1754_; uint8_t v___x_1755_; 
v_a_1754_ = lean_ctor_get(v___x_1753_, 0);
lean_inc(v_a_1754_);
lean_dec_ref_known(v___x_1753_, 1);
v___x_1755_ = lean_unbox(v_a_1754_);
lean_dec(v_a_1754_);
if (v___x_1755_ == 0)
{
v___y_1724_ = v___y_1738_;
v___y_1725_ = v___y_1740_;
v___y_1726_ = v___y_1742_;
v___y_1727_ = v___y_1741_;
v___y_1728_ = v___y_1743_;
v___y_1729_ = v___y_1744_;
v___y_1730_ = v___y_1745_;
v___y_1731_ = v___y_1746_;
v___y_1732_ = v___y_1747_;
v___y_1733_ = v___y_1748_;
v___y_1734_ = v___y_1749_;
v_a_1735_ = v_a_1750_;
goto v___jp_1723_;
}
else
{
lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v___y_1760_; uint8_t v___y_1761_; 
v___x_1756_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___closed__1, &l_Lean_Meta_splitSparseCasesOn___closed__1_once, _init_l_Lean_Meta_splitSparseCasesOn___closed__1);
v___x_1757_ = l_Lean_Exception_toMessageData(v_a_1750_);
v___x_1758_ = l_Lean_indentD(v___x_1757_);
v___x_1759_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1759_, 0, v___x_1756_);
lean_ctor_set(v___x_1759_, 1, v___x_1758_);
lean_inc(v___y_1745_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0(v___y_1745_, v___x_1759_, v___y_1744_, v___y_1748_, v___y_1742_, v___y_1741_);
v___y_1760_ = _res.v0;
v___y_1761_ = _res.v1;
}
if (v___y_1761_ == 0)
{
lean_dec(v___y_1760_);
v___y_1724_ = v___y_1738_;
v___y_1725_ = v___y_1740_;
v___y_1726_ = v___y_1742_;
v___y_1727_ = v___y_1741_;
v___y_1728_ = v___y_1743_;
v___y_1729_ = v___y_1744_;
v___y_1730_ = v___y_1745_;
v___y_1731_ = v___y_1746_;
v___y_1732_ = v___y_1747_;
v___y_1733_ = v___y_1748_;
v___y_1734_ = v___y_1749_;
v_a_1735_ = v_a_1750_;
goto v___jp_1723_;
}
else
{
lean_dec_ref(v_a_1750_);
v___y_1724_ = v___y_1738_;
v___y_1725_ = v___y_1740_;
v___y_1726_ = v___y_1742_;
v___y_1727_ = v___y_1741_;
v___y_1728_ = v___y_1743_;
v___y_1729_ = v___y_1744_;
v___y_1730_ = v___y_1745_;
v___y_1731_ = v___y_1746_;
v___y_1732_ = v___y_1747_;
v___y_1733_ = v___y_1748_;
v___y_1734_ = v___y_1749_;
v_a_1735_ = v___y_1760_;
goto v___jp_1723_;
}
}
}
else
{
lean_object* v_a_1762_; 
lean_dec_ref(v_a_1750_);
v_a_1762_ = lean_ctor_get(v___x_1753_, 0);
lean_inc(v_a_1762_);
lean_dec_ref_known(v___x_1753_, 1);
v___y_1724_ = v___y_1738_;
v___y_1725_ = v___y_1740_;
v___y_1726_ = v___y_1742_;
v___y_1727_ = v___y_1741_;
v___y_1728_ = v___y_1743_;
v___y_1729_ = v___y_1744_;
v___y_1730_ = v___y_1745_;
v___y_1731_ = v___y_1746_;
v___y_1732_ = v___y_1747_;
v___y_1733_ = v___y_1748_;
v___y_1734_ = v___y_1749_;
v_a_1735_ = v_a_1762_;
goto v___jp_1723_;
}
}
else
{
v___y_1724_ = v___y_1738_;
v___y_1725_ = v___y_1740_;
v___y_1726_ = v___y_1742_;
v___y_1727_ = v___y_1741_;
v___y_1728_ = v___y_1743_;
v___y_1729_ = v___y_1744_;
v___y_1730_ = v___y_1745_;
v___y_1731_ = v___y_1746_;
v___y_1732_ = v___y_1747_;
v___y_1733_ = v___y_1748_;
v___y_1734_ = v___y_1749_;
v_a_1735_ = v_a_1750_;
goto v___jp_1723_;
}
}
else
{
v___y_1724_ = v___y_1738_;
v___y_1725_ = v___y_1740_;
v___y_1726_ = v___y_1742_;
v___y_1727_ = v___y_1741_;
v___y_1728_ = v___y_1743_;
v___y_1729_ = v___y_1744_;
v___y_1730_ = v___y_1745_;
v___y_1731_ = v___y_1746_;
v___y_1732_ = v___y_1747_;
v___y_1733_ = v___y_1748_;
v___y_1734_ = v___y_1749_;
v_a_1735_ = v_a_1750_;
goto v___jp_1723_;
}
}
v___jp_1763_:
{
if (lean_ptr_tag(v___y_1776_) == 0)
{
lean_object* v_a_1777_; lean_object* v___x_1779_; uint8_t v_isShared_1780_; uint8_t v_isSharedCheck_1784_; 
v_a_1777_ = lean_ctor_get(v___y_1776_, 0);
v_isSharedCheck_1784_ = !lean_is_exclusive(v___y_1776_);
if (v_isSharedCheck_1784_ == 0)
{
v___x_1779_ = v___y_1776_;
v_isShared_1780_ = v_isSharedCheck_1784_;
goto v_resetjp_1778_;
}
else
{
lean_inc(v_a_1777_);
lean_dec(v___y_1776_);
v___x_1779_ = lean_box(0);
v_isShared_1780_ = v_isSharedCheck_1784_;
goto v_resetjp_1778_;
}
v_resetjp_1778_:
{
lean_object* v___x_1782_; 
if (v_isShared_1780_ == 0)
{
lean_ctor_set_tag(v___x_1779_, 1);
v___x_1782_ = v___x_1779_;
goto v_reusejp_1781_;
}
else
{
lean_object* v_reuseFailAlloc_1783_; 
v_reuseFailAlloc_1783_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1783_, 0, v_a_1777_);
v___x_1782_ = v_reuseFailAlloc_1783_;
goto v_reusejp_1781_;
}
v_reusejp_1781_:
{
v___y_1702_ = v___y_1765_;
v___y_1703_ = v___y_1768_;
v___y_1704_ = v___y_1767_;
v___y_1705_ = v___y_1766_;
v___y_1706_ = v___y_1769_;
v___y_1707_ = v___y_1770_;
v___y_1708_ = v___y_1771_;
v___y_1709_ = v___y_1772_;
v___y_1710_ = v___y_1774_;
v___y_1711_ = v___y_1773_;
v___y_1712_ = v___y_1775_;
v_a_1713_ = v___x_1782_;
goto v___jp_1701_;
}
}
}
else
{
lean_object* v_a_1785_; 
v_a_1785_ = lean_ctor_get(v___y_1776_, 0);
lean_inc(v_a_1785_);
lean_dec_ref_known(v___y_1776_, 1);
v___y_1738_ = v___y_1765_;
v___y_1739_ = v___y_1764_;
v___y_1740_ = v___y_1766_;
v___y_1741_ = v___y_1768_;
v___y_1742_ = v___y_1767_;
v___y_1743_ = v___y_1769_;
v___y_1744_ = v___y_1770_;
v___y_1745_ = v___y_1771_;
v___y_1746_ = v___y_1772_;
v___y_1747_ = v___y_1773_;
v___y_1748_ = v___y_1774_;
v___y_1749_ = v___y_1775_;
v_a_1750_ = v_a_1785_;
goto v___jp_1737_;
}
}
v___jp_1786_:
{
lean_object* v___x_1799_; double v___x_1800_; double v___x_1801_; double v___x_1802_; double v___x_1803_; double v___x_1804_; lean_object* v___x_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; lean_object* v___x_1808_; 
v___x_1799_ = lean_io_mono_nanos_now();
v___x_1800_ = lean_float_of_nat(v___y_1787_);
lean_dec(v___y_1787_);
v___x_1801_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1802_ = lean_float_div(v___x_1800_, v___x_1801_);
v___x_1803_ = lean_float_of_nat(v___x_1799_);
lean_dec(v___x_1799_);
v___x_1804_ = lean_float_div(v___x_1803_, v___x_1801_);
v___x_1805_ = lean_box_float(v___x_1802_);
v___x_1806_ = lean_box_float(v___x_1804_);
v___x_1807_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1807_, 0, v___x_1805_);
lean_ctor_set(v___x_1807_, 1, v___x_1806_);
v___x_1808_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1808_, 0, v_a_1798_);
lean_ctor_set(v___x_1808_, 1, v___x_1807_);
lean_inc_ref(v___y_1791_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6(v___y_1793_, v___y_1794_, v___y_1791_, v___y_1797_, v___y_1796_, v___y_1788_, v___f_1700_, v___x_1808_, v___y_1792_, v___y_1795_, v___y_1790_, v___y_1789_);
}
v___jp_1811_:
{
lean_object* v___x_1824_; 
v___x_1824_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1824_, 0, v_a_1823_);
v___y_1787_ = v___y_1812_;
v___y_1788_ = v___y_1813_;
v___y_1789_ = v___y_1816_;
v___y_1790_ = v___y_1815_;
v___y_1791_ = v___y_1814_;
v___y_1792_ = v___y_1817_;
v___y_1793_ = v___y_1818_;
v___y_1794_ = v___y_1819_;
v___y_1795_ = v___y_1821_;
v___y_1796_ = v___y_1820_;
v___y_1797_ = v___y_1822_;
v_a_1798_ = v___x_1824_;
goto v___jp_1786_;
}
v___jp_1825_:
{
uint8_t v___x_1839_; 
v___x_1839_ = l_Lean_Exception_isInterrupt(v_a_1838_);
if (v___x_1839_ == 0)
{
uint8_t v___x_1840_; 
lean_inc_ref(v_a_1838_);
v___x_1840_ = l_Lean_Exception_isRuntime(v_a_1838_);
if (v___x_1840_ == 0)
{
lean_object* v___x_1841_; 
lean_inc_ref(v___y_1828_);
lean_inc(v___y_1830_);
lean_inc_ref(v___y_1831_);
lean_inc(v___y_1836_);
lean_inc_ref(v___y_1832_);
v___x_1841_ = lean_apply_5(v___y_1828_, v___y_1832_, v___y_1836_, v___y_1831_, v___y_1830_, lean_box(0));
if (lean_ptr_tag(v___x_1841_) == 0)
{
lean_object* v_a_1842_; uint8_t v___x_1843_; 
v_a_1842_ = lean_ctor_get(v___x_1841_, 0);
lean_inc(v_a_1842_);
lean_dec_ref_known(v___x_1841_, 1);
v___x_1843_ = lean_unbox(v_a_1842_);
lean_dec(v_a_1842_);
if (v___x_1843_ == 0)
{
v___y_1812_ = v___y_1826_;
v___y_1813_ = v___y_1827_;
v___y_1814_ = v___y_1829_;
v___y_1815_ = v___y_1831_;
v___y_1816_ = v___y_1830_;
v___y_1817_ = v___y_1832_;
v___y_1818_ = v___y_1833_;
v___y_1819_ = v___y_1834_;
v___y_1820_ = v___y_1835_;
v___y_1821_ = v___y_1836_;
v___y_1822_ = v___y_1837_;
v_a_1823_ = v_a_1838_;
goto v___jp_1811_;
}
else
{
lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___y_1848_; uint8_t v___y_1849_; 
v___x_1844_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___closed__1, &l_Lean_Meta_splitSparseCasesOn___closed__1_once, _init_l_Lean_Meta_splitSparseCasesOn___closed__1);
v___x_1845_ = l_Lean_Exception_toMessageData(v_a_1838_);
v___x_1846_ = l_Lean_indentD(v___x_1845_);
v___x_1847_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1847_, 0, v___x_1844_);
lean_ctor_set(v___x_1847_, 1, v___x_1846_);
lean_inc(v___y_1833_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0(v___y_1833_, v___x_1847_, v___y_1832_, v___y_1836_, v___y_1831_, v___y_1830_);
v___y_1848_ = _res.v0;
v___y_1849_ = _res.v1;
}
if (v___y_1849_ == 0)
{
lean_dec(v___y_1848_);
v___y_1812_ = v___y_1826_;
v___y_1813_ = v___y_1827_;
v___y_1814_ = v___y_1829_;
v___y_1815_ = v___y_1831_;
v___y_1816_ = v___y_1830_;
v___y_1817_ = v___y_1832_;
v___y_1818_ = v___y_1833_;
v___y_1819_ = v___y_1834_;
v___y_1820_ = v___y_1835_;
v___y_1821_ = v___y_1836_;
v___y_1822_ = v___y_1837_;
v_a_1823_ = v_a_1838_;
goto v___jp_1811_;
}
else
{
lean_dec_ref(v_a_1838_);
v___y_1812_ = v___y_1826_;
v___y_1813_ = v___y_1827_;
v___y_1814_ = v___y_1829_;
v___y_1815_ = v___y_1831_;
v___y_1816_ = v___y_1830_;
v___y_1817_ = v___y_1832_;
v___y_1818_ = v___y_1833_;
v___y_1819_ = v___y_1834_;
v___y_1820_ = v___y_1835_;
v___y_1821_ = v___y_1836_;
v___y_1822_ = v___y_1837_;
v_a_1823_ = v___y_1848_;
goto v___jp_1811_;
}
}
}
else
{
lean_object* v_a_1850_; 
lean_dec_ref(v_a_1838_);
v_a_1850_ = lean_ctor_get(v___x_1841_, 0);
lean_inc(v_a_1850_);
lean_dec_ref_known(v___x_1841_, 1);
v___y_1812_ = v___y_1826_;
v___y_1813_ = v___y_1827_;
v___y_1814_ = v___y_1829_;
v___y_1815_ = v___y_1831_;
v___y_1816_ = v___y_1830_;
v___y_1817_ = v___y_1832_;
v___y_1818_ = v___y_1833_;
v___y_1819_ = v___y_1834_;
v___y_1820_ = v___y_1835_;
v___y_1821_ = v___y_1836_;
v___y_1822_ = v___y_1837_;
v_a_1823_ = v_a_1850_;
goto v___jp_1811_;
}
}
else
{
v___y_1812_ = v___y_1826_;
v___y_1813_ = v___y_1827_;
v___y_1814_ = v___y_1829_;
v___y_1815_ = v___y_1831_;
v___y_1816_ = v___y_1830_;
v___y_1817_ = v___y_1832_;
v___y_1818_ = v___y_1833_;
v___y_1819_ = v___y_1834_;
v___y_1820_ = v___y_1835_;
v___y_1821_ = v___y_1836_;
v___y_1822_ = v___y_1837_;
v_a_1823_ = v_a_1838_;
goto v___jp_1811_;
}
}
else
{
v___y_1812_ = v___y_1826_;
v___y_1813_ = v___y_1827_;
v___y_1814_ = v___y_1829_;
v___y_1815_ = v___y_1831_;
v___y_1816_ = v___y_1830_;
v___y_1817_ = v___y_1832_;
v___y_1818_ = v___y_1833_;
v___y_1819_ = v___y_1834_;
v___y_1820_ = v___y_1835_;
v___y_1821_ = v___y_1836_;
v___y_1822_ = v___y_1837_;
v_a_1823_ = v_a_1838_;
goto v___jp_1811_;
}
}
v___jp_1851_:
{
if (lean_ptr_tag(v___y_1864_) == 0)
{
lean_object* v_a_1865_; lean_object* v___x_1867_; uint8_t v_isShared_1868_; uint8_t v_isSharedCheck_1872_; 
v_a_1865_ = lean_ctor_get(v___y_1864_, 0);
v_isSharedCheck_1872_ = !lean_is_exclusive(v___y_1864_);
if (v_isSharedCheck_1872_ == 0)
{
v___x_1867_ = v___y_1864_;
v_isShared_1868_ = v_isSharedCheck_1872_;
goto v_resetjp_1866_;
}
else
{
lean_inc(v_a_1865_);
lean_dec(v___y_1864_);
v___x_1867_ = lean_box(0);
v_isShared_1868_ = v_isSharedCheck_1872_;
goto v_resetjp_1866_;
}
v_resetjp_1866_:
{
lean_object* v___x_1870_; 
if (v_isShared_1868_ == 0)
{
lean_ctor_set_tag(v___x_1867_, 1);
v___x_1870_ = v___x_1867_;
goto v_reusejp_1869_;
}
else
{
lean_object* v_reuseFailAlloc_1871_; 
v_reuseFailAlloc_1871_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1871_, 0, v_a_1865_);
v___x_1870_ = v_reuseFailAlloc_1871_;
goto v_reusejp_1869_;
}
v_reusejp_1869_:
{
v___y_1787_ = v___y_1852_;
v___y_1788_ = v___y_1854_;
v___y_1789_ = v___y_1857_;
v___y_1790_ = v___y_1856_;
v___y_1791_ = v___y_1855_;
v___y_1792_ = v___y_1858_;
v___y_1793_ = v___y_1859_;
v___y_1794_ = v___y_1860_;
v___y_1795_ = v___y_1862_;
v___y_1796_ = v___y_1861_;
v___y_1797_ = v___y_1863_;
v_a_1798_ = v___x_1870_;
goto v___jp_1786_;
}
}
}
else
{
lean_object* v_a_1873_; 
v_a_1873_ = lean_ctor_get(v___y_1864_, 0);
lean_inc(v_a_1873_);
lean_dec_ref_known(v___y_1864_, 1);
v___y_1826_ = v___y_1852_;
v___y_1827_ = v___y_1854_;
v___y_1828_ = v___y_1853_;
v___y_1829_ = v___y_1855_;
v___y_1830_ = v___y_1857_;
v___y_1831_ = v___y_1856_;
v___y_1832_ = v___y_1858_;
v___y_1833_ = v___y_1859_;
v___y_1834_ = v___y_1860_;
v___y_1835_ = v___y_1861_;
v___y_1836_ = v___y_1862_;
v___y_1837_ = v___y_1863_;
v_a_1838_ = v_a_1873_;
goto v___jp_1825_;
}
}
v___jp_1875_:
{
lean_object* v___y_1891_; uint8_t v___y_1892_; lean_object* v___x_1893_; uint8_t v___x_1894_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg(v___y_1884_);
v___y_1891_ = _res.v0;
v___y_1892_ = _res.v1;
}
v___x_1893_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1894_ = l_Lean_Option_get___at___00Lean_Meta_reduceSparseCasesOn_spec__5(v___y_1890_, v___x_1893_);
if (v___x_1894_ == 0)
{
lean_object* v___x_1895_; lean_object* v___x_1896_; lean_object* v___x_1897_; uint8_t v___x_1898_; 
v___x_1895_ = lean_io_mono_nanos_now();
v___x_1896_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__8));
lean_inc(v___y_1886_);
v___x_1897_ = l_Lean_Name_append(v___x_1896_, v___y_1886_);
v___x_1898_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_1881_, v___y_1890_, v___x_1897_);
lean_dec(v___x_1897_);
if (v___x_1898_ == 0)
{
lean_object* v___x_1899_; lean_object* v___x_1900_; 
v___x_1899_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_splitSparseCasesOn___lam__0(v___y_1876_, v___x_1874_, v___y_1879_, v_mvarId_1635_, v___x_1894_, v___y_1878_, v___y_1877_, v___x_1899_, v___y_1885_, v___y_1889_, v___y_1883_, v___y_1884_);
v___x_1900_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1900_, 0, _res.v0);
}
lean_dec_ref(v___y_1879_);
v___y_1852_ = v___x_1895_;
v___y_1853_ = v___y_1880_;
v___y_1854_ = v___y_1891_;
v___y_1855_ = v___y_1882_;
v___y_1856_ = v___y_1883_;
v___y_1857_ = v___y_1884_;
v___y_1858_ = v___y_1885_;
v___y_1859_ = v___y_1886_;
v___y_1860_ = v___y_1887_;
v___y_1861_ = v___y_1888_;
v___y_1862_ = v___y_1889_;
v___y_1863_ = v___y_1890_;
v___y_1864_ = v___x_1900_;
goto v___jp_1851_;
}
else
{
lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___y_1904_; uint8_t v___y_1905_; 
v___x_1901_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___closed__3, &l_Lean_Meta_splitSparseCasesOn___closed__3_once, _init_l_Lean_Meta_splitSparseCasesOn___closed__3);
lean_inc(v_mvarId_1635_);
v___x_1902_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1902_, 0, v_mvarId_1635_);
v___x_1903_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1903_, 0, v___x_1901_);
lean_ctor_set(v___x_1903_, 1, v___x_1902_);
lean_inc(v___y_1886_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0(v___y_1886_, v___x_1903_, v___y_1885_, v___y_1889_, v___y_1883_, v___y_1884_);
v___y_1904_ = _res.v0;
v___y_1905_ = _res.v1;
}
if (v___y_1905_ == 0)
{
lean_object* v___x_1906_; 
{
struct lean_results_1 _res = l_Lean_Meta_splitSparseCasesOn___lam__0(v___y_1876_, v___x_1874_, v___y_1879_, v_mvarId_1635_, v___x_1894_, v___y_1878_, v___y_1877_, v___y_1904_, v___y_1885_, v___y_1889_, v___y_1883_, v___y_1884_);
v___x_1906_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1906_, 0, _res.v0);
}
lean_dec_ref(v___y_1879_);
v___y_1852_ = v___x_1895_;
v___y_1853_ = v___y_1880_;
v___y_1854_ = v___y_1891_;
v___y_1855_ = v___y_1882_;
v___y_1856_ = v___y_1883_;
v___y_1857_ = v___y_1884_;
v___y_1858_ = v___y_1885_;
v___y_1859_ = v___y_1886_;
v___y_1860_ = v___y_1887_;
v___y_1861_ = v___y_1888_;
v___y_1862_ = v___y_1889_;
v___y_1863_ = v___y_1890_;
v___y_1864_ = v___x_1906_;
goto v___jp_1851_;
}
else
{
lean_dec_ref(v___y_1879_);
lean_dec(v___y_1878_);
lean_dec_ref(v___y_1876_);
lean_dec(v_mvarId_1635_);
v___y_1826_ = v___x_1895_;
v___y_1827_ = v___y_1891_;
v___y_1828_ = v___y_1880_;
v___y_1829_ = v___y_1882_;
v___y_1830_ = v___y_1884_;
v___y_1831_ = v___y_1883_;
v___y_1832_ = v___y_1885_;
v___y_1833_ = v___y_1886_;
v___y_1834_ = v___y_1887_;
v___y_1835_ = v___y_1888_;
v___y_1836_ = v___y_1889_;
v___y_1837_ = v___y_1890_;
v_a_1838_ = v___y_1904_;
goto v___jp_1825_;
}
}
}
else
{
lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; uint8_t v___x_1910_; 
v___x_1907_ = lean_io_get_num_heartbeats();
v___x_1908_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__8));
lean_inc(v___y_1886_);
v___x_1909_ = l_Lean_Name_append(v___x_1908_, v___y_1886_);
v___x_1910_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_1881_, v___y_1890_, v___x_1909_);
lean_dec(v___x_1909_);
if (v___x_1910_ == 0)
{
lean_object* v___x_1911_; lean_object* v___x_1912_; 
v___x_1911_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_splitSparseCasesOn___lam__2(v___y_1876_, v___x_1874_, v___y_1879_, v_mvarId_1635_, v___y_1878_, v___x_1894_, v___x_1911_, v___y_1885_, v___y_1889_, v___y_1883_, v___y_1884_);
v___x_1912_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1912_, 0, _res.v0);
}
lean_dec_ref(v___y_1879_);
v___y_1764_ = v___y_1880_;
v___y_1765_ = v___y_1891_;
v___y_1766_ = v___y_1882_;
v___y_1767_ = v___y_1883_;
v___y_1768_ = v___y_1884_;
v___y_1769_ = v___x_1907_;
v___y_1770_ = v___y_1885_;
v___y_1771_ = v___y_1886_;
v___y_1772_ = v___y_1887_;
v___y_1773_ = v___y_1888_;
v___y_1774_ = v___y_1889_;
v___y_1775_ = v___y_1890_;
v___y_1776_ = v___x_1912_;
goto v___jp_1763_;
}
else
{
lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___y_1916_; uint8_t v___y_1917_; 
v___x_1913_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___closed__3, &l_Lean_Meta_splitSparseCasesOn___closed__3_once, _init_l_Lean_Meta_splitSparseCasesOn___closed__3);
lean_inc(v_mvarId_1635_);
v___x_1914_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1914_, 0, v_mvarId_1635_);
v___x_1915_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1915_, 0, v___x_1913_);
lean_ctor_set(v___x_1915_, 1, v___x_1914_);
lean_inc(v___y_1886_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0(v___y_1886_, v___x_1915_, v___y_1885_, v___y_1889_, v___y_1883_, v___y_1884_);
v___y_1916_ = _res.v0;
v___y_1917_ = _res.v1;
}
if (v___y_1917_ == 0)
{
lean_object* v___x_1918_; 
{
struct lean_results_1 _res = l_Lean_Meta_splitSparseCasesOn___lam__2(v___y_1876_, v___x_1874_, v___y_1879_, v_mvarId_1635_, v___y_1878_, v___x_1894_, v___y_1916_, v___y_1885_, v___y_1889_, v___y_1883_, v___y_1884_);
v___x_1918_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1918_, 0, _res.v0);
}
lean_dec_ref(v___y_1879_);
v___y_1764_ = v___y_1880_;
v___y_1765_ = v___y_1891_;
v___y_1766_ = v___y_1882_;
v___y_1767_ = v___y_1883_;
v___y_1768_ = v___y_1884_;
v___y_1769_ = v___x_1907_;
v___y_1770_ = v___y_1885_;
v___y_1771_ = v___y_1886_;
v___y_1772_ = v___y_1887_;
v___y_1773_ = v___y_1888_;
v___y_1774_ = v___y_1889_;
v___y_1775_ = v___y_1890_;
v___y_1776_ = v___x_1918_;
goto v___jp_1763_;
}
else
{
lean_dec_ref(v___y_1879_);
lean_dec(v___y_1878_);
lean_dec_ref(v___y_1876_);
lean_dec(v_mvarId_1635_);
v___y_1738_ = v___y_1891_;
v___y_1739_ = v___y_1880_;
v___y_1740_ = v___y_1882_;
v___y_1741_ = v___y_1884_;
v___y_1742_ = v___y_1883_;
v___y_1743_ = v___x_1907_;
v___y_1744_ = v___y_1885_;
v___y_1745_ = v___y_1886_;
v___y_1746_ = v___y_1887_;
v___y_1747_ = v___y_1888_;
v___y_1748_ = v___y_1889_;
v___y_1749_ = v___y_1890_;
v_a_1750_ = v___y_1916_;
goto v___jp_1737_;
}
}
}
}
v___jp_1919_:
{
lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v___y_1940_; uint8_t v___y_1941_; 
v___x_1936_ = lean_array_get(v___x_1874_, v___y_1931_, v___y_1921_);
lean_dec(v___y_1921_);
lean_dec_ref(v___y_1931_);
v___x_1937_ = l_Lean_Expr_fvarId_x21(v___x_1936_);
lean_dec(v___x_1936_);
v___x_1938_ = ((lean_object*)(l_Lean_Meta_splitSparseCasesOn___lam__0___closed__0));
v___x_1939_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1939_, 0, v___y_1925_);
{
struct lean_results_1 _res = l_Lean_MVarId_cases(v_mvarId_1635_, v___x_1937_, v___x_1938_, v___y_1928_, v___x_1939_, v___y_1928_, v___y_1932_, v___y_1933_, v___y_1934_, v___y_1935_);
v___y_1940_ = _res.v0;
v___y_1941_ = _res.v1;
}
if (v___y_1941_ == 0)
{
size_t v_sz_1942_; size_t v___x_1943_; lean_object* v___x_1944_; 
v_sz_1942_ = lean_array_size(v___y_1940_);
v___x_1943_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3(v___y_1930_, v___y_1924_, v___y_1928_, v_sz_1942_, v___x_1943_, v___y_1940_, v___y_1932_, v___y_1933_, v___y_1934_, v___y_1935_);
v___x_1944_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1944_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_1944_) == 0)
{
lean_dec(v___y_1927_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1944_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1944_);
lean_dec_ref(v___x_1944_);
return _res;
}
else
{
lean_object* v_a_1945_; 
v_a_1945_ = lean_ctor_get(v___x_1944_, 0);
lean_inc(v_a_1945_);
v___y_1676_ = v___y_1920_;
v___y_1677_ = v___y_1923_;
v___y_1678_ = v___y_1922_;
v___y_1679_ = v___y_1926_;
v___y_1680_ = v___y_1927_;
v___y_1681_ = v___y_1929_;
v___y_1682_ = v___x_1944_;
v_a_1683_ = v_a_1945_;
goto v___jp_1675_;
}
}
else
{
lean_object* v___x_1946_; 
lean_dec(v___y_1930_);
lean_dec_ref(v___y_1924_);
lean_inc(v___y_1940_);
v___x_1946_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1946_, 0, v___y_1940_);
v___y_1676_ = v___y_1920_;
v___y_1677_ = v___y_1923_;
v___y_1678_ = v___y_1922_;
v___y_1679_ = v___y_1926_;
v___y_1680_ = v___y_1927_;
v___y_1681_ = v___y_1929_;
v___y_1682_ = v___x_1946_;
v_a_1683_ = v___y_1940_;
goto v___jp_1675_;
}
}
v___jp_1947_:
{
lean_object* v___x_1964_; uint8_t v___x_1965_; 
v___x_1964_ = lean_array_get_borrowed(v___x_1874_, v___y_1959_, v_majorPos_1952_);
v___x_1965_ = l_Lean_Expr_isFVar(v___x_1964_);
if (v___x_1965_ == 0)
{
lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; lean_object* v___y_1969_; uint8_t v___y_1970_; lean_object* v___x_1971_; 
lean_inc(v___x_1964_);
lean_dec_ref(v___y_1959_);
lean_dec(v___y_1958_);
lean_dec_ref(v_insterestingCtors_1953_);
lean_dec(v_majorPos_1952_);
lean_dec_ref(v___y_1951_);
lean_dec(v_mvarId_1635_);
v___x_1966_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2, &l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2_once, _init_l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2);
v___x_1967_ = l_Lean_indentExpr(v___x_1964_);
v___x_1968_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1968_, 0, v___x_1966_);
lean_ctor_set(v___x_1968_, 1, v___x_1967_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1968_, v___y_1960_, v___y_1961_, v___y_1962_, v___y_1963_);
v___y_1969_ = _res.v0;
v___y_1970_ = _res.v1;
}
lean_inc(v___y_1969_);
v___x_1971_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1971_, 0, v___y_1969_);
v___y_1676_ = v___y_1948_;
v___y_1677_ = v___y_1949_;
v___y_1678_ = v___y_1950_;
v___y_1679_ = v___y_1954_;
v___y_1680_ = v___y_1955_;
v___y_1681_ = v___y_1957_;
v___y_1682_ = v___x_1971_;
v_a_1683_ = v___y_1969_;
goto v___jp_1675_;
}
else
{
v___y_1920_ = v___y_1948_;
v___y_1921_ = v_majorPos_1952_;
v___y_1922_ = v___y_1950_;
v___y_1923_ = v___y_1949_;
v___y_1924_ = v___y_1951_;
v___y_1925_ = v_insterestingCtors_1953_;
v___y_1926_ = v___y_1954_;
v___y_1927_ = v___y_1955_;
v___y_1928_ = v___y_1956_;
v___y_1929_ = v___y_1957_;
v___y_1930_ = v___y_1958_;
v___y_1931_ = v___y_1959_;
v___y_1932_ = v___y_1960_;
v___y_1933_ = v___y_1961_;
v___y_1934_ = v___y_1962_;
v___y_1935_ = v___y_1963_;
goto v___jp_1919_;
}
}
v___jp_1972_:
{
if (lean_ptr_tag(v_f_1973_) == 4)
{
lean_object* v_declName_1979_; lean_object* v___y_1980_; uint8_t v___y_1981_; 
v_declName_1979_ = lean_ctor_get(v_f_1973_, 0);
lean_inc_n(v_declName_1979_, 2);
lean_dec_ref_known(v_f_1973_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_getSparseCasesOnInfo___redArg(v_declName_1979_, v___y_1978_);
v___y_1980_ = _res.v0;
v___y_1981_ = _res.v1;
}
if (v___y_1981_ == 0)
{
if (lean_obj_tag(v___y_1980_) == 1)
{
lean_object* v_toCold_1982_; lean_object* v_options_1983_; lean_object* v_val_1984_; lean_object* v___x_1986_; uint8_t v_isShared_1987_; uint8_t v_isSharedCheck_2019_; 
v_toCold_1982_ = lean_ctor_get(v___y_1977_, 0);
v_options_1983_ = lean_ctor_get(v_toCold_1982_, 2);
v_val_1984_ = lean_ctor_get(v___y_1980_, 0);
v_isSharedCheck_2019_ = !lean_is_exclusive(v___y_1980_);
if (v_isSharedCheck_2019_ == 0)
{
v___x_1986_ = v___y_1980_;
v_isShared_1987_ = v_isSharedCheck_2019_;
goto v_resetjp_1985_;
}
else
{
lean_inc(v_val_1984_);
lean_dec(v___y_1980_);
v___x_1986_ = lean_box(0);
v_isShared_1987_ = v_isSharedCheck_2019_;
goto v_resetjp_1985_;
}
v_resetjp_1985_:
{
lean_object* v_inheritedTraceOptions_1988_; uint8_t v_hasTrace_1989_; lean_object* v___x_1990_; lean_object* v___f_1991_; 
v_inheritedTraceOptions_1988_ = lean_ctor_get(v_toCold_1982_, 11);
v_hasTrace_1989_ = lean_ctor_get_uint8(v_options_1983_, sizeof(void*)*1);
v___x_1990_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__5));
v___f_1991_ = ((lean_object*)(l_Lean_Meta_splitSparseCasesOn___closed__4));
if (v_hasTrace_1989_ == 0)
{
lean_object* v_majorPos_1992_; lean_object* v_arity_1993_; lean_object* v_insterestingCtors_1994_; lean_object* v___x_1995_; uint8_t v___x_1996_; 
v_majorPos_1992_ = lean_ctor_get(v_val_1984_, 1);
lean_inc(v_majorPos_1992_);
v_arity_1993_ = lean_ctor_get(v_val_1984_, 2);
v_insterestingCtors_1994_ = lean_ctor_get(v_val_1984_, 3);
lean_inc_ref(v_insterestingCtors_1994_);
v___x_1995_ = lean_array_get_size(v_xs_1974_);
v___x_1996_ = lean_nat_dec_lt(v___x_1995_, v_arity_1993_);
if (v___x_1996_ == 0)
{
lean_del_object(v___x_1986_);
v___y_1948_ = v___f_1991_;
v___y_1949_ = v___y_1978_;
v___y_1950_ = v___y_1977_;
v___y_1951_ = v_val_1984_;
v_majorPos_1952_ = v_majorPos_1992_;
v_insterestingCtors_1953_ = v_insterestingCtors_1994_;
v___y_1954_ = v___y_1975_;
v___y_1955_ = v___x_1990_;
v___y_1956_ = v_hasTrace_1989_;
v___y_1957_ = v___y_1976_;
v___y_1958_ = v_declName_1979_;
v___y_1959_ = v_xs_1974_;
v___y_1960_ = v___y_1975_;
v___y_1961_ = v___y_1976_;
v___y_1962_ = v___y_1977_;
v___y_1963_ = v___y_1978_;
goto v___jp_1947_;
}
else
{
lean_object* v___x_1997_; lean_object* v___y_1998_; uint8_t v___y_1999_; lean_object* v___x_2001_; 
lean_dec_ref(v_insterestingCtors_1994_);
lean_dec(v_majorPos_1992_);
lean_dec(v_val_1984_);
lean_dec(v_declName_1979_);
lean_dec_ref(v_xs_1974_);
lean_dec(v_mvarId_1635_);
v___x_1997_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1, &l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1_once, _init_l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1997_, v___y_1975_, v___y_1976_, v___y_1977_, v___y_1978_);
v___y_1998_ = _res.v0;
v___y_1999_ = _res.v1;
}
lean_inc(v___y_1998_);
if (v_isShared_1987_ == 0)
{
lean_ctor_set(v___x_1986_, 0, v___y_1998_);
v___x_2001_ = v___x_1986_;
goto v_reusejp_2000_;
}
else
{
lean_object* v_reuseFailAlloc_2002_; 
v_reuseFailAlloc_2002_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2002_, 0, v___y_1998_);
v___x_2001_ = v_reuseFailAlloc_2002_;
goto v_reusejp_2000_;
}
v_reusejp_2000_:
{
v___y_1676_ = v___f_1991_;
v___y_1677_ = v___y_1978_;
v___y_1678_ = v___y_1977_;
v___y_1679_ = v___y_1975_;
v___y_1680_ = v___x_1990_;
v___y_1681_ = v___y_1976_;
v___y_1682_ = v___x_2001_;
v_a_1683_ = v___y_1998_;
goto v___jp_1675_;
}
}
}
else
{
lean_object* v___x_2003_; lean_object* v___x_2004_; uint8_t v___x_2005_; 
v___x_2003_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__6));
v___x_2004_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__9, &l_Lean_Meta_reduceSparseCasesOn___closed__9_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__9);
v___x_2005_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1988_, v_options_1983_, v___x_2004_);
if (v___x_2005_ == 0)
{
lean_object* v___x_2006_; uint8_t v___x_2007_; 
v___x_2006_ = l_Lean_trace_profiler;
v___x_2007_ = l_Lean_Option_get___at___00Lean_Meta_reduceSparseCasesOn_spec__5(v_options_1983_, v___x_2006_);
if (v___x_2007_ == 0)
{
if (v___x_2005_ == 0)
{
lean_object* v___x_2008_; lean_object* v___x_2009_; 
lean_del_object(v___x_1986_);
v___x_2008_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_splitSparseCasesOn___lam__0(v_val_1984_, v___x_1874_, v_xs_1974_, v_mvarId_1635_, v___x_2007_, v_declName_1979_, v_hasTrace_1989_, v___x_2008_, v___y_1975_, v___y_1976_, v___y_1977_, v___y_1978_);
v___x_2009_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2009_, 0, _res.v0);
}
lean_dec_ref(v_xs_1974_);
v___y_1667_ = v___f_1991_;
v___y_1668_ = v___y_1977_;
v___y_1669_ = v___y_1978_;
v___y_1670_ = v___y_1975_;
v___y_1671_ = v___x_1990_;
v___y_1672_ = v___y_1976_;
v___y_1673_ = v___x_2009_;
goto v___jp_1666_;
}
else
{
lean_object* v___x_2010_; lean_object* v___x_2012_; 
v___x_2010_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___closed__3, &l_Lean_Meta_splitSparseCasesOn___closed__3_once, _init_l_Lean_Meta_splitSparseCasesOn___closed__3);
lean_inc(v_mvarId_1635_);
if (v_isShared_1987_ == 0)
{
lean_ctor_set_tag(v___x_1986_, 2);
lean_ctor_set(v___x_1986_, 0, v_mvarId_1635_);
v___x_2012_ = v___x_1986_;
goto v_reusejp_2011_;
}
else
{
lean_object* v_reuseFailAlloc_2018_; 
v_reuseFailAlloc_2018_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2018_, 0, v_mvarId_1635_);
v___x_2012_ = v_reuseFailAlloc_2018_;
goto v_reusejp_2011_;
}
v_reusejp_2011_:
{
lean_object* v___x_2013_; lean_object* v___y_2014_; uint8_t v___y_2015_; 
v___x_2013_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2013_, 0, v___x_2010_);
lean_ctor_set(v___x_2013_, 1, v___x_2012_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0(v___x_1990_, v___x_2013_, v___y_1975_, v___y_1976_, v___y_1977_, v___y_1978_);
v___y_2014_ = _res.v0;
v___y_2015_ = _res.v1;
}
if (v___y_2015_ == 0)
{
lean_object* v___x_2016_; 
{
struct lean_results_1 _res = l_Lean_Meta_splitSparseCasesOn___lam__0(v_val_1984_, v___x_1874_, v_xs_1974_, v_mvarId_1635_, v___x_2007_, v_declName_1979_, v_hasTrace_1989_, v___y_2014_, v___y_1975_, v___y_1976_, v___y_1977_, v___y_1978_);
v___x_2016_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2016_, 0, _res.v0);
}
lean_dec_ref(v_xs_1974_);
v___y_1667_ = v___f_1991_;
v___y_1668_ = v___y_1977_;
v___y_1669_ = v___y_1978_;
v___y_1670_ = v___y_1975_;
v___y_1671_ = v___x_1990_;
v___y_1672_ = v___y_1976_;
v___y_1673_ = v___x_2016_;
goto v___jp_1666_;
}
else
{
lean_object* v___x_2017_; 
lean_dec(v_val_1984_);
lean_dec(v_declName_1979_);
lean_dec_ref(v_xs_1974_);
lean_dec(v_mvarId_1635_);
lean_inc(v___y_2014_);
v___x_2017_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2017_, 0, v___y_2014_);
v___y_1642_ = v___f_1991_;
v___y_1643_ = v___y_1978_;
v___y_1644_ = v___y_1977_;
v___y_1645_ = v___y_1975_;
v___y_1646_ = v___x_1990_;
v___y_1647_ = v___y_1976_;
v___y_1648_ = v___x_2017_;
v_a_1649_ = v___y_2014_;
goto v___jp_1641_;
}
}
}
}
else
{
lean_del_object(v___x_1986_);
v___y_1876_ = v_val_1984_;
v___y_1877_ = v_hasTrace_1989_;
v___y_1878_ = v_declName_1979_;
v___y_1879_ = v_xs_1974_;
v___y_1880_ = v___f_1991_;
v___y_1881_ = v_inheritedTraceOptions_1988_;
v___y_1882_ = v___x_2003_;
v___y_1883_ = v___y_1977_;
v___y_1884_ = v___y_1978_;
v___y_1885_ = v___y_1975_;
v___y_1886_ = v___x_1990_;
v___y_1887_ = v_hasTrace_1989_;
v___y_1888_ = v___x_2005_;
v___y_1889_ = v___y_1976_;
v___y_1890_ = v_options_1983_;
goto v___jp_1875_;
}
}
else
{
lean_del_object(v___x_1986_);
v___y_1876_ = v_val_1984_;
v___y_1877_ = v_hasTrace_1989_;
v___y_1878_ = v_declName_1979_;
v___y_1879_ = v_xs_1974_;
v___y_1880_ = v___f_1991_;
v___y_1881_ = v_inheritedTraceOptions_1988_;
v___y_1882_ = v___x_2003_;
v___y_1883_ = v___y_1977_;
v___y_1884_ = v___y_1978_;
v___y_1885_ = v___y_1975_;
v___y_1886_ = v___x_1990_;
v___y_1887_ = v_hasTrace_1989_;
v___y_1888_ = v___x_2005_;
v___y_1889_ = v___y_1976_;
v___y_1890_ = v_options_1983_;
goto v___jp_1875_;
}
}
}
}
else
{
lean_object* v___x_2020_; 
lean_dec(v___y_1980_);
lean_dec(v_declName_1979_);
lean_dec_ref(v_xs_1974_);
lean_dec(v_mvarId_1635_);
v___x_2020_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__11, &l_Lean_Meta_reduceSparseCasesOn___closed__11_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__11);
return l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_2020_, v___y_1975_, v___y_1976_, v___y_1977_, v___y_1978_);
}
}
else
{
uint8_t v_tag_2023_; 
lean_dec(v_declName_1979_);
lean_dec_ref(v_xs_1974_);
lean_dec(v_mvarId_1635_);
v_tag_2023_ = 1;
struct lean_results_1 _res = {v___y_1980_, v_tag_2023_};
return _res;
}
}
else
{
lean_object* v___x_2024_; 
lean_dec_ref(v_xs_1974_);
lean_dec_ref(v_f_1973_);
lean_dec(v_mvarId_1635_);
v___x_2024_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__13, &l_Lean_Meta_reduceSparseCasesOn___closed__13_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__13);
return l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_2024_, v___y_1975_, v___y_1976_, v___y_1977_, v___y_1978_);
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___boxed(lean_object* v_mvarId_2043_, lean_object* v_a_2044_, lean_object* v_a_2045_, lean_object* v_a_2046_, lean_object* v_a_2047_, lean_object* v_a_2048_){
_start:
{
lean_object* v_res_2049_; 
{
struct lean_results_1 _res = l_Lean_Meta_splitSparseCasesOn(v_mvarId_2043_, v_a_2044_, v_a_2045_, v_a_2046_, v_a_2047_);
v_res_2049_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2049_, 0, _res.v0);
}
lean_dec(v_a_2047_);
lean_dec_ref(v_a_2046_);
lean_dec(v_a_2045_);
lean_dec_ref(v_a_2044_);
return v_res_2049_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Rewrite(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Constructions_SparseCasesOn(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Constructions_SparseCasesOnEq(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_HasNotBit(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Cases(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Replace(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_SplitSparseCasesOn(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Constructions_SparseCasesOn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Constructions_SparseCasesOnEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_HasNotBit(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Cases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Replace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_SplitSparseCasesOn(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Rewrite(uint8_t builtin);
lean_object* initialize_Lean_Meta_Constructions_SparseCasesOn(uint8_t builtin);
lean_object* initialize_Lean_Meta_Constructions_SparseCasesOnEq(uint8_t builtin);
lean_object* initialize_Lean_Meta_HasNotBit(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Cases(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Replace(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_SplitSparseCasesOn(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Constructions_SparseCasesOn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Constructions_SparseCasesOnEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_HasNotBit(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Cases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Replace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_SplitSparseCasesOn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_SplitSparseCasesOn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_SplitSparseCasesOn(builtin);
}
#ifdef __cplusplus
}
#endif
