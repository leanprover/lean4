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
lean_object* l_Lean_MVarId_cases(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_rewrite(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_replaceTargetEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getSparseCasesOnEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_matchEqHEqLHS_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_MVarId_modifyTargetEqLHS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t l_Lean_Expr_isFVar(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
double lean_float_of_nat(lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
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
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getSparseCasesOnInfo___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_isConstructorApp_x27_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_mkRawNatLit(lean_object*);
lean_object* l_Lean_mkHasNotBitProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(2, 1, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq___closed__0 = (const lean_object*)&l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_reduceSparseCasesOn_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_reduceSparseCasesOn_spec__5___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_reduceSparseCasesOn___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "splitSparseCasesOn"};
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_reduceSparseCasesOn___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_reduceSparseCasesOn_spec__2(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_reduceSparseCasesOn_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__0_value;
static const lean_string_object l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "Major premise is not a constructor application:"};
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__1 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__1_value;
static lean_once_cell_t l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = "Not enough arguments for sparse casesOn application"};
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__0_value;
static lean_once_cell_t l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__11(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__11___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__12(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__12___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__9_spec__10(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__9_spec__10___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__0;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__1 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__1_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__2;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static double l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_reduceSparseCasesOn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_unfoldDefinition___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__0 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__0_value;
static const lean_closure_object l_Lean_Meta_reduceSparseCasesOn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_reduceSparseCasesOn___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__1 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__1_value;
static lean_once_cell_t l_Lean_Meta_reduceSparseCasesOn___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_Meta_reduceSparseCasesOn___closed__2;
static const lean_string_object l_Lean_Meta_reduceSparseCasesOn___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__3 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__3_value;
static const lean_string_object l_Lean_Meta_reduceSparseCasesOn___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Match"};
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__4 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__4_value;
static const lean_string_object l_Lean_Meta_reduceSparseCasesOn___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "matchEqs"};
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__5 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__5_value;
static const lean_ctor_object l_Lean_Meta_reduceSparseCasesOn___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__3_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l_Lean_Meta_reduceSparseCasesOn___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__4_value),LEAN_SCALAR_PTR_LITERAL(250, 1, 225, 180, 135, 246, 184, 244)}};
static const lean_ctor_object l_Lean_Meta_reduceSparseCasesOn___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__6_value_aux_1),((lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__5_value),LEAN_SCALAR_PTR_LITERAL(142, 18, 82, 91, 15, 164, 75, 57)}};
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__6 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__6_value;
static const lean_string_object l_Lean_Meta_reduceSparseCasesOn___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__7 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__7_value;
static const lean_string_object l_Lean_Meta_reduceSparseCasesOn___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__8 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__8_value;
static const lean_ctor_object l_Lean_Meta_reduceSparseCasesOn___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__8_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__9 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__9_value;
static lean_once_cell_t l_Lean_Meta_reduceSparseCasesOn___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__10;
static const lean_string_object l_Lean_Meta_reduceSparseCasesOn___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Not a sparse casesOn application"};
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__11 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__11_value;
static lean_once_cell_t l_Lean_Meta_reduceSparseCasesOn___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__12;
static const lean_string_object l_Lean_Meta_reduceSparseCasesOn___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Not a const application"};
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__13 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__13_value;
static lean_once_cell_t l_Lean_Meta_reduceSparseCasesOn___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__14;
static const lean_string_object l_Lean_Meta_reduceSparseCasesOn___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Target not an equality"};
static const lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__15 = (const lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__15_value;
static lean_once_cell_t l_Lean_Meta_reduceSparseCasesOn___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_reduceSparseCasesOn___closed__16;
LEAN_EXPORT lean_object* l_Lean_Meta_reduceSparseCasesOn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_reduceSparseCasesOn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_splitSparseCasesOn_spec__1(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 50, .m_data = "Unexpected number of fields for catch-all branch: "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5(lean_object*, lean_object*, uint8_t, uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_splitSparseCasesOn___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_splitSparseCasesOn___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_splitSparseCasesOn___lam__0___closed__0_value;
static const lean_string_object l_Lean_Meta_splitSparseCasesOn___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Major premise is not a free variable:"};
static const lean_object* l_Lean_Meta_splitSparseCasesOn___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_splitSparseCasesOn___lam__0___closed__1_value;
static lean_once_cell_t l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4(lean_object*, lean_object*, uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3(lean_object*, lean_object*, uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_splitSparseCasesOn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "splitSparseCasesOn failed"};
static const lean_object* l_Lean_Meta_splitSparseCasesOn___closed__0 = (const lean_object*)&l_Lean_Meta_splitSparseCasesOn___closed__0_value;
static lean_once_cell_t l_Lean_Meta_splitSparseCasesOn___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_splitSparseCasesOn___closed__1;
static const lean_string_object l_Lean_Meta_splitSparseCasesOn___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "splitSparseCasesOn running on\n"};
static const lean_object* l_Lean_Meta_splitSparseCasesOn___closed__2 = (const lean_object*)&l_Lean_Meta_splitSparseCasesOn___closed__2_value;
static lean_once_cell_t l_Lean_Meta_splitSparseCasesOn___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_splitSparseCasesOn___closed__3;
static const lean_closure_object l_Lean_Meta_splitSparseCasesOn___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_splitSparseCasesOn___lam__1___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__6_value)} };
static const lean_object* l_Lean_Meta_splitSparseCasesOn___closed__4 = (const lean_object*)&l_Lean_Meta_splitSparseCasesOn___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq(lean_object* v_goal_6_, lean_object* v_eq_7_, uint8_t v_symm_8_, lean_object* v_a_9_, lean_object* v_a_10_, lean_object* v_a_11_, lean_object* v_a_12_){
_start:
{
lean_object* v___x_14_; 
lean_inc(v_goal_6_);
v___x_14_ = l_Lean_MVarId_getType(v_goal_6_, v_a_9_, v_a_10_, v_a_11_, v_a_12_);
if (lean_obj_tag(v___x_14_) == 0)
{
lean_object* v_a_15_; lean_object* v___x_16_; lean_object* v___x_17_; 
v_a_15_ = lean_ctor_get(v___x_14_, 0);
lean_inc(v_a_15_);
lean_dec_ref_known(v___x_14_, 1);
v___x_16_ = ((lean_object*)(l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq___closed__0));
lean_inc(v_goal_6_);
v___x_17_ = l_Lean_MVarId_rewrite(v_goal_6_, v_a_15_, v_eq_7_, v_symm_8_, v___x_16_, v_a_9_, v_a_10_, v_a_11_, v_a_12_);
if (lean_obj_tag(v___x_17_) == 0)
{
lean_object* v_a_18_; lean_object* v_eNew_19_; lean_object* v_eqProof_20_; lean_object* v___x_21_; 
v_a_18_ = lean_ctor_get(v___x_17_, 0);
lean_inc(v_a_18_);
lean_dec_ref_known(v___x_17_, 1);
v_eNew_19_ = lean_ctor_get(v_a_18_, 0);
lean_inc_ref(v_eNew_19_);
v_eqProof_20_ = lean_ctor_get(v_a_18_, 1);
lean_inc_ref(v_eqProof_20_);
lean_dec(v_a_18_);
v___x_21_ = l_Lean_MVarId_replaceTargetEq(v_goal_6_, v_eNew_19_, v_eqProof_20_, v_a_9_, v_a_10_, v_a_11_, v_a_12_);
return v___x_21_;
}
else
{
lean_object* v_a_22_; lean_object* v___x_24_; uint8_t v_isShared_25_; uint8_t v_isSharedCheck_29_; 
lean_dec(v_goal_6_);
v_a_22_ = lean_ctor_get(v___x_17_, 0);
v_isSharedCheck_29_ = !lean_is_exclusive(v___x_17_);
if (v_isSharedCheck_29_ == 0)
{
v___x_24_ = v___x_17_;
v_isShared_25_ = v_isSharedCheck_29_;
goto v_resetjp_23_;
}
else
{
lean_inc(v_a_22_);
lean_dec(v___x_17_);
v___x_24_ = lean_box(0);
v_isShared_25_ = v_isSharedCheck_29_;
goto v_resetjp_23_;
}
v_resetjp_23_:
{
lean_object* v___x_27_; 
if (v_isShared_25_ == 0)
{
v___x_27_ = v___x_24_;
goto v_reusejp_26_;
}
else
{
lean_object* v_reuseFailAlloc_28_; 
v_reuseFailAlloc_28_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_28_, 0, v_a_22_);
v___x_27_ = v_reuseFailAlloc_28_;
goto v_reusejp_26_;
}
v_reusejp_26_:
{
return v___x_27_;
}
}
}
}
else
{
lean_object* v_a_30_; lean_object* v___x_32_; uint8_t v_isShared_33_; uint8_t v_isSharedCheck_37_; 
lean_dec_ref(v_eq_7_);
lean_dec(v_goal_6_);
v_a_30_ = lean_ctor_get(v___x_14_, 0);
v_isSharedCheck_37_ = !lean_is_exclusive(v___x_14_);
if (v_isSharedCheck_37_ == 0)
{
v___x_32_ = v___x_14_;
v_isShared_33_ = v_isSharedCheck_37_;
goto v_resetjp_31_;
}
else
{
lean_inc(v_a_30_);
lean_dec(v___x_14_);
v___x_32_ = lean_box(0);
v_isShared_33_ = v_isSharedCheck_37_;
goto v_resetjp_31_;
}
v_resetjp_31_:
{
lean_object* v___x_35_; 
if (v_isShared_33_ == 0)
{
v___x_35_ = v___x_32_;
goto v_reusejp_34_;
}
else
{
lean_object* v_reuseFailAlloc_36_; 
v_reuseFailAlloc_36_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_36_, 0, v_a_30_);
v___x_35_ = v_reuseFailAlloc_36_;
goto v_reusejp_34_;
}
v_reusejp_34_:
{
return v___x_35_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq___boxed(lean_object* v_goal_38_, lean_object* v_eq_39_, lean_object* v_symm_40_, lean_object* v_a_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_){
_start:
{
uint8_t v_symm_boxed_46_; lean_object* v_res_47_; 
v_symm_boxed_46_ = lean_unbox(v_symm_40_);
v_res_47_ = l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq(v_goal_38_, v_eq_39_, v_symm_boxed_46_, v_a_41_, v_a_42_, v_a_43_, v_a_44_);
lean_dec(v_a_44_);
lean_dec_ref(v_a_43_);
lean_dec(v_a_42_);
lean_dec_ref(v_a_41_);
return v_res_47_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; 
v___x_48_ = lean_unsigned_to_nat(32u);
v___x_49_ = lean_mk_empty_array_with_capacity(v___x_48_);
v___x_50_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_50_, 0, v___x_49_);
return v___x_50_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg___closed__1(void){
_start:
{
size_t v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; 
v___x_51_ = ((size_t)5ULL);
v___x_52_ = lean_unsigned_to_nat(0u);
v___x_53_ = lean_unsigned_to_nat(32u);
v___x_54_ = lean_mk_empty_array_with_capacity(v___x_53_);
v___x_55_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg___closed__0);
v___x_56_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_56_, 0, v___x_55_);
lean_ctor_set(v___x_56_, 1, v___x_54_);
lean_ctor_set(v___x_56_, 2, v___x_52_);
lean_ctor_set(v___x_56_, 3, v___x_52_);
lean_ctor_set_usize(v___x_56_, 4, v___x_51_);
return v___x_56_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg(lean_object* v___y_57_){
_start:
{
lean_object* v___x_59_; lean_object* v_traceState_60_; lean_object* v_traces_61_; lean_object* v___x_62_; lean_object* v_traceState_63_; lean_object* v_env_64_; lean_object* v_nextMacroScope_65_; lean_object* v_ngen_66_; lean_object* v_auxDeclNGen_67_; lean_object* v_cache_68_; lean_object* v_recordedDeps_69_; lean_object* v_messages_70_; lean_object* v_infoState_71_; lean_object* v_snapshotTasks_72_; lean_object* v___x_74_; uint8_t v_isShared_75_; uint8_t v_isSharedCheck_91_; 
v___x_59_ = lean_st_ref_get(v___y_57_);
v_traceState_60_ = lean_ctor_get(v___x_59_, 4);
lean_inc_ref(v_traceState_60_);
lean_dec(v___x_59_);
v_traces_61_ = lean_ctor_get(v_traceState_60_, 0);
lean_inc_ref(v_traces_61_);
lean_dec_ref(v_traceState_60_);
v___x_62_ = lean_st_ref_take(v___y_57_);
v_traceState_63_ = lean_ctor_get(v___x_62_, 4);
v_env_64_ = lean_ctor_get(v___x_62_, 0);
v_nextMacroScope_65_ = lean_ctor_get(v___x_62_, 1);
v_ngen_66_ = lean_ctor_get(v___x_62_, 2);
v_auxDeclNGen_67_ = lean_ctor_get(v___x_62_, 3);
v_cache_68_ = lean_ctor_get(v___x_62_, 5);
v_recordedDeps_69_ = lean_ctor_get(v___x_62_, 6);
v_messages_70_ = lean_ctor_get(v___x_62_, 7);
v_infoState_71_ = lean_ctor_get(v___x_62_, 8);
v_snapshotTasks_72_ = lean_ctor_get(v___x_62_, 9);
v_isSharedCheck_91_ = !lean_is_exclusive(v___x_62_);
if (v_isSharedCheck_91_ == 0)
{
v___x_74_ = v___x_62_;
v_isShared_75_ = v_isSharedCheck_91_;
goto v_resetjp_73_;
}
else
{
lean_inc(v_snapshotTasks_72_);
lean_inc(v_infoState_71_);
lean_inc(v_messages_70_);
lean_inc(v_recordedDeps_69_);
lean_inc(v_cache_68_);
lean_inc(v_traceState_63_);
lean_inc(v_auxDeclNGen_67_);
lean_inc(v_ngen_66_);
lean_inc(v_nextMacroScope_65_);
lean_inc(v_env_64_);
lean_dec(v___x_62_);
v___x_74_ = lean_box(0);
v_isShared_75_ = v_isSharedCheck_91_;
goto v_resetjp_73_;
}
v_resetjp_73_:
{
uint64_t v_tid_76_; lean_object* v___x_78_; uint8_t v_isShared_79_; uint8_t v_isSharedCheck_89_; 
v_tid_76_ = lean_ctor_get_uint64(v_traceState_63_, sizeof(void*)*1);
v_isSharedCheck_89_ = !lean_is_exclusive(v_traceState_63_);
if (v_isSharedCheck_89_ == 0)
{
lean_object* v_unused_90_; 
v_unused_90_ = lean_ctor_get(v_traceState_63_, 0);
lean_dec(v_unused_90_);
v___x_78_ = v_traceState_63_;
v_isShared_79_ = v_isSharedCheck_89_;
goto v_resetjp_77_;
}
else
{
lean_dec(v_traceState_63_);
v___x_78_ = lean_box(0);
v_isShared_79_ = v_isSharedCheck_89_;
goto v_resetjp_77_;
}
v_resetjp_77_:
{
lean_object* v___x_80_; lean_object* v___x_82_; 
v___x_80_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg___closed__1);
if (v_isShared_79_ == 0)
{
lean_ctor_set(v___x_78_, 0, v___x_80_);
v___x_82_ = v___x_78_;
goto v_reusejp_81_;
}
else
{
lean_object* v_reuseFailAlloc_88_; 
v_reuseFailAlloc_88_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_88_, 0, v___x_80_);
lean_ctor_set_uint64(v_reuseFailAlloc_88_, sizeof(void*)*1, v_tid_76_);
v___x_82_ = v_reuseFailAlloc_88_;
goto v_reusejp_81_;
}
v_reusejp_81_:
{
lean_object* v___x_84_; 
if (v_isShared_75_ == 0)
{
lean_ctor_set(v___x_74_, 4, v___x_82_);
v___x_84_ = v___x_74_;
goto v_reusejp_83_;
}
else
{
lean_object* v_reuseFailAlloc_87_; 
v_reuseFailAlloc_87_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_87_, 0, v_env_64_);
lean_ctor_set(v_reuseFailAlloc_87_, 1, v_nextMacroScope_65_);
lean_ctor_set(v_reuseFailAlloc_87_, 2, v_ngen_66_);
lean_ctor_set(v_reuseFailAlloc_87_, 3, v_auxDeclNGen_67_);
lean_ctor_set(v_reuseFailAlloc_87_, 4, v___x_82_);
lean_ctor_set(v_reuseFailAlloc_87_, 5, v_cache_68_);
lean_ctor_set(v_reuseFailAlloc_87_, 6, v_recordedDeps_69_);
lean_ctor_set(v_reuseFailAlloc_87_, 7, v_messages_70_);
lean_ctor_set(v_reuseFailAlloc_87_, 8, v_infoState_71_);
lean_ctor_set(v_reuseFailAlloc_87_, 9, v_snapshotTasks_72_);
v___x_84_ = v_reuseFailAlloc_87_;
goto v_reusejp_83_;
}
v_reusejp_83_:
{
lean_object* v___x_85_; lean_object* v___x_86_; 
v___x_85_ = lean_st_ref_put(v___y_57_, v___x_84_);
v___x_86_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_86_, 0, v_traces_61_);
return v___x_86_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg___boxed(lean_object* v___y_92_, lean_object* v___y_93_){
_start:
{
lean_object* v_res_94_; 
v_res_94_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg(v___y_92_);
lean_dec(v___y_92_);
return v_res_94_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4(lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_){
_start:
{
lean_object* v___x_100_; 
v___x_100_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg(v___y_98_);
return v___x_100_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___boxed(lean_object* v___y_101_, lean_object* v___y_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_){
_start:
{
lean_object* v_res_106_; 
v_res_106_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4(v___y_101_, v___y_102_, v___y_103_, v___y_104_);
lean_dec(v___y_104_);
lean_dec_ref(v___y_103_);
lean_dec(v___y_102_);
lean_dec_ref(v___y_101_);
return v_res_106_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_reduceSparseCasesOn_spec__5(lean_object* v_opts_107_, lean_object* v_opt_108_){
_start:
{
lean_object* v_name_109_; lean_object* v_defValue_110_; lean_object* v_map_111_; lean_object* v___x_112_; 
v_name_109_ = lean_ctor_get(v_opt_108_, 0);
v_defValue_110_ = lean_ctor_get(v_opt_108_, 1);
v_map_111_ = lean_ctor_get(v_opts_107_, 0);
v___x_112_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_111_, v_name_109_);
if (lean_obj_tag(v___x_112_) == 0)
{
uint8_t v___x_113_; 
v___x_113_ = lean_unbox(v_defValue_110_);
return v___x_113_;
}
else
{
lean_object* v_val_114_; 
v_val_114_ = lean_ctor_get(v___x_112_, 0);
lean_inc(v_val_114_);
lean_dec_ref_known(v___x_112_, 1);
if (lean_obj_tag(v_val_114_) == 1)
{
uint8_t v_v_115_; 
v_v_115_ = lean_ctor_get_uint8(v_val_114_, 0);
lean_dec_ref_known(v_val_114_, 0);
return v_v_115_;
}
else
{
uint8_t v___x_116_; 
lean_dec(v_val_114_);
v___x_116_ = lean_unbox(v_defValue_110_);
return v___x_116_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_reduceSparseCasesOn_spec__5___boxed(lean_object* v_opts_117_, lean_object* v_opt_118_){
_start:
{
uint8_t v_res_119_; lean_object* v_r_120_; 
v_res_119_ = l_Lean_Option_get___at___00Lean_Meta_reduceSparseCasesOn_spec__5(v_opts_117_, v_opt_118_);
lean_dec_ref(v_opt_118_);
lean_dec_ref(v_opts_117_);
v_r_120_ = lean_box(v_res_119_);
return v_r_120_;
}
}
static lean_object* _init_l_Lean_Meta_reduceSparseCasesOn___lam__0___closed__1(void){
_start:
{
lean_object* v___x_122_; lean_object* v___x_123_; 
v___x_122_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___lam__0___closed__0));
v___x_123_ = l_Lean_stringToMessageData(v___x_122_);
return v___x_123_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__0(lean_object* v_x_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_){
_start:
{
lean_object* v___x_130_; lean_object* v___x_131_; 
v___x_130_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___lam__0___closed__1, &l_Lean_Meta_reduceSparseCasesOn___lam__0___closed__1_once, _init_l_Lean_Meta_reduceSparseCasesOn___lam__0___closed__1);
v___x_131_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_131_, 0, v___x_130_);
return v___x_131_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__0___boxed(lean_object* v_x_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_){
_start:
{
lean_object* v_res_138_; 
v_res_138_ = l_Lean_Meta_reduceSparseCasesOn___lam__0(v_x_132_, v___y_133_, v___y_134_, v___y_135_, v___y_136_);
lean_dec(v___y_136_);
lean_dec_ref(v___y_135_);
lean_dec(v___y_134_);
lean_dec_ref(v___y_133_);
lean_dec_ref(v_x_132_);
return v_res_138_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_reduceSparseCasesOn_spec__1_spec__2(lean_object* v_a_139_, lean_object* v_as_140_, size_t v_i_141_, size_t v_stop_142_){
_start:
{
uint8_t v___x_143_; 
v___x_143_ = lean_usize_dec_eq(v_i_141_, v_stop_142_);
if (v___x_143_ == 0)
{
lean_object* v___x_144_; uint8_t v___x_145_; 
v___x_144_ = lean_array_uget_borrowed(v_as_140_, v_i_141_);
v___x_145_ = lean_name_eq(v_a_139_, v___x_144_);
if (v___x_145_ == 0)
{
size_t v___x_146_; size_t v___x_147_; 
v___x_146_ = ((size_t)1ULL);
v___x_147_ = lean_usize_add(v_i_141_, v___x_146_);
v_i_141_ = v___x_147_;
goto _start;
}
else
{
return v___x_145_;
}
}
else
{
uint8_t v___x_149_; 
v___x_149_ = 0;
return v___x_149_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_reduceSparseCasesOn_spec__1_spec__2___boxed(lean_object* v_a_150_, lean_object* v_as_151_, lean_object* v_i_152_, lean_object* v_stop_153_){
_start:
{
size_t v_i_boxed_154_; size_t v_stop_boxed_155_; uint8_t v_res_156_; lean_object* v_r_157_; 
v_i_boxed_154_ = lean_unbox_usize(v_i_152_);
lean_dec(v_i_152_);
v_stop_boxed_155_ = lean_unbox_usize(v_stop_153_);
lean_dec(v_stop_153_);
v_res_156_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_reduceSparseCasesOn_spec__1_spec__2(v_a_150_, v_as_151_, v_i_boxed_154_, v_stop_boxed_155_);
lean_dec_ref(v_as_151_);
lean_dec(v_a_150_);
v_r_157_ = lean_box(v_res_156_);
return v_r_157_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Meta_reduceSparseCasesOn_spec__1(lean_object* v_as_158_, lean_object* v_a_159_){
_start:
{
lean_object* v___x_160_; lean_object* v___x_161_; uint8_t v___x_162_; 
v___x_160_ = lean_unsigned_to_nat(0u);
v___x_161_ = lean_array_get_size(v_as_158_);
v___x_162_ = lean_nat_dec_lt(v___x_160_, v___x_161_);
if (v___x_162_ == 0)
{
return v___x_162_;
}
else
{
size_t v___x_163_; size_t v___x_164_; uint8_t v___x_165_; 
v___x_163_ = ((size_t)0ULL);
v___x_164_ = lean_usize_of_nat(v___x_161_);
v___x_165_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_reduceSparseCasesOn_spec__1_spec__2(v_a_159_, v_as_158_, v___x_163_, v___x_164_);
return v___x_165_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Meta_reduceSparseCasesOn_spec__1___boxed(lean_object* v_as_166_, lean_object* v_a_167_){
_start:
{
uint8_t v_res_168_; lean_object* v_r_169_; 
v_res_168_ = l_Array_contains___at___00Lean_Meta_reduceSparseCasesOn_spec__1(v_as_166_, v_a_167_);
lean_dec(v_a_167_);
lean_dec_ref(v_as_166_);
v_r_169_ = lean_box(v_res_168_);
return v_r_169_;
}
}
static lean_object* _init_l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_170_; 
v___x_170_ = l_instMonadEIO___redArg();
return v___x_170_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0(lean_object* v_msg_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_){
_start:
{
lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v_toApplicative_183_; lean_object* v___x_185_; uint8_t v_isShared_186_; uint8_t v_isSharedCheck_244_; 
v___x_181_ = lean_obj_once(&l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__0, &l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__0_once, _init_l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__0);
v___x_182_ = l_StateRefT_x27_instMonad___redArg(v___x_181_);
v_toApplicative_183_ = lean_ctor_get(v___x_182_, 0);
v_isSharedCheck_244_ = !lean_is_exclusive(v___x_182_);
if (v_isSharedCheck_244_ == 0)
{
lean_object* v_unused_245_; 
v_unused_245_ = lean_ctor_get(v___x_182_, 1);
lean_dec(v_unused_245_);
v___x_185_ = v___x_182_;
v_isShared_186_ = v_isSharedCheck_244_;
goto v_resetjp_184_;
}
else
{
lean_inc(v_toApplicative_183_);
lean_dec(v___x_182_);
v___x_185_ = lean_box(0);
v_isShared_186_ = v_isSharedCheck_244_;
goto v_resetjp_184_;
}
v_resetjp_184_:
{
lean_object* v_toFunctor_187_; lean_object* v_toSeq_188_; lean_object* v_toSeqLeft_189_; lean_object* v_toSeqRight_190_; lean_object* v___x_192_; uint8_t v_isShared_193_; uint8_t v_isSharedCheck_242_; 
v_toFunctor_187_ = lean_ctor_get(v_toApplicative_183_, 0);
v_toSeq_188_ = lean_ctor_get(v_toApplicative_183_, 2);
v_toSeqLeft_189_ = lean_ctor_get(v_toApplicative_183_, 3);
v_toSeqRight_190_ = lean_ctor_get(v_toApplicative_183_, 4);
v_isSharedCheck_242_ = !lean_is_exclusive(v_toApplicative_183_);
if (v_isSharedCheck_242_ == 0)
{
lean_object* v_unused_243_; 
v_unused_243_ = lean_ctor_get(v_toApplicative_183_, 1);
lean_dec(v_unused_243_);
v___x_192_ = v_toApplicative_183_;
v_isShared_193_ = v_isSharedCheck_242_;
goto v_resetjp_191_;
}
else
{
lean_inc(v_toSeqRight_190_);
lean_inc(v_toSeqLeft_189_);
lean_inc(v_toSeq_188_);
lean_inc(v_toFunctor_187_);
lean_dec(v_toApplicative_183_);
v___x_192_ = lean_box(0);
v_isShared_193_ = v_isSharedCheck_242_;
goto v_resetjp_191_;
}
v_resetjp_191_:
{
lean_object* v___f_194_; lean_object* v___f_195_; lean_object* v___f_196_; lean_object* v___f_197_; lean_object* v___x_198_; lean_object* v___f_199_; lean_object* v___f_200_; lean_object* v___f_201_; lean_object* v___x_203_; 
v___f_194_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__1));
v___f_195_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__2));
lean_inc_ref(v_toFunctor_187_);
v___f_196_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_196_, 0, v_toFunctor_187_);
v___f_197_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_197_, 0, v_toFunctor_187_);
v___x_198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_198_, 0, v___f_196_);
lean_ctor_set(v___x_198_, 1, v___f_197_);
v___f_199_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_199_, 0, v_toSeqRight_190_);
v___f_200_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_200_, 0, v_toSeqLeft_189_);
v___f_201_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_201_, 0, v_toSeq_188_);
if (v_isShared_193_ == 0)
{
lean_ctor_set(v___x_192_, 4, v___f_199_);
lean_ctor_set(v___x_192_, 3, v___f_200_);
lean_ctor_set(v___x_192_, 2, v___f_201_);
lean_ctor_set(v___x_192_, 1, v___f_194_);
lean_ctor_set(v___x_192_, 0, v___x_198_);
v___x_203_ = v___x_192_;
goto v_reusejp_202_;
}
else
{
lean_object* v_reuseFailAlloc_241_; 
v_reuseFailAlloc_241_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_241_, 0, v___x_198_);
lean_ctor_set(v_reuseFailAlloc_241_, 1, v___f_194_);
lean_ctor_set(v_reuseFailAlloc_241_, 2, v___f_201_);
lean_ctor_set(v_reuseFailAlloc_241_, 3, v___f_200_);
lean_ctor_set(v_reuseFailAlloc_241_, 4, v___f_199_);
v___x_203_ = v_reuseFailAlloc_241_;
goto v_reusejp_202_;
}
v_reusejp_202_:
{
lean_object* v___x_205_; 
if (v_isShared_186_ == 0)
{
lean_ctor_set(v___x_185_, 1, v___f_195_);
lean_ctor_set(v___x_185_, 0, v___x_203_);
v___x_205_ = v___x_185_;
goto v_reusejp_204_;
}
else
{
lean_object* v_reuseFailAlloc_240_; 
v_reuseFailAlloc_240_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_240_, 0, v___x_203_);
lean_ctor_set(v_reuseFailAlloc_240_, 1, v___f_195_);
v___x_205_ = v_reuseFailAlloc_240_;
goto v_reusejp_204_;
}
v_reusejp_204_:
{
lean_object* v___x_206_; lean_object* v_toApplicative_207_; lean_object* v___x_209_; uint8_t v_isShared_210_; uint8_t v_isSharedCheck_238_; 
v___x_206_ = l_StateRefT_x27_instMonad___redArg(v___x_205_);
v_toApplicative_207_ = lean_ctor_get(v___x_206_, 0);
v_isSharedCheck_238_ = !lean_is_exclusive(v___x_206_);
if (v_isSharedCheck_238_ == 0)
{
lean_object* v_unused_239_; 
v_unused_239_ = lean_ctor_get(v___x_206_, 1);
lean_dec(v_unused_239_);
v___x_209_ = v___x_206_;
v_isShared_210_ = v_isSharedCheck_238_;
goto v_resetjp_208_;
}
else
{
lean_inc(v_toApplicative_207_);
lean_dec(v___x_206_);
v___x_209_ = lean_box(0);
v_isShared_210_ = v_isSharedCheck_238_;
goto v_resetjp_208_;
}
v_resetjp_208_:
{
lean_object* v_toFunctor_211_; lean_object* v_toSeq_212_; lean_object* v_toSeqLeft_213_; lean_object* v_toSeqRight_214_; lean_object* v___x_216_; uint8_t v_isShared_217_; uint8_t v_isSharedCheck_236_; 
v_toFunctor_211_ = lean_ctor_get(v_toApplicative_207_, 0);
v_toSeq_212_ = lean_ctor_get(v_toApplicative_207_, 2);
v_toSeqLeft_213_ = lean_ctor_get(v_toApplicative_207_, 3);
v_toSeqRight_214_ = lean_ctor_get(v_toApplicative_207_, 4);
v_isSharedCheck_236_ = !lean_is_exclusive(v_toApplicative_207_);
if (v_isSharedCheck_236_ == 0)
{
lean_object* v_unused_237_; 
v_unused_237_ = lean_ctor_get(v_toApplicative_207_, 1);
lean_dec(v_unused_237_);
v___x_216_ = v_toApplicative_207_;
v_isShared_217_ = v_isSharedCheck_236_;
goto v_resetjp_215_;
}
else
{
lean_inc(v_toSeqRight_214_);
lean_inc(v_toSeqLeft_213_);
lean_inc(v_toSeq_212_);
lean_inc(v_toFunctor_211_);
lean_dec(v_toApplicative_207_);
v___x_216_ = lean_box(0);
v_isShared_217_ = v_isSharedCheck_236_;
goto v_resetjp_215_;
}
v_resetjp_215_:
{
lean_object* v___f_218_; lean_object* v___f_219_; lean_object* v___f_220_; lean_object* v___f_221_; lean_object* v___x_222_; lean_object* v___f_223_; lean_object* v___f_224_; lean_object* v___f_225_; lean_object* v___x_227_; 
v___f_218_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__3));
v___f_219_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___closed__4));
lean_inc_ref(v_toFunctor_211_);
v___f_220_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_220_, 0, v_toFunctor_211_);
v___f_221_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_221_, 0, v_toFunctor_211_);
v___x_222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_222_, 0, v___f_220_);
lean_ctor_set(v___x_222_, 1, v___f_221_);
v___f_223_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_223_, 0, v_toSeqRight_214_);
v___f_224_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_224_, 0, v_toSeqLeft_213_);
v___f_225_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_225_, 0, v_toSeq_212_);
if (v_isShared_217_ == 0)
{
lean_ctor_set(v___x_216_, 4, v___f_223_);
lean_ctor_set(v___x_216_, 3, v___f_224_);
lean_ctor_set(v___x_216_, 2, v___f_225_);
lean_ctor_set(v___x_216_, 1, v___f_218_);
lean_ctor_set(v___x_216_, 0, v___x_222_);
v___x_227_ = v___x_216_;
goto v_reusejp_226_;
}
else
{
lean_object* v_reuseFailAlloc_235_; 
v_reuseFailAlloc_235_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_235_, 0, v___x_222_);
lean_ctor_set(v_reuseFailAlloc_235_, 1, v___f_218_);
lean_ctor_set(v_reuseFailAlloc_235_, 2, v___f_225_);
lean_ctor_set(v_reuseFailAlloc_235_, 3, v___f_224_);
lean_ctor_set(v_reuseFailAlloc_235_, 4, v___f_223_);
v___x_227_ = v_reuseFailAlloc_235_;
goto v_reusejp_226_;
}
v_reusejp_226_:
{
lean_object* v___x_229_; 
if (v_isShared_210_ == 0)
{
lean_ctor_set(v___x_209_, 1, v___f_219_);
lean_ctor_set(v___x_209_, 0, v___x_227_);
v___x_229_ = v___x_209_;
goto v_reusejp_228_;
}
else
{
lean_object* v_reuseFailAlloc_234_; 
v_reuseFailAlloc_234_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_234_, 0, v___x_227_);
lean_ctor_set(v_reuseFailAlloc_234_, 1, v___f_219_);
v___x_229_ = v_reuseFailAlloc_234_;
goto v_reusejp_228_;
}
v_reusejp_228_:
{
lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_10414__overap_232_; lean_object* v___x_233_; 
v___x_230_ = lean_box(0);
v___x_231_ = l_instInhabitedOfMonad___redArg(v___x_229_, v___x_230_);
v___x_10414__overap_232_ = lean_panic_fn_borrowed(v___x_231_, v_msg_175_);
lean_dec(v___x_231_);
lean_inc(v___y_179_);
lean_inc_ref(v___y_178_);
lean_inc(v___y_177_);
lean_inc_ref(v___y_176_);
v___x_233_ = lean_apply_5(v___x_10414__overap_232_, v___y_176_, v___y_177_, v___y_178_, v___y_179_, lean_box(0));
return v___x_233_;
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0___boxed(lean_object* v_msg_246_, lean_object* v___y_247_, lean_object* v___y_248_, lean_object* v___y_249_, lean_object* v___y_250_, lean_object* v___y_251_){
_start:
{
lean_object* v_res_252_; 
v_res_252_ = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0(v_msg_246_, v___y_247_, v___y_248_, v___y_249_, v___y_250_);
lean_dec(v___y_250_);
lean_dec_ref(v___y_249_);
lean_dec(v___y_248_);
lean_dec_ref(v___y_247_);
return v_res_252_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3_spec__5(lean_object* v_msgData_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_, lean_object* v___y_257_){
_start:
{
lean_object* v___x_259_; lean_object* v_env_260_; uint8_t v___x_261_; lean_object* v_env_262_; lean_object* v___x_263_; lean_object* v_toCold_264_; lean_object* v_mctx_265_; lean_object* v_lctx_266_; lean_object* v_options_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; 
v___x_259_ = lean_st_ref_get(v___y_257_);
v_env_260_ = lean_ctor_get(v___x_259_, 0);
lean_inc_ref(v_env_260_);
lean_dec(v___x_259_);
v___x_261_ = 0;
v_env_262_ = l_Lean_Environment_setRecordingDeps(v_env_260_, v___x_261_);
v___x_263_ = lean_st_ref_get(v___y_255_);
v_toCold_264_ = lean_ctor_get(v___y_256_, 0);
v_mctx_265_ = lean_ctor_get(v___x_263_, 0);
lean_inc_ref(v_mctx_265_);
lean_dec(v___x_263_);
v_lctx_266_ = lean_ctor_get(v___y_254_, 2);
v_options_267_ = lean_ctor_get(v_toCold_264_, 2);
lean_inc_ref(v_options_267_);
lean_inc_ref(v_lctx_266_);
v___x_268_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_268_, 0, v_env_262_);
lean_ctor_set(v___x_268_, 1, v_mctx_265_);
lean_ctor_set(v___x_268_, 2, v_lctx_266_);
lean_ctor_set(v___x_268_, 3, v_options_267_);
v___x_269_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_269_, 0, v___x_268_);
lean_ctor_set(v___x_269_, 1, v_msgData_253_);
v___x_270_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_270_, 0, v___x_269_);
return v___x_270_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3_spec__5___boxed(lean_object* v_msgData_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_, lean_object* v___y_276_){
_start:
{
lean_object* v_res_277_; 
v_res_277_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3_spec__5(v_msgData_271_, v___y_272_, v___y_273_, v___y_274_, v___y_275_);
lean_dec(v___y_275_);
lean_dec_ref(v___y_274_);
lean_dec(v___y_273_);
lean_dec_ref(v___y_272_);
return v_res_277_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(lean_object* v_msg_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_, lean_object* v___y_282_){
_start:
{
lean_object* v_ref_284_; lean_object* v___x_285_; lean_object* v_a_286_; lean_object* v___x_288_; uint8_t v_isShared_289_; uint8_t v_isSharedCheck_294_; 
v_ref_284_ = lean_ctor_get(v___y_281_, 2);
v___x_285_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3_spec__5(v_msg_278_, v___y_279_, v___y_280_, v___y_281_, v___y_282_);
v_a_286_ = lean_ctor_get(v___x_285_, 0);
v_isSharedCheck_294_ = !lean_is_exclusive(v___x_285_);
if (v_isSharedCheck_294_ == 0)
{
v___x_288_ = v___x_285_;
v_isShared_289_ = v_isSharedCheck_294_;
goto v_resetjp_287_;
}
else
{
lean_inc(v_a_286_);
lean_dec(v___x_285_);
v___x_288_ = lean_box(0);
v_isShared_289_ = v_isSharedCheck_294_;
goto v_resetjp_287_;
}
v_resetjp_287_:
{
lean_object* v___x_290_; lean_object* v___x_292_; 
lean_inc(v_ref_284_);
v___x_290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_290_, 0, v_ref_284_);
lean_ctor_set(v___x_290_, 1, v_a_286_);
if (v_isShared_289_ == 0)
{
lean_ctor_set_tag(v___x_288_, 1);
lean_ctor_set(v___x_288_, 0, v___x_290_);
v___x_292_ = v___x_288_;
goto v_reusejp_291_;
}
else
{
lean_object* v_reuseFailAlloc_293_; 
v_reuseFailAlloc_293_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_293_, 0, v___x_290_);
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
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg___boxed(lean_object* v_msg_295_, lean_object* v___y_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_){
_start:
{
lean_object* v_res_301_; 
v_res_301_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v_msg_295_, v___y_296_, v___y_297_, v___y_298_, v___y_299_);
lean_dec(v___y_299_);
lean_dec_ref(v___y_298_);
lean_dec(v___y_297_);
lean_dec_ref(v___y_296_);
return v_res_301_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__1(void){
_start:
{
lean_object* v___x_303_; lean_object* v___x_304_; 
v___x_303_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__0));
v___x_304_ = l_Lean_stringToMessageData(v___x_303_);
return v___x_304_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__3(void){
_start:
{
lean_object* v___x_306_; lean_object* v___x_307_; 
v___x_306_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__2));
v___x_307_ = l_Lean_stringToMessageData(v___x_306_);
return v___x_307_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__7(void){
_start:
{
lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; 
v___x_311_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__6));
v___x_312_ = lean_unsigned_to_nat(11u);
v___x_313_ = lean_unsigned_to_nat(122u);
v___x_314_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__5));
v___x_315_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__4));
v___x_316_ = l_mkPanicMessageWithDecl(v___x_315_, v___x_314_, v___x_313_, v___x_312_, v___x_311_);
return v___x_316_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0(lean_object* v_constName_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_){
_start:
{
lean_object* v___x_331_; lean_object* v_env_332_; uint8_t v___x_333_; lean_object* v___x_334_; 
v___x_331_ = lean_st_ref_get(v___y_321_);
v_env_332_ = lean_ctor_get(v___x_331_, 0);
lean_inc_ref(v_env_332_);
lean_dec(v___x_331_);
v___x_333_ = 0;
v___x_334_ = l_Lean_Environment_findAsync_x3f(v_env_332_, v_constName_317_, v___x_333_);
lean_dec_ref(v_env_332_);
if (lean_obj_tag(v___x_334_) == 1)
{
lean_object* v_val_335_; uint8_t v_kind_336_; 
v_val_335_ = lean_ctor_get(v___x_334_, 0);
lean_inc(v_val_335_);
lean_dec_ref_known(v___x_334_, 1);
v_kind_336_ = lean_ctor_get_uint8(v_val_335_, sizeof(void*)*3);
if (v_kind_336_ == 6)
{
lean_object* v___x_337_; 
v___x_337_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_335_);
if (lean_obj_tag(v___x_337_) == 6)
{
lean_object* v_val_338_; lean_object* v___x_340_; uint8_t v_isShared_341_; uint8_t v_isSharedCheck_345_; 
lean_dec(v_constName_317_);
v_val_338_ = lean_ctor_get(v___x_337_, 0);
v_isSharedCheck_345_ = !lean_is_exclusive(v___x_337_);
if (v_isSharedCheck_345_ == 0)
{
v___x_340_ = v___x_337_;
v_isShared_341_ = v_isSharedCheck_345_;
goto v_resetjp_339_;
}
else
{
lean_inc(v_val_338_);
lean_dec(v___x_337_);
v___x_340_ = lean_box(0);
v_isShared_341_ = v_isSharedCheck_345_;
goto v_resetjp_339_;
}
v_resetjp_339_:
{
lean_object* v___x_343_; 
if (v_isShared_341_ == 0)
{
lean_ctor_set_tag(v___x_340_, 0);
v___x_343_ = v___x_340_;
goto v_reusejp_342_;
}
else
{
lean_object* v_reuseFailAlloc_344_; 
v_reuseFailAlloc_344_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_344_, 0, v_val_338_);
v___x_343_ = v_reuseFailAlloc_344_;
goto v_reusejp_342_;
}
v_reusejp_342_:
{
return v___x_343_;
}
}
}
else
{
lean_object* v___x_346_; lean_object* v___x_347_; 
lean_dec_ref(v___x_337_);
v___x_346_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__7, &l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__7_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__7);
v___x_347_ = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0_spec__0(v___x_346_, v___y_318_, v___y_319_, v___y_320_, v___y_321_);
if (lean_obj_tag(v___x_347_) == 0)
{
lean_object* v_a_348_; lean_object* v___x_350_; uint8_t v_isShared_351_; uint8_t v_isSharedCheck_356_; 
v_a_348_ = lean_ctor_get(v___x_347_, 0);
v_isSharedCheck_356_ = !lean_is_exclusive(v___x_347_);
if (v_isSharedCheck_356_ == 0)
{
v___x_350_ = v___x_347_;
v_isShared_351_ = v_isSharedCheck_356_;
goto v_resetjp_349_;
}
else
{
lean_inc(v_a_348_);
lean_dec(v___x_347_);
v___x_350_ = lean_box(0);
v_isShared_351_ = v_isSharedCheck_356_;
goto v_resetjp_349_;
}
v_resetjp_349_:
{
if (lean_obj_tag(v_a_348_) == 0)
{
lean_del_object(v___x_350_);
goto v___jp_323_;
}
else
{
lean_object* v_val_352_; lean_object* v___x_354_; 
lean_dec(v_constName_317_);
v_val_352_ = lean_ctor_get(v_a_348_, 0);
lean_inc(v_val_352_);
lean_dec_ref_known(v_a_348_, 1);
if (v_isShared_351_ == 0)
{
lean_ctor_set(v___x_350_, 0, v_val_352_);
v___x_354_ = v___x_350_;
goto v_reusejp_353_;
}
else
{
lean_object* v_reuseFailAlloc_355_; 
v_reuseFailAlloc_355_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_355_, 0, v_val_352_);
v___x_354_ = v_reuseFailAlloc_355_;
goto v_reusejp_353_;
}
v_reusejp_353_:
{
return v___x_354_;
}
}
}
}
else
{
lean_object* v_a_357_; lean_object* v___x_359_; uint8_t v_isShared_360_; uint8_t v_isSharedCheck_364_; 
lean_dec(v_constName_317_);
v_a_357_ = lean_ctor_get(v___x_347_, 0);
v_isSharedCheck_364_ = !lean_is_exclusive(v___x_347_);
if (v_isSharedCheck_364_ == 0)
{
v___x_359_ = v___x_347_;
v_isShared_360_ = v_isSharedCheck_364_;
goto v_resetjp_358_;
}
else
{
lean_inc(v_a_357_);
lean_dec(v___x_347_);
v___x_359_ = lean_box(0);
v_isShared_360_ = v_isSharedCheck_364_;
goto v_resetjp_358_;
}
v_resetjp_358_:
{
lean_object* v___x_362_; 
if (v_isShared_360_ == 0)
{
v___x_362_ = v___x_359_;
goto v_reusejp_361_;
}
else
{
lean_object* v_reuseFailAlloc_363_; 
v_reuseFailAlloc_363_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_363_, 0, v_a_357_);
v___x_362_ = v_reuseFailAlloc_363_;
goto v_reusejp_361_;
}
v_reusejp_361_:
{
return v___x_362_;
}
}
}
}
}
else
{
lean_dec(v_val_335_);
goto v___jp_323_;
}
}
else
{
lean_dec(v___x_334_);
goto v___jp_323_;
}
v___jp_323_:
{
lean_object* v___x_324_; uint8_t v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; 
v___x_324_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__1, &l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__1_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__1);
v___x_325_ = 0;
v___x_326_ = l_Lean_MessageData_ofConstName(v_constName_317_, v___x_325_);
v___x_327_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_327_, 0, v___x_324_);
lean_ctor_set(v___x_327_, 1, v___x_326_);
v___x_328_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__3, &l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__3_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__3);
v___x_329_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_329_, 0, v___x_327_);
lean_ctor_set(v___x_329_, 1, v___x_328_);
v___x_330_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_329_, v___y_318_, v___y_319_, v___y_320_, v___y_321_);
return v___x_330_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___boxed(lean_object* v_constName_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_){
_start:
{
lean_object* v_res_371_; 
v_res_371_ = l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0(v_constName_365_, v___y_366_, v___y_367_, v___y_368_, v___y_369_);
lean_dec(v___y_369_);
lean_dec_ref(v___y_368_);
lean_dec(v___y_367_);
lean_dec_ref(v___y_366_);
return v_res_371_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_reduceSparseCasesOn_spec__2(size_t v_sz_372_, size_t v_i_373_, lean_object* v_bs_374_, lean_object* v___y_375_, lean_object* v___y_376_, lean_object* v___y_377_, lean_object* v___y_378_){
_start:
{
uint8_t v___x_380_; 
v___x_380_ = lean_usize_dec_lt(v_i_373_, v_sz_372_);
if (v___x_380_ == 0)
{
lean_object* v___x_381_; 
v___x_381_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_381_, 0, v_bs_374_);
return v___x_381_;
}
else
{
lean_object* v_v_382_; lean_object* v___x_383_; lean_object* v_bs_x27_384_; lean_object* v___x_385_; 
v_v_382_ = lean_array_uget(v_bs_374_, v_i_373_);
v___x_383_ = lean_unsigned_to_nat(0u);
v_bs_x27_384_ = lean_array_uset(v_bs_374_, v_i_373_, v___x_383_);
v___x_385_ = l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0(v_v_382_, v___y_375_, v___y_376_, v___y_377_, v___y_378_);
if (lean_obj_tag(v___x_385_) == 0)
{
lean_object* v_a_386_; lean_object* v_cidx_387_; size_t v___x_388_; size_t v___x_389_; lean_object* v___x_390_; 
v_a_386_ = lean_ctor_get(v___x_385_, 0);
lean_inc(v_a_386_);
lean_dec_ref_known(v___x_385_, 1);
v_cidx_387_ = lean_ctor_get(v_a_386_, 2);
lean_inc(v_cidx_387_);
lean_dec(v_a_386_);
v___x_388_ = ((size_t)1ULL);
v___x_389_ = lean_usize_add(v_i_373_, v___x_388_);
v___x_390_ = lean_array_uset(v_bs_x27_384_, v_i_373_, v_cidx_387_);
v_i_373_ = v___x_389_;
v_bs_374_ = v___x_390_;
goto _start;
}
else
{
lean_object* v_a_392_; lean_object* v___x_394_; uint8_t v_isShared_395_; uint8_t v_isSharedCheck_399_; 
lean_dec_ref(v_bs_x27_384_);
v_a_392_ = lean_ctor_get(v___x_385_, 0);
v_isSharedCheck_399_ = !lean_is_exclusive(v___x_385_);
if (v_isSharedCheck_399_ == 0)
{
v___x_394_ = v___x_385_;
v_isShared_395_ = v_isSharedCheck_399_;
goto v_resetjp_393_;
}
else
{
lean_inc(v_a_392_);
lean_dec(v___x_385_);
v___x_394_ = lean_box(0);
v_isShared_395_ = v_isSharedCheck_399_;
goto v_resetjp_393_;
}
v_resetjp_393_:
{
lean_object* v___x_397_; 
if (v_isShared_395_ == 0)
{
v___x_397_ = v___x_394_;
goto v_reusejp_396_;
}
else
{
lean_object* v_reuseFailAlloc_398_; 
v_reuseFailAlloc_398_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_398_, 0, v_a_392_);
v___x_397_ = v_reuseFailAlloc_398_;
goto v_reusejp_396_;
}
v_reusejp_396_:
{
return v___x_397_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_reduceSparseCasesOn_spec__2___boxed(lean_object* v_sz_400_, lean_object* v_i_401_, lean_object* v_bs_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_){
_start:
{
size_t v_sz_boxed_408_; size_t v_i_boxed_409_; lean_object* v_res_410_; 
v_sz_boxed_408_ = lean_unbox_usize(v_sz_400_);
lean_dec(v_sz_400_);
v_i_boxed_409_ = lean_unbox_usize(v_i_401_);
lean_dec(v_i_401_);
v_res_410_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_reduceSparseCasesOn_spec__2(v_sz_boxed_408_, v_i_boxed_409_, v_bs_402_, v___y_403_, v___y_404_, v___y_405_, v___y_406_);
lean_dec(v___y_406_);
lean_dec_ref(v___y_405_);
lean_dec(v___y_404_);
lean_dec_ref(v___y_403_);
return v_res_410_;
}
}
static lean_object* _init_l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__2(void){
_start:
{
lean_object* v___x_414_; lean_object* v___x_415_; 
v___x_414_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__1));
v___x_415_ = l_Lean_stringToMessageData(v___x_414_);
return v___x_415_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__1(lean_object* v___x_416_, lean_object* v_xs_417_, lean_object* v_majorPos_418_, lean_object* v_insterestingCtors_419_, lean_object* v_declName_420_, lean_object* v_snd_421_, lean_object* v_arity_422_, lean_object* v_mvarId_423_, lean_object* v___f_424_, lean_object* v_____r_425_, lean_object* v___y_426_, lean_object* v___y_427_, lean_object* v___y_428_, lean_object* v___y_429_){
_start:
{
lean_object* v___x_431_; lean_object* v___x_432_; 
v___x_431_ = lean_array_get_borrowed(v___x_416_, v_xs_417_, v_majorPos_418_);
lean_inc(v___x_431_);
v___x_432_ = l_Lean_Meta_isConstructorApp_x27_x3f(v___x_431_, v___y_426_, v___y_427_, v___y_428_, v___y_429_);
if (lean_obj_tag(v___x_432_) == 0)
{
lean_object* v_a_433_; 
v_a_433_ = lean_ctor_get(v___x_432_, 0);
lean_inc(v_a_433_);
lean_dec_ref_known(v___x_432_, 1);
if (lean_obj_tag(v_a_433_) == 1)
{
lean_object* v_val_434_; lean_object* v_toConstantVal_435_; lean_object* v_cidx_436_; lean_object* v_name_437_; uint8_t v___x_438_; 
v_val_434_ = lean_ctor_get(v_a_433_, 0);
lean_inc(v_val_434_);
lean_dec_ref_known(v_a_433_, 1);
v_toConstantVal_435_ = lean_ctor_get(v_val_434_, 0);
lean_inc_ref(v_toConstantVal_435_);
v_cidx_436_ = lean_ctor_get(v_val_434_, 2);
lean_inc(v_cidx_436_);
lean_dec(v_val_434_);
v_name_437_ = lean_ctor_get(v_toConstantVal_435_, 0);
lean_inc(v_name_437_);
lean_dec_ref(v_toConstantVal_435_);
v___x_438_ = l_Array_contains___at___00Lean_Meta_reduceSparseCasesOn_spec__1(v_insterestingCtors_419_, v_name_437_);
lean_dec(v_name_437_);
if (v___x_438_ == 0)
{
lean_object* v___x_439_; 
lean_dec_ref(v___f_424_);
v___x_439_ = l_Lean_Meta_getSparseCasesOnEq(v_declName_420_, v___y_426_, v___y_427_, v___y_428_, v___y_429_);
if (lean_obj_tag(v___x_439_) == 0)
{
lean_object* v_a_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___y_445_; uint8_t v___x_494_; 
v_a_440_ = lean_ctor_get(v___x_439_, 0);
lean_inc(v_a_440_);
lean_dec_ref_known(v___x_439_, 1);
v___x_441_ = l_Lean_Expr_getAppFn(v_snd_421_);
v___x_442_ = l_Lean_Expr_constLevels_x21(v___x_441_);
lean_dec_ref(v___x_441_);
v___x_443_ = l_Lean_mkConst(v_a_440_, v___x_442_);
v___x_494_ = l_Lean_Expr_isApp(v_snd_421_);
if (v___x_494_ == 0)
{
lean_object* v___x_495_; 
v___x_495_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__0));
v___y_445_ = v___x_495_;
goto v___jp_444_;
}
else
{
lean_object* v___x_496_; lean_object* v___x_497_; 
v___x_496_ = l_Lean_Expr_getAppNumArgs(v_snd_421_);
v___x_497_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_496_, v_snd_421_);
lean_dec(v___x_496_);
v___y_445_ = v___x_497_;
goto v___jp_444_;
}
v___jp_444_:
{
lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; size_t v_sz_450_; size_t v___x_451_; lean_object* v___x_452_; 
v___x_446_ = lean_unsigned_to_nat(0u);
v___x_447_ = l_Array_toSubarray___redArg(v___y_445_, v___x_446_, v_arity_422_);
v___x_448_ = l_Subarray_copy___redArg(v___x_447_);
v___x_449_ = l_Lean_mkAppN(v___x_443_, v___x_448_);
lean_dec_ref(v___x_448_);
v_sz_450_ = lean_array_size(v_insterestingCtors_419_);
v___x_451_ = ((size_t)0ULL);
v___x_452_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_reduceSparseCasesOn_spec__2(v_sz_450_, v___x_451_, v_insterestingCtors_419_, v___y_426_, v___y_427_, v___y_428_, v___y_429_);
if (lean_obj_tag(v___x_452_) == 0)
{
lean_object* v_a_453_; lean_object* v___x_454_; lean_object* v___x_455_; 
v_a_453_ = lean_ctor_get(v___x_452_, 0);
lean_inc(v_a_453_);
lean_dec_ref_known(v___x_452_, 1);
v___x_454_ = l_Lean_mkRawNatLit(v_cidx_436_);
v___x_455_ = l_Lean_mkHasNotBitProof(v___x_454_, v_a_453_, v___y_426_, v___y_427_, v___y_428_, v___y_429_);
lean_dec(v_a_453_);
if (lean_obj_tag(v___x_455_) == 0)
{
lean_object* v_a_456_; lean_object* v___x_457_; lean_object* v___x_458_; 
v_a_456_ = lean_ctor_get(v___x_455_, 0);
lean_inc(v_a_456_);
lean_dec_ref_known(v___x_455_, 1);
v___x_457_ = l_Lean_Expr_app___override(v___x_449_, v_a_456_);
v___x_458_ = l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq(v_mvarId_423_, v___x_457_, v___x_438_, v___y_426_, v___y_427_, v___y_428_, v___y_429_);
if (lean_obj_tag(v___x_458_) == 0)
{
lean_object* v_a_459_; lean_object* v___x_461_; uint8_t v_isShared_462_; uint8_t v_isSharedCheck_469_; 
v_a_459_ = lean_ctor_get(v___x_458_, 0);
v_isSharedCheck_469_ = !lean_is_exclusive(v___x_458_);
if (v_isSharedCheck_469_ == 0)
{
v___x_461_ = v___x_458_;
v_isShared_462_ = v_isSharedCheck_469_;
goto v_resetjp_460_;
}
else
{
lean_inc(v_a_459_);
lean_dec(v___x_458_);
v___x_461_ = lean_box(0);
v_isShared_462_ = v_isSharedCheck_469_;
goto v_resetjp_460_;
}
v_resetjp_460_:
{
lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_467_; 
v___x_463_ = lean_unsigned_to_nat(1u);
v___x_464_ = lean_mk_empty_array_with_capacity(v___x_463_);
v___x_465_ = lean_array_push(v___x_464_, v_a_459_);
if (v_isShared_462_ == 0)
{
lean_ctor_set(v___x_461_, 0, v___x_465_);
v___x_467_ = v___x_461_;
goto v_reusejp_466_;
}
else
{
lean_object* v_reuseFailAlloc_468_; 
v_reuseFailAlloc_468_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_468_, 0, v___x_465_);
v___x_467_ = v_reuseFailAlloc_468_;
goto v_reusejp_466_;
}
v_reusejp_466_:
{
return v___x_467_;
}
}
}
else
{
lean_object* v_a_470_; lean_object* v___x_472_; uint8_t v_isShared_473_; uint8_t v_isSharedCheck_477_; 
v_a_470_ = lean_ctor_get(v___x_458_, 0);
v_isSharedCheck_477_ = !lean_is_exclusive(v___x_458_);
if (v_isSharedCheck_477_ == 0)
{
v___x_472_ = v___x_458_;
v_isShared_473_ = v_isSharedCheck_477_;
goto v_resetjp_471_;
}
else
{
lean_inc(v_a_470_);
lean_dec(v___x_458_);
v___x_472_ = lean_box(0);
v_isShared_473_ = v_isSharedCheck_477_;
goto v_resetjp_471_;
}
v_resetjp_471_:
{
lean_object* v___x_475_; 
if (v_isShared_473_ == 0)
{
v___x_475_ = v___x_472_;
goto v_reusejp_474_;
}
else
{
lean_object* v_reuseFailAlloc_476_; 
v_reuseFailAlloc_476_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_476_, 0, v_a_470_);
v___x_475_ = v_reuseFailAlloc_476_;
goto v_reusejp_474_;
}
v_reusejp_474_:
{
return v___x_475_;
}
}
}
}
else
{
lean_object* v_a_478_; lean_object* v___x_480_; uint8_t v_isShared_481_; uint8_t v_isSharedCheck_485_; 
lean_dec_ref(v___x_449_);
lean_dec(v_mvarId_423_);
v_a_478_ = lean_ctor_get(v___x_455_, 0);
v_isSharedCheck_485_ = !lean_is_exclusive(v___x_455_);
if (v_isSharedCheck_485_ == 0)
{
v___x_480_ = v___x_455_;
v_isShared_481_ = v_isSharedCheck_485_;
goto v_resetjp_479_;
}
else
{
lean_inc(v_a_478_);
lean_dec(v___x_455_);
v___x_480_ = lean_box(0);
v_isShared_481_ = v_isSharedCheck_485_;
goto v_resetjp_479_;
}
v_resetjp_479_:
{
lean_object* v___x_483_; 
if (v_isShared_481_ == 0)
{
v___x_483_ = v___x_480_;
goto v_reusejp_482_;
}
else
{
lean_object* v_reuseFailAlloc_484_; 
v_reuseFailAlloc_484_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_484_, 0, v_a_478_);
v___x_483_ = v_reuseFailAlloc_484_;
goto v_reusejp_482_;
}
v_reusejp_482_:
{
return v___x_483_;
}
}
}
}
else
{
lean_object* v_a_486_; lean_object* v___x_488_; uint8_t v_isShared_489_; uint8_t v_isSharedCheck_493_; 
lean_dec_ref(v___x_449_);
lean_dec(v_cidx_436_);
lean_dec(v_mvarId_423_);
v_a_486_ = lean_ctor_get(v___x_452_, 0);
v_isSharedCheck_493_ = !lean_is_exclusive(v___x_452_);
if (v_isSharedCheck_493_ == 0)
{
v___x_488_ = v___x_452_;
v_isShared_489_ = v_isSharedCheck_493_;
goto v_resetjp_487_;
}
else
{
lean_inc(v_a_486_);
lean_dec(v___x_452_);
v___x_488_ = lean_box(0);
v_isShared_489_ = v_isSharedCheck_493_;
goto v_resetjp_487_;
}
v_resetjp_487_:
{
lean_object* v___x_491_; 
if (v_isShared_489_ == 0)
{
v___x_491_ = v___x_488_;
goto v_reusejp_490_;
}
else
{
lean_object* v_reuseFailAlloc_492_; 
v_reuseFailAlloc_492_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_492_, 0, v_a_486_);
v___x_491_ = v_reuseFailAlloc_492_;
goto v_reusejp_490_;
}
v_reusejp_490_:
{
return v___x_491_;
}
}
}
}
}
else
{
lean_object* v_a_498_; lean_object* v___x_500_; uint8_t v_isShared_501_; uint8_t v_isSharedCheck_505_; 
lean_dec(v_cidx_436_);
lean_dec(v_mvarId_423_);
lean_dec(v_arity_422_);
lean_dec_ref(v_insterestingCtors_419_);
v_a_498_ = lean_ctor_get(v___x_439_, 0);
v_isSharedCheck_505_ = !lean_is_exclusive(v___x_439_);
if (v_isSharedCheck_505_ == 0)
{
v___x_500_ = v___x_439_;
v_isShared_501_ = v_isSharedCheck_505_;
goto v_resetjp_499_;
}
else
{
lean_inc(v_a_498_);
lean_dec(v___x_439_);
v___x_500_ = lean_box(0);
v_isShared_501_ = v_isSharedCheck_505_;
goto v_resetjp_499_;
}
v_resetjp_499_:
{
lean_object* v___x_503_; 
if (v_isShared_501_ == 0)
{
v___x_503_ = v___x_500_;
goto v_reusejp_502_;
}
else
{
lean_object* v_reuseFailAlloc_504_; 
v_reuseFailAlloc_504_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_504_, 0, v_a_498_);
v___x_503_ = v_reuseFailAlloc_504_;
goto v_reusejp_502_;
}
v_reusejp_502_:
{
return v___x_503_;
}
}
}
}
else
{
lean_object* v___x_506_; 
lean_dec(v_cidx_436_);
lean_dec(v_arity_422_);
lean_dec(v_declName_420_);
lean_dec_ref(v_insterestingCtors_419_);
v___x_506_ = l_Lean_MVarId_modifyTargetEqLHS(v_mvarId_423_, v___f_424_, v___y_426_, v___y_427_, v___y_428_, v___y_429_);
if (lean_obj_tag(v___x_506_) == 0)
{
lean_object* v_a_507_; lean_object* v___x_509_; uint8_t v_isShared_510_; uint8_t v_isSharedCheck_517_; 
v_a_507_ = lean_ctor_get(v___x_506_, 0);
v_isSharedCheck_517_ = !lean_is_exclusive(v___x_506_);
if (v_isSharedCheck_517_ == 0)
{
v___x_509_ = v___x_506_;
v_isShared_510_ = v_isSharedCheck_517_;
goto v_resetjp_508_;
}
else
{
lean_inc(v_a_507_);
lean_dec(v___x_506_);
v___x_509_ = lean_box(0);
v_isShared_510_ = v_isSharedCheck_517_;
goto v_resetjp_508_;
}
v_resetjp_508_:
{
lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_515_; 
v___x_511_ = lean_unsigned_to_nat(1u);
v___x_512_ = lean_mk_empty_array_with_capacity(v___x_511_);
v___x_513_ = lean_array_push(v___x_512_, v_a_507_);
if (v_isShared_510_ == 0)
{
lean_ctor_set(v___x_509_, 0, v___x_513_);
v___x_515_ = v___x_509_;
goto v_reusejp_514_;
}
else
{
lean_object* v_reuseFailAlloc_516_; 
v_reuseFailAlloc_516_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_516_, 0, v___x_513_);
v___x_515_ = v_reuseFailAlloc_516_;
goto v_reusejp_514_;
}
v_reusejp_514_:
{
return v___x_515_;
}
}
}
else
{
lean_object* v_a_518_; lean_object* v___x_520_; uint8_t v_isShared_521_; uint8_t v_isSharedCheck_525_; 
v_a_518_ = lean_ctor_get(v___x_506_, 0);
v_isSharedCheck_525_ = !lean_is_exclusive(v___x_506_);
if (v_isSharedCheck_525_ == 0)
{
v___x_520_ = v___x_506_;
v_isShared_521_ = v_isSharedCheck_525_;
goto v_resetjp_519_;
}
else
{
lean_inc(v_a_518_);
lean_dec(v___x_506_);
v___x_520_ = lean_box(0);
v_isShared_521_ = v_isSharedCheck_525_;
goto v_resetjp_519_;
}
v_resetjp_519_:
{
lean_object* v___x_523_; 
if (v_isShared_521_ == 0)
{
v___x_523_ = v___x_520_;
goto v_reusejp_522_;
}
else
{
lean_object* v_reuseFailAlloc_524_; 
v_reuseFailAlloc_524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_524_, 0, v_a_518_);
v___x_523_ = v_reuseFailAlloc_524_;
goto v_reusejp_522_;
}
v_reusejp_522_:
{
return v___x_523_;
}
}
}
}
}
else
{
lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; 
lean_dec(v_a_433_);
lean_dec_ref(v___f_424_);
lean_dec(v_mvarId_423_);
lean_dec(v_arity_422_);
lean_dec(v_declName_420_);
lean_dec_ref(v_insterestingCtors_419_);
v___x_526_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__2, &l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__2_once, _init_l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__2);
lean_inc(v___x_431_);
v___x_527_ = l_Lean_indentExpr(v___x_431_);
v___x_528_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_528_, 0, v___x_526_);
lean_ctor_set(v___x_528_, 1, v___x_527_);
v___x_529_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_528_, v___y_426_, v___y_427_, v___y_428_, v___y_429_);
return v___x_529_;
}
}
else
{
lean_object* v_a_530_; lean_object* v___x_532_; uint8_t v_isShared_533_; uint8_t v_isSharedCheck_537_; 
lean_dec_ref(v___f_424_);
lean_dec(v_mvarId_423_);
lean_dec(v_arity_422_);
lean_dec(v_declName_420_);
lean_dec_ref(v_insterestingCtors_419_);
v_a_530_ = lean_ctor_get(v___x_432_, 0);
v_isSharedCheck_537_ = !lean_is_exclusive(v___x_432_);
if (v_isSharedCheck_537_ == 0)
{
v___x_532_ = v___x_432_;
v_isShared_533_ = v_isSharedCheck_537_;
goto v_resetjp_531_;
}
else
{
lean_inc(v_a_530_);
lean_dec(v___x_432_);
v___x_532_ = lean_box(0);
v_isShared_533_ = v_isSharedCheck_537_;
goto v_resetjp_531_;
}
v_resetjp_531_:
{
lean_object* v___x_535_; 
if (v_isShared_533_ == 0)
{
v___x_535_ = v___x_532_;
goto v_reusejp_534_;
}
else
{
lean_object* v_reuseFailAlloc_536_; 
v_reuseFailAlloc_536_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_536_, 0, v_a_530_);
v___x_535_ = v_reuseFailAlloc_536_;
goto v_reusejp_534_;
}
v_reusejp_534_:
{
return v___x_535_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__1___boxed(lean_object* v___x_538_, lean_object* v_xs_539_, lean_object* v_majorPos_540_, lean_object* v_insterestingCtors_541_, lean_object* v_declName_542_, lean_object* v_snd_543_, lean_object* v_arity_544_, lean_object* v_mvarId_545_, lean_object* v___f_546_, lean_object* v_____r_547_, lean_object* v___y_548_, lean_object* v___y_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_){
_start:
{
lean_object* v_res_553_; 
v_res_553_ = l_Lean_Meta_reduceSparseCasesOn___lam__1(v___x_538_, v_xs_539_, v_majorPos_540_, v_insterestingCtors_541_, v_declName_542_, v_snd_543_, v_arity_544_, v_mvarId_545_, v___f_546_, v_____r_547_, v___y_548_, v___y_549_, v___y_550_, v___y_551_);
lean_dec(v___y_551_);
lean_dec_ref(v___y_550_);
lean_dec(v___y_549_);
lean_dec_ref(v___y_548_);
lean_dec_ref(v_snd_543_);
lean_dec(v_majorPos_540_);
lean_dec_ref(v_xs_539_);
lean_dec_ref(v___x_538_);
return v_res_553_;
}
}
static lean_object* _init_l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1(void){
_start:
{
lean_object* v___x_555_; lean_object* v___x_556_; 
v___x_555_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__0));
v___x_556_ = l_Lean_stringToMessageData(v___x_555_);
return v___x_556_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__2(uint8_t v___x_557_, lean_object* v___f_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_){
_start:
{
if (v___x_557_ == 0)
{
lean_object* v___x_564_; lean_object* v___x_565_; 
v___x_564_ = lean_box(0);
lean_inc(v___y_562_);
lean_inc_ref(v___y_561_);
lean_inc(v___y_560_);
lean_inc_ref(v___y_559_);
v___x_565_ = lean_apply_6(v___f_558_, v___x_564_, v___y_559_, v___y_560_, v___y_561_, v___y_562_, lean_box(0));
return v___x_565_;
}
else
{
lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v_a_568_; lean_object* v___x_570_; uint8_t v_isShared_571_; uint8_t v_isSharedCheck_575_; 
lean_dec_ref(v___f_558_);
v___x_566_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1, &l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1_once, _init_l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1);
v___x_567_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_566_, v___y_559_, v___y_560_, v___y_561_, v___y_562_);
v_a_568_ = lean_ctor_get(v___x_567_, 0);
v_isSharedCheck_575_ = !lean_is_exclusive(v___x_567_);
if (v_isSharedCheck_575_ == 0)
{
v___x_570_ = v___x_567_;
v_isShared_571_ = v_isSharedCheck_575_;
goto v_resetjp_569_;
}
else
{
lean_inc(v_a_568_);
lean_dec(v___x_567_);
v___x_570_ = lean_box(0);
v_isShared_571_ = v_isSharedCheck_575_;
goto v_resetjp_569_;
}
v_resetjp_569_:
{
lean_object* v___x_573_; 
if (v_isShared_571_ == 0)
{
v___x_573_ = v___x_570_;
goto v_reusejp_572_;
}
else
{
lean_object* v_reuseFailAlloc_574_; 
v_reuseFailAlloc_574_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_574_, 0, v_a_568_);
v___x_573_ = v_reuseFailAlloc_574_;
goto v_reusejp_572_;
}
v_reusejp_572_:
{
return v___x_573_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_reduceSparseCasesOn___lam__2___boxed(lean_object* v___x_576_, lean_object* v___f_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_){
_start:
{
uint8_t v___x_14058__boxed_583_; lean_object* v_res_584_; 
v___x_14058__boxed_583_ = lean_unbox(v___x_576_);
v_res_584_ = l_Lean_Meta_reduceSparseCasesOn___lam__2(v___x_14058__boxed_583_, v___f_577_, v___y_578_, v___y_579_, v___y_580_, v___y_581_);
lean_dec(v___y_581_);
lean_dec_ref(v___y_580_);
lean_dec(v___y_579_);
lean_dec_ref(v___y_578_);
return v_res_584_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__11(lean_object* v_e_585_){
_start:
{
if (lean_obj_tag(v_e_585_) == 0)
{
uint8_t v___x_586_; 
v___x_586_ = 2;
return v___x_586_;
}
else
{
uint8_t v___x_587_; 
v___x_587_ = 0;
return v___x_587_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__11___boxed(lean_object* v_e_588_){
_start:
{
uint8_t v_res_589_; lean_object* v_r_590_; 
v_res_589_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__11(v_e_588_);
lean_dec_ref(v_e_588_);
v_r_590_ = lean_box(v_res_589_);
return v_r_590_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__12(lean_object* v_opts_591_, lean_object* v_opt_592_){
_start:
{
lean_object* v_name_593_; lean_object* v_defValue_594_; lean_object* v_map_595_; lean_object* v___x_596_; 
v_name_593_ = lean_ctor_get(v_opt_592_, 0);
v_defValue_594_ = lean_ctor_get(v_opt_592_, 1);
v_map_595_ = lean_ctor_get(v_opts_591_, 0);
v___x_596_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_595_, v_name_593_);
if (lean_obj_tag(v___x_596_) == 0)
{
lean_inc(v_defValue_594_);
return v_defValue_594_;
}
else
{
lean_object* v_val_597_; 
v_val_597_ = lean_ctor_get(v___x_596_, 0);
lean_inc(v_val_597_);
lean_dec_ref_known(v___x_596_, 1);
if (lean_obj_tag(v_val_597_) == 3)
{
lean_object* v_v_598_; 
v_v_598_ = lean_ctor_get(v_val_597_, 0);
lean_inc(v_v_598_);
lean_dec_ref_known(v_val_597_, 1);
return v_v_598_;
}
else
{
lean_dec(v_val_597_);
lean_inc(v_defValue_594_);
return v_defValue_594_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__12___boxed(lean_object* v_opts_599_, lean_object* v_opt_600_){
_start:
{
lean_object* v_res_601_; 
v_res_601_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__12(v_opts_599_, v_opt_600_);
lean_dec_ref(v_opt_600_);
lean_dec_ref(v_opts_599_);
return v_res_601_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10___redArg(lean_object* v_x_602_){
_start:
{
if (lean_obj_tag(v_x_602_) == 0)
{
lean_object* v_a_604_; lean_object* v___x_606_; uint8_t v_isShared_607_; uint8_t v_isSharedCheck_611_; 
v_a_604_ = lean_ctor_get(v_x_602_, 0);
v_isSharedCheck_611_ = !lean_is_exclusive(v_x_602_);
if (v_isSharedCheck_611_ == 0)
{
v___x_606_ = v_x_602_;
v_isShared_607_ = v_isSharedCheck_611_;
goto v_resetjp_605_;
}
else
{
lean_inc(v_a_604_);
lean_dec(v_x_602_);
v___x_606_ = lean_box(0);
v_isShared_607_ = v_isSharedCheck_611_;
goto v_resetjp_605_;
}
v_resetjp_605_:
{
lean_object* v___x_609_; 
if (v_isShared_607_ == 0)
{
lean_ctor_set_tag(v___x_606_, 1);
v___x_609_ = v___x_606_;
goto v_reusejp_608_;
}
else
{
lean_object* v_reuseFailAlloc_610_; 
v_reuseFailAlloc_610_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_610_, 0, v_a_604_);
v___x_609_ = v_reuseFailAlloc_610_;
goto v_reusejp_608_;
}
v_reusejp_608_:
{
return v___x_609_;
}
}
}
else
{
lean_object* v_a_612_; lean_object* v___x_614_; uint8_t v_isShared_615_; uint8_t v_isSharedCheck_619_; 
v_a_612_ = lean_ctor_get(v_x_602_, 0);
v_isSharedCheck_619_ = !lean_is_exclusive(v_x_602_);
if (v_isSharedCheck_619_ == 0)
{
v___x_614_ = v_x_602_;
v_isShared_615_ = v_isSharedCheck_619_;
goto v_resetjp_613_;
}
else
{
lean_inc(v_a_612_);
lean_dec(v_x_602_);
v___x_614_ = lean_box(0);
v_isShared_615_ = v_isSharedCheck_619_;
goto v_resetjp_613_;
}
v_resetjp_613_:
{
lean_object* v___x_617_; 
if (v_isShared_615_ == 0)
{
lean_ctor_set_tag(v___x_614_, 0);
v___x_617_ = v___x_614_;
goto v_reusejp_616_;
}
else
{
lean_object* v_reuseFailAlloc_618_; 
v_reuseFailAlloc_618_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_618_, 0, v_a_612_);
v___x_617_ = v_reuseFailAlloc_618_;
goto v_reusejp_616_;
}
v_reusejp_616_:
{
return v___x_617_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10___redArg___boxed(lean_object* v_x_620_, lean_object* v___y_621_){
_start:
{
lean_object* v_res_622_; 
v_res_622_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10___redArg(v_x_620_);
return v_res_622_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__9_spec__10(size_t v_sz_623_, size_t v_i_624_, lean_object* v_bs_625_){
_start:
{
uint8_t v___x_626_; 
v___x_626_ = lean_usize_dec_lt(v_i_624_, v_sz_623_);
if (v___x_626_ == 0)
{
return v_bs_625_;
}
else
{
lean_object* v_v_627_; lean_object* v_msg_628_; lean_object* v___x_629_; lean_object* v_bs_x27_630_; size_t v___x_631_; size_t v___x_632_; lean_object* v___x_633_; 
v_v_627_ = lean_array_uget_borrowed(v_bs_625_, v_i_624_);
v_msg_628_ = lean_ctor_get(v_v_627_, 1);
lean_inc_ref(v_msg_628_);
v___x_629_ = lean_unsigned_to_nat(0u);
v_bs_x27_630_ = lean_array_uset(v_bs_625_, v_i_624_, v___x_629_);
v___x_631_ = ((size_t)1ULL);
v___x_632_ = lean_usize_add(v_i_624_, v___x_631_);
v___x_633_ = lean_array_uset(v_bs_x27_630_, v_i_624_, v_msg_628_);
v_i_624_ = v___x_632_;
v_bs_625_ = v___x_633_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__9_spec__10___boxed(lean_object* v_sz_635_, lean_object* v_i_636_, lean_object* v_bs_637_){
_start:
{
size_t v_sz_boxed_638_; size_t v_i_boxed_639_; lean_object* v_res_640_; 
v_sz_boxed_638_ = lean_unbox_usize(v_sz_635_);
lean_dec(v_sz_635_);
v_i_boxed_639_ = lean_unbox_usize(v_i_636_);
lean_dec(v_i_636_);
v_res_640_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__9_spec__10(v_sz_boxed_638_, v_i_boxed_639_, v_bs_637_);
return v_res_640_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__9(lean_object* v_oldTraces_641_, lean_object* v_data_642_, lean_object* v_ref_643_, lean_object* v_msg_644_, lean_object* v___y_645_, lean_object* v___y_646_, lean_object* v___y_647_, lean_object* v___y_648_){
_start:
{
lean_object* v_toCold_650_; lean_object* v_currRecDepth_651_; lean_object* v_ref_652_; uint16_t v_optionFlags_653_; uint8_t v_suppressElabErrors_654_; uint8_t v_checkDeprecated_655_; uint8_t v_isRecordingDeps_656_; lean_object* v_ref_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v_traceState_660_; lean_object* v_traces_661_; lean_object* v___x_662_; size_t v_sz_663_; size_t v___x_664_; lean_object* v___x_665_; lean_object* v_msg_666_; lean_object* v___x_667_; lean_object* v_a_668_; lean_object* v___x_670_; uint8_t v_isShared_671_; uint8_t v_isSharedCheck_706_; 
v_toCold_650_ = lean_ctor_get(v___y_647_, 0);
v_currRecDepth_651_ = lean_ctor_get(v___y_647_, 1);
v_ref_652_ = lean_ctor_get(v___y_647_, 2);
v_optionFlags_653_ = lean_ctor_get_uint16(v___y_647_, sizeof(void*)*3);
v_suppressElabErrors_654_ = lean_ctor_get_uint8(v___y_647_, sizeof(void*)*3 + 2);
v_checkDeprecated_655_ = lean_ctor_get_uint8(v___y_647_, sizeof(void*)*3 + 3);
v_isRecordingDeps_656_ = lean_ctor_get_uint8(v___y_647_, sizeof(void*)*3 + 4);
v_ref_657_ = l_Lean_replaceRef(v_ref_643_, v_ref_652_);
lean_inc(v_currRecDepth_651_);
lean_inc_ref(v_toCold_650_);
v___x_658_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_658_, 0, v_toCold_650_);
lean_ctor_set(v___x_658_, 1, v_currRecDepth_651_);
lean_ctor_set(v___x_658_, 2, v_ref_657_);
lean_ctor_set_uint16(v___x_658_, sizeof(void*)*3, v_optionFlags_653_);
lean_ctor_set_uint8(v___x_658_, sizeof(void*)*3 + 2, v_suppressElabErrors_654_);
lean_ctor_set_uint8(v___x_658_, sizeof(void*)*3 + 3, v_checkDeprecated_655_);
lean_ctor_set_uint8(v___x_658_, sizeof(void*)*3 + 4, v_isRecordingDeps_656_);
v___x_659_ = lean_st_ref_get(v___y_648_);
v_traceState_660_ = lean_ctor_get(v___x_659_, 4);
lean_inc_ref(v_traceState_660_);
lean_dec(v___x_659_);
v_traces_661_ = lean_ctor_get(v_traceState_660_, 0);
lean_inc_ref(v_traces_661_);
lean_dec_ref(v_traceState_660_);
v___x_662_ = l_Lean_PersistentArray_toArray___redArg(v_traces_661_);
lean_dec_ref(v_traces_661_);
v_sz_663_ = lean_array_size(v___x_662_);
v___x_664_ = ((size_t)0ULL);
v___x_665_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__9_spec__10(v_sz_663_, v___x_664_, v___x_662_);
v_msg_666_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v_msg_666_, 0, v_data_642_);
lean_ctor_set(v_msg_666_, 1, v_msg_644_);
lean_ctor_set(v_msg_666_, 2, v___x_665_);
v___x_667_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3_spec__5(v_msg_666_, v___y_645_, v___y_646_, v___x_658_, v___y_648_);
lean_dec_ref_known(v___x_658_, 3);
v_a_668_ = lean_ctor_get(v___x_667_, 0);
v_isSharedCheck_706_ = !lean_is_exclusive(v___x_667_);
if (v_isSharedCheck_706_ == 0)
{
v___x_670_ = v___x_667_;
v_isShared_671_ = v_isSharedCheck_706_;
goto v_resetjp_669_;
}
else
{
lean_inc(v_a_668_);
lean_dec(v___x_667_);
v___x_670_ = lean_box(0);
v_isShared_671_ = v_isSharedCheck_706_;
goto v_resetjp_669_;
}
v_resetjp_669_:
{
lean_object* v___x_672_; lean_object* v_traceState_673_; lean_object* v_env_674_; lean_object* v_nextMacroScope_675_; lean_object* v_ngen_676_; lean_object* v_auxDeclNGen_677_; lean_object* v_cache_678_; lean_object* v_recordedDeps_679_; lean_object* v_messages_680_; lean_object* v_infoState_681_; lean_object* v_snapshotTasks_682_; lean_object* v___x_684_; uint8_t v_isShared_685_; uint8_t v_isSharedCheck_705_; 
v___x_672_ = lean_st_ref_take(v___y_648_);
v_traceState_673_ = lean_ctor_get(v___x_672_, 4);
v_env_674_ = lean_ctor_get(v___x_672_, 0);
v_nextMacroScope_675_ = lean_ctor_get(v___x_672_, 1);
v_ngen_676_ = lean_ctor_get(v___x_672_, 2);
v_auxDeclNGen_677_ = lean_ctor_get(v___x_672_, 3);
v_cache_678_ = lean_ctor_get(v___x_672_, 5);
v_recordedDeps_679_ = lean_ctor_get(v___x_672_, 6);
v_messages_680_ = lean_ctor_get(v___x_672_, 7);
v_infoState_681_ = lean_ctor_get(v___x_672_, 8);
v_snapshotTasks_682_ = lean_ctor_get(v___x_672_, 9);
v_isSharedCheck_705_ = !lean_is_exclusive(v___x_672_);
if (v_isSharedCheck_705_ == 0)
{
v___x_684_ = v___x_672_;
v_isShared_685_ = v_isSharedCheck_705_;
goto v_resetjp_683_;
}
else
{
lean_inc(v_snapshotTasks_682_);
lean_inc(v_infoState_681_);
lean_inc(v_messages_680_);
lean_inc(v_recordedDeps_679_);
lean_inc(v_cache_678_);
lean_inc(v_traceState_673_);
lean_inc(v_auxDeclNGen_677_);
lean_inc(v_ngen_676_);
lean_inc(v_nextMacroScope_675_);
lean_inc(v_env_674_);
lean_dec(v___x_672_);
v___x_684_ = lean_box(0);
v_isShared_685_ = v_isSharedCheck_705_;
goto v_resetjp_683_;
}
v_resetjp_683_:
{
uint64_t v_tid_686_; lean_object* v___x_688_; uint8_t v_isShared_689_; uint8_t v_isSharedCheck_703_; 
v_tid_686_ = lean_ctor_get_uint64(v_traceState_673_, sizeof(void*)*1);
v_isSharedCheck_703_ = !lean_is_exclusive(v_traceState_673_);
if (v_isSharedCheck_703_ == 0)
{
lean_object* v_unused_704_; 
v_unused_704_ = lean_ctor_get(v_traceState_673_, 0);
lean_dec(v_unused_704_);
v___x_688_ = v_traceState_673_;
v_isShared_689_ = v_isSharedCheck_703_;
goto v_resetjp_687_;
}
else
{
lean_dec(v_traceState_673_);
v___x_688_ = lean_box(0);
v_isShared_689_ = v_isSharedCheck_703_;
goto v_resetjp_687_;
}
v_resetjp_687_:
{
lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_694_; 
v___x_690_ = lean_box(0);
v___x_691_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_691_, 0, v_ref_643_);
lean_ctor_set(v___x_691_, 1, v_a_668_);
v___x_692_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_641_, v___x_691_);
if (v_isShared_689_ == 0)
{
lean_ctor_set(v___x_688_, 0, v___x_692_);
v___x_694_ = v___x_688_;
goto v_reusejp_693_;
}
else
{
lean_object* v_reuseFailAlloc_702_; 
v_reuseFailAlloc_702_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_702_, 0, v___x_692_);
lean_ctor_set_uint64(v_reuseFailAlloc_702_, sizeof(void*)*1, v_tid_686_);
v___x_694_ = v_reuseFailAlloc_702_;
goto v_reusejp_693_;
}
v_reusejp_693_:
{
lean_object* v___x_696_; 
if (v_isShared_685_ == 0)
{
lean_ctor_set(v___x_684_, 4, v___x_694_);
v___x_696_ = v___x_684_;
goto v_reusejp_695_;
}
else
{
lean_object* v_reuseFailAlloc_701_; 
v_reuseFailAlloc_701_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_701_, 0, v_env_674_);
lean_ctor_set(v_reuseFailAlloc_701_, 1, v_nextMacroScope_675_);
lean_ctor_set(v_reuseFailAlloc_701_, 2, v_ngen_676_);
lean_ctor_set(v_reuseFailAlloc_701_, 3, v_auxDeclNGen_677_);
lean_ctor_set(v_reuseFailAlloc_701_, 4, v___x_694_);
lean_ctor_set(v_reuseFailAlloc_701_, 5, v_cache_678_);
lean_ctor_set(v_reuseFailAlloc_701_, 6, v_recordedDeps_679_);
lean_ctor_set(v_reuseFailAlloc_701_, 7, v_messages_680_);
lean_ctor_set(v_reuseFailAlloc_701_, 8, v_infoState_681_);
lean_ctor_set(v_reuseFailAlloc_701_, 9, v_snapshotTasks_682_);
v___x_696_ = v_reuseFailAlloc_701_;
goto v_reusejp_695_;
}
v_reusejp_695_:
{
lean_object* v___x_697_; lean_object* v___x_699_; 
v___x_697_ = lean_st_ref_put(v___y_648_, v___x_696_);
if (v_isShared_671_ == 0)
{
lean_ctor_set(v___x_670_, 0, v___x_690_);
v___x_699_ = v___x_670_;
goto v_reusejp_698_;
}
else
{
lean_object* v_reuseFailAlloc_700_; 
v_reuseFailAlloc_700_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_700_, 0, v___x_690_);
v___x_699_ = v_reuseFailAlloc_700_;
goto v_reusejp_698_;
}
v_reusejp_698_:
{
return v___x_699_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__9___boxed(lean_object* v_oldTraces_707_, lean_object* v_data_708_, lean_object* v_ref_709_, lean_object* v_msg_710_, lean_object* v___y_711_, lean_object* v___y_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_){
_start:
{
lean_object* v_res_716_; 
v_res_716_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__9(v_oldTraces_707_, v_data_708_, v_ref_709_, v_msg_710_, v___y_711_, v___y_712_, v___y_713_, v___y_714_);
lean_dec(v___y_714_);
lean_dec_ref(v___y_713_);
lean_dec(v___y_712_);
lean_dec_ref(v___y_711_);
return v_res_716_;
}
}
static double _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__0(void){
_start:
{
lean_object* v___x_717_; double v___x_718_; 
v___x_717_ = lean_unsigned_to_nat(0u);
v___x_718_ = lean_float_of_nat(v___x_717_);
return v___x_718_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__2(void){
_start:
{
lean_object* v___x_720_; lean_object* v___x_721_; 
v___x_720_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__1));
v___x_721_ = l_Lean_stringToMessageData(v___x_720_);
return v___x_721_;
}
}
static double _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__3(void){
_start:
{
lean_object* v___x_722_; double v___x_723_; 
v___x_722_ = lean_unsigned_to_nat(1000u);
v___x_723_ = lean_float_of_nat(v___x_722_);
return v___x_723_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6(lean_object* v_cls_724_, uint8_t v_collapsed_725_, lean_object* v_tag_726_, lean_object* v_opts_727_, uint8_t v_clsEnabled_728_, lean_object* v_oldTraces_729_, lean_object* v_msg_730_, lean_object* v_resStartStop_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_){
_start:
{
lean_object* v_fst_737_; lean_object* v_snd_738_; lean_object* v___y_740_; lean_object* v___y_741_; lean_object* v_data_742_; lean_object* v_fst_753_; lean_object* v_snd_754_; lean_object* v___x_755_; uint8_t v___x_756_; lean_object* v___y_758_; lean_object* v_a_759_; uint8_t v___y_774_; double v___y_806_; 
v_fst_737_ = lean_ctor_get(v_resStartStop_731_, 0);
lean_inc(v_fst_737_);
v_snd_738_ = lean_ctor_get(v_resStartStop_731_, 1);
lean_inc(v_snd_738_);
lean_dec_ref(v_resStartStop_731_);
v_fst_753_ = lean_ctor_get(v_snd_738_, 0);
lean_inc(v_fst_753_);
v_snd_754_ = lean_ctor_get(v_snd_738_, 1);
lean_inc(v_snd_754_);
lean_dec(v_snd_738_);
v___x_755_ = l_Lean_trace_profiler;
v___x_756_ = l_Lean_Option_get___at___00Lean_Meta_reduceSparseCasesOn_spec__5(v_opts_727_, v___x_755_);
if (v___x_756_ == 0)
{
v___y_774_ = v___x_756_;
goto v___jp_773_;
}
else
{
lean_object* v___x_811_; uint8_t v___x_812_; 
v___x_811_ = l_Lean_trace_profiler_useHeartbeats;
v___x_812_ = l_Lean_Option_get___at___00Lean_Meta_reduceSparseCasesOn_spec__5(v_opts_727_, v___x_811_);
if (v___x_812_ == 0)
{
lean_object* v___x_813_; lean_object* v___x_814_; double v___x_815_; double v___x_816_; double v___x_817_; 
v___x_813_ = l_Lean_trace_profiler_threshold;
v___x_814_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__12(v_opts_727_, v___x_813_);
v___x_815_ = lean_float_of_nat(v___x_814_);
lean_dec(v___x_814_);
v___x_816_ = lean_float_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__3, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__3_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__3);
v___x_817_ = lean_float_div(v___x_815_, v___x_816_);
v___y_806_ = v___x_817_;
goto v___jp_805_;
}
else
{
lean_object* v___x_818_; lean_object* v___x_819_; double v___x_820_; 
v___x_818_ = l_Lean_trace_profiler_threshold;
v___x_819_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__12(v_opts_727_, v___x_818_);
v___x_820_ = lean_float_of_nat(v___x_819_);
lean_dec(v___x_819_);
v___y_806_ = v___x_820_;
goto v___jp_805_;
}
}
v___jp_739_:
{
lean_object* v___x_743_; 
lean_inc(v___y_741_);
v___x_743_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__9(v_oldTraces_729_, v_data_742_, v___y_741_, v___y_740_, v___y_732_, v___y_733_, v___y_734_, v___y_735_);
if (lean_obj_tag(v___x_743_) == 0)
{
lean_object* v___x_744_; 
lean_dec_ref_known(v___x_743_, 1);
v___x_744_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10___redArg(v_fst_737_);
return v___x_744_;
}
else
{
lean_object* v_a_745_; lean_object* v___x_747_; uint8_t v_isShared_748_; uint8_t v_isSharedCheck_752_; 
lean_dec(v_fst_737_);
v_a_745_ = lean_ctor_get(v___x_743_, 0);
v_isSharedCheck_752_ = !lean_is_exclusive(v___x_743_);
if (v_isSharedCheck_752_ == 0)
{
v___x_747_ = v___x_743_;
v_isShared_748_ = v_isSharedCheck_752_;
goto v_resetjp_746_;
}
else
{
lean_inc(v_a_745_);
lean_dec(v___x_743_);
v___x_747_ = lean_box(0);
v_isShared_748_ = v_isSharedCheck_752_;
goto v_resetjp_746_;
}
v_resetjp_746_:
{
lean_object* v___x_750_; 
if (v_isShared_748_ == 0)
{
v___x_750_ = v___x_747_;
goto v_reusejp_749_;
}
else
{
lean_object* v_reuseFailAlloc_751_; 
v_reuseFailAlloc_751_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_751_, 0, v_a_745_);
v___x_750_ = v_reuseFailAlloc_751_;
goto v_reusejp_749_;
}
v_reusejp_749_:
{
return v___x_750_;
}
}
}
}
v___jp_757_:
{
uint8_t v_result_760_; lean_object* v___x_761_; lean_object* v___x_762_; double v___x_763_; lean_object* v_data_764_; 
v_result_760_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__11(v_fst_737_);
v___x_761_ = lean_box(v_result_760_);
v___x_762_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_762_, 0, v___x_761_);
v___x_763_ = lean_float_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__0, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__0);
lean_inc_ref(v_tag_726_);
lean_inc_ref(v___x_762_);
lean_inc(v_cls_724_);
v_data_764_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_764_, 0, v_cls_724_);
lean_ctor_set(v_data_764_, 1, v___x_762_);
lean_ctor_set(v_data_764_, 2, v_tag_726_);
lean_ctor_set_float(v_data_764_, sizeof(void*)*3, v___x_763_);
lean_ctor_set_float(v_data_764_, sizeof(void*)*3 + 8, v___x_763_);
lean_ctor_set_uint8(v_data_764_, sizeof(void*)*3 + 16, v_collapsed_725_);
if (v___x_756_ == 0)
{
lean_dec_ref_known(v___x_762_, 1);
lean_dec(v_snd_754_);
lean_dec(v_fst_753_);
lean_dec_ref(v_tag_726_);
lean_dec(v_cls_724_);
v___y_740_ = v_a_759_;
v___y_741_ = v___y_758_;
v_data_742_ = v_data_764_;
goto v___jp_739_;
}
else
{
lean_object* v_data_765_; double v___x_766_; double v___x_767_; 
lean_dec_ref_known(v_data_764_, 3);
v_data_765_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_765_, 0, v_cls_724_);
lean_ctor_set(v_data_765_, 1, v___x_762_);
lean_ctor_set(v_data_765_, 2, v_tag_726_);
v___x_766_ = lean_unbox_float(v_fst_753_);
lean_dec(v_fst_753_);
lean_ctor_set_float(v_data_765_, sizeof(void*)*3, v___x_766_);
v___x_767_ = lean_unbox_float(v_snd_754_);
lean_dec(v_snd_754_);
lean_ctor_set_float(v_data_765_, sizeof(void*)*3 + 8, v___x_767_);
lean_ctor_set_uint8(v_data_765_, sizeof(void*)*3 + 16, v_collapsed_725_);
v___y_740_ = v_a_759_;
v___y_741_ = v___y_758_;
v_data_742_ = v_data_765_;
goto v___jp_739_;
}
}
v___jp_768_:
{
lean_object* v_ref_769_; lean_object* v___x_770_; 
v_ref_769_ = lean_ctor_get(v___y_734_, 2);
lean_inc(v___y_735_);
lean_inc_ref(v___y_734_);
lean_inc(v___y_733_);
lean_inc_ref(v___y_732_);
lean_inc(v_fst_737_);
v___x_770_ = lean_apply_6(v_msg_730_, v_fst_737_, v___y_732_, v___y_733_, v___y_734_, v___y_735_, lean_box(0));
if (lean_obj_tag(v___x_770_) == 0)
{
lean_object* v_a_771_; 
v_a_771_ = lean_ctor_get(v___x_770_, 0);
lean_inc(v_a_771_);
lean_dec_ref_known(v___x_770_, 1);
v___y_758_ = v_ref_769_;
v_a_759_ = v_a_771_;
goto v___jp_757_;
}
else
{
lean_object* v___x_772_; 
lean_dec_ref_known(v___x_770_, 1);
v___x_772_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__2, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__2_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__2);
v___y_758_ = v_ref_769_;
v_a_759_ = v___x_772_;
goto v___jp_757_;
}
}
v___jp_773_:
{
if (v_clsEnabled_728_ == 0)
{
if (v___y_774_ == 0)
{
lean_object* v___x_775_; lean_object* v_traceState_776_; lean_object* v_env_777_; lean_object* v_nextMacroScope_778_; lean_object* v_ngen_779_; lean_object* v_auxDeclNGen_780_; lean_object* v_cache_781_; lean_object* v_recordedDeps_782_; lean_object* v_messages_783_; lean_object* v_infoState_784_; lean_object* v_snapshotTasks_785_; lean_object* v___x_787_; uint8_t v_isShared_788_; uint8_t v_isSharedCheck_804_; 
lean_dec(v_snd_754_);
lean_dec(v_fst_753_);
lean_dec_ref(v_msg_730_);
lean_dec_ref(v_tag_726_);
lean_dec(v_cls_724_);
v___x_775_ = lean_st_ref_take(v___y_735_);
v_traceState_776_ = lean_ctor_get(v___x_775_, 4);
v_env_777_ = lean_ctor_get(v___x_775_, 0);
v_nextMacroScope_778_ = lean_ctor_get(v___x_775_, 1);
v_ngen_779_ = lean_ctor_get(v___x_775_, 2);
v_auxDeclNGen_780_ = lean_ctor_get(v___x_775_, 3);
v_cache_781_ = lean_ctor_get(v___x_775_, 5);
v_recordedDeps_782_ = lean_ctor_get(v___x_775_, 6);
v_messages_783_ = lean_ctor_get(v___x_775_, 7);
v_infoState_784_ = lean_ctor_get(v___x_775_, 8);
v_snapshotTasks_785_ = lean_ctor_get(v___x_775_, 9);
v_isSharedCheck_804_ = !lean_is_exclusive(v___x_775_);
if (v_isSharedCheck_804_ == 0)
{
v___x_787_ = v___x_775_;
v_isShared_788_ = v_isSharedCheck_804_;
goto v_resetjp_786_;
}
else
{
lean_inc(v_snapshotTasks_785_);
lean_inc(v_infoState_784_);
lean_inc(v_messages_783_);
lean_inc(v_recordedDeps_782_);
lean_inc(v_cache_781_);
lean_inc(v_traceState_776_);
lean_inc(v_auxDeclNGen_780_);
lean_inc(v_ngen_779_);
lean_inc(v_nextMacroScope_778_);
lean_inc(v_env_777_);
lean_dec(v___x_775_);
v___x_787_ = lean_box(0);
v_isShared_788_ = v_isSharedCheck_804_;
goto v_resetjp_786_;
}
v_resetjp_786_:
{
uint64_t v_tid_789_; lean_object* v_traces_790_; lean_object* v___x_792_; uint8_t v_isShared_793_; uint8_t v_isSharedCheck_803_; 
v_tid_789_ = lean_ctor_get_uint64(v_traceState_776_, sizeof(void*)*1);
v_traces_790_ = lean_ctor_get(v_traceState_776_, 0);
v_isSharedCheck_803_ = !lean_is_exclusive(v_traceState_776_);
if (v_isSharedCheck_803_ == 0)
{
v___x_792_ = v_traceState_776_;
v_isShared_793_ = v_isSharedCheck_803_;
goto v_resetjp_791_;
}
else
{
lean_inc(v_traces_790_);
lean_dec(v_traceState_776_);
v___x_792_ = lean_box(0);
v_isShared_793_ = v_isSharedCheck_803_;
goto v_resetjp_791_;
}
v_resetjp_791_:
{
lean_object* v___x_794_; lean_object* v___x_796_; 
v___x_794_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_729_, v_traces_790_);
lean_dec_ref(v_traces_790_);
if (v_isShared_793_ == 0)
{
lean_ctor_set(v___x_792_, 0, v___x_794_);
v___x_796_ = v___x_792_;
goto v_reusejp_795_;
}
else
{
lean_object* v_reuseFailAlloc_802_; 
v_reuseFailAlloc_802_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_802_, 0, v___x_794_);
lean_ctor_set_uint64(v_reuseFailAlloc_802_, sizeof(void*)*1, v_tid_789_);
v___x_796_ = v_reuseFailAlloc_802_;
goto v_reusejp_795_;
}
v_reusejp_795_:
{
lean_object* v___x_798_; 
if (v_isShared_788_ == 0)
{
lean_ctor_set(v___x_787_, 4, v___x_796_);
v___x_798_ = v___x_787_;
goto v_reusejp_797_;
}
else
{
lean_object* v_reuseFailAlloc_801_; 
v_reuseFailAlloc_801_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_801_, 0, v_env_777_);
lean_ctor_set(v_reuseFailAlloc_801_, 1, v_nextMacroScope_778_);
lean_ctor_set(v_reuseFailAlloc_801_, 2, v_ngen_779_);
lean_ctor_set(v_reuseFailAlloc_801_, 3, v_auxDeclNGen_780_);
lean_ctor_set(v_reuseFailAlloc_801_, 4, v___x_796_);
lean_ctor_set(v_reuseFailAlloc_801_, 5, v_cache_781_);
lean_ctor_set(v_reuseFailAlloc_801_, 6, v_recordedDeps_782_);
lean_ctor_set(v_reuseFailAlloc_801_, 7, v_messages_783_);
lean_ctor_set(v_reuseFailAlloc_801_, 8, v_infoState_784_);
lean_ctor_set(v_reuseFailAlloc_801_, 9, v_snapshotTasks_785_);
v___x_798_ = v_reuseFailAlloc_801_;
goto v_reusejp_797_;
}
v_reusejp_797_:
{
lean_object* v___x_799_; lean_object* v___x_800_; 
v___x_799_ = lean_st_ref_put(v___y_735_, v___x_798_);
v___x_800_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10___redArg(v_fst_737_);
return v___x_800_;
}
}
}
}
}
else
{
goto v___jp_768_;
}
}
else
{
goto v___jp_768_;
}
}
v___jp_805_:
{
double v___x_807_; double v___x_808_; double v___x_809_; uint8_t v___x_810_; 
v___x_807_ = lean_unbox_float(v_snd_754_);
v___x_808_ = lean_unbox_float(v_fst_753_);
v___x_809_ = lean_float_sub(v___x_807_, v___x_808_);
v___x_810_ = lean_float_decLt(v___y_806_, v___x_809_);
v___y_774_ = v___x_810_;
goto v___jp_773_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___boxed(lean_object* v_cls_821_, lean_object* v_collapsed_822_, lean_object* v_tag_823_, lean_object* v_opts_824_, lean_object* v_clsEnabled_825_, lean_object* v_oldTraces_826_, lean_object* v_msg_827_, lean_object* v_resStartStop_828_, lean_object* v___y_829_, lean_object* v___y_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_){
_start:
{
uint8_t v_collapsed_boxed_834_; uint8_t v_clsEnabled_boxed_835_; lean_object* v_res_836_; 
v_collapsed_boxed_834_ = lean_unbox(v_collapsed_822_);
v_clsEnabled_boxed_835_ = lean_unbox(v_clsEnabled_825_);
v_res_836_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6(v_cls_821_, v_collapsed_boxed_834_, v_tag_823_, v_opts_824_, v_clsEnabled_boxed_835_, v_oldTraces_826_, v_msg_827_, v_resStartStop_828_, v___y_829_, v___y_830_, v___y_831_, v___y_832_);
lean_dec(v___y_832_);
lean_dec_ref(v___y_831_);
lean_dec(v___y_830_);
lean_dec_ref(v___y_829_);
lean_dec_ref(v_opts_824_);
return v_res_836_;
}
}
static double _init_l_Lean_Meta_reduceSparseCasesOn___closed__2(void){
_start:
{
lean_object* v___x_839_; double v___x_840_; 
v___x_839_ = lean_unsigned_to_nat(1000000000u);
v___x_840_ = lean_float_of_nat(v___x_839_);
return v___x_840_;
}
}
static lean_object* _init_l_Lean_Meta_reduceSparseCasesOn___closed__10(void){
_start:
{
lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; 
v___x_852_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__6));
v___x_853_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__9));
v___x_854_ = l_Lean_Name_append(v___x_853_, v___x_852_);
return v___x_854_;
}
}
static lean_object* _init_l_Lean_Meta_reduceSparseCasesOn___closed__12(void){
_start:
{
lean_object* v___x_856_; lean_object* v___x_857_; 
v___x_856_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__11));
v___x_857_ = l_Lean_stringToMessageData(v___x_856_);
return v___x_857_;
}
}
static lean_object* _init_l_Lean_Meta_reduceSparseCasesOn___closed__14(void){
_start:
{
lean_object* v___x_859_; lean_object* v___x_860_; 
v___x_859_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__13));
v___x_860_ = l_Lean_stringToMessageData(v___x_859_);
return v___x_860_;
}
}
static lean_object* _init_l_Lean_Meta_reduceSparseCasesOn___closed__16(void){
_start:
{
lean_object* v___x_862_; lean_object* v___x_863_; 
v___x_862_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__15));
v___x_863_ = l_Lean_stringToMessageData(v___x_862_);
return v___x_863_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_reduceSparseCasesOn(lean_object* v_mvarId_864_, lean_object* v_a_865_, lean_object* v_a_866_, lean_object* v_a_867_, lean_object* v_a_868_){
_start:
{
lean_object* v___f_870_; lean_object* v___f_871_; lean_object* v___y_873_; lean_object* v___y_874_; lean_object* v___y_875_; lean_object* v___y_876_; lean_object* v___y_877_; lean_object* v___y_878_; uint8_t v___y_879_; lean_object* v___y_880_; uint8_t v___y_881_; lean_object* v___y_882_; lean_object* v___y_883_; lean_object* v_a_884_; lean_object* v___y_894_; lean_object* v___y_895_; lean_object* v___y_896_; lean_object* v___y_897_; lean_object* v___y_898_; lean_object* v___y_899_; lean_object* v___y_900_; uint8_t v___y_901_; lean_object* v___y_902_; uint8_t v___y_903_; lean_object* v___y_904_; lean_object* v_a_905_; lean_object* v___y_918_; lean_object* v___y_919_; lean_object* v___y_920_; lean_object* v___y_921_; lean_object* v___y_922_; uint8_t v___y_923_; lean_object* v___y_924_; uint8_t v___y_925_; lean_object* v___y_926_; lean_object* v___y_927_; lean_object* v___x_968_; lean_object* v___x_969_; 
v___f_870_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__0));
v___f_871_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__1));
v___x_968_ = l_Lean_instInhabitedExpr;
lean_inc(v_mvarId_864_);
v___x_969_ = l_Lean_MVarId_getType(v_mvarId_864_, v_a_865_, v_a_866_, v_a_867_, v_a_868_);
if (lean_obj_tag(v___x_969_) == 0)
{
lean_object* v_a_970_; lean_object* v___x_971_; 
v_a_970_ = lean_ctor_get(v___x_969_, 0);
lean_inc(v_a_970_);
lean_dec_ref_known(v___x_969_, 1);
v___x_971_ = l_Lean_Meta_matchEqHEqLHS_x3f(v_a_970_, v_a_865_, v_a_866_, v_a_867_, v_a_868_);
if (lean_obj_tag(v___x_971_) == 0)
{
lean_object* v_a_972_; 
v_a_972_ = lean_ctor_get(v___x_971_, 0);
lean_inc(v_a_972_);
lean_dec_ref_known(v___x_971_, 1);
if (lean_obj_tag(v_a_972_) == 1)
{
lean_object* v_val_973_; lean_object* v_snd_974_; lean_object* v_f_976_; lean_object* v_xs_977_; lean_object* v___y_978_; lean_object* v___y_979_; lean_object* v___y_980_; lean_object* v___y_981_; lean_object* v___x_1018_; uint8_t v___x_1019_; 
v_val_973_ = lean_ctor_get(v_a_972_, 0);
lean_inc(v_val_973_);
lean_dec_ref_known(v_a_972_, 1);
v_snd_974_ = lean_ctor_get(v_val_973_, 1);
lean_inc(v_snd_974_);
lean_dec(v_val_973_);
v___x_1018_ = l_Lean_Expr_getAppFn(v_snd_974_);
v___x_1019_ = l_Lean_Expr_isApp(v_snd_974_);
if (v___x_1019_ == 0)
{
lean_object* v___x_1020_; 
v___x_1020_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__0));
v_f_976_ = v___x_1018_;
v_xs_977_ = v___x_1020_;
v___y_978_ = v_a_865_;
v___y_979_ = v_a_866_;
v___y_980_ = v_a_867_;
v___y_981_ = v_a_868_;
goto v___jp_975_;
}
else
{
lean_object* v___x_1021_; lean_object* v___x_1022_; 
v___x_1021_ = l_Lean_Expr_getAppNumArgs(v_snd_974_);
v___x_1022_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1021_, v_snd_974_);
lean_dec(v___x_1021_);
v_f_976_ = v___x_1018_;
v_xs_977_ = v___x_1022_;
v___y_978_ = v_a_865_;
v___y_979_ = v_a_866_;
v___y_980_ = v_a_867_;
v___y_981_ = v_a_868_;
goto v___jp_975_;
}
v___jp_975_:
{
if (lean_obj_tag(v_f_976_) == 4)
{
lean_object* v_declName_982_; lean_object* v___x_983_; 
v_declName_982_ = lean_ctor_get(v_f_976_, 0);
lean_inc_n(v_declName_982_, 2);
lean_dec_ref_known(v_f_976_, 2);
v___x_983_ = l_Lean_Meta_getSparseCasesOnInfo___redArg(v_declName_982_, v___y_981_);
if (lean_obj_tag(v___x_983_) == 0)
{
lean_object* v_a_984_; 
v_a_984_ = lean_ctor_get(v___x_983_, 0);
lean_inc(v_a_984_);
lean_dec_ref_known(v___x_983_, 1);
if (lean_obj_tag(v_a_984_) == 1)
{
lean_object* v_val_985_; lean_object* v_toCold_986_; lean_object* v_options_987_; lean_object* v_majorPos_988_; lean_object* v_arity_989_; lean_object* v_insterestingCtors_990_; lean_object* v_inheritedTraceOptions_991_; uint8_t v_hasTrace_992_; lean_object* v___f_993_; lean_object* v___x_994_; uint8_t v___x_995_; lean_object* v___x_996_; lean_object* v___y_997_; 
v_val_985_ = lean_ctor_get(v_a_984_, 0);
lean_inc(v_val_985_);
lean_dec_ref_known(v_a_984_, 1);
v_toCold_986_ = lean_ctor_get(v___y_980_, 0);
v_options_987_ = lean_ctor_get(v_toCold_986_, 2);
v_majorPos_988_ = lean_ctor_get(v_val_985_, 1);
lean_inc(v_majorPos_988_);
v_arity_989_ = lean_ctor_get(v_val_985_, 2);
lean_inc_n(v_arity_989_, 2);
v_insterestingCtors_990_ = lean_ctor_get(v_val_985_, 3);
lean_inc_ref(v_insterestingCtors_990_);
lean_dec(v_val_985_);
v_inheritedTraceOptions_991_ = lean_ctor_get(v_toCold_986_, 11);
v_hasTrace_992_ = lean_ctor_get_uint8(v_options_987_, sizeof(void*)*1);
lean_inc_ref(v_xs_977_);
v___f_993_ = lean_alloc_closure((void*)(l_Lean_Meta_reduceSparseCasesOn___lam__1___boxed), 15, 9);
lean_closure_set(v___f_993_, 0, v___x_968_);
lean_closure_set(v___f_993_, 1, v_xs_977_);
lean_closure_set(v___f_993_, 2, v_majorPos_988_);
lean_closure_set(v___f_993_, 3, v_insterestingCtors_990_);
lean_closure_set(v___f_993_, 4, v_declName_982_);
lean_closure_set(v___f_993_, 5, v_snd_974_);
lean_closure_set(v___f_993_, 6, v_arity_989_);
lean_closure_set(v___f_993_, 7, v_mvarId_864_);
lean_closure_set(v___f_993_, 8, v___f_870_);
v___x_994_ = lean_array_get_size(v_xs_977_);
lean_dec_ref(v_xs_977_);
v___x_995_ = lean_nat_dec_lt(v___x_994_, v_arity_989_);
lean_dec(v_arity_989_);
v___x_996_ = lean_box(v___x_995_);
lean_inc_ref(v___f_993_);
v___y_997_ = lean_alloc_closure((void*)(l_Lean_Meta_reduceSparseCasesOn___lam__2___boxed), 7, 2);
lean_closure_set(v___y_997_, 0, v___x_996_);
lean_closure_set(v___y_997_, 1, v___f_993_);
if (v_hasTrace_992_ == 0)
{
lean_object* v___x_998_; 
lean_dec_ref(v___y_997_);
v___x_998_ = l_Lean_Meta_reduceSparseCasesOn___lam__2(v___x_995_, v___f_993_, v___y_978_, v___y_979_, v___y_980_, v___y_981_);
return v___x_998_;
}
else
{
lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; uint8_t v___x_1002_; 
v___x_999_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__6));
v___x_1000_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__7));
v___x_1001_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__10, &l_Lean_Meta_reduceSparseCasesOn___closed__10_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__10);
v___x_1002_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_991_, v_options_987_, v___x_1001_);
if (v___x_1002_ == 0)
{
lean_object* v___x_1003_; uint8_t v___x_1004_; 
v___x_1003_ = l_Lean_trace_profiler;
v___x_1004_ = l_Lean_Option_get___at___00Lean_Meta_reduceSparseCasesOn_spec__5(v_options_987_, v___x_1003_);
if (v___x_1004_ == 0)
{
lean_object* v___x_1005_; 
lean_dec_ref(v___y_997_);
v___x_1005_ = l_Lean_Meta_reduceSparseCasesOn___lam__2(v___x_995_, v___f_993_, v___y_978_, v___y_979_, v___y_980_, v___y_981_);
return v___x_1005_;
}
else
{
lean_dec_ref(v___f_993_);
v___y_918_ = v_options_987_;
v___y_919_ = v___y_978_;
v___y_920_ = v___y_979_;
v___y_921_ = v___y_981_;
v___y_922_ = v___x_1000_;
v___y_923_ = v_hasTrace_992_;
v___y_924_ = v___y_997_;
v___y_925_ = v___x_1002_;
v___y_926_ = v___y_980_;
v___y_927_ = v___x_999_;
goto v___jp_917_;
}
}
else
{
lean_dec_ref(v___f_993_);
v___y_918_ = v_options_987_;
v___y_919_ = v___y_978_;
v___y_920_ = v___y_979_;
v___y_921_ = v___y_981_;
v___y_922_ = v___x_1000_;
v___y_923_ = v_hasTrace_992_;
v___y_924_ = v___y_997_;
v___y_925_ = v___x_1002_;
v___y_926_ = v___y_980_;
v___y_927_ = v___x_999_;
goto v___jp_917_;
}
}
}
else
{
lean_object* v___x_1006_; lean_object* v___x_1007_; 
lean_dec(v_a_984_);
lean_dec(v_declName_982_);
lean_dec_ref(v_xs_977_);
lean_dec(v_snd_974_);
lean_dec(v_mvarId_864_);
v___x_1006_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__12, &l_Lean_Meta_reduceSparseCasesOn___closed__12_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__12);
v___x_1007_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1006_, v___y_978_, v___y_979_, v___y_980_, v___y_981_);
return v___x_1007_;
}
}
else
{
lean_object* v_a_1008_; lean_object* v___x_1010_; uint8_t v_isShared_1011_; uint8_t v_isSharedCheck_1015_; 
lean_dec(v_declName_982_);
lean_dec_ref(v_xs_977_);
lean_dec(v_snd_974_);
lean_dec(v_mvarId_864_);
v_a_1008_ = lean_ctor_get(v___x_983_, 0);
v_isSharedCheck_1015_ = !lean_is_exclusive(v___x_983_);
if (v_isSharedCheck_1015_ == 0)
{
v___x_1010_ = v___x_983_;
v_isShared_1011_ = v_isSharedCheck_1015_;
goto v_resetjp_1009_;
}
else
{
lean_inc(v_a_1008_);
lean_dec(v___x_983_);
v___x_1010_ = lean_box(0);
v_isShared_1011_ = v_isSharedCheck_1015_;
goto v_resetjp_1009_;
}
v_resetjp_1009_:
{
lean_object* v___x_1013_; 
if (v_isShared_1011_ == 0)
{
v___x_1013_ = v___x_1010_;
goto v_reusejp_1012_;
}
else
{
lean_object* v_reuseFailAlloc_1014_; 
v_reuseFailAlloc_1014_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1014_, 0, v_a_1008_);
v___x_1013_ = v_reuseFailAlloc_1014_;
goto v_reusejp_1012_;
}
v_reusejp_1012_:
{
return v___x_1013_;
}
}
}
}
else
{
lean_object* v___x_1016_; lean_object* v___x_1017_; 
lean_dec_ref(v_xs_977_);
lean_dec_ref(v_f_976_);
lean_dec(v_snd_974_);
lean_dec(v_mvarId_864_);
v___x_1016_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__14, &l_Lean_Meta_reduceSparseCasesOn___closed__14_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__14);
v___x_1017_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1016_, v___y_978_, v___y_979_, v___y_980_, v___y_981_);
return v___x_1017_;
}
}
}
else
{
lean_object* v___x_1023_; lean_object* v___x_1024_; 
lean_dec(v_a_972_);
lean_dec(v_mvarId_864_);
v___x_1023_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__16, &l_Lean_Meta_reduceSparseCasesOn___closed__16_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__16);
v___x_1024_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1023_, v_a_865_, v_a_866_, v_a_867_, v_a_868_);
return v___x_1024_;
}
}
else
{
lean_object* v_a_1025_; lean_object* v___x_1027_; uint8_t v_isShared_1028_; uint8_t v_isSharedCheck_1032_; 
lean_dec(v_mvarId_864_);
v_a_1025_ = lean_ctor_get(v___x_971_, 0);
v_isSharedCheck_1032_ = !lean_is_exclusive(v___x_971_);
if (v_isSharedCheck_1032_ == 0)
{
v___x_1027_ = v___x_971_;
v_isShared_1028_ = v_isSharedCheck_1032_;
goto v_resetjp_1026_;
}
else
{
lean_inc(v_a_1025_);
lean_dec(v___x_971_);
v___x_1027_ = lean_box(0);
v_isShared_1028_ = v_isSharedCheck_1032_;
goto v_resetjp_1026_;
}
v_resetjp_1026_:
{
lean_object* v___x_1030_; 
if (v_isShared_1028_ == 0)
{
v___x_1030_ = v___x_1027_;
goto v_reusejp_1029_;
}
else
{
lean_object* v_reuseFailAlloc_1031_; 
v_reuseFailAlloc_1031_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1031_, 0, v_a_1025_);
v___x_1030_ = v_reuseFailAlloc_1031_;
goto v_reusejp_1029_;
}
v_reusejp_1029_:
{
return v___x_1030_;
}
}
}
}
else
{
lean_object* v_a_1033_; lean_object* v___x_1035_; uint8_t v_isShared_1036_; uint8_t v_isSharedCheck_1040_; 
lean_dec(v_mvarId_864_);
v_a_1033_ = lean_ctor_get(v___x_969_, 0);
v_isSharedCheck_1040_ = !lean_is_exclusive(v___x_969_);
if (v_isSharedCheck_1040_ == 0)
{
v___x_1035_ = v___x_969_;
v_isShared_1036_ = v_isSharedCheck_1040_;
goto v_resetjp_1034_;
}
else
{
lean_inc(v_a_1033_);
lean_dec(v___x_969_);
v___x_1035_ = lean_box(0);
v_isShared_1036_ = v_isSharedCheck_1040_;
goto v_resetjp_1034_;
}
v_resetjp_1034_:
{
lean_object* v___x_1038_; 
if (v_isShared_1036_ == 0)
{
v___x_1038_ = v___x_1035_;
goto v_reusejp_1037_;
}
else
{
lean_object* v_reuseFailAlloc_1039_; 
v_reuseFailAlloc_1039_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1039_, 0, v_a_1033_);
v___x_1038_ = v_reuseFailAlloc_1039_;
goto v_reusejp_1037_;
}
v_reusejp_1037_:
{
return v___x_1038_;
}
}
}
v___jp_872_:
{
lean_object* v___x_885_; double v___x_886_; double v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; 
v___x_885_ = lean_io_get_num_heartbeats();
v___x_886_ = lean_float_of_nat(v___y_883_);
lean_dec(v___y_883_);
v___x_887_ = lean_float_of_nat(v___x_885_);
lean_dec(v___x_885_);
v___x_888_ = lean_box_float(v___x_886_);
v___x_889_ = lean_box_float(v___x_887_);
v___x_890_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_890_, 0, v___x_888_);
lean_ctor_set(v___x_890_, 1, v___x_889_);
v___x_891_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_891_, 0, v_a_884_);
lean_ctor_set(v___x_891_, 1, v___x_890_);
lean_inc_ref(v___y_878_);
lean_inc(v___y_882_);
v___x_892_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6(v___y_882_, v___y_879_, v___y_878_, v___y_874_, v___y_881_, v___y_876_, v___f_871_, v___x_891_, v___y_873_, v___y_875_, v___y_880_, v___y_877_);
return v___x_892_;
}
v___jp_893_:
{
lean_object* v___x_906_; double v___x_907_; double v___x_908_; double v___x_909_; double v___x_910_; double v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; 
v___x_906_ = lean_io_mono_nanos_now();
v___x_907_ = lean_float_of_nat(v___y_896_);
lean_dec(v___y_896_);
v___x_908_ = lean_float_once(&l_Lean_Meta_reduceSparseCasesOn___closed__2, &l_Lean_Meta_reduceSparseCasesOn___closed__2_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__2);
v___x_909_ = lean_float_div(v___x_907_, v___x_908_);
v___x_910_ = lean_float_of_nat(v___x_906_);
lean_dec(v___x_906_);
v___x_911_ = lean_float_div(v___x_910_, v___x_908_);
v___x_912_ = lean_box_float(v___x_909_);
v___x_913_ = lean_box_float(v___x_911_);
v___x_914_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_914_, 0, v___x_912_);
lean_ctor_set(v___x_914_, 1, v___x_913_);
v___x_915_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_915_, 0, v_a_905_);
lean_ctor_set(v___x_915_, 1, v___x_914_);
lean_inc_ref(v___y_900_);
lean_inc(v___y_904_);
v___x_916_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6(v___y_904_, v___y_901_, v___y_900_, v___y_895_, v___y_903_, v___y_898_, v___f_871_, v___x_915_, v___y_894_, v___y_897_, v___y_902_, v___y_899_);
return v___x_916_;
}
v___jp_917_:
{
lean_object* v___x_928_; lean_object* v_a_929_; lean_object* v___x_930_; uint8_t v___x_931_; 
v___x_928_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg(v___y_921_);
v_a_929_ = lean_ctor_get(v___x_928_, 0);
lean_inc(v_a_929_);
lean_dec_ref(v___x_928_);
v___x_930_ = l_Lean_trace_profiler_useHeartbeats;
v___x_931_ = l_Lean_Option_get___at___00Lean_Meta_reduceSparseCasesOn_spec__5(v___y_918_, v___x_930_);
if (v___x_931_ == 0)
{
lean_object* v___x_932_; lean_object* v___x_933_; 
v___x_932_ = lean_io_mono_nanos_now();
lean_inc(v___y_921_);
lean_inc_ref(v___y_926_);
lean_inc(v___y_920_);
lean_inc_ref(v___y_919_);
v___x_933_ = lean_apply_5(v___y_924_, v___y_919_, v___y_920_, v___y_926_, v___y_921_, lean_box(0));
if (lean_obj_tag(v___x_933_) == 0)
{
lean_object* v_a_934_; lean_object* v___x_936_; uint8_t v_isShared_937_; uint8_t v_isSharedCheck_941_; 
v_a_934_ = lean_ctor_get(v___x_933_, 0);
v_isSharedCheck_941_ = !lean_is_exclusive(v___x_933_);
if (v_isSharedCheck_941_ == 0)
{
v___x_936_ = v___x_933_;
v_isShared_937_ = v_isSharedCheck_941_;
goto v_resetjp_935_;
}
else
{
lean_inc(v_a_934_);
lean_dec(v___x_933_);
v___x_936_ = lean_box(0);
v_isShared_937_ = v_isSharedCheck_941_;
goto v_resetjp_935_;
}
v_resetjp_935_:
{
lean_object* v___x_939_; 
if (v_isShared_937_ == 0)
{
lean_ctor_set_tag(v___x_936_, 1);
v___x_939_ = v___x_936_;
goto v_reusejp_938_;
}
else
{
lean_object* v_reuseFailAlloc_940_; 
v_reuseFailAlloc_940_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_940_, 0, v_a_934_);
v___x_939_ = v_reuseFailAlloc_940_;
goto v_reusejp_938_;
}
v_reusejp_938_:
{
v___y_894_ = v___y_919_;
v___y_895_ = v___y_918_;
v___y_896_ = v___x_932_;
v___y_897_ = v___y_920_;
v___y_898_ = v_a_929_;
v___y_899_ = v___y_921_;
v___y_900_ = v___y_922_;
v___y_901_ = v___y_923_;
v___y_902_ = v___y_926_;
v___y_903_ = v___y_925_;
v___y_904_ = v___y_927_;
v_a_905_ = v___x_939_;
goto v___jp_893_;
}
}
}
else
{
lean_object* v_a_942_; lean_object* v___x_944_; uint8_t v_isShared_945_; uint8_t v_isSharedCheck_949_; 
v_a_942_ = lean_ctor_get(v___x_933_, 0);
v_isSharedCheck_949_ = !lean_is_exclusive(v___x_933_);
if (v_isSharedCheck_949_ == 0)
{
v___x_944_ = v___x_933_;
v_isShared_945_ = v_isSharedCheck_949_;
goto v_resetjp_943_;
}
else
{
lean_inc(v_a_942_);
lean_dec(v___x_933_);
v___x_944_ = lean_box(0);
v_isShared_945_ = v_isSharedCheck_949_;
goto v_resetjp_943_;
}
v_resetjp_943_:
{
lean_object* v___x_947_; 
if (v_isShared_945_ == 0)
{
lean_ctor_set_tag(v___x_944_, 0);
v___x_947_ = v___x_944_;
goto v_reusejp_946_;
}
else
{
lean_object* v_reuseFailAlloc_948_; 
v_reuseFailAlloc_948_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_948_, 0, v_a_942_);
v___x_947_ = v_reuseFailAlloc_948_;
goto v_reusejp_946_;
}
v_reusejp_946_:
{
v___y_894_ = v___y_919_;
v___y_895_ = v___y_918_;
v___y_896_ = v___x_932_;
v___y_897_ = v___y_920_;
v___y_898_ = v_a_929_;
v___y_899_ = v___y_921_;
v___y_900_ = v___y_922_;
v___y_901_ = v___y_923_;
v___y_902_ = v___y_926_;
v___y_903_ = v___y_925_;
v___y_904_ = v___y_927_;
v_a_905_ = v___x_947_;
goto v___jp_893_;
}
}
}
}
else
{
lean_object* v___x_950_; lean_object* v___x_951_; 
v___x_950_ = lean_io_get_num_heartbeats();
lean_inc(v___y_921_);
lean_inc_ref(v___y_926_);
lean_inc(v___y_920_);
lean_inc_ref(v___y_919_);
v___x_951_ = lean_apply_5(v___y_924_, v___y_919_, v___y_920_, v___y_926_, v___y_921_, lean_box(0));
if (lean_obj_tag(v___x_951_) == 0)
{
lean_object* v_a_952_; lean_object* v___x_954_; uint8_t v_isShared_955_; uint8_t v_isSharedCheck_959_; 
v_a_952_ = lean_ctor_get(v___x_951_, 0);
v_isSharedCheck_959_ = !lean_is_exclusive(v___x_951_);
if (v_isSharedCheck_959_ == 0)
{
v___x_954_ = v___x_951_;
v_isShared_955_ = v_isSharedCheck_959_;
goto v_resetjp_953_;
}
else
{
lean_inc(v_a_952_);
lean_dec(v___x_951_);
v___x_954_ = lean_box(0);
v_isShared_955_ = v_isSharedCheck_959_;
goto v_resetjp_953_;
}
v_resetjp_953_:
{
lean_object* v___x_957_; 
if (v_isShared_955_ == 0)
{
lean_ctor_set_tag(v___x_954_, 1);
v___x_957_ = v___x_954_;
goto v_reusejp_956_;
}
else
{
lean_object* v_reuseFailAlloc_958_; 
v_reuseFailAlloc_958_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_958_, 0, v_a_952_);
v___x_957_ = v_reuseFailAlloc_958_;
goto v_reusejp_956_;
}
v_reusejp_956_:
{
v___y_873_ = v___y_919_;
v___y_874_ = v___y_918_;
v___y_875_ = v___y_920_;
v___y_876_ = v_a_929_;
v___y_877_ = v___y_921_;
v___y_878_ = v___y_922_;
v___y_879_ = v___y_923_;
v___y_880_ = v___y_926_;
v___y_881_ = v___y_925_;
v___y_882_ = v___y_927_;
v___y_883_ = v___x_950_;
v_a_884_ = v___x_957_;
goto v___jp_872_;
}
}
}
else
{
lean_object* v_a_960_; lean_object* v___x_962_; uint8_t v_isShared_963_; uint8_t v_isSharedCheck_967_; 
v_a_960_ = lean_ctor_get(v___x_951_, 0);
v_isSharedCheck_967_ = !lean_is_exclusive(v___x_951_);
if (v_isSharedCheck_967_ == 0)
{
v___x_962_ = v___x_951_;
v_isShared_963_ = v_isSharedCheck_967_;
goto v_resetjp_961_;
}
else
{
lean_inc(v_a_960_);
lean_dec(v___x_951_);
v___x_962_ = lean_box(0);
v_isShared_963_ = v_isSharedCheck_967_;
goto v_resetjp_961_;
}
v_resetjp_961_:
{
lean_object* v___x_965_; 
if (v_isShared_963_ == 0)
{
lean_ctor_set_tag(v___x_962_, 0);
v___x_965_ = v___x_962_;
goto v_reusejp_964_;
}
else
{
lean_object* v_reuseFailAlloc_966_; 
v_reuseFailAlloc_966_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_966_, 0, v_a_960_);
v___x_965_ = v_reuseFailAlloc_966_;
goto v_reusejp_964_;
}
v_reusejp_964_:
{
v___y_873_ = v___y_919_;
v___y_874_ = v___y_918_;
v___y_875_ = v___y_920_;
v___y_876_ = v_a_929_;
v___y_877_ = v___y_921_;
v___y_878_ = v___y_922_;
v___y_879_ = v___y_923_;
v___y_880_ = v___y_926_;
v___y_881_ = v___y_925_;
v___y_882_ = v___y_927_;
v___y_883_ = v___x_950_;
v_a_884_ = v___x_965_;
goto v___jp_872_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_reduceSparseCasesOn___boxed(lean_object* v_mvarId_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_, lean_object* v_a_1044_, lean_object* v_a_1045_, lean_object* v_a_1046_){
_start:
{
lean_object* v_res_1047_; 
v_res_1047_ = l_Lean_Meta_reduceSparseCasesOn(v_mvarId_1041_, v_a_1042_, v_a_1043_, v_a_1044_, v_a_1045_);
lean_dec(v_a_1045_);
lean_dec_ref(v_a_1044_);
lean_dec(v_a_1043_);
lean_dec_ref(v_a_1042_);
return v_res_1047_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3(lean_object* v_00_u03b1_1048_, lean_object* v_msg_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_){
_start:
{
lean_object* v___x_1055_; 
v___x_1055_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v_msg_1049_, v___y_1050_, v___y_1051_, v___y_1052_, v___y_1053_);
return v___x_1055_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___boxed(lean_object* v_00_u03b1_1056_, lean_object* v_msg_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_){
_start:
{
lean_object* v_res_1063_; 
v_res_1063_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3(v_00_u03b1_1056_, v_msg_1057_, v___y_1058_, v___y_1059_, v___y_1060_, v___y_1061_);
lean_dec(v___y_1061_);
lean_dec_ref(v___y_1060_);
lean_dec(v___y_1059_);
lean_dec_ref(v___y_1058_);
return v_res_1063_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10(lean_object* v_00_u03b1_1064_, lean_object* v_x_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_){
_start:
{
lean_object* v___x_1071_; 
v___x_1071_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10___redArg(v_x_1065_);
return v___x_1071_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10___boxed(lean_object* v_00_u03b1_1072_, lean_object* v_x_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_){
_start:
{
lean_object* v_res_1079_; 
v_res_1079_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10(v_00_u03b1_1072_, v_x_1073_, v___y_1074_, v___y_1075_, v___y_1076_, v___y_1077_);
lean_dec(v___y_1077_);
lean_dec_ref(v___y_1076_);
lean_dec(v___y_1075_);
lean_dec_ref(v___y_1074_);
return v_res_1079_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___redArg(lean_object* v_mvarId_1080_, lean_object* v_x_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_){
_start:
{
lean_object* v___x_1087_; 
v___x_1087_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1080_, v_x_1081_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_);
if (lean_obj_tag(v___x_1087_) == 0)
{
lean_object* v_a_1088_; lean_object* v___x_1090_; uint8_t v_isShared_1091_; uint8_t v_isSharedCheck_1095_; 
v_a_1088_ = lean_ctor_get(v___x_1087_, 0);
v_isSharedCheck_1095_ = !lean_is_exclusive(v___x_1087_);
if (v_isSharedCheck_1095_ == 0)
{
v___x_1090_ = v___x_1087_;
v_isShared_1091_ = v_isSharedCheck_1095_;
goto v_resetjp_1089_;
}
else
{
lean_inc(v_a_1088_);
lean_dec(v___x_1087_);
v___x_1090_ = lean_box(0);
v_isShared_1091_ = v_isSharedCheck_1095_;
goto v_resetjp_1089_;
}
v_resetjp_1089_:
{
lean_object* v___x_1093_; 
if (v_isShared_1091_ == 0)
{
v___x_1093_ = v___x_1090_;
goto v_reusejp_1092_;
}
else
{
lean_object* v_reuseFailAlloc_1094_; 
v_reuseFailAlloc_1094_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1094_, 0, v_a_1088_);
v___x_1093_ = v_reuseFailAlloc_1094_;
goto v_reusejp_1092_;
}
v_reusejp_1092_:
{
return v___x_1093_;
}
}
}
else
{
lean_object* v_a_1096_; lean_object* v___x_1098_; uint8_t v_isShared_1099_; uint8_t v_isSharedCheck_1103_; 
v_a_1096_ = lean_ctor_get(v___x_1087_, 0);
v_isSharedCheck_1103_ = !lean_is_exclusive(v___x_1087_);
if (v_isSharedCheck_1103_ == 0)
{
v___x_1098_ = v___x_1087_;
v_isShared_1099_ = v_isSharedCheck_1103_;
goto v_resetjp_1097_;
}
else
{
lean_inc(v_a_1096_);
lean_dec(v___x_1087_);
v___x_1098_ = lean_box(0);
v_isShared_1099_ = v_isSharedCheck_1103_;
goto v_resetjp_1097_;
}
v_resetjp_1097_:
{
lean_object* v___x_1101_; 
if (v_isShared_1099_ == 0)
{
v___x_1101_ = v___x_1098_;
goto v_reusejp_1100_;
}
else
{
lean_object* v_reuseFailAlloc_1102_; 
v_reuseFailAlloc_1102_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1102_, 0, v_a_1096_);
v___x_1101_ = v_reuseFailAlloc_1102_;
goto v_reusejp_1100_;
}
v_reusejp_1100_:
{
return v___x_1101_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___redArg___boxed(lean_object* v_mvarId_1104_, lean_object* v_x_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_){
_start:
{
lean_object* v_res_1111_; 
v_res_1111_ = l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___redArg(v_mvarId_1104_, v_x_1105_, v___y_1106_, v___y_1107_, v___y_1108_, v___y_1109_);
lean_dec(v___y_1109_);
lean_dec_ref(v___y_1108_);
lean_dec(v___y_1107_);
lean_dec_ref(v___y_1106_);
return v_res_1111_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2(lean_object* v_00_u03b1_1112_, lean_object* v_mvarId_1113_, lean_object* v_x_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_){
_start:
{
lean_object* v___x_1120_; 
v___x_1120_ = l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___redArg(v_mvarId_1113_, v_x_1114_, v___y_1115_, v___y_1116_, v___y_1117_, v___y_1118_);
return v___x_1120_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___boxed(lean_object* v_00_u03b1_1121_, lean_object* v_mvarId_1122_, lean_object* v_x_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_){
_start:
{
lean_object* v_res_1129_; 
v_res_1129_ = l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2(v_00_u03b1_1121_, v_mvarId_1122_, v_x_1123_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_);
lean_dec(v___y_1127_);
lean_dec_ref(v___y_1126_);
lean_dec(v___y_1125_);
lean_dec_ref(v___y_1124_);
return v_res_1129_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___lam__1(lean_object* v___x_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_){
_start:
{
lean_object* v_toCold_1136_; lean_object* v_options_1137_; uint8_t v_hasTrace_1138_; 
v_toCold_1136_ = lean_ctor_get(v___y_1133_, 0);
v_options_1137_ = lean_ctor_get(v_toCold_1136_, 2);
v_hasTrace_1138_ = lean_ctor_get_uint8(v_options_1137_, sizeof(void*)*1);
if (v_hasTrace_1138_ == 0)
{
lean_object* v___x_1139_; lean_object* v___x_1140_; 
lean_dec(v___x_1130_);
v___x_1139_ = lean_box(v_hasTrace_1138_);
v___x_1140_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1140_, 0, v___x_1139_);
return v___x_1140_;
}
else
{
lean_object* v_inheritedTraceOptions_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; uint8_t v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; 
v_inheritedTraceOptions_1141_ = lean_ctor_get(v_toCold_1136_, 11);
v___x_1142_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__9));
v___x_1143_ = l_Lean_Name_append(v___x_1142_, v___x_1130_);
v___x_1144_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1141_, v_options_1137_, v___x_1143_);
lean_dec(v___x_1143_);
v___x_1145_ = lean_box(v___x_1144_);
v___x_1146_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1146_, 0, v___x_1145_);
return v___x_1146_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___lam__1___boxed(lean_object* v___x_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_){
_start:
{
lean_object* v_res_1153_; 
v_res_1153_ = l_Lean_Meta_splitSparseCasesOn___lam__1(v___x_1147_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_);
lean_dec(v___y_1151_);
lean_dec_ref(v___y_1150_);
lean_dec(v___y_1149_);
lean_dec_ref(v___y_1148_);
return v_res_1153_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_splitSparseCasesOn_spec__1(lean_object* v_a_1154_, lean_object* v_a_1155_){
_start:
{
if (lean_obj_tag(v_a_1154_) == 0)
{
lean_object* v___x_1156_; 
v___x_1156_ = l_List_reverse___redArg(v_a_1155_);
return v___x_1156_;
}
else
{
lean_object* v_head_1157_; lean_object* v_tail_1158_; lean_object* v___x_1160_; uint8_t v_isShared_1161_; uint8_t v_isSharedCheck_1167_; 
v_head_1157_ = lean_ctor_get(v_a_1154_, 0);
v_tail_1158_ = lean_ctor_get(v_a_1154_, 1);
v_isSharedCheck_1167_ = !lean_is_exclusive(v_a_1154_);
if (v_isSharedCheck_1167_ == 0)
{
v___x_1160_ = v_a_1154_;
v_isShared_1161_ = v_isSharedCheck_1167_;
goto v_resetjp_1159_;
}
else
{
lean_inc(v_tail_1158_);
lean_inc(v_head_1157_);
lean_dec(v_a_1154_);
v___x_1160_ = lean_box(0);
v_isShared_1161_ = v_isSharedCheck_1167_;
goto v_resetjp_1159_;
}
v_resetjp_1159_:
{
lean_object* v___x_1162_; lean_object* v___x_1164_; 
v___x_1162_ = l_Lean_MessageData_ofExpr(v_head_1157_);
if (v_isShared_1161_ == 0)
{
lean_ctor_set(v___x_1160_, 1, v_a_1155_);
lean_ctor_set(v___x_1160_, 0, v___x_1162_);
v___x_1164_ = v___x_1160_;
goto v_reusejp_1163_;
}
else
{
lean_object* v_reuseFailAlloc_1166_; 
v_reuseFailAlloc_1166_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1166_, 0, v___x_1162_);
lean_ctor_set(v_reuseFailAlloc_1166_, 1, v_a_1155_);
v___x_1164_ = v_reuseFailAlloc_1166_;
goto v_reusejp_1163_;
}
v_reusejp_1163_:
{
v_a_1154_ = v_tail_1158_;
v_a_1155_ = v___x_1164_;
goto _start;
}
}
}
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1169_; lean_object* v___x_1170_; 
v___x_1169_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__0));
v___x_1170_ = l_Lean_stringToMessageData(v___x_1169_);
return v___x_1170_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0(uint8_t v___y_1171_, lean_object* v_mvarId_1172_, lean_object* v___f_1173_, lean_object* v_val_1174_, lean_object* v___x_1175_, lean_object* v_fields_1176_, uint8_t v___x_1177_, lean_object* v_declName_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_){
_start:
{
lean_object* v___y_1185_; lean_object* v___y_1186_; lean_object* v___y_1187_; lean_object* v___y_1188_; lean_object* v___y_1189_; lean_object* v___y_1190_; lean_object* v___y_1200_; lean_object* v___y_1201_; lean_object* v___y_1202_; lean_object* v___y_1203_; 
if (v___y_1171_ == 0)
{
lean_object* v___x_1245_; 
lean_dec(v_declName_1178_);
lean_dec_ref(v_fields_1176_);
lean_dec_ref(v_val_1174_);
v___x_1245_ = l_Lean_MVarId_modifyTargetEqLHS(v_mvarId_1172_, v___f_1173_, v___y_1179_, v___y_1180_, v___y_1181_, v___y_1182_);
return v___x_1245_;
}
else
{
lean_object* v___x_1246_; lean_object* v___x_1247_; uint8_t v___x_1248_; 
lean_dec_ref(v___f_1173_);
v___x_1246_ = lean_array_get_size(v_fields_1176_);
v___x_1247_ = lean_unsigned_to_nat(1u);
v___x_1248_ = lean_nat_dec_eq(v___x_1246_, v___x_1247_);
if (v___x_1248_ == 0)
{
lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; 
v___x_1249_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1);
lean_inc_ref(v_fields_1176_);
v___x_1250_ = lean_array_to_list(v_fields_1176_);
v___x_1251_ = lean_box(0);
v___x_1252_ = l_List_mapTR_loop___at___00Lean_Meta_splitSparseCasesOn_spec__1(v___x_1250_, v___x_1251_);
v___x_1253_ = l_Lean_MessageData_ofList(v___x_1252_);
v___x_1254_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1254_, 0, v___x_1249_);
lean_ctor_set(v___x_1254_, 1, v___x_1253_);
v___x_1255_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1254_, v___y_1179_, v___y_1180_, v___y_1181_, v___y_1182_);
if (lean_obj_tag(v___x_1255_) == 0)
{
lean_dec_ref_known(v___x_1255_, 1);
v___y_1200_ = v___y_1179_;
v___y_1201_ = v___y_1180_;
v___y_1202_ = v___y_1181_;
v___y_1203_ = v___y_1182_;
goto v___jp_1199_;
}
else
{
lean_object* v_a_1256_; lean_object* v___x_1258_; uint8_t v_isShared_1259_; uint8_t v_isSharedCheck_1263_; 
lean_dec(v_declName_1178_);
lean_dec_ref(v_fields_1176_);
lean_dec_ref(v_val_1174_);
lean_dec(v_mvarId_1172_);
v_a_1256_ = lean_ctor_get(v___x_1255_, 0);
v_isSharedCheck_1263_ = !lean_is_exclusive(v___x_1255_);
if (v_isSharedCheck_1263_ == 0)
{
v___x_1258_ = v___x_1255_;
v_isShared_1259_ = v_isSharedCheck_1263_;
goto v_resetjp_1257_;
}
else
{
lean_inc(v_a_1256_);
lean_dec(v___x_1255_);
v___x_1258_ = lean_box(0);
v_isShared_1259_ = v_isSharedCheck_1263_;
goto v_resetjp_1257_;
}
v_resetjp_1257_:
{
lean_object* v___x_1261_; 
if (v_isShared_1259_ == 0)
{
v___x_1261_ = v___x_1258_;
goto v_reusejp_1260_;
}
else
{
lean_object* v_reuseFailAlloc_1262_; 
v_reuseFailAlloc_1262_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1262_, 0, v_a_1256_);
v___x_1261_ = v_reuseFailAlloc_1262_;
goto v_reusejp_1260_;
}
v_reusejp_1260_:
{
return v___x_1261_;
}
}
}
}
else
{
v___y_1200_ = v___y_1179_;
v___y_1201_ = v___y_1180_;
v___y_1202_ = v___y_1181_;
v___y_1203_ = v___y_1182_;
goto v___jp_1199_;
}
}
v___jp_1184_:
{
lean_object* v_arity_1191_; lean_object* v___x_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; 
v_arity_1191_ = lean_ctor_get(v_val_1174_, 2);
lean_inc(v_arity_1191_);
lean_dec_ref(v_val_1174_);
v___x_1192_ = lean_unsigned_to_nat(0u);
v___x_1193_ = l_Array_toSubarray___redArg(v___y_1190_, v___x_1192_, v_arity_1191_);
v___x_1194_ = l_Subarray_copy___redArg(v___x_1193_);
v___x_1195_ = l_Lean_mkAppN(v___y_1185_, v___x_1194_);
lean_dec_ref(v___x_1194_);
v___x_1196_ = lean_array_get(v___x_1175_, v_fields_1176_, v___x_1192_);
lean_dec_ref(v_fields_1176_);
v___x_1197_ = l_Lean_Expr_app___override(v___x_1195_, v___x_1196_);
v___x_1198_ = l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq(v_mvarId_1172_, v___x_1197_, v___x_1177_, v___y_1188_, v___y_1186_, v___y_1187_, v___y_1189_);
return v___x_1198_;
}
v___jp_1199_:
{
lean_object* v___x_1204_; 
v___x_1204_ = l_Lean_Meta_getSparseCasesOnEq(v_declName_1178_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_);
if (lean_obj_tag(v___x_1204_) == 0)
{
lean_object* v_a_1205_; lean_object* v___x_1206_; 
v_a_1205_ = lean_ctor_get(v___x_1204_, 0);
lean_inc(v_a_1205_);
lean_dec_ref_known(v___x_1204_, 1);
lean_inc(v_mvarId_1172_);
v___x_1206_ = l_Lean_MVarId_getType(v_mvarId_1172_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_);
if (lean_obj_tag(v___x_1206_) == 0)
{
lean_object* v_a_1207_; lean_object* v___x_1208_; 
v_a_1207_ = lean_ctor_get(v___x_1206_, 0);
lean_inc(v_a_1207_);
lean_dec_ref_known(v___x_1206_, 1);
v___x_1208_ = l_Lean_Meta_matchEqHEqLHS_x3f(v_a_1207_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_);
if (lean_obj_tag(v___x_1208_) == 0)
{
lean_object* v_a_1209_; 
v_a_1209_ = lean_ctor_get(v___x_1208_, 0);
lean_inc(v_a_1209_);
lean_dec_ref_known(v___x_1208_, 1);
if (lean_obj_tag(v_a_1209_) == 1)
{
lean_object* v_val_1210_; lean_object* v_snd_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; uint8_t v___x_1215_; 
v_val_1210_ = lean_ctor_get(v_a_1209_, 0);
lean_inc(v_val_1210_);
lean_dec_ref_known(v_a_1209_, 1);
v_snd_1211_ = lean_ctor_get(v_val_1210_, 1);
lean_inc(v_snd_1211_);
lean_dec(v_val_1210_);
v___x_1212_ = l_Lean_Expr_getAppFn(v_snd_1211_);
v___x_1213_ = l_Lean_Expr_constLevels_x21(v___x_1212_);
lean_dec_ref(v___x_1212_);
v___x_1214_ = l_Lean_mkConst(v_a_1205_, v___x_1213_);
v___x_1215_ = l_Lean_Expr_isApp(v_snd_1211_);
if (v___x_1215_ == 0)
{
lean_object* v___x_1216_; 
lean_dec(v_snd_1211_);
v___x_1216_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__0));
v___y_1185_ = v___x_1214_;
v___y_1186_ = v___y_1201_;
v___y_1187_ = v___y_1202_;
v___y_1188_ = v___y_1200_;
v___y_1189_ = v___y_1203_;
v___y_1190_ = v___x_1216_;
goto v___jp_1184_;
}
else
{
lean_object* v___x_1217_; lean_object* v___x_1218_; 
v___x_1217_ = l_Lean_Expr_getAppNumArgs(v_snd_1211_);
v___x_1218_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1217_, v_snd_1211_);
lean_dec(v_snd_1211_);
lean_dec(v___x_1217_);
v___y_1185_ = v___x_1214_;
v___y_1186_ = v___y_1201_;
v___y_1187_ = v___y_1202_;
v___y_1188_ = v___y_1200_;
v___y_1189_ = v___y_1203_;
v___y_1190_ = v___x_1218_;
goto v___jp_1184_;
}
}
else
{
lean_object* v___x_1219_; lean_object* v___x_1220_; 
lean_dec(v_a_1209_);
lean_dec(v_a_1205_);
lean_dec_ref(v_fields_1176_);
lean_dec_ref(v_val_1174_);
lean_dec(v_mvarId_1172_);
v___x_1219_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__16, &l_Lean_Meta_reduceSparseCasesOn___closed__16_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__16);
v___x_1220_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1219_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_);
return v___x_1220_;
}
}
else
{
lean_object* v_a_1221_; lean_object* v___x_1223_; uint8_t v_isShared_1224_; uint8_t v_isSharedCheck_1228_; 
lean_dec(v_a_1205_);
lean_dec_ref(v_fields_1176_);
lean_dec_ref(v_val_1174_);
lean_dec(v_mvarId_1172_);
v_a_1221_ = lean_ctor_get(v___x_1208_, 0);
v_isSharedCheck_1228_ = !lean_is_exclusive(v___x_1208_);
if (v_isSharedCheck_1228_ == 0)
{
v___x_1223_ = v___x_1208_;
v_isShared_1224_ = v_isSharedCheck_1228_;
goto v_resetjp_1222_;
}
else
{
lean_inc(v_a_1221_);
lean_dec(v___x_1208_);
v___x_1223_ = lean_box(0);
v_isShared_1224_ = v_isSharedCheck_1228_;
goto v_resetjp_1222_;
}
v_resetjp_1222_:
{
lean_object* v___x_1226_; 
if (v_isShared_1224_ == 0)
{
v___x_1226_ = v___x_1223_;
goto v_reusejp_1225_;
}
else
{
lean_object* v_reuseFailAlloc_1227_; 
v_reuseFailAlloc_1227_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1227_, 0, v_a_1221_);
v___x_1226_ = v_reuseFailAlloc_1227_;
goto v_reusejp_1225_;
}
v_reusejp_1225_:
{
return v___x_1226_;
}
}
}
}
else
{
lean_object* v_a_1229_; lean_object* v___x_1231_; uint8_t v_isShared_1232_; uint8_t v_isSharedCheck_1236_; 
lean_dec(v_a_1205_);
lean_dec_ref(v_fields_1176_);
lean_dec_ref(v_val_1174_);
lean_dec(v_mvarId_1172_);
v_a_1229_ = lean_ctor_get(v___x_1206_, 0);
v_isSharedCheck_1236_ = !lean_is_exclusive(v___x_1206_);
if (v_isSharedCheck_1236_ == 0)
{
v___x_1231_ = v___x_1206_;
v_isShared_1232_ = v_isSharedCheck_1236_;
goto v_resetjp_1230_;
}
else
{
lean_inc(v_a_1229_);
lean_dec(v___x_1206_);
v___x_1231_ = lean_box(0);
v_isShared_1232_ = v_isSharedCheck_1236_;
goto v_resetjp_1230_;
}
v_resetjp_1230_:
{
lean_object* v___x_1234_; 
if (v_isShared_1232_ == 0)
{
v___x_1234_ = v___x_1231_;
goto v_reusejp_1233_;
}
else
{
lean_object* v_reuseFailAlloc_1235_; 
v_reuseFailAlloc_1235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1235_, 0, v_a_1229_);
v___x_1234_ = v_reuseFailAlloc_1235_;
goto v_reusejp_1233_;
}
v_reusejp_1233_:
{
return v___x_1234_;
}
}
}
}
else
{
lean_object* v_a_1237_; lean_object* v___x_1239_; uint8_t v_isShared_1240_; uint8_t v_isSharedCheck_1244_; 
lean_dec_ref(v_fields_1176_);
lean_dec_ref(v_val_1174_);
lean_dec(v_mvarId_1172_);
v_a_1237_ = lean_ctor_get(v___x_1204_, 0);
v_isSharedCheck_1244_ = !lean_is_exclusive(v___x_1204_);
if (v_isSharedCheck_1244_ == 0)
{
v___x_1239_ = v___x_1204_;
v_isShared_1240_ = v_isSharedCheck_1244_;
goto v_resetjp_1238_;
}
else
{
lean_inc(v_a_1237_);
lean_dec(v___x_1204_);
v___x_1239_ = lean_box(0);
v_isShared_1240_ = v_isSharedCheck_1244_;
goto v_resetjp_1238_;
}
v_resetjp_1238_:
{
lean_object* v___x_1242_; 
if (v_isShared_1240_ == 0)
{
v___x_1242_ = v___x_1239_;
goto v_reusejp_1241_;
}
else
{
lean_object* v_reuseFailAlloc_1243_; 
v_reuseFailAlloc_1243_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1243_, 0, v_a_1237_);
v___x_1242_ = v_reuseFailAlloc_1243_;
goto v_reusejp_1241_;
}
v_reusejp_1241_:
{
return v___x_1242_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___boxed(lean_object* v___y_1264_, lean_object* v_mvarId_1265_, lean_object* v___f_1266_, lean_object* v_val_1267_, lean_object* v___x_1268_, lean_object* v_fields_1269_, lean_object* v___x_1270_, lean_object* v_declName_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_){
_start:
{
uint8_t v___y_30181__boxed_1277_; uint8_t v___x_30185__boxed_1278_; lean_object* v_res_1279_; 
v___y_30181__boxed_1277_ = lean_unbox(v___y_1264_);
v___x_30185__boxed_1278_ = lean_unbox(v___x_1270_);
v_res_1279_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0(v___y_30181__boxed_1277_, v_mvarId_1265_, v___f_1266_, v_val_1267_, v___x_1268_, v_fields_1269_, v___x_30185__boxed_1278_, v_declName_1271_, v___y_1272_, v___y_1273_, v___y_1274_, v___y_1275_);
lean_dec(v___y_1275_);
lean_dec_ref(v___y_1274_);
lean_dec(v___y_1273_);
lean_dec_ref(v___y_1272_);
lean_dec_ref(v___x_1268_);
return v_res_1279_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5(lean_object* v_declName_1280_, lean_object* v_val_1281_, uint8_t v___x_1282_, uint8_t v___x_1283_, size_t v_sz_1284_, size_t v_i_1285_, lean_object* v_bs_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_){
_start:
{
uint8_t v___x_1292_; 
v___x_1292_ = lean_usize_dec_lt(v_i_1285_, v_sz_1284_);
if (v___x_1292_ == 0)
{
lean_object* v___x_1293_; 
lean_dec_ref(v_val_1281_);
lean_dec(v_declName_1280_);
v___x_1293_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1293_, 0, v_bs_1286_);
return v___x_1293_;
}
else
{
lean_object* v_v_1294_; lean_object* v_toInductionSubgoal_1295_; lean_object* v_ctorName_1296_; lean_object* v_mvarId_1297_; lean_object* v_fields_1298_; lean_object* v___f_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v_bs_x27_1302_; uint8_t v___y_1304_; 
v_v_1294_ = lean_array_uget_borrowed(v_bs_1286_, v_i_1285_);
v_toInductionSubgoal_1295_ = lean_ctor_get(v_v_1294_, 0);
v_ctorName_1296_ = lean_ctor_get(v_v_1294_, 1);
lean_inc(v_ctorName_1296_);
v_mvarId_1297_ = lean_ctor_get(v_toInductionSubgoal_1295_, 0);
lean_inc(v_mvarId_1297_);
v_fields_1298_ = lean_ctor_get(v_toInductionSubgoal_1295_, 1);
lean_inc_ref(v_fields_1298_);
v___f_1299_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__0));
v___x_1300_ = l_Lean_instInhabitedExpr;
v___x_1301_ = lean_unsigned_to_nat(0u);
v_bs_x27_1302_ = lean_array_uset(v_bs_1286_, v_i_1285_, v___x_1301_);
if (lean_obj_tag(v_ctorName_1296_) == 0)
{
v___y_1304_ = v___x_1283_;
goto v___jp_1303_;
}
else
{
lean_dec_ref_known(v_ctorName_1296_, 1);
v___y_1304_ = v___x_1282_;
goto v___jp_1303_;
}
v___jp_1303_:
{
lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___y_1307_; lean_object* v___x_1308_; 
v___x_1305_ = lean_box(v___y_1304_);
v___x_1306_ = lean_box(v___x_1282_);
lean_inc(v_declName_1280_);
lean_inc_ref(v_val_1281_);
lean_inc(v_mvarId_1297_);
v___y_1307_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___boxed), 13, 8);
lean_closure_set(v___y_1307_, 0, v___x_1305_);
lean_closure_set(v___y_1307_, 1, v_mvarId_1297_);
lean_closure_set(v___y_1307_, 2, v___f_1299_);
lean_closure_set(v___y_1307_, 3, v_val_1281_);
lean_closure_set(v___y_1307_, 4, v___x_1300_);
lean_closure_set(v___y_1307_, 5, v_fields_1298_);
lean_closure_set(v___y_1307_, 6, v___x_1306_);
lean_closure_set(v___y_1307_, 7, v_declName_1280_);
v___x_1308_ = l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___redArg(v_mvarId_1297_, v___y_1307_, v___y_1287_, v___y_1288_, v___y_1289_, v___y_1290_);
if (lean_obj_tag(v___x_1308_) == 0)
{
lean_object* v_a_1309_; size_t v___x_1310_; size_t v___x_1311_; lean_object* v___x_1312_; 
v_a_1309_ = lean_ctor_get(v___x_1308_, 0);
lean_inc(v_a_1309_);
lean_dec_ref_known(v___x_1308_, 1);
v___x_1310_ = ((size_t)1ULL);
v___x_1311_ = lean_usize_add(v_i_1285_, v___x_1310_);
v___x_1312_ = lean_array_uset(v_bs_x27_1302_, v_i_1285_, v_a_1309_);
v_i_1285_ = v___x_1311_;
v_bs_1286_ = v___x_1312_;
goto _start;
}
else
{
lean_object* v_a_1314_; lean_object* v___x_1316_; uint8_t v_isShared_1317_; uint8_t v_isSharedCheck_1321_; 
lean_dec_ref(v_bs_x27_1302_);
lean_dec_ref(v_val_1281_);
lean_dec(v_declName_1280_);
v_a_1314_ = lean_ctor_get(v___x_1308_, 0);
v_isSharedCheck_1321_ = !lean_is_exclusive(v___x_1308_);
if (v_isSharedCheck_1321_ == 0)
{
v___x_1316_ = v___x_1308_;
v_isShared_1317_ = v_isSharedCheck_1321_;
goto v_resetjp_1315_;
}
else
{
lean_inc(v_a_1314_);
lean_dec(v___x_1308_);
v___x_1316_ = lean_box(0);
v_isShared_1317_ = v_isSharedCheck_1321_;
goto v_resetjp_1315_;
}
v_resetjp_1315_:
{
lean_object* v___x_1319_; 
if (v_isShared_1317_ == 0)
{
v___x_1319_ = v___x_1316_;
goto v_reusejp_1318_;
}
else
{
lean_object* v_reuseFailAlloc_1320_; 
v_reuseFailAlloc_1320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1320_, 0, v_a_1314_);
v___x_1319_ = v_reuseFailAlloc_1320_;
goto v_reusejp_1318_;
}
v_reusejp_1318_:
{
return v___x_1319_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___boxed(lean_object* v_declName_1322_, lean_object* v_val_1323_, lean_object* v___x_1324_, lean_object* v___x_1325_, lean_object* v_sz_1326_, lean_object* v_i_1327_, lean_object* v_bs_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_){
_start:
{
uint8_t v___x_30380__boxed_1334_; uint8_t v___x_30381__boxed_1335_; size_t v_sz_boxed_1336_; size_t v_i_boxed_1337_; lean_object* v_res_1338_; 
v___x_30380__boxed_1334_ = lean_unbox(v___x_1324_);
v___x_30381__boxed_1335_ = lean_unbox(v___x_1325_);
v_sz_boxed_1336_ = lean_unbox_usize(v_sz_1326_);
lean_dec(v_sz_1326_);
v_i_boxed_1337_ = lean_unbox_usize(v_i_1327_);
lean_dec(v_i_1327_);
v_res_1338_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5(v_declName_1322_, v_val_1323_, v___x_30380__boxed_1334_, v___x_30381__boxed_1335_, v_sz_boxed_1336_, v_i_boxed_1337_, v_bs_1328_, v___y_1329_, v___y_1330_, v___y_1331_, v___y_1332_);
lean_dec(v___y_1332_);
lean_dec_ref(v___y_1331_);
lean_dec(v___y_1330_);
lean_dec_ref(v___y_1329_);
return v_res_1338_;
}
}
static lean_object* _init_l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2(void){
_start:
{
lean_object* v___x_1342_; lean_object* v___x_1343_; 
v___x_1342_ = ((lean_object*)(l_Lean_Meta_splitSparseCasesOn___lam__0___closed__1));
v___x_1343_ = l_Lean_stringToMessageData(v___x_1342_);
return v___x_1343_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___lam__0(lean_object* v_val_1344_, lean_object* v___x_1345_, lean_object* v_xs_1346_, lean_object* v_mvarId_1347_, uint8_t v___x_1348_, lean_object* v_declName_1349_, uint8_t v_hasTrace_1350_, lean_object* v_____r_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_){
_start:
{
lean_object* v___y_1358_; lean_object* v___y_1359_; lean_object* v___y_1360_; lean_object* v___y_1361_; lean_object* v___y_1362_; lean_object* v___y_1363_; lean_object* v_majorPos_1381_; lean_object* v_arity_1382_; lean_object* v_insterestingCtors_1383_; lean_object* v___y_1385_; lean_object* v___y_1386_; lean_object* v___y_1387_; lean_object* v___y_1388_; lean_object* v___x_1403_; uint8_t v___x_1404_; 
v_majorPos_1381_ = lean_ctor_get(v_val_1344_, 1);
v_arity_1382_ = lean_ctor_get(v_val_1344_, 2);
v_insterestingCtors_1383_ = lean_ctor_get(v_val_1344_, 3);
v___x_1403_ = lean_array_get_size(v_xs_1346_);
v___x_1404_ = lean_nat_dec_lt(v___x_1403_, v_arity_1382_);
if (v___x_1404_ == 0)
{
v___y_1385_ = v___y_1352_;
v___y_1386_ = v___y_1353_;
v___y_1387_ = v___y_1354_;
v___y_1388_ = v___y_1355_;
goto v___jp_1384_;
}
else
{
lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v_a_1407_; lean_object* v___x_1409_; uint8_t v_isShared_1410_; uint8_t v_isSharedCheck_1414_; 
lean_dec(v_declName_1349_);
lean_dec(v_mvarId_1347_);
lean_dec_ref(v_val_1344_);
v___x_1405_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1, &l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1_once, _init_l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1);
v___x_1406_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1405_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_);
v_a_1407_ = lean_ctor_get(v___x_1406_, 0);
v_isSharedCheck_1414_ = !lean_is_exclusive(v___x_1406_);
if (v_isSharedCheck_1414_ == 0)
{
v___x_1409_ = v___x_1406_;
v_isShared_1410_ = v_isSharedCheck_1414_;
goto v_resetjp_1408_;
}
else
{
lean_inc(v_a_1407_);
lean_dec(v___x_1406_);
v___x_1409_ = lean_box(0);
v_isShared_1410_ = v_isSharedCheck_1414_;
goto v_resetjp_1408_;
}
v_resetjp_1408_:
{
lean_object* v___x_1412_; 
if (v_isShared_1410_ == 0)
{
v___x_1412_ = v___x_1409_;
goto v_reusejp_1411_;
}
else
{
lean_object* v_reuseFailAlloc_1413_; 
v_reuseFailAlloc_1413_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1413_, 0, v_a_1407_);
v___x_1412_ = v_reuseFailAlloc_1413_;
goto v_reusejp_1411_;
}
v_reusejp_1411_:
{
return v___x_1412_;
}
}
}
v___jp_1357_:
{
lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; 
v___x_1364_ = lean_array_get_borrowed(v___x_1345_, v_xs_1346_, v___y_1358_);
lean_dec(v___y_1358_);
v___x_1365_ = l_Lean_Expr_fvarId_x21(v___x_1364_);
v___x_1366_ = ((lean_object*)(l_Lean_Meta_splitSparseCasesOn___lam__0___closed__0));
v___x_1367_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1367_, 0, v___y_1359_);
v___x_1368_ = l_Lean_MVarId_cases(v_mvarId_1347_, v___x_1365_, v___x_1366_, v___x_1348_, v___x_1367_, v___x_1348_, v___y_1360_, v___y_1361_, v___y_1362_, v___y_1363_);
if (lean_obj_tag(v___x_1368_) == 0)
{
lean_object* v_a_1369_; size_t v_sz_1370_; size_t v___x_1371_; lean_object* v___x_1372_; 
v_a_1369_ = lean_ctor_get(v___x_1368_, 0);
lean_inc(v_a_1369_);
lean_dec_ref_known(v___x_1368_, 1);
v_sz_1370_ = lean_array_size(v_a_1369_);
v___x_1371_ = ((size_t)0ULL);
v___x_1372_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5(v_declName_1349_, v_val_1344_, v___x_1348_, v_hasTrace_1350_, v_sz_1370_, v___x_1371_, v_a_1369_, v___y_1360_, v___y_1361_, v___y_1362_, v___y_1363_);
return v___x_1372_;
}
else
{
lean_object* v_a_1373_; lean_object* v___x_1375_; uint8_t v_isShared_1376_; uint8_t v_isSharedCheck_1380_; 
lean_dec(v_declName_1349_);
lean_dec_ref(v_val_1344_);
v_a_1373_ = lean_ctor_get(v___x_1368_, 0);
v_isSharedCheck_1380_ = !lean_is_exclusive(v___x_1368_);
if (v_isSharedCheck_1380_ == 0)
{
v___x_1375_ = v___x_1368_;
v_isShared_1376_ = v_isSharedCheck_1380_;
goto v_resetjp_1374_;
}
else
{
lean_inc(v_a_1373_);
lean_dec(v___x_1368_);
v___x_1375_ = lean_box(0);
v_isShared_1376_ = v_isSharedCheck_1380_;
goto v_resetjp_1374_;
}
v_resetjp_1374_:
{
lean_object* v___x_1378_; 
if (v_isShared_1376_ == 0)
{
v___x_1378_ = v___x_1375_;
goto v_reusejp_1377_;
}
else
{
lean_object* v_reuseFailAlloc_1379_; 
v_reuseFailAlloc_1379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1379_, 0, v_a_1373_);
v___x_1378_ = v_reuseFailAlloc_1379_;
goto v_reusejp_1377_;
}
v_reusejp_1377_:
{
return v___x_1378_;
}
}
}
}
v___jp_1384_:
{
lean_object* v___x_1389_; uint8_t v___x_1390_; 
v___x_1389_ = lean_array_get_borrowed(v___x_1345_, v_xs_1346_, v_majorPos_1381_);
v___x_1390_ = l_Lean_Expr_isFVar(v___x_1389_);
if (v___x_1390_ == 0)
{
lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v_a_1395_; lean_object* v___x_1397_; uint8_t v_isShared_1398_; uint8_t v_isSharedCheck_1402_; 
lean_dec(v_declName_1349_);
lean_dec(v_mvarId_1347_);
lean_dec_ref(v_val_1344_);
v___x_1391_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2, &l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2_once, _init_l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2);
lean_inc(v___x_1389_);
v___x_1392_ = l_Lean_indentExpr(v___x_1389_);
v___x_1393_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1393_, 0, v___x_1391_);
lean_ctor_set(v___x_1393_, 1, v___x_1392_);
v___x_1394_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1393_, v___y_1385_, v___y_1386_, v___y_1387_, v___y_1388_);
v_a_1395_ = lean_ctor_get(v___x_1394_, 0);
v_isSharedCheck_1402_ = !lean_is_exclusive(v___x_1394_);
if (v_isSharedCheck_1402_ == 0)
{
v___x_1397_ = v___x_1394_;
v_isShared_1398_ = v_isSharedCheck_1402_;
goto v_resetjp_1396_;
}
else
{
lean_inc(v_a_1395_);
lean_dec(v___x_1394_);
v___x_1397_ = lean_box(0);
v_isShared_1398_ = v_isSharedCheck_1402_;
goto v_resetjp_1396_;
}
v_resetjp_1396_:
{
lean_object* v___x_1400_; 
if (v_isShared_1398_ == 0)
{
v___x_1400_ = v___x_1397_;
goto v_reusejp_1399_;
}
else
{
lean_object* v_reuseFailAlloc_1401_; 
v_reuseFailAlloc_1401_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1401_, 0, v_a_1395_);
v___x_1400_ = v_reuseFailAlloc_1401_;
goto v_reusejp_1399_;
}
v_reusejp_1399_:
{
return v___x_1400_;
}
}
}
else
{
lean_inc_ref(v_insterestingCtors_1383_);
lean_inc(v_majorPos_1381_);
v___y_1358_ = v_majorPos_1381_;
v___y_1359_ = v_insterestingCtors_1383_;
v___y_1360_ = v___y_1385_;
v___y_1361_ = v___y_1386_;
v___y_1362_ = v___y_1387_;
v___y_1363_ = v___y_1388_;
goto v___jp_1357_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___lam__0___boxed(lean_object* v_val_1415_, lean_object* v___x_1416_, lean_object* v_xs_1417_, lean_object* v_mvarId_1418_, lean_object* v___x_1419_, lean_object* v_declName_1420_, lean_object* v_hasTrace_1421_, lean_object* v_____r_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_){
_start:
{
uint8_t v___x_30469__boxed_1428_; uint8_t v_hasTrace_boxed_1429_; lean_object* v_res_1430_; 
v___x_30469__boxed_1428_ = lean_unbox(v___x_1419_);
v_hasTrace_boxed_1429_ = lean_unbox(v_hasTrace_1421_);
v_res_1430_ = l_Lean_Meta_splitSparseCasesOn___lam__0(v_val_1415_, v___x_1416_, v_xs_1417_, v_mvarId_1418_, v___x_30469__boxed_1428_, v_declName_1420_, v_hasTrace_boxed_1429_, v_____r_1422_, v___y_1423_, v___y_1424_, v___y_1425_, v___y_1426_);
lean_dec(v___y_1426_);
lean_dec_ref(v___y_1425_);
lean_dec(v___y_1424_);
lean_dec_ref(v___y_1423_);
lean_dec_ref(v_xs_1417_);
lean_dec_ref(v___x_1416_);
return v_res_1430_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4___lam__0(uint8_t v___y_1431_, lean_object* v_mvarId_1432_, lean_object* v___f_1433_, lean_object* v_val_1434_, lean_object* v___x_1435_, lean_object* v_fields_1436_, uint8_t v___x_1437_, lean_object* v_declName_1438_, lean_object* v___y_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_){
_start:
{
lean_object* v___y_1445_; lean_object* v___y_1446_; lean_object* v___y_1447_; lean_object* v___y_1448_; lean_object* v___y_1449_; lean_object* v___y_1450_; lean_object* v___y_1460_; lean_object* v___y_1461_; lean_object* v___y_1462_; lean_object* v___y_1463_; 
if (v___y_1431_ == 0)
{
lean_object* v___x_1505_; 
lean_dec(v_declName_1438_);
lean_dec_ref(v_fields_1436_);
lean_dec_ref(v_val_1434_);
v___x_1505_ = l_Lean_MVarId_modifyTargetEqLHS(v_mvarId_1432_, v___f_1433_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_);
return v___x_1505_;
}
else
{
lean_object* v___x_1506_; lean_object* v___x_1507_; uint8_t v___x_1508_; 
lean_dec_ref(v___f_1433_);
v___x_1506_ = lean_array_get_size(v_fields_1436_);
v___x_1507_ = lean_unsigned_to_nat(1u);
v___x_1508_ = lean_nat_dec_eq(v___x_1506_, v___x_1507_);
if (v___x_1508_ == 0)
{
lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; 
v___x_1509_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1);
lean_inc_ref(v_fields_1436_);
v___x_1510_ = lean_array_to_list(v_fields_1436_);
v___x_1511_ = lean_box(0);
v___x_1512_ = l_List_mapTR_loop___at___00Lean_Meta_splitSparseCasesOn_spec__1(v___x_1510_, v___x_1511_);
v___x_1513_ = l_Lean_MessageData_ofList(v___x_1512_);
v___x_1514_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1514_, 0, v___x_1509_);
lean_ctor_set(v___x_1514_, 1, v___x_1513_);
v___x_1515_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1514_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_);
if (lean_obj_tag(v___x_1515_) == 0)
{
lean_dec_ref_known(v___x_1515_, 1);
v___y_1460_ = v___y_1439_;
v___y_1461_ = v___y_1440_;
v___y_1462_ = v___y_1441_;
v___y_1463_ = v___y_1442_;
goto v___jp_1459_;
}
else
{
lean_object* v_a_1516_; lean_object* v___x_1518_; uint8_t v_isShared_1519_; uint8_t v_isSharedCheck_1523_; 
lean_dec(v_declName_1438_);
lean_dec_ref(v_fields_1436_);
lean_dec_ref(v_val_1434_);
lean_dec(v_mvarId_1432_);
v_a_1516_ = lean_ctor_get(v___x_1515_, 0);
v_isSharedCheck_1523_ = !lean_is_exclusive(v___x_1515_);
if (v_isSharedCheck_1523_ == 0)
{
v___x_1518_ = v___x_1515_;
v_isShared_1519_ = v_isSharedCheck_1523_;
goto v_resetjp_1517_;
}
else
{
lean_inc(v_a_1516_);
lean_dec(v___x_1515_);
v___x_1518_ = lean_box(0);
v_isShared_1519_ = v_isSharedCheck_1523_;
goto v_resetjp_1517_;
}
v_resetjp_1517_:
{
lean_object* v___x_1521_; 
if (v_isShared_1519_ == 0)
{
v___x_1521_ = v___x_1518_;
goto v_reusejp_1520_;
}
else
{
lean_object* v_reuseFailAlloc_1522_; 
v_reuseFailAlloc_1522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1522_, 0, v_a_1516_);
v___x_1521_ = v_reuseFailAlloc_1522_;
goto v_reusejp_1520_;
}
v_reusejp_1520_:
{
return v___x_1521_;
}
}
}
}
else
{
v___y_1460_ = v___y_1439_;
v___y_1461_ = v___y_1440_;
v___y_1462_ = v___y_1441_;
v___y_1463_ = v___y_1442_;
goto v___jp_1459_;
}
}
v___jp_1444_:
{
lean_object* v_arity_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; 
v_arity_1451_ = lean_ctor_get(v_val_1434_, 2);
lean_inc(v_arity_1451_);
lean_dec_ref(v_val_1434_);
v___x_1452_ = lean_unsigned_to_nat(0u);
v___x_1453_ = l_Array_toSubarray___redArg(v___y_1450_, v___x_1452_, v_arity_1451_);
v___x_1454_ = l_Subarray_copy___redArg(v___x_1453_);
v___x_1455_ = l_Lean_mkAppN(v___y_1445_, v___x_1454_);
lean_dec_ref(v___x_1454_);
v___x_1456_ = lean_array_get(v___x_1435_, v_fields_1436_, v___x_1452_);
lean_dec_ref(v_fields_1436_);
v___x_1457_ = l_Lean_Expr_app___override(v___x_1455_, v___x_1456_);
v___x_1458_ = l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq(v_mvarId_1432_, v___x_1457_, v___x_1437_, v___y_1449_, v___y_1447_, v___y_1446_, v___y_1448_);
return v___x_1458_;
}
v___jp_1459_:
{
lean_object* v___x_1464_; 
v___x_1464_ = l_Lean_Meta_getSparseCasesOnEq(v_declName_1438_, v___y_1460_, v___y_1461_, v___y_1462_, v___y_1463_);
if (lean_obj_tag(v___x_1464_) == 0)
{
lean_object* v_a_1465_; lean_object* v___x_1466_; 
v_a_1465_ = lean_ctor_get(v___x_1464_, 0);
lean_inc(v_a_1465_);
lean_dec_ref_known(v___x_1464_, 1);
lean_inc(v_mvarId_1432_);
v___x_1466_ = l_Lean_MVarId_getType(v_mvarId_1432_, v___y_1460_, v___y_1461_, v___y_1462_, v___y_1463_);
if (lean_obj_tag(v___x_1466_) == 0)
{
lean_object* v_a_1467_; lean_object* v___x_1468_; 
v_a_1467_ = lean_ctor_get(v___x_1466_, 0);
lean_inc(v_a_1467_);
lean_dec_ref_known(v___x_1466_, 1);
v___x_1468_ = l_Lean_Meta_matchEqHEqLHS_x3f(v_a_1467_, v___y_1460_, v___y_1461_, v___y_1462_, v___y_1463_);
if (lean_obj_tag(v___x_1468_) == 0)
{
lean_object* v_a_1469_; 
v_a_1469_ = lean_ctor_get(v___x_1468_, 0);
lean_inc(v_a_1469_);
lean_dec_ref_known(v___x_1468_, 1);
if (lean_obj_tag(v_a_1469_) == 1)
{
lean_object* v_val_1470_; lean_object* v_snd_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; uint8_t v___x_1475_; 
v_val_1470_ = lean_ctor_get(v_a_1469_, 0);
lean_inc(v_val_1470_);
lean_dec_ref_known(v_a_1469_, 1);
v_snd_1471_ = lean_ctor_get(v_val_1470_, 1);
lean_inc(v_snd_1471_);
lean_dec(v_val_1470_);
v___x_1472_ = l_Lean_Expr_getAppFn(v_snd_1471_);
v___x_1473_ = l_Lean_Expr_constLevels_x21(v___x_1472_);
lean_dec_ref(v___x_1472_);
v___x_1474_ = l_Lean_mkConst(v_a_1465_, v___x_1473_);
v___x_1475_ = l_Lean_Expr_isApp(v_snd_1471_);
if (v___x_1475_ == 0)
{
lean_object* v___x_1476_; 
lean_dec(v_snd_1471_);
v___x_1476_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__0));
v___y_1445_ = v___x_1474_;
v___y_1446_ = v___y_1462_;
v___y_1447_ = v___y_1461_;
v___y_1448_ = v___y_1463_;
v___y_1449_ = v___y_1460_;
v___y_1450_ = v___x_1476_;
goto v___jp_1444_;
}
else
{
lean_object* v___x_1477_; lean_object* v___x_1478_; 
v___x_1477_ = l_Lean_Expr_getAppNumArgs(v_snd_1471_);
v___x_1478_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1477_, v_snd_1471_);
lean_dec(v_snd_1471_);
lean_dec(v___x_1477_);
v___y_1445_ = v___x_1474_;
v___y_1446_ = v___y_1462_;
v___y_1447_ = v___y_1461_;
v___y_1448_ = v___y_1463_;
v___y_1449_ = v___y_1460_;
v___y_1450_ = v___x_1478_;
goto v___jp_1444_;
}
}
else
{
lean_object* v___x_1479_; lean_object* v___x_1480_; 
lean_dec(v_a_1469_);
lean_dec(v_a_1465_);
lean_dec_ref(v_fields_1436_);
lean_dec_ref(v_val_1434_);
lean_dec(v_mvarId_1432_);
v___x_1479_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__16, &l_Lean_Meta_reduceSparseCasesOn___closed__16_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__16);
v___x_1480_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1479_, v___y_1460_, v___y_1461_, v___y_1462_, v___y_1463_);
return v___x_1480_;
}
}
else
{
lean_object* v_a_1481_; lean_object* v___x_1483_; uint8_t v_isShared_1484_; uint8_t v_isSharedCheck_1488_; 
lean_dec(v_a_1465_);
lean_dec_ref(v_fields_1436_);
lean_dec_ref(v_val_1434_);
lean_dec(v_mvarId_1432_);
v_a_1481_ = lean_ctor_get(v___x_1468_, 0);
v_isSharedCheck_1488_ = !lean_is_exclusive(v___x_1468_);
if (v_isSharedCheck_1488_ == 0)
{
v___x_1483_ = v___x_1468_;
v_isShared_1484_ = v_isSharedCheck_1488_;
goto v_resetjp_1482_;
}
else
{
lean_inc(v_a_1481_);
lean_dec(v___x_1468_);
v___x_1483_ = lean_box(0);
v_isShared_1484_ = v_isSharedCheck_1488_;
goto v_resetjp_1482_;
}
v_resetjp_1482_:
{
lean_object* v___x_1486_; 
if (v_isShared_1484_ == 0)
{
v___x_1486_ = v___x_1483_;
goto v_reusejp_1485_;
}
else
{
lean_object* v_reuseFailAlloc_1487_; 
v_reuseFailAlloc_1487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1487_, 0, v_a_1481_);
v___x_1486_ = v_reuseFailAlloc_1487_;
goto v_reusejp_1485_;
}
v_reusejp_1485_:
{
return v___x_1486_;
}
}
}
}
else
{
lean_object* v_a_1489_; lean_object* v___x_1491_; uint8_t v_isShared_1492_; uint8_t v_isSharedCheck_1496_; 
lean_dec(v_a_1465_);
lean_dec_ref(v_fields_1436_);
lean_dec_ref(v_val_1434_);
lean_dec(v_mvarId_1432_);
v_a_1489_ = lean_ctor_get(v___x_1466_, 0);
v_isSharedCheck_1496_ = !lean_is_exclusive(v___x_1466_);
if (v_isSharedCheck_1496_ == 0)
{
v___x_1491_ = v___x_1466_;
v_isShared_1492_ = v_isSharedCheck_1496_;
goto v_resetjp_1490_;
}
else
{
lean_inc(v_a_1489_);
lean_dec(v___x_1466_);
v___x_1491_ = lean_box(0);
v_isShared_1492_ = v_isSharedCheck_1496_;
goto v_resetjp_1490_;
}
v_resetjp_1490_:
{
lean_object* v___x_1494_; 
if (v_isShared_1492_ == 0)
{
v___x_1494_ = v___x_1491_;
goto v_reusejp_1493_;
}
else
{
lean_object* v_reuseFailAlloc_1495_; 
v_reuseFailAlloc_1495_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1495_, 0, v_a_1489_);
v___x_1494_ = v_reuseFailAlloc_1495_;
goto v_reusejp_1493_;
}
v_reusejp_1493_:
{
return v___x_1494_;
}
}
}
}
else
{
lean_object* v_a_1497_; lean_object* v___x_1499_; uint8_t v_isShared_1500_; uint8_t v_isSharedCheck_1504_; 
lean_dec_ref(v_fields_1436_);
lean_dec_ref(v_val_1434_);
lean_dec(v_mvarId_1432_);
v_a_1497_ = lean_ctor_get(v___x_1464_, 0);
v_isSharedCheck_1504_ = !lean_is_exclusive(v___x_1464_);
if (v_isSharedCheck_1504_ == 0)
{
v___x_1499_ = v___x_1464_;
v_isShared_1500_ = v_isSharedCheck_1504_;
goto v_resetjp_1498_;
}
else
{
lean_inc(v_a_1497_);
lean_dec(v___x_1464_);
v___x_1499_ = lean_box(0);
v_isShared_1500_ = v_isSharedCheck_1504_;
goto v_resetjp_1498_;
}
v_resetjp_1498_:
{
lean_object* v___x_1502_; 
if (v_isShared_1500_ == 0)
{
v___x_1502_ = v___x_1499_;
goto v_reusejp_1501_;
}
else
{
lean_object* v_reuseFailAlloc_1503_; 
v_reuseFailAlloc_1503_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1503_, 0, v_a_1497_);
v___x_1502_ = v_reuseFailAlloc_1503_;
goto v_reusejp_1501_;
}
v_reusejp_1501_:
{
return v___x_1502_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4___lam__0___boxed(lean_object* v___y_1524_, lean_object* v_mvarId_1525_, lean_object* v___f_1526_, lean_object* v_val_1527_, lean_object* v___x_1528_, lean_object* v_fields_1529_, lean_object* v___x_1530_, lean_object* v_declName_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_){
_start:
{
uint8_t v___y_30620__boxed_1537_; uint8_t v___x_30624__boxed_1538_; lean_object* v_res_1539_; 
v___y_30620__boxed_1537_ = lean_unbox(v___y_1524_);
v___x_30624__boxed_1538_ = lean_unbox(v___x_1530_);
v_res_1539_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4___lam__0(v___y_30620__boxed_1537_, v_mvarId_1525_, v___f_1526_, v_val_1527_, v___x_1528_, v_fields_1529_, v___x_30624__boxed_1538_, v_declName_1531_, v___y_1532_, v___y_1533_, v___y_1534_, v___y_1535_);
lean_dec(v___y_1535_);
lean_dec_ref(v___y_1534_);
lean_dec(v___y_1533_);
lean_dec_ref(v___y_1532_);
lean_dec_ref(v___x_1528_);
return v_res_1539_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4(lean_object* v_declName_1540_, lean_object* v_val_1541_, uint8_t v___x_1542_, size_t v_sz_1543_, size_t v_i_1544_, lean_object* v_bs_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_){
_start:
{
uint8_t v___x_1551_; 
v___x_1551_ = lean_usize_dec_lt(v_i_1544_, v_sz_1543_);
if (v___x_1551_ == 0)
{
lean_object* v___x_1552_; 
lean_dec_ref(v_val_1541_);
lean_dec(v_declName_1540_);
v___x_1552_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1552_, 0, v_bs_1545_);
return v___x_1552_;
}
else
{
lean_object* v_v_1553_; lean_object* v_toInductionSubgoal_1554_; lean_object* v_ctorName_1555_; lean_object* v_mvarId_1556_; lean_object* v_fields_1557_; lean_object* v___f_1558_; lean_object* v___x_1559_; uint8_t v___x_1560_; lean_object* v___x_1561_; lean_object* v_bs_x27_1562_; uint8_t v___y_1564_; 
v_v_1553_ = lean_array_uget_borrowed(v_bs_1545_, v_i_1544_);
v_toInductionSubgoal_1554_ = lean_ctor_get(v_v_1553_, 0);
v_ctorName_1555_ = lean_ctor_get(v_v_1553_, 1);
lean_inc(v_ctorName_1555_);
v_mvarId_1556_ = lean_ctor_get(v_toInductionSubgoal_1554_, 0);
lean_inc(v_mvarId_1556_);
v_fields_1557_ = lean_ctor_get(v_toInductionSubgoal_1554_, 1);
lean_inc_ref(v_fields_1557_);
v___f_1558_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__0));
v___x_1559_ = l_Lean_instInhabitedExpr;
v___x_1560_ = 0;
v___x_1561_ = lean_unsigned_to_nat(0u);
v_bs_x27_1562_ = lean_array_uset(v_bs_1545_, v_i_1544_, v___x_1561_);
if (lean_obj_tag(v_ctorName_1555_) == 0)
{
v___y_1564_ = v___x_1542_;
goto v___jp_1563_;
}
else
{
lean_dec_ref_known(v_ctorName_1555_, 1);
v___y_1564_ = v___x_1560_;
goto v___jp_1563_;
}
v___jp_1563_:
{
lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___y_1567_; lean_object* v___x_1568_; 
v___x_1565_ = lean_box(v___y_1564_);
v___x_1566_ = lean_box(v___x_1560_);
lean_inc(v_declName_1540_);
lean_inc_ref(v_val_1541_);
lean_inc(v_mvarId_1556_);
v___y_1567_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4___lam__0___boxed), 13, 8);
lean_closure_set(v___y_1567_, 0, v___x_1565_);
lean_closure_set(v___y_1567_, 1, v_mvarId_1556_);
lean_closure_set(v___y_1567_, 2, v___f_1558_);
lean_closure_set(v___y_1567_, 3, v_val_1541_);
lean_closure_set(v___y_1567_, 4, v___x_1559_);
lean_closure_set(v___y_1567_, 5, v_fields_1557_);
lean_closure_set(v___y_1567_, 6, v___x_1566_);
lean_closure_set(v___y_1567_, 7, v_declName_1540_);
v___x_1568_ = l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___redArg(v_mvarId_1556_, v___y_1567_, v___y_1546_, v___y_1547_, v___y_1548_, v___y_1549_);
if (lean_obj_tag(v___x_1568_) == 0)
{
lean_object* v_a_1569_; size_t v___x_1570_; size_t v___x_1571_; lean_object* v___x_1572_; 
v_a_1569_ = lean_ctor_get(v___x_1568_, 0);
lean_inc(v_a_1569_);
lean_dec_ref_known(v___x_1568_, 1);
v___x_1570_ = ((size_t)1ULL);
v___x_1571_ = lean_usize_add(v_i_1544_, v___x_1570_);
v___x_1572_ = lean_array_uset(v_bs_x27_1562_, v_i_1544_, v_a_1569_);
v_i_1544_ = v___x_1571_;
v_bs_1545_ = v___x_1572_;
goto _start;
}
else
{
lean_object* v_a_1574_; lean_object* v___x_1576_; uint8_t v_isShared_1577_; uint8_t v_isSharedCheck_1581_; 
lean_dec_ref(v_bs_x27_1562_);
lean_dec_ref(v_val_1541_);
lean_dec(v_declName_1540_);
v_a_1574_ = lean_ctor_get(v___x_1568_, 0);
v_isSharedCheck_1581_ = !lean_is_exclusive(v___x_1568_);
if (v_isSharedCheck_1581_ == 0)
{
v___x_1576_ = v___x_1568_;
v_isShared_1577_ = v_isSharedCheck_1581_;
goto v_resetjp_1575_;
}
else
{
lean_inc(v_a_1574_);
lean_dec(v___x_1568_);
v___x_1576_ = lean_box(0);
v_isShared_1577_ = v_isSharedCheck_1581_;
goto v_resetjp_1575_;
}
v_resetjp_1575_:
{
lean_object* v___x_1579_; 
if (v_isShared_1577_ == 0)
{
v___x_1579_ = v___x_1576_;
goto v_reusejp_1578_;
}
else
{
lean_object* v_reuseFailAlloc_1580_; 
v_reuseFailAlloc_1580_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1580_, 0, v_a_1574_);
v___x_1579_ = v_reuseFailAlloc_1580_;
goto v_reusejp_1578_;
}
v_reusejp_1578_:
{
return v___x_1579_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4___boxed(lean_object* v_declName_1582_, lean_object* v_val_1583_, lean_object* v___x_1584_, lean_object* v_sz_1585_, lean_object* v_i_1586_, lean_object* v_bs_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_, lean_object* v___y_1592_){
_start:
{
uint8_t v___x_30819__boxed_1593_; size_t v_sz_boxed_1594_; size_t v_i_boxed_1595_; lean_object* v_res_1596_; 
v___x_30819__boxed_1593_ = lean_unbox(v___x_1584_);
v_sz_boxed_1594_ = lean_unbox_usize(v_sz_1585_);
lean_dec(v_sz_1585_);
v_i_boxed_1595_ = lean_unbox_usize(v_i_1586_);
lean_dec(v_i_1586_);
v_res_1596_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4(v_declName_1582_, v_val_1583_, v___x_30819__boxed_1593_, v_sz_boxed_1594_, v_i_boxed_1595_, v_bs_1587_, v___y_1588_, v___y_1589_, v___y_1590_, v___y_1591_);
lean_dec(v___y_1591_);
lean_dec_ref(v___y_1590_);
lean_dec(v___y_1589_);
lean_dec_ref(v___y_1588_);
return v_res_1596_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___lam__2(lean_object* v_val_1597_, lean_object* v___x_1598_, lean_object* v_xs_1599_, lean_object* v_mvarId_1600_, lean_object* v_declName_1601_, uint8_t v___x_1602_, lean_object* v_____r_1603_, lean_object* v___y_1604_, lean_object* v___y_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_){
_start:
{
lean_object* v___y_1610_; lean_object* v___y_1611_; lean_object* v___y_1612_; lean_object* v___y_1613_; lean_object* v___y_1614_; lean_object* v___y_1615_; lean_object* v_majorPos_1634_; lean_object* v_arity_1635_; lean_object* v_insterestingCtors_1636_; lean_object* v___y_1638_; lean_object* v___y_1639_; lean_object* v___y_1640_; lean_object* v___y_1641_; lean_object* v___x_1656_; uint8_t v___x_1657_; 
v_majorPos_1634_ = lean_ctor_get(v_val_1597_, 1);
v_arity_1635_ = lean_ctor_get(v_val_1597_, 2);
v_insterestingCtors_1636_ = lean_ctor_get(v_val_1597_, 3);
v___x_1656_ = lean_array_get_size(v_xs_1599_);
v___x_1657_ = lean_nat_dec_lt(v___x_1656_, v_arity_1635_);
if (v___x_1657_ == 0)
{
v___y_1638_ = v___y_1604_;
v___y_1639_ = v___y_1605_;
v___y_1640_ = v___y_1606_;
v___y_1641_ = v___y_1607_;
goto v___jp_1637_;
}
else
{
lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v_a_1660_; lean_object* v___x_1662_; uint8_t v_isShared_1663_; uint8_t v_isSharedCheck_1667_; 
lean_dec(v_declName_1601_);
lean_dec(v_mvarId_1600_);
lean_dec_ref(v_val_1597_);
v___x_1658_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1, &l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1_once, _init_l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1);
v___x_1659_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1658_, v___y_1604_, v___y_1605_, v___y_1606_, v___y_1607_);
v_a_1660_ = lean_ctor_get(v___x_1659_, 0);
v_isSharedCheck_1667_ = !lean_is_exclusive(v___x_1659_);
if (v_isSharedCheck_1667_ == 0)
{
v___x_1662_ = v___x_1659_;
v_isShared_1663_ = v_isSharedCheck_1667_;
goto v_resetjp_1661_;
}
else
{
lean_inc(v_a_1660_);
lean_dec(v___x_1659_);
v___x_1662_ = lean_box(0);
v_isShared_1663_ = v_isSharedCheck_1667_;
goto v_resetjp_1661_;
}
v_resetjp_1661_:
{
lean_object* v___x_1665_; 
if (v_isShared_1663_ == 0)
{
v___x_1665_ = v___x_1662_;
goto v_reusejp_1664_;
}
else
{
lean_object* v_reuseFailAlloc_1666_; 
v_reuseFailAlloc_1666_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1666_, 0, v_a_1660_);
v___x_1665_ = v_reuseFailAlloc_1666_;
goto v_reusejp_1664_;
}
v_reusejp_1664_:
{
return v___x_1665_;
}
}
}
v___jp_1609_:
{
lean_object* v___x_1616_; lean_object* v___x_1617_; lean_object* v___x_1618_; uint8_t v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; 
v___x_1616_ = lean_array_get_borrowed(v___x_1598_, v_xs_1599_, v___y_1611_);
lean_dec(v___y_1611_);
v___x_1617_ = l_Lean_Expr_fvarId_x21(v___x_1616_);
v___x_1618_ = ((lean_object*)(l_Lean_Meta_splitSparseCasesOn___lam__0___closed__0));
v___x_1619_ = 0;
v___x_1620_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1620_, 0, v___y_1610_);
v___x_1621_ = l_Lean_MVarId_cases(v_mvarId_1600_, v___x_1617_, v___x_1618_, v___x_1619_, v___x_1620_, v___x_1619_, v___y_1612_, v___y_1613_, v___y_1614_, v___y_1615_);
if (lean_obj_tag(v___x_1621_) == 0)
{
lean_object* v_a_1622_; size_t v_sz_1623_; size_t v___x_1624_; lean_object* v___x_1625_; 
v_a_1622_ = lean_ctor_get(v___x_1621_, 0);
lean_inc(v_a_1622_);
lean_dec_ref_known(v___x_1621_, 1);
v_sz_1623_ = lean_array_size(v_a_1622_);
v___x_1624_ = ((size_t)0ULL);
v___x_1625_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4(v_declName_1601_, v_val_1597_, v___x_1602_, v_sz_1623_, v___x_1624_, v_a_1622_, v___y_1612_, v___y_1613_, v___y_1614_, v___y_1615_);
return v___x_1625_;
}
else
{
lean_object* v_a_1626_; lean_object* v___x_1628_; uint8_t v_isShared_1629_; uint8_t v_isSharedCheck_1633_; 
lean_dec(v_declName_1601_);
lean_dec_ref(v_val_1597_);
v_a_1626_ = lean_ctor_get(v___x_1621_, 0);
v_isSharedCheck_1633_ = !lean_is_exclusive(v___x_1621_);
if (v_isSharedCheck_1633_ == 0)
{
v___x_1628_ = v___x_1621_;
v_isShared_1629_ = v_isSharedCheck_1633_;
goto v_resetjp_1627_;
}
else
{
lean_inc(v_a_1626_);
lean_dec(v___x_1621_);
v___x_1628_ = lean_box(0);
v_isShared_1629_ = v_isSharedCheck_1633_;
goto v_resetjp_1627_;
}
v_resetjp_1627_:
{
lean_object* v___x_1631_; 
if (v_isShared_1629_ == 0)
{
v___x_1631_ = v___x_1628_;
goto v_reusejp_1630_;
}
else
{
lean_object* v_reuseFailAlloc_1632_; 
v_reuseFailAlloc_1632_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1632_, 0, v_a_1626_);
v___x_1631_ = v_reuseFailAlloc_1632_;
goto v_reusejp_1630_;
}
v_reusejp_1630_:
{
return v___x_1631_;
}
}
}
}
v___jp_1637_:
{
lean_object* v___x_1642_; uint8_t v___x_1643_; 
v___x_1642_ = lean_array_get_borrowed(v___x_1598_, v_xs_1599_, v_majorPos_1634_);
v___x_1643_ = l_Lean_Expr_isFVar(v___x_1642_);
if (v___x_1643_ == 0)
{
lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v_a_1648_; lean_object* v___x_1650_; uint8_t v_isShared_1651_; uint8_t v_isSharedCheck_1655_; 
lean_dec(v_declName_1601_);
lean_dec(v_mvarId_1600_);
lean_dec_ref(v_val_1597_);
v___x_1644_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2, &l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2_once, _init_l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2);
lean_inc(v___x_1642_);
v___x_1645_ = l_Lean_indentExpr(v___x_1642_);
v___x_1646_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1646_, 0, v___x_1644_);
lean_ctor_set(v___x_1646_, 1, v___x_1645_);
v___x_1647_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1646_, v___y_1638_, v___y_1639_, v___y_1640_, v___y_1641_);
v_a_1648_ = lean_ctor_get(v___x_1647_, 0);
v_isSharedCheck_1655_ = !lean_is_exclusive(v___x_1647_);
if (v_isSharedCheck_1655_ == 0)
{
v___x_1650_ = v___x_1647_;
v_isShared_1651_ = v_isSharedCheck_1655_;
goto v_resetjp_1649_;
}
else
{
lean_inc(v_a_1648_);
lean_dec(v___x_1647_);
v___x_1650_ = lean_box(0);
v_isShared_1651_ = v_isSharedCheck_1655_;
goto v_resetjp_1649_;
}
v_resetjp_1649_:
{
lean_object* v___x_1653_; 
if (v_isShared_1651_ == 0)
{
v___x_1653_ = v___x_1650_;
goto v_reusejp_1652_;
}
else
{
lean_object* v_reuseFailAlloc_1654_; 
v_reuseFailAlloc_1654_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1654_, 0, v_a_1648_);
v___x_1653_ = v_reuseFailAlloc_1654_;
goto v_reusejp_1652_;
}
v_reusejp_1652_:
{
return v___x_1653_;
}
}
}
else
{
lean_inc(v_majorPos_1634_);
lean_inc_ref(v_insterestingCtors_1636_);
v___y_1610_ = v_insterestingCtors_1636_;
v___y_1611_ = v_majorPos_1634_;
v___y_1612_ = v___y_1638_;
v___y_1613_ = v___y_1639_;
v___y_1614_ = v___y_1640_;
v___y_1615_ = v___y_1641_;
goto v___jp_1609_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___lam__2___boxed(lean_object* v_val_1668_, lean_object* v___x_1669_, lean_object* v_xs_1670_, lean_object* v_mvarId_1671_, lean_object* v_declName_1672_, lean_object* v___x_1673_, lean_object* v_____r_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_){
_start:
{
uint8_t v___x_30903__boxed_1680_; lean_object* v_res_1681_; 
v___x_30903__boxed_1680_ = lean_unbox(v___x_1673_);
v_res_1681_ = l_Lean_Meta_splitSparseCasesOn___lam__2(v_val_1668_, v___x_1669_, v_xs_1670_, v_mvarId_1671_, v_declName_1672_, v___x_30903__boxed_1680_, v_____r_1674_, v___y_1675_, v___y_1676_, v___y_1677_, v___y_1678_);
lean_dec(v___y_1678_);
lean_dec_ref(v___y_1677_);
lean_dec(v___y_1676_);
lean_dec_ref(v___y_1675_);
lean_dec_ref(v_xs_1670_);
lean_dec_ref(v___x_1669_);
return v_res_1681_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___lam__3(lean_object* v_val_1682_, lean_object* v___x_1683_, lean_object* v_xs_1684_, lean_object* v_mvarId_1685_, uint8_t v___x_1686_, lean_object* v_declName_1687_, uint8_t v_hasTrace_1688_, lean_object* v_____r_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_){
_start:
{
lean_object* v___y_1696_; lean_object* v___y_1697_; lean_object* v___y_1698_; lean_object* v___y_1699_; lean_object* v___y_1700_; lean_object* v___y_1701_; lean_object* v_majorPos_1719_; lean_object* v_arity_1720_; lean_object* v_insterestingCtors_1721_; lean_object* v___y_1723_; lean_object* v___y_1724_; lean_object* v___y_1725_; lean_object* v___y_1726_; lean_object* v___x_1741_; uint8_t v___x_1742_; 
v_majorPos_1719_ = lean_ctor_get(v_val_1682_, 1);
v_arity_1720_ = lean_ctor_get(v_val_1682_, 2);
v_insterestingCtors_1721_ = lean_ctor_get(v_val_1682_, 3);
v___x_1741_ = lean_array_get_size(v_xs_1684_);
v___x_1742_ = lean_nat_dec_lt(v___x_1741_, v_arity_1720_);
if (v___x_1742_ == 0)
{
v___y_1723_ = v___y_1690_;
v___y_1724_ = v___y_1691_;
v___y_1725_ = v___y_1692_;
v___y_1726_ = v___y_1693_;
goto v___jp_1722_;
}
else
{
lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v_a_1745_; lean_object* v___x_1747_; uint8_t v_isShared_1748_; uint8_t v_isSharedCheck_1752_; 
lean_dec(v_declName_1687_);
lean_dec(v_mvarId_1685_);
lean_dec_ref(v_val_1682_);
v___x_1743_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1, &l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1_once, _init_l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1);
v___x_1744_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1743_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_);
v_a_1745_ = lean_ctor_get(v___x_1744_, 0);
v_isSharedCheck_1752_ = !lean_is_exclusive(v___x_1744_);
if (v_isSharedCheck_1752_ == 0)
{
v___x_1747_ = v___x_1744_;
v_isShared_1748_ = v_isSharedCheck_1752_;
goto v_resetjp_1746_;
}
else
{
lean_inc(v_a_1745_);
lean_dec(v___x_1744_);
v___x_1747_ = lean_box(0);
v_isShared_1748_ = v_isSharedCheck_1752_;
goto v_resetjp_1746_;
}
v_resetjp_1746_:
{
lean_object* v___x_1750_; 
if (v_isShared_1748_ == 0)
{
v___x_1750_ = v___x_1747_;
goto v_reusejp_1749_;
}
else
{
lean_object* v_reuseFailAlloc_1751_; 
v_reuseFailAlloc_1751_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1751_, 0, v_a_1745_);
v___x_1750_ = v_reuseFailAlloc_1751_;
goto v_reusejp_1749_;
}
v_reusejp_1749_:
{
return v___x_1750_;
}
}
}
v___jp_1695_:
{
lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; 
v___x_1702_ = lean_array_get_borrowed(v___x_1683_, v_xs_1684_, v___y_1697_);
lean_dec(v___y_1697_);
v___x_1703_ = l_Lean_Expr_fvarId_x21(v___x_1702_);
v___x_1704_ = ((lean_object*)(l_Lean_Meta_splitSparseCasesOn___lam__0___closed__0));
v___x_1705_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1705_, 0, v___y_1696_);
v___x_1706_ = l_Lean_MVarId_cases(v_mvarId_1685_, v___x_1703_, v___x_1704_, v___x_1686_, v___x_1705_, v___x_1686_, v___y_1698_, v___y_1699_, v___y_1700_, v___y_1701_);
if (lean_obj_tag(v___x_1706_) == 0)
{
lean_object* v_a_1707_; size_t v_sz_1708_; size_t v___x_1709_; lean_object* v___x_1710_; 
v_a_1707_ = lean_ctor_get(v___x_1706_, 0);
lean_inc(v_a_1707_);
lean_dec_ref_known(v___x_1706_, 1);
v_sz_1708_ = lean_array_size(v_a_1707_);
v___x_1709_ = ((size_t)0ULL);
v___x_1710_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5(v_declName_1687_, v_val_1682_, v___x_1686_, v_hasTrace_1688_, v_sz_1708_, v___x_1709_, v_a_1707_, v___y_1698_, v___y_1699_, v___y_1700_, v___y_1701_);
return v___x_1710_;
}
else
{
lean_object* v_a_1711_; lean_object* v___x_1713_; uint8_t v_isShared_1714_; uint8_t v_isSharedCheck_1718_; 
lean_dec(v_declName_1687_);
lean_dec_ref(v_val_1682_);
v_a_1711_ = lean_ctor_get(v___x_1706_, 0);
v_isSharedCheck_1718_ = !lean_is_exclusive(v___x_1706_);
if (v_isSharedCheck_1718_ == 0)
{
v___x_1713_ = v___x_1706_;
v_isShared_1714_ = v_isSharedCheck_1718_;
goto v_resetjp_1712_;
}
else
{
lean_inc(v_a_1711_);
lean_dec(v___x_1706_);
v___x_1713_ = lean_box(0);
v_isShared_1714_ = v_isSharedCheck_1718_;
goto v_resetjp_1712_;
}
v_resetjp_1712_:
{
lean_object* v___x_1716_; 
if (v_isShared_1714_ == 0)
{
v___x_1716_ = v___x_1713_;
goto v_reusejp_1715_;
}
else
{
lean_object* v_reuseFailAlloc_1717_; 
v_reuseFailAlloc_1717_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1717_, 0, v_a_1711_);
v___x_1716_ = v_reuseFailAlloc_1717_;
goto v_reusejp_1715_;
}
v_reusejp_1715_:
{
return v___x_1716_;
}
}
}
}
v___jp_1722_:
{
lean_object* v___x_1727_; uint8_t v___x_1728_; 
v___x_1727_ = lean_array_get_borrowed(v___x_1683_, v_xs_1684_, v_majorPos_1719_);
v___x_1728_ = l_Lean_Expr_isFVar(v___x_1727_);
if (v___x_1728_ == 0)
{
lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; lean_object* v_a_1733_; lean_object* v___x_1735_; uint8_t v_isShared_1736_; uint8_t v_isSharedCheck_1740_; 
lean_dec(v_declName_1687_);
lean_dec(v_mvarId_1685_);
lean_dec_ref(v_val_1682_);
v___x_1729_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2, &l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2_once, _init_l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2);
lean_inc(v___x_1727_);
v___x_1730_ = l_Lean_indentExpr(v___x_1727_);
v___x_1731_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1731_, 0, v___x_1729_);
lean_ctor_set(v___x_1731_, 1, v___x_1730_);
v___x_1732_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1731_, v___y_1723_, v___y_1724_, v___y_1725_, v___y_1726_);
v_a_1733_ = lean_ctor_get(v___x_1732_, 0);
v_isSharedCheck_1740_ = !lean_is_exclusive(v___x_1732_);
if (v_isSharedCheck_1740_ == 0)
{
v___x_1735_ = v___x_1732_;
v_isShared_1736_ = v_isSharedCheck_1740_;
goto v_resetjp_1734_;
}
else
{
lean_inc(v_a_1733_);
lean_dec(v___x_1732_);
v___x_1735_ = lean_box(0);
v_isShared_1736_ = v_isSharedCheck_1740_;
goto v_resetjp_1734_;
}
v_resetjp_1734_:
{
lean_object* v___x_1738_; 
if (v_isShared_1736_ == 0)
{
v___x_1738_ = v___x_1735_;
goto v_reusejp_1737_;
}
else
{
lean_object* v_reuseFailAlloc_1739_; 
v_reuseFailAlloc_1739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1739_, 0, v_a_1733_);
v___x_1738_ = v_reuseFailAlloc_1739_;
goto v_reusejp_1737_;
}
v_reusejp_1737_:
{
return v___x_1738_;
}
}
}
else
{
lean_inc(v_majorPos_1719_);
lean_inc_ref(v_insterestingCtors_1721_);
v___y_1696_ = v_insterestingCtors_1721_;
v___y_1697_ = v_majorPos_1719_;
v___y_1698_ = v___y_1723_;
v___y_1699_ = v___y_1724_;
v___y_1700_ = v___y_1725_;
v___y_1701_ = v___y_1726_;
goto v___jp_1695_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___lam__3___boxed(lean_object* v_val_1753_, lean_object* v___x_1754_, lean_object* v_xs_1755_, lean_object* v_mvarId_1756_, lean_object* v___x_1757_, lean_object* v_declName_1758_, lean_object* v_hasTrace_1759_, lean_object* v_____r_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_, lean_object* v___y_1764_, lean_object* v___y_1765_){
_start:
{
uint8_t v___x_31055__boxed_1766_; uint8_t v_hasTrace_boxed_1767_; lean_object* v_res_1768_; 
v___x_31055__boxed_1766_ = lean_unbox(v___x_1757_);
v_hasTrace_boxed_1767_ = lean_unbox(v_hasTrace_1759_);
v_res_1768_ = l_Lean_Meta_splitSparseCasesOn___lam__3(v_val_1753_, v___x_1754_, v_xs_1755_, v_mvarId_1756_, v___x_31055__boxed_1766_, v_declName_1758_, v_hasTrace_boxed_1767_, v_____r_1760_, v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_);
lean_dec(v___y_1764_);
lean_dec_ref(v___y_1763_);
lean_dec(v___y_1762_);
lean_dec_ref(v___y_1761_);
lean_dec_ref(v_xs_1755_);
lean_dec_ref(v___x_1754_);
return v_res_1768_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3___lam__0(uint8_t v___y_1769_, lean_object* v_mvarId_1770_, lean_object* v___f_1771_, lean_object* v_val_1772_, lean_object* v___x_1773_, lean_object* v_fields_1774_, uint8_t v___x_1775_, lean_object* v_declName_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_){
_start:
{
lean_object* v___y_1783_; lean_object* v___y_1784_; lean_object* v___y_1785_; lean_object* v___y_1786_; lean_object* v___y_1787_; lean_object* v___y_1788_; lean_object* v___y_1798_; lean_object* v___y_1799_; lean_object* v___y_1800_; lean_object* v___y_1801_; 
if (v___y_1769_ == 0)
{
lean_object* v___x_1843_; 
lean_dec(v_declName_1776_);
lean_dec_ref(v_fields_1774_);
lean_dec_ref(v_val_1772_);
v___x_1843_ = l_Lean_MVarId_modifyTargetEqLHS(v_mvarId_1770_, v___f_1771_, v___y_1777_, v___y_1778_, v___y_1779_, v___y_1780_);
return v___x_1843_;
}
else
{
lean_object* v___x_1844_; lean_object* v___x_1845_; uint8_t v___x_1846_; 
lean_dec_ref(v___f_1771_);
v___x_1844_ = lean_array_get_size(v_fields_1774_);
v___x_1845_ = lean_unsigned_to_nat(1u);
v___x_1846_ = lean_nat_dec_eq(v___x_1844_, v___x_1845_);
if (v___x_1846_ == 0)
{
lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; 
v___x_1847_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1);
lean_inc_ref(v_fields_1774_);
v___x_1848_ = lean_array_to_list(v_fields_1774_);
v___x_1849_ = lean_box(0);
v___x_1850_ = l_List_mapTR_loop___at___00Lean_Meta_splitSparseCasesOn_spec__1(v___x_1848_, v___x_1849_);
v___x_1851_ = l_Lean_MessageData_ofList(v___x_1850_);
v___x_1852_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1852_, 0, v___x_1847_);
lean_ctor_set(v___x_1852_, 1, v___x_1851_);
v___x_1853_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1852_, v___y_1777_, v___y_1778_, v___y_1779_, v___y_1780_);
if (lean_obj_tag(v___x_1853_) == 0)
{
lean_dec_ref_known(v___x_1853_, 1);
v___y_1798_ = v___y_1777_;
v___y_1799_ = v___y_1778_;
v___y_1800_ = v___y_1779_;
v___y_1801_ = v___y_1780_;
goto v___jp_1797_;
}
else
{
lean_object* v_a_1854_; lean_object* v___x_1856_; uint8_t v_isShared_1857_; uint8_t v_isSharedCheck_1861_; 
lean_dec(v_declName_1776_);
lean_dec_ref(v_fields_1774_);
lean_dec_ref(v_val_1772_);
lean_dec(v_mvarId_1770_);
v_a_1854_ = lean_ctor_get(v___x_1853_, 0);
v_isSharedCheck_1861_ = !lean_is_exclusive(v___x_1853_);
if (v_isSharedCheck_1861_ == 0)
{
v___x_1856_ = v___x_1853_;
v_isShared_1857_ = v_isSharedCheck_1861_;
goto v_resetjp_1855_;
}
else
{
lean_inc(v_a_1854_);
lean_dec(v___x_1853_);
v___x_1856_ = lean_box(0);
v_isShared_1857_ = v_isSharedCheck_1861_;
goto v_resetjp_1855_;
}
v_resetjp_1855_:
{
lean_object* v___x_1859_; 
if (v_isShared_1857_ == 0)
{
v___x_1859_ = v___x_1856_;
goto v_reusejp_1858_;
}
else
{
lean_object* v_reuseFailAlloc_1860_; 
v_reuseFailAlloc_1860_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1860_, 0, v_a_1854_);
v___x_1859_ = v_reuseFailAlloc_1860_;
goto v_reusejp_1858_;
}
v_reusejp_1858_:
{
return v___x_1859_;
}
}
}
}
else
{
v___y_1798_ = v___y_1777_;
v___y_1799_ = v___y_1778_;
v___y_1800_ = v___y_1779_;
v___y_1801_ = v___y_1780_;
goto v___jp_1797_;
}
}
v___jp_1782_:
{
lean_object* v_arity_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; 
v_arity_1789_ = lean_ctor_get(v_val_1772_, 2);
lean_inc(v_arity_1789_);
lean_dec_ref(v_val_1772_);
v___x_1790_ = lean_unsigned_to_nat(0u);
v___x_1791_ = l_Array_toSubarray___redArg(v___y_1788_, v___x_1790_, v_arity_1789_);
v___x_1792_ = l_Subarray_copy___redArg(v___x_1791_);
v___x_1793_ = l_Lean_mkAppN(v___y_1783_, v___x_1792_);
lean_dec_ref(v___x_1792_);
v___x_1794_ = lean_array_get(v___x_1773_, v_fields_1774_, v___x_1790_);
lean_dec_ref(v_fields_1774_);
v___x_1795_ = l_Lean_Expr_app___override(v___x_1793_, v___x_1794_);
v___x_1796_ = l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq(v_mvarId_1770_, v___x_1795_, v___x_1775_, v___y_1786_, v___y_1787_, v___y_1785_, v___y_1784_);
return v___x_1796_;
}
v___jp_1797_:
{
lean_object* v___x_1802_; 
v___x_1802_ = l_Lean_Meta_getSparseCasesOnEq(v_declName_1776_, v___y_1798_, v___y_1799_, v___y_1800_, v___y_1801_);
if (lean_obj_tag(v___x_1802_) == 0)
{
lean_object* v_a_1803_; lean_object* v___x_1804_; 
v_a_1803_ = lean_ctor_get(v___x_1802_, 0);
lean_inc(v_a_1803_);
lean_dec_ref_known(v___x_1802_, 1);
lean_inc(v_mvarId_1770_);
v___x_1804_ = l_Lean_MVarId_getType(v_mvarId_1770_, v___y_1798_, v___y_1799_, v___y_1800_, v___y_1801_);
if (lean_obj_tag(v___x_1804_) == 0)
{
lean_object* v_a_1805_; lean_object* v___x_1806_; 
v_a_1805_ = lean_ctor_get(v___x_1804_, 0);
lean_inc(v_a_1805_);
lean_dec_ref_known(v___x_1804_, 1);
v___x_1806_ = l_Lean_Meta_matchEqHEqLHS_x3f(v_a_1805_, v___y_1798_, v___y_1799_, v___y_1800_, v___y_1801_);
if (lean_obj_tag(v___x_1806_) == 0)
{
lean_object* v_a_1807_; 
v_a_1807_ = lean_ctor_get(v___x_1806_, 0);
lean_inc(v_a_1807_);
lean_dec_ref_known(v___x_1806_, 1);
if (lean_obj_tag(v_a_1807_) == 1)
{
lean_object* v_val_1808_; lean_object* v_snd_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; uint8_t v___x_1813_; 
v_val_1808_ = lean_ctor_get(v_a_1807_, 0);
lean_inc(v_val_1808_);
lean_dec_ref_known(v_a_1807_, 1);
v_snd_1809_ = lean_ctor_get(v_val_1808_, 1);
lean_inc(v_snd_1809_);
lean_dec(v_val_1808_);
v___x_1810_ = l_Lean_Expr_getAppFn(v_snd_1809_);
v___x_1811_ = l_Lean_Expr_constLevels_x21(v___x_1810_);
lean_dec_ref(v___x_1810_);
v___x_1812_ = l_Lean_mkConst(v_a_1803_, v___x_1811_);
v___x_1813_ = l_Lean_Expr_isApp(v_snd_1809_);
if (v___x_1813_ == 0)
{
lean_object* v___x_1814_; 
lean_dec(v_snd_1809_);
v___x_1814_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__0));
v___y_1783_ = v___x_1812_;
v___y_1784_ = v___y_1801_;
v___y_1785_ = v___y_1800_;
v___y_1786_ = v___y_1798_;
v___y_1787_ = v___y_1799_;
v___y_1788_ = v___x_1814_;
goto v___jp_1782_;
}
else
{
lean_object* v___x_1815_; lean_object* v___x_1816_; 
v___x_1815_ = l_Lean_Expr_getAppNumArgs(v_snd_1809_);
v___x_1816_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1815_, v_snd_1809_);
lean_dec(v_snd_1809_);
lean_dec(v___x_1815_);
v___y_1783_ = v___x_1812_;
v___y_1784_ = v___y_1801_;
v___y_1785_ = v___y_1800_;
v___y_1786_ = v___y_1798_;
v___y_1787_ = v___y_1799_;
v___y_1788_ = v___x_1816_;
goto v___jp_1782_;
}
}
else
{
lean_object* v___x_1817_; lean_object* v___x_1818_; 
lean_dec(v_a_1807_);
lean_dec(v_a_1803_);
lean_dec_ref(v_fields_1774_);
lean_dec_ref(v_val_1772_);
lean_dec(v_mvarId_1770_);
v___x_1817_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__16, &l_Lean_Meta_reduceSparseCasesOn___closed__16_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__16);
v___x_1818_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1817_, v___y_1798_, v___y_1799_, v___y_1800_, v___y_1801_);
return v___x_1818_;
}
}
else
{
lean_object* v_a_1819_; lean_object* v___x_1821_; uint8_t v_isShared_1822_; uint8_t v_isSharedCheck_1826_; 
lean_dec(v_a_1803_);
lean_dec_ref(v_fields_1774_);
lean_dec_ref(v_val_1772_);
lean_dec(v_mvarId_1770_);
v_a_1819_ = lean_ctor_get(v___x_1806_, 0);
v_isSharedCheck_1826_ = !lean_is_exclusive(v___x_1806_);
if (v_isSharedCheck_1826_ == 0)
{
v___x_1821_ = v___x_1806_;
v_isShared_1822_ = v_isSharedCheck_1826_;
goto v_resetjp_1820_;
}
else
{
lean_inc(v_a_1819_);
lean_dec(v___x_1806_);
v___x_1821_ = lean_box(0);
v_isShared_1822_ = v_isSharedCheck_1826_;
goto v_resetjp_1820_;
}
v_resetjp_1820_:
{
lean_object* v___x_1824_; 
if (v_isShared_1822_ == 0)
{
v___x_1824_ = v___x_1821_;
goto v_reusejp_1823_;
}
else
{
lean_object* v_reuseFailAlloc_1825_; 
v_reuseFailAlloc_1825_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1825_, 0, v_a_1819_);
v___x_1824_ = v_reuseFailAlloc_1825_;
goto v_reusejp_1823_;
}
v_reusejp_1823_:
{
return v___x_1824_;
}
}
}
}
else
{
lean_object* v_a_1827_; lean_object* v___x_1829_; uint8_t v_isShared_1830_; uint8_t v_isSharedCheck_1834_; 
lean_dec(v_a_1803_);
lean_dec_ref(v_fields_1774_);
lean_dec_ref(v_val_1772_);
lean_dec(v_mvarId_1770_);
v_a_1827_ = lean_ctor_get(v___x_1804_, 0);
v_isSharedCheck_1834_ = !lean_is_exclusive(v___x_1804_);
if (v_isSharedCheck_1834_ == 0)
{
v___x_1829_ = v___x_1804_;
v_isShared_1830_ = v_isSharedCheck_1834_;
goto v_resetjp_1828_;
}
else
{
lean_inc(v_a_1827_);
lean_dec(v___x_1804_);
v___x_1829_ = lean_box(0);
v_isShared_1830_ = v_isSharedCheck_1834_;
goto v_resetjp_1828_;
}
v_resetjp_1828_:
{
lean_object* v___x_1832_; 
if (v_isShared_1830_ == 0)
{
v___x_1832_ = v___x_1829_;
goto v_reusejp_1831_;
}
else
{
lean_object* v_reuseFailAlloc_1833_; 
v_reuseFailAlloc_1833_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1833_, 0, v_a_1827_);
v___x_1832_ = v_reuseFailAlloc_1833_;
goto v_reusejp_1831_;
}
v_reusejp_1831_:
{
return v___x_1832_;
}
}
}
}
else
{
lean_object* v_a_1835_; lean_object* v___x_1837_; uint8_t v_isShared_1838_; uint8_t v_isSharedCheck_1842_; 
lean_dec_ref(v_fields_1774_);
lean_dec_ref(v_val_1772_);
lean_dec(v_mvarId_1770_);
v_a_1835_ = lean_ctor_get(v___x_1802_, 0);
v_isSharedCheck_1842_ = !lean_is_exclusive(v___x_1802_);
if (v_isSharedCheck_1842_ == 0)
{
v___x_1837_ = v___x_1802_;
v_isShared_1838_ = v_isSharedCheck_1842_;
goto v_resetjp_1836_;
}
else
{
lean_inc(v_a_1835_);
lean_dec(v___x_1802_);
v___x_1837_ = lean_box(0);
v_isShared_1838_ = v_isSharedCheck_1842_;
goto v_resetjp_1836_;
}
v_resetjp_1836_:
{
lean_object* v___x_1840_; 
if (v_isShared_1838_ == 0)
{
v___x_1840_ = v___x_1837_;
goto v_reusejp_1839_;
}
else
{
lean_object* v_reuseFailAlloc_1841_; 
v_reuseFailAlloc_1841_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1841_, 0, v_a_1835_);
v___x_1840_ = v_reuseFailAlloc_1841_;
goto v_reusejp_1839_;
}
v_reusejp_1839_:
{
return v___x_1840_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3___lam__0___boxed(lean_object* v___y_1862_, lean_object* v_mvarId_1863_, lean_object* v___f_1864_, lean_object* v_val_1865_, lean_object* v___x_1866_, lean_object* v_fields_1867_, lean_object* v___x_1868_, lean_object* v_declName_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_, lean_object* v___y_1874_){
_start:
{
uint8_t v___y_31204__boxed_1875_; uint8_t v___x_31208__boxed_1876_; lean_object* v_res_1877_; 
v___y_31204__boxed_1875_ = lean_unbox(v___y_1862_);
v___x_31208__boxed_1876_ = lean_unbox(v___x_1868_);
v_res_1877_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3___lam__0(v___y_31204__boxed_1875_, v_mvarId_1863_, v___f_1864_, v_val_1865_, v___x_1866_, v_fields_1867_, v___x_31208__boxed_1876_, v_declName_1869_, v___y_1870_, v___y_1871_, v___y_1872_, v___y_1873_);
lean_dec(v___y_1873_);
lean_dec_ref(v___y_1872_);
lean_dec(v___y_1871_);
lean_dec_ref(v___y_1870_);
lean_dec_ref(v___x_1866_);
return v_res_1877_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3(lean_object* v_declName_1878_, lean_object* v_val_1879_, uint8_t v___x_1880_, size_t v_sz_1881_, size_t v_i_1882_, lean_object* v_bs_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_){
_start:
{
uint8_t v___x_1889_; 
v___x_1889_ = lean_usize_dec_lt(v_i_1882_, v_sz_1881_);
if (v___x_1889_ == 0)
{
lean_object* v___x_1890_; 
lean_dec_ref(v_val_1879_);
lean_dec(v_declName_1878_);
v___x_1890_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1890_, 0, v_bs_1883_);
return v___x_1890_;
}
else
{
lean_object* v_v_1891_; lean_object* v_toInductionSubgoal_1892_; lean_object* v_ctorName_1893_; lean_object* v_mvarId_1894_; lean_object* v_fields_1895_; lean_object* v___f_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v_bs_x27_1899_; uint8_t v___y_1901_; 
v_v_1891_ = lean_array_uget_borrowed(v_bs_1883_, v_i_1882_);
v_toInductionSubgoal_1892_ = lean_ctor_get(v_v_1891_, 0);
v_ctorName_1893_ = lean_ctor_get(v_v_1891_, 1);
lean_inc(v_ctorName_1893_);
v_mvarId_1894_ = lean_ctor_get(v_toInductionSubgoal_1892_, 0);
lean_inc(v_mvarId_1894_);
v_fields_1895_ = lean_ctor_get(v_toInductionSubgoal_1892_, 1);
lean_inc_ref(v_fields_1895_);
v___f_1896_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__0));
v___x_1897_ = l_Lean_instInhabitedExpr;
v___x_1898_ = lean_unsigned_to_nat(0u);
v_bs_x27_1899_ = lean_array_uset(v_bs_1883_, v_i_1882_, v___x_1898_);
if (lean_obj_tag(v_ctorName_1893_) == 0)
{
v___y_1901_ = v___x_1889_;
goto v___jp_1900_;
}
else
{
lean_dec_ref_known(v_ctorName_1893_, 1);
v___y_1901_ = v___x_1880_;
goto v___jp_1900_;
}
v___jp_1900_:
{
lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___y_1904_; lean_object* v___x_1905_; 
v___x_1902_ = lean_box(v___y_1901_);
v___x_1903_ = lean_box(v___x_1880_);
lean_inc(v_declName_1878_);
lean_inc_ref(v_val_1879_);
lean_inc(v_mvarId_1894_);
v___y_1904_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3___lam__0___boxed), 13, 8);
lean_closure_set(v___y_1904_, 0, v___x_1902_);
lean_closure_set(v___y_1904_, 1, v_mvarId_1894_);
lean_closure_set(v___y_1904_, 2, v___f_1896_);
lean_closure_set(v___y_1904_, 3, v_val_1879_);
lean_closure_set(v___y_1904_, 4, v___x_1897_);
lean_closure_set(v___y_1904_, 5, v_fields_1895_);
lean_closure_set(v___y_1904_, 6, v___x_1903_);
lean_closure_set(v___y_1904_, 7, v_declName_1878_);
v___x_1905_ = l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___redArg(v_mvarId_1894_, v___y_1904_, v___y_1884_, v___y_1885_, v___y_1886_, v___y_1887_);
if (lean_obj_tag(v___x_1905_) == 0)
{
lean_object* v_a_1906_; size_t v___x_1907_; size_t v___x_1908_; lean_object* v___x_1909_; 
v_a_1906_ = lean_ctor_get(v___x_1905_, 0);
lean_inc(v_a_1906_);
lean_dec_ref_known(v___x_1905_, 1);
v___x_1907_ = ((size_t)1ULL);
v___x_1908_ = lean_usize_add(v_i_1882_, v___x_1907_);
v___x_1909_ = lean_array_uset(v_bs_x27_1899_, v_i_1882_, v_a_1906_);
v_i_1882_ = v___x_1908_;
v_bs_1883_ = v___x_1909_;
goto _start;
}
else
{
lean_object* v_a_1911_; lean_object* v___x_1913_; uint8_t v_isShared_1914_; uint8_t v_isSharedCheck_1918_; 
lean_dec_ref(v_bs_x27_1899_);
lean_dec_ref(v_val_1879_);
lean_dec(v_declName_1878_);
v_a_1911_ = lean_ctor_get(v___x_1905_, 0);
v_isSharedCheck_1918_ = !lean_is_exclusive(v___x_1905_);
if (v_isSharedCheck_1918_ == 0)
{
v___x_1913_ = v___x_1905_;
v_isShared_1914_ = v_isSharedCheck_1918_;
goto v_resetjp_1912_;
}
else
{
lean_inc(v_a_1911_);
lean_dec(v___x_1905_);
v___x_1913_ = lean_box(0);
v_isShared_1914_ = v_isSharedCheck_1918_;
goto v_resetjp_1912_;
}
v_resetjp_1912_:
{
lean_object* v___x_1916_; 
if (v_isShared_1914_ == 0)
{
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
return v___x_1916_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3___boxed(lean_object* v_declName_1919_, lean_object* v_val_1920_, lean_object* v___x_1921_, lean_object* v_sz_1922_, lean_object* v_i_1923_, lean_object* v_bs_1924_, lean_object* v___y_1925_, lean_object* v___y_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_){
_start:
{
uint8_t v___x_31403__boxed_1930_; size_t v_sz_boxed_1931_; size_t v_i_boxed_1932_; lean_object* v_res_1933_; 
v___x_31403__boxed_1930_ = lean_unbox(v___x_1921_);
v_sz_boxed_1931_ = lean_unbox_usize(v_sz_1922_);
lean_dec(v_sz_1922_);
v_i_boxed_1932_ = lean_unbox_usize(v_i_1923_);
lean_dec(v_i_1923_);
v_res_1933_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3(v_declName_1919_, v_val_1920_, v___x_31403__boxed_1930_, v_sz_boxed_1931_, v_i_boxed_1932_, v_bs_1924_, v___y_1925_, v___y_1926_, v___y_1927_, v___y_1928_);
lean_dec(v___y_1928_);
lean_dec_ref(v___y_1927_);
lean_dec(v___y_1926_);
lean_dec_ref(v___y_1925_);
return v_res_1933_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0(lean_object* v_cls_1936_, lean_object* v_msg_1937_, lean_object* v___y_1938_, lean_object* v___y_1939_, lean_object* v___y_1940_, lean_object* v___y_1941_){
_start:
{
lean_object* v_ref_1943_; lean_object* v___x_1944_; lean_object* v_a_1945_; lean_object* v___x_1947_; uint8_t v_isShared_1948_; uint8_t v_isSharedCheck_1990_; 
v_ref_1943_ = lean_ctor_get(v___y_1940_, 2);
v___x_1944_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3_spec__5(v_msg_1937_, v___y_1938_, v___y_1939_, v___y_1940_, v___y_1941_);
v_a_1945_ = lean_ctor_get(v___x_1944_, 0);
v_isSharedCheck_1990_ = !lean_is_exclusive(v___x_1944_);
if (v_isSharedCheck_1990_ == 0)
{
v___x_1947_ = v___x_1944_;
v_isShared_1948_ = v_isSharedCheck_1990_;
goto v_resetjp_1946_;
}
else
{
lean_inc(v_a_1945_);
lean_dec(v___x_1944_);
v___x_1947_ = lean_box(0);
v_isShared_1948_ = v_isSharedCheck_1990_;
goto v_resetjp_1946_;
}
v_resetjp_1946_:
{
lean_object* v___x_1949_; lean_object* v_traceState_1950_; lean_object* v_env_1951_; lean_object* v_nextMacroScope_1952_; lean_object* v_ngen_1953_; lean_object* v_auxDeclNGen_1954_; lean_object* v_cache_1955_; lean_object* v_recordedDeps_1956_; lean_object* v_messages_1957_; lean_object* v_infoState_1958_; lean_object* v_snapshotTasks_1959_; lean_object* v___x_1961_; uint8_t v_isShared_1962_; uint8_t v_isSharedCheck_1989_; 
v___x_1949_ = lean_st_ref_take(v___y_1941_);
v_traceState_1950_ = lean_ctor_get(v___x_1949_, 4);
v_env_1951_ = lean_ctor_get(v___x_1949_, 0);
v_nextMacroScope_1952_ = lean_ctor_get(v___x_1949_, 1);
v_ngen_1953_ = lean_ctor_get(v___x_1949_, 2);
v_auxDeclNGen_1954_ = lean_ctor_get(v___x_1949_, 3);
v_cache_1955_ = lean_ctor_get(v___x_1949_, 5);
v_recordedDeps_1956_ = lean_ctor_get(v___x_1949_, 6);
v_messages_1957_ = lean_ctor_get(v___x_1949_, 7);
v_infoState_1958_ = lean_ctor_get(v___x_1949_, 8);
v_snapshotTasks_1959_ = lean_ctor_get(v___x_1949_, 9);
v_isSharedCheck_1989_ = !lean_is_exclusive(v___x_1949_);
if (v_isSharedCheck_1989_ == 0)
{
v___x_1961_ = v___x_1949_;
v_isShared_1962_ = v_isSharedCheck_1989_;
goto v_resetjp_1960_;
}
else
{
lean_inc(v_snapshotTasks_1959_);
lean_inc(v_infoState_1958_);
lean_inc(v_messages_1957_);
lean_inc(v_recordedDeps_1956_);
lean_inc(v_cache_1955_);
lean_inc(v_traceState_1950_);
lean_inc(v_auxDeclNGen_1954_);
lean_inc(v_ngen_1953_);
lean_inc(v_nextMacroScope_1952_);
lean_inc(v_env_1951_);
lean_dec(v___x_1949_);
v___x_1961_ = lean_box(0);
v_isShared_1962_ = v_isSharedCheck_1989_;
goto v_resetjp_1960_;
}
v_resetjp_1960_:
{
uint64_t v_tid_1963_; lean_object* v_traces_1964_; lean_object* v___x_1966_; uint8_t v_isShared_1967_; uint8_t v_isSharedCheck_1988_; 
v_tid_1963_ = lean_ctor_get_uint64(v_traceState_1950_, sizeof(void*)*1);
v_traces_1964_ = lean_ctor_get(v_traceState_1950_, 0);
v_isSharedCheck_1988_ = !lean_is_exclusive(v_traceState_1950_);
if (v_isSharedCheck_1988_ == 0)
{
v___x_1966_ = v_traceState_1950_;
v_isShared_1967_ = v_isSharedCheck_1988_;
goto v_resetjp_1965_;
}
else
{
lean_inc(v_traces_1964_);
lean_dec(v_traceState_1950_);
v___x_1966_ = lean_box(0);
v_isShared_1967_ = v_isSharedCheck_1988_;
goto v_resetjp_1965_;
}
v_resetjp_1965_:
{
lean_object* v___x_1968_; lean_object* v___x_1969_; double v___x_1970_; uint8_t v___x_1971_; lean_object* v___x_1972_; lean_object* v___x_1973_; lean_object* v___x_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___x_1979_; 
v___x_1968_ = lean_box(0);
v___x_1969_ = lean_box(0);
v___x_1970_ = lean_float_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__0, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__0);
v___x_1971_ = 0;
v___x_1972_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__7));
v___x_1973_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1973_, 0, v_cls_1936_);
lean_ctor_set(v___x_1973_, 1, v___x_1969_);
lean_ctor_set(v___x_1973_, 2, v___x_1972_);
lean_ctor_set_float(v___x_1973_, sizeof(void*)*3, v___x_1970_);
lean_ctor_set_float(v___x_1973_, sizeof(void*)*3 + 8, v___x_1970_);
lean_ctor_set_uint8(v___x_1973_, sizeof(void*)*3 + 16, v___x_1971_);
v___x_1974_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0___closed__0));
v___x_1975_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_1975_, 0, v___x_1973_);
lean_ctor_set(v___x_1975_, 1, v_a_1945_);
lean_ctor_set(v___x_1975_, 2, v___x_1974_);
lean_inc(v_ref_1943_);
v___x_1976_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1976_, 0, v_ref_1943_);
lean_ctor_set(v___x_1976_, 1, v___x_1975_);
v___x_1977_ = l_Lean_PersistentArray_push___redArg(v_traces_1964_, v___x_1976_);
if (v_isShared_1967_ == 0)
{
lean_ctor_set(v___x_1966_, 0, v___x_1977_);
v___x_1979_ = v___x_1966_;
goto v_reusejp_1978_;
}
else
{
lean_object* v_reuseFailAlloc_1987_; 
v_reuseFailAlloc_1987_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1987_, 0, v___x_1977_);
lean_ctor_set_uint64(v_reuseFailAlloc_1987_, sizeof(void*)*1, v_tid_1963_);
v___x_1979_ = v_reuseFailAlloc_1987_;
goto v_reusejp_1978_;
}
v_reusejp_1978_:
{
lean_object* v___x_1981_; 
if (v_isShared_1962_ == 0)
{
lean_ctor_set(v___x_1961_, 4, v___x_1979_);
v___x_1981_ = v___x_1961_;
goto v_reusejp_1980_;
}
else
{
lean_object* v_reuseFailAlloc_1986_; 
v_reuseFailAlloc_1986_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1986_, 0, v_env_1951_);
lean_ctor_set(v_reuseFailAlloc_1986_, 1, v_nextMacroScope_1952_);
lean_ctor_set(v_reuseFailAlloc_1986_, 2, v_ngen_1953_);
lean_ctor_set(v_reuseFailAlloc_1986_, 3, v_auxDeclNGen_1954_);
lean_ctor_set(v_reuseFailAlloc_1986_, 4, v___x_1979_);
lean_ctor_set(v_reuseFailAlloc_1986_, 5, v_cache_1955_);
lean_ctor_set(v_reuseFailAlloc_1986_, 6, v_recordedDeps_1956_);
lean_ctor_set(v_reuseFailAlloc_1986_, 7, v_messages_1957_);
lean_ctor_set(v_reuseFailAlloc_1986_, 8, v_infoState_1958_);
lean_ctor_set(v_reuseFailAlloc_1986_, 9, v_snapshotTasks_1959_);
v___x_1981_ = v_reuseFailAlloc_1986_;
goto v_reusejp_1980_;
}
v_reusejp_1980_:
{
lean_object* v___x_1982_; lean_object* v___x_1984_; 
v___x_1982_ = lean_st_ref_put(v___y_1941_, v___x_1981_);
if (v_isShared_1948_ == 0)
{
lean_ctor_set(v___x_1947_, 0, v___x_1968_);
v___x_1984_ = v___x_1947_;
goto v_reusejp_1983_;
}
else
{
lean_object* v_reuseFailAlloc_1985_; 
v_reuseFailAlloc_1985_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1985_, 0, v___x_1968_);
v___x_1984_ = v_reuseFailAlloc_1985_;
goto v_reusejp_1983_;
}
v_reusejp_1983_:
{
return v___x_1984_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0___boxed(lean_object* v_cls_1991_, lean_object* v_msg_1992_, lean_object* v___y_1993_, lean_object* v___y_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_){
_start:
{
lean_object* v_res_1998_; 
v_res_1998_ = l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0(v_cls_1991_, v_msg_1992_, v___y_1993_, v___y_1994_, v___y_1995_, v___y_1996_);
lean_dec(v___y_1996_);
lean_dec_ref(v___y_1995_);
lean_dec(v___y_1994_);
lean_dec_ref(v___y_1993_);
return v_res_1998_;
}
}
static lean_object* _init_l_Lean_Meta_splitSparseCasesOn___closed__1(void){
_start:
{
lean_object* v___x_2000_; lean_object* v___x_2001_; 
v___x_2000_ = ((lean_object*)(l_Lean_Meta_splitSparseCasesOn___closed__0));
v___x_2001_ = l_Lean_stringToMessageData(v___x_2000_);
return v___x_2001_;
}
}
static lean_object* _init_l_Lean_Meta_splitSparseCasesOn___closed__3(void){
_start:
{
lean_object* v___x_2003_; lean_object* v___x_2004_; 
v___x_2003_ = ((lean_object*)(l_Lean_Meta_splitSparseCasesOn___closed__2));
v___x_2004_ = l_Lean_stringToMessageData(v___x_2003_);
return v___x_2004_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn(lean_object* v_mvarId_2007_, lean_object* v_a_2008_, lean_object* v_a_2009_, lean_object* v_a_2010_, lean_object* v_a_2011_){
_start:
{
lean_object* v___y_2014_; lean_object* v___y_2015_; lean_object* v___y_2016_; lean_object* v___y_2017_; lean_object* v___y_2018_; lean_object* v___y_2019_; lean_object* v___y_2020_; lean_object* v_a_2021_; lean_object* v___y_2064_; lean_object* v___y_2065_; lean_object* v___y_2066_; lean_object* v___y_2067_; lean_object* v___y_2068_; lean_object* v___y_2069_; lean_object* v___y_2070_; lean_object* v___y_2073_; lean_object* v___y_2074_; lean_object* v___y_2075_; lean_object* v___y_2076_; lean_object* v___y_2077_; lean_object* v___y_2078_; lean_object* v___y_2079_; lean_object* v_a_2080_; lean_object* v___f_2122_; lean_object* v___y_2124_; lean_object* v___y_2125_; lean_object* v___y_2126_; lean_object* v___y_2127_; lean_object* v___y_2128_; uint8_t v___y_2129_; uint8_t v___y_2130_; lean_object* v___y_2131_; lean_object* v___y_2132_; lean_object* v___y_2133_; lean_object* v___y_2134_; lean_object* v_a_2135_; lean_object* v___y_2145_; lean_object* v___y_2146_; lean_object* v___y_2147_; lean_object* v___y_2148_; lean_object* v___y_2149_; uint8_t v___y_2150_; uint8_t v___y_2151_; lean_object* v___y_2152_; lean_object* v___y_2153_; lean_object* v___y_2154_; lean_object* v___y_2155_; lean_object* v_a_2156_; lean_object* v___y_2159_; lean_object* v___y_2160_; lean_object* v___y_2161_; lean_object* v___y_2162_; lean_object* v___y_2163_; lean_object* v___y_2164_; uint8_t v___y_2165_; uint8_t v___y_2166_; lean_object* v___y_2167_; lean_object* v___y_2168_; lean_object* v___y_2169_; lean_object* v___y_2170_; lean_object* v_a_2171_; lean_object* v___y_2185_; lean_object* v___y_2186_; lean_object* v___y_2187_; lean_object* v___y_2188_; lean_object* v___y_2189_; lean_object* v___y_2190_; uint8_t v___y_2191_; uint8_t v___y_2192_; lean_object* v___y_2193_; lean_object* v___y_2194_; lean_object* v___y_2195_; lean_object* v___y_2196_; lean_object* v___y_2197_; lean_object* v___y_2208_; lean_object* v___y_2209_; lean_object* v___y_2210_; lean_object* v___y_2211_; lean_object* v___y_2212_; uint8_t v___y_2213_; uint8_t v___y_2214_; lean_object* v___y_2215_; lean_object* v___y_2216_; lean_object* v___y_2217_; lean_object* v___y_2218_; lean_object* v_a_2219_; lean_object* v___y_2232_; lean_object* v___y_2233_; lean_object* v___y_2234_; lean_object* v___y_2235_; lean_object* v___y_2236_; uint8_t v___y_2237_; uint8_t v___y_2238_; lean_object* v___y_2239_; lean_object* v___y_2240_; lean_object* v___y_2241_; lean_object* v___y_2242_; lean_object* v_a_2243_; lean_object* v___y_2246_; lean_object* v___y_2247_; lean_object* v___y_2248_; lean_object* v___y_2249_; lean_object* v___y_2250_; lean_object* v___y_2251_; uint8_t v___y_2252_; uint8_t v___y_2253_; lean_object* v___y_2254_; lean_object* v___y_2255_; lean_object* v___y_2256_; lean_object* v___y_2257_; lean_object* v_a_2258_; lean_object* v___y_2272_; lean_object* v___y_2273_; lean_object* v___y_2274_; lean_object* v___y_2275_; lean_object* v___y_2276_; lean_object* v___y_2277_; uint8_t v___y_2278_; uint8_t v___y_2279_; lean_object* v___y_2280_; lean_object* v___y_2281_; lean_object* v___y_2282_; lean_object* v___y_2283_; lean_object* v___y_2284_; lean_object* v___x_2294_; lean_object* v___y_2296_; uint8_t v___y_2297_; lean_object* v___y_2298_; lean_object* v___y_2299_; lean_object* v___y_2300_; lean_object* v___y_2301_; lean_object* v___y_2302_; lean_object* v___y_2303_; lean_object* v___y_2304_; lean_object* v___y_2305_; uint8_t v___y_2306_; uint8_t v___y_2307_; lean_object* v___y_2308_; lean_object* v___y_2309_; lean_object* v___y_2310_; lean_object* v___y_2350_; lean_object* v___y_2351_; lean_object* v___y_2352_; lean_object* v___y_2353_; lean_object* v___y_2354_; lean_object* v___y_2355_; lean_object* v___y_2356_; uint8_t v___y_2357_; lean_object* v___y_2358_; lean_object* v___y_2359_; lean_object* v___y_2360_; lean_object* v___y_2361_; lean_object* v___y_2362_; lean_object* v___y_2363_; lean_object* v___y_2364_; lean_object* v___y_2365_; lean_object* v___y_2385_; lean_object* v___y_2386_; lean_object* v___y_2387_; lean_object* v___y_2388_; lean_object* v_majorPos_2389_; lean_object* v_insterestingCtors_2390_; lean_object* v___y_2391_; lean_object* v___y_2392_; uint8_t v___y_2393_; lean_object* v___y_2394_; lean_object* v___y_2395_; lean_object* v___y_2396_; lean_object* v___y_2397_; lean_object* v___y_2398_; lean_object* v___y_2399_; lean_object* v___y_2400_; lean_object* v_f_2416_; lean_object* v_xs_2417_; lean_object* v___y_2418_; lean_object* v___y_2419_; lean_object* v___y_2420_; lean_object* v___y_2421_; lean_object* v___x_2486_; 
v___f_2122_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__1));
v___x_2294_ = l_Lean_instInhabitedExpr;
lean_inc(v_mvarId_2007_);
v___x_2486_ = l_Lean_MVarId_getType(v_mvarId_2007_, v_a_2008_, v_a_2009_, v_a_2010_, v_a_2011_);
if (lean_obj_tag(v___x_2486_) == 0)
{
lean_object* v_a_2487_; lean_object* v___x_2488_; 
v_a_2487_ = lean_ctor_get(v___x_2486_, 0);
lean_inc(v_a_2487_);
lean_dec_ref_known(v___x_2486_, 1);
v___x_2488_ = l_Lean_Meta_matchEqHEqLHS_x3f(v_a_2487_, v_a_2008_, v_a_2009_, v_a_2010_, v_a_2011_);
if (lean_obj_tag(v___x_2488_) == 0)
{
lean_object* v_a_2489_; 
v_a_2489_ = lean_ctor_get(v___x_2488_, 0);
lean_inc(v_a_2489_);
lean_dec_ref_known(v___x_2488_, 1);
if (lean_obj_tag(v_a_2489_) == 1)
{
lean_object* v_val_2490_; lean_object* v_snd_2491_; lean_object* v___x_2492_; uint8_t v___x_2493_; 
v_val_2490_ = lean_ctor_get(v_a_2489_, 0);
lean_inc(v_val_2490_);
lean_dec_ref_known(v_a_2489_, 1);
v_snd_2491_ = lean_ctor_get(v_val_2490_, 1);
lean_inc(v_snd_2491_);
lean_dec(v_val_2490_);
v___x_2492_ = l_Lean_Expr_getAppFn(v_snd_2491_);
v___x_2493_ = l_Lean_Expr_isApp(v_snd_2491_);
if (v___x_2493_ == 0)
{
lean_object* v___x_2494_; 
lean_dec(v_snd_2491_);
v___x_2494_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__0));
v_f_2416_ = v___x_2492_;
v_xs_2417_ = v___x_2494_;
v___y_2418_ = v_a_2008_;
v___y_2419_ = v_a_2009_;
v___y_2420_ = v_a_2010_;
v___y_2421_ = v_a_2011_;
goto v___jp_2415_;
}
else
{
lean_object* v___x_2495_; lean_object* v___x_2496_; 
v___x_2495_ = l_Lean_Expr_getAppNumArgs(v_snd_2491_);
v___x_2496_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2495_, v_snd_2491_);
lean_dec(v_snd_2491_);
lean_dec(v___x_2495_);
v_f_2416_ = v___x_2492_;
v_xs_2417_ = v___x_2496_;
v___y_2418_ = v_a_2008_;
v___y_2419_ = v_a_2009_;
v___y_2420_ = v_a_2010_;
v___y_2421_ = v_a_2011_;
goto v___jp_2415_;
}
}
else
{
lean_object* v___x_2497_; lean_object* v___x_2498_; 
lean_dec(v_a_2489_);
lean_dec(v_mvarId_2007_);
v___x_2497_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__16, &l_Lean_Meta_reduceSparseCasesOn___closed__16_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__16);
v___x_2498_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_2497_, v_a_2008_, v_a_2009_, v_a_2010_, v_a_2011_);
return v___x_2498_;
}
}
else
{
lean_object* v_a_2499_; lean_object* v___x_2501_; uint8_t v_isShared_2502_; uint8_t v_isSharedCheck_2506_; 
lean_dec(v_mvarId_2007_);
v_a_2499_ = lean_ctor_get(v___x_2488_, 0);
v_isSharedCheck_2506_ = !lean_is_exclusive(v___x_2488_);
if (v_isSharedCheck_2506_ == 0)
{
v___x_2501_ = v___x_2488_;
v_isShared_2502_ = v_isSharedCheck_2506_;
goto v_resetjp_2500_;
}
else
{
lean_inc(v_a_2499_);
lean_dec(v___x_2488_);
v___x_2501_ = lean_box(0);
v_isShared_2502_ = v_isSharedCheck_2506_;
goto v_resetjp_2500_;
}
v_resetjp_2500_:
{
lean_object* v___x_2504_; 
if (v_isShared_2502_ == 0)
{
v___x_2504_ = v___x_2501_;
goto v_reusejp_2503_;
}
else
{
lean_object* v_reuseFailAlloc_2505_; 
v_reuseFailAlloc_2505_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2505_, 0, v_a_2499_);
v___x_2504_ = v_reuseFailAlloc_2505_;
goto v_reusejp_2503_;
}
v_reusejp_2503_:
{
return v___x_2504_;
}
}
}
}
else
{
lean_object* v_a_2507_; lean_object* v___x_2509_; uint8_t v_isShared_2510_; uint8_t v_isSharedCheck_2514_; 
lean_dec(v_mvarId_2007_);
v_a_2507_ = lean_ctor_get(v___x_2486_, 0);
v_isSharedCheck_2514_ = !lean_is_exclusive(v___x_2486_);
if (v_isSharedCheck_2514_ == 0)
{
v___x_2509_ = v___x_2486_;
v_isShared_2510_ = v_isSharedCheck_2514_;
goto v_resetjp_2508_;
}
else
{
lean_inc(v_a_2507_);
lean_dec(v___x_2486_);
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
v___jp_2013_:
{
uint8_t v___x_2022_; 
v___x_2022_ = l_Lean_Exception_isInterrupt(v_a_2021_);
if (v___x_2022_ == 0)
{
uint8_t v___x_2023_; 
lean_inc_ref(v_a_2021_);
v___x_2023_ = l_Lean_Exception_isRuntime(v_a_2021_);
if (v___x_2023_ == 0)
{
lean_object* v___x_2024_; 
lean_dec_ref(v___y_2020_);
lean_inc_ref(v___y_2018_);
lean_inc(v___y_2015_);
lean_inc_ref(v___y_2019_);
lean_inc(v___y_2016_);
lean_inc_ref(v___y_2017_);
v___x_2024_ = lean_apply_5(v___y_2018_, v___y_2017_, v___y_2016_, v___y_2019_, v___y_2015_, lean_box(0));
if (lean_obj_tag(v___x_2024_) == 0)
{
lean_object* v_a_2025_; lean_object* v___x_2027_; uint8_t v_isShared_2028_; uint8_t v_isSharedCheck_2054_; 
v_a_2025_ = lean_ctor_get(v___x_2024_, 0);
v_isSharedCheck_2054_ = !lean_is_exclusive(v___x_2024_);
if (v_isSharedCheck_2054_ == 0)
{
v___x_2027_ = v___x_2024_;
v_isShared_2028_ = v_isSharedCheck_2054_;
goto v_resetjp_2026_;
}
else
{
lean_inc(v_a_2025_);
lean_dec(v___x_2024_);
v___x_2027_ = lean_box(0);
v_isShared_2028_ = v_isSharedCheck_2054_;
goto v_resetjp_2026_;
}
v_resetjp_2026_:
{
uint8_t v___x_2029_; 
v___x_2029_ = lean_unbox(v_a_2025_);
lean_dec(v_a_2025_);
if (v___x_2029_ == 0)
{
lean_object* v___x_2031_; 
lean_dec(v___y_2014_);
if (v_isShared_2028_ == 0)
{
lean_ctor_set_tag(v___x_2027_, 1);
lean_ctor_set(v___x_2027_, 0, v_a_2021_);
v___x_2031_ = v___x_2027_;
goto v_reusejp_2030_;
}
else
{
lean_object* v_reuseFailAlloc_2032_; 
v_reuseFailAlloc_2032_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2032_, 0, v_a_2021_);
v___x_2031_ = v_reuseFailAlloc_2032_;
goto v_reusejp_2030_;
}
v_reusejp_2030_:
{
return v___x_2031_;
}
}
else
{
lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; 
lean_del_object(v___x_2027_);
v___x_2033_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___closed__1, &l_Lean_Meta_splitSparseCasesOn___closed__1_once, _init_l_Lean_Meta_splitSparseCasesOn___closed__1);
v___x_2034_ = l_Lean_Exception_toMessageData(v_a_2021_);
v___x_2035_ = l_Lean_indentD(v___x_2034_);
v___x_2036_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2036_, 0, v___x_2033_);
lean_ctor_set(v___x_2036_, 1, v___x_2035_);
v___x_2037_ = l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0(v___y_2014_, v___x_2036_, v___y_2017_, v___y_2016_, v___y_2019_, v___y_2015_);
if (lean_obj_tag(v___x_2037_) == 0)
{
lean_object* v___x_2039_; uint8_t v_isShared_2040_; uint8_t v_isSharedCheck_2044_; 
v_isSharedCheck_2044_ = !lean_is_exclusive(v___x_2037_);
if (v_isSharedCheck_2044_ == 0)
{
lean_object* v_unused_2045_; 
v_unused_2045_ = lean_ctor_get(v___x_2037_, 0);
lean_dec(v_unused_2045_);
v___x_2039_ = v___x_2037_;
v_isShared_2040_ = v_isSharedCheck_2044_;
goto v_resetjp_2038_;
}
else
{
lean_dec(v___x_2037_);
v___x_2039_ = lean_box(0);
v_isShared_2040_ = v_isSharedCheck_2044_;
goto v_resetjp_2038_;
}
v_resetjp_2038_:
{
lean_object* v___x_2042_; 
if (v_isShared_2040_ == 0)
{
lean_ctor_set_tag(v___x_2039_, 1);
lean_ctor_set(v___x_2039_, 0, v_a_2021_);
v___x_2042_ = v___x_2039_;
goto v_reusejp_2041_;
}
else
{
lean_object* v_reuseFailAlloc_2043_; 
v_reuseFailAlloc_2043_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2043_, 0, v_a_2021_);
v___x_2042_ = v_reuseFailAlloc_2043_;
goto v_reusejp_2041_;
}
v_reusejp_2041_:
{
return v___x_2042_;
}
}
}
else
{
lean_object* v_a_2046_; lean_object* v___x_2048_; uint8_t v_isShared_2049_; uint8_t v_isSharedCheck_2053_; 
lean_dec_ref(v_a_2021_);
v_a_2046_ = lean_ctor_get(v___x_2037_, 0);
v_isSharedCheck_2053_ = !lean_is_exclusive(v___x_2037_);
if (v_isSharedCheck_2053_ == 0)
{
v___x_2048_ = v___x_2037_;
v_isShared_2049_ = v_isSharedCheck_2053_;
goto v_resetjp_2047_;
}
else
{
lean_inc(v_a_2046_);
lean_dec(v___x_2037_);
v___x_2048_ = lean_box(0);
v_isShared_2049_ = v_isSharedCheck_2053_;
goto v_resetjp_2047_;
}
v_resetjp_2047_:
{
lean_object* v___x_2051_; 
if (v_isShared_2049_ == 0)
{
v___x_2051_ = v___x_2048_;
goto v_reusejp_2050_;
}
else
{
lean_object* v_reuseFailAlloc_2052_; 
v_reuseFailAlloc_2052_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2052_, 0, v_a_2046_);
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
}
}
else
{
lean_object* v_a_2055_; lean_object* v___x_2057_; uint8_t v_isShared_2058_; uint8_t v_isSharedCheck_2062_; 
lean_dec_ref(v_a_2021_);
lean_dec(v___y_2014_);
v_a_2055_ = lean_ctor_get(v___x_2024_, 0);
v_isSharedCheck_2062_ = !lean_is_exclusive(v___x_2024_);
if (v_isSharedCheck_2062_ == 0)
{
v___x_2057_ = v___x_2024_;
v_isShared_2058_ = v_isSharedCheck_2062_;
goto v_resetjp_2056_;
}
else
{
lean_inc(v_a_2055_);
lean_dec(v___x_2024_);
v___x_2057_ = lean_box(0);
v_isShared_2058_ = v_isSharedCheck_2062_;
goto v_resetjp_2056_;
}
v_resetjp_2056_:
{
lean_object* v___x_2060_; 
if (v_isShared_2058_ == 0)
{
v___x_2060_ = v___x_2057_;
goto v_reusejp_2059_;
}
else
{
lean_object* v_reuseFailAlloc_2061_; 
v_reuseFailAlloc_2061_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2061_, 0, v_a_2055_);
v___x_2060_ = v_reuseFailAlloc_2061_;
goto v_reusejp_2059_;
}
v_reusejp_2059_:
{
return v___x_2060_;
}
}
}
}
else
{
lean_dec_ref(v_a_2021_);
lean_dec(v___y_2014_);
return v___y_2020_;
}
}
else
{
lean_dec_ref(v_a_2021_);
lean_dec(v___y_2014_);
return v___y_2020_;
}
}
v___jp_2063_:
{
if (lean_obj_tag(v___y_2070_) == 0)
{
lean_dec(v___y_2065_);
return v___y_2070_;
}
else
{
lean_object* v_a_2071_; 
v_a_2071_ = lean_ctor_get(v___y_2070_, 0);
lean_inc(v_a_2071_);
v___y_2014_ = v___y_2065_;
v___y_2015_ = v___y_2064_;
v___y_2016_ = v___y_2066_;
v___y_2017_ = v___y_2068_;
v___y_2018_ = v___y_2067_;
v___y_2019_ = v___y_2069_;
v___y_2020_ = v___y_2070_;
v_a_2021_ = v_a_2071_;
goto v___jp_2013_;
}
}
v___jp_2072_:
{
uint8_t v___x_2081_; 
v___x_2081_ = l_Lean_Exception_isInterrupt(v_a_2080_);
if (v___x_2081_ == 0)
{
uint8_t v___x_2082_; 
lean_inc_ref(v_a_2080_);
v___x_2082_ = l_Lean_Exception_isRuntime(v_a_2080_);
if (v___x_2082_ == 0)
{
lean_object* v___x_2083_; 
lean_dec_ref(v___y_2079_);
lean_inc_ref(v___y_2077_);
lean_inc(v___y_2074_);
lean_inc_ref(v___y_2078_);
lean_inc(v___y_2075_);
lean_inc_ref(v___y_2076_);
v___x_2083_ = lean_apply_5(v___y_2077_, v___y_2076_, v___y_2075_, v___y_2078_, v___y_2074_, lean_box(0));
if (lean_obj_tag(v___x_2083_) == 0)
{
lean_object* v_a_2084_; lean_object* v___x_2086_; uint8_t v_isShared_2087_; uint8_t v_isSharedCheck_2113_; 
v_a_2084_ = lean_ctor_get(v___x_2083_, 0);
v_isSharedCheck_2113_ = !lean_is_exclusive(v___x_2083_);
if (v_isSharedCheck_2113_ == 0)
{
v___x_2086_ = v___x_2083_;
v_isShared_2087_ = v_isSharedCheck_2113_;
goto v_resetjp_2085_;
}
else
{
lean_inc(v_a_2084_);
lean_dec(v___x_2083_);
v___x_2086_ = lean_box(0);
v_isShared_2087_ = v_isSharedCheck_2113_;
goto v_resetjp_2085_;
}
v_resetjp_2085_:
{
uint8_t v___x_2088_; 
v___x_2088_ = lean_unbox(v_a_2084_);
lean_dec(v_a_2084_);
if (v___x_2088_ == 0)
{
lean_object* v___x_2090_; 
lean_dec(v___y_2073_);
if (v_isShared_2087_ == 0)
{
lean_ctor_set_tag(v___x_2086_, 1);
lean_ctor_set(v___x_2086_, 0, v_a_2080_);
v___x_2090_ = v___x_2086_;
goto v_reusejp_2089_;
}
else
{
lean_object* v_reuseFailAlloc_2091_; 
v_reuseFailAlloc_2091_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2091_, 0, v_a_2080_);
v___x_2090_ = v_reuseFailAlloc_2091_;
goto v_reusejp_2089_;
}
v_reusejp_2089_:
{
return v___x_2090_;
}
}
else
{
lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; 
lean_del_object(v___x_2086_);
v___x_2092_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___closed__1, &l_Lean_Meta_splitSparseCasesOn___closed__1_once, _init_l_Lean_Meta_splitSparseCasesOn___closed__1);
v___x_2093_ = l_Lean_Exception_toMessageData(v_a_2080_);
v___x_2094_ = l_Lean_indentD(v___x_2093_);
v___x_2095_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2095_, 0, v___x_2092_);
lean_ctor_set(v___x_2095_, 1, v___x_2094_);
v___x_2096_ = l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0(v___y_2073_, v___x_2095_, v___y_2076_, v___y_2075_, v___y_2078_, v___y_2074_);
if (lean_obj_tag(v___x_2096_) == 0)
{
lean_object* v___x_2098_; uint8_t v_isShared_2099_; uint8_t v_isSharedCheck_2103_; 
v_isSharedCheck_2103_ = !lean_is_exclusive(v___x_2096_);
if (v_isSharedCheck_2103_ == 0)
{
lean_object* v_unused_2104_; 
v_unused_2104_ = lean_ctor_get(v___x_2096_, 0);
lean_dec(v_unused_2104_);
v___x_2098_ = v___x_2096_;
v_isShared_2099_ = v_isSharedCheck_2103_;
goto v_resetjp_2097_;
}
else
{
lean_dec(v___x_2096_);
v___x_2098_ = lean_box(0);
v_isShared_2099_ = v_isSharedCheck_2103_;
goto v_resetjp_2097_;
}
v_resetjp_2097_:
{
lean_object* v___x_2101_; 
if (v_isShared_2099_ == 0)
{
lean_ctor_set_tag(v___x_2098_, 1);
lean_ctor_set(v___x_2098_, 0, v_a_2080_);
v___x_2101_ = v___x_2098_;
goto v_reusejp_2100_;
}
else
{
lean_object* v_reuseFailAlloc_2102_; 
v_reuseFailAlloc_2102_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2102_, 0, v_a_2080_);
v___x_2101_ = v_reuseFailAlloc_2102_;
goto v_reusejp_2100_;
}
v_reusejp_2100_:
{
return v___x_2101_;
}
}
}
else
{
lean_object* v_a_2105_; lean_object* v___x_2107_; uint8_t v_isShared_2108_; uint8_t v_isSharedCheck_2112_; 
lean_dec_ref(v_a_2080_);
v_a_2105_ = lean_ctor_get(v___x_2096_, 0);
v_isSharedCheck_2112_ = !lean_is_exclusive(v___x_2096_);
if (v_isSharedCheck_2112_ == 0)
{
v___x_2107_ = v___x_2096_;
v_isShared_2108_ = v_isSharedCheck_2112_;
goto v_resetjp_2106_;
}
else
{
lean_inc(v_a_2105_);
lean_dec(v___x_2096_);
v___x_2107_ = lean_box(0);
v_isShared_2108_ = v_isSharedCheck_2112_;
goto v_resetjp_2106_;
}
v_resetjp_2106_:
{
lean_object* v___x_2110_; 
if (v_isShared_2108_ == 0)
{
v___x_2110_ = v___x_2107_;
goto v_reusejp_2109_;
}
else
{
lean_object* v_reuseFailAlloc_2111_; 
v_reuseFailAlloc_2111_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2111_, 0, v_a_2105_);
v___x_2110_ = v_reuseFailAlloc_2111_;
goto v_reusejp_2109_;
}
v_reusejp_2109_:
{
return v___x_2110_;
}
}
}
}
}
}
else
{
lean_object* v_a_2114_; lean_object* v___x_2116_; uint8_t v_isShared_2117_; uint8_t v_isSharedCheck_2121_; 
lean_dec_ref(v_a_2080_);
lean_dec(v___y_2073_);
v_a_2114_ = lean_ctor_get(v___x_2083_, 0);
v_isSharedCheck_2121_ = !lean_is_exclusive(v___x_2083_);
if (v_isSharedCheck_2121_ == 0)
{
v___x_2116_ = v___x_2083_;
v_isShared_2117_ = v_isSharedCheck_2121_;
goto v_resetjp_2115_;
}
else
{
lean_inc(v_a_2114_);
lean_dec(v___x_2083_);
v___x_2116_ = lean_box(0);
v_isShared_2117_ = v_isSharedCheck_2121_;
goto v_resetjp_2115_;
}
v_resetjp_2115_:
{
lean_object* v___x_2119_; 
if (v_isShared_2117_ == 0)
{
v___x_2119_ = v___x_2116_;
goto v_reusejp_2118_;
}
else
{
lean_object* v_reuseFailAlloc_2120_; 
v_reuseFailAlloc_2120_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2120_, 0, v_a_2114_);
v___x_2119_ = v_reuseFailAlloc_2120_;
goto v_reusejp_2118_;
}
v_reusejp_2118_:
{
return v___x_2119_;
}
}
}
}
else
{
lean_dec_ref(v_a_2080_);
lean_dec(v___y_2073_);
return v___y_2079_;
}
}
else
{
lean_dec_ref(v_a_2080_);
lean_dec(v___y_2073_);
return v___y_2079_;
}
}
v___jp_2123_:
{
lean_object* v___x_2136_; double v___x_2137_; double v___x_2138_; lean_object* v___x_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; 
v___x_2136_ = lean_io_get_num_heartbeats();
v___x_2137_ = lean_float_of_nat(v___y_2134_);
lean_dec(v___y_2134_);
v___x_2138_ = lean_float_of_nat(v___x_2136_);
lean_dec(v___x_2136_);
v___x_2139_ = lean_box_float(v___x_2137_);
v___x_2140_ = lean_box_float(v___x_2138_);
v___x_2141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2141_, 0, v___x_2139_);
lean_ctor_set(v___x_2141_, 1, v___x_2140_);
v___x_2142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2142_, 0, v_a_2135_);
lean_ctor_set(v___x_2142_, 1, v___x_2141_);
lean_inc_ref(v___y_2132_);
v___x_2143_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6(v___y_2125_, v___y_2130_, v___y_2132_, v___y_2131_, v___y_2129_, v___y_2128_, v___f_2122_, v___x_2142_, v___y_2127_, v___y_2126_, v___y_2133_, v___y_2124_);
return v___x_2143_;
}
v___jp_2144_:
{
lean_object* v___x_2157_; 
v___x_2157_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2157_, 0, v_a_2156_);
v___y_2124_ = v___y_2146_;
v___y_2125_ = v___y_2145_;
v___y_2126_ = v___y_2147_;
v___y_2127_ = v___y_2149_;
v___y_2128_ = v___y_2148_;
v___y_2129_ = v___y_2151_;
v___y_2130_ = v___y_2150_;
v___y_2131_ = v___y_2152_;
v___y_2132_ = v___y_2153_;
v___y_2133_ = v___y_2154_;
v___y_2134_ = v___y_2155_;
v_a_2135_ = v___x_2157_;
goto v___jp_2123_;
}
v___jp_2158_:
{
uint8_t v___x_2172_; 
v___x_2172_ = l_Lean_Exception_isInterrupt(v_a_2171_);
if (v___x_2172_ == 0)
{
uint8_t v___x_2173_; 
lean_inc_ref(v_a_2171_);
v___x_2173_ = l_Lean_Exception_isRuntime(v_a_2171_);
if (v___x_2173_ == 0)
{
lean_object* v___x_2174_; 
lean_inc_ref(v___y_2164_);
lean_inc(v___y_2160_);
lean_inc_ref(v___y_2169_);
lean_inc(v___y_2161_);
lean_inc_ref(v___y_2163_);
v___x_2174_ = lean_apply_5(v___y_2164_, v___y_2163_, v___y_2161_, v___y_2169_, v___y_2160_, lean_box(0));
if (lean_obj_tag(v___x_2174_) == 0)
{
lean_object* v_a_2175_; uint8_t v___x_2176_; 
v_a_2175_ = lean_ctor_get(v___x_2174_, 0);
lean_inc(v_a_2175_);
lean_dec_ref_known(v___x_2174_, 1);
v___x_2176_ = lean_unbox(v_a_2175_);
lean_dec(v_a_2175_);
if (v___x_2176_ == 0)
{
v___y_2145_ = v___y_2159_;
v___y_2146_ = v___y_2160_;
v___y_2147_ = v___y_2161_;
v___y_2148_ = v___y_2162_;
v___y_2149_ = v___y_2163_;
v___y_2150_ = v___y_2166_;
v___y_2151_ = v___y_2165_;
v___y_2152_ = v___y_2167_;
v___y_2153_ = v___y_2168_;
v___y_2154_ = v___y_2169_;
v___y_2155_ = v___y_2170_;
v_a_2156_ = v_a_2171_;
goto v___jp_2144_;
}
else
{
lean_object* v___x_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; 
v___x_2177_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___closed__1, &l_Lean_Meta_splitSparseCasesOn___closed__1_once, _init_l_Lean_Meta_splitSparseCasesOn___closed__1);
v___x_2178_ = l_Lean_Exception_toMessageData(v_a_2171_);
v___x_2179_ = l_Lean_indentD(v___x_2178_);
v___x_2180_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2180_, 0, v___x_2177_);
lean_ctor_set(v___x_2180_, 1, v___x_2179_);
lean_inc(v___y_2159_);
v___x_2181_ = l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0(v___y_2159_, v___x_2180_, v___y_2163_, v___y_2161_, v___y_2169_, v___y_2160_);
if (lean_obj_tag(v___x_2181_) == 0)
{
lean_dec_ref_known(v___x_2181_, 1);
v___y_2145_ = v___y_2159_;
v___y_2146_ = v___y_2160_;
v___y_2147_ = v___y_2161_;
v___y_2148_ = v___y_2162_;
v___y_2149_ = v___y_2163_;
v___y_2150_ = v___y_2166_;
v___y_2151_ = v___y_2165_;
v___y_2152_ = v___y_2167_;
v___y_2153_ = v___y_2168_;
v___y_2154_ = v___y_2169_;
v___y_2155_ = v___y_2170_;
v_a_2156_ = v_a_2171_;
goto v___jp_2144_;
}
else
{
lean_object* v_a_2182_; 
lean_dec_ref(v_a_2171_);
v_a_2182_ = lean_ctor_get(v___x_2181_, 0);
lean_inc(v_a_2182_);
lean_dec_ref_known(v___x_2181_, 1);
v___y_2145_ = v___y_2159_;
v___y_2146_ = v___y_2160_;
v___y_2147_ = v___y_2161_;
v___y_2148_ = v___y_2162_;
v___y_2149_ = v___y_2163_;
v___y_2150_ = v___y_2166_;
v___y_2151_ = v___y_2165_;
v___y_2152_ = v___y_2167_;
v___y_2153_ = v___y_2168_;
v___y_2154_ = v___y_2169_;
v___y_2155_ = v___y_2170_;
v_a_2156_ = v_a_2182_;
goto v___jp_2144_;
}
}
}
else
{
lean_object* v_a_2183_; 
lean_dec_ref(v_a_2171_);
v_a_2183_ = lean_ctor_get(v___x_2174_, 0);
lean_inc(v_a_2183_);
lean_dec_ref_known(v___x_2174_, 1);
v___y_2145_ = v___y_2159_;
v___y_2146_ = v___y_2160_;
v___y_2147_ = v___y_2161_;
v___y_2148_ = v___y_2162_;
v___y_2149_ = v___y_2163_;
v___y_2150_ = v___y_2166_;
v___y_2151_ = v___y_2165_;
v___y_2152_ = v___y_2167_;
v___y_2153_ = v___y_2168_;
v___y_2154_ = v___y_2169_;
v___y_2155_ = v___y_2170_;
v_a_2156_ = v_a_2183_;
goto v___jp_2144_;
}
}
else
{
v___y_2145_ = v___y_2159_;
v___y_2146_ = v___y_2160_;
v___y_2147_ = v___y_2161_;
v___y_2148_ = v___y_2162_;
v___y_2149_ = v___y_2163_;
v___y_2150_ = v___y_2166_;
v___y_2151_ = v___y_2165_;
v___y_2152_ = v___y_2167_;
v___y_2153_ = v___y_2168_;
v___y_2154_ = v___y_2169_;
v___y_2155_ = v___y_2170_;
v_a_2156_ = v_a_2171_;
goto v___jp_2144_;
}
}
else
{
v___y_2145_ = v___y_2159_;
v___y_2146_ = v___y_2160_;
v___y_2147_ = v___y_2161_;
v___y_2148_ = v___y_2162_;
v___y_2149_ = v___y_2163_;
v___y_2150_ = v___y_2166_;
v___y_2151_ = v___y_2165_;
v___y_2152_ = v___y_2167_;
v___y_2153_ = v___y_2168_;
v___y_2154_ = v___y_2169_;
v___y_2155_ = v___y_2170_;
v_a_2156_ = v_a_2171_;
goto v___jp_2144_;
}
}
v___jp_2184_:
{
if (lean_obj_tag(v___y_2197_) == 0)
{
lean_object* v_a_2198_; lean_object* v___x_2200_; uint8_t v_isShared_2201_; uint8_t v_isSharedCheck_2205_; 
v_a_2198_ = lean_ctor_get(v___y_2197_, 0);
v_isSharedCheck_2205_ = !lean_is_exclusive(v___y_2197_);
if (v_isSharedCheck_2205_ == 0)
{
v___x_2200_ = v___y_2197_;
v_isShared_2201_ = v_isSharedCheck_2205_;
goto v_resetjp_2199_;
}
else
{
lean_inc(v_a_2198_);
lean_dec(v___y_2197_);
v___x_2200_ = lean_box(0);
v_isShared_2201_ = v_isSharedCheck_2205_;
goto v_resetjp_2199_;
}
v_resetjp_2199_:
{
lean_object* v___x_2203_; 
if (v_isShared_2201_ == 0)
{
lean_ctor_set_tag(v___x_2200_, 1);
v___x_2203_ = v___x_2200_;
goto v_reusejp_2202_;
}
else
{
lean_object* v_reuseFailAlloc_2204_; 
v_reuseFailAlloc_2204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2204_, 0, v_a_2198_);
v___x_2203_ = v_reuseFailAlloc_2204_;
goto v_reusejp_2202_;
}
v_reusejp_2202_:
{
v___y_2124_ = v___y_2186_;
v___y_2125_ = v___y_2185_;
v___y_2126_ = v___y_2187_;
v___y_2127_ = v___y_2190_;
v___y_2128_ = v___y_2189_;
v___y_2129_ = v___y_2192_;
v___y_2130_ = v___y_2191_;
v___y_2131_ = v___y_2193_;
v___y_2132_ = v___y_2194_;
v___y_2133_ = v___y_2195_;
v___y_2134_ = v___y_2196_;
v_a_2135_ = v___x_2203_;
goto v___jp_2123_;
}
}
}
else
{
lean_object* v_a_2206_; 
v_a_2206_ = lean_ctor_get(v___y_2197_, 0);
lean_inc(v_a_2206_);
lean_dec_ref_known(v___y_2197_, 1);
v___y_2159_ = v___y_2185_;
v___y_2160_ = v___y_2186_;
v___y_2161_ = v___y_2187_;
v___y_2162_ = v___y_2189_;
v___y_2163_ = v___y_2190_;
v___y_2164_ = v___y_2188_;
v___y_2165_ = v___y_2192_;
v___y_2166_ = v___y_2191_;
v___y_2167_ = v___y_2193_;
v___y_2168_ = v___y_2194_;
v___y_2169_ = v___y_2195_;
v___y_2170_ = v___y_2196_;
v_a_2171_ = v_a_2206_;
goto v___jp_2158_;
}
}
v___jp_2207_:
{
lean_object* v___x_2220_; double v___x_2221_; double v___x_2222_; double v___x_2223_; double v___x_2224_; double v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; 
v___x_2220_ = lean_io_mono_nanos_now();
v___x_2221_ = lean_float_of_nat(v___y_2218_);
lean_dec(v___y_2218_);
v___x_2222_ = lean_float_once(&l_Lean_Meta_reduceSparseCasesOn___closed__2, &l_Lean_Meta_reduceSparseCasesOn___closed__2_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__2);
v___x_2223_ = lean_float_div(v___x_2221_, v___x_2222_);
v___x_2224_ = lean_float_of_nat(v___x_2220_);
lean_dec(v___x_2220_);
v___x_2225_ = lean_float_div(v___x_2224_, v___x_2222_);
v___x_2226_ = lean_box_float(v___x_2223_);
v___x_2227_ = lean_box_float(v___x_2225_);
v___x_2228_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2228_, 0, v___x_2226_);
lean_ctor_set(v___x_2228_, 1, v___x_2227_);
v___x_2229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2229_, 0, v_a_2219_);
lean_ctor_set(v___x_2229_, 1, v___x_2228_);
lean_inc_ref(v___y_2216_);
v___x_2230_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6(v___y_2209_, v___y_2214_, v___y_2216_, v___y_2215_, v___y_2213_, v___y_2212_, v___f_2122_, v___x_2229_, v___y_2211_, v___y_2210_, v___y_2217_, v___y_2208_);
return v___x_2230_;
}
v___jp_2231_:
{
lean_object* v___x_2244_; 
v___x_2244_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2244_, 0, v_a_2243_);
v___y_2208_ = v___y_2233_;
v___y_2209_ = v___y_2232_;
v___y_2210_ = v___y_2234_;
v___y_2211_ = v___y_2236_;
v___y_2212_ = v___y_2235_;
v___y_2213_ = v___y_2238_;
v___y_2214_ = v___y_2237_;
v___y_2215_ = v___y_2239_;
v___y_2216_ = v___y_2240_;
v___y_2217_ = v___y_2241_;
v___y_2218_ = v___y_2242_;
v_a_2219_ = v___x_2244_;
goto v___jp_2207_;
}
v___jp_2245_:
{
uint8_t v___x_2259_; 
v___x_2259_ = l_Lean_Exception_isInterrupt(v_a_2258_);
if (v___x_2259_ == 0)
{
uint8_t v___x_2260_; 
lean_inc_ref(v_a_2258_);
v___x_2260_ = l_Lean_Exception_isRuntime(v_a_2258_);
if (v___x_2260_ == 0)
{
lean_object* v___x_2261_; 
lean_inc_ref(v___y_2251_);
lean_inc(v___y_2247_);
lean_inc_ref(v___y_2256_);
lean_inc(v___y_2248_);
lean_inc_ref(v___y_2250_);
v___x_2261_ = lean_apply_5(v___y_2251_, v___y_2250_, v___y_2248_, v___y_2256_, v___y_2247_, lean_box(0));
if (lean_obj_tag(v___x_2261_) == 0)
{
lean_object* v_a_2262_; uint8_t v___x_2263_; 
v_a_2262_ = lean_ctor_get(v___x_2261_, 0);
lean_inc(v_a_2262_);
lean_dec_ref_known(v___x_2261_, 1);
v___x_2263_ = lean_unbox(v_a_2262_);
lean_dec(v_a_2262_);
if (v___x_2263_ == 0)
{
v___y_2232_ = v___y_2246_;
v___y_2233_ = v___y_2247_;
v___y_2234_ = v___y_2248_;
v___y_2235_ = v___y_2249_;
v___y_2236_ = v___y_2250_;
v___y_2237_ = v___y_2253_;
v___y_2238_ = v___y_2252_;
v___y_2239_ = v___y_2254_;
v___y_2240_ = v___y_2255_;
v___y_2241_ = v___y_2256_;
v___y_2242_ = v___y_2257_;
v_a_2243_ = v_a_2258_;
goto v___jp_2231_;
}
else
{
lean_object* v___x_2264_; lean_object* v___x_2265_; lean_object* v___x_2266_; lean_object* v___x_2267_; lean_object* v___x_2268_; 
v___x_2264_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___closed__1, &l_Lean_Meta_splitSparseCasesOn___closed__1_once, _init_l_Lean_Meta_splitSparseCasesOn___closed__1);
v___x_2265_ = l_Lean_Exception_toMessageData(v_a_2258_);
v___x_2266_ = l_Lean_indentD(v___x_2265_);
v___x_2267_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2267_, 0, v___x_2264_);
lean_ctor_set(v___x_2267_, 1, v___x_2266_);
lean_inc(v___y_2246_);
v___x_2268_ = l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0(v___y_2246_, v___x_2267_, v___y_2250_, v___y_2248_, v___y_2256_, v___y_2247_);
if (lean_obj_tag(v___x_2268_) == 0)
{
lean_dec_ref_known(v___x_2268_, 1);
v___y_2232_ = v___y_2246_;
v___y_2233_ = v___y_2247_;
v___y_2234_ = v___y_2248_;
v___y_2235_ = v___y_2249_;
v___y_2236_ = v___y_2250_;
v___y_2237_ = v___y_2253_;
v___y_2238_ = v___y_2252_;
v___y_2239_ = v___y_2254_;
v___y_2240_ = v___y_2255_;
v___y_2241_ = v___y_2256_;
v___y_2242_ = v___y_2257_;
v_a_2243_ = v_a_2258_;
goto v___jp_2231_;
}
else
{
lean_object* v_a_2269_; 
lean_dec_ref(v_a_2258_);
v_a_2269_ = lean_ctor_get(v___x_2268_, 0);
lean_inc(v_a_2269_);
lean_dec_ref_known(v___x_2268_, 1);
v___y_2232_ = v___y_2246_;
v___y_2233_ = v___y_2247_;
v___y_2234_ = v___y_2248_;
v___y_2235_ = v___y_2249_;
v___y_2236_ = v___y_2250_;
v___y_2237_ = v___y_2253_;
v___y_2238_ = v___y_2252_;
v___y_2239_ = v___y_2254_;
v___y_2240_ = v___y_2255_;
v___y_2241_ = v___y_2256_;
v___y_2242_ = v___y_2257_;
v_a_2243_ = v_a_2269_;
goto v___jp_2231_;
}
}
}
else
{
lean_object* v_a_2270_; 
lean_dec_ref(v_a_2258_);
v_a_2270_ = lean_ctor_get(v___x_2261_, 0);
lean_inc(v_a_2270_);
lean_dec_ref_known(v___x_2261_, 1);
v___y_2232_ = v___y_2246_;
v___y_2233_ = v___y_2247_;
v___y_2234_ = v___y_2248_;
v___y_2235_ = v___y_2249_;
v___y_2236_ = v___y_2250_;
v___y_2237_ = v___y_2253_;
v___y_2238_ = v___y_2252_;
v___y_2239_ = v___y_2254_;
v___y_2240_ = v___y_2255_;
v___y_2241_ = v___y_2256_;
v___y_2242_ = v___y_2257_;
v_a_2243_ = v_a_2270_;
goto v___jp_2231_;
}
}
else
{
v___y_2232_ = v___y_2246_;
v___y_2233_ = v___y_2247_;
v___y_2234_ = v___y_2248_;
v___y_2235_ = v___y_2249_;
v___y_2236_ = v___y_2250_;
v___y_2237_ = v___y_2253_;
v___y_2238_ = v___y_2252_;
v___y_2239_ = v___y_2254_;
v___y_2240_ = v___y_2255_;
v___y_2241_ = v___y_2256_;
v___y_2242_ = v___y_2257_;
v_a_2243_ = v_a_2258_;
goto v___jp_2231_;
}
}
else
{
v___y_2232_ = v___y_2246_;
v___y_2233_ = v___y_2247_;
v___y_2234_ = v___y_2248_;
v___y_2235_ = v___y_2249_;
v___y_2236_ = v___y_2250_;
v___y_2237_ = v___y_2253_;
v___y_2238_ = v___y_2252_;
v___y_2239_ = v___y_2254_;
v___y_2240_ = v___y_2255_;
v___y_2241_ = v___y_2256_;
v___y_2242_ = v___y_2257_;
v_a_2243_ = v_a_2258_;
goto v___jp_2231_;
}
}
v___jp_2271_:
{
if (lean_obj_tag(v___y_2284_) == 0)
{
lean_object* v_a_2285_; lean_object* v___x_2287_; uint8_t v_isShared_2288_; uint8_t v_isSharedCheck_2292_; 
v_a_2285_ = lean_ctor_get(v___y_2284_, 0);
v_isSharedCheck_2292_ = !lean_is_exclusive(v___y_2284_);
if (v_isSharedCheck_2292_ == 0)
{
v___x_2287_ = v___y_2284_;
v_isShared_2288_ = v_isSharedCheck_2292_;
goto v_resetjp_2286_;
}
else
{
lean_inc(v_a_2285_);
lean_dec(v___y_2284_);
v___x_2287_ = lean_box(0);
v_isShared_2288_ = v_isSharedCheck_2292_;
goto v_resetjp_2286_;
}
v_resetjp_2286_:
{
lean_object* v___x_2290_; 
if (v_isShared_2288_ == 0)
{
lean_ctor_set_tag(v___x_2287_, 1);
v___x_2290_ = v___x_2287_;
goto v_reusejp_2289_;
}
else
{
lean_object* v_reuseFailAlloc_2291_; 
v_reuseFailAlloc_2291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2291_, 0, v_a_2285_);
v___x_2290_ = v_reuseFailAlloc_2291_;
goto v_reusejp_2289_;
}
v_reusejp_2289_:
{
v___y_2208_ = v___y_2273_;
v___y_2209_ = v___y_2272_;
v___y_2210_ = v___y_2274_;
v___y_2211_ = v___y_2277_;
v___y_2212_ = v___y_2276_;
v___y_2213_ = v___y_2279_;
v___y_2214_ = v___y_2278_;
v___y_2215_ = v___y_2280_;
v___y_2216_ = v___y_2281_;
v___y_2217_ = v___y_2282_;
v___y_2218_ = v___y_2283_;
v_a_2219_ = v___x_2290_;
goto v___jp_2207_;
}
}
}
else
{
lean_object* v_a_2293_; 
v_a_2293_ = lean_ctor_get(v___y_2284_, 0);
lean_inc(v_a_2293_);
lean_dec_ref_known(v___y_2284_, 1);
v___y_2246_ = v___y_2272_;
v___y_2247_ = v___y_2273_;
v___y_2248_ = v___y_2274_;
v___y_2249_ = v___y_2276_;
v___y_2250_ = v___y_2277_;
v___y_2251_ = v___y_2275_;
v___y_2252_ = v___y_2279_;
v___y_2253_ = v___y_2278_;
v___y_2254_ = v___y_2280_;
v___y_2255_ = v___y_2281_;
v___y_2256_ = v___y_2282_;
v___y_2257_ = v___y_2283_;
v_a_2258_ = v_a_2293_;
goto v___jp_2245_;
}
}
v___jp_2295_:
{
lean_object* v___x_2311_; lean_object* v_a_2312_; lean_object* v___x_2314_; uint8_t v_isShared_2315_; uint8_t v_isSharedCheck_2348_; 
v___x_2311_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg(v___y_2301_);
v_a_2312_ = lean_ctor_get(v___x_2311_, 0);
v_isSharedCheck_2348_ = !lean_is_exclusive(v___x_2311_);
if (v_isSharedCheck_2348_ == 0)
{
v___x_2314_ = v___x_2311_;
v_isShared_2315_ = v_isSharedCheck_2348_;
goto v_resetjp_2313_;
}
else
{
lean_inc(v_a_2312_);
lean_dec(v___x_2311_);
v___x_2314_ = lean_box(0);
v_isShared_2315_ = v_isSharedCheck_2348_;
goto v_resetjp_2313_;
}
v_resetjp_2313_:
{
lean_object* v___x_2316_; uint8_t v___x_2317_; 
v___x_2316_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2317_ = l_Lean_Option_get___at___00Lean_Meta_reduceSparseCasesOn_spec__5(v___y_2308_, v___x_2316_);
if (v___x_2317_ == 0)
{
lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; uint8_t v___x_2321_; 
v___x_2318_ = lean_io_mono_nanos_now();
v___x_2319_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__9));
lean_inc(v___y_2300_);
v___x_2320_ = l_Lean_Name_append(v___x_2319_, v___y_2300_);
v___x_2321_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_2303_, v___y_2308_, v___x_2320_);
lean_dec(v___x_2320_);
if (v___x_2321_ == 0)
{
lean_object* v___x_2322_; lean_object* v___x_2323_; 
lean_del_object(v___x_2314_);
v___x_2322_ = lean_box(0);
v___x_2323_ = l_Lean_Meta_splitSparseCasesOn___lam__0(v___y_2296_, v___x_2294_, v___y_2299_, v_mvarId_2007_, v___x_2317_, v___y_2298_, v___y_2297_, v___x_2322_, v___y_2305_, v___y_2302_, v___y_2310_, v___y_2301_);
lean_dec_ref(v___y_2299_);
v___y_2272_ = v___y_2300_;
v___y_2273_ = v___y_2301_;
v___y_2274_ = v___y_2302_;
v___y_2275_ = v___y_2304_;
v___y_2276_ = v_a_2312_;
v___y_2277_ = v___y_2305_;
v___y_2278_ = v___y_2306_;
v___y_2279_ = v___y_2307_;
v___y_2280_ = v___y_2308_;
v___y_2281_ = v___y_2309_;
v___y_2282_ = v___y_2310_;
v___y_2283_ = v___x_2318_;
v___y_2284_ = v___x_2323_;
goto v___jp_2271_;
}
else
{
lean_object* v___x_2324_; lean_object* v___x_2326_; 
v___x_2324_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___closed__3, &l_Lean_Meta_splitSparseCasesOn___closed__3_once, _init_l_Lean_Meta_splitSparseCasesOn___closed__3);
lean_inc(v_mvarId_2007_);
if (v_isShared_2315_ == 0)
{
lean_ctor_set_tag(v___x_2314_, 1);
lean_ctor_set(v___x_2314_, 0, v_mvarId_2007_);
v___x_2326_ = v___x_2314_;
goto v_reusejp_2325_;
}
else
{
lean_object* v_reuseFailAlloc_2332_; 
v_reuseFailAlloc_2332_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2332_, 0, v_mvarId_2007_);
v___x_2326_ = v_reuseFailAlloc_2332_;
goto v_reusejp_2325_;
}
v_reusejp_2325_:
{
lean_object* v___x_2327_; lean_object* v___x_2328_; 
v___x_2327_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2327_, 0, v___x_2324_);
lean_ctor_set(v___x_2327_, 1, v___x_2326_);
lean_inc(v___y_2300_);
v___x_2328_ = l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0(v___y_2300_, v___x_2327_, v___y_2305_, v___y_2302_, v___y_2310_, v___y_2301_);
if (lean_obj_tag(v___x_2328_) == 0)
{
lean_object* v_a_2329_; lean_object* v___x_2330_; 
v_a_2329_ = lean_ctor_get(v___x_2328_, 0);
lean_inc(v_a_2329_);
lean_dec_ref_known(v___x_2328_, 1);
v___x_2330_ = l_Lean_Meta_splitSparseCasesOn___lam__0(v___y_2296_, v___x_2294_, v___y_2299_, v_mvarId_2007_, v___x_2317_, v___y_2298_, v___y_2297_, v_a_2329_, v___y_2305_, v___y_2302_, v___y_2310_, v___y_2301_);
lean_dec_ref(v___y_2299_);
v___y_2272_ = v___y_2300_;
v___y_2273_ = v___y_2301_;
v___y_2274_ = v___y_2302_;
v___y_2275_ = v___y_2304_;
v___y_2276_ = v_a_2312_;
v___y_2277_ = v___y_2305_;
v___y_2278_ = v___y_2306_;
v___y_2279_ = v___y_2307_;
v___y_2280_ = v___y_2308_;
v___y_2281_ = v___y_2309_;
v___y_2282_ = v___y_2310_;
v___y_2283_ = v___x_2318_;
v___y_2284_ = v___x_2330_;
goto v___jp_2271_;
}
else
{
lean_object* v_a_2331_; 
lean_dec_ref(v___y_2299_);
lean_dec(v___y_2298_);
lean_dec_ref(v___y_2296_);
lean_dec(v_mvarId_2007_);
v_a_2331_ = lean_ctor_get(v___x_2328_, 0);
lean_inc(v_a_2331_);
lean_dec_ref_known(v___x_2328_, 1);
v___y_2246_ = v___y_2300_;
v___y_2247_ = v___y_2301_;
v___y_2248_ = v___y_2302_;
v___y_2249_ = v_a_2312_;
v___y_2250_ = v___y_2305_;
v___y_2251_ = v___y_2304_;
v___y_2252_ = v___y_2307_;
v___y_2253_ = v___y_2306_;
v___y_2254_ = v___y_2308_;
v___y_2255_ = v___y_2309_;
v___y_2256_ = v___y_2310_;
v___y_2257_ = v___x_2318_;
v_a_2258_ = v_a_2331_;
goto v___jp_2245_;
}
}
}
}
else
{
lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; uint8_t v___x_2336_; 
v___x_2333_ = lean_io_get_num_heartbeats();
v___x_2334_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__9));
lean_inc(v___y_2300_);
v___x_2335_ = l_Lean_Name_append(v___x_2334_, v___y_2300_);
v___x_2336_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_2303_, v___y_2308_, v___x_2335_);
lean_dec(v___x_2335_);
if (v___x_2336_ == 0)
{
lean_object* v___x_2337_; lean_object* v___x_2338_; 
lean_del_object(v___x_2314_);
v___x_2337_ = lean_box(0);
v___x_2338_ = l_Lean_Meta_splitSparseCasesOn___lam__2(v___y_2296_, v___x_2294_, v___y_2299_, v_mvarId_2007_, v___y_2298_, v___x_2317_, v___x_2337_, v___y_2305_, v___y_2302_, v___y_2310_, v___y_2301_);
lean_dec_ref(v___y_2299_);
v___y_2185_ = v___y_2300_;
v___y_2186_ = v___y_2301_;
v___y_2187_ = v___y_2302_;
v___y_2188_ = v___y_2304_;
v___y_2189_ = v_a_2312_;
v___y_2190_ = v___y_2305_;
v___y_2191_ = v___y_2306_;
v___y_2192_ = v___y_2307_;
v___y_2193_ = v___y_2308_;
v___y_2194_ = v___y_2309_;
v___y_2195_ = v___y_2310_;
v___y_2196_ = v___x_2333_;
v___y_2197_ = v___x_2338_;
goto v___jp_2184_;
}
else
{
lean_object* v___x_2339_; lean_object* v___x_2341_; 
v___x_2339_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___closed__3, &l_Lean_Meta_splitSparseCasesOn___closed__3_once, _init_l_Lean_Meta_splitSparseCasesOn___closed__3);
lean_inc(v_mvarId_2007_);
if (v_isShared_2315_ == 0)
{
lean_ctor_set_tag(v___x_2314_, 1);
lean_ctor_set(v___x_2314_, 0, v_mvarId_2007_);
v___x_2341_ = v___x_2314_;
goto v_reusejp_2340_;
}
else
{
lean_object* v_reuseFailAlloc_2347_; 
v_reuseFailAlloc_2347_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2347_, 0, v_mvarId_2007_);
v___x_2341_ = v_reuseFailAlloc_2347_;
goto v_reusejp_2340_;
}
v_reusejp_2340_:
{
lean_object* v___x_2342_; lean_object* v___x_2343_; 
v___x_2342_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2342_, 0, v___x_2339_);
lean_ctor_set(v___x_2342_, 1, v___x_2341_);
lean_inc(v___y_2300_);
v___x_2343_ = l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0(v___y_2300_, v___x_2342_, v___y_2305_, v___y_2302_, v___y_2310_, v___y_2301_);
if (lean_obj_tag(v___x_2343_) == 0)
{
lean_object* v_a_2344_; lean_object* v___x_2345_; 
v_a_2344_ = lean_ctor_get(v___x_2343_, 0);
lean_inc(v_a_2344_);
lean_dec_ref_known(v___x_2343_, 1);
v___x_2345_ = l_Lean_Meta_splitSparseCasesOn___lam__2(v___y_2296_, v___x_2294_, v___y_2299_, v_mvarId_2007_, v___y_2298_, v___x_2317_, v_a_2344_, v___y_2305_, v___y_2302_, v___y_2310_, v___y_2301_);
lean_dec_ref(v___y_2299_);
v___y_2185_ = v___y_2300_;
v___y_2186_ = v___y_2301_;
v___y_2187_ = v___y_2302_;
v___y_2188_ = v___y_2304_;
v___y_2189_ = v_a_2312_;
v___y_2190_ = v___y_2305_;
v___y_2191_ = v___y_2306_;
v___y_2192_ = v___y_2307_;
v___y_2193_ = v___y_2308_;
v___y_2194_ = v___y_2309_;
v___y_2195_ = v___y_2310_;
v___y_2196_ = v___x_2333_;
v___y_2197_ = v___x_2345_;
goto v___jp_2184_;
}
else
{
lean_object* v_a_2346_; 
lean_dec_ref(v___y_2299_);
lean_dec(v___y_2298_);
lean_dec_ref(v___y_2296_);
lean_dec(v_mvarId_2007_);
v_a_2346_ = lean_ctor_get(v___x_2343_, 0);
lean_inc(v_a_2346_);
lean_dec_ref_known(v___x_2343_, 1);
v___y_2159_ = v___y_2300_;
v___y_2160_ = v___y_2301_;
v___y_2161_ = v___y_2302_;
v___y_2162_ = v_a_2312_;
v___y_2163_ = v___y_2305_;
v___y_2164_ = v___y_2304_;
v___y_2165_ = v___y_2307_;
v___y_2166_ = v___y_2306_;
v___y_2167_ = v___y_2308_;
v___y_2168_ = v___y_2309_;
v___y_2169_ = v___y_2310_;
v___y_2170_ = v___x_2333_;
v_a_2171_ = v_a_2346_;
goto v___jp_2158_;
}
}
}
}
}
}
v___jp_2349_:
{
lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; 
v___x_2366_ = lean_array_get(v___x_2294_, v___y_2360_, v___y_2354_);
lean_dec(v___y_2354_);
lean_dec_ref(v___y_2360_);
v___x_2367_ = l_Lean_Expr_fvarId_x21(v___x_2366_);
lean_dec(v___x_2366_);
v___x_2368_ = ((lean_object*)(l_Lean_Meta_splitSparseCasesOn___lam__0___closed__0));
v___x_2369_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2369_, 0, v___y_2358_);
v___x_2370_ = l_Lean_MVarId_cases(v_mvarId_2007_, v___x_2367_, v___x_2368_, v___y_2357_, v___x_2369_, v___y_2357_, v___y_2362_, v___y_2363_, v___y_2364_, v___y_2365_);
if (lean_obj_tag(v___x_2370_) == 0)
{
lean_object* v_a_2371_; size_t v_sz_2372_; size_t v___x_2373_; lean_object* v___x_2374_; 
v_a_2371_ = lean_ctor_get(v___x_2370_, 0);
lean_inc(v_a_2371_);
lean_dec_ref_known(v___x_2370_, 1);
v_sz_2372_ = lean_array_size(v_a_2371_);
v___x_2373_ = ((size_t)0ULL);
v___x_2374_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3(v___y_2359_, v___y_2353_, v___y_2357_, v_sz_2372_, v___x_2373_, v_a_2371_, v___y_2362_, v___y_2363_, v___y_2364_, v___y_2365_);
if (lean_obj_tag(v___x_2374_) == 0)
{
lean_dec(v___y_2351_);
return v___x_2374_;
}
else
{
lean_object* v_a_2375_; 
v_a_2375_ = lean_ctor_get(v___x_2374_, 0);
lean_inc(v_a_2375_);
v___y_2073_ = v___y_2351_;
v___y_2074_ = v___y_2350_;
v___y_2075_ = v___y_2352_;
v___y_2076_ = v___y_2356_;
v___y_2077_ = v___y_2355_;
v___y_2078_ = v___y_2361_;
v___y_2079_ = v___x_2374_;
v_a_2080_ = v_a_2375_;
goto v___jp_2072_;
}
}
else
{
lean_object* v_a_2376_; lean_object* v___x_2378_; uint8_t v_isShared_2379_; uint8_t v_isSharedCheck_2383_; 
lean_dec(v___y_2359_);
lean_dec_ref(v___y_2353_);
v_a_2376_ = lean_ctor_get(v___x_2370_, 0);
v_isSharedCheck_2383_ = !lean_is_exclusive(v___x_2370_);
if (v_isSharedCheck_2383_ == 0)
{
v___x_2378_ = v___x_2370_;
v_isShared_2379_ = v_isSharedCheck_2383_;
goto v_resetjp_2377_;
}
else
{
lean_inc(v_a_2376_);
lean_dec(v___x_2370_);
v___x_2378_ = lean_box(0);
v_isShared_2379_ = v_isSharedCheck_2383_;
goto v_resetjp_2377_;
}
v_resetjp_2377_:
{
lean_object* v___x_2381_; 
lean_inc(v_a_2376_);
if (v_isShared_2379_ == 0)
{
v___x_2381_ = v___x_2378_;
goto v_reusejp_2380_;
}
else
{
lean_object* v_reuseFailAlloc_2382_; 
v_reuseFailAlloc_2382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2382_, 0, v_a_2376_);
v___x_2381_ = v_reuseFailAlloc_2382_;
goto v_reusejp_2380_;
}
v_reusejp_2380_:
{
v___y_2073_ = v___y_2351_;
v___y_2074_ = v___y_2350_;
v___y_2075_ = v___y_2352_;
v___y_2076_ = v___y_2356_;
v___y_2077_ = v___y_2355_;
v___y_2078_ = v___y_2361_;
v___y_2079_ = v___x_2381_;
v_a_2080_ = v_a_2376_;
goto v___jp_2072_;
}
}
}
}
v___jp_2384_:
{
lean_object* v___x_2401_; uint8_t v___x_2402_; 
v___x_2401_ = lean_array_get_borrowed(v___x_2294_, v___y_2394_, v_majorPos_2389_);
v___x_2402_ = l_Lean_Expr_isFVar(v___x_2401_);
if (v___x_2402_ == 0)
{
lean_object* v___x_2403_; lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v_a_2407_; lean_object* v___x_2409_; uint8_t v_isShared_2410_; uint8_t v_isSharedCheck_2414_; 
lean_inc(v___x_2401_);
lean_dec(v___y_2395_);
lean_dec_ref(v___y_2394_);
lean_dec_ref(v_insterestingCtors_2390_);
lean_dec(v_majorPos_2389_);
lean_dec_ref(v___y_2388_);
lean_dec(v_mvarId_2007_);
v___x_2403_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2, &l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2_once, _init_l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2);
v___x_2404_ = l_Lean_indentExpr(v___x_2401_);
v___x_2405_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2405_, 0, v___x_2403_);
lean_ctor_set(v___x_2405_, 1, v___x_2404_);
v___x_2406_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_2405_, v___y_2397_, v___y_2398_, v___y_2399_, v___y_2400_);
v_a_2407_ = lean_ctor_get(v___x_2406_, 0);
v_isSharedCheck_2414_ = !lean_is_exclusive(v___x_2406_);
if (v_isSharedCheck_2414_ == 0)
{
v___x_2409_ = v___x_2406_;
v_isShared_2410_ = v_isSharedCheck_2414_;
goto v_resetjp_2408_;
}
else
{
lean_inc(v_a_2407_);
lean_dec(v___x_2406_);
v___x_2409_ = lean_box(0);
v_isShared_2410_ = v_isSharedCheck_2414_;
goto v_resetjp_2408_;
}
v_resetjp_2408_:
{
lean_object* v___x_2412_; 
lean_inc(v_a_2407_);
if (v_isShared_2410_ == 0)
{
v___x_2412_ = v___x_2409_;
goto v_reusejp_2411_;
}
else
{
lean_object* v_reuseFailAlloc_2413_; 
v_reuseFailAlloc_2413_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2413_, 0, v_a_2407_);
v___x_2412_ = v_reuseFailAlloc_2413_;
goto v_reusejp_2411_;
}
v_reusejp_2411_:
{
v___y_2073_ = v___y_2385_;
v___y_2074_ = v___y_2386_;
v___y_2075_ = v___y_2387_;
v___y_2076_ = v___y_2391_;
v___y_2077_ = v___y_2392_;
v___y_2078_ = v___y_2396_;
v___y_2079_ = v___x_2412_;
v_a_2080_ = v_a_2407_;
goto v___jp_2072_;
}
}
}
else
{
v___y_2350_ = v___y_2386_;
v___y_2351_ = v___y_2385_;
v___y_2352_ = v___y_2387_;
v___y_2353_ = v___y_2388_;
v___y_2354_ = v_majorPos_2389_;
v___y_2355_ = v___y_2392_;
v___y_2356_ = v___y_2391_;
v___y_2357_ = v___y_2393_;
v___y_2358_ = v_insterestingCtors_2390_;
v___y_2359_ = v___y_2395_;
v___y_2360_ = v___y_2394_;
v___y_2361_ = v___y_2396_;
v___y_2362_ = v___y_2397_;
v___y_2363_ = v___y_2398_;
v___y_2364_ = v___y_2399_;
v___y_2365_ = v___y_2400_;
goto v___jp_2349_;
}
}
v___jp_2415_:
{
if (lean_obj_tag(v_f_2416_) == 4)
{
lean_object* v_declName_2422_; lean_object* v___x_2423_; 
v_declName_2422_ = lean_ctor_get(v_f_2416_, 0);
lean_inc_n(v_declName_2422_, 2);
lean_dec_ref_known(v_f_2416_, 2);
v___x_2423_ = l_Lean_Meta_getSparseCasesOnInfo___redArg(v_declName_2422_, v___y_2421_);
if (lean_obj_tag(v___x_2423_) == 0)
{
lean_object* v_a_2424_; 
v_a_2424_ = lean_ctor_get(v___x_2423_, 0);
lean_inc(v_a_2424_);
lean_dec_ref_known(v___x_2423_, 1);
if (lean_obj_tag(v_a_2424_) == 1)
{
lean_object* v_toCold_2425_; lean_object* v_options_2426_; lean_object* v_val_2427_; lean_object* v___x_2429_; uint8_t v_isShared_2430_; uint8_t v_isSharedCheck_2473_; 
v_toCold_2425_ = lean_ctor_get(v___y_2420_, 0);
v_options_2426_ = lean_ctor_get(v_toCold_2425_, 2);
v_val_2427_ = lean_ctor_get(v_a_2424_, 0);
v_isSharedCheck_2473_ = !lean_is_exclusive(v_a_2424_);
if (v_isSharedCheck_2473_ == 0)
{
v___x_2429_ = v_a_2424_;
v_isShared_2430_ = v_isSharedCheck_2473_;
goto v_resetjp_2428_;
}
else
{
lean_inc(v_val_2427_);
lean_dec(v_a_2424_);
v___x_2429_ = lean_box(0);
v_isShared_2430_ = v_isSharedCheck_2473_;
goto v_resetjp_2428_;
}
v_resetjp_2428_:
{
lean_object* v_inheritedTraceOptions_2431_; uint8_t v_hasTrace_2432_; lean_object* v___x_2433_; lean_object* v___f_2434_; 
v_inheritedTraceOptions_2431_ = lean_ctor_get(v_toCold_2425_, 11);
v_hasTrace_2432_ = lean_ctor_get_uint8(v_options_2426_, sizeof(void*)*1);
v___x_2433_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__6));
v___f_2434_ = ((lean_object*)(l_Lean_Meta_splitSparseCasesOn___closed__4));
if (v_hasTrace_2432_ == 0)
{
lean_object* v_majorPos_2435_; lean_object* v_arity_2436_; lean_object* v_insterestingCtors_2437_; lean_object* v___x_2438_; uint8_t v___x_2439_; 
lean_del_object(v___x_2429_);
v_majorPos_2435_ = lean_ctor_get(v_val_2427_, 1);
lean_inc(v_majorPos_2435_);
v_arity_2436_ = lean_ctor_get(v_val_2427_, 2);
v_insterestingCtors_2437_ = lean_ctor_get(v_val_2427_, 3);
lean_inc_ref(v_insterestingCtors_2437_);
v___x_2438_ = lean_array_get_size(v_xs_2417_);
v___x_2439_ = lean_nat_dec_lt(v___x_2438_, v_arity_2436_);
if (v___x_2439_ == 0)
{
v___y_2385_ = v___x_2433_;
v___y_2386_ = v___y_2421_;
v___y_2387_ = v___y_2419_;
v___y_2388_ = v_val_2427_;
v_majorPos_2389_ = v_majorPos_2435_;
v_insterestingCtors_2390_ = v_insterestingCtors_2437_;
v___y_2391_ = v___y_2418_;
v___y_2392_ = v___f_2434_;
v___y_2393_ = v_hasTrace_2432_;
v___y_2394_ = v_xs_2417_;
v___y_2395_ = v_declName_2422_;
v___y_2396_ = v___y_2420_;
v___y_2397_ = v___y_2418_;
v___y_2398_ = v___y_2419_;
v___y_2399_ = v___y_2420_;
v___y_2400_ = v___y_2421_;
goto v___jp_2384_;
}
else
{
lean_object* v___x_2440_; lean_object* v___x_2441_; lean_object* v_a_2442_; lean_object* v___x_2444_; uint8_t v_isShared_2445_; uint8_t v_isSharedCheck_2449_; 
lean_dec_ref(v_insterestingCtors_2437_);
lean_dec(v_majorPos_2435_);
lean_dec(v_val_2427_);
lean_dec(v_declName_2422_);
lean_dec_ref(v_xs_2417_);
lean_dec(v_mvarId_2007_);
v___x_2440_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1, &l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1_once, _init_l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1);
v___x_2441_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_2440_, v___y_2418_, v___y_2419_, v___y_2420_, v___y_2421_);
v_a_2442_ = lean_ctor_get(v___x_2441_, 0);
v_isSharedCheck_2449_ = !lean_is_exclusive(v___x_2441_);
if (v_isSharedCheck_2449_ == 0)
{
v___x_2444_ = v___x_2441_;
v_isShared_2445_ = v_isSharedCheck_2449_;
goto v_resetjp_2443_;
}
else
{
lean_inc(v_a_2442_);
lean_dec(v___x_2441_);
v___x_2444_ = lean_box(0);
v_isShared_2445_ = v_isSharedCheck_2449_;
goto v_resetjp_2443_;
}
v_resetjp_2443_:
{
lean_object* v___x_2447_; 
lean_inc(v_a_2442_);
if (v_isShared_2445_ == 0)
{
v___x_2447_ = v___x_2444_;
goto v_reusejp_2446_;
}
else
{
lean_object* v_reuseFailAlloc_2448_; 
v_reuseFailAlloc_2448_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2448_, 0, v_a_2442_);
v___x_2447_ = v_reuseFailAlloc_2448_;
goto v_reusejp_2446_;
}
v_reusejp_2446_:
{
v___y_2073_ = v___x_2433_;
v___y_2074_ = v___y_2421_;
v___y_2075_ = v___y_2419_;
v___y_2076_ = v___y_2418_;
v___y_2077_ = v___f_2434_;
v___y_2078_ = v___y_2420_;
v___y_2079_ = v___x_2447_;
v_a_2080_ = v_a_2442_;
goto v___jp_2072_;
}
}
}
}
else
{
lean_object* v___x_2450_; lean_object* v___x_2451_; uint8_t v___x_2452_; 
v___x_2450_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__7));
v___x_2451_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__10, &l_Lean_Meta_reduceSparseCasesOn___closed__10_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__10);
v___x_2452_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2431_, v_options_2426_, v___x_2451_);
if (v___x_2452_ == 0)
{
lean_object* v___x_2453_; uint8_t v___x_2454_; 
v___x_2453_ = l_Lean_trace_profiler;
v___x_2454_ = l_Lean_Option_get___at___00Lean_Meta_reduceSparseCasesOn_spec__5(v_options_2426_, v___x_2453_);
if (v___x_2454_ == 0)
{
if (v___x_2452_ == 0)
{
lean_object* v___x_2455_; lean_object* v___x_2456_; 
lean_del_object(v___x_2429_);
v___x_2455_ = lean_box(0);
v___x_2456_ = l_Lean_Meta_splitSparseCasesOn___lam__3(v_val_2427_, v___x_2294_, v_xs_2417_, v_mvarId_2007_, v___x_2454_, v_declName_2422_, v_hasTrace_2432_, v___x_2455_, v___y_2418_, v___y_2419_, v___y_2420_, v___y_2421_);
lean_dec_ref(v_xs_2417_);
v___y_2064_ = v___y_2421_;
v___y_2065_ = v___x_2433_;
v___y_2066_ = v___y_2419_;
v___y_2067_ = v___f_2434_;
v___y_2068_ = v___y_2418_;
v___y_2069_ = v___y_2420_;
v___y_2070_ = v___x_2456_;
goto v___jp_2063_;
}
else
{
lean_object* v___x_2457_; lean_object* v___x_2459_; 
v___x_2457_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___closed__3, &l_Lean_Meta_splitSparseCasesOn___closed__3_once, _init_l_Lean_Meta_splitSparseCasesOn___closed__3);
lean_inc(v_mvarId_2007_);
if (v_isShared_2430_ == 0)
{
lean_ctor_set(v___x_2429_, 0, v_mvarId_2007_);
v___x_2459_ = v___x_2429_;
goto v_reusejp_2458_;
}
else
{
lean_object* v_reuseFailAlloc_2472_; 
v_reuseFailAlloc_2472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2472_, 0, v_mvarId_2007_);
v___x_2459_ = v_reuseFailAlloc_2472_;
goto v_reusejp_2458_;
}
v_reusejp_2458_:
{
lean_object* v___x_2460_; lean_object* v___x_2461_; 
v___x_2460_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2460_, 0, v___x_2457_);
lean_ctor_set(v___x_2460_, 1, v___x_2459_);
v___x_2461_ = l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0(v___x_2433_, v___x_2460_, v___y_2418_, v___y_2419_, v___y_2420_, v___y_2421_);
if (lean_obj_tag(v___x_2461_) == 0)
{
lean_object* v_a_2462_; lean_object* v___x_2463_; 
v_a_2462_ = lean_ctor_get(v___x_2461_, 0);
lean_inc(v_a_2462_);
lean_dec_ref_known(v___x_2461_, 1);
v___x_2463_ = l_Lean_Meta_splitSparseCasesOn___lam__3(v_val_2427_, v___x_2294_, v_xs_2417_, v_mvarId_2007_, v___x_2454_, v_declName_2422_, v_hasTrace_2432_, v_a_2462_, v___y_2418_, v___y_2419_, v___y_2420_, v___y_2421_);
lean_dec_ref(v_xs_2417_);
v___y_2064_ = v___y_2421_;
v___y_2065_ = v___x_2433_;
v___y_2066_ = v___y_2419_;
v___y_2067_ = v___f_2434_;
v___y_2068_ = v___y_2418_;
v___y_2069_ = v___y_2420_;
v___y_2070_ = v___x_2463_;
goto v___jp_2063_;
}
else
{
lean_object* v_a_2464_; lean_object* v___x_2466_; uint8_t v_isShared_2467_; uint8_t v_isSharedCheck_2471_; 
lean_dec(v_val_2427_);
lean_dec(v_declName_2422_);
lean_dec_ref(v_xs_2417_);
lean_dec(v_mvarId_2007_);
v_a_2464_ = lean_ctor_get(v___x_2461_, 0);
v_isSharedCheck_2471_ = !lean_is_exclusive(v___x_2461_);
if (v_isSharedCheck_2471_ == 0)
{
v___x_2466_ = v___x_2461_;
v_isShared_2467_ = v_isSharedCheck_2471_;
goto v_resetjp_2465_;
}
else
{
lean_inc(v_a_2464_);
lean_dec(v___x_2461_);
v___x_2466_ = lean_box(0);
v_isShared_2467_ = v_isSharedCheck_2471_;
goto v_resetjp_2465_;
}
v_resetjp_2465_:
{
lean_object* v___x_2469_; 
lean_inc(v_a_2464_);
if (v_isShared_2467_ == 0)
{
v___x_2469_ = v___x_2466_;
goto v_reusejp_2468_;
}
else
{
lean_object* v_reuseFailAlloc_2470_; 
v_reuseFailAlloc_2470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2470_, 0, v_a_2464_);
v___x_2469_ = v_reuseFailAlloc_2470_;
goto v_reusejp_2468_;
}
v_reusejp_2468_:
{
v___y_2014_ = v___x_2433_;
v___y_2015_ = v___y_2421_;
v___y_2016_ = v___y_2419_;
v___y_2017_ = v___y_2418_;
v___y_2018_ = v___f_2434_;
v___y_2019_ = v___y_2420_;
v___y_2020_ = v___x_2469_;
v_a_2021_ = v_a_2464_;
goto v___jp_2013_;
}
}
}
}
}
}
else
{
lean_del_object(v___x_2429_);
v___y_2296_ = v_val_2427_;
v___y_2297_ = v_hasTrace_2432_;
v___y_2298_ = v_declName_2422_;
v___y_2299_ = v_xs_2417_;
v___y_2300_ = v___x_2433_;
v___y_2301_ = v___y_2421_;
v___y_2302_ = v___y_2419_;
v___y_2303_ = v_inheritedTraceOptions_2431_;
v___y_2304_ = v___f_2434_;
v___y_2305_ = v___y_2418_;
v___y_2306_ = v_hasTrace_2432_;
v___y_2307_ = v___x_2452_;
v___y_2308_ = v_options_2426_;
v___y_2309_ = v___x_2450_;
v___y_2310_ = v___y_2420_;
goto v___jp_2295_;
}
}
else
{
lean_del_object(v___x_2429_);
v___y_2296_ = v_val_2427_;
v___y_2297_ = v_hasTrace_2432_;
v___y_2298_ = v_declName_2422_;
v___y_2299_ = v_xs_2417_;
v___y_2300_ = v___x_2433_;
v___y_2301_ = v___y_2421_;
v___y_2302_ = v___y_2419_;
v___y_2303_ = v_inheritedTraceOptions_2431_;
v___y_2304_ = v___f_2434_;
v___y_2305_ = v___y_2418_;
v___y_2306_ = v_hasTrace_2432_;
v___y_2307_ = v___x_2452_;
v___y_2308_ = v_options_2426_;
v___y_2309_ = v___x_2450_;
v___y_2310_ = v___y_2420_;
goto v___jp_2295_;
}
}
}
}
else
{
lean_object* v___x_2474_; lean_object* v___x_2475_; 
lean_dec(v_a_2424_);
lean_dec(v_declName_2422_);
lean_dec_ref(v_xs_2417_);
lean_dec(v_mvarId_2007_);
v___x_2474_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__12, &l_Lean_Meta_reduceSparseCasesOn___closed__12_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__12);
v___x_2475_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_2474_, v___y_2418_, v___y_2419_, v___y_2420_, v___y_2421_);
return v___x_2475_;
}
}
else
{
lean_object* v_a_2476_; lean_object* v___x_2478_; uint8_t v_isShared_2479_; uint8_t v_isSharedCheck_2483_; 
lean_dec(v_declName_2422_);
lean_dec_ref(v_xs_2417_);
lean_dec(v_mvarId_2007_);
v_a_2476_ = lean_ctor_get(v___x_2423_, 0);
v_isSharedCheck_2483_ = !lean_is_exclusive(v___x_2423_);
if (v_isSharedCheck_2483_ == 0)
{
v___x_2478_ = v___x_2423_;
v_isShared_2479_ = v_isSharedCheck_2483_;
goto v_resetjp_2477_;
}
else
{
lean_inc(v_a_2476_);
lean_dec(v___x_2423_);
v___x_2478_ = lean_box(0);
v_isShared_2479_ = v_isSharedCheck_2483_;
goto v_resetjp_2477_;
}
v_resetjp_2477_:
{
lean_object* v___x_2481_; 
if (v_isShared_2479_ == 0)
{
v___x_2481_ = v___x_2478_;
goto v_reusejp_2480_;
}
else
{
lean_object* v_reuseFailAlloc_2482_; 
v_reuseFailAlloc_2482_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2482_, 0, v_a_2476_);
v___x_2481_ = v_reuseFailAlloc_2482_;
goto v_reusejp_2480_;
}
v_reusejp_2480_:
{
return v___x_2481_;
}
}
}
}
else
{
lean_object* v___x_2484_; lean_object* v___x_2485_; 
lean_dec_ref(v_xs_2417_);
lean_dec_ref(v_f_2416_);
lean_dec(v_mvarId_2007_);
v___x_2484_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__14, &l_Lean_Meta_reduceSparseCasesOn___closed__14_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__14);
v___x_2485_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_2484_, v___y_2418_, v___y_2419_, v___y_2420_, v___y_2421_);
return v___x_2485_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___boxed(lean_object* v_mvarId_2515_, lean_object* v_a_2516_, lean_object* v_a_2517_, lean_object* v_a_2518_, lean_object* v_a_2519_, lean_object* v_a_2520_){
_start:
{
lean_object* v_res_2521_; 
v_res_2521_ = l_Lean_Meta_splitSparseCasesOn(v_mvarId_2515_, v_a_2516_, v_a_2517_, v_a_2518_, v_a_2519_);
lean_dec(v_a_2519_);
lean_dec_ref(v_a_2518_);
lean_dec(v_a_2517_);
lean_dec_ref(v_a_2516_);
return v_res_2521_;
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
