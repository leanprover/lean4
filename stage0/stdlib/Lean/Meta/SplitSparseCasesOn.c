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
lean_object* l_Lean_Meta_getSparseCasesOnInfo___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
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
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static const lean_closure_object l_Lean_Meta_splitSparseCasesOn___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_splitSparseCasesOn___lam__1___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Meta_reduceSparseCasesOn___closed__5_value)} };
static const lean_object* l_Lean_Meta_splitSparseCasesOn___closed__4 = (const lean_object*)&l_Lean_Meta_splitSparseCasesOn___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq(lean_object* v_goal_6_, lean_object* v_eq_7_, uint8_t v_symm_8_, lean_object* v_a_9_, lean_object* v_a_10_, lean_object* v_a_11_, lean_object* v_a_12_){
_start:
{
lean_object* v___x_14_; 
lean_inc(v_goal_6_);
v___x_14_ = l_Lean_MVarId_getType(v_goal_6_, v_a_9_, v_a_10_, v_a_11_, v_a_12_);
if (lean_ptr_tag(v___x_14_) == 0)
{
lean_object* v_a_15_; lean_object* v___x_16_; lean_object* v___x_17_; 
v_a_15_ = lean_ctor_get(v___x_14_, 0);
lean_inc(v_a_15_);
lean_dec_ref_known(v___x_14_, 1);
v___x_16_ = ((lean_object*)(l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq___closed__0));
lean_inc(v_goal_6_);
v___x_17_ = l_Lean_MVarId_rewrite(v_goal_6_, v_a_15_, v_eq_7_, v_symm_8_, v___x_16_, v_a_9_, v_a_10_, v_a_11_, v_a_12_);
if (lean_ptr_tag(v___x_17_) == 0)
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
if (!lean_is_scalar(v___x_112_))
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
else
{
uint8_t v___x_113_; 
v___x_113_ = lean_unbox(v_defValue_110_);
return v___x_113_;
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
lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_9151__overap_232_; lean_object* v___x_233_; 
v___x_230_ = lean_box(0);
v___x_231_ = l_instInhabitedOfMonad___redArg(v___x_229_, v___x_230_);
v___x_9151__overap_232_ = lean_panic_fn_borrowed(v___x_231_, v_msg_175_);
lean_dec(v___x_231_);
lean_inc(v___y_179_);
lean_inc_ref(v___y_178_);
lean_inc(v___y_177_);
lean_inc_ref(v___y_176_);
v___x_233_ = lean_apply_5(v___x_9151__overap_232_, v___y_176_, v___y_177_, v___y_178_, v___y_179_, lean_box(0));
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
v___x_269_ = lean_alloc_ctor(4, 2, 0);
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
if (lean_ptr_tag(v___x_337_) == 6)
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
if (lean_ptr_tag(v___x_347_) == 0)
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
if (!lean_is_scalar(v_a_348_))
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
else
{
lean_del_object(v___x_350_);
goto v___jp_323_;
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
v___x_327_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_327_, 0, v___x_324_);
lean_ctor_set(v___x_327_, 1, v___x_326_);
v___x_328_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__3, &l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__3_once, _init_l_Lean_getConstInfoCtor___at___00Lean_Meta_reduceSparseCasesOn_spec__0___closed__3);
v___x_329_ = lean_alloc_ctor(8, 2, 0);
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
if (lean_ptr_tag(v___x_385_) == 0)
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
if (lean_ptr_tag(v___x_432_) == 0)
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
if (lean_ptr_tag(v___x_439_) == 0)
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
if (lean_ptr_tag(v___x_452_) == 0)
{
lean_object* v_a_453_; lean_object* v___x_454_; lean_object* v___x_455_; 
v_a_453_ = lean_ctor_get(v___x_452_, 0);
lean_inc(v_a_453_);
lean_dec_ref_known(v___x_452_, 1);
v___x_454_ = l_Lean_mkRawNatLit(v_cidx_436_);
v___x_455_ = l_Lean_mkHasNotBitProof(v___x_454_, v_a_453_, v___y_426_, v___y_427_, v___y_428_, v___y_429_);
lean_dec(v_a_453_);
if (lean_ptr_tag(v___x_455_) == 0)
{
lean_object* v_a_456_; lean_object* v___x_457_; lean_object* v___x_458_; 
v_a_456_ = lean_ctor_get(v___x_455_, 0);
lean_inc(v_a_456_);
lean_dec_ref_known(v___x_455_, 1);
v___x_457_ = l_Lean_Expr_app___override(v___x_449_, v_a_456_);
v___x_458_ = l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq(v_mvarId_423_, v___x_457_, v___x_438_, v___y_426_, v___y_427_, v___y_428_, v___y_429_);
if (lean_ptr_tag(v___x_458_) == 0)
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
if (lean_ptr_tag(v___x_506_) == 0)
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
v___x_528_ = lean_alloc_ctor(8, 2, 0);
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
uint8_t v___x_12180__boxed_583_; lean_object* v_res_584_; 
v___x_12180__boxed_583_ = lean_unbox(v___x_576_);
v_res_584_ = l_Lean_Meta_reduceSparseCasesOn___lam__2(v___x_12180__boxed_583_, v___f_577_, v___y_578_, v___y_579_, v___y_580_, v___y_581_);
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
if (lean_ptr_tag(v_e_585_) == 0)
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
if (!lean_is_scalar(v___x_596_))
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
else
{
lean_inc(v_defValue_594_);
return v_defValue_594_;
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
if (lean_ptr_tag(v_x_602_) == 0)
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
v_msg_666_ = lean_alloc_ctor(10, 3, 0);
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
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__1(void){
_start:
{
lean_object* v___x_718_; lean_object* v___x_719_; 
v___x_718_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__0));
v___x_719_ = l_Lean_stringToMessageData(v___x_718_);
return v___x_719_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6(lean_object* v_cls_720_, uint8_t v_collapsed_721_, lean_object* v_tag_722_, lean_object* v_opts_723_, uint8_t v_clsEnabled_724_, lean_object* v_oldTraces_725_, lean_object* v_msg_726_, lean_object* v_resStartStop_727_, lean_object* v___y_728_, lean_object* v___y_729_, lean_object* v___y_730_, lean_object* v___y_731_){
_start:
{
lean_object* v_fst_733_; lean_object* v_snd_734_; lean_object* v___y_736_; lean_object* v___y_737_; lean_object* v_data_738_; lean_object* v_fst_749_; lean_object* v_snd_750_; lean_object* v___x_751_; uint8_t v___x_752_; lean_object* v___y_754_; lean_object* v_a_755_; uint8_t v___y_770_; double v___y_802_; 
v_fst_733_ = lean_ctor_get(v_resStartStop_727_, 0);
lean_inc(v_fst_733_);
v_snd_734_ = lean_ctor_get(v_resStartStop_727_, 1);
lean_inc(v_snd_734_);
lean_dec_ref(v_resStartStop_727_);
v_fst_749_ = lean_ctor_get(v_snd_734_, 0);
lean_inc(v_fst_749_);
v_snd_750_ = lean_ctor_get(v_snd_734_, 1);
lean_inc(v_snd_750_);
lean_dec(v_snd_734_);
v___x_751_ = l_Lean_trace_profiler;
v___x_752_ = l_Lean_Option_get___at___00Lean_Meta_reduceSparseCasesOn_spec__5(v_opts_723_, v___x_751_);
if (v___x_752_ == 0)
{
v___y_770_ = v___x_752_;
goto v___jp_769_;
}
else
{
lean_object* v___x_807_; uint8_t v___x_808_; 
v___x_807_ = l_Lean_trace_profiler_useHeartbeats;
v___x_808_ = l_Lean_Option_get___at___00Lean_Meta_reduceSparseCasesOn_spec__5(v_opts_723_, v___x_807_);
if (v___x_808_ == 0)
{
lean_object* v___x_809_; lean_object* v___x_810_; double v___x_811_; double v___x_812_; double v___x_813_; 
v___x_809_ = l_Lean_trace_profiler_threshold;
v___x_810_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__12(v_opts_723_, v___x_809_);
v___x_811_ = lean_float_of_nat(v___x_810_);
lean_dec(v___x_810_);
v___x_812_ = lean_float_of_bits(4652007308841189376ULL);
v___x_813_ = lean_float_div(v___x_811_, v___x_812_);
v___y_802_ = v___x_813_;
goto v___jp_801_;
}
else
{
lean_object* v___x_814_; lean_object* v___x_815_; double v___x_816_; 
v___x_814_ = l_Lean_trace_profiler_threshold;
v___x_815_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__12(v_opts_723_, v___x_814_);
v___x_816_ = lean_float_of_nat(v___x_815_);
lean_dec(v___x_815_);
v___y_802_ = v___x_816_;
goto v___jp_801_;
}
}
v___jp_735_:
{
lean_object* v___x_739_; 
lean_inc(v___y_736_);
v___x_739_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__9(v_oldTraces_725_, v_data_738_, v___y_736_, v___y_737_, v___y_728_, v___y_729_, v___y_730_, v___y_731_);
if (lean_ptr_tag(v___x_739_) == 0)
{
lean_object* v___x_740_; 
lean_dec_ref_known(v___x_739_, 1);
v___x_740_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10___redArg(v_fst_733_);
return v___x_740_;
}
else
{
lean_object* v_a_741_; lean_object* v___x_743_; uint8_t v_isShared_744_; uint8_t v_isSharedCheck_748_; 
lean_dec(v_fst_733_);
v_a_741_ = lean_ctor_get(v___x_739_, 0);
v_isSharedCheck_748_ = !lean_is_exclusive(v___x_739_);
if (v_isSharedCheck_748_ == 0)
{
v___x_743_ = v___x_739_;
v_isShared_744_ = v_isSharedCheck_748_;
goto v_resetjp_742_;
}
else
{
lean_inc(v_a_741_);
lean_dec(v___x_739_);
v___x_743_ = lean_box(0);
v_isShared_744_ = v_isSharedCheck_748_;
goto v_resetjp_742_;
}
v_resetjp_742_:
{
lean_object* v___x_746_; 
if (v_isShared_744_ == 0)
{
v___x_746_ = v___x_743_;
goto v_reusejp_745_;
}
else
{
lean_object* v_reuseFailAlloc_747_; 
v_reuseFailAlloc_747_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_747_, 0, v_a_741_);
v___x_746_ = v_reuseFailAlloc_747_;
goto v_reusejp_745_;
}
v_reusejp_745_:
{
return v___x_746_;
}
}
}
}
v___jp_753_:
{
uint8_t v_result_756_; lean_object* v___x_757_; lean_object* v___x_758_; double v___x_759_; lean_object* v_data_760_; 
v_result_756_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__11(v_fst_733_);
v___x_757_ = lean_box(v_result_756_);
v___x_758_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_758_, 0, v___x_757_);
v___x_759_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_722_);
lean_inc_ref(v___x_758_);
lean_inc(v_cls_720_);
v_data_760_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_760_, 0, v_cls_720_);
lean_ctor_set(v_data_760_, 1, v___x_758_);
lean_ctor_set(v_data_760_, 2, v_tag_722_);
lean_ctor_set_float(v_data_760_, sizeof(void*)*3, v___x_759_);
lean_ctor_set_float(v_data_760_, sizeof(void*)*3 + 8, v___x_759_);
lean_ctor_set_uint8(v_data_760_, sizeof(void*)*3 + 16, v_collapsed_721_);
if (v___x_752_ == 0)
{
lean_dec_ref_known(v___x_758_, 1);
lean_dec(v_snd_750_);
lean_dec(v_fst_749_);
lean_dec_ref(v_tag_722_);
lean_dec(v_cls_720_);
v___y_736_ = v___y_754_;
v___y_737_ = v_a_755_;
v_data_738_ = v_data_760_;
goto v___jp_735_;
}
else
{
lean_object* v_data_761_; double v___x_762_; double v___x_763_; 
lean_dec_ref_known(v_data_760_, 3);
v_data_761_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_761_, 0, v_cls_720_);
lean_ctor_set(v_data_761_, 1, v___x_758_);
lean_ctor_set(v_data_761_, 2, v_tag_722_);
v___x_762_ = lean_unbox_float(v_fst_749_);
lean_dec(v_fst_749_);
lean_ctor_set_float(v_data_761_, sizeof(void*)*3, v___x_762_);
v___x_763_ = lean_unbox_float(v_snd_750_);
lean_dec(v_snd_750_);
lean_ctor_set_float(v_data_761_, sizeof(void*)*3 + 8, v___x_763_);
lean_ctor_set_uint8(v_data_761_, sizeof(void*)*3 + 16, v_collapsed_721_);
v___y_736_ = v___y_754_;
v___y_737_ = v_a_755_;
v_data_738_ = v_data_761_;
goto v___jp_735_;
}
}
v___jp_764_:
{
lean_object* v_ref_765_; lean_object* v___x_766_; 
v_ref_765_ = lean_ctor_get(v___y_730_, 2);
lean_inc(v___y_731_);
lean_inc_ref(v___y_730_);
lean_inc(v___y_729_);
lean_inc_ref(v___y_728_);
lean_inc(v_fst_733_);
v___x_766_ = lean_apply_6(v_msg_726_, v_fst_733_, v___y_728_, v___y_729_, v___y_730_, v___y_731_, lean_box(0));
if (lean_ptr_tag(v___x_766_) == 0)
{
lean_object* v_a_767_; 
v_a_767_ = lean_ctor_get(v___x_766_, 0);
lean_inc(v_a_767_);
lean_dec_ref_known(v___x_766_, 1);
v___y_754_ = v_ref_765_;
v_a_755_ = v_a_767_;
goto v___jp_753_;
}
else
{
lean_object* v___x_768_; 
lean_dec_ref_known(v___x_766_, 1);
v___x_768_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___closed__1);
v___y_754_ = v_ref_765_;
v_a_755_ = v___x_768_;
goto v___jp_753_;
}
}
v___jp_769_:
{
if (v_clsEnabled_724_ == 0)
{
if (v___y_770_ == 0)
{
lean_object* v___x_771_; lean_object* v_traceState_772_; lean_object* v_env_773_; lean_object* v_nextMacroScope_774_; lean_object* v_ngen_775_; lean_object* v_auxDeclNGen_776_; lean_object* v_cache_777_; lean_object* v_recordedDeps_778_; lean_object* v_messages_779_; lean_object* v_infoState_780_; lean_object* v_snapshotTasks_781_; lean_object* v___x_783_; uint8_t v_isShared_784_; uint8_t v_isSharedCheck_800_; 
lean_dec(v_snd_750_);
lean_dec(v_fst_749_);
lean_dec_ref(v_msg_726_);
lean_dec_ref(v_tag_722_);
lean_dec(v_cls_720_);
v___x_771_ = lean_st_ref_take(v___y_731_);
v_traceState_772_ = lean_ctor_get(v___x_771_, 4);
v_env_773_ = lean_ctor_get(v___x_771_, 0);
v_nextMacroScope_774_ = lean_ctor_get(v___x_771_, 1);
v_ngen_775_ = lean_ctor_get(v___x_771_, 2);
v_auxDeclNGen_776_ = lean_ctor_get(v___x_771_, 3);
v_cache_777_ = lean_ctor_get(v___x_771_, 5);
v_recordedDeps_778_ = lean_ctor_get(v___x_771_, 6);
v_messages_779_ = lean_ctor_get(v___x_771_, 7);
v_infoState_780_ = lean_ctor_get(v___x_771_, 8);
v_snapshotTasks_781_ = lean_ctor_get(v___x_771_, 9);
v_isSharedCheck_800_ = !lean_is_exclusive(v___x_771_);
if (v_isSharedCheck_800_ == 0)
{
v___x_783_ = v___x_771_;
v_isShared_784_ = v_isSharedCheck_800_;
goto v_resetjp_782_;
}
else
{
lean_inc(v_snapshotTasks_781_);
lean_inc(v_infoState_780_);
lean_inc(v_messages_779_);
lean_inc(v_recordedDeps_778_);
lean_inc(v_cache_777_);
lean_inc(v_traceState_772_);
lean_inc(v_auxDeclNGen_776_);
lean_inc(v_ngen_775_);
lean_inc(v_nextMacroScope_774_);
lean_inc(v_env_773_);
lean_dec(v___x_771_);
v___x_783_ = lean_box(0);
v_isShared_784_ = v_isSharedCheck_800_;
goto v_resetjp_782_;
}
v_resetjp_782_:
{
uint64_t v_tid_785_; lean_object* v_traces_786_; lean_object* v___x_788_; uint8_t v_isShared_789_; uint8_t v_isSharedCheck_799_; 
v_tid_785_ = lean_ctor_get_uint64(v_traceState_772_, sizeof(void*)*1);
v_traces_786_ = lean_ctor_get(v_traceState_772_, 0);
v_isSharedCheck_799_ = !lean_is_exclusive(v_traceState_772_);
if (v_isSharedCheck_799_ == 0)
{
v___x_788_ = v_traceState_772_;
v_isShared_789_ = v_isSharedCheck_799_;
goto v_resetjp_787_;
}
else
{
lean_inc(v_traces_786_);
lean_dec(v_traceState_772_);
v___x_788_ = lean_box(0);
v_isShared_789_ = v_isSharedCheck_799_;
goto v_resetjp_787_;
}
v_resetjp_787_:
{
lean_object* v___x_790_; lean_object* v___x_792_; 
v___x_790_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_725_, v_traces_786_);
lean_dec_ref(v_traces_786_);
if (v_isShared_789_ == 0)
{
lean_ctor_set(v___x_788_, 0, v___x_790_);
v___x_792_ = v___x_788_;
goto v_reusejp_791_;
}
else
{
lean_object* v_reuseFailAlloc_798_; 
v_reuseFailAlloc_798_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_798_, 0, v___x_790_);
lean_ctor_set_uint64(v_reuseFailAlloc_798_, sizeof(void*)*1, v_tid_785_);
v___x_792_ = v_reuseFailAlloc_798_;
goto v_reusejp_791_;
}
v_reusejp_791_:
{
lean_object* v___x_794_; 
if (v_isShared_784_ == 0)
{
lean_ctor_set(v___x_783_, 4, v___x_792_);
v___x_794_ = v___x_783_;
goto v_reusejp_793_;
}
else
{
lean_object* v_reuseFailAlloc_797_; 
v_reuseFailAlloc_797_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_797_, 0, v_env_773_);
lean_ctor_set(v_reuseFailAlloc_797_, 1, v_nextMacroScope_774_);
lean_ctor_set(v_reuseFailAlloc_797_, 2, v_ngen_775_);
lean_ctor_set(v_reuseFailAlloc_797_, 3, v_auxDeclNGen_776_);
lean_ctor_set(v_reuseFailAlloc_797_, 4, v___x_792_);
lean_ctor_set(v_reuseFailAlloc_797_, 5, v_cache_777_);
lean_ctor_set(v_reuseFailAlloc_797_, 6, v_recordedDeps_778_);
lean_ctor_set(v_reuseFailAlloc_797_, 7, v_messages_779_);
lean_ctor_set(v_reuseFailAlloc_797_, 8, v_infoState_780_);
lean_ctor_set(v_reuseFailAlloc_797_, 9, v_snapshotTasks_781_);
v___x_794_ = v_reuseFailAlloc_797_;
goto v_reusejp_793_;
}
v_reusejp_793_:
{
lean_object* v___x_795_; lean_object* v___x_796_; 
v___x_795_ = lean_st_ref_put(v___y_731_, v___x_794_);
v___x_796_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10___redArg(v_fst_733_);
return v___x_796_;
}
}
}
}
}
else
{
goto v___jp_764_;
}
}
else
{
goto v___jp_764_;
}
}
v___jp_801_:
{
double v___x_803_; double v___x_804_; double v___x_805_; uint8_t v___x_806_; 
v___x_803_ = lean_unbox_float(v_snd_750_);
v___x_804_ = lean_unbox_float(v_fst_749_);
v___x_805_ = lean_float_sub(v___x_803_, v___x_804_);
v___x_806_ = lean_float_decLt(v___y_802_, v___x_805_);
v___y_770_ = v___x_806_;
goto v___jp_769_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6___boxed(lean_object* v_cls_817_, lean_object* v_collapsed_818_, lean_object* v_tag_819_, lean_object* v_opts_820_, lean_object* v_clsEnabled_821_, lean_object* v_oldTraces_822_, lean_object* v_msg_823_, lean_object* v_resStartStop_824_, lean_object* v___y_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_){
_start:
{
uint8_t v_collapsed_boxed_830_; uint8_t v_clsEnabled_boxed_831_; lean_object* v_res_832_; 
v_collapsed_boxed_830_ = lean_unbox(v_collapsed_818_);
v_clsEnabled_boxed_831_ = lean_unbox(v_clsEnabled_821_);
v_res_832_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6(v_cls_817_, v_collapsed_boxed_830_, v_tag_819_, v_opts_820_, v_clsEnabled_boxed_831_, v_oldTraces_822_, v_msg_823_, v_resStartStop_824_, v___y_825_, v___y_826_, v___y_827_, v___y_828_);
lean_dec(v___y_828_);
lean_dec_ref(v___y_827_);
lean_dec(v___y_826_);
lean_dec_ref(v___y_825_);
lean_dec_ref(v_opts_820_);
return v_res_832_;
}
}
static lean_object* _init_l_Lean_Meta_reduceSparseCasesOn___closed__9(void){
_start:
{
lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; 
v___x_846_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__5));
v___x_847_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__8));
v___x_848_ = l_Lean_Name_append(v___x_847_, v___x_846_);
return v___x_848_;
}
}
static lean_object* _init_l_Lean_Meta_reduceSparseCasesOn___closed__11(void){
_start:
{
lean_object* v___x_850_; lean_object* v___x_851_; 
v___x_850_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__10));
v___x_851_ = l_Lean_stringToMessageData(v___x_850_);
return v___x_851_;
}
}
static lean_object* _init_l_Lean_Meta_reduceSparseCasesOn___closed__13(void){
_start:
{
lean_object* v___x_853_; lean_object* v___x_854_; 
v___x_853_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__12));
v___x_854_ = l_Lean_stringToMessageData(v___x_853_);
return v___x_854_;
}
}
static lean_object* _init_l_Lean_Meta_reduceSparseCasesOn___closed__15(void){
_start:
{
lean_object* v___x_856_; lean_object* v___x_857_; 
v___x_856_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__14));
v___x_857_ = l_Lean_stringToMessageData(v___x_856_);
return v___x_857_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_reduceSparseCasesOn(lean_object* v_mvarId_858_, lean_object* v_a_859_, lean_object* v_a_860_, lean_object* v_a_861_, lean_object* v_a_862_){
_start:
{
lean_object* v___f_864_; lean_object* v___f_865_; lean_object* v___y_867_; uint8_t v___y_868_; uint8_t v___y_869_; lean_object* v___y_870_; lean_object* v___y_871_; lean_object* v___y_872_; lean_object* v___y_873_; lean_object* v___y_874_; lean_object* v___y_875_; lean_object* v___y_876_; lean_object* v___y_877_; lean_object* v_a_878_; lean_object* v___y_888_; uint8_t v___y_889_; uint8_t v___y_890_; lean_object* v___y_891_; lean_object* v___y_892_; lean_object* v___y_893_; lean_object* v___y_894_; lean_object* v___y_895_; lean_object* v___y_896_; lean_object* v___y_897_; lean_object* v___y_898_; lean_object* v_a_899_; lean_object* v___y_912_; uint8_t v___y_913_; uint8_t v___y_914_; lean_object* v___y_915_; lean_object* v___y_916_; lean_object* v___y_917_; lean_object* v___y_918_; lean_object* v___y_919_; lean_object* v___y_920_; lean_object* v___y_921_; lean_object* v___x_962_; lean_object* v___x_963_; 
v___f_864_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__0));
v___f_865_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__1));
v___x_962_ = l_Lean_instInhabitedExpr;
lean_inc(v_mvarId_858_);
v___x_963_ = l_Lean_MVarId_getType(v_mvarId_858_, v_a_859_, v_a_860_, v_a_861_, v_a_862_);
if (lean_ptr_tag(v___x_963_) == 0)
{
lean_object* v_a_964_; lean_object* v___x_965_; 
v_a_964_ = lean_ctor_get(v___x_963_, 0);
lean_inc(v_a_964_);
lean_dec_ref_known(v___x_963_, 1);
v___x_965_ = l_Lean_Meta_matchEqHEqLHS_x3f(v_a_964_, v_a_859_, v_a_860_, v_a_861_, v_a_862_);
if (lean_ptr_tag(v___x_965_) == 0)
{
lean_object* v_a_966_; 
v_a_966_ = lean_ctor_get(v___x_965_, 0);
lean_inc(v_a_966_);
lean_dec_ref_known(v___x_965_, 1);
if (lean_obj_tag(v_a_966_) == 1)
{
lean_object* v_val_967_; lean_object* v_snd_968_; lean_object* v_f_970_; lean_object* v_xs_971_; lean_object* v___y_972_; lean_object* v___y_973_; lean_object* v___y_974_; lean_object* v___y_975_; lean_object* v___x_1012_; uint8_t v___x_1013_; 
v_val_967_ = lean_ctor_get(v_a_966_, 0);
lean_inc(v_val_967_);
lean_dec_ref_known(v_a_966_, 1);
v_snd_968_ = lean_ctor_get(v_val_967_, 1);
lean_inc(v_snd_968_);
lean_dec(v_val_967_);
v___x_1012_ = l_Lean_Expr_getAppFn(v_snd_968_);
v___x_1013_ = l_Lean_Expr_isApp(v_snd_968_);
if (v___x_1013_ == 0)
{
lean_object* v___x_1014_; 
v___x_1014_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__0));
v_f_970_ = v___x_1012_;
v_xs_971_ = v___x_1014_;
v___y_972_ = v_a_859_;
v___y_973_ = v_a_860_;
v___y_974_ = v_a_861_;
v___y_975_ = v_a_862_;
goto v___jp_969_;
}
else
{
lean_object* v___x_1015_; lean_object* v___x_1016_; 
v___x_1015_ = l_Lean_Expr_getAppNumArgs(v_snd_968_);
v___x_1016_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1015_, v_snd_968_);
lean_dec(v___x_1015_);
v_f_970_ = v___x_1012_;
v_xs_971_ = v___x_1016_;
v___y_972_ = v_a_859_;
v___y_973_ = v_a_860_;
v___y_974_ = v_a_861_;
v___y_975_ = v_a_862_;
goto v___jp_969_;
}
v___jp_969_:
{
if (lean_ptr_tag(v_f_970_) == 4)
{
lean_object* v_declName_976_; lean_object* v___x_977_; 
v_declName_976_ = lean_ctor_get(v_f_970_, 0);
lean_inc_n(v_declName_976_, 2);
lean_dec_ref_known(v_f_970_, 2);
v___x_977_ = l_Lean_Meta_getSparseCasesOnInfo___redArg(v_declName_976_, v___y_975_);
if (lean_ptr_tag(v___x_977_) == 0)
{
lean_object* v_a_978_; 
v_a_978_ = lean_ctor_get(v___x_977_, 0);
lean_inc(v_a_978_);
lean_dec_ref_known(v___x_977_, 1);
if (lean_obj_tag(v_a_978_) == 1)
{
lean_object* v_val_979_; lean_object* v_toCold_980_; lean_object* v_options_981_; lean_object* v_majorPos_982_; lean_object* v_arity_983_; lean_object* v_insterestingCtors_984_; lean_object* v_inheritedTraceOptions_985_; uint8_t v_hasTrace_986_; lean_object* v___f_987_; lean_object* v___x_988_; uint8_t v___x_989_; lean_object* v___x_990_; lean_object* v___y_991_; 
v_val_979_ = lean_ctor_get(v_a_978_, 0);
lean_inc(v_val_979_);
lean_dec_ref_known(v_a_978_, 1);
v_toCold_980_ = lean_ctor_get(v___y_974_, 0);
v_options_981_ = lean_ctor_get(v_toCold_980_, 2);
v_majorPos_982_ = lean_ctor_get(v_val_979_, 1);
lean_inc(v_majorPos_982_);
v_arity_983_ = lean_ctor_get(v_val_979_, 2);
lean_inc_n(v_arity_983_, 2);
v_insterestingCtors_984_ = lean_ctor_get(v_val_979_, 3);
lean_inc_ref(v_insterestingCtors_984_);
lean_dec(v_val_979_);
v_inheritedTraceOptions_985_ = lean_ctor_get(v_toCold_980_, 11);
v_hasTrace_986_ = lean_ctor_get_uint8(v_options_981_, sizeof(void*)*1);
lean_inc_ref(v_xs_971_);
v___f_987_ = lean_alloc_closure((void*)(l_Lean_Meta_reduceSparseCasesOn___lam__1___boxed), 15, 9);
lean_closure_set(v___f_987_, 0, v___x_962_);
lean_closure_set(v___f_987_, 1, v_xs_971_);
lean_closure_set(v___f_987_, 2, v_majorPos_982_);
lean_closure_set(v___f_987_, 3, v_insterestingCtors_984_);
lean_closure_set(v___f_987_, 4, v_declName_976_);
lean_closure_set(v___f_987_, 5, v_snd_968_);
lean_closure_set(v___f_987_, 6, v_arity_983_);
lean_closure_set(v___f_987_, 7, v_mvarId_858_);
lean_closure_set(v___f_987_, 8, v___f_864_);
v___x_988_ = lean_array_get_size(v_xs_971_);
lean_dec_ref(v_xs_971_);
v___x_989_ = lean_nat_dec_lt(v___x_988_, v_arity_983_);
lean_dec(v_arity_983_);
v___x_990_ = lean_box(v___x_989_);
lean_inc_ref(v___f_987_);
v___y_991_ = lean_alloc_closure((void*)(l_Lean_Meta_reduceSparseCasesOn___lam__2___boxed), 7, 2);
lean_closure_set(v___y_991_, 0, v___x_990_);
lean_closure_set(v___y_991_, 1, v___f_987_);
if (v_hasTrace_986_ == 0)
{
lean_object* v___x_992_; 
lean_dec_ref(v___y_991_);
v___x_992_ = l_Lean_Meta_reduceSparseCasesOn___lam__2(v___x_989_, v___f_987_, v___y_972_, v___y_973_, v___y_974_, v___y_975_);
return v___x_992_;
}
else
{
lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; uint8_t v___x_996_; 
v___x_993_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__5));
v___x_994_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__6));
v___x_995_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__9, &l_Lean_Meta_reduceSparseCasesOn___closed__9_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__9);
v___x_996_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_985_, v_options_981_, v___x_995_);
if (v___x_996_ == 0)
{
lean_object* v___x_997_; uint8_t v___x_998_; 
v___x_997_ = l_Lean_trace_profiler;
v___x_998_ = l_Lean_Option_get___at___00Lean_Meta_reduceSparseCasesOn_spec__5(v_options_981_, v___x_997_);
if (v___x_998_ == 0)
{
lean_object* v___x_999_; 
lean_dec_ref(v___y_991_);
v___x_999_ = l_Lean_Meta_reduceSparseCasesOn___lam__2(v___x_989_, v___f_987_, v___y_972_, v___y_973_, v___y_974_, v___y_975_);
return v___x_999_;
}
else
{
lean_dec_ref(v___f_987_);
v___y_912_ = v___y_972_;
v___y_913_ = v_hasTrace_986_;
v___y_914_ = v___x_996_;
v___y_915_ = v___y_973_;
v___y_916_ = v___x_993_;
v___y_917_ = v___y_974_;
v___y_918_ = v___y_991_;
v___y_919_ = v___x_994_;
v___y_920_ = v_options_981_;
v___y_921_ = v___y_975_;
goto v___jp_911_;
}
}
else
{
lean_dec_ref(v___f_987_);
v___y_912_ = v___y_972_;
v___y_913_ = v_hasTrace_986_;
v___y_914_ = v___x_996_;
v___y_915_ = v___y_973_;
v___y_916_ = v___x_993_;
v___y_917_ = v___y_974_;
v___y_918_ = v___y_991_;
v___y_919_ = v___x_994_;
v___y_920_ = v_options_981_;
v___y_921_ = v___y_975_;
goto v___jp_911_;
}
}
}
else
{
lean_object* v___x_1000_; lean_object* v___x_1001_; 
lean_dec(v_a_978_);
lean_dec(v_declName_976_);
lean_dec_ref(v_xs_971_);
lean_dec(v_snd_968_);
lean_dec(v_mvarId_858_);
v___x_1000_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__11, &l_Lean_Meta_reduceSparseCasesOn___closed__11_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__11);
v___x_1001_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1000_, v___y_972_, v___y_973_, v___y_974_, v___y_975_);
return v___x_1001_;
}
}
else
{
lean_object* v_a_1002_; lean_object* v___x_1004_; uint8_t v_isShared_1005_; uint8_t v_isSharedCheck_1009_; 
lean_dec(v_declName_976_);
lean_dec_ref(v_xs_971_);
lean_dec(v_snd_968_);
lean_dec(v_mvarId_858_);
v_a_1002_ = lean_ctor_get(v___x_977_, 0);
v_isSharedCheck_1009_ = !lean_is_exclusive(v___x_977_);
if (v_isSharedCheck_1009_ == 0)
{
v___x_1004_ = v___x_977_;
v_isShared_1005_ = v_isSharedCheck_1009_;
goto v_resetjp_1003_;
}
else
{
lean_inc(v_a_1002_);
lean_dec(v___x_977_);
v___x_1004_ = lean_box(0);
v_isShared_1005_ = v_isSharedCheck_1009_;
goto v_resetjp_1003_;
}
v_resetjp_1003_:
{
lean_object* v___x_1007_; 
if (v_isShared_1005_ == 0)
{
v___x_1007_ = v___x_1004_;
goto v_reusejp_1006_;
}
else
{
lean_object* v_reuseFailAlloc_1008_; 
v_reuseFailAlloc_1008_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1008_, 0, v_a_1002_);
v___x_1007_ = v_reuseFailAlloc_1008_;
goto v_reusejp_1006_;
}
v_reusejp_1006_:
{
return v___x_1007_;
}
}
}
}
else
{
lean_object* v___x_1010_; lean_object* v___x_1011_; 
lean_dec_ref(v_xs_971_);
lean_dec_ref(v_f_970_);
lean_dec(v_snd_968_);
lean_dec(v_mvarId_858_);
v___x_1010_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__13, &l_Lean_Meta_reduceSparseCasesOn___closed__13_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__13);
v___x_1011_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1010_, v___y_972_, v___y_973_, v___y_974_, v___y_975_);
return v___x_1011_;
}
}
}
else
{
lean_object* v___x_1017_; lean_object* v___x_1018_; 
lean_dec(v_a_966_);
lean_dec(v_mvarId_858_);
v___x_1017_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__15, &l_Lean_Meta_reduceSparseCasesOn___closed__15_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__15);
v___x_1018_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1017_, v_a_859_, v_a_860_, v_a_861_, v_a_862_);
return v___x_1018_;
}
}
else
{
lean_object* v_a_1019_; lean_object* v___x_1021_; uint8_t v_isShared_1022_; uint8_t v_isSharedCheck_1026_; 
lean_dec(v_mvarId_858_);
v_a_1019_ = lean_ctor_get(v___x_965_, 0);
v_isSharedCheck_1026_ = !lean_is_exclusive(v___x_965_);
if (v_isSharedCheck_1026_ == 0)
{
v___x_1021_ = v___x_965_;
v_isShared_1022_ = v_isSharedCheck_1026_;
goto v_resetjp_1020_;
}
else
{
lean_inc(v_a_1019_);
lean_dec(v___x_965_);
v___x_1021_ = lean_box(0);
v_isShared_1022_ = v_isSharedCheck_1026_;
goto v_resetjp_1020_;
}
v_resetjp_1020_:
{
lean_object* v___x_1024_; 
if (v_isShared_1022_ == 0)
{
v___x_1024_ = v___x_1021_;
goto v_reusejp_1023_;
}
else
{
lean_object* v_reuseFailAlloc_1025_; 
v_reuseFailAlloc_1025_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1025_, 0, v_a_1019_);
v___x_1024_ = v_reuseFailAlloc_1025_;
goto v_reusejp_1023_;
}
v_reusejp_1023_:
{
return v___x_1024_;
}
}
}
}
else
{
lean_object* v_a_1027_; lean_object* v___x_1029_; uint8_t v_isShared_1030_; uint8_t v_isSharedCheck_1034_; 
lean_dec(v_mvarId_858_);
v_a_1027_ = lean_ctor_get(v___x_963_, 0);
v_isSharedCheck_1034_ = !lean_is_exclusive(v___x_963_);
if (v_isSharedCheck_1034_ == 0)
{
v___x_1029_ = v___x_963_;
v_isShared_1030_ = v_isSharedCheck_1034_;
goto v_resetjp_1028_;
}
else
{
lean_inc(v_a_1027_);
lean_dec(v___x_963_);
v___x_1029_ = lean_box(0);
v_isShared_1030_ = v_isSharedCheck_1034_;
goto v_resetjp_1028_;
}
v_resetjp_1028_:
{
lean_object* v___x_1032_; 
if (v_isShared_1030_ == 0)
{
v___x_1032_ = v___x_1029_;
goto v_reusejp_1031_;
}
else
{
lean_object* v_reuseFailAlloc_1033_; 
v_reuseFailAlloc_1033_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1033_, 0, v_a_1027_);
v___x_1032_ = v_reuseFailAlloc_1033_;
goto v_reusejp_1031_;
}
v_reusejp_1031_:
{
return v___x_1032_;
}
}
}
v___jp_866_:
{
lean_object* v___x_879_; double v___x_880_; double v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; 
v___x_879_ = lean_io_get_num_heartbeats();
v___x_880_ = lean_float_of_nat(v___y_876_);
lean_dec(v___y_876_);
v___x_881_ = lean_float_of_nat(v___x_879_);
lean_dec(v___x_879_);
v___x_882_ = lean_box_float(v___x_880_);
v___x_883_ = lean_box_float(v___x_881_);
v___x_884_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_884_, 0, v___x_882_);
lean_ctor_set(v___x_884_, 1, v___x_883_);
v___x_885_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_885_, 0, v_a_878_);
lean_ctor_set(v___x_885_, 1, v___x_884_);
lean_inc_ref(v___y_874_);
lean_inc(v___y_871_);
v___x_886_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6(v___y_871_, v___y_869_, v___y_874_, v___y_875_, v___y_868_, v___y_873_, v___f_865_, v___x_885_, v___y_867_, v___y_870_, v___y_872_, v___y_877_);
return v___x_886_;
}
v___jp_887_:
{
lean_object* v___x_900_; double v___x_901_; double v___x_902_; double v___x_903_; double v___x_904_; double v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; 
v___x_900_ = lean_io_mono_nanos_now();
v___x_901_ = lean_float_of_nat(v___y_898_);
lean_dec(v___y_898_);
v___x_902_ = lean_float_of_bits(4741671816366391296ULL);
v___x_903_ = lean_float_div(v___x_901_, v___x_902_);
v___x_904_ = lean_float_of_nat(v___x_900_);
lean_dec(v___x_900_);
v___x_905_ = lean_float_div(v___x_904_, v___x_902_);
v___x_906_ = lean_box_float(v___x_903_);
v___x_907_ = lean_box_float(v___x_905_);
v___x_908_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_908_, 0, v___x_906_);
lean_ctor_set(v___x_908_, 1, v___x_907_);
v___x_909_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_909_, 0, v_a_899_);
lean_ctor_set(v___x_909_, 1, v___x_908_);
lean_inc_ref(v___y_895_);
lean_inc(v___y_892_);
v___x_910_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6(v___y_892_, v___y_890_, v___y_895_, v___y_896_, v___y_889_, v___y_894_, v___f_865_, v___x_909_, v___y_888_, v___y_891_, v___y_893_, v___y_897_);
return v___x_910_;
}
v___jp_911_:
{
lean_object* v___x_922_; lean_object* v_a_923_; lean_object* v___x_924_; uint8_t v___x_925_; 
v___x_922_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg(v___y_921_);
v_a_923_ = lean_ctor_get(v___x_922_, 0);
lean_inc(v_a_923_);
lean_dec_ref(v___x_922_);
v___x_924_ = l_Lean_trace_profiler_useHeartbeats;
v___x_925_ = l_Lean_Option_get___at___00Lean_Meta_reduceSparseCasesOn_spec__5(v___y_920_, v___x_924_);
if (v___x_925_ == 0)
{
lean_object* v___x_926_; lean_object* v___x_927_; 
v___x_926_ = lean_io_mono_nanos_now();
lean_inc(v___y_921_);
lean_inc_ref(v___y_917_);
lean_inc(v___y_915_);
lean_inc_ref(v___y_912_);
v___x_927_ = lean_apply_5(v___y_918_, v___y_912_, v___y_915_, v___y_917_, v___y_921_, lean_box(0));
if (lean_ptr_tag(v___x_927_) == 0)
{
lean_object* v_a_928_; lean_object* v___x_930_; uint8_t v_isShared_931_; uint8_t v_isSharedCheck_935_; 
v_a_928_ = lean_ctor_get(v___x_927_, 0);
v_isSharedCheck_935_ = !lean_is_exclusive(v___x_927_);
if (v_isSharedCheck_935_ == 0)
{
v___x_930_ = v___x_927_;
v_isShared_931_ = v_isSharedCheck_935_;
goto v_resetjp_929_;
}
else
{
lean_inc(v_a_928_);
lean_dec(v___x_927_);
v___x_930_ = lean_box(0);
v_isShared_931_ = v_isSharedCheck_935_;
goto v_resetjp_929_;
}
v_resetjp_929_:
{
lean_object* v___x_933_; 
if (v_isShared_931_ == 0)
{
lean_ctor_set_tag(v___x_930_, 1);
v___x_933_ = v___x_930_;
goto v_reusejp_932_;
}
else
{
lean_object* v_reuseFailAlloc_934_; 
v_reuseFailAlloc_934_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_934_, 0, v_a_928_);
v___x_933_ = v_reuseFailAlloc_934_;
goto v_reusejp_932_;
}
v_reusejp_932_:
{
v___y_888_ = v___y_912_;
v___y_889_ = v___y_914_;
v___y_890_ = v___y_913_;
v___y_891_ = v___y_915_;
v___y_892_ = v___y_916_;
v___y_893_ = v___y_917_;
v___y_894_ = v_a_923_;
v___y_895_ = v___y_919_;
v___y_896_ = v___y_920_;
v___y_897_ = v___y_921_;
v___y_898_ = v___x_926_;
v_a_899_ = v___x_933_;
goto v___jp_887_;
}
}
}
else
{
lean_object* v_a_936_; lean_object* v___x_938_; uint8_t v_isShared_939_; uint8_t v_isSharedCheck_943_; 
v_a_936_ = lean_ctor_get(v___x_927_, 0);
v_isSharedCheck_943_ = !lean_is_exclusive(v___x_927_);
if (v_isSharedCheck_943_ == 0)
{
v___x_938_ = v___x_927_;
v_isShared_939_ = v_isSharedCheck_943_;
goto v_resetjp_937_;
}
else
{
lean_inc(v_a_936_);
lean_dec(v___x_927_);
v___x_938_ = lean_box(0);
v_isShared_939_ = v_isSharedCheck_943_;
goto v_resetjp_937_;
}
v_resetjp_937_:
{
lean_object* v___x_941_; 
if (v_isShared_939_ == 0)
{
lean_ctor_set_tag(v___x_938_, 0);
v___x_941_ = v___x_938_;
goto v_reusejp_940_;
}
else
{
lean_object* v_reuseFailAlloc_942_; 
v_reuseFailAlloc_942_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_942_, 0, v_a_936_);
v___x_941_ = v_reuseFailAlloc_942_;
goto v_reusejp_940_;
}
v_reusejp_940_:
{
v___y_888_ = v___y_912_;
v___y_889_ = v___y_914_;
v___y_890_ = v___y_913_;
v___y_891_ = v___y_915_;
v___y_892_ = v___y_916_;
v___y_893_ = v___y_917_;
v___y_894_ = v_a_923_;
v___y_895_ = v___y_919_;
v___y_896_ = v___y_920_;
v___y_897_ = v___y_921_;
v___y_898_ = v___x_926_;
v_a_899_ = v___x_941_;
goto v___jp_887_;
}
}
}
}
else
{
lean_object* v___x_944_; lean_object* v___x_945_; 
v___x_944_ = lean_io_get_num_heartbeats();
lean_inc(v___y_921_);
lean_inc_ref(v___y_917_);
lean_inc(v___y_915_);
lean_inc_ref(v___y_912_);
v___x_945_ = lean_apply_5(v___y_918_, v___y_912_, v___y_915_, v___y_917_, v___y_921_, lean_box(0));
if (lean_ptr_tag(v___x_945_) == 0)
{
lean_object* v_a_946_; lean_object* v___x_948_; uint8_t v_isShared_949_; uint8_t v_isSharedCheck_953_; 
v_a_946_ = lean_ctor_get(v___x_945_, 0);
v_isSharedCheck_953_ = !lean_is_exclusive(v___x_945_);
if (v_isSharedCheck_953_ == 0)
{
v___x_948_ = v___x_945_;
v_isShared_949_ = v_isSharedCheck_953_;
goto v_resetjp_947_;
}
else
{
lean_inc(v_a_946_);
lean_dec(v___x_945_);
v___x_948_ = lean_box(0);
v_isShared_949_ = v_isSharedCheck_953_;
goto v_resetjp_947_;
}
v_resetjp_947_:
{
lean_object* v___x_951_; 
if (v_isShared_949_ == 0)
{
lean_ctor_set_tag(v___x_948_, 1);
v___x_951_ = v___x_948_;
goto v_reusejp_950_;
}
else
{
lean_object* v_reuseFailAlloc_952_; 
v_reuseFailAlloc_952_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_952_, 0, v_a_946_);
v___x_951_ = v_reuseFailAlloc_952_;
goto v_reusejp_950_;
}
v_reusejp_950_:
{
v___y_867_ = v___y_912_;
v___y_868_ = v___y_914_;
v___y_869_ = v___y_913_;
v___y_870_ = v___y_915_;
v___y_871_ = v___y_916_;
v___y_872_ = v___y_917_;
v___y_873_ = v_a_923_;
v___y_874_ = v___y_919_;
v___y_875_ = v___y_920_;
v___y_876_ = v___x_944_;
v___y_877_ = v___y_921_;
v_a_878_ = v___x_951_;
goto v___jp_866_;
}
}
}
else
{
lean_object* v_a_954_; lean_object* v___x_956_; uint8_t v_isShared_957_; uint8_t v_isSharedCheck_961_; 
v_a_954_ = lean_ctor_get(v___x_945_, 0);
v_isSharedCheck_961_ = !lean_is_exclusive(v___x_945_);
if (v_isSharedCheck_961_ == 0)
{
v___x_956_ = v___x_945_;
v_isShared_957_ = v_isSharedCheck_961_;
goto v_resetjp_955_;
}
else
{
lean_inc(v_a_954_);
lean_dec(v___x_945_);
v___x_956_ = lean_box(0);
v_isShared_957_ = v_isSharedCheck_961_;
goto v_resetjp_955_;
}
v_resetjp_955_:
{
lean_object* v___x_959_; 
if (v_isShared_957_ == 0)
{
lean_ctor_set_tag(v___x_956_, 0);
v___x_959_ = v___x_956_;
goto v_reusejp_958_;
}
else
{
lean_object* v_reuseFailAlloc_960_; 
v_reuseFailAlloc_960_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_960_, 0, v_a_954_);
v___x_959_ = v_reuseFailAlloc_960_;
goto v_reusejp_958_;
}
v_reusejp_958_:
{
v___y_867_ = v___y_912_;
v___y_868_ = v___y_914_;
v___y_869_ = v___y_913_;
v___y_870_ = v___y_915_;
v___y_871_ = v___y_916_;
v___y_872_ = v___y_917_;
v___y_873_ = v_a_923_;
v___y_874_ = v___y_919_;
v___y_875_ = v___y_920_;
v___y_876_ = v___x_944_;
v___y_877_ = v___y_921_;
v_a_878_ = v___x_959_;
goto v___jp_866_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_reduceSparseCasesOn___boxed(lean_object* v_mvarId_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_, lean_object* v_a_1038_, lean_object* v_a_1039_, lean_object* v_a_1040_){
_start:
{
lean_object* v_res_1041_; 
v_res_1041_ = l_Lean_Meta_reduceSparseCasesOn(v_mvarId_1035_, v_a_1036_, v_a_1037_, v_a_1038_, v_a_1039_);
lean_dec(v_a_1039_);
lean_dec_ref(v_a_1038_);
lean_dec(v_a_1037_);
lean_dec_ref(v_a_1036_);
return v_res_1041_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3(lean_object* v_00_u03b1_1042_, lean_object* v_msg_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_){
_start:
{
lean_object* v___x_1049_; 
v___x_1049_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v_msg_1043_, v___y_1044_, v___y_1045_, v___y_1046_, v___y_1047_);
return v___x_1049_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___boxed(lean_object* v_00_u03b1_1050_, lean_object* v_msg_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_){
_start:
{
lean_object* v_res_1057_; 
v_res_1057_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3(v_00_u03b1_1050_, v_msg_1051_, v___y_1052_, v___y_1053_, v___y_1054_, v___y_1055_);
lean_dec(v___y_1055_);
lean_dec_ref(v___y_1054_);
lean_dec(v___y_1053_);
lean_dec_ref(v___y_1052_);
return v_res_1057_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10(lean_object* v_00_u03b1_1058_, lean_object* v_x_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_){
_start:
{
lean_object* v___x_1065_; 
v___x_1065_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10___redArg(v_x_1059_);
return v___x_1065_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10___boxed(lean_object* v_00_u03b1_1066_, lean_object* v_x_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_){
_start:
{
lean_object* v_res_1073_; 
v_res_1073_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6_spec__10(v_00_u03b1_1066_, v_x_1067_, v___y_1068_, v___y_1069_, v___y_1070_, v___y_1071_);
lean_dec(v___y_1071_);
lean_dec_ref(v___y_1070_);
lean_dec(v___y_1069_);
lean_dec_ref(v___y_1068_);
return v_res_1073_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___redArg(lean_object* v_mvarId_1074_, lean_object* v_x_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_){
_start:
{
lean_object* v___x_1081_; 
v___x_1081_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1074_, v_x_1075_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_);
if (lean_ptr_tag(v___x_1081_) == 0)
{
lean_object* v_a_1082_; lean_object* v___x_1084_; uint8_t v_isShared_1085_; uint8_t v_isSharedCheck_1089_; 
v_a_1082_ = lean_ctor_get(v___x_1081_, 0);
v_isSharedCheck_1089_ = !lean_is_exclusive(v___x_1081_);
if (v_isSharedCheck_1089_ == 0)
{
v___x_1084_ = v___x_1081_;
v_isShared_1085_ = v_isSharedCheck_1089_;
goto v_resetjp_1083_;
}
else
{
lean_inc(v_a_1082_);
lean_dec(v___x_1081_);
v___x_1084_ = lean_box(0);
v_isShared_1085_ = v_isSharedCheck_1089_;
goto v_resetjp_1083_;
}
v_resetjp_1083_:
{
lean_object* v___x_1087_; 
if (v_isShared_1085_ == 0)
{
v___x_1087_ = v___x_1084_;
goto v_reusejp_1086_;
}
else
{
lean_object* v_reuseFailAlloc_1088_; 
v_reuseFailAlloc_1088_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1088_, 0, v_a_1082_);
v___x_1087_ = v_reuseFailAlloc_1088_;
goto v_reusejp_1086_;
}
v_reusejp_1086_:
{
return v___x_1087_;
}
}
}
else
{
lean_object* v_a_1090_; lean_object* v___x_1092_; uint8_t v_isShared_1093_; uint8_t v_isSharedCheck_1097_; 
v_a_1090_ = lean_ctor_get(v___x_1081_, 0);
v_isSharedCheck_1097_ = !lean_is_exclusive(v___x_1081_);
if (v_isSharedCheck_1097_ == 0)
{
v___x_1092_ = v___x_1081_;
v_isShared_1093_ = v_isSharedCheck_1097_;
goto v_resetjp_1091_;
}
else
{
lean_inc(v_a_1090_);
lean_dec(v___x_1081_);
v___x_1092_ = lean_box(0);
v_isShared_1093_ = v_isSharedCheck_1097_;
goto v_resetjp_1091_;
}
v_resetjp_1091_:
{
lean_object* v___x_1095_; 
if (v_isShared_1093_ == 0)
{
v___x_1095_ = v___x_1092_;
goto v_reusejp_1094_;
}
else
{
lean_object* v_reuseFailAlloc_1096_; 
v_reuseFailAlloc_1096_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1096_, 0, v_a_1090_);
v___x_1095_ = v_reuseFailAlloc_1096_;
goto v_reusejp_1094_;
}
v_reusejp_1094_:
{
return v___x_1095_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___redArg___boxed(lean_object* v_mvarId_1098_, lean_object* v_x_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_){
_start:
{
lean_object* v_res_1105_; 
v_res_1105_ = l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___redArg(v_mvarId_1098_, v_x_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_);
lean_dec(v___y_1103_);
lean_dec_ref(v___y_1102_);
lean_dec(v___y_1101_);
lean_dec_ref(v___y_1100_);
return v_res_1105_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2(lean_object* v_00_u03b1_1106_, lean_object* v_mvarId_1107_, lean_object* v_x_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_){
_start:
{
lean_object* v___x_1114_; 
v___x_1114_ = l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___redArg(v_mvarId_1107_, v_x_1108_, v___y_1109_, v___y_1110_, v___y_1111_, v___y_1112_);
return v___x_1114_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___boxed(lean_object* v_00_u03b1_1115_, lean_object* v_mvarId_1116_, lean_object* v_x_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_){
_start:
{
lean_object* v_res_1123_; 
v_res_1123_ = l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2(v_00_u03b1_1115_, v_mvarId_1116_, v_x_1117_, v___y_1118_, v___y_1119_, v___y_1120_, v___y_1121_);
lean_dec(v___y_1121_);
lean_dec_ref(v___y_1120_);
lean_dec(v___y_1119_);
lean_dec_ref(v___y_1118_);
return v_res_1123_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___lam__1(lean_object* v___x_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_){
_start:
{
lean_object* v_toCold_1130_; lean_object* v_options_1131_; uint8_t v_hasTrace_1132_; 
v_toCold_1130_ = lean_ctor_get(v___y_1127_, 0);
v_options_1131_ = lean_ctor_get(v_toCold_1130_, 2);
v_hasTrace_1132_ = lean_ctor_get_uint8(v_options_1131_, sizeof(void*)*1);
if (v_hasTrace_1132_ == 0)
{
lean_object* v___x_1133_; lean_object* v___x_1134_; 
lean_dec(v___x_1124_);
v___x_1133_ = lean_box(v_hasTrace_1132_);
v___x_1134_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1134_, 0, v___x_1133_);
return v___x_1134_;
}
else
{
lean_object* v_inheritedTraceOptions_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; uint8_t v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; 
v_inheritedTraceOptions_1135_ = lean_ctor_get(v_toCold_1130_, 11);
v___x_1136_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__8));
v___x_1137_ = l_Lean_Name_append(v___x_1136_, v___x_1124_);
v___x_1138_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1135_, v_options_1131_, v___x_1137_);
lean_dec(v___x_1137_);
v___x_1139_ = lean_box(v___x_1138_);
v___x_1140_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1140_, 0, v___x_1139_);
return v___x_1140_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___lam__1___boxed(lean_object* v___x_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_){
_start:
{
lean_object* v_res_1147_; 
v_res_1147_ = l_Lean_Meta_splitSparseCasesOn___lam__1(v___x_1141_, v___y_1142_, v___y_1143_, v___y_1144_, v___y_1145_);
lean_dec(v___y_1145_);
lean_dec_ref(v___y_1144_);
lean_dec(v___y_1143_);
lean_dec_ref(v___y_1142_);
return v_res_1147_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_splitSparseCasesOn_spec__1(lean_object* v_a_1148_, lean_object* v_a_1149_){
_start:
{
if (!lean_is_scalar(v_a_1148_))
{
lean_object* v_head_1151_; lean_object* v_tail_1152_; lean_object* v___x_1154_; uint8_t v_isShared_1155_; uint8_t v_isSharedCheck_1161_; 
v_head_1151_ = lean_ctor_get(v_a_1148_, 0);
v_tail_1152_ = lean_ctor_get(v_a_1148_, 1);
v_isSharedCheck_1161_ = !lean_is_exclusive(v_a_1148_);
if (v_isSharedCheck_1161_ == 0)
{
v___x_1154_ = v_a_1148_;
v_isShared_1155_ = v_isSharedCheck_1161_;
goto v_resetjp_1153_;
}
else
{
lean_inc(v_tail_1152_);
lean_inc(v_head_1151_);
lean_dec(v_a_1148_);
v___x_1154_ = lean_box(0);
v_isShared_1155_ = v_isSharedCheck_1161_;
goto v_resetjp_1153_;
}
v_resetjp_1153_:
{
lean_object* v___x_1156_; lean_object* v___x_1158_; 
v___x_1156_ = l_Lean_MessageData_ofExpr(v_head_1151_);
if (v_isShared_1155_ == 0)
{
lean_ctor_set(v___x_1154_, 1, v_a_1149_);
lean_ctor_set(v___x_1154_, 0, v___x_1156_);
v___x_1158_ = v___x_1154_;
goto v_reusejp_1157_;
}
else
{
lean_object* v_reuseFailAlloc_1160_; 
v_reuseFailAlloc_1160_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1160_, 0, v___x_1156_);
lean_ctor_set(v_reuseFailAlloc_1160_, 1, v_a_1149_);
v___x_1158_ = v_reuseFailAlloc_1160_;
goto v_reusejp_1157_;
}
v_reusejp_1157_:
{
v_a_1148_ = v_tail_1152_;
v_a_1149_ = v___x_1158_;
goto _start;
}
}
}
else
{
lean_object* v___x_1150_; 
v___x_1150_ = l_List_reverse___redArg(v_a_1149_);
return v___x_1150_;
}
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1163_; lean_object* v___x_1164_; 
v___x_1163_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__0));
v___x_1164_ = l_Lean_stringToMessageData(v___x_1163_);
return v___x_1164_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0(uint8_t v___y_1165_, lean_object* v_mvarId_1166_, lean_object* v___f_1167_, lean_object* v_val_1168_, lean_object* v___x_1169_, lean_object* v_fields_1170_, uint8_t v___x_1171_, lean_object* v_declName_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_){
_start:
{
lean_object* v___y_1179_; lean_object* v___y_1180_; lean_object* v___y_1181_; lean_object* v___y_1182_; lean_object* v___y_1183_; lean_object* v___y_1184_; lean_object* v___y_1194_; lean_object* v___y_1195_; lean_object* v___y_1196_; lean_object* v___y_1197_; 
if (v___y_1165_ == 0)
{
lean_object* v___x_1239_; 
lean_dec(v_declName_1172_);
lean_dec_ref(v_fields_1170_);
lean_dec_ref(v_val_1168_);
v___x_1239_ = l_Lean_MVarId_modifyTargetEqLHS(v_mvarId_1166_, v___f_1167_, v___y_1173_, v___y_1174_, v___y_1175_, v___y_1176_);
return v___x_1239_;
}
else
{
lean_object* v___x_1240_; lean_object* v___x_1241_; uint8_t v___x_1242_; 
lean_dec_ref(v___f_1167_);
v___x_1240_ = lean_array_get_size(v_fields_1170_);
v___x_1241_ = lean_unsigned_to_nat(1u);
v___x_1242_ = lean_nat_dec_eq(v___x_1240_, v___x_1241_);
if (v___x_1242_ == 0)
{
lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; 
v___x_1243_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1);
lean_inc_ref(v_fields_1170_);
v___x_1244_ = lean_array_to_list(v_fields_1170_);
v___x_1245_ = lean_box(0);
v___x_1246_ = l_List_mapTR_loop___at___00Lean_Meta_splitSparseCasesOn_spec__1(v___x_1244_, v___x_1245_);
v___x_1247_ = l_Lean_MessageData_ofList(v___x_1246_);
v___x_1248_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1248_, 0, v___x_1243_);
lean_ctor_set(v___x_1248_, 1, v___x_1247_);
v___x_1249_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1248_, v___y_1173_, v___y_1174_, v___y_1175_, v___y_1176_);
if (lean_ptr_tag(v___x_1249_) == 0)
{
lean_dec_ref_known(v___x_1249_, 1);
v___y_1194_ = v___y_1173_;
v___y_1195_ = v___y_1174_;
v___y_1196_ = v___y_1175_;
v___y_1197_ = v___y_1176_;
goto v___jp_1193_;
}
else
{
lean_object* v_a_1250_; lean_object* v___x_1252_; uint8_t v_isShared_1253_; uint8_t v_isSharedCheck_1257_; 
lean_dec(v_declName_1172_);
lean_dec_ref(v_fields_1170_);
lean_dec_ref(v_val_1168_);
lean_dec(v_mvarId_1166_);
v_a_1250_ = lean_ctor_get(v___x_1249_, 0);
v_isSharedCheck_1257_ = !lean_is_exclusive(v___x_1249_);
if (v_isSharedCheck_1257_ == 0)
{
v___x_1252_ = v___x_1249_;
v_isShared_1253_ = v_isSharedCheck_1257_;
goto v_resetjp_1251_;
}
else
{
lean_inc(v_a_1250_);
lean_dec(v___x_1249_);
v___x_1252_ = lean_box(0);
v_isShared_1253_ = v_isSharedCheck_1257_;
goto v_resetjp_1251_;
}
v_resetjp_1251_:
{
lean_object* v___x_1255_; 
if (v_isShared_1253_ == 0)
{
v___x_1255_ = v___x_1252_;
goto v_reusejp_1254_;
}
else
{
lean_object* v_reuseFailAlloc_1256_; 
v_reuseFailAlloc_1256_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1256_, 0, v_a_1250_);
v___x_1255_ = v_reuseFailAlloc_1256_;
goto v_reusejp_1254_;
}
v_reusejp_1254_:
{
return v___x_1255_;
}
}
}
}
else
{
v___y_1194_ = v___y_1173_;
v___y_1195_ = v___y_1174_;
v___y_1196_ = v___y_1175_;
v___y_1197_ = v___y_1176_;
goto v___jp_1193_;
}
}
v___jp_1178_:
{
lean_object* v_arity_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; lean_object* v___x_1192_; 
v_arity_1185_ = lean_ctor_get(v_val_1168_, 2);
lean_inc(v_arity_1185_);
lean_dec_ref(v_val_1168_);
v___x_1186_ = lean_unsigned_to_nat(0u);
v___x_1187_ = l_Array_toSubarray___redArg(v___y_1184_, v___x_1186_, v_arity_1185_);
v___x_1188_ = l_Subarray_copy___redArg(v___x_1187_);
v___x_1189_ = l_Lean_mkAppN(v___y_1182_, v___x_1188_);
lean_dec_ref(v___x_1188_);
v___x_1190_ = lean_array_get(v___x_1169_, v_fields_1170_, v___x_1186_);
lean_dec_ref(v_fields_1170_);
v___x_1191_ = l_Lean_Expr_app___override(v___x_1189_, v___x_1190_);
v___x_1192_ = l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq(v_mvarId_1166_, v___x_1191_, v___x_1171_, v___y_1179_, v___y_1180_, v___y_1183_, v___y_1181_);
return v___x_1192_;
}
v___jp_1193_:
{
lean_object* v___x_1198_; 
v___x_1198_ = l_Lean_Meta_getSparseCasesOnEq(v_declName_1172_, v___y_1194_, v___y_1195_, v___y_1196_, v___y_1197_);
if (lean_ptr_tag(v___x_1198_) == 0)
{
lean_object* v_a_1199_; lean_object* v___x_1200_; 
v_a_1199_ = lean_ctor_get(v___x_1198_, 0);
lean_inc(v_a_1199_);
lean_dec_ref_known(v___x_1198_, 1);
lean_inc(v_mvarId_1166_);
v___x_1200_ = l_Lean_MVarId_getType(v_mvarId_1166_, v___y_1194_, v___y_1195_, v___y_1196_, v___y_1197_);
if (lean_ptr_tag(v___x_1200_) == 0)
{
lean_object* v_a_1201_; lean_object* v___x_1202_; 
v_a_1201_ = lean_ctor_get(v___x_1200_, 0);
lean_inc(v_a_1201_);
lean_dec_ref_known(v___x_1200_, 1);
v___x_1202_ = l_Lean_Meta_matchEqHEqLHS_x3f(v_a_1201_, v___y_1194_, v___y_1195_, v___y_1196_, v___y_1197_);
if (lean_ptr_tag(v___x_1202_) == 0)
{
lean_object* v_a_1203_; 
v_a_1203_ = lean_ctor_get(v___x_1202_, 0);
lean_inc(v_a_1203_);
lean_dec_ref_known(v___x_1202_, 1);
if (lean_obj_tag(v_a_1203_) == 1)
{
lean_object* v_val_1204_; lean_object* v_snd_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; uint8_t v___x_1209_; 
v_val_1204_ = lean_ctor_get(v_a_1203_, 0);
lean_inc(v_val_1204_);
lean_dec_ref_known(v_a_1203_, 1);
v_snd_1205_ = lean_ctor_get(v_val_1204_, 1);
lean_inc(v_snd_1205_);
lean_dec(v_val_1204_);
v___x_1206_ = l_Lean_Expr_getAppFn(v_snd_1205_);
v___x_1207_ = l_Lean_Expr_constLevels_x21(v___x_1206_);
lean_dec_ref(v___x_1206_);
v___x_1208_ = l_Lean_mkConst(v_a_1199_, v___x_1207_);
v___x_1209_ = l_Lean_Expr_isApp(v_snd_1205_);
if (v___x_1209_ == 0)
{
lean_object* v___x_1210_; 
lean_dec(v_snd_1205_);
v___x_1210_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__0));
v___y_1179_ = v___y_1194_;
v___y_1180_ = v___y_1195_;
v___y_1181_ = v___y_1197_;
v___y_1182_ = v___x_1208_;
v___y_1183_ = v___y_1196_;
v___y_1184_ = v___x_1210_;
goto v___jp_1178_;
}
else
{
lean_object* v___x_1211_; lean_object* v___x_1212_; 
v___x_1211_ = l_Lean_Expr_getAppNumArgs(v_snd_1205_);
v___x_1212_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1211_, v_snd_1205_);
lean_dec(v_snd_1205_);
lean_dec(v___x_1211_);
v___y_1179_ = v___y_1194_;
v___y_1180_ = v___y_1195_;
v___y_1181_ = v___y_1197_;
v___y_1182_ = v___x_1208_;
v___y_1183_ = v___y_1196_;
v___y_1184_ = v___x_1212_;
goto v___jp_1178_;
}
}
else
{
lean_object* v___x_1213_; lean_object* v___x_1214_; 
lean_dec(v_a_1203_);
lean_dec(v_a_1199_);
lean_dec_ref(v_fields_1170_);
lean_dec_ref(v_val_1168_);
lean_dec(v_mvarId_1166_);
v___x_1213_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__15, &l_Lean_Meta_reduceSparseCasesOn___closed__15_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__15);
v___x_1214_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1213_, v___y_1194_, v___y_1195_, v___y_1196_, v___y_1197_);
return v___x_1214_;
}
}
else
{
lean_object* v_a_1215_; lean_object* v___x_1217_; uint8_t v_isShared_1218_; uint8_t v_isSharedCheck_1222_; 
lean_dec(v_a_1199_);
lean_dec_ref(v_fields_1170_);
lean_dec_ref(v_val_1168_);
lean_dec(v_mvarId_1166_);
v_a_1215_ = lean_ctor_get(v___x_1202_, 0);
v_isSharedCheck_1222_ = !lean_is_exclusive(v___x_1202_);
if (v_isSharedCheck_1222_ == 0)
{
v___x_1217_ = v___x_1202_;
v_isShared_1218_ = v_isSharedCheck_1222_;
goto v_resetjp_1216_;
}
else
{
lean_inc(v_a_1215_);
lean_dec(v___x_1202_);
v___x_1217_ = lean_box(0);
v_isShared_1218_ = v_isSharedCheck_1222_;
goto v_resetjp_1216_;
}
v_resetjp_1216_:
{
lean_object* v___x_1220_; 
if (v_isShared_1218_ == 0)
{
v___x_1220_ = v___x_1217_;
goto v_reusejp_1219_;
}
else
{
lean_object* v_reuseFailAlloc_1221_; 
v_reuseFailAlloc_1221_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1221_, 0, v_a_1215_);
v___x_1220_ = v_reuseFailAlloc_1221_;
goto v_reusejp_1219_;
}
v_reusejp_1219_:
{
return v___x_1220_;
}
}
}
}
else
{
lean_object* v_a_1223_; lean_object* v___x_1225_; uint8_t v_isShared_1226_; uint8_t v_isSharedCheck_1230_; 
lean_dec(v_a_1199_);
lean_dec_ref(v_fields_1170_);
lean_dec_ref(v_val_1168_);
lean_dec(v_mvarId_1166_);
v_a_1223_ = lean_ctor_get(v___x_1200_, 0);
v_isSharedCheck_1230_ = !lean_is_exclusive(v___x_1200_);
if (v_isSharedCheck_1230_ == 0)
{
v___x_1225_ = v___x_1200_;
v_isShared_1226_ = v_isSharedCheck_1230_;
goto v_resetjp_1224_;
}
else
{
lean_inc(v_a_1223_);
lean_dec(v___x_1200_);
v___x_1225_ = lean_box(0);
v_isShared_1226_ = v_isSharedCheck_1230_;
goto v_resetjp_1224_;
}
v_resetjp_1224_:
{
lean_object* v___x_1228_; 
if (v_isShared_1226_ == 0)
{
v___x_1228_ = v___x_1225_;
goto v_reusejp_1227_;
}
else
{
lean_object* v_reuseFailAlloc_1229_; 
v_reuseFailAlloc_1229_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1229_, 0, v_a_1223_);
v___x_1228_ = v_reuseFailAlloc_1229_;
goto v_reusejp_1227_;
}
v_reusejp_1227_:
{
return v___x_1228_;
}
}
}
}
else
{
lean_object* v_a_1231_; lean_object* v___x_1233_; uint8_t v_isShared_1234_; uint8_t v_isSharedCheck_1238_; 
lean_dec_ref(v_fields_1170_);
lean_dec_ref(v_val_1168_);
lean_dec(v_mvarId_1166_);
v_a_1231_ = lean_ctor_get(v___x_1198_, 0);
v_isSharedCheck_1238_ = !lean_is_exclusive(v___x_1198_);
if (v_isSharedCheck_1238_ == 0)
{
v___x_1233_ = v___x_1198_;
v_isShared_1234_ = v_isSharedCheck_1238_;
goto v_resetjp_1232_;
}
else
{
lean_inc(v_a_1231_);
lean_dec(v___x_1198_);
v___x_1233_ = lean_box(0);
v_isShared_1234_ = v_isSharedCheck_1238_;
goto v_resetjp_1232_;
}
v_resetjp_1232_:
{
lean_object* v___x_1236_; 
if (v_isShared_1234_ == 0)
{
v___x_1236_ = v___x_1233_;
goto v_reusejp_1235_;
}
else
{
lean_object* v_reuseFailAlloc_1237_; 
v_reuseFailAlloc_1237_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1237_, 0, v_a_1231_);
v___x_1236_ = v_reuseFailAlloc_1237_;
goto v_reusejp_1235_;
}
v_reusejp_1235_:
{
return v___x_1236_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___boxed(lean_object* v___y_1258_, lean_object* v_mvarId_1259_, lean_object* v___f_1260_, lean_object* v_val_1261_, lean_object* v___x_1262_, lean_object* v_fields_1263_, lean_object* v___x_1264_, lean_object* v_declName_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_){
_start:
{
uint8_t v___y_29338__boxed_1271_; uint8_t v___x_29342__boxed_1272_; lean_object* v_res_1273_; 
v___y_29338__boxed_1271_ = lean_unbox(v___y_1258_);
v___x_29342__boxed_1272_ = lean_unbox(v___x_1264_);
v_res_1273_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0(v___y_29338__boxed_1271_, v_mvarId_1259_, v___f_1260_, v_val_1261_, v___x_1262_, v_fields_1263_, v___x_29342__boxed_1272_, v_declName_1265_, v___y_1266_, v___y_1267_, v___y_1268_, v___y_1269_);
lean_dec(v___y_1269_);
lean_dec_ref(v___y_1268_);
lean_dec(v___y_1267_);
lean_dec_ref(v___y_1266_);
lean_dec_ref(v___x_1262_);
return v_res_1273_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5(lean_object* v_declName_1274_, lean_object* v_val_1275_, uint8_t v___x_1276_, uint8_t v___x_1277_, size_t v_sz_1278_, size_t v_i_1279_, lean_object* v_bs_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_){
_start:
{
uint8_t v___x_1286_; 
v___x_1286_ = lean_usize_dec_lt(v_i_1279_, v_sz_1278_);
if (v___x_1286_ == 0)
{
lean_object* v___x_1287_; 
lean_dec_ref(v_val_1275_);
lean_dec(v_declName_1274_);
v___x_1287_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1287_, 0, v_bs_1280_);
return v___x_1287_;
}
else
{
lean_object* v_v_1288_; lean_object* v_toInductionSubgoal_1289_; lean_object* v_ctorName_1290_; lean_object* v_mvarId_1291_; lean_object* v_fields_1292_; lean_object* v___f_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v_bs_x27_1296_; uint8_t v___y_1298_; 
v_v_1288_ = lean_array_uget_borrowed(v_bs_1280_, v_i_1279_);
v_toInductionSubgoal_1289_ = lean_ctor_get(v_v_1288_, 0);
v_ctorName_1290_ = lean_ctor_get(v_v_1288_, 1);
lean_inc(v_ctorName_1290_);
v_mvarId_1291_ = lean_ctor_get(v_toInductionSubgoal_1289_, 0);
lean_inc(v_mvarId_1291_);
v_fields_1292_ = lean_ctor_get(v_toInductionSubgoal_1289_, 1);
lean_inc_ref(v_fields_1292_);
v___f_1293_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__0));
v___x_1294_ = l_Lean_instInhabitedExpr;
v___x_1295_ = lean_unsigned_to_nat(0u);
v_bs_x27_1296_ = lean_array_uset(v_bs_1280_, v_i_1279_, v___x_1295_);
if (!lean_is_scalar(v_ctorName_1290_))
{
lean_dec_ref_known(v_ctorName_1290_, 1);
v___y_1298_ = v___x_1276_;
goto v___jp_1297_;
}
else
{
v___y_1298_ = v___x_1277_;
goto v___jp_1297_;
}
v___jp_1297_:
{
lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___y_1301_; lean_object* v___x_1302_; 
v___x_1299_ = lean_box(v___y_1298_);
v___x_1300_ = lean_box(v___x_1276_);
lean_inc(v_declName_1274_);
lean_inc_ref(v_val_1275_);
lean_inc(v_mvarId_1291_);
v___y_1301_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___boxed), 13, 8);
lean_closure_set(v___y_1301_, 0, v___x_1299_);
lean_closure_set(v___y_1301_, 1, v_mvarId_1291_);
lean_closure_set(v___y_1301_, 2, v___f_1293_);
lean_closure_set(v___y_1301_, 3, v_val_1275_);
lean_closure_set(v___y_1301_, 4, v___x_1294_);
lean_closure_set(v___y_1301_, 5, v_fields_1292_);
lean_closure_set(v___y_1301_, 6, v___x_1300_);
lean_closure_set(v___y_1301_, 7, v_declName_1274_);
v___x_1302_ = l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___redArg(v_mvarId_1291_, v___y_1301_, v___y_1281_, v___y_1282_, v___y_1283_, v___y_1284_);
if (lean_ptr_tag(v___x_1302_) == 0)
{
lean_object* v_a_1303_; size_t v___x_1304_; size_t v___x_1305_; lean_object* v___x_1306_; 
v_a_1303_ = lean_ctor_get(v___x_1302_, 0);
lean_inc(v_a_1303_);
lean_dec_ref_known(v___x_1302_, 1);
v___x_1304_ = ((size_t)1ULL);
v___x_1305_ = lean_usize_add(v_i_1279_, v___x_1304_);
v___x_1306_ = lean_array_uset(v_bs_x27_1296_, v_i_1279_, v_a_1303_);
v_i_1279_ = v___x_1305_;
v_bs_1280_ = v___x_1306_;
goto _start;
}
else
{
lean_object* v_a_1308_; lean_object* v___x_1310_; uint8_t v_isShared_1311_; uint8_t v_isSharedCheck_1315_; 
lean_dec_ref(v_bs_x27_1296_);
lean_dec_ref(v_val_1275_);
lean_dec(v_declName_1274_);
v_a_1308_ = lean_ctor_get(v___x_1302_, 0);
v_isSharedCheck_1315_ = !lean_is_exclusive(v___x_1302_);
if (v_isSharedCheck_1315_ == 0)
{
v___x_1310_ = v___x_1302_;
v_isShared_1311_ = v_isSharedCheck_1315_;
goto v_resetjp_1309_;
}
else
{
lean_inc(v_a_1308_);
lean_dec(v___x_1302_);
v___x_1310_ = lean_box(0);
v_isShared_1311_ = v_isSharedCheck_1315_;
goto v_resetjp_1309_;
}
v_resetjp_1309_:
{
lean_object* v___x_1313_; 
if (v_isShared_1311_ == 0)
{
v___x_1313_ = v___x_1310_;
goto v_reusejp_1312_;
}
else
{
lean_object* v_reuseFailAlloc_1314_; 
v_reuseFailAlloc_1314_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1314_, 0, v_a_1308_);
v___x_1313_ = v_reuseFailAlloc_1314_;
goto v_reusejp_1312_;
}
v_reusejp_1312_:
{
return v___x_1313_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___boxed(lean_object* v_declName_1316_, lean_object* v_val_1317_, lean_object* v___x_1318_, lean_object* v___x_1319_, lean_object* v_sz_1320_, lean_object* v_i_1321_, lean_object* v_bs_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_){
_start:
{
uint8_t v___x_29537__boxed_1328_; uint8_t v___x_29538__boxed_1329_; size_t v_sz_boxed_1330_; size_t v_i_boxed_1331_; lean_object* v_res_1332_; 
v___x_29537__boxed_1328_ = lean_unbox(v___x_1318_);
v___x_29538__boxed_1329_ = lean_unbox(v___x_1319_);
v_sz_boxed_1330_ = lean_unbox_usize(v_sz_1320_);
lean_dec(v_sz_1320_);
v_i_boxed_1331_ = lean_unbox_usize(v_i_1321_);
lean_dec(v_i_1321_);
v_res_1332_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5(v_declName_1316_, v_val_1317_, v___x_29537__boxed_1328_, v___x_29538__boxed_1329_, v_sz_boxed_1330_, v_i_boxed_1331_, v_bs_1322_, v___y_1323_, v___y_1324_, v___y_1325_, v___y_1326_);
lean_dec(v___y_1326_);
lean_dec_ref(v___y_1325_);
lean_dec(v___y_1324_);
lean_dec_ref(v___y_1323_);
return v_res_1332_;
}
}
static lean_object* _init_l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2(void){
_start:
{
lean_object* v___x_1336_; lean_object* v___x_1337_; 
v___x_1336_ = ((lean_object*)(l_Lean_Meta_splitSparseCasesOn___lam__0___closed__1));
v___x_1337_ = l_Lean_stringToMessageData(v___x_1336_);
return v___x_1337_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___lam__0(lean_object* v_val_1338_, lean_object* v___x_1339_, lean_object* v_xs_1340_, lean_object* v_mvarId_1341_, uint8_t v___x_1342_, lean_object* v_declName_1343_, uint8_t v_hasTrace_1344_, lean_object* v_____r_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_){
_start:
{
lean_object* v___y_1352_; lean_object* v___y_1353_; lean_object* v___y_1354_; lean_object* v___y_1355_; lean_object* v___y_1356_; lean_object* v___y_1357_; lean_object* v_majorPos_1375_; lean_object* v_arity_1376_; lean_object* v_insterestingCtors_1377_; lean_object* v___y_1379_; lean_object* v___y_1380_; lean_object* v___y_1381_; lean_object* v___y_1382_; lean_object* v___x_1397_; uint8_t v___x_1398_; 
v_majorPos_1375_ = lean_ctor_get(v_val_1338_, 1);
v_arity_1376_ = lean_ctor_get(v_val_1338_, 2);
v_insterestingCtors_1377_ = lean_ctor_get(v_val_1338_, 3);
v___x_1397_ = lean_array_get_size(v_xs_1340_);
v___x_1398_ = lean_nat_dec_lt(v___x_1397_, v_arity_1376_);
if (v___x_1398_ == 0)
{
v___y_1379_ = v___y_1346_;
v___y_1380_ = v___y_1347_;
v___y_1381_ = v___y_1348_;
v___y_1382_ = v___y_1349_;
goto v___jp_1378_;
}
else
{
lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v_a_1401_; lean_object* v___x_1403_; uint8_t v_isShared_1404_; uint8_t v_isSharedCheck_1408_; 
lean_dec(v_declName_1343_);
lean_dec(v_mvarId_1341_);
lean_dec_ref(v_val_1338_);
v___x_1399_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1, &l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1_once, _init_l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1);
v___x_1400_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1399_, v___y_1346_, v___y_1347_, v___y_1348_, v___y_1349_);
v_a_1401_ = lean_ctor_get(v___x_1400_, 0);
v_isSharedCheck_1408_ = !lean_is_exclusive(v___x_1400_);
if (v_isSharedCheck_1408_ == 0)
{
v___x_1403_ = v___x_1400_;
v_isShared_1404_ = v_isSharedCheck_1408_;
goto v_resetjp_1402_;
}
else
{
lean_inc(v_a_1401_);
lean_dec(v___x_1400_);
v___x_1403_ = lean_box(0);
v_isShared_1404_ = v_isSharedCheck_1408_;
goto v_resetjp_1402_;
}
v_resetjp_1402_:
{
lean_object* v___x_1406_; 
if (v_isShared_1404_ == 0)
{
v___x_1406_ = v___x_1403_;
goto v_reusejp_1405_;
}
else
{
lean_object* v_reuseFailAlloc_1407_; 
v_reuseFailAlloc_1407_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1407_, 0, v_a_1401_);
v___x_1406_ = v_reuseFailAlloc_1407_;
goto v_reusejp_1405_;
}
v_reusejp_1405_:
{
return v___x_1406_;
}
}
}
v___jp_1351_:
{
lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; 
v___x_1358_ = lean_array_get_borrowed(v___x_1339_, v_xs_1340_, v___y_1352_);
lean_dec(v___y_1352_);
v___x_1359_ = l_Lean_Expr_fvarId_x21(v___x_1358_);
v___x_1360_ = ((lean_object*)(l_Lean_Meta_splitSparseCasesOn___lam__0___closed__0));
v___x_1361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1361_, 0, v___y_1353_);
v___x_1362_ = l_Lean_MVarId_cases(v_mvarId_1341_, v___x_1359_, v___x_1360_, v___x_1342_, v___x_1361_, v___x_1342_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_);
if (lean_ptr_tag(v___x_1362_) == 0)
{
lean_object* v_a_1363_; size_t v_sz_1364_; size_t v___x_1365_; lean_object* v___x_1366_; 
v_a_1363_ = lean_ctor_get(v___x_1362_, 0);
lean_inc(v_a_1363_);
lean_dec_ref_known(v___x_1362_, 1);
v_sz_1364_ = lean_array_size(v_a_1363_);
v___x_1365_ = ((size_t)0ULL);
v___x_1366_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5(v_declName_1343_, v_val_1338_, v___x_1342_, v_hasTrace_1344_, v_sz_1364_, v___x_1365_, v_a_1363_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_);
return v___x_1366_;
}
else
{
lean_object* v_a_1367_; lean_object* v___x_1369_; uint8_t v_isShared_1370_; uint8_t v_isSharedCheck_1374_; 
lean_dec(v_declName_1343_);
lean_dec_ref(v_val_1338_);
v_a_1367_ = lean_ctor_get(v___x_1362_, 0);
v_isSharedCheck_1374_ = !lean_is_exclusive(v___x_1362_);
if (v_isSharedCheck_1374_ == 0)
{
v___x_1369_ = v___x_1362_;
v_isShared_1370_ = v_isSharedCheck_1374_;
goto v_resetjp_1368_;
}
else
{
lean_inc(v_a_1367_);
lean_dec(v___x_1362_);
v___x_1369_ = lean_box(0);
v_isShared_1370_ = v_isSharedCheck_1374_;
goto v_resetjp_1368_;
}
v_resetjp_1368_:
{
lean_object* v___x_1372_; 
if (v_isShared_1370_ == 0)
{
v___x_1372_ = v___x_1369_;
goto v_reusejp_1371_;
}
else
{
lean_object* v_reuseFailAlloc_1373_; 
v_reuseFailAlloc_1373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1373_, 0, v_a_1367_);
v___x_1372_ = v_reuseFailAlloc_1373_;
goto v_reusejp_1371_;
}
v_reusejp_1371_:
{
return v___x_1372_;
}
}
}
}
v___jp_1378_:
{
lean_object* v___x_1383_; uint8_t v___x_1384_; 
v___x_1383_ = lean_array_get_borrowed(v___x_1339_, v_xs_1340_, v_majorPos_1375_);
v___x_1384_ = l_Lean_Expr_isFVar(v___x_1383_);
if (v___x_1384_ == 0)
{
lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v_a_1389_; lean_object* v___x_1391_; uint8_t v_isShared_1392_; uint8_t v_isSharedCheck_1396_; 
lean_dec(v_declName_1343_);
lean_dec(v_mvarId_1341_);
lean_dec_ref(v_val_1338_);
v___x_1385_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2, &l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2_once, _init_l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2);
lean_inc(v___x_1383_);
v___x_1386_ = l_Lean_indentExpr(v___x_1383_);
v___x_1387_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1387_, 0, v___x_1385_);
lean_ctor_set(v___x_1387_, 1, v___x_1386_);
v___x_1388_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1387_, v___y_1379_, v___y_1380_, v___y_1381_, v___y_1382_);
v_a_1389_ = lean_ctor_get(v___x_1388_, 0);
v_isSharedCheck_1396_ = !lean_is_exclusive(v___x_1388_);
if (v_isSharedCheck_1396_ == 0)
{
v___x_1391_ = v___x_1388_;
v_isShared_1392_ = v_isSharedCheck_1396_;
goto v_resetjp_1390_;
}
else
{
lean_inc(v_a_1389_);
lean_dec(v___x_1388_);
v___x_1391_ = lean_box(0);
v_isShared_1392_ = v_isSharedCheck_1396_;
goto v_resetjp_1390_;
}
v_resetjp_1390_:
{
lean_object* v___x_1394_; 
if (v_isShared_1392_ == 0)
{
v___x_1394_ = v___x_1391_;
goto v_reusejp_1393_;
}
else
{
lean_object* v_reuseFailAlloc_1395_; 
v_reuseFailAlloc_1395_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1395_, 0, v_a_1389_);
v___x_1394_ = v_reuseFailAlloc_1395_;
goto v_reusejp_1393_;
}
v_reusejp_1393_:
{
return v___x_1394_;
}
}
}
else
{
lean_inc_ref(v_insterestingCtors_1377_);
lean_inc(v_majorPos_1375_);
v___y_1352_ = v_majorPos_1375_;
v___y_1353_ = v_insterestingCtors_1377_;
v___y_1354_ = v___y_1379_;
v___y_1355_ = v___y_1380_;
v___y_1356_ = v___y_1381_;
v___y_1357_ = v___y_1382_;
goto v___jp_1351_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___lam__0___boxed(lean_object* v_val_1409_, lean_object* v___x_1410_, lean_object* v_xs_1411_, lean_object* v_mvarId_1412_, lean_object* v___x_1413_, lean_object* v_declName_1414_, lean_object* v_hasTrace_1415_, lean_object* v_____r_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_){
_start:
{
uint8_t v___x_29626__boxed_1422_; uint8_t v_hasTrace_boxed_1423_; lean_object* v_res_1424_; 
v___x_29626__boxed_1422_ = lean_unbox(v___x_1413_);
v_hasTrace_boxed_1423_ = lean_unbox(v_hasTrace_1415_);
v_res_1424_ = l_Lean_Meta_splitSparseCasesOn___lam__0(v_val_1409_, v___x_1410_, v_xs_1411_, v_mvarId_1412_, v___x_29626__boxed_1422_, v_declName_1414_, v_hasTrace_boxed_1423_, v_____r_1416_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_);
lean_dec(v___y_1420_);
lean_dec_ref(v___y_1419_);
lean_dec(v___y_1418_);
lean_dec_ref(v___y_1417_);
lean_dec_ref(v_xs_1411_);
lean_dec_ref(v___x_1410_);
return v_res_1424_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4___lam__0(uint8_t v___y_1425_, lean_object* v_mvarId_1426_, lean_object* v___f_1427_, lean_object* v_val_1428_, lean_object* v___x_1429_, lean_object* v_fields_1430_, uint8_t v___x_1431_, lean_object* v_declName_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_){
_start:
{
lean_object* v___y_1439_; lean_object* v___y_1440_; lean_object* v___y_1441_; lean_object* v___y_1442_; lean_object* v___y_1443_; lean_object* v___y_1444_; lean_object* v___y_1454_; lean_object* v___y_1455_; lean_object* v___y_1456_; lean_object* v___y_1457_; 
if (v___y_1425_ == 0)
{
lean_object* v___x_1499_; 
lean_dec(v_declName_1432_);
lean_dec_ref(v_fields_1430_);
lean_dec_ref(v_val_1428_);
v___x_1499_ = l_Lean_MVarId_modifyTargetEqLHS(v_mvarId_1426_, v___f_1427_, v___y_1433_, v___y_1434_, v___y_1435_, v___y_1436_);
return v___x_1499_;
}
else
{
lean_object* v___x_1500_; lean_object* v___x_1501_; uint8_t v___x_1502_; 
lean_dec_ref(v___f_1427_);
v___x_1500_ = lean_array_get_size(v_fields_1430_);
v___x_1501_ = lean_unsigned_to_nat(1u);
v___x_1502_ = lean_nat_dec_eq(v___x_1500_, v___x_1501_);
if (v___x_1502_ == 0)
{
lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; 
v___x_1503_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1);
lean_inc_ref(v_fields_1430_);
v___x_1504_ = lean_array_to_list(v_fields_1430_);
v___x_1505_ = lean_box(0);
v___x_1506_ = l_List_mapTR_loop___at___00Lean_Meta_splitSparseCasesOn_spec__1(v___x_1504_, v___x_1505_);
v___x_1507_ = l_Lean_MessageData_ofList(v___x_1506_);
v___x_1508_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1508_, 0, v___x_1503_);
lean_ctor_set(v___x_1508_, 1, v___x_1507_);
v___x_1509_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1508_, v___y_1433_, v___y_1434_, v___y_1435_, v___y_1436_);
if (lean_ptr_tag(v___x_1509_) == 0)
{
lean_dec_ref_known(v___x_1509_, 1);
v___y_1454_ = v___y_1433_;
v___y_1455_ = v___y_1434_;
v___y_1456_ = v___y_1435_;
v___y_1457_ = v___y_1436_;
goto v___jp_1453_;
}
else
{
lean_object* v_a_1510_; lean_object* v___x_1512_; uint8_t v_isShared_1513_; uint8_t v_isSharedCheck_1517_; 
lean_dec(v_declName_1432_);
lean_dec_ref(v_fields_1430_);
lean_dec_ref(v_val_1428_);
lean_dec(v_mvarId_1426_);
v_a_1510_ = lean_ctor_get(v___x_1509_, 0);
v_isSharedCheck_1517_ = !lean_is_exclusive(v___x_1509_);
if (v_isSharedCheck_1517_ == 0)
{
v___x_1512_ = v___x_1509_;
v_isShared_1513_ = v_isSharedCheck_1517_;
goto v_resetjp_1511_;
}
else
{
lean_inc(v_a_1510_);
lean_dec(v___x_1509_);
v___x_1512_ = lean_box(0);
v_isShared_1513_ = v_isSharedCheck_1517_;
goto v_resetjp_1511_;
}
v_resetjp_1511_:
{
lean_object* v___x_1515_; 
if (v_isShared_1513_ == 0)
{
v___x_1515_ = v___x_1512_;
goto v_reusejp_1514_;
}
else
{
lean_object* v_reuseFailAlloc_1516_; 
v_reuseFailAlloc_1516_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1516_, 0, v_a_1510_);
v___x_1515_ = v_reuseFailAlloc_1516_;
goto v_reusejp_1514_;
}
v_reusejp_1514_:
{
return v___x_1515_;
}
}
}
}
else
{
v___y_1454_ = v___y_1433_;
v___y_1455_ = v___y_1434_;
v___y_1456_ = v___y_1435_;
v___y_1457_ = v___y_1436_;
goto v___jp_1453_;
}
}
v___jp_1438_:
{
lean_object* v_arity_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; 
v_arity_1445_ = lean_ctor_get(v_val_1428_, 2);
lean_inc(v_arity_1445_);
lean_dec_ref(v_val_1428_);
v___x_1446_ = lean_unsigned_to_nat(0u);
v___x_1447_ = l_Array_toSubarray___redArg(v___y_1444_, v___x_1446_, v_arity_1445_);
v___x_1448_ = l_Subarray_copy___redArg(v___x_1447_);
v___x_1449_ = l_Lean_mkAppN(v___y_1441_, v___x_1448_);
lean_dec_ref(v___x_1448_);
v___x_1450_ = lean_array_get(v___x_1429_, v_fields_1430_, v___x_1446_);
lean_dec_ref(v_fields_1430_);
v___x_1451_ = l_Lean_Expr_app___override(v___x_1449_, v___x_1450_);
v___x_1452_ = l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq(v_mvarId_1426_, v___x_1451_, v___x_1431_, v___y_1440_, v___y_1442_, v___y_1443_, v___y_1439_);
return v___x_1452_;
}
v___jp_1453_:
{
lean_object* v___x_1458_; 
v___x_1458_ = l_Lean_Meta_getSparseCasesOnEq(v_declName_1432_, v___y_1454_, v___y_1455_, v___y_1456_, v___y_1457_);
if (lean_ptr_tag(v___x_1458_) == 0)
{
lean_object* v_a_1459_; lean_object* v___x_1460_; 
v_a_1459_ = lean_ctor_get(v___x_1458_, 0);
lean_inc(v_a_1459_);
lean_dec_ref_known(v___x_1458_, 1);
lean_inc(v_mvarId_1426_);
v___x_1460_ = l_Lean_MVarId_getType(v_mvarId_1426_, v___y_1454_, v___y_1455_, v___y_1456_, v___y_1457_);
if (lean_ptr_tag(v___x_1460_) == 0)
{
lean_object* v_a_1461_; lean_object* v___x_1462_; 
v_a_1461_ = lean_ctor_get(v___x_1460_, 0);
lean_inc(v_a_1461_);
lean_dec_ref_known(v___x_1460_, 1);
v___x_1462_ = l_Lean_Meta_matchEqHEqLHS_x3f(v_a_1461_, v___y_1454_, v___y_1455_, v___y_1456_, v___y_1457_);
if (lean_ptr_tag(v___x_1462_) == 0)
{
lean_object* v_a_1463_; 
v_a_1463_ = lean_ctor_get(v___x_1462_, 0);
lean_inc(v_a_1463_);
lean_dec_ref_known(v___x_1462_, 1);
if (lean_obj_tag(v_a_1463_) == 1)
{
lean_object* v_val_1464_; lean_object* v_snd_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; uint8_t v___x_1469_; 
v_val_1464_ = lean_ctor_get(v_a_1463_, 0);
lean_inc(v_val_1464_);
lean_dec_ref_known(v_a_1463_, 1);
v_snd_1465_ = lean_ctor_get(v_val_1464_, 1);
lean_inc(v_snd_1465_);
lean_dec(v_val_1464_);
v___x_1466_ = l_Lean_Expr_getAppFn(v_snd_1465_);
v___x_1467_ = l_Lean_Expr_constLevels_x21(v___x_1466_);
lean_dec_ref(v___x_1466_);
v___x_1468_ = l_Lean_mkConst(v_a_1459_, v___x_1467_);
v___x_1469_ = l_Lean_Expr_isApp(v_snd_1465_);
if (v___x_1469_ == 0)
{
lean_object* v___x_1470_; 
lean_dec(v_snd_1465_);
v___x_1470_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__0));
v___y_1439_ = v___y_1457_;
v___y_1440_ = v___y_1454_;
v___y_1441_ = v___x_1468_;
v___y_1442_ = v___y_1455_;
v___y_1443_ = v___y_1456_;
v___y_1444_ = v___x_1470_;
goto v___jp_1438_;
}
else
{
lean_object* v___x_1471_; lean_object* v___x_1472_; 
v___x_1471_ = l_Lean_Expr_getAppNumArgs(v_snd_1465_);
v___x_1472_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1471_, v_snd_1465_);
lean_dec(v_snd_1465_);
lean_dec(v___x_1471_);
v___y_1439_ = v___y_1457_;
v___y_1440_ = v___y_1454_;
v___y_1441_ = v___x_1468_;
v___y_1442_ = v___y_1455_;
v___y_1443_ = v___y_1456_;
v___y_1444_ = v___x_1472_;
goto v___jp_1438_;
}
}
else
{
lean_object* v___x_1473_; lean_object* v___x_1474_; 
lean_dec(v_a_1463_);
lean_dec(v_a_1459_);
lean_dec_ref(v_fields_1430_);
lean_dec_ref(v_val_1428_);
lean_dec(v_mvarId_1426_);
v___x_1473_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__15, &l_Lean_Meta_reduceSparseCasesOn___closed__15_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__15);
v___x_1474_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1473_, v___y_1454_, v___y_1455_, v___y_1456_, v___y_1457_);
return v___x_1474_;
}
}
else
{
lean_object* v_a_1475_; lean_object* v___x_1477_; uint8_t v_isShared_1478_; uint8_t v_isSharedCheck_1482_; 
lean_dec(v_a_1459_);
lean_dec_ref(v_fields_1430_);
lean_dec_ref(v_val_1428_);
lean_dec(v_mvarId_1426_);
v_a_1475_ = lean_ctor_get(v___x_1462_, 0);
v_isSharedCheck_1482_ = !lean_is_exclusive(v___x_1462_);
if (v_isSharedCheck_1482_ == 0)
{
v___x_1477_ = v___x_1462_;
v_isShared_1478_ = v_isSharedCheck_1482_;
goto v_resetjp_1476_;
}
else
{
lean_inc(v_a_1475_);
lean_dec(v___x_1462_);
v___x_1477_ = lean_box(0);
v_isShared_1478_ = v_isSharedCheck_1482_;
goto v_resetjp_1476_;
}
v_resetjp_1476_:
{
lean_object* v___x_1480_; 
if (v_isShared_1478_ == 0)
{
v___x_1480_ = v___x_1477_;
goto v_reusejp_1479_;
}
else
{
lean_object* v_reuseFailAlloc_1481_; 
v_reuseFailAlloc_1481_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1481_, 0, v_a_1475_);
v___x_1480_ = v_reuseFailAlloc_1481_;
goto v_reusejp_1479_;
}
v_reusejp_1479_:
{
return v___x_1480_;
}
}
}
}
else
{
lean_object* v_a_1483_; lean_object* v___x_1485_; uint8_t v_isShared_1486_; uint8_t v_isSharedCheck_1490_; 
lean_dec(v_a_1459_);
lean_dec_ref(v_fields_1430_);
lean_dec_ref(v_val_1428_);
lean_dec(v_mvarId_1426_);
v_a_1483_ = lean_ctor_get(v___x_1460_, 0);
v_isSharedCheck_1490_ = !lean_is_exclusive(v___x_1460_);
if (v_isSharedCheck_1490_ == 0)
{
v___x_1485_ = v___x_1460_;
v_isShared_1486_ = v_isSharedCheck_1490_;
goto v_resetjp_1484_;
}
else
{
lean_inc(v_a_1483_);
lean_dec(v___x_1460_);
v___x_1485_ = lean_box(0);
v_isShared_1486_ = v_isSharedCheck_1490_;
goto v_resetjp_1484_;
}
v_resetjp_1484_:
{
lean_object* v___x_1488_; 
if (v_isShared_1486_ == 0)
{
v___x_1488_ = v___x_1485_;
goto v_reusejp_1487_;
}
else
{
lean_object* v_reuseFailAlloc_1489_; 
v_reuseFailAlloc_1489_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1489_, 0, v_a_1483_);
v___x_1488_ = v_reuseFailAlloc_1489_;
goto v_reusejp_1487_;
}
v_reusejp_1487_:
{
return v___x_1488_;
}
}
}
}
else
{
lean_object* v_a_1491_; lean_object* v___x_1493_; uint8_t v_isShared_1494_; uint8_t v_isSharedCheck_1498_; 
lean_dec_ref(v_fields_1430_);
lean_dec_ref(v_val_1428_);
lean_dec(v_mvarId_1426_);
v_a_1491_ = lean_ctor_get(v___x_1458_, 0);
v_isSharedCheck_1498_ = !lean_is_exclusive(v___x_1458_);
if (v_isSharedCheck_1498_ == 0)
{
v___x_1493_ = v___x_1458_;
v_isShared_1494_ = v_isSharedCheck_1498_;
goto v_resetjp_1492_;
}
else
{
lean_inc(v_a_1491_);
lean_dec(v___x_1458_);
v___x_1493_ = lean_box(0);
v_isShared_1494_ = v_isSharedCheck_1498_;
goto v_resetjp_1492_;
}
v_resetjp_1492_:
{
lean_object* v___x_1496_; 
if (v_isShared_1494_ == 0)
{
v___x_1496_ = v___x_1493_;
goto v_reusejp_1495_;
}
else
{
lean_object* v_reuseFailAlloc_1497_; 
v_reuseFailAlloc_1497_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1497_, 0, v_a_1491_);
v___x_1496_ = v_reuseFailAlloc_1497_;
goto v_reusejp_1495_;
}
v_reusejp_1495_:
{
return v___x_1496_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4___lam__0___boxed(lean_object* v___y_1518_, lean_object* v_mvarId_1519_, lean_object* v___f_1520_, lean_object* v_val_1521_, lean_object* v___x_1522_, lean_object* v_fields_1523_, lean_object* v___x_1524_, lean_object* v_declName_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_, lean_object* v___y_1529_, lean_object* v___y_1530_){
_start:
{
uint8_t v___y_29777__boxed_1531_; uint8_t v___x_29781__boxed_1532_; lean_object* v_res_1533_; 
v___y_29777__boxed_1531_ = lean_unbox(v___y_1518_);
v___x_29781__boxed_1532_ = lean_unbox(v___x_1524_);
v_res_1533_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4___lam__0(v___y_29777__boxed_1531_, v_mvarId_1519_, v___f_1520_, v_val_1521_, v___x_1522_, v_fields_1523_, v___x_29781__boxed_1532_, v_declName_1525_, v___y_1526_, v___y_1527_, v___y_1528_, v___y_1529_);
lean_dec(v___y_1529_);
lean_dec_ref(v___y_1528_);
lean_dec(v___y_1527_);
lean_dec_ref(v___y_1526_);
lean_dec_ref(v___x_1522_);
return v_res_1533_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4(lean_object* v_declName_1534_, lean_object* v_val_1535_, uint8_t v___x_1536_, size_t v_sz_1537_, size_t v_i_1538_, lean_object* v_bs_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_){
_start:
{
uint8_t v___x_1545_; 
v___x_1545_ = lean_usize_dec_lt(v_i_1538_, v_sz_1537_);
if (v___x_1545_ == 0)
{
lean_object* v___x_1546_; 
lean_dec_ref(v_val_1535_);
lean_dec(v_declName_1534_);
v___x_1546_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1546_, 0, v_bs_1539_);
return v___x_1546_;
}
else
{
lean_object* v_v_1547_; lean_object* v_toInductionSubgoal_1548_; lean_object* v_ctorName_1549_; lean_object* v_mvarId_1550_; lean_object* v_fields_1551_; lean_object* v___f_1552_; lean_object* v___x_1553_; uint8_t v___x_1554_; lean_object* v___x_1555_; lean_object* v_bs_x27_1556_; uint8_t v___y_1558_; 
v_v_1547_ = lean_array_uget_borrowed(v_bs_1539_, v_i_1538_);
v_toInductionSubgoal_1548_ = lean_ctor_get(v_v_1547_, 0);
v_ctorName_1549_ = lean_ctor_get(v_v_1547_, 1);
lean_inc(v_ctorName_1549_);
v_mvarId_1550_ = lean_ctor_get(v_toInductionSubgoal_1548_, 0);
lean_inc(v_mvarId_1550_);
v_fields_1551_ = lean_ctor_get(v_toInductionSubgoal_1548_, 1);
lean_inc_ref(v_fields_1551_);
v___f_1552_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__0));
v___x_1553_ = l_Lean_instInhabitedExpr;
v___x_1554_ = 0;
v___x_1555_ = lean_unsigned_to_nat(0u);
v_bs_x27_1556_ = lean_array_uset(v_bs_1539_, v_i_1538_, v___x_1555_);
if (!lean_is_scalar(v_ctorName_1549_))
{
lean_dec_ref_known(v_ctorName_1549_, 1);
v___y_1558_ = v___x_1554_;
goto v___jp_1557_;
}
else
{
v___y_1558_ = v___x_1536_;
goto v___jp_1557_;
}
v___jp_1557_:
{
lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v___y_1561_; lean_object* v___x_1562_; 
v___x_1559_ = lean_box(v___y_1558_);
v___x_1560_ = lean_box(v___x_1554_);
lean_inc(v_declName_1534_);
lean_inc_ref(v_val_1535_);
lean_inc(v_mvarId_1550_);
v___y_1561_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4___lam__0___boxed), 13, 8);
lean_closure_set(v___y_1561_, 0, v___x_1559_);
lean_closure_set(v___y_1561_, 1, v_mvarId_1550_);
lean_closure_set(v___y_1561_, 2, v___f_1552_);
lean_closure_set(v___y_1561_, 3, v_val_1535_);
lean_closure_set(v___y_1561_, 4, v___x_1553_);
lean_closure_set(v___y_1561_, 5, v_fields_1551_);
lean_closure_set(v___y_1561_, 6, v___x_1560_);
lean_closure_set(v___y_1561_, 7, v_declName_1534_);
v___x_1562_ = l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___redArg(v_mvarId_1550_, v___y_1561_, v___y_1540_, v___y_1541_, v___y_1542_, v___y_1543_);
if (lean_ptr_tag(v___x_1562_) == 0)
{
lean_object* v_a_1563_; size_t v___x_1564_; size_t v___x_1565_; lean_object* v___x_1566_; 
v_a_1563_ = lean_ctor_get(v___x_1562_, 0);
lean_inc(v_a_1563_);
lean_dec_ref_known(v___x_1562_, 1);
v___x_1564_ = ((size_t)1ULL);
v___x_1565_ = lean_usize_add(v_i_1538_, v___x_1564_);
v___x_1566_ = lean_array_uset(v_bs_x27_1556_, v_i_1538_, v_a_1563_);
v_i_1538_ = v___x_1565_;
v_bs_1539_ = v___x_1566_;
goto _start;
}
else
{
lean_object* v_a_1568_; lean_object* v___x_1570_; uint8_t v_isShared_1571_; uint8_t v_isSharedCheck_1575_; 
lean_dec_ref(v_bs_x27_1556_);
lean_dec_ref(v_val_1535_);
lean_dec(v_declName_1534_);
v_a_1568_ = lean_ctor_get(v___x_1562_, 0);
v_isSharedCheck_1575_ = !lean_is_exclusive(v___x_1562_);
if (v_isSharedCheck_1575_ == 0)
{
v___x_1570_ = v___x_1562_;
v_isShared_1571_ = v_isSharedCheck_1575_;
goto v_resetjp_1569_;
}
else
{
lean_inc(v_a_1568_);
lean_dec(v___x_1562_);
v___x_1570_ = lean_box(0);
v_isShared_1571_ = v_isSharedCheck_1575_;
goto v_resetjp_1569_;
}
v_resetjp_1569_:
{
lean_object* v___x_1573_; 
if (v_isShared_1571_ == 0)
{
v___x_1573_ = v___x_1570_;
goto v_reusejp_1572_;
}
else
{
lean_object* v_reuseFailAlloc_1574_; 
v_reuseFailAlloc_1574_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1574_, 0, v_a_1568_);
v___x_1573_ = v_reuseFailAlloc_1574_;
goto v_reusejp_1572_;
}
v_reusejp_1572_:
{
return v___x_1573_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4___boxed(lean_object* v_declName_1576_, lean_object* v_val_1577_, lean_object* v___x_1578_, lean_object* v_sz_1579_, lean_object* v_i_1580_, lean_object* v_bs_1581_, lean_object* v___y_1582_, lean_object* v___y_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_){
_start:
{
uint8_t v___x_29976__boxed_1587_; size_t v_sz_boxed_1588_; size_t v_i_boxed_1589_; lean_object* v_res_1590_; 
v___x_29976__boxed_1587_ = lean_unbox(v___x_1578_);
v_sz_boxed_1588_ = lean_unbox_usize(v_sz_1579_);
lean_dec(v_sz_1579_);
v_i_boxed_1589_ = lean_unbox_usize(v_i_1580_);
lean_dec(v_i_1580_);
v_res_1590_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4(v_declName_1576_, v_val_1577_, v___x_29976__boxed_1587_, v_sz_boxed_1588_, v_i_boxed_1589_, v_bs_1581_, v___y_1582_, v___y_1583_, v___y_1584_, v___y_1585_);
lean_dec(v___y_1585_);
lean_dec_ref(v___y_1584_);
lean_dec(v___y_1583_);
lean_dec_ref(v___y_1582_);
return v_res_1590_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___lam__2(lean_object* v_val_1591_, lean_object* v___x_1592_, lean_object* v_xs_1593_, lean_object* v_mvarId_1594_, lean_object* v_declName_1595_, uint8_t v___x_1596_, lean_object* v_____r_1597_, lean_object* v___y_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_){
_start:
{
lean_object* v___y_1604_; lean_object* v___y_1605_; lean_object* v___y_1606_; lean_object* v___y_1607_; lean_object* v___y_1608_; lean_object* v___y_1609_; lean_object* v_majorPos_1628_; lean_object* v_arity_1629_; lean_object* v_insterestingCtors_1630_; lean_object* v___y_1632_; lean_object* v___y_1633_; lean_object* v___y_1634_; lean_object* v___y_1635_; lean_object* v___x_1650_; uint8_t v___x_1651_; 
v_majorPos_1628_ = lean_ctor_get(v_val_1591_, 1);
v_arity_1629_ = lean_ctor_get(v_val_1591_, 2);
v_insterestingCtors_1630_ = lean_ctor_get(v_val_1591_, 3);
v___x_1650_ = lean_array_get_size(v_xs_1593_);
v___x_1651_ = lean_nat_dec_lt(v___x_1650_, v_arity_1629_);
if (v___x_1651_ == 0)
{
v___y_1632_ = v___y_1598_;
v___y_1633_ = v___y_1599_;
v___y_1634_ = v___y_1600_;
v___y_1635_ = v___y_1601_;
goto v___jp_1631_;
}
else
{
lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v_a_1654_; lean_object* v___x_1656_; uint8_t v_isShared_1657_; uint8_t v_isSharedCheck_1661_; 
lean_dec(v_declName_1595_);
lean_dec(v_mvarId_1594_);
lean_dec_ref(v_val_1591_);
v___x_1652_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1, &l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1_once, _init_l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1);
v___x_1653_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1652_, v___y_1598_, v___y_1599_, v___y_1600_, v___y_1601_);
v_a_1654_ = lean_ctor_get(v___x_1653_, 0);
v_isSharedCheck_1661_ = !lean_is_exclusive(v___x_1653_);
if (v_isSharedCheck_1661_ == 0)
{
v___x_1656_ = v___x_1653_;
v_isShared_1657_ = v_isSharedCheck_1661_;
goto v_resetjp_1655_;
}
else
{
lean_inc(v_a_1654_);
lean_dec(v___x_1653_);
v___x_1656_ = lean_box(0);
v_isShared_1657_ = v_isSharedCheck_1661_;
goto v_resetjp_1655_;
}
v_resetjp_1655_:
{
lean_object* v___x_1659_; 
if (v_isShared_1657_ == 0)
{
v___x_1659_ = v___x_1656_;
goto v_reusejp_1658_;
}
else
{
lean_object* v_reuseFailAlloc_1660_; 
v_reuseFailAlloc_1660_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1660_, 0, v_a_1654_);
v___x_1659_ = v_reuseFailAlloc_1660_;
goto v_reusejp_1658_;
}
v_reusejp_1658_:
{
return v___x_1659_;
}
}
}
v___jp_1603_:
{
lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; uint8_t v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; 
v___x_1610_ = lean_array_get_borrowed(v___x_1592_, v_xs_1593_, v___y_1604_);
lean_dec(v___y_1604_);
v___x_1611_ = l_Lean_Expr_fvarId_x21(v___x_1610_);
v___x_1612_ = ((lean_object*)(l_Lean_Meta_splitSparseCasesOn___lam__0___closed__0));
v___x_1613_ = 0;
v___x_1614_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1614_, 0, v___y_1605_);
v___x_1615_ = l_Lean_MVarId_cases(v_mvarId_1594_, v___x_1611_, v___x_1612_, v___x_1613_, v___x_1614_, v___x_1613_, v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_);
if (lean_ptr_tag(v___x_1615_) == 0)
{
lean_object* v_a_1616_; size_t v_sz_1617_; size_t v___x_1618_; lean_object* v___x_1619_; 
v_a_1616_ = lean_ctor_get(v___x_1615_, 0);
lean_inc(v_a_1616_);
lean_dec_ref_known(v___x_1615_, 1);
v_sz_1617_ = lean_array_size(v_a_1616_);
v___x_1618_ = ((size_t)0ULL);
v___x_1619_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__4(v_declName_1595_, v_val_1591_, v___x_1596_, v_sz_1617_, v___x_1618_, v_a_1616_, v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_);
return v___x_1619_;
}
else
{
lean_object* v_a_1620_; lean_object* v___x_1622_; uint8_t v_isShared_1623_; uint8_t v_isSharedCheck_1627_; 
lean_dec(v_declName_1595_);
lean_dec_ref(v_val_1591_);
v_a_1620_ = lean_ctor_get(v___x_1615_, 0);
v_isSharedCheck_1627_ = !lean_is_exclusive(v___x_1615_);
if (v_isSharedCheck_1627_ == 0)
{
v___x_1622_ = v___x_1615_;
v_isShared_1623_ = v_isSharedCheck_1627_;
goto v_resetjp_1621_;
}
else
{
lean_inc(v_a_1620_);
lean_dec(v___x_1615_);
v___x_1622_ = lean_box(0);
v_isShared_1623_ = v_isSharedCheck_1627_;
goto v_resetjp_1621_;
}
v_resetjp_1621_:
{
lean_object* v___x_1625_; 
if (v_isShared_1623_ == 0)
{
v___x_1625_ = v___x_1622_;
goto v_reusejp_1624_;
}
else
{
lean_object* v_reuseFailAlloc_1626_; 
v_reuseFailAlloc_1626_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1626_, 0, v_a_1620_);
v___x_1625_ = v_reuseFailAlloc_1626_;
goto v_reusejp_1624_;
}
v_reusejp_1624_:
{
return v___x_1625_;
}
}
}
}
v___jp_1631_:
{
lean_object* v___x_1636_; uint8_t v___x_1637_; 
v___x_1636_ = lean_array_get_borrowed(v___x_1592_, v_xs_1593_, v_majorPos_1628_);
v___x_1637_ = l_Lean_Expr_isFVar(v___x_1636_);
if (v___x_1637_ == 0)
{
lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v_a_1642_; lean_object* v___x_1644_; uint8_t v_isShared_1645_; uint8_t v_isSharedCheck_1649_; 
lean_dec(v_declName_1595_);
lean_dec(v_mvarId_1594_);
lean_dec_ref(v_val_1591_);
v___x_1638_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2, &l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2_once, _init_l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2);
lean_inc(v___x_1636_);
v___x_1639_ = l_Lean_indentExpr(v___x_1636_);
v___x_1640_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1640_, 0, v___x_1638_);
lean_ctor_set(v___x_1640_, 1, v___x_1639_);
v___x_1641_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1640_, v___y_1632_, v___y_1633_, v___y_1634_, v___y_1635_);
v_a_1642_ = lean_ctor_get(v___x_1641_, 0);
v_isSharedCheck_1649_ = !lean_is_exclusive(v___x_1641_);
if (v_isSharedCheck_1649_ == 0)
{
v___x_1644_ = v___x_1641_;
v_isShared_1645_ = v_isSharedCheck_1649_;
goto v_resetjp_1643_;
}
else
{
lean_inc(v_a_1642_);
lean_dec(v___x_1641_);
v___x_1644_ = lean_box(0);
v_isShared_1645_ = v_isSharedCheck_1649_;
goto v_resetjp_1643_;
}
v_resetjp_1643_:
{
lean_object* v___x_1647_; 
if (v_isShared_1645_ == 0)
{
v___x_1647_ = v___x_1644_;
goto v_reusejp_1646_;
}
else
{
lean_object* v_reuseFailAlloc_1648_; 
v_reuseFailAlloc_1648_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1648_, 0, v_a_1642_);
v___x_1647_ = v_reuseFailAlloc_1648_;
goto v_reusejp_1646_;
}
v_reusejp_1646_:
{
return v___x_1647_;
}
}
}
else
{
lean_inc_ref(v_insterestingCtors_1630_);
lean_inc(v_majorPos_1628_);
v___y_1604_ = v_majorPos_1628_;
v___y_1605_ = v_insterestingCtors_1630_;
v___y_1606_ = v___y_1632_;
v___y_1607_ = v___y_1633_;
v___y_1608_ = v___y_1634_;
v___y_1609_ = v___y_1635_;
goto v___jp_1603_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___lam__2___boxed(lean_object* v_val_1662_, lean_object* v___x_1663_, lean_object* v_xs_1664_, lean_object* v_mvarId_1665_, lean_object* v_declName_1666_, lean_object* v___x_1667_, lean_object* v_____r_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_){
_start:
{
uint8_t v___x_30060__boxed_1674_; lean_object* v_res_1675_; 
v___x_30060__boxed_1674_ = lean_unbox(v___x_1667_);
v_res_1675_ = l_Lean_Meta_splitSparseCasesOn___lam__2(v_val_1662_, v___x_1663_, v_xs_1664_, v_mvarId_1665_, v_declName_1666_, v___x_30060__boxed_1674_, v_____r_1668_, v___y_1669_, v___y_1670_, v___y_1671_, v___y_1672_);
lean_dec(v___y_1672_);
lean_dec_ref(v___y_1671_);
lean_dec(v___y_1670_);
lean_dec_ref(v___y_1669_);
lean_dec_ref(v_xs_1664_);
lean_dec_ref(v___x_1663_);
return v_res_1675_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3___lam__0(uint8_t v___y_1676_, lean_object* v_mvarId_1677_, lean_object* v___f_1678_, lean_object* v_val_1679_, lean_object* v___x_1680_, lean_object* v_fields_1681_, uint8_t v___x_1682_, lean_object* v_declName_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_, lean_object* v___y_1686_, lean_object* v___y_1687_){
_start:
{
lean_object* v___y_1690_; lean_object* v___y_1691_; lean_object* v___y_1692_; lean_object* v___y_1693_; lean_object* v___y_1694_; lean_object* v___y_1695_; lean_object* v___y_1705_; lean_object* v___y_1706_; lean_object* v___y_1707_; lean_object* v___y_1708_; 
if (v___y_1676_ == 0)
{
lean_object* v___x_1750_; 
lean_dec(v_declName_1683_);
lean_dec_ref(v_fields_1681_);
lean_dec_ref(v_val_1679_);
v___x_1750_ = l_Lean_MVarId_modifyTargetEqLHS(v_mvarId_1677_, v___f_1678_, v___y_1684_, v___y_1685_, v___y_1686_, v___y_1687_);
return v___x_1750_;
}
else
{
lean_object* v___x_1751_; lean_object* v___x_1752_; uint8_t v___x_1753_; 
lean_dec_ref(v___f_1678_);
v___x_1751_ = lean_array_get_size(v_fields_1681_);
v___x_1752_ = lean_unsigned_to_nat(1u);
v___x_1753_ = lean_nat_dec_eq(v___x_1751_, v___x_1752_);
if (v___x_1753_ == 0)
{
lean_object* v___x_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; 
v___x_1754_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__5___lam__0___closed__1);
lean_inc_ref(v_fields_1681_);
v___x_1755_ = lean_array_to_list(v_fields_1681_);
v___x_1756_ = lean_box(0);
v___x_1757_ = l_List_mapTR_loop___at___00Lean_Meta_splitSparseCasesOn_spec__1(v___x_1755_, v___x_1756_);
v___x_1758_ = l_Lean_MessageData_ofList(v___x_1757_);
v___x_1759_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1759_, 0, v___x_1754_);
lean_ctor_set(v___x_1759_, 1, v___x_1758_);
v___x_1760_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1759_, v___y_1684_, v___y_1685_, v___y_1686_, v___y_1687_);
if (lean_ptr_tag(v___x_1760_) == 0)
{
lean_dec_ref_known(v___x_1760_, 1);
v___y_1705_ = v___y_1684_;
v___y_1706_ = v___y_1685_;
v___y_1707_ = v___y_1686_;
v___y_1708_ = v___y_1687_;
goto v___jp_1704_;
}
else
{
lean_object* v_a_1761_; lean_object* v___x_1763_; uint8_t v_isShared_1764_; uint8_t v_isSharedCheck_1768_; 
lean_dec(v_declName_1683_);
lean_dec_ref(v_fields_1681_);
lean_dec_ref(v_val_1679_);
lean_dec(v_mvarId_1677_);
v_a_1761_ = lean_ctor_get(v___x_1760_, 0);
v_isSharedCheck_1768_ = !lean_is_exclusive(v___x_1760_);
if (v_isSharedCheck_1768_ == 0)
{
v___x_1763_ = v___x_1760_;
v_isShared_1764_ = v_isSharedCheck_1768_;
goto v_resetjp_1762_;
}
else
{
lean_inc(v_a_1761_);
lean_dec(v___x_1760_);
v___x_1763_ = lean_box(0);
v_isShared_1764_ = v_isSharedCheck_1768_;
goto v_resetjp_1762_;
}
v_resetjp_1762_:
{
lean_object* v___x_1766_; 
if (v_isShared_1764_ == 0)
{
v___x_1766_ = v___x_1763_;
goto v_reusejp_1765_;
}
else
{
lean_object* v_reuseFailAlloc_1767_; 
v_reuseFailAlloc_1767_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1767_, 0, v_a_1761_);
v___x_1766_ = v_reuseFailAlloc_1767_;
goto v_reusejp_1765_;
}
v_reusejp_1765_:
{
return v___x_1766_;
}
}
}
}
else
{
v___y_1705_ = v___y_1684_;
v___y_1706_ = v___y_1685_;
v___y_1707_ = v___y_1686_;
v___y_1708_ = v___y_1687_;
goto v___jp_1704_;
}
}
v___jp_1689_:
{
lean_object* v_arity_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; 
v_arity_1696_ = lean_ctor_get(v_val_1679_, 2);
lean_inc(v_arity_1696_);
lean_dec_ref(v_val_1679_);
v___x_1697_ = lean_unsigned_to_nat(0u);
v___x_1698_ = l_Array_toSubarray___redArg(v___y_1695_, v___x_1697_, v_arity_1696_);
v___x_1699_ = l_Subarray_copy___redArg(v___x_1698_);
v___x_1700_ = l_Lean_mkAppN(v___y_1693_, v___x_1699_);
lean_dec_ref(v___x_1699_);
v___x_1701_ = lean_array_get(v___x_1680_, v_fields_1681_, v___x_1697_);
lean_dec_ref(v_fields_1681_);
v___x_1702_ = l_Lean_Expr_app___override(v___x_1700_, v___x_1701_);
v___x_1703_ = l___private_Lean_Meta_SplitSparseCasesOn_0__Lean_Meta_rewriteGoalUsingEq(v_mvarId_1677_, v___x_1702_, v___x_1682_, v___y_1690_, v___y_1694_, v___y_1691_, v___y_1692_);
return v___x_1703_;
}
v___jp_1704_:
{
lean_object* v___x_1709_; 
v___x_1709_ = l_Lean_Meta_getSparseCasesOnEq(v_declName_1683_, v___y_1705_, v___y_1706_, v___y_1707_, v___y_1708_);
if (lean_ptr_tag(v___x_1709_) == 0)
{
lean_object* v_a_1710_; lean_object* v___x_1711_; 
v_a_1710_ = lean_ctor_get(v___x_1709_, 0);
lean_inc(v_a_1710_);
lean_dec_ref_known(v___x_1709_, 1);
lean_inc(v_mvarId_1677_);
v___x_1711_ = l_Lean_MVarId_getType(v_mvarId_1677_, v___y_1705_, v___y_1706_, v___y_1707_, v___y_1708_);
if (lean_ptr_tag(v___x_1711_) == 0)
{
lean_object* v_a_1712_; lean_object* v___x_1713_; 
v_a_1712_ = lean_ctor_get(v___x_1711_, 0);
lean_inc(v_a_1712_);
lean_dec_ref_known(v___x_1711_, 1);
v___x_1713_ = l_Lean_Meta_matchEqHEqLHS_x3f(v_a_1712_, v___y_1705_, v___y_1706_, v___y_1707_, v___y_1708_);
if (lean_ptr_tag(v___x_1713_) == 0)
{
lean_object* v_a_1714_; 
v_a_1714_ = lean_ctor_get(v___x_1713_, 0);
lean_inc(v_a_1714_);
lean_dec_ref_known(v___x_1713_, 1);
if (lean_obj_tag(v_a_1714_) == 1)
{
lean_object* v_val_1715_; lean_object* v_snd_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; uint8_t v___x_1720_; 
v_val_1715_ = lean_ctor_get(v_a_1714_, 0);
lean_inc(v_val_1715_);
lean_dec_ref_known(v_a_1714_, 1);
v_snd_1716_ = lean_ctor_get(v_val_1715_, 1);
lean_inc(v_snd_1716_);
lean_dec(v_val_1715_);
v___x_1717_ = l_Lean_Expr_getAppFn(v_snd_1716_);
v___x_1718_ = l_Lean_Expr_constLevels_x21(v___x_1717_);
lean_dec_ref(v___x_1717_);
v___x_1719_ = l_Lean_mkConst(v_a_1710_, v___x_1718_);
v___x_1720_ = l_Lean_Expr_isApp(v_snd_1716_);
if (v___x_1720_ == 0)
{
lean_object* v___x_1721_; 
lean_dec(v_snd_1716_);
v___x_1721_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__0));
v___y_1690_ = v___y_1705_;
v___y_1691_ = v___y_1707_;
v___y_1692_ = v___y_1708_;
v___y_1693_ = v___x_1719_;
v___y_1694_ = v___y_1706_;
v___y_1695_ = v___x_1721_;
goto v___jp_1689_;
}
else
{
lean_object* v___x_1722_; lean_object* v___x_1723_; 
v___x_1722_ = l_Lean_Expr_getAppNumArgs(v_snd_1716_);
v___x_1723_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1722_, v_snd_1716_);
lean_dec(v_snd_1716_);
lean_dec(v___x_1722_);
v___y_1690_ = v___y_1705_;
v___y_1691_ = v___y_1707_;
v___y_1692_ = v___y_1708_;
v___y_1693_ = v___x_1719_;
v___y_1694_ = v___y_1706_;
v___y_1695_ = v___x_1723_;
goto v___jp_1689_;
}
}
else
{
lean_object* v___x_1724_; lean_object* v___x_1725_; 
lean_dec(v_a_1714_);
lean_dec(v_a_1710_);
lean_dec_ref(v_fields_1681_);
lean_dec_ref(v_val_1679_);
lean_dec(v_mvarId_1677_);
v___x_1724_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__15, &l_Lean_Meta_reduceSparseCasesOn___closed__15_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__15);
v___x_1725_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_1724_, v___y_1705_, v___y_1706_, v___y_1707_, v___y_1708_);
return v___x_1725_;
}
}
else
{
lean_object* v_a_1726_; lean_object* v___x_1728_; uint8_t v_isShared_1729_; uint8_t v_isSharedCheck_1733_; 
lean_dec(v_a_1710_);
lean_dec_ref(v_fields_1681_);
lean_dec_ref(v_val_1679_);
lean_dec(v_mvarId_1677_);
v_a_1726_ = lean_ctor_get(v___x_1713_, 0);
v_isSharedCheck_1733_ = !lean_is_exclusive(v___x_1713_);
if (v_isSharedCheck_1733_ == 0)
{
v___x_1728_ = v___x_1713_;
v_isShared_1729_ = v_isSharedCheck_1733_;
goto v_resetjp_1727_;
}
else
{
lean_inc(v_a_1726_);
lean_dec(v___x_1713_);
v___x_1728_ = lean_box(0);
v_isShared_1729_ = v_isSharedCheck_1733_;
goto v_resetjp_1727_;
}
v_resetjp_1727_:
{
lean_object* v___x_1731_; 
if (v_isShared_1729_ == 0)
{
v___x_1731_ = v___x_1728_;
goto v_reusejp_1730_;
}
else
{
lean_object* v_reuseFailAlloc_1732_; 
v_reuseFailAlloc_1732_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1732_, 0, v_a_1726_);
v___x_1731_ = v_reuseFailAlloc_1732_;
goto v_reusejp_1730_;
}
v_reusejp_1730_:
{
return v___x_1731_;
}
}
}
}
else
{
lean_object* v_a_1734_; lean_object* v___x_1736_; uint8_t v_isShared_1737_; uint8_t v_isSharedCheck_1741_; 
lean_dec(v_a_1710_);
lean_dec_ref(v_fields_1681_);
lean_dec_ref(v_val_1679_);
lean_dec(v_mvarId_1677_);
v_a_1734_ = lean_ctor_get(v___x_1711_, 0);
v_isSharedCheck_1741_ = !lean_is_exclusive(v___x_1711_);
if (v_isSharedCheck_1741_ == 0)
{
v___x_1736_ = v___x_1711_;
v_isShared_1737_ = v_isSharedCheck_1741_;
goto v_resetjp_1735_;
}
else
{
lean_inc(v_a_1734_);
lean_dec(v___x_1711_);
v___x_1736_ = lean_box(0);
v_isShared_1737_ = v_isSharedCheck_1741_;
goto v_resetjp_1735_;
}
v_resetjp_1735_:
{
lean_object* v___x_1739_; 
if (v_isShared_1737_ == 0)
{
v___x_1739_ = v___x_1736_;
goto v_reusejp_1738_;
}
else
{
lean_object* v_reuseFailAlloc_1740_; 
v_reuseFailAlloc_1740_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1740_, 0, v_a_1734_);
v___x_1739_ = v_reuseFailAlloc_1740_;
goto v_reusejp_1738_;
}
v_reusejp_1738_:
{
return v___x_1739_;
}
}
}
}
else
{
lean_object* v_a_1742_; lean_object* v___x_1744_; uint8_t v_isShared_1745_; uint8_t v_isSharedCheck_1749_; 
lean_dec_ref(v_fields_1681_);
lean_dec_ref(v_val_1679_);
lean_dec(v_mvarId_1677_);
v_a_1742_ = lean_ctor_get(v___x_1709_, 0);
v_isSharedCheck_1749_ = !lean_is_exclusive(v___x_1709_);
if (v_isSharedCheck_1749_ == 0)
{
v___x_1744_ = v___x_1709_;
v_isShared_1745_ = v_isSharedCheck_1749_;
goto v_resetjp_1743_;
}
else
{
lean_inc(v_a_1742_);
lean_dec(v___x_1709_);
v___x_1744_ = lean_box(0);
v_isShared_1745_ = v_isSharedCheck_1749_;
goto v_resetjp_1743_;
}
v_resetjp_1743_:
{
lean_object* v___x_1747_; 
if (v_isShared_1745_ == 0)
{
v___x_1747_ = v___x_1744_;
goto v_reusejp_1746_;
}
else
{
lean_object* v_reuseFailAlloc_1748_; 
v_reuseFailAlloc_1748_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1748_, 0, v_a_1742_);
v___x_1747_ = v_reuseFailAlloc_1748_;
goto v_reusejp_1746_;
}
v_reusejp_1746_:
{
return v___x_1747_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3___lam__0___boxed(lean_object* v___y_1769_, lean_object* v_mvarId_1770_, lean_object* v___f_1771_, lean_object* v_val_1772_, lean_object* v___x_1773_, lean_object* v_fields_1774_, lean_object* v___x_1775_, lean_object* v_declName_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_, lean_object* v___y_1781_){
_start:
{
uint8_t v___y_30210__boxed_1782_; uint8_t v___x_30214__boxed_1783_; lean_object* v_res_1784_; 
v___y_30210__boxed_1782_ = lean_unbox(v___y_1769_);
v___x_30214__boxed_1783_ = lean_unbox(v___x_1775_);
v_res_1784_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3___lam__0(v___y_30210__boxed_1782_, v_mvarId_1770_, v___f_1771_, v_val_1772_, v___x_1773_, v_fields_1774_, v___x_30214__boxed_1783_, v_declName_1776_, v___y_1777_, v___y_1778_, v___y_1779_, v___y_1780_);
lean_dec(v___y_1780_);
lean_dec_ref(v___y_1779_);
lean_dec(v___y_1778_);
lean_dec_ref(v___y_1777_);
lean_dec_ref(v___x_1773_);
return v_res_1784_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3(lean_object* v_declName_1785_, lean_object* v_val_1786_, uint8_t v___x_1787_, size_t v_sz_1788_, size_t v_i_1789_, lean_object* v_bs_1790_, lean_object* v___y_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_){
_start:
{
uint8_t v___x_1796_; 
v___x_1796_ = lean_usize_dec_lt(v_i_1789_, v_sz_1788_);
if (v___x_1796_ == 0)
{
lean_object* v___x_1797_; 
lean_dec_ref(v_val_1786_);
lean_dec(v_declName_1785_);
v___x_1797_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1797_, 0, v_bs_1790_);
return v___x_1797_;
}
else
{
lean_object* v_v_1798_; lean_object* v_toInductionSubgoal_1799_; lean_object* v_ctorName_1800_; lean_object* v_mvarId_1801_; lean_object* v_fields_1802_; lean_object* v___f_1803_; lean_object* v___x_1804_; lean_object* v___x_1805_; lean_object* v_bs_x27_1806_; uint8_t v___y_1808_; 
v_v_1798_ = lean_array_uget_borrowed(v_bs_1790_, v_i_1789_);
v_toInductionSubgoal_1799_ = lean_ctor_get(v_v_1798_, 0);
v_ctorName_1800_ = lean_ctor_get(v_v_1798_, 1);
lean_inc(v_ctorName_1800_);
v_mvarId_1801_ = lean_ctor_get(v_toInductionSubgoal_1799_, 0);
lean_inc(v_mvarId_1801_);
v_fields_1802_ = lean_ctor_get(v_toInductionSubgoal_1799_, 1);
lean_inc_ref(v_fields_1802_);
v___f_1803_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__0));
v___x_1804_ = l_Lean_instInhabitedExpr;
v___x_1805_ = lean_unsigned_to_nat(0u);
v_bs_x27_1806_ = lean_array_uset(v_bs_1790_, v_i_1789_, v___x_1805_);
if (!lean_is_scalar(v_ctorName_1800_))
{
lean_dec_ref_known(v_ctorName_1800_, 1);
v___y_1808_ = v___x_1787_;
goto v___jp_1807_;
}
else
{
v___y_1808_ = v___x_1796_;
goto v___jp_1807_;
}
v___jp_1807_:
{
lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___y_1811_; lean_object* v___x_1812_; 
v___x_1809_ = lean_box(v___y_1808_);
v___x_1810_ = lean_box(v___x_1787_);
lean_inc(v_declName_1785_);
lean_inc_ref(v_val_1786_);
lean_inc(v_mvarId_1801_);
v___y_1811_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3___lam__0___boxed), 13, 8);
lean_closure_set(v___y_1811_, 0, v___x_1809_);
lean_closure_set(v___y_1811_, 1, v_mvarId_1801_);
lean_closure_set(v___y_1811_, 2, v___f_1803_);
lean_closure_set(v___y_1811_, 3, v_val_1786_);
lean_closure_set(v___y_1811_, 4, v___x_1804_);
lean_closure_set(v___y_1811_, 5, v_fields_1802_);
lean_closure_set(v___y_1811_, 6, v___x_1810_);
lean_closure_set(v___y_1811_, 7, v_declName_1785_);
v___x_1812_ = l_Lean_MVarId_withContext___at___00Lean_Meta_splitSparseCasesOn_spec__2___redArg(v_mvarId_1801_, v___y_1811_, v___y_1791_, v___y_1792_, v___y_1793_, v___y_1794_);
if (lean_ptr_tag(v___x_1812_) == 0)
{
lean_object* v_a_1813_; size_t v___x_1814_; size_t v___x_1815_; lean_object* v___x_1816_; 
v_a_1813_ = lean_ctor_get(v___x_1812_, 0);
lean_inc(v_a_1813_);
lean_dec_ref_known(v___x_1812_, 1);
v___x_1814_ = ((size_t)1ULL);
v___x_1815_ = lean_usize_add(v_i_1789_, v___x_1814_);
v___x_1816_ = lean_array_uset(v_bs_x27_1806_, v_i_1789_, v_a_1813_);
v_i_1789_ = v___x_1815_;
v_bs_1790_ = v___x_1816_;
goto _start;
}
else
{
lean_object* v_a_1818_; lean_object* v___x_1820_; uint8_t v_isShared_1821_; uint8_t v_isSharedCheck_1825_; 
lean_dec_ref(v_bs_x27_1806_);
lean_dec_ref(v_val_1786_);
lean_dec(v_declName_1785_);
v_a_1818_ = lean_ctor_get(v___x_1812_, 0);
v_isSharedCheck_1825_ = !lean_is_exclusive(v___x_1812_);
if (v_isSharedCheck_1825_ == 0)
{
v___x_1820_ = v___x_1812_;
v_isShared_1821_ = v_isSharedCheck_1825_;
goto v_resetjp_1819_;
}
else
{
lean_inc(v_a_1818_);
lean_dec(v___x_1812_);
v___x_1820_ = lean_box(0);
v_isShared_1821_ = v_isSharedCheck_1825_;
goto v_resetjp_1819_;
}
v_resetjp_1819_:
{
lean_object* v___x_1823_; 
if (v_isShared_1821_ == 0)
{
v___x_1823_ = v___x_1820_;
goto v_reusejp_1822_;
}
else
{
lean_object* v_reuseFailAlloc_1824_; 
v_reuseFailAlloc_1824_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1824_, 0, v_a_1818_);
v___x_1823_ = v_reuseFailAlloc_1824_;
goto v_reusejp_1822_;
}
v_reusejp_1822_:
{
return v___x_1823_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3___boxed(lean_object* v_declName_1826_, lean_object* v_val_1827_, lean_object* v___x_1828_, lean_object* v_sz_1829_, lean_object* v_i_1830_, lean_object* v_bs_1831_, lean_object* v___y_1832_, lean_object* v___y_1833_, lean_object* v___y_1834_, lean_object* v___y_1835_, lean_object* v___y_1836_){
_start:
{
uint8_t v___x_30409__boxed_1837_; size_t v_sz_boxed_1838_; size_t v_i_boxed_1839_; lean_object* v_res_1840_; 
v___x_30409__boxed_1837_ = lean_unbox(v___x_1828_);
v_sz_boxed_1838_ = lean_unbox_usize(v_sz_1829_);
lean_dec(v_sz_1829_);
v_i_boxed_1839_ = lean_unbox_usize(v_i_1830_);
lean_dec(v_i_1830_);
v_res_1840_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3(v_declName_1826_, v_val_1827_, v___x_30409__boxed_1837_, v_sz_boxed_1838_, v_i_boxed_1839_, v_bs_1831_, v___y_1832_, v___y_1833_, v___y_1834_, v___y_1835_);
lean_dec(v___y_1835_);
lean_dec_ref(v___y_1834_);
lean_dec(v___y_1833_);
lean_dec_ref(v___y_1832_);
return v_res_1840_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0(lean_object* v_cls_1843_, lean_object* v_msg_1844_, lean_object* v___y_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_){
_start:
{
lean_object* v_ref_1850_; lean_object* v___x_1851_; lean_object* v_a_1852_; lean_object* v___x_1854_; uint8_t v_isShared_1855_; uint8_t v_isSharedCheck_1897_; 
v_ref_1850_ = lean_ctor_get(v___y_1847_, 2);
v___x_1851_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3_spec__5(v_msg_1844_, v___y_1845_, v___y_1846_, v___y_1847_, v___y_1848_);
v_a_1852_ = lean_ctor_get(v___x_1851_, 0);
v_isSharedCheck_1897_ = !lean_is_exclusive(v___x_1851_);
if (v_isSharedCheck_1897_ == 0)
{
v___x_1854_ = v___x_1851_;
v_isShared_1855_ = v_isSharedCheck_1897_;
goto v_resetjp_1853_;
}
else
{
lean_inc(v_a_1852_);
lean_dec(v___x_1851_);
v___x_1854_ = lean_box(0);
v_isShared_1855_ = v_isSharedCheck_1897_;
goto v_resetjp_1853_;
}
v_resetjp_1853_:
{
lean_object* v___x_1856_; lean_object* v_traceState_1857_; lean_object* v_env_1858_; lean_object* v_nextMacroScope_1859_; lean_object* v_ngen_1860_; lean_object* v_auxDeclNGen_1861_; lean_object* v_cache_1862_; lean_object* v_recordedDeps_1863_; lean_object* v_messages_1864_; lean_object* v_infoState_1865_; lean_object* v_snapshotTasks_1866_; lean_object* v___x_1868_; uint8_t v_isShared_1869_; uint8_t v_isSharedCheck_1896_; 
v___x_1856_ = lean_st_ref_take(v___y_1848_);
v_traceState_1857_ = lean_ctor_get(v___x_1856_, 4);
v_env_1858_ = lean_ctor_get(v___x_1856_, 0);
v_nextMacroScope_1859_ = lean_ctor_get(v___x_1856_, 1);
v_ngen_1860_ = lean_ctor_get(v___x_1856_, 2);
v_auxDeclNGen_1861_ = lean_ctor_get(v___x_1856_, 3);
v_cache_1862_ = lean_ctor_get(v___x_1856_, 5);
v_recordedDeps_1863_ = lean_ctor_get(v___x_1856_, 6);
v_messages_1864_ = lean_ctor_get(v___x_1856_, 7);
v_infoState_1865_ = lean_ctor_get(v___x_1856_, 8);
v_snapshotTasks_1866_ = lean_ctor_get(v___x_1856_, 9);
v_isSharedCheck_1896_ = !lean_is_exclusive(v___x_1856_);
if (v_isSharedCheck_1896_ == 0)
{
v___x_1868_ = v___x_1856_;
v_isShared_1869_ = v_isSharedCheck_1896_;
goto v_resetjp_1867_;
}
else
{
lean_inc(v_snapshotTasks_1866_);
lean_inc(v_infoState_1865_);
lean_inc(v_messages_1864_);
lean_inc(v_recordedDeps_1863_);
lean_inc(v_cache_1862_);
lean_inc(v_traceState_1857_);
lean_inc(v_auxDeclNGen_1861_);
lean_inc(v_ngen_1860_);
lean_inc(v_nextMacroScope_1859_);
lean_inc(v_env_1858_);
lean_dec(v___x_1856_);
v___x_1868_ = lean_box(0);
v_isShared_1869_ = v_isSharedCheck_1896_;
goto v_resetjp_1867_;
}
v_resetjp_1867_:
{
uint64_t v_tid_1870_; lean_object* v_traces_1871_; lean_object* v___x_1873_; uint8_t v_isShared_1874_; uint8_t v_isSharedCheck_1895_; 
v_tid_1870_ = lean_ctor_get_uint64(v_traceState_1857_, sizeof(void*)*1);
v_traces_1871_ = lean_ctor_get(v_traceState_1857_, 0);
v_isSharedCheck_1895_ = !lean_is_exclusive(v_traceState_1857_);
if (v_isSharedCheck_1895_ == 0)
{
v___x_1873_ = v_traceState_1857_;
v_isShared_1874_ = v_isSharedCheck_1895_;
goto v_resetjp_1872_;
}
else
{
lean_inc(v_traces_1871_);
lean_dec(v_traceState_1857_);
v___x_1873_ = lean_box(0);
v_isShared_1874_ = v_isSharedCheck_1895_;
goto v_resetjp_1872_;
}
v_resetjp_1872_:
{
lean_object* v___x_1875_; lean_object* v___x_1876_; double v___x_1877_; uint8_t v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1886_; 
v___x_1875_ = lean_box(0);
v___x_1876_ = lean_box(0);
v___x_1877_ = lean_float_of_bits(0ULL);
v___x_1878_ = 0;
v___x_1879_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__6));
v___x_1880_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1880_, 0, v_cls_1843_);
lean_ctor_set(v___x_1880_, 1, v___x_1876_);
lean_ctor_set(v___x_1880_, 2, v___x_1879_);
lean_ctor_set_float(v___x_1880_, sizeof(void*)*3, v___x_1877_);
lean_ctor_set_float(v___x_1880_, sizeof(void*)*3 + 8, v___x_1877_);
lean_ctor_set_uint8(v___x_1880_, sizeof(void*)*3 + 16, v___x_1878_);
v___x_1881_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0___closed__0));
v___x_1882_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1882_, 0, v___x_1880_);
lean_ctor_set(v___x_1882_, 1, v_a_1852_);
lean_ctor_set(v___x_1882_, 2, v___x_1881_);
lean_inc(v_ref_1850_);
v___x_1883_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1883_, 0, v_ref_1850_);
lean_ctor_set(v___x_1883_, 1, v___x_1882_);
v___x_1884_ = l_Lean_PersistentArray_push___redArg(v_traces_1871_, v___x_1883_);
if (v_isShared_1874_ == 0)
{
lean_ctor_set(v___x_1873_, 0, v___x_1884_);
v___x_1886_ = v___x_1873_;
goto v_reusejp_1885_;
}
else
{
lean_object* v_reuseFailAlloc_1894_; 
v_reuseFailAlloc_1894_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1894_, 0, v___x_1884_);
lean_ctor_set_uint64(v_reuseFailAlloc_1894_, sizeof(void*)*1, v_tid_1870_);
v___x_1886_ = v_reuseFailAlloc_1894_;
goto v_reusejp_1885_;
}
v_reusejp_1885_:
{
lean_object* v___x_1888_; 
if (v_isShared_1869_ == 0)
{
lean_ctor_set(v___x_1868_, 4, v___x_1886_);
v___x_1888_ = v___x_1868_;
goto v_reusejp_1887_;
}
else
{
lean_object* v_reuseFailAlloc_1893_; 
v_reuseFailAlloc_1893_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1893_, 0, v_env_1858_);
lean_ctor_set(v_reuseFailAlloc_1893_, 1, v_nextMacroScope_1859_);
lean_ctor_set(v_reuseFailAlloc_1893_, 2, v_ngen_1860_);
lean_ctor_set(v_reuseFailAlloc_1893_, 3, v_auxDeclNGen_1861_);
lean_ctor_set(v_reuseFailAlloc_1893_, 4, v___x_1886_);
lean_ctor_set(v_reuseFailAlloc_1893_, 5, v_cache_1862_);
lean_ctor_set(v_reuseFailAlloc_1893_, 6, v_recordedDeps_1863_);
lean_ctor_set(v_reuseFailAlloc_1893_, 7, v_messages_1864_);
lean_ctor_set(v_reuseFailAlloc_1893_, 8, v_infoState_1865_);
lean_ctor_set(v_reuseFailAlloc_1893_, 9, v_snapshotTasks_1866_);
v___x_1888_ = v_reuseFailAlloc_1893_;
goto v_reusejp_1887_;
}
v_reusejp_1887_:
{
lean_object* v___x_1889_; lean_object* v___x_1891_; 
v___x_1889_ = lean_st_ref_put(v___y_1848_, v___x_1888_);
if (v_isShared_1855_ == 0)
{
lean_ctor_set(v___x_1854_, 0, v___x_1875_);
v___x_1891_ = v___x_1854_;
goto v_reusejp_1890_;
}
else
{
lean_object* v_reuseFailAlloc_1892_; 
v_reuseFailAlloc_1892_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1892_, 0, v___x_1875_);
v___x_1891_ = v_reuseFailAlloc_1892_;
goto v_reusejp_1890_;
}
v_reusejp_1890_:
{
return v___x_1891_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0___boxed(lean_object* v_cls_1898_, lean_object* v_msg_1899_, lean_object* v___y_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_, lean_object* v___y_1904_){
_start:
{
lean_object* v_res_1905_; 
v_res_1905_ = l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0(v_cls_1898_, v_msg_1899_, v___y_1900_, v___y_1901_, v___y_1902_, v___y_1903_);
lean_dec(v___y_1903_);
lean_dec_ref(v___y_1902_);
lean_dec(v___y_1901_);
lean_dec_ref(v___y_1900_);
return v_res_1905_;
}
}
static lean_object* _init_l_Lean_Meta_splitSparseCasesOn___closed__1(void){
_start:
{
lean_object* v___x_1907_; lean_object* v___x_1908_; 
v___x_1907_ = ((lean_object*)(l_Lean_Meta_splitSparseCasesOn___closed__0));
v___x_1908_ = l_Lean_stringToMessageData(v___x_1907_);
return v___x_1908_;
}
}
static lean_object* _init_l_Lean_Meta_splitSparseCasesOn___closed__3(void){
_start:
{
lean_object* v___x_1910_; lean_object* v___x_1911_; 
v___x_1910_ = ((lean_object*)(l_Lean_Meta_splitSparseCasesOn___closed__2));
v___x_1911_ = l_Lean_stringToMessageData(v___x_1910_);
return v___x_1911_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn(lean_object* v_mvarId_1914_, lean_object* v_a_1915_, lean_object* v_a_1916_, lean_object* v_a_1917_, lean_object* v_a_1918_){
_start:
{
lean_object* v___y_1921_; lean_object* v___y_1922_; lean_object* v___y_1923_; lean_object* v___y_1924_; lean_object* v___y_1925_; lean_object* v___y_1926_; lean_object* v___y_1927_; lean_object* v_a_1928_; lean_object* v___y_1971_; lean_object* v___y_1972_; lean_object* v___y_1973_; lean_object* v___y_1974_; lean_object* v___y_1975_; lean_object* v___y_1976_; lean_object* v___y_1977_; lean_object* v___y_1980_; lean_object* v___y_1981_; lean_object* v___y_1982_; lean_object* v___y_1983_; lean_object* v___y_1984_; lean_object* v___y_1985_; lean_object* v___y_1986_; lean_object* v_a_1987_; lean_object* v___f_2029_; lean_object* v___y_2031_; lean_object* v___y_2032_; lean_object* v___y_2033_; lean_object* v___y_2034_; lean_object* v___y_2035_; lean_object* v___y_2036_; lean_object* v___y_2037_; uint8_t v___y_2038_; lean_object* v___y_2039_; uint8_t v___y_2040_; lean_object* v___y_2041_; lean_object* v_a_2042_; lean_object* v___y_2052_; lean_object* v___y_2053_; lean_object* v___y_2054_; lean_object* v___y_2055_; lean_object* v___y_2056_; lean_object* v___y_2057_; lean_object* v___y_2058_; uint8_t v___y_2059_; uint8_t v___y_2060_; lean_object* v___y_2061_; lean_object* v___y_2062_; lean_object* v_a_2063_; lean_object* v___y_2066_; lean_object* v___y_2067_; lean_object* v___y_2068_; lean_object* v___y_2069_; lean_object* v___y_2070_; lean_object* v___y_2071_; lean_object* v___y_2072_; lean_object* v___y_2073_; uint8_t v___y_2074_; uint8_t v___y_2075_; lean_object* v___y_2076_; lean_object* v___y_2077_; lean_object* v_a_2078_; lean_object* v___y_2092_; lean_object* v___y_2093_; lean_object* v___y_2094_; lean_object* v___y_2095_; lean_object* v___y_2096_; lean_object* v___y_2097_; lean_object* v___y_2098_; lean_object* v___y_2099_; uint8_t v___y_2100_; uint8_t v___y_2101_; lean_object* v___y_2102_; lean_object* v___y_2103_; lean_object* v___y_2104_; lean_object* v___y_2115_; lean_object* v___y_2116_; lean_object* v___y_2117_; lean_object* v___y_2118_; lean_object* v___y_2119_; lean_object* v___y_2120_; lean_object* v___y_2121_; uint8_t v___y_2122_; lean_object* v___y_2123_; uint8_t v___y_2124_; lean_object* v___y_2125_; lean_object* v_a_2126_; lean_object* v___y_2139_; lean_object* v___y_2140_; lean_object* v___y_2141_; lean_object* v___y_2142_; lean_object* v___y_2143_; lean_object* v___y_2144_; lean_object* v___y_2145_; uint8_t v___y_2146_; uint8_t v___y_2147_; lean_object* v___y_2148_; lean_object* v___y_2149_; lean_object* v_a_2150_; lean_object* v___y_2153_; lean_object* v___y_2154_; lean_object* v___y_2155_; lean_object* v___y_2156_; lean_object* v___y_2157_; lean_object* v___y_2158_; lean_object* v___y_2159_; lean_object* v___y_2160_; uint8_t v___y_2161_; uint8_t v___y_2162_; lean_object* v___y_2163_; lean_object* v___y_2164_; lean_object* v_a_2165_; lean_object* v___y_2179_; lean_object* v___y_2180_; lean_object* v___y_2181_; lean_object* v___y_2182_; lean_object* v___y_2183_; lean_object* v___y_2184_; lean_object* v___y_2185_; lean_object* v___y_2186_; uint8_t v___y_2187_; uint8_t v___y_2188_; lean_object* v___y_2189_; lean_object* v___y_2190_; lean_object* v___y_2191_; lean_object* v___x_2201_; lean_object* v___y_2203_; uint8_t v___y_2204_; lean_object* v___y_2205_; lean_object* v___y_2206_; lean_object* v___y_2207_; lean_object* v___y_2208_; lean_object* v___y_2209_; lean_object* v___y_2210_; lean_object* v___y_2211_; lean_object* v___y_2212_; lean_object* v___y_2213_; uint8_t v___y_2214_; uint8_t v___y_2215_; lean_object* v___y_2216_; lean_object* v___y_2217_; lean_object* v___y_2257_; lean_object* v___y_2258_; lean_object* v___y_2259_; lean_object* v___y_2260_; lean_object* v___y_2261_; lean_object* v___y_2262_; lean_object* v___y_2263_; lean_object* v___y_2264_; uint8_t v___y_2265_; lean_object* v___y_2266_; lean_object* v___y_2267_; lean_object* v___y_2268_; lean_object* v___y_2269_; lean_object* v___y_2270_; lean_object* v___y_2271_; lean_object* v___y_2272_; lean_object* v___y_2292_; lean_object* v___y_2293_; lean_object* v___y_2294_; lean_object* v___y_2295_; lean_object* v_majorPos_2296_; lean_object* v_insterestingCtors_2297_; lean_object* v___y_2298_; lean_object* v___y_2299_; uint8_t v___y_2300_; lean_object* v___y_2301_; lean_object* v___y_2302_; lean_object* v___y_2303_; lean_object* v___y_2304_; lean_object* v___y_2305_; lean_object* v___y_2306_; lean_object* v___y_2307_; lean_object* v_f_2323_; lean_object* v_xs_2324_; lean_object* v___y_2325_; lean_object* v___y_2326_; lean_object* v___y_2327_; lean_object* v___y_2328_; lean_object* v___x_2393_; 
v___f_2029_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__1));
v___x_2201_ = l_Lean_instInhabitedExpr;
lean_inc(v_mvarId_1914_);
v___x_2393_ = l_Lean_MVarId_getType(v_mvarId_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_);
if (lean_ptr_tag(v___x_2393_) == 0)
{
lean_object* v_a_2394_; lean_object* v___x_2395_; 
v_a_2394_ = lean_ctor_get(v___x_2393_, 0);
lean_inc(v_a_2394_);
lean_dec_ref_known(v___x_2393_, 1);
v___x_2395_ = l_Lean_Meta_matchEqHEqLHS_x3f(v_a_2394_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_);
if (lean_ptr_tag(v___x_2395_) == 0)
{
lean_object* v_a_2396_; 
v_a_2396_ = lean_ctor_get(v___x_2395_, 0);
lean_inc(v_a_2396_);
lean_dec_ref_known(v___x_2395_, 1);
if (lean_obj_tag(v_a_2396_) == 1)
{
lean_object* v_val_2397_; lean_object* v_snd_2398_; lean_object* v___x_2399_; uint8_t v___x_2400_; 
v_val_2397_ = lean_ctor_get(v_a_2396_, 0);
lean_inc(v_val_2397_);
lean_dec_ref_known(v_a_2396_, 1);
v_snd_2398_ = lean_ctor_get(v_val_2397_, 1);
lean_inc(v_snd_2398_);
lean_dec(v_val_2397_);
v___x_2399_ = l_Lean_Expr_getAppFn(v_snd_2398_);
v___x_2400_ = l_Lean_Expr_isApp(v_snd_2398_);
if (v___x_2400_ == 0)
{
lean_object* v___x_2401_; 
lean_dec(v_snd_2398_);
v___x_2401_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___lam__1___closed__0));
v_f_2323_ = v___x_2399_;
v_xs_2324_ = v___x_2401_;
v___y_2325_ = v_a_1915_;
v___y_2326_ = v_a_1916_;
v___y_2327_ = v_a_1917_;
v___y_2328_ = v_a_1918_;
goto v___jp_2322_;
}
else
{
lean_object* v___x_2402_; lean_object* v___x_2403_; 
v___x_2402_ = l_Lean_Expr_getAppNumArgs(v_snd_2398_);
v___x_2403_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2402_, v_snd_2398_);
lean_dec(v_snd_2398_);
lean_dec(v___x_2402_);
v_f_2323_ = v___x_2399_;
v_xs_2324_ = v___x_2403_;
v___y_2325_ = v_a_1915_;
v___y_2326_ = v_a_1916_;
v___y_2327_ = v_a_1917_;
v___y_2328_ = v_a_1918_;
goto v___jp_2322_;
}
}
else
{
lean_object* v___x_2404_; lean_object* v___x_2405_; 
lean_dec(v_a_2396_);
lean_dec(v_mvarId_1914_);
v___x_2404_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__15, &l_Lean_Meta_reduceSparseCasesOn___closed__15_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__15);
v___x_2405_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_2404_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_);
return v___x_2405_;
}
}
else
{
lean_object* v_a_2406_; lean_object* v___x_2408_; uint8_t v_isShared_2409_; uint8_t v_isSharedCheck_2413_; 
lean_dec(v_mvarId_1914_);
v_a_2406_ = lean_ctor_get(v___x_2395_, 0);
v_isSharedCheck_2413_ = !lean_is_exclusive(v___x_2395_);
if (v_isSharedCheck_2413_ == 0)
{
v___x_2408_ = v___x_2395_;
v_isShared_2409_ = v_isSharedCheck_2413_;
goto v_resetjp_2407_;
}
else
{
lean_inc(v_a_2406_);
lean_dec(v___x_2395_);
v___x_2408_ = lean_box(0);
v_isShared_2409_ = v_isSharedCheck_2413_;
goto v_resetjp_2407_;
}
v_resetjp_2407_:
{
lean_object* v___x_2411_; 
if (v_isShared_2409_ == 0)
{
v___x_2411_ = v___x_2408_;
goto v_reusejp_2410_;
}
else
{
lean_object* v_reuseFailAlloc_2412_; 
v_reuseFailAlloc_2412_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2412_, 0, v_a_2406_);
v___x_2411_ = v_reuseFailAlloc_2412_;
goto v_reusejp_2410_;
}
v_reusejp_2410_:
{
return v___x_2411_;
}
}
}
}
else
{
lean_object* v_a_2414_; lean_object* v___x_2416_; uint8_t v_isShared_2417_; uint8_t v_isSharedCheck_2421_; 
lean_dec(v_mvarId_1914_);
v_a_2414_ = lean_ctor_get(v___x_2393_, 0);
v_isSharedCheck_2421_ = !lean_is_exclusive(v___x_2393_);
if (v_isSharedCheck_2421_ == 0)
{
v___x_2416_ = v___x_2393_;
v_isShared_2417_ = v_isSharedCheck_2421_;
goto v_resetjp_2415_;
}
else
{
lean_inc(v_a_2414_);
lean_dec(v___x_2393_);
v___x_2416_ = lean_box(0);
v_isShared_2417_ = v_isSharedCheck_2421_;
goto v_resetjp_2415_;
}
v_resetjp_2415_:
{
lean_object* v___x_2419_; 
if (v_isShared_2417_ == 0)
{
v___x_2419_ = v___x_2416_;
goto v_reusejp_2418_;
}
else
{
lean_object* v_reuseFailAlloc_2420_; 
v_reuseFailAlloc_2420_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2420_, 0, v_a_2414_);
v___x_2419_ = v_reuseFailAlloc_2420_;
goto v_reusejp_2418_;
}
v_reusejp_2418_:
{
return v___x_2419_;
}
}
}
v___jp_1920_:
{
uint8_t v___x_1929_; 
v___x_1929_ = l_Lean_Exception_isInterrupt(v_a_1928_);
if (v___x_1929_ == 0)
{
uint8_t v___x_1930_; 
lean_inc_ref(v_a_1928_);
v___x_1930_ = l_Lean_Exception_isRuntime(v_a_1928_);
if (v___x_1930_ == 0)
{
lean_object* v___x_1931_; 
lean_dec_ref(v___y_1927_);
lean_inc_ref(v___y_1921_);
lean_inc(v___y_1922_);
lean_inc_ref(v___y_1923_);
lean_inc(v___y_1926_);
lean_inc_ref(v___y_1924_);
v___x_1931_ = lean_apply_5(v___y_1921_, v___y_1924_, v___y_1926_, v___y_1923_, v___y_1922_, lean_box(0));
if (lean_ptr_tag(v___x_1931_) == 0)
{
lean_object* v_a_1932_; lean_object* v___x_1934_; uint8_t v_isShared_1935_; uint8_t v_isSharedCheck_1961_; 
v_a_1932_ = lean_ctor_get(v___x_1931_, 0);
v_isSharedCheck_1961_ = !lean_is_exclusive(v___x_1931_);
if (v_isSharedCheck_1961_ == 0)
{
v___x_1934_ = v___x_1931_;
v_isShared_1935_ = v_isSharedCheck_1961_;
goto v_resetjp_1933_;
}
else
{
lean_inc(v_a_1932_);
lean_dec(v___x_1931_);
v___x_1934_ = lean_box(0);
v_isShared_1935_ = v_isSharedCheck_1961_;
goto v_resetjp_1933_;
}
v_resetjp_1933_:
{
uint8_t v___x_1936_; 
v___x_1936_ = lean_unbox(v_a_1932_);
lean_dec(v_a_1932_);
if (v___x_1936_ == 0)
{
lean_object* v___x_1938_; 
lean_dec(v___y_1925_);
if (v_isShared_1935_ == 0)
{
lean_ctor_set_tag(v___x_1934_, 1);
lean_ctor_set(v___x_1934_, 0, v_a_1928_);
v___x_1938_ = v___x_1934_;
goto v_reusejp_1937_;
}
else
{
lean_object* v_reuseFailAlloc_1939_; 
v_reuseFailAlloc_1939_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1939_, 0, v_a_1928_);
v___x_1938_ = v_reuseFailAlloc_1939_;
goto v_reusejp_1937_;
}
v_reusejp_1937_:
{
return v___x_1938_;
}
}
else
{
lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1944_; 
lean_del_object(v___x_1934_);
v___x_1940_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___closed__1, &l_Lean_Meta_splitSparseCasesOn___closed__1_once, _init_l_Lean_Meta_splitSparseCasesOn___closed__1);
v___x_1941_ = l_Lean_Exception_toMessageData(v_a_1928_);
v___x_1942_ = l_Lean_indentD(v___x_1941_);
v___x_1943_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1943_, 0, v___x_1940_);
lean_ctor_set(v___x_1943_, 1, v___x_1942_);
v___x_1944_ = l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0(v___y_1925_, v___x_1943_, v___y_1924_, v___y_1926_, v___y_1923_, v___y_1922_);
if (lean_ptr_tag(v___x_1944_) == 0)
{
lean_object* v___x_1946_; uint8_t v_isShared_1947_; uint8_t v_isSharedCheck_1951_; 
v_isSharedCheck_1951_ = !lean_is_exclusive(v___x_1944_);
if (v_isSharedCheck_1951_ == 0)
{
lean_object* v_unused_1952_; 
v_unused_1952_ = lean_ctor_get(v___x_1944_, 0);
lean_dec(v_unused_1952_);
v___x_1946_ = v___x_1944_;
v_isShared_1947_ = v_isSharedCheck_1951_;
goto v_resetjp_1945_;
}
else
{
lean_dec(v___x_1944_);
v___x_1946_ = lean_box(0);
v_isShared_1947_ = v_isSharedCheck_1951_;
goto v_resetjp_1945_;
}
v_resetjp_1945_:
{
lean_object* v___x_1949_; 
if (v_isShared_1947_ == 0)
{
lean_ctor_set_tag(v___x_1946_, 1);
lean_ctor_set(v___x_1946_, 0, v_a_1928_);
v___x_1949_ = v___x_1946_;
goto v_reusejp_1948_;
}
else
{
lean_object* v_reuseFailAlloc_1950_; 
v_reuseFailAlloc_1950_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1950_, 0, v_a_1928_);
v___x_1949_ = v_reuseFailAlloc_1950_;
goto v_reusejp_1948_;
}
v_reusejp_1948_:
{
return v___x_1949_;
}
}
}
else
{
lean_object* v_a_1953_; lean_object* v___x_1955_; uint8_t v_isShared_1956_; uint8_t v_isSharedCheck_1960_; 
lean_dec_ref(v_a_1928_);
v_a_1953_ = lean_ctor_get(v___x_1944_, 0);
v_isSharedCheck_1960_ = !lean_is_exclusive(v___x_1944_);
if (v_isSharedCheck_1960_ == 0)
{
v___x_1955_ = v___x_1944_;
v_isShared_1956_ = v_isSharedCheck_1960_;
goto v_resetjp_1954_;
}
else
{
lean_inc(v_a_1953_);
lean_dec(v___x_1944_);
v___x_1955_ = lean_box(0);
v_isShared_1956_ = v_isSharedCheck_1960_;
goto v_resetjp_1954_;
}
v_resetjp_1954_:
{
lean_object* v___x_1958_; 
if (v_isShared_1956_ == 0)
{
v___x_1958_ = v___x_1955_;
goto v_reusejp_1957_;
}
else
{
lean_object* v_reuseFailAlloc_1959_; 
v_reuseFailAlloc_1959_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1959_, 0, v_a_1953_);
v___x_1958_ = v_reuseFailAlloc_1959_;
goto v_reusejp_1957_;
}
v_reusejp_1957_:
{
return v___x_1958_;
}
}
}
}
}
}
else
{
lean_object* v_a_1962_; lean_object* v___x_1964_; uint8_t v_isShared_1965_; uint8_t v_isSharedCheck_1969_; 
lean_dec_ref(v_a_1928_);
lean_dec(v___y_1925_);
v_a_1962_ = lean_ctor_get(v___x_1931_, 0);
v_isSharedCheck_1969_ = !lean_is_exclusive(v___x_1931_);
if (v_isSharedCheck_1969_ == 0)
{
v___x_1964_ = v___x_1931_;
v_isShared_1965_ = v_isSharedCheck_1969_;
goto v_resetjp_1963_;
}
else
{
lean_inc(v_a_1962_);
lean_dec(v___x_1931_);
v___x_1964_ = lean_box(0);
v_isShared_1965_ = v_isSharedCheck_1969_;
goto v_resetjp_1963_;
}
v_resetjp_1963_:
{
lean_object* v___x_1967_; 
if (v_isShared_1965_ == 0)
{
v___x_1967_ = v___x_1964_;
goto v_reusejp_1966_;
}
else
{
lean_object* v_reuseFailAlloc_1968_; 
v_reuseFailAlloc_1968_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1968_, 0, v_a_1962_);
v___x_1967_ = v_reuseFailAlloc_1968_;
goto v_reusejp_1966_;
}
v_reusejp_1966_:
{
return v___x_1967_;
}
}
}
}
else
{
lean_dec_ref(v_a_1928_);
lean_dec(v___y_1925_);
return v___y_1927_;
}
}
else
{
lean_dec_ref(v_a_1928_);
lean_dec(v___y_1925_);
return v___y_1927_;
}
}
v___jp_1970_:
{
if (lean_ptr_tag(v___y_1977_) == 0)
{
lean_dec(v___y_1975_);
return v___y_1977_;
}
else
{
lean_object* v_a_1978_; 
v_a_1978_ = lean_ctor_get(v___y_1977_, 0);
lean_inc(v_a_1978_);
v___y_1921_ = v___y_1971_;
v___y_1922_ = v___y_1973_;
v___y_1923_ = v___y_1972_;
v___y_1924_ = v___y_1974_;
v___y_1925_ = v___y_1975_;
v___y_1926_ = v___y_1976_;
v___y_1927_ = v___y_1977_;
v_a_1928_ = v_a_1978_;
goto v___jp_1920_;
}
}
v___jp_1979_:
{
uint8_t v___x_1988_; 
v___x_1988_ = l_Lean_Exception_isInterrupt(v_a_1987_);
if (v___x_1988_ == 0)
{
uint8_t v___x_1989_; 
lean_inc_ref(v_a_1987_);
v___x_1989_ = l_Lean_Exception_isRuntime(v_a_1987_);
if (v___x_1989_ == 0)
{
lean_object* v___x_1990_; 
lean_dec_ref(v___y_1986_);
lean_inc_ref(v___y_1980_);
lean_inc(v___y_1981_);
lean_inc_ref(v___y_1982_);
lean_inc(v___y_1985_);
lean_inc_ref(v___y_1983_);
v___x_1990_ = lean_apply_5(v___y_1980_, v___y_1983_, v___y_1985_, v___y_1982_, v___y_1981_, lean_box(0));
if (lean_ptr_tag(v___x_1990_) == 0)
{
lean_object* v_a_1991_; lean_object* v___x_1993_; uint8_t v_isShared_1994_; uint8_t v_isSharedCheck_2020_; 
v_a_1991_ = lean_ctor_get(v___x_1990_, 0);
v_isSharedCheck_2020_ = !lean_is_exclusive(v___x_1990_);
if (v_isSharedCheck_2020_ == 0)
{
v___x_1993_ = v___x_1990_;
v_isShared_1994_ = v_isSharedCheck_2020_;
goto v_resetjp_1992_;
}
else
{
lean_inc(v_a_1991_);
lean_dec(v___x_1990_);
v___x_1993_ = lean_box(0);
v_isShared_1994_ = v_isSharedCheck_2020_;
goto v_resetjp_1992_;
}
v_resetjp_1992_:
{
uint8_t v___x_1995_; 
v___x_1995_ = lean_unbox(v_a_1991_);
lean_dec(v_a_1991_);
if (v___x_1995_ == 0)
{
lean_object* v___x_1997_; 
lean_dec(v___y_1984_);
if (v_isShared_1994_ == 0)
{
lean_ctor_set_tag(v___x_1993_, 1);
lean_ctor_set(v___x_1993_, 0, v_a_1987_);
v___x_1997_ = v___x_1993_;
goto v_reusejp_1996_;
}
else
{
lean_object* v_reuseFailAlloc_1998_; 
v_reuseFailAlloc_1998_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1998_, 0, v_a_1987_);
v___x_1997_ = v_reuseFailAlloc_1998_;
goto v_reusejp_1996_;
}
v_reusejp_1996_:
{
return v___x_1997_;
}
}
else
{
lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; 
lean_del_object(v___x_1993_);
v___x_1999_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___closed__1, &l_Lean_Meta_splitSparseCasesOn___closed__1_once, _init_l_Lean_Meta_splitSparseCasesOn___closed__1);
v___x_2000_ = l_Lean_Exception_toMessageData(v_a_1987_);
v___x_2001_ = l_Lean_indentD(v___x_2000_);
v___x_2002_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2002_, 0, v___x_1999_);
lean_ctor_set(v___x_2002_, 1, v___x_2001_);
v___x_2003_ = l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0(v___y_1984_, v___x_2002_, v___y_1983_, v___y_1985_, v___y_1982_, v___y_1981_);
if (lean_ptr_tag(v___x_2003_) == 0)
{
lean_object* v___x_2005_; uint8_t v_isShared_2006_; uint8_t v_isSharedCheck_2010_; 
v_isSharedCheck_2010_ = !lean_is_exclusive(v___x_2003_);
if (v_isSharedCheck_2010_ == 0)
{
lean_object* v_unused_2011_; 
v_unused_2011_ = lean_ctor_get(v___x_2003_, 0);
lean_dec(v_unused_2011_);
v___x_2005_ = v___x_2003_;
v_isShared_2006_ = v_isSharedCheck_2010_;
goto v_resetjp_2004_;
}
else
{
lean_dec(v___x_2003_);
v___x_2005_ = lean_box(0);
v_isShared_2006_ = v_isSharedCheck_2010_;
goto v_resetjp_2004_;
}
v_resetjp_2004_:
{
lean_object* v___x_2008_; 
if (v_isShared_2006_ == 0)
{
lean_ctor_set_tag(v___x_2005_, 1);
lean_ctor_set(v___x_2005_, 0, v_a_1987_);
v___x_2008_ = v___x_2005_;
goto v_reusejp_2007_;
}
else
{
lean_object* v_reuseFailAlloc_2009_; 
v_reuseFailAlloc_2009_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2009_, 0, v_a_1987_);
v___x_2008_ = v_reuseFailAlloc_2009_;
goto v_reusejp_2007_;
}
v_reusejp_2007_:
{
return v___x_2008_;
}
}
}
else
{
lean_object* v_a_2012_; lean_object* v___x_2014_; uint8_t v_isShared_2015_; uint8_t v_isSharedCheck_2019_; 
lean_dec_ref(v_a_1987_);
v_a_2012_ = lean_ctor_get(v___x_2003_, 0);
v_isSharedCheck_2019_ = !lean_is_exclusive(v___x_2003_);
if (v_isSharedCheck_2019_ == 0)
{
v___x_2014_ = v___x_2003_;
v_isShared_2015_ = v_isSharedCheck_2019_;
goto v_resetjp_2013_;
}
else
{
lean_inc(v_a_2012_);
lean_dec(v___x_2003_);
v___x_2014_ = lean_box(0);
v_isShared_2015_ = v_isSharedCheck_2019_;
goto v_resetjp_2013_;
}
v_resetjp_2013_:
{
lean_object* v___x_2017_; 
if (v_isShared_2015_ == 0)
{
v___x_2017_ = v___x_2014_;
goto v_reusejp_2016_;
}
else
{
lean_object* v_reuseFailAlloc_2018_; 
v_reuseFailAlloc_2018_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2018_, 0, v_a_2012_);
v___x_2017_ = v_reuseFailAlloc_2018_;
goto v_reusejp_2016_;
}
v_reusejp_2016_:
{
return v___x_2017_;
}
}
}
}
}
}
else
{
lean_object* v_a_2021_; lean_object* v___x_2023_; uint8_t v_isShared_2024_; uint8_t v_isSharedCheck_2028_; 
lean_dec_ref(v_a_1987_);
lean_dec(v___y_1984_);
v_a_2021_ = lean_ctor_get(v___x_1990_, 0);
v_isSharedCheck_2028_ = !lean_is_exclusive(v___x_1990_);
if (v_isSharedCheck_2028_ == 0)
{
v___x_2023_ = v___x_1990_;
v_isShared_2024_ = v_isSharedCheck_2028_;
goto v_resetjp_2022_;
}
else
{
lean_inc(v_a_2021_);
lean_dec(v___x_1990_);
v___x_2023_ = lean_box(0);
v_isShared_2024_ = v_isSharedCheck_2028_;
goto v_resetjp_2022_;
}
v_resetjp_2022_:
{
lean_object* v___x_2026_; 
if (v_isShared_2024_ == 0)
{
v___x_2026_ = v___x_2023_;
goto v_reusejp_2025_;
}
else
{
lean_object* v_reuseFailAlloc_2027_; 
v_reuseFailAlloc_2027_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2027_, 0, v_a_2021_);
v___x_2026_ = v_reuseFailAlloc_2027_;
goto v_reusejp_2025_;
}
v_reusejp_2025_:
{
return v___x_2026_;
}
}
}
}
else
{
lean_dec_ref(v_a_1987_);
lean_dec(v___y_1984_);
return v___y_1986_;
}
}
else
{
lean_dec_ref(v_a_1987_);
lean_dec(v___y_1984_);
return v___y_1986_;
}
}
v___jp_2030_:
{
lean_object* v___x_2043_; double v___x_2044_; double v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; lean_object* v___x_2048_; lean_object* v___x_2049_; lean_object* v___x_2050_; 
v___x_2043_ = lean_io_get_num_heartbeats();
v___x_2044_ = lean_float_of_nat(v___y_2035_);
lean_dec(v___y_2035_);
v___x_2045_ = lean_float_of_nat(v___x_2043_);
lean_dec(v___x_2043_);
v___x_2046_ = lean_box_float(v___x_2044_);
v___x_2047_ = lean_box_float(v___x_2045_);
v___x_2048_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2048_, 0, v___x_2046_);
lean_ctor_set(v___x_2048_, 1, v___x_2047_);
v___x_2049_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2049_, 0, v_a_2042_);
lean_ctor_set(v___x_2049_, 1, v___x_2048_);
lean_inc_ref(v___y_2034_);
v___x_2050_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6(v___y_2037_, v___y_2038_, v___y_2034_, v___y_2041_, v___y_2040_, v___y_2031_, v___f_2029_, v___x_2049_, v___y_2036_, v___y_2039_, v___y_2033_, v___y_2032_);
return v___x_2050_;
}
v___jp_2051_:
{
lean_object* v___x_2064_; 
v___x_2064_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2064_, 0, v_a_2063_);
v___y_2031_ = v___y_2052_;
v___y_2032_ = v___y_2055_;
v___y_2033_ = v___y_2054_;
v___y_2034_ = v___y_2053_;
v___y_2035_ = v___y_2056_;
v___y_2036_ = v___y_2057_;
v___y_2037_ = v___y_2058_;
v___y_2038_ = v___y_2059_;
v___y_2039_ = v___y_2061_;
v___y_2040_ = v___y_2060_;
v___y_2041_ = v___y_2062_;
v_a_2042_ = v___x_2064_;
goto v___jp_2030_;
}
v___jp_2065_:
{
uint8_t v___x_2079_; 
v___x_2079_ = l_Lean_Exception_isInterrupt(v_a_2078_);
if (v___x_2079_ == 0)
{
uint8_t v___x_2080_; 
lean_inc_ref(v_a_2078_);
v___x_2080_ = l_Lean_Exception_isRuntime(v_a_2078_);
if (v___x_2080_ == 0)
{
lean_object* v___x_2081_; 
lean_inc_ref(v___y_2067_);
lean_inc(v___y_2069_);
lean_inc_ref(v___y_2070_);
lean_inc(v___y_2076_);
lean_inc_ref(v___y_2072_);
v___x_2081_ = lean_apply_5(v___y_2067_, v___y_2072_, v___y_2076_, v___y_2070_, v___y_2069_, lean_box(0));
if (lean_ptr_tag(v___x_2081_) == 0)
{
lean_object* v_a_2082_; uint8_t v___x_2083_; 
v_a_2082_ = lean_ctor_get(v___x_2081_, 0);
lean_inc(v_a_2082_);
lean_dec_ref_known(v___x_2081_, 1);
v___x_2083_ = lean_unbox(v_a_2082_);
lean_dec(v_a_2082_);
if (v___x_2083_ == 0)
{
v___y_2052_ = v___y_2066_;
v___y_2053_ = v___y_2068_;
v___y_2054_ = v___y_2070_;
v___y_2055_ = v___y_2069_;
v___y_2056_ = v___y_2071_;
v___y_2057_ = v___y_2072_;
v___y_2058_ = v___y_2073_;
v___y_2059_ = v___y_2074_;
v___y_2060_ = v___y_2075_;
v___y_2061_ = v___y_2076_;
v___y_2062_ = v___y_2077_;
v_a_2063_ = v_a_2078_;
goto v___jp_2051_;
}
else
{
lean_object* v___x_2084_; lean_object* v___x_2085_; lean_object* v___x_2086_; lean_object* v___x_2087_; lean_object* v___x_2088_; 
v___x_2084_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___closed__1, &l_Lean_Meta_splitSparseCasesOn___closed__1_once, _init_l_Lean_Meta_splitSparseCasesOn___closed__1);
v___x_2085_ = l_Lean_Exception_toMessageData(v_a_2078_);
v___x_2086_ = l_Lean_indentD(v___x_2085_);
v___x_2087_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2087_, 0, v___x_2084_);
lean_ctor_set(v___x_2087_, 1, v___x_2086_);
lean_inc(v___y_2073_);
v___x_2088_ = l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0(v___y_2073_, v___x_2087_, v___y_2072_, v___y_2076_, v___y_2070_, v___y_2069_);
if (lean_ptr_tag(v___x_2088_) == 0)
{
lean_dec_ref_known(v___x_2088_, 1);
v___y_2052_ = v___y_2066_;
v___y_2053_ = v___y_2068_;
v___y_2054_ = v___y_2070_;
v___y_2055_ = v___y_2069_;
v___y_2056_ = v___y_2071_;
v___y_2057_ = v___y_2072_;
v___y_2058_ = v___y_2073_;
v___y_2059_ = v___y_2074_;
v___y_2060_ = v___y_2075_;
v___y_2061_ = v___y_2076_;
v___y_2062_ = v___y_2077_;
v_a_2063_ = v_a_2078_;
goto v___jp_2051_;
}
else
{
lean_object* v_a_2089_; 
lean_dec_ref(v_a_2078_);
v_a_2089_ = lean_ctor_get(v___x_2088_, 0);
lean_inc(v_a_2089_);
lean_dec_ref_known(v___x_2088_, 1);
v___y_2052_ = v___y_2066_;
v___y_2053_ = v___y_2068_;
v___y_2054_ = v___y_2070_;
v___y_2055_ = v___y_2069_;
v___y_2056_ = v___y_2071_;
v___y_2057_ = v___y_2072_;
v___y_2058_ = v___y_2073_;
v___y_2059_ = v___y_2074_;
v___y_2060_ = v___y_2075_;
v___y_2061_ = v___y_2076_;
v___y_2062_ = v___y_2077_;
v_a_2063_ = v_a_2089_;
goto v___jp_2051_;
}
}
}
else
{
lean_object* v_a_2090_; 
lean_dec_ref(v_a_2078_);
v_a_2090_ = lean_ctor_get(v___x_2081_, 0);
lean_inc(v_a_2090_);
lean_dec_ref_known(v___x_2081_, 1);
v___y_2052_ = v___y_2066_;
v___y_2053_ = v___y_2068_;
v___y_2054_ = v___y_2070_;
v___y_2055_ = v___y_2069_;
v___y_2056_ = v___y_2071_;
v___y_2057_ = v___y_2072_;
v___y_2058_ = v___y_2073_;
v___y_2059_ = v___y_2074_;
v___y_2060_ = v___y_2075_;
v___y_2061_ = v___y_2076_;
v___y_2062_ = v___y_2077_;
v_a_2063_ = v_a_2090_;
goto v___jp_2051_;
}
}
else
{
v___y_2052_ = v___y_2066_;
v___y_2053_ = v___y_2068_;
v___y_2054_ = v___y_2070_;
v___y_2055_ = v___y_2069_;
v___y_2056_ = v___y_2071_;
v___y_2057_ = v___y_2072_;
v___y_2058_ = v___y_2073_;
v___y_2059_ = v___y_2074_;
v___y_2060_ = v___y_2075_;
v___y_2061_ = v___y_2076_;
v___y_2062_ = v___y_2077_;
v_a_2063_ = v_a_2078_;
goto v___jp_2051_;
}
}
else
{
v___y_2052_ = v___y_2066_;
v___y_2053_ = v___y_2068_;
v___y_2054_ = v___y_2070_;
v___y_2055_ = v___y_2069_;
v___y_2056_ = v___y_2071_;
v___y_2057_ = v___y_2072_;
v___y_2058_ = v___y_2073_;
v___y_2059_ = v___y_2074_;
v___y_2060_ = v___y_2075_;
v___y_2061_ = v___y_2076_;
v___y_2062_ = v___y_2077_;
v_a_2063_ = v_a_2078_;
goto v___jp_2051_;
}
}
v___jp_2091_:
{
if (lean_ptr_tag(v___y_2104_) == 0)
{
lean_object* v_a_2105_; lean_object* v___x_2107_; uint8_t v_isShared_2108_; uint8_t v_isSharedCheck_2112_; 
v_a_2105_ = lean_ctor_get(v___y_2104_, 0);
v_isSharedCheck_2112_ = !lean_is_exclusive(v___y_2104_);
if (v_isSharedCheck_2112_ == 0)
{
v___x_2107_ = v___y_2104_;
v_isShared_2108_ = v_isSharedCheck_2112_;
goto v_resetjp_2106_;
}
else
{
lean_inc(v_a_2105_);
lean_dec(v___y_2104_);
v___x_2107_ = lean_box(0);
v_isShared_2108_ = v_isSharedCheck_2112_;
goto v_resetjp_2106_;
}
v_resetjp_2106_:
{
lean_object* v___x_2110_; 
if (v_isShared_2108_ == 0)
{
lean_ctor_set_tag(v___x_2107_, 1);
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
v___y_2031_ = v___y_2093_;
v___y_2032_ = v___y_2096_;
v___y_2033_ = v___y_2095_;
v___y_2034_ = v___y_2094_;
v___y_2035_ = v___y_2097_;
v___y_2036_ = v___y_2098_;
v___y_2037_ = v___y_2099_;
v___y_2038_ = v___y_2100_;
v___y_2039_ = v___y_2102_;
v___y_2040_ = v___y_2101_;
v___y_2041_ = v___y_2103_;
v_a_2042_ = v___x_2110_;
goto v___jp_2030_;
}
}
}
else
{
lean_object* v_a_2113_; 
v_a_2113_ = lean_ctor_get(v___y_2104_, 0);
lean_inc(v_a_2113_);
lean_dec_ref_known(v___y_2104_, 1);
v___y_2066_ = v___y_2093_;
v___y_2067_ = v___y_2092_;
v___y_2068_ = v___y_2094_;
v___y_2069_ = v___y_2096_;
v___y_2070_ = v___y_2095_;
v___y_2071_ = v___y_2097_;
v___y_2072_ = v___y_2098_;
v___y_2073_ = v___y_2099_;
v___y_2074_ = v___y_2100_;
v___y_2075_ = v___y_2101_;
v___y_2076_ = v___y_2102_;
v___y_2077_ = v___y_2103_;
v_a_2078_ = v_a_2113_;
goto v___jp_2065_;
}
}
v___jp_2114_:
{
lean_object* v___x_2127_; double v___x_2128_; double v___x_2129_; double v___x_2130_; double v___x_2131_; double v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; 
v___x_2127_ = lean_io_mono_nanos_now();
v___x_2128_ = lean_float_of_nat(v___y_2115_);
lean_dec(v___y_2115_);
v___x_2129_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2130_ = lean_float_div(v___x_2128_, v___x_2129_);
v___x_2131_ = lean_float_of_nat(v___x_2127_);
lean_dec(v___x_2127_);
v___x_2132_ = lean_float_div(v___x_2131_, v___x_2129_);
v___x_2133_ = lean_box_float(v___x_2130_);
v___x_2134_ = lean_box_float(v___x_2132_);
v___x_2135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2135_, 0, v___x_2133_);
lean_ctor_set(v___x_2135_, 1, v___x_2134_);
v___x_2136_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2136_, 0, v_a_2126_);
lean_ctor_set(v___x_2136_, 1, v___x_2135_);
lean_inc_ref(v___y_2119_);
v___x_2137_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_reduceSparseCasesOn_spec__6(v___y_2121_, v___y_2122_, v___y_2119_, v___y_2125_, v___y_2124_, v___y_2116_, v___f_2029_, v___x_2136_, v___y_2120_, v___y_2123_, v___y_2118_, v___y_2117_);
return v___x_2137_;
}
v___jp_2138_:
{
lean_object* v___x_2151_; 
v___x_2151_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2151_, 0, v_a_2150_);
v___y_2115_ = v___y_2139_;
v___y_2116_ = v___y_2140_;
v___y_2117_ = v___y_2143_;
v___y_2118_ = v___y_2142_;
v___y_2119_ = v___y_2141_;
v___y_2120_ = v___y_2144_;
v___y_2121_ = v___y_2145_;
v___y_2122_ = v___y_2146_;
v___y_2123_ = v___y_2148_;
v___y_2124_ = v___y_2147_;
v___y_2125_ = v___y_2149_;
v_a_2126_ = v___x_2151_;
goto v___jp_2114_;
}
v___jp_2152_:
{
uint8_t v___x_2166_; 
v___x_2166_ = l_Lean_Exception_isInterrupt(v_a_2165_);
if (v___x_2166_ == 0)
{
uint8_t v___x_2167_; 
lean_inc_ref(v_a_2165_);
v___x_2167_ = l_Lean_Exception_isRuntime(v_a_2165_);
if (v___x_2167_ == 0)
{
lean_object* v___x_2168_; 
lean_inc_ref(v___y_2155_);
lean_inc(v___y_2157_);
lean_inc_ref(v___y_2158_);
lean_inc(v___y_2163_);
lean_inc_ref(v___y_2159_);
v___x_2168_ = lean_apply_5(v___y_2155_, v___y_2159_, v___y_2163_, v___y_2158_, v___y_2157_, lean_box(0));
if (lean_ptr_tag(v___x_2168_) == 0)
{
lean_object* v_a_2169_; uint8_t v___x_2170_; 
v_a_2169_ = lean_ctor_get(v___x_2168_, 0);
lean_inc(v_a_2169_);
lean_dec_ref_known(v___x_2168_, 1);
v___x_2170_ = lean_unbox(v_a_2169_);
lean_dec(v_a_2169_);
if (v___x_2170_ == 0)
{
v___y_2139_ = v___y_2153_;
v___y_2140_ = v___y_2154_;
v___y_2141_ = v___y_2156_;
v___y_2142_ = v___y_2158_;
v___y_2143_ = v___y_2157_;
v___y_2144_ = v___y_2159_;
v___y_2145_ = v___y_2160_;
v___y_2146_ = v___y_2161_;
v___y_2147_ = v___y_2162_;
v___y_2148_ = v___y_2163_;
v___y_2149_ = v___y_2164_;
v_a_2150_ = v_a_2165_;
goto v___jp_2138_;
}
else
{
lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v___x_2173_; lean_object* v___x_2174_; lean_object* v___x_2175_; 
v___x_2171_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___closed__1, &l_Lean_Meta_splitSparseCasesOn___closed__1_once, _init_l_Lean_Meta_splitSparseCasesOn___closed__1);
v___x_2172_ = l_Lean_Exception_toMessageData(v_a_2165_);
v___x_2173_ = l_Lean_indentD(v___x_2172_);
v___x_2174_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2174_, 0, v___x_2171_);
lean_ctor_set(v___x_2174_, 1, v___x_2173_);
lean_inc(v___y_2160_);
v___x_2175_ = l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0(v___y_2160_, v___x_2174_, v___y_2159_, v___y_2163_, v___y_2158_, v___y_2157_);
if (lean_ptr_tag(v___x_2175_) == 0)
{
lean_dec_ref_known(v___x_2175_, 1);
v___y_2139_ = v___y_2153_;
v___y_2140_ = v___y_2154_;
v___y_2141_ = v___y_2156_;
v___y_2142_ = v___y_2158_;
v___y_2143_ = v___y_2157_;
v___y_2144_ = v___y_2159_;
v___y_2145_ = v___y_2160_;
v___y_2146_ = v___y_2161_;
v___y_2147_ = v___y_2162_;
v___y_2148_ = v___y_2163_;
v___y_2149_ = v___y_2164_;
v_a_2150_ = v_a_2165_;
goto v___jp_2138_;
}
else
{
lean_object* v_a_2176_; 
lean_dec_ref(v_a_2165_);
v_a_2176_ = lean_ctor_get(v___x_2175_, 0);
lean_inc(v_a_2176_);
lean_dec_ref_known(v___x_2175_, 1);
v___y_2139_ = v___y_2153_;
v___y_2140_ = v___y_2154_;
v___y_2141_ = v___y_2156_;
v___y_2142_ = v___y_2158_;
v___y_2143_ = v___y_2157_;
v___y_2144_ = v___y_2159_;
v___y_2145_ = v___y_2160_;
v___y_2146_ = v___y_2161_;
v___y_2147_ = v___y_2162_;
v___y_2148_ = v___y_2163_;
v___y_2149_ = v___y_2164_;
v_a_2150_ = v_a_2176_;
goto v___jp_2138_;
}
}
}
else
{
lean_object* v_a_2177_; 
lean_dec_ref(v_a_2165_);
v_a_2177_ = lean_ctor_get(v___x_2168_, 0);
lean_inc(v_a_2177_);
lean_dec_ref_known(v___x_2168_, 1);
v___y_2139_ = v___y_2153_;
v___y_2140_ = v___y_2154_;
v___y_2141_ = v___y_2156_;
v___y_2142_ = v___y_2158_;
v___y_2143_ = v___y_2157_;
v___y_2144_ = v___y_2159_;
v___y_2145_ = v___y_2160_;
v___y_2146_ = v___y_2161_;
v___y_2147_ = v___y_2162_;
v___y_2148_ = v___y_2163_;
v___y_2149_ = v___y_2164_;
v_a_2150_ = v_a_2177_;
goto v___jp_2138_;
}
}
else
{
v___y_2139_ = v___y_2153_;
v___y_2140_ = v___y_2154_;
v___y_2141_ = v___y_2156_;
v___y_2142_ = v___y_2158_;
v___y_2143_ = v___y_2157_;
v___y_2144_ = v___y_2159_;
v___y_2145_ = v___y_2160_;
v___y_2146_ = v___y_2161_;
v___y_2147_ = v___y_2162_;
v___y_2148_ = v___y_2163_;
v___y_2149_ = v___y_2164_;
v_a_2150_ = v_a_2165_;
goto v___jp_2138_;
}
}
else
{
v___y_2139_ = v___y_2153_;
v___y_2140_ = v___y_2154_;
v___y_2141_ = v___y_2156_;
v___y_2142_ = v___y_2158_;
v___y_2143_ = v___y_2157_;
v___y_2144_ = v___y_2159_;
v___y_2145_ = v___y_2160_;
v___y_2146_ = v___y_2161_;
v___y_2147_ = v___y_2162_;
v___y_2148_ = v___y_2163_;
v___y_2149_ = v___y_2164_;
v_a_2150_ = v_a_2165_;
goto v___jp_2138_;
}
}
v___jp_2178_:
{
if (lean_ptr_tag(v___y_2191_) == 0)
{
lean_object* v_a_2192_; lean_object* v___x_2194_; uint8_t v_isShared_2195_; uint8_t v_isSharedCheck_2199_; 
v_a_2192_ = lean_ctor_get(v___y_2191_, 0);
v_isSharedCheck_2199_ = !lean_is_exclusive(v___y_2191_);
if (v_isSharedCheck_2199_ == 0)
{
v___x_2194_ = v___y_2191_;
v_isShared_2195_ = v_isSharedCheck_2199_;
goto v_resetjp_2193_;
}
else
{
lean_inc(v_a_2192_);
lean_dec(v___y_2191_);
v___x_2194_ = lean_box(0);
v_isShared_2195_ = v_isSharedCheck_2199_;
goto v_resetjp_2193_;
}
v_resetjp_2193_:
{
lean_object* v___x_2197_; 
if (v_isShared_2195_ == 0)
{
lean_ctor_set_tag(v___x_2194_, 1);
v___x_2197_ = v___x_2194_;
goto v_reusejp_2196_;
}
else
{
lean_object* v_reuseFailAlloc_2198_; 
v_reuseFailAlloc_2198_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2198_, 0, v_a_2192_);
v___x_2197_ = v_reuseFailAlloc_2198_;
goto v_reusejp_2196_;
}
v_reusejp_2196_:
{
v___y_2115_ = v___y_2179_;
v___y_2116_ = v___y_2181_;
v___y_2117_ = v___y_2184_;
v___y_2118_ = v___y_2183_;
v___y_2119_ = v___y_2182_;
v___y_2120_ = v___y_2185_;
v___y_2121_ = v___y_2186_;
v___y_2122_ = v___y_2187_;
v___y_2123_ = v___y_2189_;
v___y_2124_ = v___y_2188_;
v___y_2125_ = v___y_2190_;
v_a_2126_ = v___x_2197_;
goto v___jp_2114_;
}
}
}
else
{
lean_object* v_a_2200_; 
v_a_2200_ = lean_ctor_get(v___y_2191_, 0);
lean_inc(v_a_2200_);
lean_dec_ref_known(v___y_2191_, 1);
v___y_2153_ = v___y_2179_;
v___y_2154_ = v___y_2181_;
v___y_2155_ = v___y_2180_;
v___y_2156_ = v___y_2182_;
v___y_2157_ = v___y_2184_;
v___y_2158_ = v___y_2183_;
v___y_2159_ = v___y_2185_;
v___y_2160_ = v___y_2186_;
v___y_2161_ = v___y_2187_;
v___y_2162_ = v___y_2188_;
v___y_2163_ = v___y_2189_;
v___y_2164_ = v___y_2190_;
v_a_2165_ = v_a_2200_;
goto v___jp_2152_;
}
}
v___jp_2202_:
{
lean_object* v___x_2218_; lean_object* v_a_2219_; lean_object* v___x_2221_; uint8_t v_isShared_2222_; uint8_t v_isSharedCheck_2255_; 
v___x_2218_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_reduceSparseCasesOn_spec__4___redArg(v___y_2211_);
v_a_2219_ = lean_ctor_get(v___x_2218_, 0);
v_isSharedCheck_2255_ = !lean_is_exclusive(v___x_2218_);
if (v_isSharedCheck_2255_ == 0)
{
v___x_2221_ = v___x_2218_;
v_isShared_2222_ = v_isSharedCheck_2255_;
goto v_resetjp_2220_;
}
else
{
lean_inc(v_a_2219_);
lean_dec(v___x_2218_);
v___x_2221_ = lean_box(0);
v_isShared_2222_ = v_isSharedCheck_2255_;
goto v_resetjp_2220_;
}
v_resetjp_2220_:
{
lean_object* v___x_2223_; uint8_t v___x_2224_; 
v___x_2223_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2224_ = l_Lean_Option_get___at___00Lean_Meta_reduceSparseCasesOn_spec__5(v___y_2217_, v___x_2223_);
if (v___x_2224_ == 0)
{
lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; uint8_t v___x_2228_; 
v___x_2225_ = lean_io_mono_nanos_now();
v___x_2226_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__8));
lean_inc(v___y_2213_);
v___x_2227_ = l_Lean_Name_append(v___x_2226_, v___y_2213_);
v___x_2228_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_2208_, v___y_2217_, v___x_2227_);
lean_dec(v___x_2227_);
if (v___x_2228_ == 0)
{
lean_object* v___x_2229_; lean_object* v___x_2230_; 
lean_del_object(v___x_2221_);
v___x_2229_ = lean_box(0);
v___x_2230_ = l_Lean_Meta_splitSparseCasesOn___lam__0(v___y_2203_, v___x_2201_, v___y_2206_, v_mvarId_1914_, v___x_2224_, v___y_2205_, v___y_2204_, v___x_2229_, v___y_2212_, v___y_2216_, v___y_2210_, v___y_2211_);
lean_dec_ref(v___y_2206_);
v___y_2179_ = v___x_2225_;
v___y_2180_ = v___y_2207_;
v___y_2181_ = v_a_2219_;
v___y_2182_ = v___y_2209_;
v___y_2183_ = v___y_2210_;
v___y_2184_ = v___y_2211_;
v___y_2185_ = v___y_2212_;
v___y_2186_ = v___y_2213_;
v___y_2187_ = v___y_2214_;
v___y_2188_ = v___y_2215_;
v___y_2189_ = v___y_2216_;
v___y_2190_ = v___y_2217_;
v___y_2191_ = v___x_2230_;
goto v___jp_2178_;
}
else
{
lean_object* v___x_2231_; lean_object* v___x_2233_; 
v___x_2231_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___closed__3, &l_Lean_Meta_splitSparseCasesOn___closed__3_once, _init_l_Lean_Meta_splitSparseCasesOn___closed__3);
lean_inc(v_mvarId_1914_);
if (v_isShared_2222_ == 0)
{
lean_ctor_set_tag(v___x_2221_, 2);
lean_ctor_set(v___x_2221_, 0, v_mvarId_1914_);
v___x_2233_ = v___x_2221_;
goto v_reusejp_2232_;
}
else
{
lean_object* v_reuseFailAlloc_2239_; 
v_reuseFailAlloc_2239_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2239_, 0, v_mvarId_1914_);
v___x_2233_ = v_reuseFailAlloc_2239_;
goto v_reusejp_2232_;
}
v_reusejp_2232_:
{
lean_object* v___x_2234_; lean_object* v___x_2235_; 
v___x_2234_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2234_, 0, v___x_2231_);
lean_ctor_set(v___x_2234_, 1, v___x_2233_);
lean_inc(v___y_2213_);
v___x_2235_ = l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0(v___y_2213_, v___x_2234_, v___y_2212_, v___y_2216_, v___y_2210_, v___y_2211_);
if (lean_ptr_tag(v___x_2235_) == 0)
{
lean_object* v_a_2236_; lean_object* v___x_2237_; 
v_a_2236_ = lean_ctor_get(v___x_2235_, 0);
lean_inc(v_a_2236_);
lean_dec_ref_known(v___x_2235_, 1);
v___x_2237_ = l_Lean_Meta_splitSparseCasesOn___lam__0(v___y_2203_, v___x_2201_, v___y_2206_, v_mvarId_1914_, v___x_2224_, v___y_2205_, v___y_2204_, v_a_2236_, v___y_2212_, v___y_2216_, v___y_2210_, v___y_2211_);
lean_dec_ref(v___y_2206_);
v___y_2179_ = v___x_2225_;
v___y_2180_ = v___y_2207_;
v___y_2181_ = v_a_2219_;
v___y_2182_ = v___y_2209_;
v___y_2183_ = v___y_2210_;
v___y_2184_ = v___y_2211_;
v___y_2185_ = v___y_2212_;
v___y_2186_ = v___y_2213_;
v___y_2187_ = v___y_2214_;
v___y_2188_ = v___y_2215_;
v___y_2189_ = v___y_2216_;
v___y_2190_ = v___y_2217_;
v___y_2191_ = v___x_2237_;
goto v___jp_2178_;
}
else
{
lean_object* v_a_2238_; 
lean_dec_ref(v___y_2206_);
lean_dec(v___y_2205_);
lean_dec_ref(v___y_2203_);
lean_dec(v_mvarId_1914_);
v_a_2238_ = lean_ctor_get(v___x_2235_, 0);
lean_inc(v_a_2238_);
lean_dec_ref_known(v___x_2235_, 1);
v___y_2153_ = v___x_2225_;
v___y_2154_ = v_a_2219_;
v___y_2155_ = v___y_2207_;
v___y_2156_ = v___y_2209_;
v___y_2157_ = v___y_2211_;
v___y_2158_ = v___y_2210_;
v___y_2159_ = v___y_2212_;
v___y_2160_ = v___y_2213_;
v___y_2161_ = v___y_2214_;
v___y_2162_ = v___y_2215_;
v___y_2163_ = v___y_2216_;
v___y_2164_ = v___y_2217_;
v_a_2165_ = v_a_2238_;
goto v___jp_2152_;
}
}
}
}
else
{
lean_object* v___x_2240_; lean_object* v___x_2241_; lean_object* v___x_2242_; uint8_t v___x_2243_; 
v___x_2240_ = lean_io_get_num_heartbeats();
v___x_2241_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__8));
lean_inc(v___y_2213_);
v___x_2242_ = l_Lean_Name_append(v___x_2241_, v___y_2213_);
v___x_2243_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_2208_, v___y_2217_, v___x_2242_);
lean_dec(v___x_2242_);
if (v___x_2243_ == 0)
{
lean_object* v___x_2244_; lean_object* v___x_2245_; 
lean_del_object(v___x_2221_);
v___x_2244_ = lean_box(0);
v___x_2245_ = l_Lean_Meta_splitSparseCasesOn___lam__2(v___y_2203_, v___x_2201_, v___y_2206_, v_mvarId_1914_, v___y_2205_, v___x_2224_, v___x_2244_, v___y_2212_, v___y_2216_, v___y_2210_, v___y_2211_);
lean_dec_ref(v___y_2206_);
v___y_2092_ = v___y_2207_;
v___y_2093_ = v_a_2219_;
v___y_2094_ = v___y_2209_;
v___y_2095_ = v___y_2210_;
v___y_2096_ = v___y_2211_;
v___y_2097_ = v___x_2240_;
v___y_2098_ = v___y_2212_;
v___y_2099_ = v___y_2213_;
v___y_2100_ = v___y_2214_;
v___y_2101_ = v___y_2215_;
v___y_2102_ = v___y_2216_;
v___y_2103_ = v___y_2217_;
v___y_2104_ = v___x_2245_;
goto v___jp_2091_;
}
else
{
lean_object* v___x_2246_; lean_object* v___x_2248_; 
v___x_2246_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___closed__3, &l_Lean_Meta_splitSparseCasesOn___closed__3_once, _init_l_Lean_Meta_splitSparseCasesOn___closed__3);
lean_inc(v_mvarId_1914_);
if (v_isShared_2222_ == 0)
{
lean_ctor_set_tag(v___x_2221_, 2);
lean_ctor_set(v___x_2221_, 0, v_mvarId_1914_);
v___x_2248_ = v___x_2221_;
goto v_reusejp_2247_;
}
else
{
lean_object* v_reuseFailAlloc_2254_; 
v_reuseFailAlloc_2254_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2254_, 0, v_mvarId_1914_);
v___x_2248_ = v_reuseFailAlloc_2254_;
goto v_reusejp_2247_;
}
v_reusejp_2247_:
{
lean_object* v___x_2249_; lean_object* v___x_2250_; 
v___x_2249_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2249_, 0, v___x_2246_);
lean_ctor_set(v___x_2249_, 1, v___x_2248_);
lean_inc(v___y_2213_);
v___x_2250_ = l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0(v___y_2213_, v___x_2249_, v___y_2212_, v___y_2216_, v___y_2210_, v___y_2211_);
if (lean_ptr_tag(v___x_2250_) == 0)
{
lean_object* v_a_2251_; lean_object* v___x_2252_; 
v_a_2251_ = lean_ctor_get(v___x_2250_, 0);
lean_inc(v_a_2251_);
lean_dec_ref_known(v___x_2250_, 1);
v___x_2252_ = l_Lean_Meta_splitSparseCasesOn___lam__2(v___y_2203_, v___x_2201_, v___y_2206_, v_mvarId_1914_, v___y_2205_, v___x_2224_, v_a_2251_, v___y_2212_, v___y_2216_, v___y_2210_, v___y_2211_);
lean_dec_ref(v___y_2206_);
v___y_2092_ = v___y_2207_;
v___y_2093_ = v_a_2219_;
v___y_2094_ = v___y_2209_;
v___y_2095_ = v___y_2210_;
v___y_2096_ = v___y_2211_;
v___y_2097_ = v___x_2240_;
v___y_2098_ = v___y_2212_;
v___y_2099_ = v___y_2213_;
v___y_2100_ = v___y_2214_;
v___y_2101_ = v___y_2215_;
v___y_2102_ = v___y_2216_;
v___y_2103_ = v___y_2217_;
v___y_2104_ = v___x_2252_;
goto v___jp_2091_;
}
else
{
lean_object* v_a_2253_; 
lean_dec_ref(v___y_2206_);
lean_dec(v___y_2205_);
lean_dec_ref(v___y_2203_);
lean_dec(v_mvarId_1914_);
v_a_2253_ = lean_ctor_get(v___x_2250_, 0);
lean_inc(v_a_2253_);
lean_dec_ref_known(v___x_2250_, 1);
v___y_2066_ = v_a_2219_;
v___y_2067_ = v___y_2207_;
v___y_2068_ = v___y_2209_;
v___y_2069_ = v___y_2211_;
v___y_2070_ = v___y_2210_;
v___y_2071_ = v___x_2240_;
v___y_2072_ = v___y_2212_;
v___y_2073_ = v___y_2213_;
v___y_2074_ = v___y_2214_;
v___y_2075_ = v___y_2215_;
v___y_2076_ = v___y_2216_;
v___y_2077_ = v___y_2217_;
v_a_2078_ = v_a_2253_;
goto v___jp_2065_;
}
}
}
}
}
}
v___jp_2256_:
{
lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; lean_object* v___x_2277_; 
v___x_2273_ = lean_array_get(v___x_2201_, v___y_2268_, v___y_2258_);
lean_dec(v___y_2258_);
lean_dec_ref(v___y_2268_);
v___x_2274_ = l_Lean_Expr_fvarId_x21(v___x_2273_);
lean_dec(v___x_2273_);
v___x_2275_ = ((lean_object*)(l_Lean_Meta_splitSparseCasesOn___lam__0___closed__0));
v___x_2276_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2276_, 0, v___y_2262_);
v___x_2277_ = l_Lean_MVarId_cases(v_mvarId_1914_, v___x_2274_, v___x_2275_, v___y_2265_, v___x_2276_, v___y_2265_, v___y_2269_, v___y_2270_, v___y_2271_, v___y_2272_);
if (lean_ptr_tag(v___x_2277_) == 0)
{
lean_object* v_a_2278_; size_t v_sz_2279_; size_t v___x_2280_; lean_object* v___x_2281_; 
v_a_2278_ = lean_ctor_get(v___x_2277_, 0);
lean_inc(v_a_2278_);
lean_dec_ref_known(v___x_2277_, 1);
v_sz_2279_ = lean_array_size(v_a_2278_);
v___x_2280_ = ((size_t)0ULL);
v___x_2281_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_splitSparseCasesOn_spec__3(v___y_2267_, v___y_2261_, v___y_2265_, v_sz_2279_, v___x_2280_, v_a_2278_, v___y_2269_, v___y_2270_, v___y_2271_, v___y_2272_);
if (lean_ptr_tag(v___x_2281_) == 0)
{
lean_dec(v___y_2264_);
return v___x_2281_;
}
else
{
lean_object* v_a_2282_; 
v_a_2282_ = lean_ctor_get(v___x_2281_, 0);
lean_inc(v_a_2282_);
v___y_1980_ = v___y_2257_;
v___y_1981_ = v___y_2260_;
v___y_1982_ = v___y_2259_;
v___y_1983_ = v___y_2263_;
v___y_1984_ = v___y_2264_;
v___y_1985_ = v___y_2266_;
v___y_1986_ = v___x_2281_;
v_a_1987_ = v_a_2282_;
goto v___jp_1979_;
}
}
else
{
lean_object* v_a_2283_; lean_object* v___x_2285_; uint8_t v_isShared_2286_; uint8_t v_isSharedCheck_2290_; 
lean_dec(v___y_2267_);
lean_dec_ref(v___y_2261_);
v_a_2283_ = lean_ctor_get(v___x_2277_, 0);
v_isSharedCheck_2290_ = !lean_is_exclusive(v___x_2277_);
if (v_isSharedCheck_2290_ == 0)
{
v___x_2285_ = v___x_2277_;
v_isShared_2286_ = v_isSharedCheck_2290_;
goto v_resetjp_2284_;
}
else
{
lean_inc(v_a_2283_);
lean_dec(v___x_2277_);
v___x_2285_ = lean_box(0);
v_isShared_2286_ = v_isSharedCheck_2290_;
goto v_resetjp_2284_;
}
v_resetjp_2284_:
{
lean_object* v___x_2288_; 
lean_inc(v_a_2283_);
if (v_isShared_2286_ == 0)
{
v___x_2288_ = v___x_2285_;
goto v_reusejp_2287_;
}
else
{
lean_object* v_reuseFailAlloc_2289_; 
v_reuseFailAlloc_2289_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2289_, 0, v_a_2283_);
v___x_2288_ = v_reuseFailAlloc_2289_;
goto v_reusejp_2287_;
}
v_reusejp_2287_:
{
v___y_1980_ = v___y_2257_;
v___y_1981_ = v___y_2260_;
v___y_1982_ = v___y_2259_;
v___y_1983_ = v___y_2263_;
v___y_1984_ = v___y_2264_;
v___y_1985_ = v___y_2266_;
v___y_1986_ = v___x_2288_;
v_a_1987_ = v_a_2283_;
goto v___jp_1979_;
}
}
}
}
v___jp_2291_:
{
lean_object* v___x_2308_; uint8_t v___x_2309_; 
v___x_2308_ = lean_array_get_borrowed(v___x_2201_, v___y_2303_, v_majorPos_2296_);
v___x_2309_ = l_Lean_Expr_isFVar(v___x_2308_);
if (v___x_2309_ == 0)
{
lean_object* v___x_2310_; lean_object* v___x_2311_; lean_object* v___x_2312_; lean_object* v___x_2313_; lean_object* v_a_2314_; lean_object* v___x_2316_; uint8_t v_isShared_2317_; uint8_t v_isSharedCheck_2321_; 
lean_inc(v___x_2308_);
lean_dec_ref(v___y_2303_);
lean_dec(v___y_2302_);
lean_dec_ref(v_insterestingCtors_2297_);
lean_dec(v_majorPos_2296_);
lean_dec_ref(v___y_2295_);
lean_dec(v_mvarId_1914_);
v___x_2310_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2, &l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2_once, _init_l_Lean_Meta_splitSparseCasesOn___lam__0___closed__2);
v___x_2311_ = l_Lean_indentExpr(v___x_2308_);
v___x_2312_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2312_, 0, v___x_2310_);
lean_ctor_set(v___x_2312_, 1, v___x_2311_);
v___x_2313_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_2312_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_);
v_a_2314_ = lean_ctor_get(v___x_2313_, 0);
v_isSharedCheck_2321_ = !lean_is_exclusive(v___x_2313_);
if (v_isSharedCheck_2321_ == 0)
{
v___x_2316_ = v___x_2313_;
v_isShared_2317_ = v_isSharedCheck_2321_;
goto v_resetjp_2315_;
}
else
{
lean_inc(v_a_2314_);
lean_dec(v___x_2313_);
v___x_2316_ = lean_box(0);
v_isShared_2317_ = v_isSharedCheck_2321_;
goto v_resetjp_2315_;
}
v_resetjp_2315_:
{
lean_object* v___x_2319_; 
lean_inc(v_a_2314_);
if (v_isShared_2317_ == 0)
{
v___x_2319_ = v___x_2316_;
goto v_reusejp_2318_;
}
else
{
lean_object* v_reuseFailAlloc_2320_; 
v_reuseFailAlloc_2320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2320_, 0, v_a_2314_);
v___x_2319_ = v_reuseFailAlloc_2320_;
goto v_reusejp_2318_;
}
v_reusejp_2318_:
{
v___y_1980_ = v___y_2292_;
v___y_1981_ = v___y_2293_;
v___y_1982_ = v___y_2294_;
v___y_1983_ = v___y_2298_;
v___y_1984_ = v___y_2299_;
v___y_1985_ = v___y_2301_;
v___y_1986_ = v___x_2319_;
v_a_1987_ = v_a_2314_;
goto v___jp_1979_;
}
}
}
else
{
v___y_2257_ = v___y_2292_;
v___y_2258_ = v_majorPos_2296_;
v___y_2259_ = v___y_2294_;
v___y_2260_ = v___y_2293_;
v___y_2261_ = v___y_2295_;
v___y_2262_ = v_insterestingCtors_2297_;
v___y_2263_ = v___y_2298_;
v___y_2264_ = v___y_2299_;
v___y_2265_ = v___y_2300_;
v___y_2266_ = v___y_2301_;
v___y_2267_ = v___y_2302_;
v___y_2268_ = v___y_2303_;
v___y_2269_ = v___y_2304_;
v___y_2270_ = v___y_2305_;
v___y_2271_ = v___y_2306_;
v___y_2272_ = v___y_2307_;
goto v___jp_2256_;
}
}
v___jp_2322_:
{
if (lean_ptr_tag(v_f_2323_) == 4)
{
lean_object* v_declName_2329_; lean_object* v___x_2330_; 
v_declName_2329_ = lean_ctor_get(v_f_2323_, 0);
lean_inc_n(v_declName_2329_, 2);
lean_dec_ref_known(v_f_2323_, 2);
v___x_2330_ = l_Lean_Meta_getSparseCasesOnInfo___redArg(v_declName_2329_, v___y_2328_);
if (lean_ptr_tag(v___x_2330_) == 0)
{
lean_object* v_a_2331_; 
v_a_2331_ = lean_ctor_get(v___x_2330_, 0);
lean_inc(v_a_2331_);
lean_dec_ref_known(v___x_2330_, 1);
if (lean_obj_tag(v_a_2331_) == 1)
{
lean_object* v_toCold_2332_; lean_object* v_options_2333_; lean_object* v_val_2334_; lean_object* v___x_2336_; uint8_t v_isShared_2337_; uint8_t v_isSharedCheck_2380_; 
v_toCold_2332_ = lean_ctor_get(v___y_2327_, 0);
v_options_2333_ = lean_ctor_get(v_toCold_2332_, 2);
v_val_2334_ = lean_ctor_get(v_a_2331_, 0);
v_isSharedCheck_2380_ = !lean_is_exclusive(v_a_2331_);
if (v_isSharedCheck_2380_ == 0)
{
v___x_2336_ = v_a_2331_;
v_isShared_2337_ = v_isSharedCheck_2380_;
goto v_resetjp_2335_;
}
else
{
lean_inc(v_val_2334_);
lean_dec(v_a_2331_);
v___x_2336_ = lean_box(0);
v_isShared_2337_ = v_isSharedCheck_2380_;
goto v_resetjp_2335_;
}
v_resetjp_2335_:
{
lean_object* v_inheritedTraceOptions_2338_; uint8_t v_hasTrace_2339_; lean_object* v___x_2340_; lean_object* v___f_2341_; 
v_inheritedTraceOptions_2338_ = lean_ctor_get(v_toCold_2332_, 11);
v_hasTrace_2339_ = lean_ctor_get_uint8(v_options_2333_, sizeof(void*)*1);
v___x_2340_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__5));
v___f_2341_ = ((lean_object*)(l_Lean_Meta_splitSparseCasesOn___closed__4));
if (v_hasTrace_2339_ == 0)
{
lean_object* v_majorPos_2342_; lean_object* v_arity_2343_; lean_object* v_insterestingCtors_2344_; lean_object* v___x_2345_; uint8_t v___x_2346_; 
lean_del_object(v___x_2336_);
v_majorPos_2342_ = lean_ctor_get(v_val_2334_, 1);
lean_inc(v_majorPos_2342_);
v_arity_2343_ = lean_ctor_get(v_val_2334_, 2);
v_insterestingCtors_2344_ = lean_ctor_get(v_val_2334_, 3);
lean_inc_ref(v_insterestingCtors_2344_);
v___x_2345_ = lean_array_get_size(v_xs_2324_);
v___x_2346_ = lean_nat_dec_lt(v___x_2345_, v_arity_2343_);
if (v___x_2346_ == 0)
{
v___y_2292_ = v___f_2341_;
v___y_2293_ = v___y_2328_;
v___y_2294_ = v___y_2327_;
v___y_2295_ = v_val_2334_;
v_majorPos_2296_ = v_majorPos_2342_;
v_insterestingCtors_2297_ = v_insterestingCtors_2344_;
v___y_2298_ = v___y_2325_;
v___y_2299_ = v___x_2340_;
v___y_2300_ = v_hasTrace_2339_;
v___y_2301_ = v___y_2326_;
v___y_2302_ = v_declName_2329_;
v___y_2303_ = v_xs_2324_;
v___y_2304_ = v___y_2325_;
v___y_2305_ = v___y_2326_;
v___y_2306_ = v___y_2327_;
v___y_2307_ = v___y_2328_;
goto v___jp_2291_;
}
else
{
lean_object* v___x_2347_; lean_object* v___x_2348_; lean_object* v_a_2349_; lean_object* v___x_2351_; uint8_t v_isShared_2352_; uint8_t v_isSharedCheck_2356_; 
lean_dec_ref(v_insterestingCtors_2344_);
lean_dec(v_majorPos_2342_);
lean_dec(v_val_2334_);
lean_dec(v_declName_2329_);
lean_dec_ref(v_xs_2324_);
lean_dec(v_mvarId_1914_);
v___x_2347_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1, &l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1_once, _init_l_Lean_Meta_reduceSparseCasesOn___lam__2___closed__1);
v___x_2348_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_2347_, v___y_2325_, v___y_2326_, v___y_2327_, v___y_2328_);
v_a_2349_ = lean_ctor_get(v___x_2348_, 0);
v_isSharedCheck_2356_ = !lean_is_exclusive(v___x_2348_);
if (v_isSharedCheck_2356_ == 0)
{
v___x_2351_ = v___x_2348_;
v_isShared_2352_ = v_isSharedCheck_2356_;
goto v_resetjp_2350_;
}
else
{
lean_inc(v_a_2349_);
lean_dec(v___x_2348_);
v___x_2351_ = lean_box(0);
v_isShared_2352_ = v_isSharedCheck_2356_;
goto v_resetjp_2350_;
}
v_resetjp_2350_:
{
lean_object* v___x_2354_; 
lean_inc(v_a_2349_);
if (v_isShared_2352_ == 0)
{
v___x_2354_ = v___x_2351_;
goto v_reusejp_2353_;
}
else
{
lean_object* v_reuseFailAlloc_2355_; 
v_reuseFailAlloc_2355_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2355_, 0, v_a_2349_);
v___x_2354_ = v_reuseFailAlloc_2355_;
goto v_reusejp_2353_;
}
v_reusejp_2353_:
{
v___y_1980_ = v___f_2341_;
v___y_1981_ = v___y_2328_;
v___y_1982_ = v___y_2327_;
v___y_1983_ = v___y_2325_;
v___y_1984_ = v___x_2340_;
v___y_1985_ = v___y_2326_;
v___y_1986_ = v___x_2354_;
v_a_1987_ = v_a_2349_;
goto v___jp_1979_;
}
}
}
}
else
{
lean_object* v___x_2357_; lean_object* v___x_2358_; uint8_t v___x_2359_; 
v___x_2357_ = ((lean_object*)(l_Lean_Meta_reduceSparseCasesOn___closed__6));
v___x_2358_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__9, &l_Lean_Meta_reduceSparseCasesOn___closed__9_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__9);
v___x_2359_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2338_, v_options_2333_, v___x_2358_);
if (v___x_2359_ == 0)
{
lean_object* v___x_2360_; uint8_t v___x_2361_; 
v___x_2360_ = l_Lean_trace_profiler;
v___x_2361_ = l_Lean_Option_get___at___00Lean_Meta_reduceSparseCasesOn_spec__5(v_options_2333_, v___x_2360_);
if (v___x_2361_ == 0)
{
if (v___x_2359_ == 0)
{
lean_object* v___x_2362_; lean_object* v___x_2363_; 
lean_del_object(v___x_2336_);
v___x_2362_ = lean_box(0);
v___x_2363_ = l_Lean_Meta_splitSparseCasesOn___lam__0(v_val_2334_, v___x_2201_, v_xs_2324_, v_mvarId_1914_, v___x_2361_, v_declName_2329_, v_hasTrace_2339_, v___x_2362_, v___y_2325_, v___y_2326_, v___y_2327_, v___y_2328_);
lean_dec_ref(v_xs_2324_);
v___y_1971_ = v___f_2341_;
v___y_1972_ = v___y_2327_;
v___y_1973_ = v___y_2328_;
v___y_1974_ = v___y_2325_;
v___y_1975_ = v___x_2340_;
v___y_1976_ = v___y_2326_;
v___y_1977_ = v___x_2363_;
goto v___jp_1970_;
}
else
{
lean_object* v___x_2364_; lean_object* v___x_2366_; 
v___x_2364_ = lean_obj_once(&l_Lean_Meta_splitSparseCasesOn___closed__3, &l_Lean_Meta_splitSparseCasesOn___closed__3_once, _init_l_Lean_Meta_splitSparseCasesOn___closed__3);
lean_inc(v_mvarId_1914_);
if (v_isShared_2337_ == 0)
{
lean_ctor_set_tag(v___x_2336_, 2);
lean_ctor_set(v___x_2336_, 0, v_mvarId_1914_);
v___x_2366_ = v___x_2336_;
goto v_reusejp_2365_;
}
else
{
lean_object* v_reuseFailAlloc_2379_; 
v_reuseFailAlloc_2379_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2379_, 0, v_mvarId_1914_);
v___x_2366_ = v_reuseFailAlloc_2379_;
goto v_reusejp_2365_;
}
v_reusejp_2365_:
{
lean_object* v___x_2367_; lean_object* v___x_2368_; 
v___x_2367_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2367_, 0, v___x_2364_);
lean_ctor_set(v___x_2367_, 1, v___x_2366_);
v___x_2368_ = l_Lean_addTrace___at___00Lean_Meta_splitSparseCasesOn_spec__0(v___x_2340_, v___x_2367_, v___y_2325_, v___y_2326_, v___y_2327_, v___y_2328_);
if (lean_ptr_tag(v___x_2368_) == 0)
{
lean_object* v_a_2369_; lean_object* v___x_2370_; 
v_a_2369_ = lean_ctor_get(v___x_2368_, 0);
lean_inc(v_a_2369_);
lean_dec_ref_known(v___x_2368_, 1);
v___x_2370_ = l_Lean_Meta_splitSparseCasesOn___lam__0(v_val_2334_, v___x_2201_, v_xs_2324_, v_mvarId_1914_, v___x_2361_, v_declName_2329_, v_hasTrace_2339_, v_a_2369_, v___y_2325_, v___y_2326_, v___y_2327_, v___y_2328_);
lean_dec_ref(v_xs_2324_);
v___y_1971_ = v___f_2341_;
v___y_1972_ = v___y_2327_;
v___y_1973_ = v___y_2328_;
v___y_1974_ = v___y_2325_;
v___y_1975_ = v___x_2340_;
v___y_1976_ = v___y_2326_;
v___y_1977_ = v___x_2370_;
goto v___jp_1970_;
}
else
{
lean_object* v_a_2371_; lean_object* v___x_2373_; uint8_t v_isShared_2374_; uint8_t v_isSharedCheck_2378_; 
lean_dec(v_val_2334_);
lean_dec(v_declName_2329_);
lean_dec_ref(v_xs_2324_);
lean_dec(v_mvarId_1914_);
v_a_2371_ = lean_ctor_get(v___x_2368_, 0);
v_isSharedCheck_2378_ = !lean_is_exclusive(v___x_2368_);
if (v_isSharedCheck_2378_ == 0)
{
v___x_2373_ = v___x_2368_;
v_isShared_2374_ = v_isSharedCheck_2378_;
goto v_resetjp_2372_;
}
else
{
lean_inc(v_a_2371_);
lean_dec(v___x_2368_);
v___x_2373_ = lean_box(0);
v_isShared_2374_ = v_isSharedCheck_2378_;
goto v_resetjp_2372_;
}
v_resetjp_2372_:
{
lean_object* v___x_2376_; 
lean_inc(v_a_2371_);
if (v_isShared_2374_ == 0)
{
v___x_2376_ = v___x_2373_;
goto v_reusejp_2375_;
}
else
{
lean_object* v_reuseFailAlloc_2377_; 
v_reuseFailAlloc_2377_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2377_, 0, v_a_2371_);
v___x_2376_ = v_reuseFailAlloc_2377_;
goto v_reusejp_2375_;
}
v_reusejp_2375_:
{
v___y_1921_ = v___f_2341_;
v___y_1922_ = v___y_2328_;
v___y_1923_ = v___y_2327_;
v___y_1924_ = v___y_2325_;
v___y_1925_ = v___x_2340_;
v___y_1926_ = v___y_2326_;
v___y_1927_ = v___x_2376_;
v_a_1928_ = v_a_2371_;
goto v___jp_1920_;
}
}
}
}
}
}
else
{
lean_del_object(v___x_2336_);
v___y_2203_ = v_val_2334_;
v___y_2204_ = v_hasTrace_2339_;
v___y_2205_ = v_declName_2329_;
v___y_2206_ = v_xs_2324_;
v___y_2207_ = v___f_2341_;
v___y_2208_ = v_inheritedTraceOptions_2338_;
v___y_2209_ = v___x_2357_;
v___y_2210_ = v___y_2327_;
v___y_2211_ = v___y_2328_;
v___y_2212_ = v___y_2325_;
v___y_2213_ = v___x_2340_;
v___y_2214_ = v_hasTrace_2339_;
v___y_2215_ = v___x_2359_;
v___y_2216_ = v___y_2326_;
v___y_2217_ = v_options_2333_;
goto v___jp_2202_;
}
}
else
{
lean_del_object(v___x_2336_);
v___y_2203_ = v_val_2334_;
v___y_2204_ = v_hasTrace_2339_;
v___y_2205_ = v_declName_2329_;
v___y_2206_ = v_xs_2324_;
v___y_2207_ = v___f_2341_;
v___y_2208_ = v_inheritedTraceOptions_2338_;
v___y_2209_ = v___x_2357_;
v___y_2210_ = v___y_2327_;
v___y_2211_ = v___y_2328_;
v___y_2212_ = v___y_2325_;
v___y_2213_ = v___x_2340_;
v___y_2214_ = v_hasTrace_2339_;
v___y_2215_ = v___x_2359_;
v___y_2216_ = v___y_2326_;
v___y_2217_ = v_options_2333_;
goto v___jp_2202_;
}
}
}
}
else
{
lean_object* v___x_2381_; lean_object* v___x_2382_; 
lean_dec(v_a_2331_);
lean_dec(v_declName_2329_);
lean_dec_ref(v_xs_2324_);
lean_dec(v_mvarId_1914_);
v___x_2381_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__11, &l_Lean_Meta_reduceSparseCasesOn___closed__11_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__11);
v___x_2382_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_2381_, v___y_2325_, v___y_2326_, v___y_2327_, v___y_2328_);
return v___x_2382_;
}
}
else
{
lean_object* v_a_2383_; lean_object* v___x_2385_; uint8_t v_isShared_2386_; uint8_t v_isSharedCheck_2390_; 
lean_dec(v_declName_2329_);
lean_dec_ref(v_xs_2324_);
lean_dec(v_mvarId_1914_);
v_a_2383_ = lean_ctor_get(v___x_2330_, 0);
v_isSharedCheck_2390_ = !lean_is_exclusive(v___x_2330_);
if (v_isSharedCheck_2390_ == 0)
{
v___x_2385_ = v___x_2330_;
v_isShared_2386_ = v_isSharedCheck_2390_;
goto v_resetjp_2384_;
}
else
{
lean_inc(v_a_2383_);
lean_dec(v___x_2330_);
v___x_2385_ = lean_box(0);
v_isShared_2386_ = v_isSharedCheck_2390_;
goto v_resetjp_2384_;
}
v_resetjp_2384_:
{
lean_object* v___x_2388_; 
if (v_isShared_2386_ == 0)
{
v___x_2388_ = v___x_2385_;
goto v_reusejp_2387_;
}
else
{
lean_object* v_reuseFailAlloc_2389_; 
v_reuseFailAlloc_2389_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2389_, 0, v_a_2383_);
v___x_2388_ = v_reuseFailAlloc_2389_;
goto v_reusejp_2387_;
}
v_reusejp_2387_:
{
return v___x_2388_;
}
}
}
}
else
{
lean_object* v___x_2391_; lean_object* v___x_2392_; 
lean_dec_ref(v_xs_2324_);
lean_dec_ref(v_f_2323_);
lean_dec(v_mvarId_1914_);
v___x_2391_ = lean_obj_once(&l_Lean_Meta_reduceSparseCasesOn___closed__13, &l_Lean_Meta_reduceSparseCasesOn___closed__13_once, _init_l_Lean_Meta_reduceSparseCasesOn___closed__13);
v___x_2392_ = l_Lean_throwError___at___00Lean_Meta_reduceSparseCasesOn_spec__3___redArg(v___x_2391_, v___y_2325_, v___y_2326_, v___y_2327_, v___y_2328_);
return v___x_2392_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_splitSparseCasesOn___boxed(lean_object* v_mvarId_2422_, lean_object* v_a_2423_, lean_object* v_a_2424_, lean_object* v_a_2425_, lean_object* v_a_2426_, lean_object* v_a_2427_){
_start:
{
lean_object* v_res_2428_; 
v_res_2428_ = l_Lean_Meta_splitSparseCasesOn(v_mvarId_2422_, v_a_2423_, v_a_2424_, v_a_2425_, v_a_2426_);
lean_dec(v_a_2426_);
lean_dec_ref(v_a_2425_);
lean_dec(v_a_2424_);
lean_dec_ref(v_a_2423_);
return v_res_2428_;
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
