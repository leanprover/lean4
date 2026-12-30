// Lean compiler output
// Module: Lean.Meta.AppBuilder
// Imports: public import Lean.Meta.SynthInstance public import Lean.Meta.DecLevel import Lean.Meta.CtorRecognizer public import Lean.Meta.HasAssignableMVar import Lean.Structure import Init.Omega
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
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_expr_instantiate_rev_range(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVar(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_throwAppTypeMismatch___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_TransparencyMode_lt(uint8_t, uint8_t);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
lean_object* l_Lean_MessageData_arrayExpr_toMessageData(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentD(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_hasAssignableMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
struct lean_results_1 l_Lean_MVarId_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_synthInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_io_mono_nanos_now();
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasSyntheticSorry(lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
lean_object* lean_io_get_num_heartbeats();
struct lean_results_1 l_Lean_Meta_mkFreshLevelMVar(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_findConstVal_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
struct lean_results_1 l_Lean_Core_instantiateTypeLevelParams___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getDecLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_List_forIn_x27_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLambdaFVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_forallTelescope___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Lean_Meta_inferType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
lean_object* l_Lean_Meta_forallBoundedTelescope___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_getConstInfoCtor___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkCasesOnName(lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
uint8_t l_Lean_Level_isAlwaysZero(lean_object*);
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_getConstVal___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getLevel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_Meta_whnfD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_constructorApp_x27_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* l_Lean_Expr_getNumHeadForalls(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_bindingDomain_x21(lean_object*);
lean_object* l_Lean_inlineExpr(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isHEq(lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_mkSort(lean_object*);
lean_object* l_Lean_instExceptToTraceResultExpr___redArg___lam__0___boxed(lean_object*);
lean_object* l_Lean_Expr_bvar___override(lean_object*);
lean_object* l_Lean_Expr_beta(lean_object*, lean_object*);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_ReaderT_instMonadFunctor___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_trySynthInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
extern lean_object* l_Lean_Core_instMonadQuotationCoreM;
lean_object* l_StateRefT_x27_lift___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_instMonadFunctor___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_Lean_getProjFnForField_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_getStructureFields(lean_object*, lean_object*);
lean_object* l_Lean_isSubobjectField_x3f(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_isStructure(lean_object*, lean_object*);
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Core_instMonadTraceCoreM;
lean_object* l_Lean_instMonadTraceOfMonadLift___redArg(lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadLift___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadExceptOfEIO___redArg();
lean_object* l_Lean_instMonadAlwaysExceptStateRefT_x27___redArg(lean_object*);
lean_object* l_Lean_instMonadAlwaysExceptReaderT___redArg(lean_object*);
extern lean_object* l_Lean_KVMap_instValueBool;
extern lean_object* l_Lean_Meta_instAddMessageContextMetaM;
lean_object* l_Lean_addTrace___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Option_get___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkRawNatLit(lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "id"};
static const lean_object* l_Lean_Meta_mkId___closed__0 = (const lean_object*)&l_Lean_Meta_mkId___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkId___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkId___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 78, 141, 85, 50, 255, 216, 83)}};
static const lean_object* l_Lean_Meta_mkId___closed__1 = (const lean_object*)&l_Lean_Meta_mkId___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkId(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkId___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkExpectedTypeHintCore(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkExpectedPropHint(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkExpectedTypeHint(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkExpectedTypeHint___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_Meta_mkEq___closed__0 = (const lean_object*)&l_Lean_Meta_mkEq___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkEq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Lean_Meta_mkEq___closed__1 = (const lean_object*)&l_Lean_Meta_mkEq___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkHEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "HEq"};
static const lean_object* l_Lean_Meta_mkHEq___closed__0 = (const lean_object*)&l_Lean_Meta_mkHEq___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkHEq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkHEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 180, 169, 191, 74, 196, 152, 188)}};
static const lean_object* l_Lean_Meta_mkHEq___closed__1 = (const lean_object*)&l_Lean_Meta_mkHEq___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkHEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkHEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEqHEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqHEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkEqRefl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "refl"};
static const lean_object* l_Lean_Meta_mkEqRefl___closed__0 = (const lean_object*)&l_Lean_Meta_mkEqRefl___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkEqRefl___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l_Lean_Meta_mkEqRefl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkEqRefl___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_mkEqRefl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(72, 6, 107, 181, 0, 125, 21, 187)}};
static const lean_object* l_Lean_Meta_mkEqRefl___closed__1 = (const lean_object*)&l_Lean_Meta_mkEqRefl___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqRefl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_mkHEqRefl___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkHEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 180, 169, 191, 74, 196, 152, 188)}};
static const lean_ctor_object l_Lean_Meta_mkHEqRefl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkHEqRefl___closed__0_value_aux_0),((lean_object*)&l_Lean_Meta_mkEqRefl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(180, 202, 227, 45, 204, 223, 127, 41)}};
static const lean_object* l_Lean_Meta_mkHEqRefl___closed__0 = (const lean_object*)&l_Lean_Meta_mkHEqRefl___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkHEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkHEqRefl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkAbsurd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "absurd"};
static const lean_object* l_Lean_Meta_mkAbsurd___closed__0 = (const lean_object*)&l_Lean_Meta_mkAbsurd___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkAbsurd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkAbsurd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(93, 22, 196, 124, 199, 219, 238, 136)}};
static const lean_object* l_Lean_Meta_mkAbsurd___closed__1 = (const lean_object*)&l_Lean_Meta_mkAbsurd___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAbsurd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkAbsurd___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkFalseElim___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "False"};
static const lean_object* l_Lean_Meta_mkFalseElim___closed__0 = (const lean_object*)&l_Lean_Meta_mkFalseElim___closed__0_value;
static const lean_string_object l_Lean_Meta_mkFalseElim___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "elim"};
static const lean_object* l_Lean_Meta_mkFalseElim___closed__1 = (const lean_object*)&l_Lean_Meta_mkFalseElim___closed__1_value;
static const lean_ctor_object l_Lean_Meta_mkFalseElim___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkFalseElim___closed__0_value),LEAN_SCALAR_PTR_LITERAL(227, 122, 176, 177, 50, 175, 152, 12)}};
static const lean_ctor_object l_Lean_Meta_mkFalseElim___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkFalseElim___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_mkFalseElim___closed__1_value),LEAN_SCALAR_PTR_LITERAL(51, 114, 54, 50, 40, 156, 62, 47)}};
static const lean_object* l_Lean_Meta_mkFalseElim___closed__2 = (const lean_object*)&l_Lean_Meta_mkFalseElim___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkFalseElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkFalseElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_infer(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_infer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "\nhas type"};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg___closed__0 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "AppBuilder for `"};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg___closed__1;
static const lean_string_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "`, "};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkEqSymm___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "symm"};
static const lean_object* l_Lean_Meta_mkEqSymm___closed__0 = (const lean_object*)&l_Lean_Meta_mkEqSymm___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkEqSymm___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l_Lean_Meta_mkEqSymm___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkEqSymm___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_mkEqSymm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(220, 149, 144, 59, 77, 93, 25, 217)}};
static const lean_object* l_Lean_Meta_mkEqSymm___closed__1 = (const lean_object*)&l_Lean_Meta_mkEqSymm___closed__1_value;
static const lean_string_object l_Lean_Meta_mkEqSymm___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "equality proof expected"};
static const lean_object* l_Lean_Meta_mkEqSymm___closed__2 = (const lean_object*)&l_Lean_Meta_mkEqSymm___closed__2_value;
static const lean_ctor_object l_Lean_Meta_mkEqSymm___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_mkEqSymm___closed__2_value)}};
static const lean_object* l_Lean_Meta_mkEqSymm___closed__3 = (const lean_object*)&l_Lean_Meta_mkEqSymm___closed__3_value;
static const lean_ctor_object l_Lean_Meta_mkEqSymm___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_mkEqSymm___closed__3_value)}};
static const lean_object* l_Lean_Meta_mkEqSymm___closed__4 = (const lean_object*)&l_Lean_Meta_mkEqSymm___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEqSymm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqSymm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkEqTransCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trans"};
static const lean_object* l_Lean_Meta_mkEqTransCore___closed__0 = (const lean_object*)&l_Lean_Meta_mkEqTransCore___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkEqTransCore___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l_Lean_Meta_mkEqTransCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkEqTransCore___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_mkEqTransCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(157, 40, 198, 234, 16, 168, 79, 243)}};
static const lean_object* l_Lean_Meta_mkEqTransCore___closed__1 = (const lean_object*)&l_Lean_Meta_mkEqTransCore___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqTransCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_mkEqTransCoreProp___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkEqTransCoreProp___closed__0;
static lean_once_cell_t l_Lean_Meta_mkEqTransCoreProp___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkEqTransCoreProp___closed__1;
static lean_once_cell_t l_Lean_Meta_mkEqTransCoreProp___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkEqTransCoreProp___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqTransCoreProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEqTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqTrans___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEqTrans_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqTrans_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_mkHEqSymm___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkHEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 180, 169, 191, 74, 196, 152, 188)}};
static const lean_ctor_object l_Lean_Meta_mkHEqSymm___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkHEqSymm___closed__0_value_aux_0),((lean_object*)&l_Lean_Meta_mkEqSymm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(32, 163, 143, 122, 204, 41, 227, 16)}};
static const lean_object* l_Lean_Meta_mkHEqSymm___closed__0 = (const lean_object*)&l_Lean_Meta_mkHEqSymm___closed__0_value;
static const lean_string_object l_Lean_Meta_mkHEqSymm___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "heterogeneous equality proof expected"};
static const lean_object* l_Lean_Meta_mkHEqSymm___closed__1 = (const lean_object*)&l_Lean_Meta_mkHEqSymm___closed__1_value;
static const lean_ctor_object l_Lean_Meta_mkHEqSymm___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_mkHEqSymm___closed__1_value)}};
static const lean_object* l_Lean_Meta_mkHEqSymm___closed__2 = (const lean_object*)&l_Lean_Meta_mkHEqSymm___closed__2_value;
static const lean_ctor_object l_Lean_Meta_mkHEqSymm___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_mkHEqSymm___closed__2_value)}};
static const lean_object* l_Lean_Meta_mkHEqSymm___closed__3 = (const lean_object*)&l_Lean_Meta_mkHEqSymm___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkHEqSymm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkHEqSymm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_mkHEqTrans___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkHEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 180, 169, 191, 74, 196, 152, 188)}};
static const lean_ctor_object l_Lean_Meta_mkHEqTrans___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkHEqTrans___closed__0_value_aux_0),((lean_object*)&l_Lean_Meta_mkEqTransCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(137, 23, 102, 245, 235, 101, 160, 50)}};
static const lean_object* l_Lean_Meta_mkHEqTrans___closed__0 = (const lean_object*)&l_Lean_Meta_mkHEqTrans___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkHEqTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkHEqTrans___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkEqOfHEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "eq_of_heq"};
static const lean_object* l_Lean_Meta_mkEqOfHEq___closed__0 = (const lean_object*)&l_Lean_Meta_mkEqOfHEq___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkEqOfHEq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkEqOfHEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(38, 61, 104, 192, 47, 1, 246, 178)}};
static const lean_object* l_Lean_Meta_mkEqOfHEq___closed__1 = (const lean_object*)&l_Lean_Meta_mkEqOfHEq___closed__1_value;
static lean_once_cell_t l_Lean_Meta_mkEqOfHEq___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkEqOfHEq___closed__2;
static const lean_string_object l_Lean_Meta_mkEqOfHEq___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = "heterogeneous equality types are not definitionally equal"};
static const lean_object* l_Lean_Meta_mkEqOfHEq___closed__3 = (const lean_object*)&l_Lean_Meta_mkEqOfHEq___closed__3_value;
static lean_once_cell_t l_Lean_Meta_mkEqOfHEq___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkEqOfHEq___closed__4;
static const lean_string_object l_Lean_Meta_mkEqOfHEq___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "\nis not definitionally equal to"};
static const lean_object* l_Lean_Meta_mkEqOfHEq___closed__5 = (const lean_object*)&l_Lean_Meta_mkEqOfHEq___closed__5_value;
static lean_once_cell_t l_Lean_Meta_mkEqOfHEq___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkEqOfHEq___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEqOfHEq(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqOfHEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkHEqOfEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "heq_of_eq"};
static const lean_object* l_Lean_Meta_mkHEqOfEq___closed__0 = (const lean_object*)&l_Lean_Meta_mkHEqOfEq___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkHEqOfEq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkHEqOfEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 243, 206, 193, 60, 85, 181, 135)}};
static const lean_object* l_Lean_Meta_mkHEqOfEq___closed__1 = (const lean_object*)&l_Lean_Meta_mkHEqOfEq___closed__1_value;
static lean_once_cell_t l_Lean_Meta_mkHEqOfEq___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkHEqOfEq___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkHEqOfEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkHEqOfEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isRefl_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isRefl_x3f___boxed(lean_object*);
static const lean_closure_object l_panic___at___00Lean_Meta_congrArg_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_congrArg_x3f_spec__0___closed__0 = (const lean_object*)&l_panic___at___00Lean_Meta_congrArg_x3f_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_congrArg_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_congrArg_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_congrArg_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Meta.AppBuilder"};
static const lean_object* l_Lean_Meta_congrArg_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_congrArg_x3f___closed__0_value;
static const lean_string_object l_Lean_Meta_congrArg_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.Meta.congrArg\?"};
static const lean_object* l_Lean_Meta_congrArg_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_congrArg_x3f___closed__1_value;
static const lean_string_object l_Lean_Meta_congrArg_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_Meta_congrArg_x3f___closed__2 = (const lean_object*)&l_Lean_Meta_congrArg_x3f___closed__2_value;
static lean_once_cell_t l_Lean_Meta_congrArg_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_congrArg_x3f___closed__3;
static const lean_string_object l_Lean_Meta_congrArg_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l_Lean_Meta_congrArg_x3f___closed__4 = (const lean_object*)&l_Lean_Meta_congrArg_x3f___closed__4_value;
static const lean_ctor_object l_Lean_Meta_congrArg_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_congrArg_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l_Lean_Meta_congrArg_x3f___closed__5 = (const lean_object*)&l_Lean_Meta_congrArg_x3f___closed__5_value;
static lean_once_cell_t l_Lean_Meta_congrArg_x3f___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_congrArg_x3f___closed__6;
static lean_once_cell_t l_Lean_Meta_congrArg_x3f___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_congrArg_x3f___closed__7;
static const lean_string_object l_Lean_Meta_congrArg_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "f"};
static const lean_object* l_Lean_Meta_congrArg_x3f___closed__8 = (const lean_object*)&l_Lean_Meta_congrArg_x3f___closed__8_value;
static const lean_ctor_object l_Lean_Meta_congrArg_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_congrArg_x3f___closed__8_value),LEAN_SCALAR_PTR_LITERAL(29, 68, 183, 24, 128, 148, 178, 23)}};
static const lean_object* l_Lean_Meta_congrArg_x3f___closed__9 = (const lean_object*)&l_Lean_Meta_congrArg_x3f___closed__9_value;
static const lean_string_object l_Lean_Meta_congrArg_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "congrFun"};
static const lean_object* l_Lean_Meta_congrArg_x3f___closed__10 = (const lean_object*)&l_Lean_Meta_congrArg_x3f___closed__10_value;
static const lean_ctor_object l_Lean_Meta_congrArg_x3f___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_congrArg_x3f___closed__10_value),LEAN_SCALAR_PTR_LITERAL(63, 110, 174, 29, 249, 91, 125, 152)}};
static const lean_object* l_Lean_Meta_congrArg_x3f___closed__11 = (const lean_object*)&l_Lean_Meta_congrArg_x3f___closed__11_value;
static const lean_array_object l_Lean_Meta_congrArg_x3f___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_congrArg_x3f___closed__12 = (const lean_object*)&l_Lean_Meta_congrArg_x3f___closed__12_value;
static const lean_string_object l_Lean_Meta_congrArg_x3f___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "congrArg"};
static const lean_object* l_Lean_Meta_congrArg_x3f___closed__13 = (const lean_object*)&l_Lean_Meta_congrArg_x3f___closed__13_value;
static const lean_ctor_object l_Lean_Meta_congrArg_x3f___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_congrArg_x3f___closed__13_value),LEAN_SCALAR_PTR_LITERAL(188, 17, 22, 243, 206, 91, 171, 36)}};
static const lean_object* l_Lean_Meta_congrArg_x3f___closed__14 = (const lean_object*)&l_Lean_Meta_congrArg_x3f___closed__14_value;
static lean_once_cell_t l_Lean_Meta_congrArg_x3f___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_congrArg_x3f___closed__15;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_congrArg_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_congrArg_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkCongrArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "non-dependent function expected"};
static const lean_object* l_Lean_Meta_mkCongrArg___closed__0 = (const lean_object*)&l_Lean_Meta_mkCongrArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkCongrArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_mkCongrArg___closed__0_value)}};
static const lean_object* l_Lean_Meta_mkCongrArg___closed__1 = (const lean_object*)&l_Lean_Meta_mkCongrArg___closed__1_value;
static const lean_ctor_object l_Lean_Meta_mkCongrArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_mkCongrArg___closed__1_value)}};
static const lean_object* l_Lean_Meta_mkCongrArg___closed__2 = (const lean_object*)&l_Lean_Meta_mkCongrArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkCongrArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCongrArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_mkCongrFun___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCongrFun___closed__0;
static const lean_string_object l_Lean_Meta_mkCongrFun___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "equality proof between functions expected"};
static const lean_object* l_Lean_Meta_mkCongrFun___closed__1 = (const lean_object*)&l_Lean_Meta_mkCongrFun___closed__1_value;
static const lean_ctor_object l_Lean_Meta_mkCongrFun___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_mkCongrFun___closed__1_value)}};
static const lean_object* l_Lean_Meta_mkCongrFun___closed__2 = (const lean_object*)&l_Lean_Meta_mkCongrFun___closed__2_value;
static const lean_ctor_object l_Lean_Meta_mkCongrFun___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_mkCongrFun___closed__2_value)}};
static const lean_object* l_Lean_Meta_mkCongrFun___closed__3 = (const lean_object*)&l_Lean_Meta_mkCongrFun___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkCongrFun(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCongrFun___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkCongr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "congr"};
static const lean_object* l_Lean_Meta_mkCongr___closed__0 = (const lean_object*)&l_Lean_Meta_mkCongr___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkCongr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkCongr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 82, 209, 127, 228, 246, 91, 162)}};
static const lean_object* l_Lean_Meta_mkCongr___closed__1 = (const lean_object*)&l_Lean_Meta_mkCongr___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkCongr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCongr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2_spec__5___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "result contains metavariables"};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal___closed__0 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal___closed__1 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal___closed__1_value)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal___closed__2 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2_spec__5(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "mkAppM"};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__0 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__0_value),LEAN_SCALAR_PTR_LITERAL(220, 168, 61, 153, 3, 196, 143, 146)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__1 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__1_value;
static const lean_string_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "too many explicit arguments provided to"};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__2 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__3;
static const lean_string_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "\narguments"};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__4 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__5;
static const lean_string_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "#["};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__6 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__6_value)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__7 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__7_value)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__8 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__8_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__4;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__21;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__22 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__22_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__23;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__24 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__24_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__25;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__26 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__26_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__27;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "f: "};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__1;
static const lean_string_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = ", xs: "};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__1;
static const lean_closure_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__2_value;
static const lean_closure_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__3_value;
static const lean_closure_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__4_value;
static const lean_closure_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__5 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__5_value;
static const lean_closure_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadLift___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__6 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__6_value;
static const lean_closure_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_lift___boxed, .m_arity = 6, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__7 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__7_value;
static lean_once_cell_t l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__8;
static lean_once_cell_t l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__9;
static const lean_closure_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadFunctor___redArg___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__10 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__10_value;
static const lean_closure_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_instMonadFunctor___aux__1___boxed, .m_arity = 7, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__11 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__11_value;
static lean_once_cell_t l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__12;
static lean_once_cell_t l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__13;
static lean_once_cell_t l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__14;
static lean_once_cell_t l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__15;
static lean_once_cell_t l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__16;
static lean_once_cell_t l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__17;
static lean_once_cell_t l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__18;
static const lean_string_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__19 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__19_value;
static const lean_string_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "appBuilder"};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__20 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__20_value;
static const lean_string_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "error"};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__21 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__21_value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__22_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__19_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__22_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__22_value_aux_0),((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__20_value),LEAN_SCALAR_PTR_LITERAL(68, 214, 164, 127, 225, 162, 166, 248)}};
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__22_value_aux_1),((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__21_value),LEAN_SCALAR_PTR_LITERAL(54, 138, 27, 160, 212, 155, 243, 43)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__22 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__22_value;
static const lean_string_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__23 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__23_value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__23_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__24 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__24_value;
static lean_once_cell_t l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25;
static const lean_closure_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instExceptToTraceResultExpr___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__26 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__26_value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__27_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__19_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__27_value_aux_0),((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__20_value),LEAN_SCALAR_PTR_LITERAL(68, 214, 164, 127, 225, 162, 166, 248)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__27 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__27_value;
static const lean_string_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__28 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__28_value;
static lean_once_cell_t l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__29;
static const lean_string_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "result"};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__30 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__30_value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__31_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__19_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__31_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__31_value_aux_0),((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__20_value),LEAN_SCALAR_PTR_LITERAL(68, 214, 164, 127, 225, 162, 166, 248)}};
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__31_value_aux_1),((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__30_value),LEAN_SCALAR_PTR_LITERAL(183, 173, 214, 125, 197, 91, 46, 196)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__31 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__31_value;
static lean_once_cell_t l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkAppM_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkAppM_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkAppM_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkAppM_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAppM___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkAppM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__3___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__3___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__9___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__8(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__8___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__6_spec__7(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__6_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__7___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__1(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkAppM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_x27_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_x27_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_x27_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_x27_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAppM_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkAppM_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "mkAppOptM"};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__0 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__0_value),LEAN_SCALAR_PTR_LITERAL(172, 166, 217, 169, 142, 163, 216, 85)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__1 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__1_value;
static const lean_string_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "too many arguments provided to"};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__2 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__2_value)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__3 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__3_value)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__4 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__5 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__5_value;
static const lean_string_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "arguments"};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__6 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__6_value)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__7 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__7_value)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__8 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__8_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAppOptM___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkAppOptM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_mapTR_loop___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "<not-available>"};
static const lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_spec__0_spec__0___closed__0 = (const lean_object*)&l_List_mapTR_loop___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_spec__0_spec__0___closed__0_value;
static const lean_ctor_object l_List_mapTR_loop___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_mapTR_loop___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_spec__0_spec__0___closed__0_value)}};
static const lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_spec__0_spec__0___closed__1 = (const lean_object*)&l_List_mapTR_loop___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_spec__0_spec__0___closed__1_value;
static const lean_ctor_object l_List_mapTR_loop___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_spec__0_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_mapTR_loop___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_spec__0_spec__0___closed__1_value)}};
static const lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_spec__0_spec__0___closed__2 = (const lean_object*)&l_List_mapTR_loop___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_spec__0_spec__0___closed__2_value;
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAppOptM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkAppOptM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_x27_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_x27_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_x27_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_x27_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAppOptM_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkAppOptM_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkEqNDRec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ndrec"};
static const lean_object* l_Lean_Meta_mkEqNDRec___closed__0 = (const lean_object*)&l_Lean_Meta_mkEqNDRec___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkEqNDRec___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l_Lean_Meta_mkEqNDRec___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkEqNDRec___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_mkEqNDRec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(115, 164, 251, 202, 217, 58, 77, 179)}};
static const lean_object* l_Lean_Meta_mkEqNDRec___closed__1 = (const lean_object*)&l_Lean_Meta_mkEqNDRec___closed__1_value;
static const lean_string_object l_Lean_Meta_mkEqNDRec___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "invalid motive"};
static const lean_object* l_Lean_Meta_mkEqNDRec___closed__2 = (const lean_object*)&l_Lean_Meta_mkEqNDRec___closed__2_value;
static const lean_ctor_object l_Lean_Meta_mkEqNDRec___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_mkEqNDRec___closed__2_value)}};
static const lean_object* l_Lean_Meta_mkEqNDRec___closed__3 = (const lean_object*)&l_Lean_Meta_mkEqNDRec___closed__3_value;
static const lean_ctor_object l_Lean_Meta_mkEqNDRec___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_mkEqNDRec___closed__3_value)}};
static const lean_object* l_Lean_Meta_mkEqNDRec___closed__4 = (const lean_object*)&l_Lean_Meta_mkEqNDRec___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEqNDRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqNDRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkEqRec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "rec"};
static const lean_object* l_Lean_Meta_mkEqRec___closed__0 = (const lean_object*)&l_Lean_Meta_mkEqRec___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkEqRec___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l_Lean_Meta_mkEqRec___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkEqRec___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_mkEqRec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(86, 17, 7, 2, 233, 148, 36, 75)}};
static const lean_object* l_Lean_Meta_mkEqRec___closed__1 = (const lean_object*)&l_Lean_Meta_mkEqRec___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEqRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkEqMPCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mp"};
static const lean_object* l_Lean_Meta_mkEqMPCore___closed__0 = (const lean_object*)&l_Lean_Meta_mkEqMPCore___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkEqMPCore___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l_Lean_Meta_mkEqMPCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkEqMPCore___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_mkEqMPCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(183, 66, 254, 161, 210, 133, 94, 78)}};
static const lean_object* l_Lean_Meta_mkEqMPCore___closed__1 = (const lean_object*)&l_Lean_Meta_mkEqMPCore___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEqMPCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqMPCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEqMP(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqMP___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkEqMPR___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "mpr"};
static const lean_object* l_Lean_Meta_mkEqMPR___closed__0 = (const lean_object*)&l_Lean_Meta_mkEqMPR___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkEqMPR___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l_Lean_Meta_mkEqMPR___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkEqMPR___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_mkEqMPR___closed__0_value),LEAN_SCALAR_PTR_LITERAL(146, 109, 21, 40, 70, 113, 251, 6)}};
static const lean_object* l_Lean_Meta_mkEqMPR___closed__1 = (const lean_object*)&l_Lean_Meta_mkEqMPR___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEqMPR(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqMPR___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_mkNoConfusion_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_mkNoConfusion_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_hasConst___at___00Lean_Meta_mkNoConfusion_spec__2___redArg(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_Meta_mkNoConfusion_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_hasConst___at___00Lean_Meta_mkNoConfusion_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_Meta_mkNoConfusion_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkNoConfusion___lam__0(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkNoConfusion___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "mkNoConfusion: unexpected equality `"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1___redArg___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1___redArg___closed__1;
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "` as next argument to"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1___redArg___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3_spec__3___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkNoConfusion___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "noConfusion"};
static const lean_object* l_Lean_Meta_mkNoConfusion___closed__0 = (const lean_object*)&l_Lean_Meta_mkNoConfusion___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkNoConfusion___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkNoConfusion___closed__0_value),LEAN_SCALAR_PTR_LITERAL(149, 156, 154, 136, 239, 72, 108, 239)}};
static const lean_object* l_Lean_Meta_mkNoConfusion___closed__1 = (const lean_object*)&l_Lean_Meta_mkNoConfusion___closed__1_value;
static const lean_string_object l_Lean_Meta_mkNoConfusion___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "equality expected"};
static const lean_object* l_Lean_Meta_mkNoConfusion___closed__2 = (const lean_object*)&l_Lean_Meta_mkNoConfusion___closed__2_value;
static const lean_ctor_object l_Lean_Meta_mkNoConfusion___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_mkNoConfusion___closed__2_value)}};
static const lean_object* l_Lean_Meta_mkNoConfusion___closed__3 = (const lean_object*)&l_Lean_Meta_mkNoConfusion___closed__3_value;
static const lean_ctor_object l_Lean_Meta_mkNoConfusion___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_mkNoConfusion___closed__3_value)}};
static const lean_object* l_Lean_Meta_mkNoConfusion___closed__4 = (const lean_object*)&l_Lean_Meta_mkNoConfusion___closed__4_value;
static const lean_string_object l_Lean_Meta_mkNoConfusion___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "mkNoConfusion: No manifest constructors in "};
static const lean_object* l_Lean_Meta_mkNoConfusion___closed__5 = (const lean_object*)&l_Lean_Meta_mkNoConfusion___closed__5_value;
static lean_once_cell_t l_Lean_Meta_mkNoConfusion___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkNoConfusion___closed__6;
static const lean_string_object l_Lean_Meta_mkNoConfusion___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " = "};
static const lean_object* l_Lean_Meta_mkNoConfusion___closed__7 = (const lean_object*)&l_Lean_Meta_mkNoConfusion___closed__7_value;
static lean_once_cell_t l_Lean_Meta_mkNoConfusion___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkNoConfusion___closed__8;
static const lean_string_object l_Lean_Meta_mkNoConfusion___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "inductive type expected"};
static const lean_object* l_Lean_Meta_mkNoConfusion___closed__9 = (const lean_object*)&l_Lean_Meta_mkNoConfusion___closed__9_value;
static const lean_ctor_object l_Lean_Meta_mkNoConfusion___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_mkNoConfusion___closed__9_value)}};
static const lean_object* l_Lean_Meta_mkNoConfusion___closed__10 = (const lean_object*)&l_Lean_Meta_mkNoConfusion___closed__10_value;
static const lean_ctor_object l_Lean_Meta_mkNoConfusion___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_mkNoConfusion___closed__10_value)}};
static const lean_object* l_Lean_Meta_mkNoConfusion___closed__11 = (const lean_object*)&l_Lean_Meta_mkNoConfusion___closed__11_value;
static const lean_string_object l_Lean_Meta_mkNoConfusion___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "ctorIdx"};
static const lean_object* l_Lean_Meta_mkNoConfusion___closed__12 = (const lean_object*)&l_Lean_Meta_mkNoConfusion___closed__12_value;
static const lean_string_object l_Lean_Meta_mkNoConfusion___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "noConfusion_of_Nat"};
static const lean_object* l_Lean_Meta_mkNoConfusion___closed__13 = (const lean_object*)&l_Lean_Meta_mkNoConfusion___closed__13_value;
static const lean_ctor_object l_Lean_Meta_mkNoConfusion___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkNoConfusion___closed__13_value),LEAN_SCALAR_PTR_LITERAL(151, 214, 13, 141, 28, 69, 207, 64)}};
static const lean_object* l_Lean_Meta_mkNoConfusion___closed__14 = (const lean_object*)&l_Lean_Meta_mkNoConfusion___closed__14_value;
static const lean_string_object l_Lean_Meta_mkNoConfusion___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "mkNoConfusion: Missing "};
static const lean_object* l_Lean_Meta_mkNoConfusion___closed__15 = (const lean_object*)&l_Lean_Meta_mkNoConfusion___closed__15_value;
static lean_once_cell_t l_Lean_Meta_mkNoConfusion___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkNoConfusion___closed__16;
static const lean_string_object l_Lean_Meta_mkNoConfusion___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " or "};
static const lean_object* l_Lean_Meta_mkNoConfusion___closed__17 = (const lean_object*)&l_Lean_Meta_mkNoConfusion___closed__17_value;
static lean_once_cell_t l_Lean_Meta_mkNoConfusion___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkNoConfusion___closed__18;
static lean_once_cell_t l_Lean_Meta_mkNoConfusion___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkNoConfusion___closed__19;
static const lean_string_object l_Lean_Meta_mkNoConfusion___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.Meta.mkNoConfusion"};
static const lean_object* l_Lean_Meta_mkNoConfusion___closed__20 = (const lean_object*)&l_Lean_Meta_mkNoConfusion___closed__20_value;
static const lean_string_object l_Lean_Meta_mkNoConfusion___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 84, .m_capacity = 84, .m_length = 81, .m_data = "assertion violation: arity ≥ xs.size + fields1.size + fields2.size + 3\n          "};
static const lean_object* l_Lean_Meta_mkNoConfusion___closed__21 = (const lean_object*)&l_Lean_Meta_mkNoConfusion___closed__21_value;
static lean_once_cell_t l_Lean_Meta_mkNoConfusion___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkNoConfusion___closed__22;
static const lean_string_object l_Lean_Meta_mkNoConfusion___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "P"};
static const lean_object* l_Lean_Meta_mkNoConfusion___closed__23 = (const lean_object*)&l_Lean_Meta_mkNoConfusion___closed__23_value;
static const lean_ctor_object l_Lean_Meta_mkNoConfusion___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkNoConfusion___closed__23_value),LEAN_SCALAR_PTR_LITERAL(160, 230, 119, 31, 245, 11, 149, 236)}};
static const lean_object* l_Lean_Meta_mkNoConfusion___closed__24 = (const lean_object*)&l_Lean_Meta_mkNoConfusion___closed__24_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkNoConfusion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkNoConfusion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3_spec__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkCasesOnAppAux___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "casesOn"};
static const lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_mkCasesOnAppAux___redArg___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkCasesOnAppAux___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkCasesOnAppAux___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(158, 59, 113, 119, 190, 229, 72, 122)}};
static const lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__1___closed__1 = (const lean_object*)&l_Lean_Meta_mkCasesOnAppAux___redArg___lam__1___closed__1_value;
static lean_once_cell_t l_Lean_Meta_mkCasesOnAppAux___redArg___lam__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__1___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__3(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__4(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__5(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkCasesOnAppAux___redArg___lam__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Lean.Meta.mkCasesOnAppAux"};
static const lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__7___closed__0 = (const lean_object*)&l_Lean_Meta_mkCasesOnAppAux___redArg___lam__7___closed__0_value;
static lean_once_cell_t l_Lean_Meta_mkCasesOnAppAux___redArg___lam__7___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__7___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__7(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_mkCasesOnAppAux___redArg___lam__10___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__10___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__12(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Error in `"};
static const lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__0 = (const lean_object*)&l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__0_value;
static lean_once_cell_t l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__1;
static const lean_string_object l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__2 = (const lean_object*)&l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__2_value;
static const lean_string_object l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "mkCasesOnAppAux"};
static const lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__3 = (const lean_object*)&l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__3_value;
static const lean_ctor_object l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__19_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 153, 169, 251, 127, 84, 77, 255)}};
static const lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__4 = (const lean_object*)&l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__4_value;
static const lean_string_object l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "`: The inductive `"};
static const lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__5 = (const lean_object*)&l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__5_value;
static lean_once_cell_t l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__6;
static const lean_string_object l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "` does not have large elimination"};
static const lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__7 = (const lean_object*)&l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__7_value;
static lean_once_cell_t l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__8;
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__14___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__15___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__17(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCases___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCases___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCases___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCases___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCases___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCases___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCases___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCases(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkDepCases___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkDepCases___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkDepCases___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkDepCases(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkPure___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Pure"};
static const lean_object* l_Lean_Meta_mkPure___closed__0 = (const lean_object*)&l_Lean_Meta_mkPure___closed__0_value;
static const lean_string_object l_Lean_Meta_mkPure___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "pure"};
static const lean_object* l_Lean_Meta_mkPure___closed__1 = (const lean_object*)&l_Lean_Meta_mkPure___closed__1_value;
static const lean_ctor_object l_Lean_Meta_mkPure___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkPure___closed__0_value),LEAN_SCALAR_PTR_LITERAL(121, 135, 27, 238, 232, 181, 75, 85)}};
static const lean_ctor_object l_Lean_Meta_mkPure___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkPure___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_mkPure___closed__1_value),LEAN_SCALAR_PTR_LITERAL(204, 106, 105, 165, 210, 13, 14, 1)}};
static const lean_object* l_Lean_Meta_mkPure___closed__2 = (const lean_object*)&l_Lean_Meta_mkPure___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkPure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkPure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjection_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjection_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjection_spec__0___closed__0_value;
static const lean_string_object l_Lean_Meta_mkProjection___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "mkProjection"};
static const lean_object* l_Lean_Meta_mkProjection___closed__0 = (const lean_object*)&l_Lean_Meta_mkProjection___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkProjection___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkProjection___closed__0_value),LEAN_SCALAR_PTR_LITERAL(165, 195, 245, 38, 210, 93, 144, 108)}};
static const lean_object* l_Lean_Meta_mkProjection___closed__1 = (const lean_object*)&l_Lean_Meta_mkProjection___closed__1_value;
static const lean_string_object l_Lean_Meta_mkProjection___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "invalid field name '"};
static const lean_object* l_Lean_Meta_mkProjection___closed__2 = (const lean_object*)&l_Lean_Meta_mkProjection___closed__2_value;
static const lean_ctor_object l_Lean_Meta_mkProjection___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_mkProjection___closed__2_value)}};
static const lean_object* l_Lean_Meta_mkProjection___closed__3 = (const lean_object*)&l_Lean_Meta_mkProjection___closed__3_value;
static const lean_ctor_object l_Lean_Meta_mkProjection___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_mkProjection___closed__3_value)}};
static const lean_object* l_Lean_Meta_mkProjection___closed__4 = (const lean_object*)&l_Lean_Meta_mkProjection___closed__4_value;
static const lean_string_object l_Lean_Meta_mkProjection___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "' for"};
static const lean_object* l_Lean_Meta_mkProjection___closed__5 = (const lean_object*)&l_Lean_Meta_mkProjection___closed__5_value;
static const lean_ctor_object l_Lean_Meta_mkProjection___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_mkProjection___closed__5_value)}};
static const lean_object* l_Lean_Meta_mkProjection___closed__6 = (const lean_object*)&l_Lean_Meta_mkProjection___closed__6_value;
static const lean_ctor_object l_Lean_Meta_mkProjection___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_mkProjection___closed__6_value)}};
static const lean_object* l_Lean_Meta_mkProjection___closed__7 = (const lean_object*)&l_Lean_Meta_mkProjection___closed__7_value;
static const lean_string_object l_Lean_Meta_mkProjection___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "structure expected"};
static const lean_object* l_Lean_Meta_mkProjection___closed__8 = (const lean_object*)&l_Lean_Meta_mkProjection___closed__8_value;
static const lean_ctor_object l_Lean_Meta_mkProjection___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_mkProjection___closed__8_value)}};
static const lean_object* l_Lean_Meta_mkProjection___closed__9 = (const lean_object*)&l_Lean_Meta_mkProjection___closed__9_value;
static const lean_ctor_object l_Lean_Meta_mkProjection___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_mkProjection___closed__9_value)}};
static const lean_object* l_Lean_Meta_mkProjection___closed__10 = (const lean_object*)&l_Lean_Meta_mkProjection___closed__10_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkProjection(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjection_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjection_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkProjection___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkListLitAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkListLitAux___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkListLit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "List"};
static const lean_object* l_Lean_Meta_mkListLit___closed__0 = (const lean_object*)&l_Lean_Meta_mkListLit___closed__0_value;
static const lean_string_object l_Lean_Meta_mkListLit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "nil"};
static const lean_object* l_Lean_Meta_mkListLit___closed__1 = (const lean_object*)&l_Lean_Meta_mkListLit___closed__1_value;
static const lean_ctor_object l_Lean_Meta_mkListLit___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkListLit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_Lean_Meta_mkListLit___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkListLit___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_mkListLit___closed__1_value),LEAN_SCALAR_PTR_LITERAL(90, 150, 134, 113, 145, 38, 173, 251)}};
static const lean_object* l_Lean_Meta_mkListLit___closed__2 = (const lean_object*)&l_Lean_Meta_mkListLit___closed__2_value;
static const lean_string_object l_Lean_Meta_mkListLit___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cons"};
static const lean_object* l_Lean_Meta_mkListLit___closed__3 = (const lean_object*)&l_Lean_Meta_mkListLit___closed__3_value;
static const lean_ctor_object l_Lean_Meta_mkListLit___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkListLit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_Lean_Meta_mkListLit___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkListLit___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_mkListLit___closed__3_value),LEAN_SCALAR_PTR_LITERAL(98, 170, 59, 223, 79, 132, 139, 119)}};
static const lean_object* l_Lean_Meta_mkListLit___closed__4 = (const lean_object*)&l_Lean_Meta_mkListLit___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkListLit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkListLit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkArrayLit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "toArray"};
static const lean_object* l_Lean_Meta_mkArrayLit___closed__0 = (const lean_object*)&l_Lean_Meta_mkArrayLit___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkArrayLit___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkListLit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_Lean_Meta_mkArrayLit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkArrayLit___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_mkArrayLit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(225, 54, 189, 64, 249, 49, 198, 116)}};
static const lean_object* l_Lean_Meta_mkArrayLit___closed__1 = (const lean_object*)&l_Lean_Meta_mkArrayLit___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkArrayLit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkArrayLit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkNone___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Option"};
static const lean_object* l_Lean_Meta_mkNone___closed__0 = (const lean_object*)&l_Lean_Meta_mkNone___closed__0_value;
static const lean_string_object l_Lean_Meta_mkNone___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "none"};
static const lean_object* l_Lean_Meta_mkNone___closed__1 = (const lean_object*)&l_Lean_Meta_mkNone___closed__1_value;
static const lean_ctor_object l_Lean_Meta_mkNone___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkNone___closed__0_value),LEAN_SCALAR_PTR_LITERAL(95, 234, 177, 188, 3, 226, 91, 252)}};
static const lean_ctor_object l_Lean_Meta_mkNone___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkNone___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_mkNone___closed__1_value),LEAN_SCALAR_PTR_LITERAL(149, 114, 34, 228, 75, 195, 143, 131)}};
static const lean_object* l_Lean_Meta_mkNone___closed__2 = (const lean_object*)&l_Lean_Meta_mkNone___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkNone(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkNone___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkSome___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "some"};
static const lean_object* l_Lean_Meta_mkSome___closed__0 = (const lean_object*)&l_Lean_Meta_mkSome___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkSome___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkNone___closed__0_value),LEAN_SCALAR_PTR_LITERAL(95, 234, 177, 188, 3, 226, 91, 252)}};
static const lean_ctor_object l_Lean_Meta_mkSome___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkSome___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_mkSome___closed__0_value),LEAN_SCALAR_PTR_LITERAL(89, 148, 40, 55, 221, 242, 231, 67)}};
static const lean_object* l_Lean_Meta_mkSome___closed__1 = (const lean_object*)&l_Lean_Meta_mkSome___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkSome(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkSome___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkDecide___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Decidable"};
static const lean_object* l_Lean_Meta_mkDecide___closed__0 = (const lean_object*)&l_Lean_Meta_mkDecide___closed__0_value;
static const lean_string_object l_Lean_Meta_mkDecide___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "decide"};
static const lean_object* l_Lean_Meta_mkDecide___closed__1 = (const lean_object*)&l_Lean_Meta_mkDecide___closed__1_value;
static const lean_ctor_object l_Lean_Meta_mkDecide___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkDecide___closed__0_value),LEAN_SCALAR_PTR_LITERAL(87, 187, 205, 215, 218, 218, 68, 60)}};
static const lean_ctor_object l_Lean_Meta_mkDecide___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkDecide___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_mkDecide___closed__1_value),LEAN_SCALAR_PTR_LITERAL(16, 96, 65, 173, 152, 155, 4, 222)}};
static const lean_object* l_Lean_Meta_mkDecide___closed__2 = (const lean_object*)&l_Lean_Meta_mkDecide___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkDecide(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkDecide___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkDecideProof___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l_Lean_Meta_mkDecideProof___closed__0 = (const lean_object*)&l_Lean_Meta_mkDecideProof___closed__0_value;
static const lean_string_object l_Lean_Meta_mkDecideProof___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lean_Meta_mkDecideProof___closed__1 = (const lean_object*)&l_Lean_Meta_mkDecideProof___closed__1_value;
static const lean_ctor_object l_Lean_Meta_mkDecideProof___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkDecideProof___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Meta_mkDecideProof___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkDecideProof___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_mkDecideProof___closed__1_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l_Lean_Meta_mkDecideProof___closed__2 = (const lean_object*)&l_Lean_Meta_mkDecideProof___closed__2_value;
static lean_once_cell_t l_Lean_Meta_mkDecideProof___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkDecideProof___closed__3;
static const lean_string_object l_Lean_Meta_mkDecideProof___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "of_decide_eq_true"};
static const lean_object* l_Lean_Meta_mkDecideProof___closed__4 = (const lean_object*)&l_Lean_Meta_mkDecideProof___closed__4_value;
static const lean_ctor_object l_Lean_Meta_mkDecideProof___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkDecideProof___closed__4_value),LEAN_SCALAR_PTR_LITERAL(199, 143, 142, 104, 169, 34, 63, 25)}};
static const lean_object* l_Lean_Meta_mkDecideProof___closed__5 = (const lean_object*)&l_Lean_Meta_mkDecideProof___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkDecideProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkDecideProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkLt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "LT"};
static const lean_object* l_Lean_Meta_mkLt___closed__0 = (const lean_object*)&l_Lean_Meta_mkLt___closed__0_value;
static const lean_string_object l_Lean_Meta_mkLt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "lt"};
static const lean_object* l_Lean_Meta_mkLt___closed__1 = (const lean_object*)&l_Lean_Meta_mkLt___closed__1_value;
static const lean_ctor_object l_Lean_Meta_mkLt___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkLt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(71, 235, 154, 184, 62, 135, 30, 248)}};
static const lean_ctor_object l_Lean_Meta_mkLt___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkLt___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_mkLt___closed__1_value),LEAN_SCALAR_PTR_LITERAL(54, 235, 251, 9, 4, 74, 57, 164)}};
static const lean_object* l_Lean_Meta_mkLt___closed__2 = (const lean_object*)&l_Lean_Meta_mkLt___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkLt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkLt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkLe___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "LE"};
static const lean_object* l_Lean_Meta_mkLe___closed__0 = (const lean_object*)&l_Lean_Meta_mkLe___closed__0_value;
static const lean_string_object l_Lean_Meta_mkLe___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "le"};
static const lean_object* l_Lean_Meta_mkLe___closed__1 = (const lean_object*)&l_Lean_Meta_mkLe___closed__1_value;
static const lean_ctor_object l_Lean_Meta_mkLe___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkLe___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 149, 183, 186, 191, 145, 216, 115)}};
static const lean_ctor_object l_Lean_Meta_mkLe___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkLe___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_mkLe___closed__1_value),LEAN_SCALAR_PTR_LITERAL(109, 14, 90, 172, 72, 170, 136, 101)}};
static const lean_object* l_Lean_Meta_mkLe___closed__2 = (const lean_object*)&l_Lean_Meta_mkLe___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkLe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkLe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkDefault___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Inhabited"};
static const lean_object* l_Lean_Meta_mkDefault___closed__0 = (const lean_object*)&l_Lean_Meta_mkDefault___closed__0_value;
static const lean_string_object l_Lean_Meta_mkDefault___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "default"};
static const lean_object* l_Lean_Meta_mkDefault___closed__1 = (const lean_object*)&l_Lean_Meta_mkDefault___closed__1_value;
static const lean_ctor_object l_Lean_Meta_mkDefault___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkDefault___closed__0_value),LEAN_SCALAR_PTR_LITERAL(164, 88, 86, 106, 191, 136, 33, 185)}};
static const lean_ctor_object l_Lean_Meta_mkDefault___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkDefault___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_mkDefault___closed__1_value),LEAN_SCALAR_PTR_LITERAL(174, 152, 115, 107, 166, 56, 116, 8)}};
static const lean_object* l_Lean_Meta_mkDefault___closed__2 = (const lean_object*)&l_Lean_Meta_mkDefault___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkDefault(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkDefault___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkOfNonempty___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Classical"};
static const lean_object* l_Lean_Meta_mkOfNonempty___closed__0 = (const lean_object*)&l_Lean_Meta_mkOfNonempty___closed__0_value;
static const lean_string_object l_Lean_Meta_mkOfNonempty___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "ofNonempty"};
static const lean_object* l_Lean_Meta_mkOfNonempty___closed__1 = (const lean_object*)&l_Lean_Meta_mkOfNonempty___closed__1_value;
static const lean_ctor_object l_Lean_Meta_mkOfNonempty___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkOfNonempty___closed__0_value),LEAN_SCALAR_PTR_LITERAL(40, 236, 220, 79, 38, 141, 161, 150)}};
static const lean_ctor_object l_Lean_Meta_mkOfNonempty___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkOfNonempty___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_mkOfNonempty___closed__1_value),LEAN_SCALAR_PTR_LITERAL(197, 41, 144, 91, 215, 43, 73, 12)}};
static const lean_object* l_Lean_Meta_mkOfNonempty___closed__2 = (const lean_object*)&l_Lean_Meta_mkOfNonempty___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkOfNonempty(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkOfNonempty___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkFunExt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "funext"};
static const lean_object* l_Lean_Meta_mkFunExt___closed__0 = (const lean_object*)&l_Lean_Meta_mkFunExt___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkFunExt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkFunExt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(226, 251, 226, 140, 5, 134, 146, 130)}};
static const lean_object* l_Lean_Meta_mkFunExt___closed__1 = (const lean_object*)&l_Lean_Meta_mkFunExt___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkFunExt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkFunExt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkPropExt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "propext"};
static const lean_object* l_Lean_Meta_mkPropExt___closed__0 = (const lean_object*)&l_Lean_Meta_mkPropExt___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkPropExt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkPropExt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(53, 150, 49, 30, 125, 3, 39, 172)}};
static const lean_object* l_Lean_Meta_mkPropExt___closed__1 = (const lean_object*)&l_Lean_Meta_mkPropExt___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkPropExt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkPropExt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkLetCongr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "let_congr"};
static const lean_object* l_Lean_Meta_mkLetCongr___closed__0 = (const lean_object*)&l_Lean_Meta_mkLetCongr___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkLetCongr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkLetCongr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(243, 187, 63, 239, 0, 76, 154, 156)}};
static const lean_object* l_Lean_Meta_mkLetCongr___closed__1 = (const lean_object*)&l_Lean_Meta_mkLetCongr___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkLetCongr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkLetCongr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkLetValCongr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "let_val_congr"};
static const lean_object* l_Lean_Meta_mkLetValCongr___closed__0 = (const lean_object*)&l_Lean_Meta_mkLetValCongr___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkLetValCongr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkLetValCongr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 241, 199, 153, 91, 27, 42, 122)}};
static const lean_object* l_Lean_Meta_mkLetValCongr___closed__1 = (const lean_object*)&l_Lean_Meta_mkLetValCongr___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkLetValCongr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkLetValCongr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkLetBodyCongr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "let_body_congr"};
static const lean_object* l_Lean_Meta_mkLetBodyCongr___closed__0 = (const lean_object*)&l_Lean_Meta_mkLetBodyCongr___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkLetBodyCongr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkLetBodyCongr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(195, 115, 150, 132, 106, 100, 45, 219)}};
static const lean_object* l_Lean_Meta_mkLetBodyCongr___closed__1 = (const lean_object*)&l_Lean_Meta_mkLetBodyCongr___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkLetBodyCongr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkLetBodyCongr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkOfEqFalseCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "of_eq_false"};
static const lean_object* l_Lean_Meta_mkOfEqFalseCore___closed__0 = (const lean_object*)&l_Lean_Meta_mkOfEqFalseCore___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkOfEqFalseCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkOfEqFalseCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(182, 110, 142, 77, 120, 210, 227, 9)}};
static const lean_object* l_Lean_Meta_mkOfEqFalseCore___closed__1 = (const lean_object*)&l_Lean_Meta_mkOfEqFalseCore___closed__1_value;
static lean_once_cell_t l_Lean_Meta_mkOfEqFalseCore___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkOfEqFalseCore___closed__2;
static const lean_string_object l_Lean_Meta_mkOfEqFalseCore___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "eq_false"};
static const lean_object* l_Lean_Meta_mkOfEqFalseCore___closed__3 = (const lean_object*)&l_Lean_Meta_mkOfEqFalseCore___closed__3_value;
static const lean_ctor_object l_Lean_Meta_mkOfEqFalseCore___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkOfEqFalseCore___closed__3_value),LEAN_SCALAR_PTR_LITERAL(242, 127, 91, 199, 130, 171, 29, 27)}};
static const lean_object* l_Lean_Meta_mkOfEqFalseCore___closed__4 = (const lean_object*)&l_Lean_Meta_mkOfEqFalseCore___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Meta_mkOfEqFalseCore(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkOfEqFalse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkOfEqFalse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkOfEqTrueCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "of_eq_true"};
static const lean_object* l_Lean_Meta_mkOfEqTrueCore___closed__0 = (const lean_object*)&l_Lean_Meta_mkOfEqTrueCore___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkOfEqTrueCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkOfEqTrueCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(180, 216, 190, 52, 49, 30, 207, 178)}};
static const lean_object* l_Lean_Meta_mkOfEqTrueCore___closed__1 = (const lean_object*)&l_Lean_Meta_mkOfEqTrueCore___closed__1_value;
static lean_once_cell_t l_Lean_Meta_mkOfEqTrueCore___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkOfEqTrueCore___closed__2;
static const lean_string_object l_Lean_Meta_mkOfEqTrueCore___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "eq_true"};
static const lean_object* l_Lean_Meta_mkOfEqTrueCore___closed__3 = (const lean_object*)&l_Lean_Meta_mkOfEqTrueCore___closed__3_value;
static const lean_ctor_object l_Lean_Meta_mkOfEqTrueCore___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkOfEqTrueCore___closed__3_value),LEAN_SCALAR_PTR_LITERAL(50, 213, 255, 45, 151, 209, 83, 175)}};
static const lean_object* l_Lean_Meta_mkOfEqTrueCore___closed__4 = (const lean_object*)&l_Lean_Meta_mkOfEqTrueCore___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Meta_mkOfEqTrueCore(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkOfEqTrue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkOfEqTrue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_mkEqTrueCore___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkEqTrueCore___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqTrueCore(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEqTrue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqTrue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEqFalse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqFalse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkEqFalse_x27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "eq_false'"};
static const lean_object* l_Lean_Meta_mkEqFalse_x27___closed__0 = (const lean_object*)&l_Lean_Meta_mkEqFalse_x27___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkEqFalse_x27___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkEqFalse_x27___closed__0_value),LEAN_SCALAR_PTR_LITERAL(213, 24, 186, 138, 47, 9, 234, 218)}};
static const lean_object* l_Lean_Meta_mkEqFalse_x27___closed__1 = (const lean_object*)&l_Lean_Meta_mkEqFalse_x27___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEqFalse_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqFalse_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkImpCongr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "implies_congr"};
static const lean_object* l_Lean_Meta_mkImpCongr___closed__0 = (const lean_object*)&l_Lean_Meta_mkImpCongr___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkImpCongr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkImpCongr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(141, 71, 54, 187, 9, 73, 178, 153)}};
static const lean_object* l_Lean_Meta_mkImpCongr___closed__1 = (const lean_object*)&l_Lean_Meta_mkImpCongr___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkImpCongr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkImpCongr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkImpCongrCtx___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "implies_congr_ctx"};
static const lean_object* l_Lean_Meta_mkImpCongrCtx___closed__0 = (const lean_object*)&l_Lean_Meta_mkImpCongrCtx___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkImpCongrCtx___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkImpCongrCtx___closed__0_value),LEAN_SCALAR_PTR_LITERAL(45, 145, 179, 180, 34, 42, 7, 230)}};
static const lean_object* l_Lean_Meta_mkImpCongrCtx___closed__1 = (const lean_object*)&l_Lean_Meta_mkImpCongrCtx___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkImpCongrCtx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkImpCongrCtx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkImpDepCongrCtx___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "implies_dep_congr_ctx"};
static const lean_object* l_Lean_Meta_mkImpDepCongrCtx___closed__0 = (const lean_object*)&l_Lean_Meta_mkImpDepCongrCtx___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkImpDepCongrCtx___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkImpDepCongrCtx___closed__0_value),LEAN_SCALAR_PTR_LITERAL(203, 151, 212, 25, 231, 139, 56, 165)}};
static const lean_object* l_Lean_Meta_mkImpDepCongrCtx___closed__1 = (const lean_object*)&l_Lean_Meta_mkImpDepCongrCtx___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkImpDepCongrCtx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkImpDepCongrCtx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkPiCongr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "pi_congr"};
static const lean_object* l_Lean_Meta_mkPiCongr___closed__0 = (const lean_object*)&l_Lean_Meta_mkPiCongr___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkPiCongr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkPiCongr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(34, 59, 165, 47, 128, 36, 68, 242)}};
static const lean_object* l_Lean_Meta_mkPiCongr___closed__1 = (const lean_object*)&l_Lean_Meta_mkPiCongr___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkPiCongr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkPiCongr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_isMonad_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Monad"};
static const lean_object* l_Lean_Meta_isMonad_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_isMonad_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Meta_isMonad_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_isMonad_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(193, 218, 3, 131, 37, 173, 20, 218)}};
static const lean_object* l_Lean_Meta_isMonad_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_isMonad_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isMonad_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isMonad_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkNumeral___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "OfNat"};
static const lean_object* l_Lean_Meta_mkNumeral___closed__0 = (const lean_object*)&l_Lean_Meta_mkNumeral___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkNumeral___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkNumeral___closed__0_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_object* l_Lean_Meta_mkNumeral___closed__1 = (const lean_object*)&l_Lean_Meta_mkNumeral___closed__1_value;
static const lean_string_object l_Lean_Meta_mkNumeral___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l_Lean_Meta_mkNumeral___closed__2 = (const lean_object*)&l_Lean_Meta_mkNumeral___closed__2_value;
static const lean_ctor_object l_Lean_Meta_mkNumeral___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkNumeral___closed__0_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_ctor_object l_Lean_Meta_mkNumeral___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkNumeral___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_mkNumeral___closed__2_value),LEAN_SCALAR_PTR_LITERAL(2, 108, 58, 34, 100, 49, 50, 216)}};
static const lean_object* l_Lean_Meta_mkNumeral___closed__3 = (const lean_object*)&l_Lean_Meta_mkNumeral___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkNumeral(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkNumeral___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkBinaryOp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkBinaryOp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkAdd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HAdd"};
static const lean_object* l_Lean_Meta_mkAdd___closed__0 = (const lean_object*)&l_Lean_Meta_mkAdd___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkAdd___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkAdd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_object* l_Lean_Meta_mkAdd___closed__1 = (const lean_object*)&l_Lean_Meta_mkAdd___closed__1_value;
static const lean_string_object l_Lean_Meta_mkAdd___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hAdd"};
static const lean_object* l_Lean_Meta_mkAdd___closed__2 = (const lean_object*)&l_Lean_Meta_mkAdd___closed__2_value;
static const lean_ctor_object l_Lean_Meta_mkAdd___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkAdd___closed__0_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_ctor_object l_Lean_Meta_mkAdd___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkAdd___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_mkAdd___closed__2_value),LEAN_SCALAR_PTR_LITERAL(134, 172, 115, 219, 189, 252, 56, 148)}};
static const lean_object* l_Lean_Meta_mkAdd___closed__3 = (const lean_object*)&l_Lean_Meta_mkAdd___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAdd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkAdd___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkSub___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HSub"};
static const lean_object* l_Lean_Meta_mkSub___closed__0 = (const lean_object*)&l_Lean_Meta_mkSub___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkSub___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkSub___closed__0_value),LEAN_SCALAR_PTR_LITERAL(121, 130, 45, 212, 110, 237, 236, 233)}};
static const lean_object* l_Lean_Meta_mkSub___closed__1 = (const lean_object*)&l_Lean_Meta_mkSub___closed__1_value;
static const lean_string_object l_Lean_Meta_mkSub___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hSub"};
static const lean_object* l_Lean_Meta_mkSub___closed__2 = (const lean_object*)&l_Lean_Meta_mkSub___closed__2_value;
static const lean_ctor_object l_Lean_Meta_mkSub___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkSub___closed__0_value),LEAN_SCALAR_PTR_LITERAL(121, 130, 45, 212, 110, 237, 236, 233)}};
static const lean_ctor_object l_Lean_Meta_mkSub___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkSub___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_mkSub___closed__2_value),LEAN_SCALAR_PTR_LITERAL(231, 253, 204, 163, 168, 77, 27, 58)}};
static const lean_object* l_Lean_Meta_mkSub___closed__3 = (const lean_object*)&l_Lean_Meta_mkSub___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkSub(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkSub___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkMul___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMul"};
static const lean_object* l_Lean_Meta_mkMul___closed__0 = (const lean_object*)&l_Lean_Meta_mkMul___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkMul___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkMul___closed__0_value),LEAN_SCALAR_PTR_LITERAL(254, 113, 255, 140, 142, 9, 169, 40)}};
static const lean_object* l_Lean_Meta_mkMul___closed__1 = (const lean_object*)&l_Lean_Meta_mkMul___closed__1_value;
static const lean_string_object l_Lean_Meta_mkMul___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMul"};
static const lean_object* l_Lean_Meta_mkMul___closed__2 = (const lean_object*)&l_Lean_Meta_mkMul___closed__2_value;
static const lean_ctor_object l_Lean_Meta_mkMul___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkMul___closed__0_value),LEAN_SCALAR_PTR_LITERAL(254, 113, 255, 140, 142, 9, 169, 40)}};
static const lean_ctor_object l_Lean_Meta_mkMul___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkMul___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_mkMul___closed__2_value),LEAN_SCALAR_PTR_LITERAL(248, 227, 200, 215, 229, 255, 92, 22)}};
static const lean_object* l_Lean_Meta_mkMul___closed__3 = (const lean_object*)&l_Lean_Meta_mkMul___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkMul(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkMul___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkBinaryRel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkBinaryRel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_mkLE___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkLe___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 149, 183, 186, 191, 145, 216, 115)}};
static const lean_object* l_Lean_Meta_mkLE___closed__0 = (const lean_object*)&l_Lean_Meta_mkLE___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkLE(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkLE___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_mkLT___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkLt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(71, 235, 154, 184, 62, 135, 30, 248)}};
static const lean_object* l_Lean_Meta_mkLT___closed__0 = (const lean_object*)&l_Lean_Meta_mkLT___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkLT(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkLT___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkIffOfEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Iff"};
static const lean_object* l_Lean_Meta_mkIffOfEq___closed__0 = (const lean_object*)&l_Lean_Meta_mkIffOfEq___closed__0_value;
static const lean_string_object l_Lean_Meta_mkIffOfEq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "of_eq"};
static const lean_object* l_Lean_Meta_mkIffOfEq___closed__1 = (const lean_object*)&l_Lean_Meta_mkIffOfEq___closed__1_value;
static const lean_ctor_object l_Lean_Meta_mkIffOfEq___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkIffOfEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(19, 54, 203, 28, 77, 25, 163, 137)}};
static const lean_ctor_object l_Lean_Meta_mkIffOfEq___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkIffOfEq___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_mkIffOfEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(143, 38, 134, 223, 103, 86, 218, 33)}};
static const lean_object* l_Lean_Meta_mkIffOfEq___closed__2 = (const lean_object*)&l_Lean_Meta_mkIffOfEq___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkIffOfEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkIffOfEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "True"};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__0_value;
static const lean_string_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "intro"};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__1 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(78, 21, 103, 131, 118, 13, 187, 164)}};
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__1_value),LEAN_SCALAR_PTR_LITERAL(177, 152, 123, 219, 220, 182, 189, 250)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__2 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__3;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(78, 21, 103, 131, 118, 13, 187, 164)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__4 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__5;
static lean_once_cell_t l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__6;
static const lean_string_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "And"};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__7 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__7_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__1_value),LEAN_SCALAR_PTR_LITERAL(58, 46, 244, 208, 18, 71, 77, 162)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__8 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__8_value;
static lean_once_cell_t l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__9;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__7_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__10 = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__10_value;
static lean_once_cell_t l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__11;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAndIntroN(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkAndIntroN___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__2_value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__19_value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "AppBuilder"};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(107, 164, 115, 227, 54, 6, 112, 39)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(214, 146, 209, 37, 149, 211, 154, 41)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__2_value),LEAN_SCALAR_PTR_LITERAL(127, 102, 143, 76, 247, 41, 47, 77)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__19_value),LEAN_SCALAR_PTR_LITERAL(191, 120, 190, 17, 47, 201, 84, 77)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(222, 189, 61, 101, 32, 207, 72, 138)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(127, 240, 179, 139, 43, 114, 206, 84)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__2_value),LEAN_SCALAR_PTR_LITERAL(178, 231, 143, 116, 246, 22, 155, 198)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__19_value),LEAN_SCALAR_PTR_LITERAL(230, 198, 81, 198, 42, 113, 83, 229)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(19, 134, 57, 8, 157, 134, 22, 41)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value),((lean_object*)(((size_t)(902289040) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(58, 214, 141, 107, 23, 160, 250, 49)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(21, 204, 30, 15, 137, 209, 94, 18)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(213, 31, 185, 173, 77, 235, 62, 149)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(88, 243, 103, 192, 162, 97, 60, 190)}};
static const lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkId(lean_object* v_e_4_, lean_object* v_a_5_, lean_object* v_a_6_, lean_object* v_a_7_, lean_object* v_a_8_){
_start:
{
lean_object* v___x_10_; 
lean_inc_ref(v_e_4_);
v___x_10_ = lean_infer_type(v_e_4_, v_a_5_, v_a_6_, v_a_7_, v_a_8_);
if (lean_ptr_tag(v___x_10_) == 0)
{
lean_object* v_a_11_; lean_object* v___y_12_; uint8_t v___y_13_; 
v_a_11_ = lean_ctor_get(v___x_10_, 0);
lean_inc_n(v_a_11_, 2);
lean_dec_ref_known(v___x_10_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_a_11_, v_a_5_, v_a_6_, v_a_7_, v_a_8_);
v___y_12_ = _res.v0;
v___y_13_ = _res.v1;
}
if (v___y_13_ == 0)
{
lean_object* v___x_14_; lean_object* v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; uint8_t v_tag_19_; 
v___x_14_ = ((lean_object*)(l_Lean_Meta_mkId___closed__1));
v___x_15_ = lean_box(0);
v___x_16_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_16_, 0, v___y_12_);
lean_ctor_set(v___x_16_, 1, v___x_15_);
v___x_17_ = l_Lean_mkConst(v___x_14_, v___x_16_);
v___x_18_ = l_Lean_mkAppB(v___x_17_, v_a_11_, v_e_4_);
v_tag_19_ = 0;
struct lean_results_1 _res = {v___x_18_, v_tag_19_};
return _res;
}
else
{
uint8_t v_tag_20_; 
lean_dec(v_a_11_);
lean_dec_ref(v_e_4_);
v_tag_20_ = 1;
struct lean_results_1 _res = {v___y_12_, v_tag_20_};
return _res;
}
}
else
{
lean_dec_ref(v_e_4_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_10_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_10_);
lean_dec_ref(v___x_10_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkId___boxed(lean_object* v_e_21_, lean_object* v_a_22_, lean_object* v_a_23_, lean_object* v_a_24_, lean_object* v_a_25_, lean_object* v_a_26_){
_start:
{
lean_object* v_res_27_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkId(v_e_21_, v_a_22_, v_a_23_, v_a_24_, v_a_25_);
v_res_27_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_27_, 0, _res.v0);
}
lean_dec(v_a_25_);
lean_dec_ref(v_a_24_);
lean_dec(v_a_23_);
lean_dec_ref(v_a_22_);
return v_res_27_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkExpectedTypeHintCore(lean_object* v_e_28_, lean_object* v_expectedType_29_, lean_object* v_expectedTypeUniv_30_){
_start:
{
lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; 
v___x_31_ = ((lean_object*)(l_Lean_Meta_mkId___closed__1));
v___x_32_ = lean_box(0);
v___x_33_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_33_, 0, v_expectedTypeUniv_30_);
lean_ctor_set(v___x_33_, 1, v___x_32_);
v___x_34_ = l_Lean_mkConst(v___x_31_, v___x_33_);
v___x_35_ = l_Lean_mkAppB(v___x_34_, v_expectedType_29_, v_e_28_);
return v___x_35_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkExpectedPropHint(lean_object* v_proof_36_, lean_object* v_expectedProp_37_){
_start:
{
lean_object* v___x_38_; lean_object* v___x_39_; 
v___x_38_ = lean_box(0);
v___x_39_ = l_Lean_Meta_mkExpectedTypeHintCore(v_proof_36_, v_expectedProp_37_, v___x_38_);
return v___x_39_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkExpectedTypeHint(lean_object* v_e_40_, lean_object* v_expectedType_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_){
_start:
{
lean_object* v___y_47_; uint8_t v___y_48_; 
lean_inc_ref(v_expectedType_41_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_expectedType_41_, v_a_42_, v_a_43_, v_a_44_, v_a_45_);
v___y_47_ = _res.v0;
v___y_48_ = _res.v1;
}
if (v___y_48_ == 0)
{
lean_object* v___x_49_; uint8_t v_tag_50_; 
v___x_49_ = l_Lean_Meta_mkExpectedTypeHintCore(v_e_40_, v_expectedType_41_, v___y_47_);
v_tag_50_ = 0;
struct lean_results_1 _res = {v___x_49_, v_tag_50_};
return _res;
}
else
{
uint8_t v_tag_51_; 
lean_dec_ref(v_expectedType_41_);
lean_dec_ref(v_e_40_);
v_tag_51_ = 1;
struct lean_results_1 _res = {v___y_47_, v_tag_51_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkExpectedTypeHint___boxed(lean_object* v_e_52_, lean_object* v_expectedType_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_){
_start:
{
lean_object* v_res_59_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkExpectedTypeHint(v_e_52_, v_expectedType_53_, v_a_54_, v_a_55_, v_a_56_, v_a_57_);
v_res_59_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_59_, 0, _res.v0);
}
lean_dec(v_a_57_);
lean_dec_ref(v_a_56_);
lean_dec(v_a_55_);
lean_dec_ref(v_a_54_);
return v_res_59_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEq(lean_object* v_a_63_, lean_object* v_b_64_, lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_){
_start:
{
lean_object* v___x_70_; 
lean_inc_ref(v_a_63_);
v___x_70_ = lean_infer_type(v_a_63_, v_a_65_, v_a_66_, v_a_67_, v_a_68_);
if (lean_ptr_tag(v___x_70_) == 0)
{
lean_object* v_a_71_; lean_object* v___y_72_; uint8_t v___y_73_; 
v_a_71_ = lean_ctor_get(v___x_70_, 0);
lean_inc_n(v_a_71_, 2);
lean_dec_ref_known(v___x_70_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_a_71_, v_a_65_, v_a_66_, v_a_67_, v_a_68_);
v___y_72_ = _res.v0;
v___y_73_ = _res.v1;
}
if (v___y_73_ == 0)
{
lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; uint8_t v_tag_79_; 
v___x_74_ = ((lean_object*)(l_Lean_Meta_mkEq___closed__1));
v___x_75_ = lean_box(0);
v___x_76_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_76_, 0, v___y_72_);
lean_ctor_set(v___x_76_, 1, v___x_75_);
v___x_77_ = l_Lean_mkConst(v___x_74_, v___x_76_);
v___x_78_ = l_Lean_mkApp3(v___x_77_, v_a_71_, v_a_63_, v_b_64_);
v_tag_79_ = 0;
struct lean_results_1 _res = {v___x_78_, v_tag_79_};
return _res;
}
else
{
uint8_t v_tag_80_; 
lean_dec(v_a_71_);
lean_dec_ref(v_b_64_);
lean_dec_ref(v_a_63_);
v_tag_80_ = 1;
struct lean_results_1 _res = {v___y_72_, v_tag_80_};
return _res;
}
}
else
{
lean_dec_ref(v_b_64_);
lean_dec_ref(v_a_63_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_70_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_70_);
lean_dec_ref(v___x_70_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkEq___boxed(lean_object* v_a_81_, lean_object* v_b_82_, lean_object* v_a_83_, lean_object* v_a_84_, lean_object* v_a_85_, lean_object* v_a_86_, lean_object* v_a_87_){
_start:
{
lean_object* v_res_88_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_a_81_, v_b_82_, v_a_83_, v_a_84_, v_a_85_, v_a_86_);
v_res_88_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_88_, 0, _res.v0);
}
lean_dec(v_a_86_);
lean_dec_ref(v_a_85_);
lean_dec(v_a_84_);
lean_dec_ref(v_a_83_);
return v_res_88_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkHEq(lean_object* v_a_92_, lean_object* v_b_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_){
_start:
{
lean_object* v___x_99_; 
lean_inc_ref(v_a_92_);
v___x_99_ = lean_infer_type(v_a_92_, v_a_94_, v_a_95_, v_a_96_, v_a_97_);
if (lean_ptr_tag(v___x_99_) == 0)
{
lean_object* v_a_100_; lean_object* v___x_101_; 
v_a_100_ = lean_ctor_get(v___x_99_, 0);
lean_inc(v_a_100_);
lean_dec_ref_known(v___x_99_, 1);
lean_inc_ref(v_b_93_);
v___x_101_ = lean_infer_type(v_b_93_, v_a_94_, v_a_95_, v_a_96_, v_a_97_);
if (lean_ptr_tag(v___x_101_) == 0)
{
lean_object* v_a_102_; lean_object* v___y_103_; uint8_t v___y_104_; 
v_a_102_ = lean_ctor_get(v___x_101_, 0);
lean_inc(v_a_102_);
lean_dec_ref_known(v___x_101_, 1);
lean_inc(v_a_100_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_a_100_, v_a_94_, v_a_95_, v_a_96_, v_a_97_);
v___y_103_ = _res.v0;
v___y_104_ = _res.v1;
}
if (v___y_104_ == 0)
{
lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; uint8_t v_tag_110_; 
v___x_105_ = ((lean_object*)(l_Lean_Meta_mkHEq___closed__1));
v___x_106_ = lean_box(0);
v___x_107_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_107_, 0, v___y_103_);
lean_ctor_set(v___x_107_, 1, v___x_106_);
v___x_108_ = l_Lean_mkConst(v___x_105_, v___x_107_);
v___x_109_ = l_Lean_mkApp4(v___x_108_, v_a_100_, v_a_92_, v_a_102_, v_b_93_);
v_tag_110_ = 0;
struct lean_results_1 _res = {v___x_109_, v_tag_110_};
return _res;
}
else
{
uint8_t v_tag_111_; 
lean_dec(v_a_102_);
lean_dec(v_a_100_);
lean_dec_ref(v_b_93_);
lean_dec_ref(v_a_92_);
v_tag_111_ = 1;
struct lean_results_1 _res = {v___y_103_, v_tag_111_};
return _res;
}
}
else
{
lean_dec(v_a_100_);
lean_dec_ref(v_b_93_);
lean_dec_ref(v_a_92_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_101_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_101_);
lean_dec_ref(v___x_101_);
return _res;
}
}
else
{
lean_dec_ref(v_b_93_);
lean_dec_ref(v_a_92_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_99_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_99_);
lean_dec_ref(v___x_99_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkHEq___boxed(lean_object* v_a_112_, lean_object* v_b_113_, lean_object* v_a_114_, lean_object* v_a_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v_a_118_){
_start:
{
lean_object* v_res_119_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkHEq(v_a_112_, v_b_113_, v_a_114_, v_a_115_, v_a_116_, v_a_117_);
v_res_119_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_119_, 0, _res.v0);
}
lean_dec(v_a_117_);
lean_dec_ref(v_a_116_);
lean_dec(v_a_115_);
lean_dec_ref(v_a_114_);
return v_res_119_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEqHEq(lean_object* v_a_120_, lean_object* v_b_121_, lean_object* v_a_122_, lean_object* v_a_123_, lean_object* v_a_124_, lean_object* v_a_125_){
_start:
{
lean_object* v___x_127_; 
lean_inc_ref(v_a_120_);
v___x_127_ = lean_infer_type(v_a_120_, v_a_122_, v_a_123_, v_a_124_, v_a_125_);
if (lean_ptr_tag(v___x_127_) == 0)
{
lean_object* v_a_128_; lean_object* v___x_129_; 
v_a_128_ = lean_ctor_get(v___x_127_, 0);
lean_inc(v_a_128_);
lean_dec_ref_known(v___x_127_, 1);
lean_inc_ref(v_b_121_);
v___x_129_ = lean_infer_type(v_b_121_, v_a_122_, v_a_123_, v_a_124_, v_a_125_);
if (lean_ptr_tag(v___x_129_) == 0)
{
lean_object* v_a_130_; lean_object* v___y_131_; uint8_t v___y_132_; 
v_a_130_ = lean_ctor_get(v___x_129_, 0);
lean_inc(v_a_130_);
lean_dec_ref_known(v___x_129_, 1);
lean_inc(v_a_128_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_a_128_, v_a_122_, v_a_123_, v_a_124_, v_a_125_);
v___y_131_ = _res.v0;
v___y_132_ = _res.v1;
}
if (v___y_132_ == 0)
{
lean_object* v___y_133_; uint8_t v___y_134_; 
lean_inc(v_a_130_);
lean_inc(v_a_128_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_a_128_, v_a_130_, v_a_122_, v_a_123_, v_a_124_, v_a_125_);
v___y_133_ = _res.v0;
v___y_134_ = _res.v1;
}
if (v___y_134_ == 0)
{
uint8_t v___x_135_; 
v___x_135_ = lean_unbox(v___y_133_);
lean_dec(v___y_133_);
if (v___x_135_ == 0)
{
lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; uint8_t v_tag_141_; 
v___x_136_ = ((lean_object*)(l_Lean_Meta_mkHEq___closed__1));
v___x_137_ = lean_box(0);
v___x_138_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_138_, 0, v___y_131_);
lean_ctor_set(v___x_138_, 1, v___x_137_);
v___x_139_ = l_Lean_mkConst(v___x_136_, v___x_138_);
v___x_140_ = l_Lean_mkApp4(v___x_139_, v_a_128_, v_a_120_, v_a_130_, v_b_121_);
v_tag_141_ = 0;
struct lean_results_1 _res = {v___x_140_, v_tag_141_};
return _res;
}
else
{
lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; uint8_t v_tag_147_; 
lean_dec(v_a_130_);
v___x_142_ = ((lean_object*)(l_Lean_Meta_mkEq___closed__1));
v___x_143_ = lean_box(0);
v___x_144_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_144_, 0, v___y_131_);
lean_ctor_set(v___x_144_, 1, v___x_143_);
v___x_145_ = l_Lean_mkConst(v___x_142_, v___x_144_);
v___x_146_ = l_Lean_mkApp3(v___x_145_, v_a_128_, v_a_120_, v_b_121_);
v_tag_147_ = 0;
struct lean_results_1 _res = {v___x_146_, v_tag_147_};
return _res;
}
}
else
{
uint8_t v_tag_148_; 
lean_dec(v___y_131_);
lean_dec(v_a_130_);
lean_dec(v_a_128_);
lean_dec_ref(v_b_121_);
lean_dec_ref(v_a_120_);
v_tag_148_ = 1;
struct lean_results_1 _res = {v___y_133_, v_tag_148_};
return _res;
}
}
else
{
uint8_t v_tag_149_; 
lean_dec(v_a_130_);
lean_dec(v_a_128_);
lean_dec_ref(v_b_121_);
lean_dec_ref(v_a_120_);
v_tag_149_ = 1;
struct lean_results_1 _res = {v___y_131_, v_tag_149_};
return _res;
}
}
else
{
lean_dec(v_a_128_);
lean_dec_ref(v_b_121_);
lean_dec_ref(v_a_120_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_129_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_129_);
lean_dec_ref(v___x_129_);
return _res;
}
}
else
{
lean_dec_ref(v_b_121_);
lean_dec_ref(v_a_120_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_127_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_127_);
lean_dec_ref(v___x_127_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqHEq___boxed(lean_object* v_a_150_, lean_object* v_b_151_, lean_object* v_a_152_, lean_object* v_a_153_, lean_object* v_a_154_, lean_object* v_a_155_, lean_object* v_a_156_){
_start:
{
lean_object* v_res_157_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqHEq(v_a_150_, v_b_151_, v_a_152_, v_a_153_, v_a_154_, v_a_155_);
v_res_157_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_157_, 0, _res.v0);
}
lean_dec(v_a_155_);
lean_dec_ref(v_a_154_);
lean_dec(v_a_153_);
lean_dec_ref(v_a_152_);
return v_res_157_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEqRefl(lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_){
_start:
{
lean_object* v___x_168_; 
lean_inc_ref(v_a_162_);
v___x_168_ = lean_infer_type(v_a_162_, v_a_163_, v_a_164_, v_a_165_, v_a_166_);
if (lean_ptr_tag(v___x_168_) == 0)
{
lean_object* v_a_169_; lean_object* v___y_170_; uint8_t v___y_171_; 
v_a_169_ = lean_ctor_get(v___x_168_, 0);
lean_inc_n(v_a_169_, 2);
lean_dec_ref_known(v___x_168_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_a_169_, v_a_163_, v_a_164_, v_a_165_, v_a_166_);
v___y_170_ = _res.v0;
v___y_171_ = _res.v1;
}
if (v___y_171_ == 0)
{
lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; uint8_t v_tag_177_; 
v___x_172_ = ((lean_object*)(l_Lean_Meta_mkEqRefl___closed__1));
v___x_173_ = lean_box(0);
v___x_174_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_174_, 0, v___y_170_);
lean_ctor_set(v___x_174_, 1, v___x_173_);
v___x_175_ = l_Lean_mkConst(v___x_172_, v___x_174_);
v___x_176_ = l_Lean_mkAppB(v___x_175_, v_a_169_, v_a_162_);
v_tag_177_ = 0;
struct lean_results_1 _res = {v___x_176_, v_tag_177_};
return _res;
}
else
{
uint8_t v_tag_178_; 
lean_dec(v_a_169_);
lean_dec_ref(v_a_162_);
v_tag_178_ = 1;
struct lean_results_1 _res = {v___y_170_, v_tag_178_};
return _res;
}
}
else
{
lean_dec_ref(v_a_162_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_168_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_168_);
lean_dec_ref(v___x_168_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqRefl___boxed(lean_object* v_a_179_, lean_object* v_a_180_, lean_object* v_a_181_, lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_){
_start:
{
lean_object* v_res_185_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v_a_179_, v_a_180_, v_a_181_, v_a_182_, v_a_183_);
v_res_185_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_185_, 0, _res.v0);
}
lean_dec(v_a_183_);
lean_dec_ref(v_a_182_);
lean_dec(v_a_181_);
lean_dec_ref(v_a_180_);
return v_res_185_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkHEqRefl(lean_object* v_a_189_, lean_object* v_a_190_, lean_object* v_a_191_, lean_object* v_a_192_, lean_object* v_a_193_){
_start:
{
lean_object* v___x_195_; 
lean_inc_ref(v_a_189_);
v___x_195_ = lean_infer_type(v_a_189_, v_a_190_, v_a_191_, v_a_192_, v_a_193_);
if (lean_ptr_tag(v___x_195_) == 0)
{
lean_object* v_a_196_; lean_object* v___y_197_; uint8_t v___y_198_; 
v_a_196_ = lean_ctor_get(v___x_195_, 0);
lean_inc_n(v_a_196_, 2);
lean_dec_ref_known(v___x_195_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_a_196_, v_a_190_, v_a_191_, v_a_192_, v_a_193_);
v___y_197_ = _res.v0;
v___y_198_ = _res.v1;
}
if (v___y_198_ == 0)
{
lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; uint8_t v_tag_204_; 
v___x_199_ = ((lean_object*)(l_Lean_Meta_mkHEqRefl___closed__0));
v___x_200_ = lean_box(0);
v___x_201_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_201_, 0, v___y_197_);
lean_ctor_set(v___x_201_, 1, v___x_200_);
v___x_202_ = l_Lean_mkConst(v___x_199_, v___x_201_);
v___x_203_ = l_Lean_mkAppB(v___x_202_, v_a_196_, v_a_189_);
v_tag_204_ = 0;
struct lean_results_1 _res = {v___x_203_, v_tag_204_};
return _res;
}
else
{
uint8_t v_tag_205_; 
lean_dec(v_a_196_);
lean_dec_ref(v_a_189_);
v_tag_205_ = 1;
struct lean_results_1 _res = {v___y_197_, v_tag_205_};
return _res;
}
}
else
{
lean_dec_ref(v_a_189_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_195_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_195_);
lean_dec_ref(v___x_195_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkHEqRefl___boxed(lean_object* v_a_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_){
_start:
{
lean_object* v_res_212_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkHEqRefl(v_a_206_, v_a_207_, v_a_208_, v_a_209_, v_a_210_);
v_res_212_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_212_, 0, _res.v0);
}
lean_dec(v_a_210_);
lean_dec_ref(v_a_209_);
lean_dec(v_a_208_);
lean_dec_ref(v_a_207_);
return v_res_212_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAbsurd(lean_object* v_e_216_, lean_object* v_hp_217_, lean_object* v_hnp_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_){
_start:
{
lean_object* v___x_224_; 
lean_inc_ref(v_hp_217_);
v___x_224_ = lean_infer_type(v_hp_217_, v_a_219_, v_a_220_, v_a_221_, v_a_222_);
if (lean_ptr_tag(v___x_224_) == 0)
{
lean_object* v_a_225_; lean_object* v___y_226_; uint8_t v___y_227_; 
v_a_225_ = lean_ctor_get(v___x_224_, 0);
lean_inc(v_a_225_);
lean_dec_ref_known(v___x_224_, 1);
lean_inc_ref(v_e_216_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_e_216_, v_a_219_, v_a_220_, v_a_221_, v_a_222_);
v___y_226_ = _res.v0;
v___y_227_ = _res.v1;
}
if (v___y_227_ == 0)
{
lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; uint8_t v_tag_233_; 
v___x_228_ = ((lean_object*)(l_Lean_Meta_mkAbsurd___closed__1));
v___x_229_ = lean_box(0);
v___x_230_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_230_, 0, v___y_226_);
lean_ctor_set(v___x_230_, 1, v___x_229_);
v___x_231_ = l_Lean_mkConst(v___x_228_, v___x_230_);
v___x_232_ = l_Lean_mkApp4(v___x_231_, v_a_225_, v_e_216_, v_hp_217_, v_hnp_218_);
v_tag_233_ = 0;
struct lean_results_1 _res = {v___x_232_, v_tag_233_};
return _res;
}
else
{
uint8_t v_tag_234_; 
lean_dec(v_a_225_);
lean_dec_ref(v_hnp_218_);
lean_dec_ref(v_hp_217_);
lean_dec_ref(v_e_216_);
v_tag_234_ = 1;
struct lean_results_1 _res = {v___y_226_, v_tag_234_};
return _res;
}
}
else
{
lean_dec_ref(v_hnp_218_);
lean_dec_ref(v_hp_217_);
lean_dec_ref(v_e_216_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_224_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_224_);
lean_dec_ref(v___x_224_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAbsurd___boxed(lean_object* v_e_235_, lean_object* v_hp_236_, lean_object* v_hnp_237_, lean_object* v_a_238_, lean_object* v_a_239_, lean_object* v_a_240_, lean_object* v_a_241_, lean_object* v_a_242_){
_start:
{
lean_object* v_res_243_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkAbsurd(v_e_235_, v_hp_236_, v_hnp_237_, v_a_238_, v_a_239_, v_a_240_, v_a_241_);
v_res_243_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_243_, 0, _res.v0);
}
lean_dec(v_a_241_);
lean_dec_ref(v_a_240_);
lean_dec(v_a_239_);
lean_dec_ref(v_a_238_);
return v_res_243_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkFalseElim(lean_object* v_e_249_, lean_object* v_h_250_, lean_object* v_a_251_, lean_object* v_a_252_, lean_object* v_a_253_, lean_object* v_a_254_){
_start:
{
lean_object* v___y_256_; uint8_t v___y_257_; 
lean_inc_ref(v_e_249_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_e_249_, v_a_251_, v_a_252_, v_a_253_, v_a_254_);
v___y_256_ = _res.v0;
v___y_257_ = _res.v1;
}
if (v___y_257_ == 0)
{
lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; uint8_t v_tag_263_; 
v___x_258_ = ((lean_object*)(l_Lean_Meta_mkFalseElim___closed__2));
v___x_259_ = lean_box(0);
v___x_260_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_260_, 0, v___y_256_);
lean_ctor_set(v___x_260_, 1, v___x_259_);
v___x_261_ = l_Lean_mkConst(v___x_258_, v___x_260_);
v___x_262_ = l_Lean_mkAppB(v___x_261_, v_e_249_, v_h_250_);
v_tag_263_ = 0;
struct lean_results_1 _res = {v___x_262_, v_tag_263_};
return _res;
}
else
{
uint8_t v_tag_264_; 
lean_dec_ref(v_h_250_);
lean_dec_ref(v_e_249_);
v_tag_264_ = 1;
struct lean_results_1 _res = {v___y_256_, v_tag_264_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkFalseElim___boxed(lean_object* v_e_265_, lean_object* v_h_266_, lean_object* v_a_267_, lean_object* v_a_268_, lean_object* v_a_269_, lean_object* v_a_270_, lean_object* v_a_271_){
_start:
{
lean_object* v_res_272_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFalseElim(v_e_265_, v_h_266_, v_a_267_, v_a_268_, v_a_269_, v_a_270_);
v_res_272_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_272_, 0, _res.v0);
}
lean_dec(v_a_270_);
lean_dec_ref(v_a_269_);
lean_dec(v_a_268_);
lean_dec_ref(v_a_267_);
return v_res_272_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_infer(lean_object* v_h_273_, lean_object* v_a_274_, lean_object* v_a_275_, lean_object* v_a_276_, lean_object* v_a_277_){
_start:
{
lean_object* v___x_279_; 
v___x_279_ = lean_infer_type(v_h_273_, v_a_274_, v_a_275_, v_a_276_, v_a_277_);
if (lean_ptr_tag(v___x_279_) == 0)
{
lean_object* v_a_280_; 
v_a_280_ = lean_ctor_get(v___x_279_, 0);
lean_inc(v_a_280_);
lean_dec_ref_known(v___x_279_, 1);
return l_Lean_Meta_whnfD(v_a_280_, v_a_274_, v_a_275_, v_a_276_, v_a_277_);
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_279_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_279_);
lean_dec_ref(v___x_279_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_infer___boxed(lean_object* v_h_283_, lean_object* v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_){
_start:
{
lean_object* v_res_289_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_infer(v_h_283_, v_a_284_, v_a_285_, v_a_286_, v_a_287_);
v_res_289_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_289_, 0, _res.v0);
}
lean_dec(v_a_287_);
lean_dec_ref(v_a_286_);
lean_dec(v_a_285_);
lean_dec_ref(v_a_284_);
return v_res_289_;
}
}
static lean_object* _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg___closed__1(void){
_start:
{
lean_object* v___x_291_; lean_object* v___x_292_; 
v___x_291_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg___closed__0));
v___x_292_ = l_Lean_stringToMessageData(v___x_291_);
return v___x_292_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg(lean_object* v_e_293_, lean_object* v_type_294_){
_start:
{
lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; 
v___x_295_ = l_Lean_indentExpr(v_e_293_);
v___x_296_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg___closed__1, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg___closed__1_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg___closed__1);
v___x_297_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_297_, 0, v___x_295_);
lean_ctor_set(v___x_297_, 1, v___x_296_);
v___x_298_ = l_Lean_indentExpr(v_type_294_);
v___x_299_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_299_, 0, v___x_297_);
lean_ctor_set(v___x_299_, 1, v___x_298_);
return v___x_299_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException_spec__0_spec__0(lean_object* v_msgData_300_, lean_object* v___y_301_, lean_object* v___y_302_, lean_object* v___y_303_, lean_object* v___y_304_){
_start:
{
lean_object* v___x_306_; lean_object* v_env_307_; uint8_t v___x_308_; lean_object* v_env_309_; lean_object* v___x_310_; lean_object* v_toCold_311_; lean_object* v_mctx_312_; lean_object* v_lctx_313_; lean_object* v_options_314_; lean_object* v___x_315_; lean_object* v___x_316_; uint8_t v_tag_317_; 
v___x_306_ = lean_st_ref_get(v___y_304_);
v_env_307_ = lean_ctor_get(v___x_306_, 0);
lean_inc_ref(v_env_307_);
lean_dec(v___x_306_);
v___x_308_ = 0;
v_env_309_ = l_Lean_Environment_setRecordingDeps(v_env_307_, v___x_308_);
v___x_310_ = lean_st_ref_get(v___y_302_);
v_toCold_311_ = lean_ctor_get(v___y_303_, 0);
v_mctx_312_ = lean_ctor_get(v___x_310_, 0);
lean_inc_ref(v_mctx_312_);
lean_dec(v___x_310_);
v_lctx_313_ = lean_ctor_get(v___y_301_, 2);
v_options_314_ = lean_ctor_get(v_toCold_311_, 2);
lean_inc_ref(v_options_314_);
lean_inc_ref(v_lctx_313_);
v___x_315_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_315_, 0, v_env_309_);
lean_ctor_set(v___x_315_, 1, v_mctx_312_);
lean_ctor_set(v___x_315_, 2, v_lctx_313_);
lean_ctor_set(v___x_315_, 3, v_options_314_);
v___x_316_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_316_, 0, v___x_315_);
lean_ctor_set(v___x_316_, 1, v_msgData_300_);
v_tag_317_ = 0;
struct lean_results_1 _res = {v___x_316_, v_tag_317_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException_spec__0_spec__0___boxed(lean_object* v_msgData_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_){
_start:
{
lean_object* v_res_324_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException_spec__0_spec__0(v_msgData_318_, v___y_319_, v___y_320_, v___y_321_, v___y_322_);
v_res_324_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_324_, 0, _res.v0);
}
lean_dec(v___y_322_);
lean_dec_ref(v___y_321_);
lean_dec(v___y_320_);
lean_dec_ref(v___y_319_);
return v_res_324_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException_spec__0___redArg(lean_object* v_msg_325_, lean_object* v___y_326_, lean_object* v___y_327_, lean_object* v___y_328_, lean_object* v___y_329_){
_start:
{
lean_object* v_ref_331_; lean_object* v___y_332_; uint8_t v___y_333_; lean_object* v___x_334_; uint8_t v_tag_335_; 
v_ref_331_ = lean_ctor_get(v___y_328_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException_spec__0_spec__0(v_msg_325_, v___y_326_, v___y_327_, v___y_328_, v___y_329_);
v___y_332_ = _res.v0;
v___y_333_ = _res.v1;
}
lean_inc(v_ref_331_);
v___x_334_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_334_, 0, v_ref_331_);
lean_ctor_set(v___x_334_, 1, v___y_332_);
v_tag_335_ = 1;
struct lean_results_1 _res = {v___x_334_, v_tag_335_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException_spec__0___redArg___boxed(lean_object* v_msg_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_){
_start:
{
lean_object* v_res_342_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException_spec__0___redArg(v_msg_336_, v___y_337_, v___y_338_, v___y_339_, v___y_340_);
v_res_342_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_342_, 0, _res.v0);
}
lean_dec(v___y_340_);
lean_dec_ref(v___y_339_);
lean_dec(v___y_338_);
lean_dec_ref(v___y_337_);
return v_res_342_;
}
}
static lean_object* _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg___closed__1(void){
_start:
{
lean_object* v___x_344_; lean_object* v___x_345_; 
v___x_344_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg___closed__0));
v___x_345_ = l_Lean_stringToMessageData(v___x_344_);
return v___x_345_;
}
}
static lean_object* _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg___closed__3(void){
_start:
{
lean_object* v___x_347_; lean_object* v___x_348_; 
v___x_347_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg___closed__2));
v___x_348_ = l_Lean_stringToMessageData(v___x_347_);
return v___x_348_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(lean_object* v_op_349_, lean_object* v_msg_350_, lean_object* v_a_351_, lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_){
_start:
{
lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; 
v___x_356_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg___closed__1, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg___closed__1_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg___closed__1);
v___x_357_ = l_Lean_MessageData_ofName(v_op_349_);
v___x_358_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_358_, 0, v___x_356_);
lean_ctor_set(v___x_358_, 1, v___x_357_);
v___x_359_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg___closed__3, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg___closed__3_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg___closed__3);
v___x_360_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_360_, 0, v___x_358_);
lean_ctor_set(v___x_360_, 1, v___x_359_);
v___x_361_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_361_, 0, v___x_360_);
lean_ctor_set(v___x_361_, 1, v_msg_350_);
return l_Lean_throwError___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException_spec__0___redArg(v___x_361_, v_a_351_, v_a_352_, v_a_353_, v_a_354_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg___boxed(lean_object* v_op_364_, lean_object* v_msg_365_, lean_object* v_a_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_a_370_){
_start:
{
lean_object* v_res_371_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v_op_364_, v_msg_365_, v_a_366_, v_a_367_, v_a_368_, v_a_369_);
v_res_371_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_371_, 0, _res.v0);
}
lean_dec(v_a_369_);
lean_dec_ref(v_a_368_);
lean_dec(v_a_367_);
lean_dec_ref(v_a_366_);
return v_res_371_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException(lean_object* v_00_u03b1_372_, lean_object* v_op_373_, lean_object* v_msg_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_a_377_, lean_object* v_a_378_){
_start:
{
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v_op_373_, v_msg_374_, v_a_375_, v_a_376_, v_a_377_, v_a_378_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___boxed(lean_object* v_00_u03b1_382_, lean_object* v_op_383_, lean_object* v_msg_384_, lean_object* v_a_385_, lean_object* v_a_386_, lean_object* v_a_387_, lean_object* v_a_388_, lean_object* v_a_389_){
_start:
{
lean_object* v_res_390_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException(v_00_u03b1_382_, v_op_383_, v_msg_384_, v_a_385_, v_a_386_, v_a_387_, v_a_388_);
v_res_390_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_390_, 0, _res.v0);
}
lean_dec(v_a_388_);
lean_dec_ref(v_a_387_);
lean_dec(v_a_386_);
lean_dec_ref(v_a_385_);
return v_res_390_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException_spec__0(lean_object* v_00_u03b1_391_, lean_object* v_msg_392_, lean_object* v___y_393_, lean_object* v___y_394_, lean_object* v___y_395_, lean_object* v___y_396_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException_spec__0___redArg(v_msg_392_, v___y_393_, v___y_394_, v___y_395_, v___y_396_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException_spec__0___boxed(lean_object* v_00_u03b1_400_, lean_object* v_msg_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_){
_start:
{
lean_object* v_res_407_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException_spec__0(v_00_u03b1_400_, v_msg_401_, v___y_402_, v___y_403_, v___y_404_, v___y_405_);
v_res_407_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_407_, 0, _res.v0);
}
lean_dec(v___y_405_);
lean_dec_ref(v___y_404_);
lean_dec(v___y_403_);
lean_dec_ref(v___y_402_);
return v_res_407_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEqSymm(lean_object* v_h_417_, lean_object* v_a_418_, lean_object* v_a_419_, lean_object* v_a_420_, lean_object* v_a_421_){
_start:
{
lean_object* v___x_423_; uint8_t v___x_424_; 
v___x_423_ = ((lean_object*)(l_Lean_Meta_mkEqRefl___closed__1));
v___x_424_ = l_Lean_Expr_isAppOf(v_h_417_, v___x_423_);
if (v___x_424_ == 0)
{
lean_object* v___y_425_; uint8_t v___y_426_; 
lean_inc_ref(v_h_417_);
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_infer(v_h_417_, v_a_418_, v_a_419_, v_a_420_, v_a_421_);
v___y_425_ = _res.v0;
v___y_426_ = _res.v1;
}
if (v___y_426_ == 0)
{
lean_object* v___x_427_; lean_object* v___x_428_; uint8_t v___x_429_; 
v___x_427_ = ((lean_object*)(l_Lean_Meta_mkEq___closed__1));
v___x_428_ = lean_unsigned_to_nat(3u);
v___x_429_ = l_Lean_Expr_isAppOfArity(v___y_425_, v___x_427_, v___x_428_);
if (v___x_429_ == 0)
{
lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; 
v___x_430_ = ((lean_object*)(l_Lean_Meta_mkEqSymm___closed__1));
v___x_431_ = ((lean_object*)(l_Lean_Meta_mkEqSymm___closed__4));
v___x_432_ = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg(v_h_417_, v___y_425_);
v___x_433_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_433_, 0, v___x_431_);
lean_ctor_set(v___x_433_, 1, v___x_432_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v___x_430_, v___x_433_, v_a_418_, v_a_419_, v_a_420_, v_a_421_);
}
else
{
lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___y_441_; uint8_t v___y_442_; 
v___x_436_ = l_Lean_Expr_appFn_x21(v___y_425_);
v___x_437_ = l_Lean_Expr_appFn_x21(v___x_436_);
v___x_438_ = l_Lean_Expr_appArg_x21(v___x_437_);
lean_dec_ref(v___x_437_);
v___x_439_ = l_Lean_Expr_appArg_x21(v___x_436_);
lean_dec_ref(v___x_436_);
v___x_440_ = l_Lean_Expr_appArg_x21(v___y_425_);
lean_dec(v___y_425_);
lean_inc_ref(v___x_438_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___x_438_, v_a_418_, v_a_419_, v_a_420_, v_a_421_);
v___y_441_ = _res.v0;
v___y_442_ = _res.v1;
}
if (v___y_442_ == 0)
{
lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; uint8_t v_tag_448_; 
v___x_443_ = ((lean_object*)(l_Lean_Meta_mkEqSymm___closed__1));
v___x_444_ = lean_box(0);
v___x_445_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_445_, 0, v___y_441_);
lean_ctor_set(v___x_445_, 1, v___x_444_);
v___x_446_ = l_Lean_mkConst(v___x_443_, v___x_445_);
v___x_447_ = l_Lean_mkApp4(v___x_446_, v___x_438_, v___x_439_, v___x_440_, v_h_417_);
v_tag_448_ = 0;
struct lean_results_1 _res = {v___x_447_, v_tag_448_};
return _res;
}
else
{
uint8_t v_tag_449_; 
lean_dec_ref(v___x_440_);
lean_dec_ref(v___x_439_);
lean_dec_ref(v___x_438_);
lean_dec_ref(v_h_417_);
v_tag_449_ = 1;
struct lean_results_1 _res = {v___y_441_, v_tag_449_};
return _res;
}
}
}
else
{
lean_dec_ref(v_h_417_);
struct lean_results_1 _res = {v___y_425_, v___y_426_};
return _res;
}
}
else
{
uint8_t v_tag_450_; 
v_tag_450_ = 0;
struct lean_results_1 _res = {v_h_417_, v_tag_450_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqSymm___boxed(lean_object* v_h_451_, lean_object* v_a_452_, lean_object* v_a_453_, lean_object* v_a_454_, lean_object* v_a_455_, lean_object* v_a_456_){
_start:
{
lean_object* v_res_457_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqSymm(v_h_451_, v_a_452_, v_a_453_, v_a_454_, v_a_455_);
v_res_457_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_457_, 0, _res.v0);
}
lean_dec(v_a_455_);
lean_dec_ref(v_a_454_);
lean_dec(v_a_453_);
lean_dec_ref(v_a_452_);
return v_res_457_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqTransCore(lean_object* v_u_462_, lean_object* v_00_u03b1_463_, lean_object* v_a_464_, lean_object* v_b_465_, lean_object* v_c_466_, lean_object* v_h_u2081_467_, lean_object* v_h_u2082_468_){
_start:
{
lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; 
v___x_469_ = ((lean_object*)(l_Lean_Meta_mkEqTransCore___closed__1));
v___x_470_ = lean_box(0);
v___x_471_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_471_, 0, v_u_462_);
lean_ctor_set(v___x_471_, 1, v___x_470_);
v___x_472_ = l_Lean_mkConst(v___x_469_, v___x_471_);
v___x_473_ = l_Lean_mkApp6(v___x_472_, v_00_u03b1_463_, v_a_464_, v_b_465_, v_c_466_, v_h_u2081_467_, v_h_u2082_468_);
return v___x_473_;
}
}
static lean_object* _init_l_Lean_Meta_mkEqTransCoreProp___closed__0(void){
_start:
{
lean_object* v___x_474_; lean_object* v___x_475_; 
v___x_474_ = lean_unsigned_to_nat(1u);
v___x_475_ = l_Lean_Level_ofNat(v___x_474_);
return v___x_475_;
}
}
static lean_object* _init_l_Lean_Meta_mkEqTransCoreProp___closed__1(void){
_start:
{
lean_object* v___x_476_; lean_object* v___x_477_; 
v___x_476_ = lean_unsigned_to_nat(0u);
v___x_477_ = l_Lean_Level_ofNat(v___x_476_);
return v___x_477_;
}
}
static lean_object* _init_l_Lean_Meta_mkEqTransCoreProp___closed__2(void){
_start:
{
lean_object* v___x_478_; lean_object* v___x_479_; 
v___x_478_ = lean_obj_once(&l_Lean_Meta_mkEqTransCoreProp___closed__1, &l_Lean_Meta_mkEqTransCoreProp___closed__1_once, _init_l_Lean_Meta_mkEqTransCoreProp___closed__1);
v___x_479_ = l_Lean_mkSort(v___x_478_);
return v___x_479_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqTransCoreProp(lean_object* v_a_480_, lean_object* v_b_481_, lean_object* v_c_482_, lean_object* v_h_u2081_483_, lean_object* v_h_u2082_484_){
_start:
{
lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; 
v___x_485_ = lean_obj_once(&l_Lean_Meta_mkEqTransCoreProp___closed__0, &l_Lean_Meta_mkEqTransCoreProp___closed__0_once, _init_l_Lean_Meta_mkEqTransCoreProp___closed__0);
v___x_486_ = lean_obj_once(&l_Lean_Meta_mkEqTransCoreProp___closed__2, &l_Lean_Meta_mkEqTransCoreProp___closed__2_once, _init_l_Lean_Meta_mkEqTransCoreProp___closed__2);
v___x_487_ = l_Lean_Meta_mkEqTransCore(v___x_485_, v___x_486_, v_a_480_, v_b_481_, v_c_482_, v_h_u2081_483_, v_h_u2082_484_);
return v___x_487_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEqTrans(lean_object* v_h_u2081_488_, lean_object* v_h_u2082_489_, lean_object* v_a_490_, lean_object* v_a_491_, lean_object* v_a_492_, lean_object* v_a_493_){
_start:
{
lean_object* v___x_495_; uint8_t v___x_496_; 
v___x_495_ = ((lean_object*)(l_Lean_Meta_mkEqRefl___closed__1));
v___x_496_ = l_Lean_Expr_isAppOf(v_h_u2081_488_, v___x_495_);
if (v___x_496_ == 0)
{
uint8_t v___x_497_; 
v___x_497_ = l_Lean_Expr_isAppOf(v_h_u2082_489_, v___x_495_);
if (v___x_497_ == 0)
{
lean_object* v___y_498_; uint8_t v___y_499_; 
lean_inc_ref(v_h_u2081_488_);
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_infer(v_h_u2081_488_, v_a_490_, v_a_491_, v_a_492_, v_a_493_);
v___y_498_ = _res.v0;
v___y_499_ = _res.v1;
}
if (v___y_499_ == 0)
{
lean_object* v___y_500_; uint8_t v___y_501_; 
lean_inc_ref(v_h_u2082_489_);
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_infer(v_h_u2082_489_, v_a_490_, v_a_491_, v_a_492_, v_a_493_);
v___y_500_ = _res.v0;
v___y_501_ = _res.v1;
}
if (v___y_501_ == 0)
{
lean_object* v___x_502_; lean_object* v___x_503_; uint8_t v___x_504_; 
v___x_502_ = ((lean_object*)(l_Lean_Meta_mkEq___closed__1));
v___x_503_ = lean_unsigned_to_nat(3u);
v___x_504_ = l_Lean_Expr_isAppOfArity(v___y_498_, v___x_502_, v___x_503_);
if (v___x_504_ == 0)
{
lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; 
lean_dec(v___y_500_);
lean_dec_ref(v_h_u2082_489_);
v___x_505_ = ((lean_object*)(l_Lean_Meta_mkEqTransCore___closed__1));
v___x_506_ = ((lean_object*)(l_Lean_Meta_mkEqSymm___closed__4));
v___x_507_ = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg(v_h_u2081_488_, v___y_498_);
v___x_508_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_508_, 0, v___x_506_);
lean_ctor_set(v___x_508_, 1, v___x_507_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v___x_505_, v___x_508_, v_a_490_, v_a_491_, v_a_492_, v_a_493_);
}
else
{
uint8_t v___x_511_; 
v___x_511_ = l_Lean_Expr_isAppOfArity(v___y_500_, v___x_502_, v___x_503_);
if (v___x_511_ == 0)
{
lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; 
lean_dec(v___y_498_);
lean_dec_ref(v_h_u2081_488_);
v___x_512_ = ((lean_object*)(l_Lean_Meta_mkEqTransCore___closed__1));
v___x_513_ = ((lean_object*)(l_Lean_Meta_mkEqSymm___closed__4));
v___x_514_ = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg(v_h_u2082_489_, v___y_500_);
v___x_515_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_515_, 0, v___x_513_);
lean_ctor_set(v___x_515_, 1, v___x_514_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v___x_512_, v___x_515_, v_a_490_, v_a_491_, v_a_492_, v_a_493_);
}
else
{
lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___y_524_; uint8_t v___y_525_; 
v___x_518_ = l_Lean_Expr_appFn_x21(v___y_498_);
v___x_519_ = l_Lean_Expr_appFn_x21(v___x_518_);
v___x_520_ = l_Lean_Expr_appArg_x21(v___x_519_);
lean_dec_ref(v___x_519_);
v___x_521_ = l_Lean_Expr_appArg_x21(v___x_518_);
lean_dec_ref(v___x_518_);
v___x_522_ = l_Lean_Expr_appArg_x21(v___y_498_);
lean_dec(v___y_498_);
v___x_523_ = l_Lean_Expr_appArg_x21(v___y_500_);
lean_dec(v___y_500_);
lean_inc_ref(v___x_520_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___x_520_, v_a_490_, v_a_491_, v_a_492_, v_a_493_);
v___y_524_ = _res.v0;
v___y_525_ = _res.v1;
}
if (v___y_525_ == 0)
{
lean_object* v___x_526_; uint8_t v_tag_527_; 
v___x_526_ = l_Lean_Meta_mkEqTransCore(v___y_524_, v___x_520_, v___x_521_, v___x_522_, v___x_523_, v_h_u2081_488_, v_h_u2082_489_);
v_tag_527_ = 0;
struct lean_results_1 _res = {v___x_526_, v_tag_527_};
return _res;
}
else
{
uint8_t v_tag_528_; 
lean_dec_ref(v___x_523_);
lean_dec_ref(v___x_522_);
lean_dec_ref(v___x_521_);
lean_dec_ref(v___x_520_);
lean_dec_ref(v_h_u2082_489_);
lean_dec_ref(v_h_u2081_488_);
v_tag_528_ = 1;
struct lean_results_1 _res = {v___y_524_, v_tag_528_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_498_);
lean_dec_ref(v_h_u2082_489_);
lean_dec_ref(v_h_u2081_488_);
struct lean_results_1 _res = {v___y_500_, v___y_501_};
return _res;
}
}
else
{
lean_dec_ref(v_h_u2082_489_);
lean_dec_ref(v_h_u2081_488_);
struct lean_results_1 _res = {v___y_498_, v___y_499_};
return _res;
}
}
else
{
uint8_t v_tag_529_; 
lean_dec_ref(v_h_u2082_489_);
v_tag_529_ = 0;
struct lean_results_1 _res = {v_h_u2081_488_, v_tag_529_};
return _res;
}
}
else
{
uint8_t v_tag_530_; 
lean_dec_ref(v_h_u2081_488_);
v_tag_530_ = 0;
struct lean_results_1 _res = {v_h_u2082_489_, v_tag_530_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqTrans___boxed(lean_object* v_h_u2081_531_, lean_object* v_h_u2082_532_, lean_object* v_a_533_, lean_object* v_a_534_, lean_object* v_a_535_, lean_object* v_a_536_, lean_object* v_a_537_){
_start:
{
lean_object* v_res_538_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqTrans(v_h_u2081_531_, v_h_u2082_532_, v_a_533_, v_a_534_, v_a_535_, v_a_536_);
v_res_538_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_538_, 0, _res.v0);
}
lean_dec(v_a_536_);
lean_dec_ref(v_a_535_);
lean_dec(v_a_534_);
lean_dec_ref(v_a_533_);
return v_res_538_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEqTrans_x3f(lean_object* v_h_u2081_x3f_539_, lean_object* v_h_u2082_x3f_540_, lean_object* v_a_541_, lean_object* v_a_542_, lean_object* v_a_543_, lean_object* v_a_544_){
_start:
{
lean_object* v_h_547_; 
if (!lean_is_scalar(v_h_u2081_x3f_539_))
{
if (!lean_is_scalar(v_h_u2082_x3f_540_))
{
lean_object* v_val_553_; lean_object* v_val_554_; lean_object* v___x_556_; uint8_t v_isShared_557_; uint8_t v_isSharedCheck_565_; 
v_val_553_ = lean_ctor_get(v_h_u2081_x3f_539_, 0);
lean_inc(v_val_553_);
lean_dec_ref_known(v_h_u2081_x3f_539_, 1);
v_val_554_ = lean_ctor_get(v_h_u2082_x3f_540_, 0);
v_isSharedCheck_565_ = !lean_is_exclusive(v_h_u2082_x3f_540_);
if (v_isSharedCheck_565_ == 0)
{
v___x_556_ = v_h_u2082_x3f_540_;
v_isShared_557_ = v_isSharedCheck_565_;
goto v_resetjp_555_;
}
else
{
lean_inc(v_val_554_);
lean_dec(v_h_u2082_x3f_540_);
v___x_556_ = lean_box(0);
v_isShared_557_ = v_isSharedCheck_565_;
goto v_resetjp_555_;
}
v_resetjp_555_:
{
lean_object* v___y_558_; uint8_t v___y_559_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqTrans(v_val_553_, v_val_554_, v_a_541_, v_a_542_, v_a_543_, v_a_544_);
v___y_558_ = _res.v0;
v___y_559_ = _res.v1;
}
if (v___y_559_ == 0)
{
lean_object* v___x_561_; 
if (v_isShared_557_ == 0)
{
lean_ctor_set(v___x_556_, 0, v___y_558_);
v___x_561_ = v___x_556_;
goto v_reusejp_560_;
}
else
{
lean_object* v_reuseFailAlloc_563_; 
v_reuseFailAlloc_563_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_563_, 0, v___y_558_);
v___x_561_ = v_reuseFailAlloc_563_;
goto v_reusejp_560_;
}
v_reusejp_560_:
{
uint8_t v_tag_562_; 
v_tag_562_ = 0;
struct lean_results_1 _res = {v___x_561_, v_tag_562_};
return _res;
}
}
else
{
uint8_t v_tag_564_; 
lean_del_object(v___x_556_);
v_tag_564_ = 1;
struct lean_results_1 _res = {v___y_558_, v_tag_564_};
return _res;
}
}
}
else
{
lean_object* v_val_552_; 
v_val_552_ = lean_ctor_get(v_h_u2081_x3f_539_, 0);
lean_inc(v_val_552_);
lean_dec_ref_known(v_h_u2081_x3f_539_, 1);
v_h_547_ = v_val_552_;
goto v___jp_546_;
}
}
else
{
if (!lean_is_scalar(v_h_u2082_x3f_540_))
{
lean_object* v_val_551_; 
v_val_551_ = lean_ctor_get(v_h_u2082_x3f_540_, 0);
lean_inc(v_val_551_);
lean_dec_ref_known(v_h_u2082_x3f_540_, 1);
v_h_547_ = v_val_551_;
goto v___jp_546_;
}
else
{
uint8_t v_tag_550_; 
v_tag_550_ = 0;
struct lean_results_1 _res = {v_h_u2082_x3f_540_, v_tag_550_};
return _res;
}
}
v___jp_546_:
{
lean_object* v___x_548_; uint8_t v_tag_549_; 
v___x_548_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_548_, 0, v_h_547_);
v_tag_549_ = 0;
struct lean_results_1 _res = {v___x_548_, v_tag_549_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqTrans_x3f___boxed(lean_object* v_h_u2081_x3f_566_, lean_object* v_h_u2082_x3f_567_, lean_object* v_a_568_, lean_object* v_a_569_, lean_object* v_a_570_, lean_object* v_a_571_, lean_object* v_a_572_){
_start:
{
lean_object* v_res_573_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqTrans_x3f(v_h_u2081_x3f_566_, v_h_u2082_x3f_567_, v_a_568_, v_a_569_, v_a_570_, v_a_571_);
v_res_573_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_573_, 0, _res.v0);
}
lean_dec(v_a_571_);
lean_dec_ref(v_a_570_);
lean_dec(v_a_569_);
lean_dec_ref(v_a_568_);
return v_res_573_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkHEqSymm(lean_object* v_h_582_, lean_object* v_a_583_, lean_object* v_a_584_, lean_object* v_a_585_, lean_object* v_a_586_){
_start:
{
lean_object* v___x_588_; uint8_t v___x_589_; 
v___x_588_ = ((lean_object*)(l_Lean_Meta_mkHEqRefl___closed__0));
v___x_589_ = l_Lean_Expr_isAppOf(v_h_582_, v___x_588_);
if (v___x_589_ == 0)
{
lean_object* v___y_590_; uint8_t v___y_591_; 
lean_inc_ref(v_h_582_);
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_infer(v_h_582_, v_a_583_, v_a_584_, v_a_585_, v_a_586_);
v___y_590_ = _res.v0;
v___y_591_ = _res.v1;
}
if (v___y_591_ == 0)
{
lean_object* v___x_592_; lean_object* v___x_593_; uint8_t v___x_594_; 
v___x_592_ = ((lean_object*)(l_Lean_Meta_mkHEq___closed__1));
v___x_593_ = lean_unsigned_to_nat(4u);
v___x_594_ = l_Lean_Expr_isAppOfArity(v___y_590_, v___x_592_, v___x_593_);
if (v___x_594_ == 0)
{
lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; 
v___x_595_ = ((lean_object*)(l_Lean_Meta_mkHEqSymm___closed__0));
v___x_596_ = ((lean_object*)(l_Lean_Meta_mkHEqSymm___closed__3));
v___x_597_ = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg(v_h_582_, v___y_590_);
v___x_598_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_598_, 0, v___x_596_);
lean_ctor_set(v___x_598_, 1, v___x_597_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v___x_595_, v___x_598_, v_a_583_, v_a_584_, v_a_585_, v_a_586_);
}
else
{
lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___y_608_; uint8_t v___y_609_; 
v___x_601_ = l_Lean_Expr_appFn_x21(v___y_590_);
v___x_602_ = l_Lean_Expr_appFn_x21(v___x_601_);
v___x_603_ = l_Lean_Expr_appFn_x21(v___x_602_);
v___x_604_ = l_Lean_Expr_appArg_x21(v___x_603_);
lean_dec_ref(v___x_603_);
v___x_605_ = l_Lean_Expr_appArg_x21(v___x_602_);
lean_dec_ref(v___x_602_);
v___x_606_ = l_Lean_Expr_appArg_x21(v___x_601_);
lean_dec_ref(v___x_601_);
v___x_607_ = l_Lean_Expr_appArg_x21(v___y_590_);
lean_dec(v___y_590_);
lean_inc_ref(v___x_604_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___x_604_, v_a_583_, v_a_584_, v_a_585_, v_a_586_);
v___y_608_ = _res.v0;
v___y_609_ = _res.v1;
}
if (v___y_609_ == 0)
{
lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; uint8_t v_tag_615_; 
v___x_610_ = ((lean_object*)(l_Lean_Meta_mkHEqSymm___closed__0));
v___x_611_ = lean_box(0);
v___x_612_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_612_, 0, v___y_608_);
lean_ctor_set(v___x_612_, 1, v___x_611_);
v___x_613_ = l_Lean_mkConst(v___x_610_, v___x_612_);
v___x_614_ = l_Lean_mkApp5(v___x_613_, v___x_604_, v___x_606_, v___x_605_, v___x_607_, v_h_582_);
v_tag_615_ = 0;
struct lean_results_1 _res = {v___x_614_, v_tag_615_};
return _res;
}
else
{
uint8_t v_tag_616_; 
lean_dec_ref(v___x_607_);
lean_dec_ref(v___x_606_);
lean_dec_ref(v___x_605_);
lean_dec_ref(v___x_604_);
lean_dec_ref(v_h_582_);
v_tag_616_ = 1;
struct lean_results_1 _res = {v___y_608_, v_tag_616_};
return _res;
}
}
}
else
{
lean_dec_ref(v_h_582_);
struct lean_results_1 _res = {v___y_590_, v___y_591_};
return _res;
}
}
else
{
uint8_t v_tag_617_; 
v_tag_617_ = 0;
struct lean_results_1 _res = {v_h_582_, v_tag_617_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkHEqSymm___boxed(lean_object* v_h_618_, lean_object* v_a_619_, lean_object* v_a_620_, lean_object* v_a_621_, lean_object* v_a_622_, lean_object* v_a_623_){
_start:
{
lean_object* v_res_624_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkHEqSymm(v_h_618_, v_a_619_, v_a_620_, v_a_621_, v_a_622_);
v_res_624_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_624_, 0, _res.v0);
}
lean_dec(v_a_622_);
lean_dec_ref(v_a_621_);
lean_dec(v_a_620_);
lean_dec_ref(v_a_619_);
return v_res_624_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkHEqTrans(lean_object* v_h_u2081_628_, lean_object* v_h_u2082_629_, lean_object* v_a_630_, lean_object* v_a_631_, lean_object* v_a_632_, lean_object* v_a_633_){
_start:
{
lean_object* v___x_635_; uint8_t v___x_636_; 
v___x_635_ = ((lean_object*)(l_Lean_Meta_mkHEqRefl___closed__0));
v___x_636_ = l_Lean_Expr_isAppOf(v_h_u2081_628_, v___x_635_);
if (v___x_636_ == 0)
{
uint8_t v___x_637_; 
v___x_637_ = l_Lean_Expr_isAppOf(v_h_u2082_629_, v___x_635_);
if (v___x_637_ == 0)
{
lean_object* v___y_638_; uint8_t v___y_639_; 
lean_inc_ref(v_h_u2081_628_);
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_infer(v_h_u2081_628_, v_a_630_, v_a_631_, v_a_632_, v_a_633_);
v___y_638_ = _res.v0;
v___y_639_ = _res.v1;
}
if (v___y_639_ == 0)
{
lean_object* v___y_640_; uint8_t v___y_641_; 
lean_inc_ref(v_h_u2082_629_);
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_infer(v_h_u2082_629_, v_a_630_, v_a_631_, v_a_632_, v_a_633_);
v___y_640_ = _res.v0;
v___y_641_ = _res.v1;
}
if (v___y_641_ == 0)
{
lean_object* v___x_642_; lean_object* v___x_643_; uint8_t v___x_644_; 
v___x_642_ = ((lean_object*)(l_Lean_Meta_mkHEq___closed__1));
v___x_643_ = lean_unsigned_to_nat(4u);
v___x_644_ = l_Lean_Expr_isAppOfArity(v___y_638_, v___x_642_, v___x_643_);
if (v___x_644_ == 0)
{
lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; 
lean_dec(v___y_640_);
lean_dec_ref(v_h_u2082_629_);
v___x_645_ = ((lean_object*)(l_Lean_Meta_mkHEqTrans___closed__0));
v___x_646_ = ((lean_object*)(l_Lean_Meta_mkHEqSymm___closed__3));
v___x_647_ = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg(v_h_u2081_628_, v___y_638_);
v___x_648_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_648_, 0, v___x_646_);
lean_ctor_set(v___x_648_, 1, v___x_647_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v___x_645_, v___x_648_, v_a_630_, v_a_631_, v_a_632_, v_a_633_);
}
else
{
uint8_t v___x_651_; 
v___x_651_ = l_Lean_Expr_isAppOfArity(v___y_640_, v___x_642_, v___x_643_);
if (v___x_651_ == 0)
{
lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; 
lean_dec(v___y_638_);
lean_dec_ref(v_h_u2081_628_);
v___x_652_ = ((lean_object*)(l_Lean_Meta_mkHEqTrans___closed__0));
v___x_653_ = ((lean_object*)(l_Lean_Meta_mkHEqSymm___closed__3));
v___x_654_ = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg(v_h_u2082_629_, v___y_640_);
v___x_655_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_655_, 0, v___x_653_);
lean_ctor_set(v___x_655_, 1, v___x_654_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v___x_652_, v___x_655_, v_a_630_, v_a_631_, v_a_632_, v_a_633_);
}
else
{
lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___y_668_; uint8_t v___y_669_; 
v___x_658_ = l_Lean_Expr_appFn_x21(v___y_638_);
v___x_659_ = l_Lean_Expr_appFn_x21(v___x_658_);
v___x_660_ = l_Lean_Expr_appFn_x21(v___x_659_);
v___x_661_ = l_Lean_Expr_appArg_x21(v___x_660_);
lean_dec_ref(v___x_660_);
v___x_662_ = l_Lean_Expr_appArg_x21(v___x_659_);
lean_dec_ref(v___x_659_);
v___x_663_ = l_Lean_Expr_appArg_x21(v___x_658_);
lean_dec_ref(v___x_658_);
v___x_664_ = l_Lean_Expr_appArg_x21(v___y_638_);
lean_dec(v___y_638_);
v___x_665_ = l_Lean_Expr_appFn_x21(v___y_640_);
v___x_666_ = l_Lean_Expr_appArg_x21(v___x_665_);
lean_dec_ref(v___x_665_);
v___x_667_ = l_Lean_Expr_appArg_x21(v___y_640_);
lean_dec(v___y_640_);
lean_inc_ref(v___x_661_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___x_661_, v_a_630_, v_a_631_, v_a_632_, v_a_633_);
v___y_668_ = _res.v0;
v___y_669_ = _res.v1;
}
if (v___y_669_ == 0)
{
lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; uint8_t v_tag_675_; 
v___x_670_ = ((lean_object*)(l_Lean_Meta_mkHEqTrans___closed__0));
v___x_671_ = lean_box(0);
v___x_672_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_672_, 0, v___y_668_);
lean_ctor_set(v___x_672_, 1, v___x_671_);
v___x_673_ = l_Lean_mkConst(v___x_670_, v___x_672_);
v___x_674_ = l_Lean_mkApp8(v___x_673_, v___x_661_, v___x_663_, v___x_666_, v___x_662_, v___x_664_, v___x_667_, v_h_u2081_628_, v_h_u2082_629_);
v_tag_675_ = 0;
struct lean_results_1 _res = {v___x_674_, v_tag_675_};
return _res;
}
else
{
uint8_t v_tag_676_; 
lean_dec_ref(v___x_667_);
lean_dec_ref(v___x_666_);
lean_dec_ref(v___x_664_);
lean_dec_ref(v___x_663_);
lean_dec_ref(v___x_662_);
lean_dec_ref(v___x_661_);
lean_dec_ref(v_h_u2082_629_);
lean_dec_ref(v_h_u2081_628_);
v_tag_676_ = 1;
struct lean_results_1 _res = {v___y_668_, v_tag_676_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_638_);
lean_dec_ref(v_h_u2082_629_);
lean_dec_ref(v_h_u2081_628_);
struct lean_results_1 _res = {v___y_640_, v___y_641_};
return _res;
}
}
else
{
lean_dec_ref(v_h_u2082_629_);
lean_dec_ref(v_h_u2081_628_);
struct lean_results_1 _res = {v___y_638_, v___y_639_};
return _res;
}
}
else
{
uint8_t v_tag_677_; 
lean_dec_ref(v_h_u2082_629_);
v_tag_677_ = 0;
struct lean_results_1 _res = {v_h_u2081_628_, v_tag_677_};
return _res;
}
}
else
{
uint8_t v_tag_678_; 
lean_dec_ref(v_h_u2081_628_);
v_tag_678_ = 0;
struct lean_results_1 _res = {v_h_u2082_629_, v_tag_678_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkHEqTrans___boxed(lean_object* v_h_u2081_679_, lean_object* v_h_u2082_680_, lean_object* v_a_681_, lean_object* v_a_682_, lean_object* v_a_683_, lean_object* v_a_684_, lean_object* v_a_685_){
_start:
{
lean_object* v_res_686_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkHEqTrans(v_h_u2081_679_, v_h_u2082_680_, v_a_681_, v_a_682_, v_a_683_, v_a_684_);
v_res_686_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_686_, 0, _res.v0);
}
lean_dec(v_a_684_);
lean_dec_ref(v_a_683_);
lean_dec(v_a_682_);
lean_dec_ref(v_a_681_);
return v_res_686_;
}
}
static lean_object* _init_l_Lean_Meta_mkEqOfHEq___closed__2(void){
_start:
{
lean_object* v___x_690_; lean_object* v___x_691_; 
v___x_690_ = ((lean_object*)(l_Lean_Meta_mkHEqSymm___closed__1));
v___x_691_ = l_Lean_stringToMessageData(v___x_690_);
return v___x_691_;
}
}
static lean_object* _init_l_Lean_Meta_mkEqOfHEq___closed__4(void){
_start:
{
lean_object* v___x_693_; lean_object* v___x_694_; 
v___x_693_ = ((lean_object*)(l_Lean_Meta_mkEqOfHEq___closed__3));
v___x_694_ = l_Lean_stringToMessageData(v___x_693_);
return v___x_694_;
}
}
static lean_object* _init_l_Lean_Meta_mkEqOfHEq___closed__6(void){
_start:
{
lean_object* v___x_696_; lean_object* v___x_697_; 
v___x_696_ = ((lean_object*)(l_Lean_Meta_mkEqOfHEq___closed__5));
v___x_697_ = l_Lean_stringToMessageData(v___x_696_);
return v___x_697_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEqOfHEq(lean_object* v_h_698_, uint8_t v_check_699_, lean_object* v_a_700_, lean_object* v_a_701_, lean_object* v_a_702_, lean_object* v_a_703_){
_start:
{
lean_object* v___y_705_; uint8_t v___y_706_; 
lean_inc_ref(v_h_698_);
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_infer(v_h_698_, v_a_700_, v_a_701_, v_a_702_, v_a_703_);
v___y_705_ = _res.v0;
v___y_706_ = _res.v1;
}
if (v___y_706_ == 0)
{
lean_object* v___x_707_; lean_object* v___x_708_; uint8_t v___x_709_; 
v___x_707_ = ((lean_object*)(l_Lean_Meta_mkHEq___closed__1));
v___x_708_ = lean_unsigned_to_nat(4u);
v___x_709_ = l_Lean_Expr_isAppOfArity(v___y_705_, v___x_707_, v___x_708_);
if (v___x_709_ == 0)
{
lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; 
lean_dec(v___y_705_);
v___x_710_ = ((lean_object*)(l_Lean_Meta_mkEqOfHEq___closed__1));
v___x_711_ = lean_obj_once(&l_Lean_Meta_mkEqOfHEq___closed__2, &l_Lean_Meta_mkEqOfHEq___closed__2_once, _init_l_Lean_Meta_mkEqOfHEq___closed__2);
v___x_712_ = l_Lean_indentExpr(v_h_698_);
v___x_713_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_713_, 0, v___x_711_);
lean_ctor_set(v___x_713_, 1, v___x_712_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v___x_710_, v___x_713_, v_a_700_, v_a_701_, v_a_702_, v_a_703_);
}
else
{
lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___y_723_; lean_object* v___y_724_; lean_object* v___y_725_; lean_object* v___y_726_; 
v___x_716_ = l_Lean_Expr_appFn_x21(v___y_705_);
v___x_717_ = l_Lean_Expr_appFn_x21(v___x_716_);
v___x_718_ = l_Lean_Expr_appFn_x21(v___x_717_);
v___x_719_ = l_Lean_Expr_appArg_x21(v___x_718_);
lean_dec_ref(v___x_718_);
v___x_720_ = l_Lean_Expr_appArg_x21(v___x_717_);
lean_dec_ref(v___x_717_);
v___x_721_ = l_Lean_Expr_appArg_x21(v___y_705_);
lean_dec(v___y_705_);
if (v_check_699_ == 0)
{
lean_dec_ref(v___x_716_);
v___y_723_ = v_a_700_;
v___y_724_ = v_a_701_;
v___y_725_ = v_a_702_;
v___y_726_ = v_a_703_;
goto v___jp_722_;
}
else
{
lean_object* v___x_736_; lean_object* v___y_737_; uint8_t v___y_738_; 
v___x_736_ = l_Lean_Expr_appArg_x21(v___x_716_);
lean_dec_ref(v___x_716_);
lean_inc_ref(v___x_736_);
lean_inc_ref(v___x_719_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___x_719_, v___x_736_, v_a_700_, v_a_701_, v_a_702_, v_a_703_);
v___y_737_ = _res.v0;
v___y_738_ = _res.v1;
}
if (v___y_738_ == 0)
{
uint8_t v___x_739_; 
v___x_739_ = lean_unbox(v___y_737_);
lean_dec(v___y_737_);
if (v___x_739_ == 0)
{
lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___y_748_; uint8_t v___y_749_; uint8_t v_tag_750_; 
lean_dec_ref(v___x_721_);
lean_dec_ref(v___x_720_);
lean_dec_ref(v_h_698_);
v___x_740_ = ((lean_object*)(l_Lean_Meta_mkEqOfHEq___closed__1));
v___x_741_ = lean_obj_once(&l_Lean_Meta_mkEqOfHEq___closed__4, &l_Lean_Meta_mkEqOfHEq___closed__4_once, _init_l_Lean_Meta_mkEqOfHEq___closed__4);
v___x_742_ = l_Lean_indentExpr(v___x_719_);
v___x_743_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_743_, 0, v___x_741_);
lean_ctor_set(v___x_743_, 1, v___x_742_);
v___x_744_ = lean_obj_once(&l_Lean_Meta_mkEqOfHEq___closed__6, &l_Lean_Meta_mkEqOfHEq___closed__6_once, _init_l_Lean_Meta_mkEqOfHEq___closed__6);
v___x_745_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_745_, 0, v___x_743_);
lean_ctor_set(v___x_745_, 1, v___x_744_);
v___x_746_ = l_Lean_indentExpr(v___x_736_);
v___x_747_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_747_, 0, v___x_745_);
lean_ctor_set(v___x_747_, 1, v___x_746_);
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v___x_740_, v___x_747_, v_a_700_, v_a_701_, v_a_702_, v_a_703_);
v___y_748_ = _res.v0;
v___y_749_ = _res.v1;
}
v_tag_750_ = 1;
struct lean_results_1 _res = {v___y_748_, v_tag_750_};
return _res;
}
else
{
lean_dec_ref(v___x_736_);
v___y_723_ = v_a_700_;
v___y_724_ = v_a_701_;
v___y_725_ = v_a_702_;
v___y_726_ = v_a_703_;
goto v___jp_722_;
}
}
else
{
uint8_t v_tag_751_; 
lean_dec_ref(v___x_736_);
lean_dec_ref(v___x_721_);
lean_dec_ref(v___x_720_);
lean_dec_ref(v___x_719_);
lean_dec_ref(v_h_698_);
v_tag_751_ = 1;
struct lean_results_1 _res = {v___y_737_, v_tag_751_};
return _res;
}
}
v___jp_722_:
{
lean_object* v___y_727_; uint8_t v___y_728_; 
lean_inc_ref(v___x_719_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___x_719_, v___y_723_, v___y_724_, v___y_725_, v___y_726_);
v___y_727_ = _res.v0;
v___y_728_ = _res.v1;
}
if (v___y_728_ == 0)
{
lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; uint8_t v_tag_734_; 
v___x_729_ = ((lean_object*)(l_Lean_Meta_mkEqOfHEq___closed__1));
v___x_730_ = lean_box(0);
v___x_731_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_731_, 0, v___y_727_);
lean_ctor_set(v___x_731_, 1, v___x_730_);
v___x_732_ = l_Lean_mkConst(v___x_729_, v___x_731_);
v___x_733_ = l_Lean_mkApp4(v___x_732_, v___x_719_, v___x_720_, v___x_721_, v_h_698_);
v_tag_734_ = 0;
struct lean_results_1 _res = {v___x_733_, v_tag_734_};
return _res;
}
else
{
uint8_t v_tag_735_; 
lean_dec_ref(v___x_721_);
lean_dec_ref(v___x_720_);
lean_dec_ref(v___x_719_);
lean_dec_ref(v_h_698_);
v_tag_735_ = 1;
struct lean_results_1 _res = {v___y_727_, v_tag_735_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_h_698_);
struct lean_results_1 _res = {v___y_705_, v___y_706_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqOfHEq___boxed(lean_object* v_h_752_, lean_object* v_check_753_, lean_object* v_a_754_, lean_object* v_a_755_, lean_object* v_a_756_, lean_object* v_a_757_, lean_object* v_a_758_){
_start:
{
uint8_t v_check_boxed_759_; lean_object* v_res_760_; 
v_check_boxed_759_ = lean_unbox(v_check_753_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqOfHEq(v_h_752_, v_check_boxed_759_, v_a_754_, v_a_755_, v_a_756_, v_a_757_);
v_res_760_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_760_, 0, _res.v0);
}
lean_dec(v_a_757_);
lean_dec_ref(v_a_756_);
lean_dec(v_a_755_);
lean_dec_ref(v_a_754_);
return v_res_760_;
}
}
static lean_object* _init_l_Lean_Meta_mkHEqOfEq___closed__2(void){
_start:
{
lean_object* v___x_764_; lean_object* v___x_765_; 
v___x_764_ = ((lean_object*)(l_Lean_Meta_mkEqSymm___closed__2));
v___x_765_ = l_Lean_stringToMessageData(v___x_764_);
return v___x_765_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkHEqOfEq(lean_object* v_h_766_, lean_object* v_a_767_, lean_object* v_a_768_, lean_object* v_a_769_, lean_object* v_a_770_){
_start:
{
lean_object* v___y_772_; uint8_t v___y_773_; 
lean_inc_ref(v_h_766_);
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_infer(v_h_766_, v_a_767_, v_a_768_, v_a_769_, v_a_770_);
v___y_772_ = _res.v0;
v___y_773_ = _res.v1;
}
if (v___y_773_ == 0)
{
lean_object* v___x_774_; lean_object* v___x_775_; uint8_t v___x_776_; 
v___x_774_ = ((lean_object*)(l_Lean_Meta_mkEq___closed__1));
v___x_775_ = lean_unsigned_to_nat(3u);
v___x_776_ = l_Lean_Expr_isAppOfArity(v___y_772_, v___x_774_, v___x_775_);
if (v___x_776_ == 0)
{
lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; 
lean_dec(v___y_772_);
v___x_777_ = ((lean_object*)(l_Lean_Meta_mkHEqOfEq___closed__1));
v___x_778_ = lean_obj_once(&l_Lean_Meta_mkHEqOfEq___closed__2, &l_Lean_Meta_mkHEqOfEq___closed__2_once, _init_l_Lean_Meta_mkHEqOfEq___closed__2);
v___x_779_ = l_Lean_indentExpr(v_h_766_);
v___x_780_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_780_, 0, v___x_778_);
lean_ctor_set(v___x_780_, 1, v___x_779_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v___x_777_, v___x_780_, v_a_767_, v_a_768_, v_a_769_, v_a_770_);
}
else
{
lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___y_788_; uint8_t v___y_789_; 
v___x_783_ = l_Lean_Expr_appFn_x21(v___y_772_);
v___x_784_ = l_Lean_Expr_appFn_x21(v___x_783_);
v___x_785_ = l_Lean_Expr_appArg_x21(v___x_784_);
lean_dec_ref(v___x_784_);
v___x_786_ = l_Lean_Expr_appArg_x21(v___x_783_);
lean_dec_ref(v___x_783_);
v___x_787_ = l_Lean_Expr_appArg_x21(v___y_772_);
lean_dec(v___y_772_);
lean_inc_ref(v___x_785_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___x_785_, v_a_767_, v_a_768_, v_a_769_, v_a_770_);
v___y_788_ = _res.v0;
v___y_789_ = _res.v1;
}
if (v___y_789_ == 0)
{
lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; uint8_t v_tag_795_; 
v___x_790_ = ((lean_object*)(l_Lean_Meta_mkHEqOfEq___closed__1));
v___x_791_ = lean_box(0);
v___x_792_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_792_, 0, v___y_788_);
lean_ctor_set(v___x_792_, 1, v___x_791_);
v___x_793_ = l_Lean_mkConst(v___x_790_, v___x_792_);
v___x_794_ = l_Lean_mkApp4(v___x_793_, v___x_785_, v___x_786_, v___x_787_, v_h_766_);
v_tag_795_ = 0;
struct lean_results_1 _res = {v___x_794_, v_tag_795_};
return _res;
}
else
{
uint8_t v_tag_796_; 
lean_dec_ref(v___x_787_);
lean_dec_ref(v___x_786_);
lean_dec_ref(v___x_785_);
lean_dec_ref(v_h_766_);
v_tag_796_ = 1;
struct lean_results_1 _res = {v___y_788_, v_tag_796_};
return _res;
}
}
}
else
{
lean_dec_ref(v_h_766_);
struct lean_results_1 _res = {v___y_772_, v___y_773_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkHEqOfEq___boxed(lean_object* v_h_797_, lean_object* v_a_798_, lean_object* v_a_799_, lean_object* v_a_800_, lean_object* v_a_801_, lean_object* v_a_802_){
_start:
{
lean_object* v_res_803_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkHEqOfEq(v_h_797_, v_a_798_, v_a_799_, v_a_800_, v_a_801_);
v_res_803_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_803_, 0, _res.v0);
}
lean_dec(v_a_801_);
lean_dec_ref(v_a_800_);
lean_dec(v_a_799_);
lean_dec_ref(v_a_798_);
return v_res_803_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isRefl_x3f(lean_object* v_e_804_){
_start:
{
lean_object* v___x_805_; lean_object* v___x_806_; uint8_t v___x_807_; 
v___x_805_ = ((lean_object*)(l_Lean_Meta_mkEqRefl___closed__1));
v___x_806_ = lean_unsigned_to_nat(2u);
v___x_807_ = l_Lean_Expr_isAppOfArity(v_e_804_, v___x_805_, v___x_806_);
if (v___x_807_ == 0)
{
lean_object* v___x_808_; 
v___x_808_ = lean_box(0);
return v___x_808_;
}
else
{
lean_object* v___x_809_; lean_object* v___x_810_; 
v___x_809_ = l_Lean_Expr_appArg_x21(v_e_804_);
v___x_810_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_810_, 0, v___x_809_);
return v___x_810_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isRefl_x3f___boxed(lean_object* v_e_811_){
_start:
{
lean_object* v_res_812_; 
v_res_812_ = l_Lean_Meta_isRefl_x3f(v_e_811_);
lean_dec_ref(v_e_811_);
return v_res_812_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_congrArg_x3f_spec__0(lean_object* v_msg_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_){
_start:
{
lean_object* v___f_820_; lean_object* v___x_606__overap_821_; lean_object* v___x_822_; 
v___f_820_ = ((lean_object*)(l_panic___at___00Lean_Meta_congrArg_x3f_spec__0___closed__0));
v___x_606__overap_821_ = lean_panic_fn_borrowed(v___f_820_, v_msg_814_);
lean_inc(v___y_818_);
lean_inc_ref(v___y_817_);
lean_inc(v___y_816_);
lean_inc_ref(v___y_815_);
v___x_822_ = lean_apply_5(v___x_606__overap_821_, v___y_815_, v___y_816_, v___y_817_, v___y_818_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_822_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_822_);
lean_dec_ref(v___x_822_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_congrArg_x3f_spec__0___boxed(lean_object* v_msg_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_){
_start:
{
lean_object* v_res_829_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_congrArg_x3f_spec__0(v_msg_823_, v___y_824_, v___y_825_, v___y_826_, v___y_827_);
v_res_829_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_829_, 0, _res.v0);
}
lean_dec(v___y_827_);
lean_dec_ref(v___y_826_);
lean_dec(v___y_825_);
lean_dec_ref(v___y_824_);
return v_res_829_;
}
}
static lean_object* _init_l_Lean_Meta_congrArg_x3f___closed__3(void){
_start:
{
lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; 
v___x_833_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__2));
v___x_834_ = lean_unsigned_to_nat(48u);
v___x_835_ = lean_unsigned_to_nat(212u);
v___x_836_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__1));
v___x_837_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__0));
v___x_838_ = l_mkPanicMessageWithDecl(v___x_837_, v___x_836_, v___x_835_, v___x_834_, v___x_833_);
return v___x_838_;
}
}
static lean_object* _init_l_Lean_Meta_congrArg_x3f___closed__6(void){
_start:
{
lean_object* v___x_842_; lean_object* v___x_843_; 
v___x_842_ = lean_unsigned_to_nat(0u);
v___x_843_ = l_Lean_Expr_bvar___override(v___x_842_);
return v___x_843_;
}
}
static lean_object* _init_l_Lean_Meta_congrArg_x3f___closed__7(void){
_start:
{
lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; 
v___x_844_ = lean_obj_once(&l_Lean_Meta_congrArg_x3f___closed__6, &l_Lean_Meta_congrArg_x3f___closed__6_once, _init_l_Lean_Meta_congrArg_x3f___closed__6);
v___x_845_ = lean_unsigned_to_nat(1u);
v___x_846_ = lean_mk_empty_array_with_capacity(v___x_845_);
v___x_847_ = lean_array_push(v___x_846_, v___x_844_);
return v___x_847_;
}
}
static lean_object* _init_l_Lean_Meta_congrArg_x3f___closed__15(void){
_start:
{
lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; 
v___x_859_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__2));
v___x_860_ = lean_unsigned_to_nat(49u);
v___x_861_ = lean_unsigned_to_nat(209u);
v___x_862_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__1));
v___x_863_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__0));
v___x_864_ = l_mkPanicMessageWithDecl(v___x_863_, v___x_862_, v___x_861_, v___x_860_, v___x_859_);
return v___x_864_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_congrArg_x3f(lean_object* v_e_865_, lean_object* v_a_866_, lean_object* v_a_867_, lean_object* v_a_868_, lean_object* v_a_869_){
_start:
{
lean_object* v___y_875_; lean_object* v___y_876_; lean_object* v___y_877_; lean_object* v___y_878_; lean_object* v___y_879_; lean_object* v___y_880_; lean_object* v___y_909_; lean_object* v___y_910_; lean_object* v___y_911_; lean_object* v___y_912_; lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___y_923_; uint8_t v___x_940_; 
v___x_920_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__14));
v___x_921_ = lean_unsigned_to_nat(6u);
v___x_940_ = l_Lean_Expr_isAppOfArity(v_e_865_, v___x_920_, v___x_921_);
if (v___x_940_ == 0)
{
v___y_909_ = v_a_866_;
v___y_910_ = v_a_867_;
v___y_911_ = v_a_868_;
v___y_912_ = v_a_869_;
goto v___jp_908_;
}
else
{
uint8_t v___x_941_; 
v___x_941_ = l_Lean_Expr_isApp(v_e_865_);
if (v___x_941_ == 0)
{
lean_object* v___x_942_; 
v___x_942_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__12));
v___y_923_ = v___x_942_;
goto v___jp_922_;
}
else
{
lean_object* v___x_943_; lean_object* v___x_944_; 
v___x_943_ = l_Lean_Expr_getAppNumArgs(v_e_865_);
v___x_944_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_943_, v_e_865_);
lean_dec(v___x_943_);
v___y_923_ = v___x_944_;
goto v___jp_922_;
}
}
v___jp_871_:
{
lean_object* v___x_872_; uint8_t v_tag_873_; 
v___x_872_ = lean_box(0);
v_tag_873_ = 0;
struct lean_results_1 _res = {v___x_872_, v_tag_873_};
return _res;
}
v___jp_874_:
{
lean_object* v___x_881_; uint8_t v___x_882_; 
v___x_881_ = lean_array_get_size(v___y_880_);
v___x_882_ = lean_nat_dec_eq(v___x_881_, v___y_875_);
lean_dec(v___y_875_);
if (v___x_882_ == 0)
{
lean_object* v___x_883_; lean_object* v___y_884_; uint8_t v___y_885_; 
lean_dec_ref(v___y_880_);
v___x_883_ = lean_obj_once(&l_Lean_Meta_congrArg_x3f___closed__3, &l_Lean_Meta_congrArg_x3f___closed__3_once, _init_l_Lean_Meta_congrArg_x3f___closed__3);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_congrArg_x3f_spec__0(v___x_883_, v___y_879_, v___y_878_, v___y_876_, v___y_877_);
v___y_884_ = _res.v0;
v___y_885_ = _res.v1;
}
if (v___y_885_ == 0)
{
lean_dec(v___y_884_);
goto v___jp_871_;
}
else
{
uint8_t v_tag_886_; 
v_tag_886_ = 1;
struct lean_results_1 _res = {v___y_884_, v_tag_886_};
return _res;
}
}
else
{
lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; uint8_t v___x_899_; lean_object* v_00_u03b1_x27_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v_f_x27_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; uint8_t v_tag_907_; 
v___x_887_ = lean_unsigned_to_nat(0u);
v___x_888_ = lean_array_fget(v___y_880_, v___x_887_);
v___x_889_ = lean_unsigned_to_nat(1u);
v___x_890_ = lean_array_fget(v___y_880_, v___x_889_);
v___x_891_ = lean_unsigned_to_nat(4u);
v___x_892_ = lean_array_fget(v___y_880_, v___x_891_);
v___x_893_ = lean_unsigned_to_nat(5u);
v___x_894_ = lean_array_fget(v___y_880_, v___x_893_);
lean_dec_ref(v___y_880_);
v___x_895_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__5));
v___x_896_ = lean_obj_once(&l_Lean_Meta_congrArg_x3f___closed__6, &l_Lean_Meta_congrArg_x3f___closed__6_once, _init_l_Lean_Meta_congrArg_x3f___closed__6);
v___x_897_ = lean_obj_once(&l_Lean_Meta_congrArg_x3f___closed__7, &l_Lean_Meta_congrArg_x3f___closed__7_once, _init_l_Lean_Meta_congrArg_x3f___closed__7);
v___x_898_ = l_Lean_Expr_beta(v___x_890_, v___x_897_);
v___x_899_ = 0;
v_00_u03b1_x27_900_ = l_Lean_Expr_forallE___override(v___x_895_, v___x_888_, v___x_898_, v___x_899_);
v___x_901_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__9));
v___x_902_ = l_Lean_Expr_app___override(v___x_896_, v___x_894_);
lean_inc_ref(v_00_u03b1_x27_900_);
v_f_x27_903_ = l_Lean_Expr_lam___override(v___x_901_, v_00_u03b1_x27_900_, v___x_902_, v___x_899_);
v___x_904_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_904_, 0, v_f_x27_903_);
lean_ctor_set(v___x_904_, 1, v___x_892_);
v___x_905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_905_, 0, v_00_u03b1_x27_900_);
lean_ctor_set(v___x_905_, 1, v___x_904_);
v___x_906_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_906_, 0, v___x_905_);
v_tag_907_ = 0;
struct lean_results_1 _res = {v___x_906_, v_tag_907_};
return _res;
}
}
v___jp_908_:
{
lean_object* v___x_913_; lean_object* v___x_914_; uint8_t v___x_915_; 
v___x_913_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__11));
v___x_914_ = lean_unsigned_to_nat(6u);
v___x_915_ = l_Lean_Expr_isAppOfArity(v_e_865_, v___x_913_, v___x_914_);
if (v___x_915_ == 0)
{
goto v___jp_871_;
}
else
{
uint8_t v___x_916_; 
v___x_916_ = l_Lean_Expr_isApp(v_e_865_);
if (v___x_916_ == 0)
{
lean_object* v___x_917_; 
v___x_917_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__12));
v___y_875_ = v___x_914_;
v___y_876_ = v___y_911_;
v___y_877_ = v___y_912_;
v___y_878_ = v___y_910_;
v___y_879_ = v___y_909_;
v___y_880_ = v___x_917_;
goto v___jp_874_;
}
else
{
lean_object* v___x_918_; lean_object* v___x_919_; 
v___x_918_ = l_Lean_Expr_getAppNumArgs(v_e_865_);
v___x_919_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_918_, v_e_865_);
lean_dec(v___x_918_);
v___y_875_ = v___x_914_;
v___y_876_ = v___y_911_;
v___y_877_ = v___y_912_;
v___y_878_ = v___y_910_;
v___y_879_ = v___y_909_;
v___y_880_ = v___x_919_;
goto v___jp_874_;
}
}
}
v___jp_922_:
{
lean_object* v___x_924_; uint8_t v___x_925_; 
v___x_924_ = lean_array_get_size(v___y_923_);
v___x_925_ = lean_nat_dec_eq(v___x_924_, v___x_921_);
if (v___x_925_ == 0)
{
lean_object* v___x_926_; lean_object* v___y_927_; uint8_t v___y_928_; 
lean_dec_ref(v___y_923_);
v___x_926_ = lean_obj_once(&l_Lean_Meta_congrArg_x3f___closed__15, &l_Lean_Meta_congrArg_x3f___closed__15_once, _init_l_Lean_Meta_congrArg_x3f___closed__15);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_congrArg_x3f_spec__0(v___x_926_, v_a_866_, v_a_867_, v_a_868_, v_a_869_);
v___y_927_ = _res.v0;
v___y_928_ = _res.v1;
}
if (v___y_928_ == 0)
{
lean_dec(v___y_927_);
v___y_909_ = v_a_866_;
v___y_910_ = v_a_867_;
v___y_911_ = v_a_868_;
v___y_912_ = v_a_869_;
goto v___jp_908_;
}
else
{
uint8_t v_tag_929_; 
v_tag_929_ = 1;
struct lean_results_1 _res = {v___y_927_, v_tag_929_};
return _res;
}
}
else
{
lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; uint8_t v_tag_939_; 
v___x_930_ = lean_unsigned_to_nat(0u);
v___x_931_ = lean_array_fget(v___y_923_, v___x_930_);
v___x_932_ = lean_unsigned_to_nat(4u);
v___x_933_ = lean_array_fget(v___y_923_, v___x_932_);
v___x_934_ = lean_unsigned_to_nat(5u);
v___x_935_ = lean_array_fget(v___y_923_, v___x_934_);
lean_dec_ref(v___y_923_);
v___x_936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_936_, 0, v___x_933_);
lean_ctor_set(v___x_936_, 1, v___x_935_);
v___x_937_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_937_, 0, v___x_931_);
lean_ctor_set(v___x_937_, 1, v___x_936_);
v___x_938_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_938_, 0, v___x_937_);
v_tag_939_ = 0;
struct lean_results_1 _res = {v___x_938_, v_tag_939_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_congrArg_x3f___boxed(lean_object* v_e_945_, lean_object* v_a_946_, lean_object* v_a_947_, lean_object* v_a_948_, lean_object* v_a_949_, lean_object* v_a_950_){
_start:
{
lean_object* v_res_951_; 
{
struct lean_results_1 _res = l_Lean_Meta_congrArg_x3f(v_e_945_, v_a_946_, v_a_947_, v_a_948_, v_a_949_);
v_res_951_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_951_, 0, _res.v0);
}
lean_dec(v_a_949_);
lean_dec_ref(v_a_948_);
lean_dec(v_a_947_);
lean_dec_ref(v_a_946_);
lean_dec_ref(v_e_945_);
return v_res_951_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkCongrArg(lean_object* v_f_957_, lean_object* v_h_958_, lean_object* v_a_959_, lean_object* v_a_960_, lean_object* v_a_961_, lean_object* v_a_962_){
_start:
{
lean_object* v___x_964_; 
v___x_964_ = l_Lean_Meta_isRefl_x3f(v_h_958_);
if (lean_obj_tag(v___x_964_) == 1)
{
lean_object* v_val_965_; lean_object* v___x_966_; 
lean_dec_ref(v_h_958_);
v_val_965_ = lean_ctor_get(v___x_964_, 0);
lean_inc(v_val_965_);
lean_dec_ref_known(v___x_964_, 1);
v___x_966_ = l_Lean_Expr_app___override(v_f_957_, v_val_965_);
return l_Lean_Meta_mkEqRefl(v___x_966_, v_a_959_, v_a_960_, v_a_961_, v_a_962_);
}
else
{
lean_object* v___y_969_; uint8_t v___y_970_; 
lean_dec(v___x_964_);
{
struct lean_results_1 _res = l_Lean_Meta_congrArg_x3f(v_h_958_, v_a_959_, v_a_960_, v_a_961_, v_a_962_);
v___y_969_ = _res.v0;
v___y_970_ = _res.v1;
}
if (v___y_970_ == 0)
{
if (lean_obj_tag(v___y_969_) == 1)
{
lean_object* v_val_971_; lean_object* v_snd_972_; lean_object* v_fst_973_; lean_object* v_fst_974_; lean_object* v_snd_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; uint8_t v___x_983_; lean_object* v___x_984_; 
lean_dec_ref(v_h_958_);
v_val_971_ = lean_ctor_get(v___y_969_, 0);
lean_inc(v_val_971_);
lean_dec_ref_known(v___y_969_, 1);
v_snd_972_ = lean_ctor_get(v_val_971_, 1);
lean_inc(v_snd_972_);
v_fst_973_ = lean_ctor_get(v_val_971_, 0);
lean_inc(v_fst_973_);
lean_dec(v_val_971_);
v_fst_974_ = lean_ctor_get(v_snd_972_, 0);
lean_inc(v_fst_974_);
v_snd_975_ = lean_ctor_get(v_snd_972_, 1);
lean_inc(v_snd_975_);
lean_dec(v_snd_972_);
v___x_976_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__5));
v___x_977_ = lean_unsigned_to_nat(1u);
v___x_978_ = lean_mk_empty_array_with_capacity(v___x_977_);
v___x_979_ = lean_obj_once(&l_Lean_Meta_congrArg_x3f___closed__7, &l_Lean_Meta_congrArg_x3f___closed__7_once, _init_l_Lean_Meta_congrArg_x3f___closed__7);
v___x_980_ = l_Lean_Expr_beta(v_fst_974_, v___x_979_);
v___x_981_ = lean_array_push(v___x_978_, v___x_980_);
v___x_982_ = l_Lean_Expr_beta(v_f_957_, v___x_981_);
v___x_983_ = 0;
v___x_984_ = l_Lean_Expr_lam___override(v___x_976_, v_fst_973_, v___x_982_, v___x_983_);
v_f_957_ = v___x_984_;
v_h_958_ = v_snd_975_;
goto _start;
}
else
{
lean_object* v___y_987_; uint8_t v___y_988_; 
lean_dec(v___y_969_);
lean_inc_ref(v_h_958_);
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_infer(v_h_958_, v_a_959_, v_a_960_, v_a_961_, v_a_962_);
v___y_987_ = _res.v0;
v___y_988_ = _res.v1;
}
if (v___y_988_ == 0)
{
lean_object* v___y_989_; uint8_t v___y_990_; 
lean_inc_ref(v_f_957_);
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_infer(v_f_957_, v_a_959_, v_a_960_, v_a_961_, v_a_962_);
v___y_989_ = _res.v0;
v___y_990_ = _res.v1;
}
if (v___y_990_ == 0)
{
if (lean_obj_tag(v___y_989_) == 7)
{
lean_object* v_binderType_998_; lean_object* v_body_999_; uint8_t v___x_1000_; 
v_binderType_998_ = lean_ctor_get(v___y_989_, 1);
v_body_999_ = lean_ctor_get(v___y_989_, 2);
v___x_1000_ = l_Lean_Expr_hasLooseBVars(v_body_999_);
if (v___x_1000_ == 0)
{
lean_object* v___x_1001_; lean_object* v___x_1002_; uint8_t v___x_1003_; 
lean_inc_ref(v_body_999_);
lean_inc_ref(v_binderType_998_);
lean_dec_ref_known(v___y_989_, 3);
v___x_1001_ = ((lean_object*)(l_Lean_Meta_mkEq___closed__1));
v___x_1002_ = lean_unsigned_to_nat(3u);
v___x_1003_ = l_Lean_Expr_isAppOfArity(v___y_987_, v___x_1001_, v___x_1002_);
if (v___x_1003_ == 0)
{
lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; 
lean_dec_ref(v_body_999_);
lean_dec_ref(v_binderType_998_);
lean_dec_ref(v_f_957_);
v___x_1004_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__14));
v___x_1005_ = ((lean_object*)(l_Lean_Meta_mkEqSymm___closed__4));
v___x_1006_ = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg(v_h_958_, v___y_987_);
v___x_1007_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1007_, 0, v___x_1005_);
lean_ctor_set(v___x_1007_, 1, v___x_1006_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v___x_1004_, v___x_1007_, v_a_959_, v_a_960_, v_a_961_, v_a_962_);
}
else
{
lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___y_1013_; uint8_t v___y_1014_; 
v___x_1010_ = l_Lean_Expr_appFn_x21(v___y_987_);
v___x_1011_ = l_Lean_Expr_appArg_x21(v___x_1010_);
lean_dec_ref(v___x_1010_);
v___x_1012_ = l_Lean_Expr_appArg_x21(v___y_987_);
lean_dec(v___y_987_);
lean_inc_ref(v_binderType_998_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_binderType_998_, v_a_959_, v_a_960_, v_a_961_, v_a_962_);
v___y_1013_ = _res.v0;
v___y_1014_ = _res.v1;
}
if (v___y_1014_ == 0)
{
lean_object* v___y_1015_; uint8_t v___y_1016_; 
lean_inc_ref(v_body_999_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_body_999_, v_a_959_, v_a_960_, v_a_961_, v_a_962_);
v___y_1015_ = _res.v0;
v___y_1016_ = _res.v1;
}
if (v___y_1016_ == 0)
{
lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; uint8_t v_tag_1023_; 
v___x_1017_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__14));
v___x_1018_ = lean_box(0);
v___x_1019_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1019_, 0, v___y_1015_);
lean_ctor_set(v___x_1019_, 1, v___x_1018_);
v___x_1020_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1020_, 0, v___y_1013_);
lean_ctor_set(v___x_1020_, 1, v___x_1019_);
v___x_1021_ = l_Lean_mkConst(v___x_1017_, v___x_1020_);
v___x_1022_ = l_Lean_mkApp6(v___x_1021_, v_binderType_998_, v_body_999_, v___x_1011_, v___x_1012_, v_f_957_, v_h_958_);
v_tag_1023_ = 0;
struct lean_results_1 _res = {v___x_1022_, v_tag_1023_};
return _res;
}
else
{
uint8_t v_tag_1024_; 
lean_dec(v___y_1013_);
lean_dec_ref(v___x_1012_);
lean_dec_ref(v___x_1011_);
lean_dec_ref(v_body_999_);
lean_dec_ref(v_binderType_998_);
lean_dec_ref(v_h_958_);
lean_dec_ref(v_f_957_);
v_tag_1024_ = 1;
struct lean_results_1 _res = {v___y_1015_, v_tag_1024_};
return _res;
}
}
else
{
uint8_t v_tag_1025_; 
lean_dec_ref(v___x_1012_);
lean_dec_ref(v___x_1011_);
lean_dec_ref(v_body_999_);
lean_dec_ref(v_binderType_998_);
lean_dec_ref(v_h_958_);
lean_dec_ref(v_f_957_);
v_tag_1025_ = 1;
struct lean_results_1 _res = {v___y_1013_, v_tag_1025_};
return _res;
}
}
}
else
{
lean_dec(v___y_987_);
lean_dec_ref(v_h_958_);
goto v___jp_991_;
}
}
else
{
lean_dec(v___y_987_);
lean_dec_ref(v_h_958_);
goto v___jp_991_;
}
v___jp_991_:
{
lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; 
v___x_992_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__14));
v___x_993_ = ((lean_object*)(l_Lean_Meta_mkCongrArg___closed__2));
v___x_994_ = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg(v_f_957_, v___y_989_);
v___x_995_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_995_, 0, v___x_993_);
lean_ctor_set(v___x_995_, 1, v___x_994_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v___x_992_, v___x_995_, v_a_959_, v_a_960_, v_a_961_, v_a_962_);
}
}
else
{
lean_dec(v___y_987_);
lean_dec_ref(v_h_958_);
lean_dec_ref(v_f_957_);
struct lean_results_1 _res = {v___y_989_, v___y_990_};
return _res;
}
}
else
{
lean_dec_ref(v_h_958_);
lean_dec_ref(v_f_957_);
struct lean_results_1 _res = {v___y_987_, v___y_988_};
return _res;
}
}
}
else
{
uint8_t v_tag_1026_; 
lean_dec_ref(v_h_958_);
lean_dec_ref(v_f_957_);
v_tag_1026_ = 1;
struct lean_results_1 _res = {v___y_969_, v_tag_1026_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCongrArg___boxed(lean_object* v_f_1027_, lean_object* v_h_1028_, lean_object* v_a_1029_, lean_object* v_a_1030_, lean_object* v_a_1031_, lean_object* v_a_1032_, lean_object* v_a_1033_){
_start:
{
lean_object* v_res_1034_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrArg(v_f_1027_, v_h_1028_, v_a_1029_, v_a_1030_, v_a_1031_, v_a_1032_);
v_res_1034_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1034_, 0, _res.v0);
}
lean_dec(v_a_1032_);
lean_dec_ref(v_a_1031_);
lean_dec(v_a_1030_);
lean_dec_ref(v_a_1029_);
return v_res_1034_;
}
}
static lean_object* _init_l_Lean_Meta_mkCongrFun___closed__0(void){
_start:
{
lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; 
v___x_1035_ = lean_obj_once(&l_Lean_Meta_congrArg_x3f___closed__6, &l_Lean_Meta_congrArg_x3f___closed__6_once, _init_l_Lean_Meta_congrArg_x3f___closed__6);
v___x_1036_ = lean_unsigned_to_nat(2u);
v___x_1037_ = lean_mk_empty_array_with_capacity(v___x_1036_);
v___x_1038_ = lean_array_push(v___x_1037_, v___x_1035_);
return v___x_1038_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkCongrFun(lean_object* v_h_1044_, lean_object* v_a_1045_, lean_object* v_a_1046_, lean_object* v_a_1047_, lean_object* v_a_1048_, lean_object* v_a_1049_){
_start:
{
lean_object* v___x_1051_; 
v___x_1051_ = l_Lean_Meta_isRefl_x3f(v_h_1044_);
if (lean_obj_tag(v___x_1051_) == 1)
{
lean_object* v_val_1052_; lean_object* v___x_1053_; 
lean_dec_ref(v_h_1044_);
v_val_1052_ = lean_ctor_get(v___x_1051_, 0);
lean_inc(v_val_1052_);
lean_dec_ref_known(v___x_1051_, 1);
v___x_1053_ = l_Lean_Expr_app___override(v_val_1052_, v_a_1045_);
return l_Lean_Meta_mkEqRefl(v___x_1053_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_);
}
else
{
lean_object* v___y_1056_; uint8_t v___y_1057_; 
lean_dec(v___x_1051_);
{
struct lean_results_1 _res = l_Lean_Meta_congrArg_x3f(v_h_1044_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_);
v___y_1056_ = _res.v0;
v___y_1057_ = _res.v1;
}
if (v___y_1057_ == 0)
{
if (lean_obj_tag(v___y_1056_) == 1)
{
lean_object* v_val_1058_; lean_object* v_snd_1059_; lean_object* v_fst_1060_; lean_object* v_fst_1061_; lean_object* v_snd_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; uint8_t v___x_1067_; lean_object* v___x_1068_; 
lean_dec_ref(v_h_1044_);
v_val_1058_ = lean_ctor_get(v___y_1056_, 0);
lean_inc(v_val_1058_);
lean_dec_ref_known(v___y_1056_, 1);
v_snd_1059_ = lean_ctor_get(v_val_1058_, 1);
lean_inc(v_snd_1059_);
v_fst_1060_ = lean_ctor_get(v_val_1058_, 0);
lean_inc(v_fst_1060_);
lean_dec(v_val_1058_);
v_fst_1061_ = lean_ctor_get(v_snd_1059_, 0);
lean_inc(v_fst_1061_);
v_snd_1062_ = lean_ctor_get(v_snd_1059_, 1);
lean_inc(v_snd_1062_);
lean_dec(v_snd_1059_);
v___x_1063_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__5));
v___x_1064_ = lean_obj_once(&l_Lean_Meta_mkCongrFun___closed__0, &l_Lean_Meta_mkCongrFun___closed__0_once, _init_l_Lean_Meta_mkCongrFun___closed__0);
v___x_1065_ = lean_array_push(v___x_1064_, v_a_1045_);
v___x_1066_ = l_Lean_Expr_beta(v_fst_1061_, v___x_1065_);
v___x_1067_ = 0;
v___x_1068_ = l_Lean_Expr_lam___override(v___x_1063_, v_fst_1060_, v___x_1066_, v___x_1067_);
return l_Lean_Meta_mkCongrArg(v___x_1068_, v_snd_1062_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_);
}
else
{
lean_object* v___y_1071_; uint8_t v___y_1072_; 
lean_dec(v___y_1056_);
lean_inc_ref(v_h_1044_);
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_infer(v_h_1044_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_);
v___y_1071_ = _res.v0;
v___y_1072_ = _res.v1;
}
if (v___y_1072_ == 0)
{
lean_object* v___x_1073_; lean_object* v___x_1074_; uint8_t v___x_1075_; 
v___x_1073_ = ((lean_object*)(l_Lean_Meta_mkEq___closed__1));
v___x_1074_ = lean_unsigned_to_nat(3u);
v___x_1075_ = l_Lean_Expr_isAppOfArity(v___y_1071_, v___x_1073_, v___x_1074_);
if (v___x_1075_ == 0)
{
lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; 
lean_dec_ref(v_a_1045_);
v___x_1076_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__11));
v___x_1077_ = ((lean_object*)(l_Lean_Meta_mkEqSymm___closed__4));
v___x_1078_ = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg(v_h_1044_, v___y_1071_);
v___x_1079_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1079_, 0, v___x_1077_);
lean_ctor_set(v___x_1079_, 1, v___x_1078_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v___x_1076_, v___x_1079_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_);
}
else
{
lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___y_1087_; uint8_t v___y_1088_; 
v___x_1082_ = l_Lean_Expr_appFn_x21(v___y_1071_);
v___x_1083_ = l_Lean_Expr_appFn_x21(v___x_1082_);
v___x_1084_ = l_Lean_Expr_appArg_x21(v___x_1083_);
lean_dec_ref(v___x_1083_);
v___x_1085_ = l_Lean_Expr_appArg_x21(v___x_1082_);
lean_dec_ref(v___x_1082_);
v___x_1086_ = l_Lean_Expr_appArg_x21(v___y_1071_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v___x_1084_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_);
v___y_1087_ = _res.v0;
v___y_1088_ = _res.v1;
}
if (v___y_1088_ == 0)
{
if (lean_obj_tag(v___y_1087_) == 7)
{
lean_object* v_binderName_1089_; lean_object* v_binderType_1090_; lean_object* v_body_1091_; uint8_t v___x_1092_; lean_object* v___x_1093_; lean_object* v___y_1094_; uint8_t v___y_1095_; 
lean_dec(v___y_1071_);
v_binderName_1089_ = lean_ctor_get(v___y_1087_, 0);
lean_inc(v_binderName_1089_);
v_binderType_1090_ = lean_ctor_get(v___y_1087_, 1);
lean_inc_ref_n(v_binderType_1090_, 3);
v_body_1091_ = lean_ctor_get(v___y_1087_, 2);
lean_inc_ref(v_body_1091_);
lean_dec_ref_known(v___y_1087_, 3);
v___x_1092_ = 0;
v___x_1093_ = l_Lean_mkLambda(v_binderName_1089_, v___x_1092_, v_binderType_1090_, v_body_1091_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_binderType_1090_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_);
v___y_1094_ = _res.v0;
v___y_1095_ = _res.v1;
}
if (v___y_1095_ == 0)
{
lean_object* v___x_1096_; lean_object* v___y_1097_; uint8_t v___y_1098_; 
lean_inc_ref(v_a_1045_);
lean_inc_ref(v___x_1093_);
v___x_1096_ = l_Lean_Expr_app___override(v___x_1093_, v_a_1045_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___x_1096_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_);
v___y_1097_ = _res.v0;
v___y_1098_ = _res.v1;
}
if (v___y_1098_ == 0)
{
lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; uint8_t v_tag_1105_; 
v___x_1099_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__11));
v___x_1100_ = lean_box(0);
v___x_1101_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1101_, 0, v___y_1097_);
lean_ctor_set(v___x_1101_, 1, v___x_1100_);
v___x_1102_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1102_, 0, v___y_1094_);
lean_ctor_set(v___x_1102_, 1, v___x_1101_);
v___x_1103_ = l_Lean_mkConst(v___x_1099_, v___x_1102_);
v___x_1104_ = l_Lean_mkApp6(v___x_1103_, v_binderType_1090_, v___x_1093_, v___x_1085_, v___x_1086_, v_h_1044_, v_a_1045_);
v_tag_1105_ = 0;
struct lean_results_1 _res = {v___x_1104_, v_tag_1105_};
return _res;
}
else
{
uint8_t v_tag_1106_; 
lean_dec(v___y_1094_);
lean_dec_ref(v___x_1093_);
lean_dec_ref(v_binderType_1090_);
lean_dec_ref(v___x_1086_);
lean_dec_ref(v___x_1085_);
lean_dec_ref(v_a_1045_);
lean_dec_ref(v_h_1044_);
v_tag_1106_ = 1;
struct lean_results_1 _res = {v___y_1097_, v_tag_1106_};
return _res;
}
}
else
{
uint8_t v_tag_1107_; 
lean_dec_ref(v___x_1093_);
lean_dec_ref(v_binderType_1090_);
lean_dec_ref(v___x_1086_);
lean_dec_ref(v___x_1085_);
lean_dec_ref(v_a_1045_);
lean_dec_ref(v_h_1044_);
v_tag_1107_ = 1;
struct lean_results_1 _res = {v___y_1094_, v_tag_1107_};
return _res;
}
}
else
{
lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; 
lean_dec(v___y_1087_);
lean_dec_ref(v___x_1086_);
lean_dec_ref(v___x_1085_);
lean_dec_ref(v_a_1045_);
v___x_1108_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__11));
v___x_1109_ = ((lean_object*)(l_Lean_Meta_mkCongrFun___closed__3));
v___x_1110_ = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg(v_h_1044_, v___y_1071_);
v___x_1111_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1111_, 0, v___x_1109_);
lean_ctor_set(v___x_1111_, 1, v___x_1110_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v___x_1108_, v___x_1111_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_);
}
}
else
{
lean_dec_ref(v___x_1086_);
lean_dec_ref(v___x_1085_);
lean_dec(v___y_1071_);
lean_dec_ref(v_a_1045_);
lean_dec_ref(v_h_1044_);
struct lean_results_1 _res = {v___y_1087_, v___y_1088_};
return _res;
}
}
}
else
{
lean_dec_ref(v_a_1045_);
lean_dec_ref(v_h_1044_);
struct lean_results_1 _res = {v___y_1071_, v___y_1072_};
return _res;
}
}
}
else
{
uint8_t v_tag_1114_; 
lean_dec_ref(v_a_1045_);
lean_dec_ref(v_h_1044_);
v_tag_1114_ = 1;
struct lean_results_1 _res = {v___y_1056_, v_tag_1114_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCongrFun___boxed(lean_object* v_h_1115_, lean_object* v_a_1116_, lean_object* v_a_1117_, lean_object* v_a_1118_, lean_object* v_a_1119_, lean_object* v_a_1120_, lean_object* v_a_1121_){
_start:
{
lean_object* v_res_1122_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrFun(v_h_1115_, v_a_1116_, v_a_1117_, v_a_1118_, v_a_1119_, v_a_1120_);
v_res_1122_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1122_, 0, _res.v0);
}
lean_dec(v_a_1120_);
lean_dec_ref(v_a_1119_);
lean_dec(v_a_1118_);
lean_dec_ref(v_a_1117_);
return v_res_1122_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkCongr(lean_object* v_h_u2081_1126_, lean_object* v_h_u2082_1127_, lean_object* v_a_1128_, lean_object* v_a_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_){
_start:
{
lean_object* v___x_1133_; uint8_t v___x_1134_; 
v___x_1133_ = ((lean_object*)(l_Lean_Meta_mkEqRefl___closed__1));
v___x_1134_ = l_Lean_Expr_isAppOf(v_h_u2081_1126_, v___x_1133_);
if (v___x_1134_ == 0)
{
uint8_t v___x_1135_; 
v___x_1135_ = l_Lean_Expr_isAppOf(v_h_u2082_1127_, v___x_1133_);
if (v___x_1135_ == 0)
{
lean_object* v___y_1136_; uint8_t v___y_1137_; 
lean_inc_ref(v_h_u2081_1126_);
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_infer(v_h_u2081_1126_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_);
v___y_1136_ = _res.v0;
v___y_1137_ = _res.v1;
}
if (v___y_1137_ == 0)
{
lean_object* v___y_1138_; uint8_t v___y_1139_; 
lean_inc_ref(v_h_u2082_1127_);
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_infer(v_h_u2082_1127_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_);
v___y_1138_ = _res.v0;
v___y_1139_ = _res.v1;
}
if (v___y_1139_ == 0)
{
lean_object* v___x_1140_; lean_object* v___x_1141_; uint8_t v___x_1142_; 
v___x_1140_ = ((lean_object*)(l_Lean_Meta_mkEq___closed__1));
v___x_1141_ = lean_unsigned_to_nat(3u);
v___x_1142_ = l_Lean_Expr_isAppOfArity(v___y_1136_, v___x_1140_, v___x_1141_);
if (v___x_1142_ == 0)
{
lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; 
lean_dec(v___y_1138_);
lean_dec_ref(v_h_u2082_1127_);
v___x_1143_ = ((lean_object*)(l_Lean_Meta_mkCongr___closed__1));
v___x_1144_ = ((lean_object*)(l_Lean_Meta_mkEqSymm___closed__4));
v___x_1145_ = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg(v_h_u2081_1126_, v___y_1136_);
v___x_1146_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1146_, 0, v___x_1144_);
lean_ctor_set(v___x_1146_, 1, v___x_1145_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v___x_1143_, v___x_1146_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_);
}
else
{
uint8_t v___x_1149_; 
v___x_1149_ = l_Lean_Expr_isAppOfArity(v___y_1138_, v___x_1140_, v___x_1141_);
if (v___x_1149_ == 0)
{
lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; 
lean_dec(v___y_1136_);
lean_dec_ref(v_h_u2081_1126_);
v___x_1150_ = ((lean_object*)(l_Lean_Meta_mkCongr___closed__1));
v___x_1151_ = ((lean_object*)(l_Lean_Meta_mkEqSymm___closed__4));
v___x_1152_ = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg(v_h_u2082_1127_, v___y_1138_);
v___x_1153_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1153_, 0, v___x_1151_);
lean_ctor_set(v___x_1153_, 1, v___x_1152_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v___x_1150_, v___x_1153_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_);
}
else
{
lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___y_1166_; uint8_t v___y_1167_; 
v___x_1156_ = l_Lean_Expr_appFn_x21(v___y_1136_);
v___x_1157_ = l_Lean_Expr_appFn_x21(v___x_1156_);
v___x_1158_ = l_Lean_Expr_appArg_x21(v___x_1157_);
lean_dec_ref(v___x_1157_);
v___x_1159_ = l_Lean_Expr_appArg_x21(v___x_1156_);
lean_dec_ref(v___x_1156_);
v___x_1160_ = l_Lean_Expr_appArg_x21(v___y_1136_);
v___x_1161_ = l_Lean_Expr_appFn_x21(v___y_1138_);
v___x_1162_ = l_Lean_Expr_appFn_x21(v___x_1161_);
v___x_1163_ = l_Lean_Expr_appArg_x21(v___x_1162_);
lean_dec_ref(v___x_1162_);
v___x_1164_ = l_Lean_Expr_appArg_x21(v___x_1161_);
lean_dec_ref(v___x_1161_);
v___x_1165_ = l_Lean_Expr_appArg_x21(v___y_1138_);
lean_dec(v___y_1138_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v___x_1158_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_);
v___y_1166_ = _res.v0;
v___y_1167_ = _res.v1;
}
if (v___y_1167_ == 0)
{
if (lean_obj_tag(v___y_1166_) == 7)
{
lean_object* v_body_1175_; uint8_t v___x_1176_; 
v_body_1175_ = lean_ctor_get(v___y_1166_, 2);
lean_inc_ref(v_body_1175_);
lean_dec_ref_known(v___y_1166_, 3);
v___x_1176_ = l_Lean_Expr_hasLooseBVars(v_body_1175_);
if (v___x_1176_ == 0)
{
lean_object* v___y_1177_; uint8_t v___y_1178_; 
lean_dec(v___y_1136_);
lean_inc_ref(v___x_1163_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___x_1163_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_);
v___y_1177_ = _res.v0;
v___y_1178_ = _res.v1;
}
if (v___y_1178_ == 0)
{
lean_object* v___y_1179_; uint8_t v___y_1180_; 
lean_inc_ref(v_body_1175_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_body_1175_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_);
v___y_1179_ = _res.v0;
v___y_1180_ = _res.v1;
}
if (v___y_1180_ == 0)
{
lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; uint8_t v_tag_1187_; 
v___x_1181_ = ((lean_object*)(l_Lean_Meta_mkCongr___closed__1));
v___x_1182_ = lean_box(0);
v___x_1183_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1183_, 0, v___y_1179_);
lean_ctor_set(v___x_1183_, 1, v___x_1182_);
v___x_1184_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1184_, 0, v___y_1177_);
lean_ctor_set(v___x_1184_, 1, v___x_1183_);
v___x_1185_ = l_Lean_mkConst(v___x_1181_, v___x_1184_);
v___x_1186_ = l_Lean_mkApp8(v___x_1185_, v___x_1163_, v_body_1175_, v___x_1159_, v___x_1160_, v___x_1164_, v___x_1165_, v_h_u2081_1126_, v_h_u2082_1127_);
v_tag_1187_ = 0;
struct lean_results_1 _res = {v___x_1186_, v_tag_1187_};
return _res;
}
else
{
uint8_t v_tag_1188_; 
lean_dec(v___y_1177_);
lean_dec_ref(v_body_1175_);
lean_dec_ref(v___x_1165_);
lean_dec_ref(v___x_1164_);
lean_dec_ref(v___x_1163_);
lean_dec_ref(v___x_1160_);
lean_dec_ref(v___x_1159_);
lean_dec_ref(v_h_u2082_1127_);
lean_dec_ref(v_h_u2081_1126_);
v_tag_1188_ = 1;
struct lean_results_1 _res = {v___y_1179_, v_tag_1188_};
return _res;
}
}
else
{
uint8_t v_tag_1189_; 
lean_dec_ref(v_body_1175_);
lean_dec_ref(v___x_1165_);
lean_dec_ref(v___x_1164_);
lean_dec_ref(v___x_1163_);
lean_dec_ref(v___x_1160_);
lean_dec_ref(v___x_1159_);
lean_dec_ref(v_h_u2082_1127_);
lean_dec_ref(v_h_u2081_1126_);
v_tag_1189_ = 1;
struct lean_results_1 _res = {v___y_1177_, v_tag_1189_};
return _res;
}
}
else
{
lean_dec_ref(v_body_1175_);
lean_dec_ref(v___x_1165_);
lean_dec_ref(v___x_1164_);
lean_dec_ref(v___x_1163_);
lean_dec_ref(v___x_1160_);
lean_dec_ref(v___x_1159_);
lean_dec_ref(v_h_u2082_1127_);
goto v___jp_1168_;
}
}
else
{
lean_dec(v___y_1166_);
lean_dec_ref(v___x_1165_);
lean_dec_ref(v___x_1164_);
lean_dec_ref(v___x_1163_);
lean_dec_ref(v___x_1160_);
lean_dec_ref(v___x_1159_);
lean_dec_ref(v_h_u2082_1127_);
goto v___jp_1168_;
}
v___jp_1168_:
{
lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; 
v___x_1169_ = ((lean_object*)(l_Lean_Meta_mkCongr___closed__1));
v___x_1170_ = ((lean_object*)(l_Lean_Meta_mkCongrArg___closed__2));
v___x_1171_ = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg(v_h_u2081_1126_, v___y_1136_);
v___x_1172_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1172_, 0, v___x_1170_);
lean_ctor_set(v___x_1172_, 1, v___x_1171_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v___x_1169_, v___x_1172_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_);
}
}
else
{
lean_dec_ref(v___x_1165_);
lean_dec_ref(v___x_1164_);
lean_dec_ref(v___x_1163_);
lean_dec_ref(v___x_1160_);
lean_dec_ref(v___x_1159_);
lean_dec(v___y_1136_);
lean_dec_ref(v_h_u2082_1127_);
lean_dec_ref(v_h_u2081_1126_);
struct lean_results_1 _res = {v___y_1166_, v___y_1167_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_1136_);
lean_dec_ref(v_h_u2082_1127_);
lean_dec_ref(v_h_u2081_1126_);
struct lean_results_1 _res = {v___y_1138_, v___y_1139_};
return _res;
}
}
else
{
lean_dec_ref(v_h_u2082_1127_);
lean_dec_ref(v_h_u2081_1126_);
struct lean_results_1 _res = {v___y_1136_, v___y_1137_};
return _res;
}
}
else
{
lean_object* v___x_1190_; 
v___x_1190_ = l_Lean_Expr_appArg_x21(v_h_u2082_1127_);
lean_dec_ref(v_h_u2082_1127_);
return l_Lean_Meta_mkCongrFun(v_h_u2081_1126_, v___x_1190_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_);
}
}
else
{
lean_object* v___x_1193_; 
v___x_1193_ = l_Lean_Expr_appArg_x21(v_h_u2081_1126_);
lean_dec_ref(v_h_u2081_1126_);
return l_Lean_Meta_mkCongrArg(v___x_1193_, v_h_u2082_1127_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCongr___boxed(lean_object* v_h_u2081_1196_, lean_object* v_h_u2082_1197_, lean_object* v_a_1198_, lean_object* v_a_1199_, lean_object* v_a_1200_, lean_object* v_a_1201_, lean_object* v_a_1202_){
_start:
{
lean_object* v_res_1203_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkCongr(v_h_u2081_1196_, v_h_u2082_1197_, v_a_1198_, v_a_1199_, v_a_1200_, v_a_1201_);
v_res_1203_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1203_, 0, _res.v0);
}
lean_dec(v_a_1201_);
lean_dec_ref(v_a_1200_);
lean_dec(v_a_1199_);
lean_dec_ref(v_a_1198_);
return v_res_1203_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__1___redArg(lean_object* v_e_1204_, lean_object* v___y_1205_){
_start:
{
uint8_t v___x_1207_; 
v___x_1207_ = l_Lean_Expr_hasMVar(v_e_1204_);
if (v___x_1207_ == 0)
{
uint8_t v_tag_1208_; 
v_tag_1208_ = 0;
struct lean_results_1 _res = {v_e_1204_, v_tag_1208_};
return _res;
}
else
{
lean_object* v___x_1209_; lean_object* v_mctx_1210_; lean_object* v___x_1211_; lean_object* v_fst_1212_; lean_object* v_snd_1213_; lean_object* v___x_1214_; lean_object* v_cache_1215_; lean_object* v_zetaDeltaFVarIds_1216_; lean_object* v_postponed_1217_; lean_object* v_diag_1218_; lean_object* v___x_1220_; uint8_t v_isShared_1221_; uint8_t v_isSharedCheck_1227_; 
v___x_1209_ = lean_st_ref_get(v___y_1205_);
v_mctx_1210_ = lean_ctor_get(v___x_1209_, 0);
lean_inc_ref(v_mctx_1210_);
lean_dec(v___x_1209_);
v___x_1211_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1204_, v_mctx_1210_);
v_fst_1212_ = lean_ctor_get(v___x_1211_, 0);
lean_inc(v_fst_1212_);
v_snd_1213_ = lean_ctor_get(v___x_1211_, 1);
lean_inc(v_snd_1213_);
lean_dec_ref(v___x_1211_);
v___x_1214_ = lean_st_ref_take(v___y_1205_);
v_cache_1215_ = lean_ctor_get(v___x_1214_, 1);
v_zetaDeltaFVarIds_1216_ = lean_ctor_get(v___x_1214_, 2);
v_postponed_1217_ = lean_ctor_get(v___x_1214_, 3);
v_diag_1218_ = lean_ctor_get(v___x_1214_, 4);
v_isSharedCheck_1227_ = !lean_is_exclusive(v___x_1214_);
if (v_isSharedCheck_1227_ == 0)
{
lean_object* v_unused_1228_; 
v_unused_1228_ = lean_ctor_get(v___x_1214_, 0);
lean_dec(v_unused_1228_);
v___x_1220_ = v___x_1214_;
v_isShared_1221_ = v_isSharedCheck_1227_;
goto v_resetjp_1219_;
}
else
{
lean_inc(v_diag_1218_);
lean_inc(v_postponed_1217_);
lean_inc(v_zetaDeltaFVarIds_1216_);
lean_inc(v_cache_1215_);
lean_dec(v___x_1214_);
v___x_1220_ = lean_box(0);
v_isShared_1221_ = v_isSharedCheck_1227_;
goto v_resetjp_1219_;
}
v_resetjp_1219_:
{
lean_object* v___x_1223_; 
if (v_isShared_1221_ == 0)
{
lean_ctor_set(v___x_1220_, 0, v_snd_1213_);
v___x_1223_ = v___x_1220_;
goto v_reusejp_1222_;
}
else
{
lean_object* v_reuseFailAlloc_1226_; 
v_reuseFailAlloc_1226_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1226_, 0, v_snd_1213_);
lean_ctor_set(v_reuseFailAlloc_1226_, 1, v_cache_1215_);
lean_ctor_set(v_reuseFailAlloc_1226_, 2, v_zetaDeltaFVarIds_1216_);
lean_ctor_set(v_reuseFailAlloc_1226_, 3, v_postponed_1217_);
lean_ctor_set(v_reuseFailAlloc_1226_, 4, v_diag_1218_);
v___x_1223_ = v_reuseFailAlloc_1226_;
goto v_reusejp_1222_;
}
v_reusejp_1222_:
{
lean_object* v___x_1224_; uint8_t v_tag_1225_; 
v___x_1224_ = lean_st_ref_put(v___y_1205_, v___x_1223_);
v_tag_1225_ = 0;
struct lean_results_1 _res = {v_fst_1212_, v_tag_1225_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__1___redArg___boxed(lean_object* v_e_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_){
_start:
{
lean_object* v_res_1232_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__1___redArg(v_e_1229_, v___y_1230_);
v_res_1232_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1232_, 0, _res.v0);
}
lean_dec(v___y_1230_);
return v_res_1232_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__1(lean_object* v_e_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__1___redArg(v_e_1233_, v___y_1235_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__1___boxed(lean_object* v_e_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_){
_start:
{
lean_object* v_res_1247_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__1(v_e_1241_, v___y_1242_, v___y_1243_, v___y_1244_, v___y_1245_);
v_res_1247_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1247_, 0, _res.v0);
}
lean_dec(v___y_1245_);
lean_dec_ref(v___y_1244_);
lean_dec(v___y_1243_);
lean_dec_ref(v___y_1242_);
return v_res_1247_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(lean_object* v_x_1248_, lean_object* v_x_1249_, lean_object* v_x_1250_, lean_object* v_x_1251_){
_start:
{
lean_object* v_ks_1252_; lean_object* v_vs_1253_; lean_object* v___x_1255_; uint8_t v_isShared_1256_; uint8_t v_isSharedCheck_1277_; 
v_ks_1252_ = lean_ctor_get(v_x_1248_, 0);
v_vs_1253_ = lean_ctor_get(v_x_1248_, 1);
v_isSharedCheck_1277_ = !lean_is_exclusive(v_x_1248_);
if (v_isSharedCheck_1277_ == 0)
{
v___x_1255_ = v_x_1248_;
v_isShared_1256_ = v_isSharedCheck_1277_;
goto v_resetjp_1254_;
}
else
{
lean_inc(v_vs_1253_);
lean_inc(v_ks_1252_);
lean_dec(v_x_1248_);
v___x_1255_ = lean_box(0);
v_isShared_1256_ = v_isSharedCheck_1277_;
goto v_resetjp_1254_;
}
v_resetjp_1254_:
{
lean_object* v___x_1257_; uint8_t v___x_1258_; 
v___x_1257_ = lean_array_get_size(v_ks_1252_);
v___x_1258_ = lean_nat_dec_lt(v_x_1249_, v___x_1257_);
if (v___x_1258_ == 0)
{
lean_object* v___x_1259_; lean_object* v___x_1260_; lean_object* v___x_1262_; 
lean_dec(v_x_1249_);
v___x_1259_ = lean_array_push(v_ks_1252_, v_x_1250_);
v___x_1260_ = lean_array_push(v_vs_1253_, v_x_1251_);
if (v_isShared_1256_ == 0)
{
lean_ctor_set(v___x_1255_, 1, v___x_1260_);
lean_ctor_set(v___x_1255_, 0, v___x_1259_);
v___x_1262_ = v___x_1255_;
goto v_reusejp_1261_;
}
else
{
lean_object* v_reuseFailAlloc_1263_; 
v_reuseFailAlloc_1263_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1263_, 0, v___x_1259_);
lean_ctor_set(v_reuseFailAlloc_1263_, 1, v___x_1260_);
v___x_1262_ = v_reuseFailAlloc_1263_;
goto v_reusejp_1261_;
}
v_reusejp_1261_:
{
return v___x_1262_;
}
}
else
{
lean_object* v_k_x27_1264_; uint8_t v___x_1265_; 
v_k_x27_1264_ = lean_array_fget_borrowed(v_ks_1252_, v_x_1249_);
v___x_1265_ = l_Lean_instBEqMVarId_beq(v_x_1250_, v_k_x27_1264_);
if (v___x_1265_ == 0)
{
lean_object* v___x_1267_; 
if (v_isShared_1256_ == 0)
{
v___x_1267_ = v___x_1255_;
goto v_reusejp_1266_;
}
else
{
lean_object* v_reuseFailAlloc_1271_; 
v_reuseFailAlloc_1271_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1271_, 0, v_ks_1252_);
lean_ctor_set(v_reuseFailAlloc_1271_, 1, v_vs_1253_);
v___x_1267_ = v_reuseFailAlloc_1271_;
goto v_reusejp_1266_;
}
v_reusejp_1266_:
{
lean_object* v___x_1268_; lean_object* v___x_1269_; 
v___x_1268_ = lean_unsigned_to_nat(1u);
v___x_1269_ = lean_nat_add(v_x_1249_, v___x_1268_);
lean_dec(v_x_1249_);
v_x_1248_ = v___x_1267_;
v_x_1249_ = v___x_1269_;
goto _start;
}
}
else
{
lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1275_; 
v___x_1272_ = lean_array_fset(v_ks_1252_, v_x_1249_, v_x_1250_);
v___x_1273_ = lean_array_fset(v_vs_1253_, v_x_1249_, v_x_1251_);
lean_dec(v_x_1249_);
if (v_isShared_1256_ == 0)
{
lean_ctor_set(v___x_1255_, 1, v___x_1273_);
lean_ctor_set(v___x_1255_, 0, v___x_1272_);
v___x_1275_ = v___x_1255_;
goto v_reusejp_1274_;
}
else
{
lean_object* v_reuseFailAlloc_1276_; 
v_reuseFailAlloc_1276_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1276_, 0, v___x_1272_);
lean_ctor_set(v_reuseFailAlloc_1276_, 1, v___x_1273_);
v___x_1275_ = v_reuseFailAlloc_1276_;
goto v_reusejp_1274_;
}
v_reusejp_1274_:
{
return v___x_1275_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2_spec__4___redArg(lean_object* v_n_1278_, lean_object* v_k_1279_, lean_object* v_v_1280_){
_start:
{
lean_object* v___x_1281_; lean_object* v___x_1282_; 
v___x_1281_ = lean_unsigned_to_nat(0u);
v___x_1282_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(v_n_1278_, v___x_1281_, v_k_1279_, v_v_1280_);
return v___x_1282_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_1283_; 
v___x_1283_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1283_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2___redArg(lean_object* v_x_1284_, size_t v_x_1285_, size_t v_x_1286_, lean_object* v_x_1287_, lean_object* v_x_1288_){
_start:
{
if (lean_ptr_tag(v_x_1284_) == 0)
{
lean_object* v_es_1289_; size_t v___x_1290_; size_t v___x_1291_; lean_object* v_j_1292_; lean_object* v___x_1293_; uint8_t v___x_1294_; 
v_es_1289_ = lean_ctor_get(v_x_1284_, 0);
v___x_1290_ = ((size_t)31ULL);
v___x_1291_ = lean_usize_land(v_x_1285_, v___x_1290_);
v_j_1292_ = lean_usize_to_nat(v___x_1291_);
v___x_1293_ = lean_array_get_size(v_es_1289_);
v___x_1294_ = lean_nat_dec_lt(v_j_1292_, v___x_1293_);
if (v___x_1294_ == 0)
{
lean_dec(v_j_1292_);
lean_dec(v_x_1288_);
lean_dec(v_x_1287_);
return v_x_1284_;
}
else
{
lean_object* v___x_1296_; uint8_t v_isShared_1297_; uint8_t v_isSharedCheck_1334_; 
lean_inc_ref(v_es_1289_);
v_isSharedCheck_1334_ = !lean_is_exclusive(v_x_1284_);
if (v_isSharedCheck_1334_ == 0)
{
lean_object* v_unused_1335_; 
v_unused_1335_ = lean_ctor_get(v_x_1284_, 0);
lean_dec(v_unused_1335_);
v___x_1296_ = v_x_1284_;
v_isShared_1297_ = v_isSharedCheck_1334_;
goto v_resetjp_1295_;
}
else
{
lean_dec(v_x_1284_);
v___x_1296_ = lean_box(0);
v_isShared_1297_ = v_isSharedCheck_1334_;
goto v_resetjp_1295_;
}
v_resetjp_1295_:
{
lean_object* v_xs_1298_; lean_object* v_v_1299_; lean_object* v___x_1300_; lean_object* v_xs_x27_1301_; lean_object* v___y_1303_; 
v_xs_1298_ = lean_ensure_exclusive_array(v_es_1289_);
v_v_1299_ = lean_array_fget_borrowed(v_xs_1298_, v_j_1292_);
v___x_1300_ = lean_box(0);
v_xs_x27_1301_ = lean_array_fset_exclusive_no_dec(v_xs_1298_, v_j_1292_, v___x_1300_);
switch(lean_obj_tag(v_v_1299_))
{
case 0:
{
lean_object* v_key_1308_; lean_object* v_val_1309_; lean_object* v___x_1311_; uint8_t v_isShared_1312_; uint8_t v_isSharedCheck_1319_; 
v_key_1308_ = lean_ctor_get(v_v_1299_, 0);
v_val_1309_ = lean_ctor_get(v_v_1299_, 1);
v_isSharedCheck_1319_ = !lean_is_exclusive(v_v_1299_);
if (v_isSharedCheck_1319_ == 0)
{
v___x_1311_ = v_v_1299_;
v_isShared_1312_ = v_isSharedCheck_1319_;
goto v_resetjp_1310_;
}
else
{
lean_inc(v_val_1309_);
lean_inc(v_key_1308_);
lean_dec(v_v_1299_);
v___x_1311_ = lean_box(0);
v_isShared_1312_ = v_isSharedCheck_1319_;
goto v_resetjp_1310_;
}
v_resetjp_1310_:
{
uint8_t v___x_1313_; 
v___x_1313_ = l_Lean_instBEqMVarId_beq(v_x_1287_, v_key_1308_);
if (v___x_1313_ == 0)
{
lean_object* v___x_1314_; lean_object* v___x_1315_; 
lean_del_object(v___x_1311_);
v___x_1314_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1308_, v_val_1309_, v_x_1287_, v_x_1288_);
v___x_1315_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1315_, 0, v___x_1314_);
v___y_1303_ = v___x_1315_;
goto v___jp_1302_;
}
else
{
lean_object* v___x_1317_; 
lean_dec(v_val_1309_);
lean_dec(v_key_1308_);
if (v_isShared_1312_ == 0)
{
lean_ctor_set(v___x_1311_, 1, v_x_1288_);
lean_ctor_set(v___x_1311_, 0, v_x_1287_);
v___x_1317_ = v___x_1311_;
goto v_reusejp_1316_;
}
else
{
lean_object* v_reuseFailAlloc_1318_; 
v_reuseFailAlloc_1318_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1318_, 0, v_x_1287_);
lean_ctor_set(v_reuseFailAlloc_1318_, 1, v_x_1288_);
v___x_1317_ = v_reuseFailAlloc_1318_;
goto v_reusejp_1316_;
}
v_reusejp_1316_:
{
v___y_1303_ = v___x_1317_;
goto v___jp_1302_;
}
}
}
}
case 1:
{
lean_object* v_node_1320_; lean_object* v___x_1322_; uint8_t v_isShared_1323_; uint8_t v_isSharedCheck_1332_; 
v_node_1320_ = lean_ctor_get(v_v_1299_, 0);
v_isSharedCheck_1332_ = !lean_is_exclusive(v_v_1299_);
if (v_isSharedCheck_1332_ == 0)
{
v___x_1322_ = v_v_1299_;
v_isShared_1323_ = v_isSharedCheck_1332_;
goto v_resetjp_1321_;
}
else
{
lean_inc(v_node_1320_);
lean_dec(v_v_1299_);
v___x_1322_ = lean_box(0);
v_isShared_1323_ = v_isSharedCheck_1332_;
goto v_resetjp_1321_;
}
v_resetjp_1321_:
{
size_t v___x_1324_; size_t v___x_1325_; size_t v___x_1326_; size_t v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1330_; 
v___x_1324_ = ((size_t)5ULL);
v___x_1325_ = lean_usize_shift_right(v_x_1285_, v___x_1324_);
v___x_1326_ = ((size_t)1ULL);
v___x_1327_ = lean_usize_add(v_x_1286_, v___x_1326_);
v___x_1328_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2___redArg(v_node_1320_, v___x_1325_, v___x_1327_, v_x_1287_, v_x_1288_);
if (v_isShared_1323_ == 0)
{
lean_ctor_set(v___x_1322_, 0, v___x_1328_);
v___x_1330_ = v___x_1322_;
goto v_reusejp_1329_;
}
else
{
lean_object* v_reuseFailAlloc_1331_; 
v_reuseFailAlloc_1331_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1331_, 0, v___x_1328_);
v___x_1330_ = v_reuseFailAlloc_1331_;
goto v_reusejp_1329_;
}
v_reusejp_1329_:
{
v___y_1303_ = v___x_1330_;
goto v___jp_1302_;
}
}
}
case 2:
{
lean_object* v___x_1333_; 
v___x_1333_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1333_, 0, v_x_1287_);
lean_ctor_set(v___x_1333_, 1, v_x_1288_);
v___y_1303_ = v___x_1333_;
goto v___jp_1302_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1302_:
{
lean_object* v___x_1304_; lean_object* v___x_1306_; 
v___x_1304_ = lean_array_fset(v_xs_x27_1301_, v_j_1292_, v___y_1303_);
lean_dec(v_j_1292_);
if (v_isShared_1297_ == 0)
{
lean_ctor_set(v___x_1296_, 0, v___x_1304_);
v___x_1306_ = v___x_1296_;
goto v_reusejp_1305_;
}
else
{
lean_object* v_reuseFailAlloc_1307_; 
v_reuseFailAlloc_1307_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1307_, 0, v___x_1304_);
v___x_1306_ = v_reuseFailAlloc_1307_;
goto v_reusejp_1305_;
}
v_reusejp_1305_:
{
return v___x_1306_;
}
}
}
}
}
else
{
lean_object* v_ks_1336_; lean_object* v_vs_1337_; lean_object* v___x_1339_; uint8_t v_isShared_1340_; uint8_t v_isSharedCheck_1355_; 
v_ks_1336_ = lean_ctor_get(v_x_1284_, 0);
v_vs_1337_ = lean_ctor_get(v_x_1284_, 1);
v_isSharedCheck_1355_ = !lean_is_exclusive(v_x_1284_);
if (v_isSharedCheck_1355_ == 0)
{
v___x_1339_ = v_x_1284_;
v_isShared_1340_ = v_isSharedCheck_1355_;
goto v_resetjp_1338_;
}
else
{
lean_inc(v_vs_1337_);
lean_inc(v_ks_1336_);
lean_dec(v_x_1284_);
v___x_1339_ = lean_box(0);
v_isShared_1340_ = v_isSharedCheck_1355_;
goto v_resetjp_1338_;
}
v_resetjp_1338_:
{
lean_object* v___x_1342_; 
if (v_isShared_1340_ == 0)
{
v___x_1342_ = v___x_1339_;
goto v_reusejp_1341_;
}
else
{
lean_object* v_reuseFailAlloc_1354_; 
v_reuseFailAlloc_1354_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1354_, 0, v_ks_1336_);
lean_ctor_set(v_reuseFailAlloc_1354_, 1, v_vs_1337_);
v___x_1342_ = v_reuseFailAlloc_1354_;
goto v_reusejp_1341_;
}
v_reusejp_1341_:
{
lean_object* v_newNode_1343_; size_t v___x_1344_; uint8_t v___x_1345_; 
v_newNode_1343_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2_spec__4___redArg(v___x_1342_, v_x_1287_, v_x_1288_);
v___x_1344_ = ((size_t)7ULL);
v___x_1345_ = lean_usize_dec_le(v___x_1344_, v_x_1286_);
if (v___x_1345_ == 0)
{
lean_object* v___x_1346_; lean_object* v___x_1347_; uint8_t v___x_1348_; 
v___x_1346_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1343_);
v___x_1347_ = lean_unsigned_to_nat(4u);
v___x_1348_ = lean_nat_dec_lt(v___x_1346_, v___x_1347_);
lean_dec(v___x_1346_);
if (v___x_1348_ == 0)
{
lean_object* v_ks_1349_; lean_object* v_vs_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; 
v_ks_1349_ = lean_ctor_get(v_newNode_1343_, 0);
lean_inc_ref(v_ks_1349_);
v_vs_1350_ = lean_ctor_get(v_newNode_1343_, 1);
lean_inc_ref(v_vs_1350_);
lean_dec_ref(v_newNode_1343_);
v___x_1351_ = lean_unsigned_to_nat(0u);
v___x_1352_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_1353_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2_spec__5___redArg(v_x_1286_, v_ks_1349_, v_vs_1350_, v___x_1351_, v___x_1352_);
lean_dec_ref(v_vs_1350_);
lean_dec_ref(v_ks_1349_);
return v___x_1353_;
}
else
{
return v_newNode_1343_;
}
}
else
{
return v_newNode_1343_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2_spec__5___redArg(size_t v_depth_1356_, lean_object* v_keys_1357_, lean_object* v_vals_1358_, lean_object* v_i_1359_, lean_object* v_entries_1360_){
_start:
{
lean_object* v___x_1361_; uint8_t v___x_1362_; 
v___x_1361_ = lean_array_get_size(v_keys_1357_);
v___x_1362_ = lean_nat_dec_lt(v_i_1359_, v___x_1361_);
if (v___x_1362_ == 0)
{
lean_dec(v_i_1359_);
return v_entries_1360_;
}
else
{
lean_object* v_k_1363_; lean_object* v_v_1364_; uint64_t v___x_1365_; size_t v_h_1366_; size_t v___x_1367_; lean_object* v___x_1368_; size_t v___x_1369_; size_t v___x_1370_; size_t v___x_1371_; size_t v_h_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; 
v_k_1363_ = lean_array_fget_borrowed(v_keys_1357_, v_i_1359_);
v_v_1364_ = lean_array_fget_borrowed(v_vals_1358_, v_i_1359_);
v___x_1365_ = l_Lean_instHashableMVarId_hash(v_k_1363_);
v_h_1366_ = lean_uint64_to_usize(v___x_1365_);
v___x_1367_ = ((size_t)5ULL);
v___x_1368_ = lean_unsigned_to_nat(1u);
v___x_1369_ = ((size_t)1ULL);
v___x_1370_ = lean_usize_sub(v_depth_1356_, v___x_1369_);
v___x_1371_ = lean_usize_mul(v___x_1367_, v___x_1370_);
v_h_1372_ = lean_usize_shift_right(v_h_1366_, v___x_1371_);
v___x_1373_ = lean_nat_add(v_i_1359_, v___x_1368_);
lean_dec(v_i_1359_);
lean_inc(v_v_1364_);
lean_inc(v_k_1363_);
v___x_1374_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2___redArg(v_entries_1360_, v_h_1372_, v_depth_1356_, v_k_1363_, v_v_1364_);
v_i_1359_ = v___x_1373_;
v_entries_1360_ = v___x_1374_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2_spec__5___redArg___boxed(lean_object* v_depth_1376_, lean_object* v_keys_1377_, lean_object* v_vals_1378_, lean_object* v_i_1379_, lean_object* v_entries_1380_){
_start:
{
size_t v_depth_boxed_1381_; lean_object* v_res_1382_; 
v_depth_boxed_1381_ = lean_unbox_usize(v_depth_1376_);
lean_dec(v_depth_1376_);
v_res_1382_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2_spec__5___redArg(v_depth_boxed_1381_, v_keys_1377_, v_vals_1378_, v_i_1379_, v_entries_1380_);
lean_dec_ref(v_vals_1378_);
lean_dec_ref(v_keys_1377_);
return v_res_1382_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_x_1383_, lean_object* v_x_1384_, lean_object* v_x_1385_, lean_object* v_x_1386_, lean_object* v_x_1387_){
_start:
{
size_t v_x_1691__boxed_1388_; size_t v_x_1692__boxed_1389_; lean_object* v_res_1390_; 
v_x_1691__boxed_1388_ = lean_unbox_usize(v_x_1384_);
lean_dec(v_x_1384_);
v_x_1692__boxed_1389_ = lean_unbox_usize(v_x_1385_);
lean_dec(v_x_1385_);
v_res_1390_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2___redArg(v_x_1383_, v_x_1691__boxed_1388_, v_x_1692__boxed_1389_, v_x_1386_, v_x_1387_);
return v_res_1390_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0___redArg(lean_object* v_x_1391_, lean_object* v_x_1392_, lean_object* v_x_1393_){
_start:
{
uint64_t v___x_1394_; size_t v___x_1395_; size_t v___x_1396_; lean_object* v___x_1397_; 
v___x_1394_ = l_Lean_instHashableMVarId_hash(v_x_1392_);
v___x_1395_ = lean_uint64_to_usize(v___x_1394_);
v___x_1396_ = ((size_t)1ULL);
v___x_1397_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2___redArg(v_x_1391_, v___x_1395_, v___x_1396_, v_x_1392_, v_x_1393_);
return v___x_1397_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0___redArg(lean_object* v_mvarId_1398_, lean_object* v_val_1399_, lean_object* v___y_1400_){
_start:
{
lean_object* v___x_1402_; lean_object* v_mctx_1403_; lean_object* v_cache_1404_; lean_object* v_zetaDeltaFVarIds_1405_; lean_object* v_postponed_1406_; lean_object* v_diag_1407_; lean_object* v___x_1409_; uint8_t v_isShared_1410_; uint8_t v_isSharedCheck_1436_; 
v___x_1402_ = lean_st_ref_take(v___y_1400_);
v_mctx_1403_ = lean_ctor_get(v___x_1402_, 0);
v_cache_1404_ = lean_ctor_get(v___x_1402_, 1);
v_zetaDeltaFVarIds_1405_ = lean_ctor_get(v___x_1402_, 2);
v_postponed_1406_ = lean_ctor_get(v___x_1402_, 3);
v_diag_1407_ = lean_ctor_get(v___x_1402_, 4);
v_isSharedCheck_1436_ = !lean_is_exclusive(v___x_1402_);
if (v_isSharedCheck_1436_ == 0)
{
v___x_1409_ = v___x_1402_;
v_isShared_1410_ = v_isSharedCheck_1436_;
goto v_resetjp_1408_;
}
else
{
lean_inc(v_diag_1407_);
lean_inc(v_postponed_1406_);
lean_inc(v_zetaDeltaFVarIds_1405_);
lean_inc(v_cache_1404_);
lean_inc(v_mctx_1403_);
lean_dec(v___x_1402_);
v___x_1409_ = lean_box(0);
v_isShared_1410_ = v_isSharedCheck_1436_;
goto v_resetjp_1408_;
}
v_resetjp_1408_:
{
lean_object* v_depth_1411_; lean_object* v_levelAssignDepth_1412_; lean_object* v_lmvarCounter_1413_; lean_object* v_mvarCounter_1414_; lean_object* v_lDecls_1415_; lean_object* v_decls_1416_; lean_object* v_userNames_1417_; lean_object* v_lAssignment_1418_; lean_object* v_eAssignment_1419_; lean_object* v_dAssignment_1420_; lean_object* v_instanceTypedMVars_1421_; lean_object* v___x_1423_; uint8_t v_isShared_1424_; uint8_t v_isSharedCheck_1435_; 
v_depth_1411_ = lean_ctor_get(v_mctx_1403_, 0);
v_levelAssignDepth_1412_ = lean_ctor_get(v_mctx_1403_, 1);
v_lmvarCounter_1413_ = lean_ctor_get(v_mctx_1403_, 2);
v_mvarCounter_1414_ = lean_ctor_get(v_mctx_1403_, 3);
v_lDecls_1415_ = lean_ctor_get(v_mctx_1403_, 4);
v_decls_1416_ = lean_ctor_get(v_mctx_1403_, 5);
v_userNames_1417_ = lean_ctor_get(v_mctx_1403_, 6);
v_lAssignment_1418_ = lean_ctor_get(v_mctx_1403_, 7);
v_eAssignment_1419_ = lean_ctor_get(v_mctx_1403_, 8);
v_dAssignment_1420_ = lean_ctor_get(v_mctx_1403_, 9);
v_instanceTypedMVars_1421_ = lean_ctor_get(v_mctx_1403_, 10);
v_isSharedCheck_1435_ = !lean_is_exclusive(v_mctx_1403_);
if (v_isSharedCheck_1435_ == 0)
{
v___x_1423_ = v_mctx_1403_;
v_isShared_1424_ = v_isSharedCheck_1435_;
goto v_resetjp_1422_;
}
else
{
lean_inc(v_instanceTypedMVars_1421_);
lean_inc(v_dAssignment_1420_);
lean_inc(v_eAssignment_1419_);
lean_inc(v_lAssignment_1418_);
lean_inc(v_userNames_1417_);
lean_inc(v_decls_1416_);
lean_inc(v_lDecls_1415_);
lean_inc(v_mvarCounter_1414_);
lean_inc(v_lmvarCounter_1413_);
lean_inc(v_levelAssignDepth_1412_);
lean_inc(v_depth_1411_);
lean_dec(v_mctx_1403_);
v___x_1423_ = lean_box(0);
v_isShared_1424_ = v_isSharedCheck_1435_;
goto v_resetjp_1422_;
}
v_resetjp_1422_:
{
lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1428_; 
v___x_1425_ = lean_box(0);
v___x_1426_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0___redArg(v_eAssignment_1419_, v_mvarId_1398_, v_val_1399_);
if (v_isShared_1424_ == 0)
{
lean_ctor_set(v___x_1423_, 8, v___x_1426_);
v___x_1428_ = v___x_1423_;
goto v_reusejp_1427_;
}
else
{
lean_object* v_reuseFailAlloc_1434_; 
v_reuseFailAlloc_1434_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1434_, 0, v_depth_1411_);
lean_ctor_set(v_reuseFailAlloc_1434_, 1, v_levelAssignDepth_1412_);
lean_ctor_set(v_reuseFailAlloc_1434_, 2, v_lmvarCounter_1413_);
lean_ctor_set(v_reuseFailAlloc_1434_, 3, v_mvarCounter_1414_);
lean_ctor_set(v_reuseFailAlloc_1434_, 4, v_lDecls_1415_);
lean_ctor_set(v_reuseFailAlloc_1434_, 5, v_decls_1416_);
lean_ctor_set(v_reuseFailAlloc_1434_, 6, v_userNames_1417_);
lean_ctor_set(v_reuseFailAlloc_1434_, 7, v_lAssignment_1418_);
lean_ctor_set(v_reuseFailAlloc_1434_, 8, v___x_1426_);
lean_ctor_set(v_reuseFailAlloc_1434_, 9, v_dAssignment_1420_);
lean_ctor_set(v_reuseFailAlloc_1434_, 10, v_instanceTypedMVars_1421_);
v___x_1428_ = v_reuseFailAlloc_1434_;
goto v_reusejp_1427_;
}
v_reusejp_1427_:
{
lean_object* v___x_1430_; 
if (v_isShared_1410_ == 0)
{
lean_ctor_set(v___x_1409_, 0, v___x_1428_);
v___x_1430_ = v___x_1409_;
goto v_reusejp_1429_;
}
else
{
lean_object* v_reuseFailAlloc_1433_; 
v_reuseFailAlloc_1433_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1433_, 0, v___x_1428_);
lean_ctor_set(v_reuseFailAlloc_1433_, 1, v_cache_1404_);
lean_ctor_set(v_reuseFailAlloc_1433_, 2, v_zetaDeltaFVarIds_1405_);
lean_ctor_set(v_reuseFailAlloc_1433_, 3, v_postponed_1406_);
lean_ctor_set(v_reuseFailAlloc_1433_, 4, v_diag_1407_);
v___x_1430_ = v_reuseFailAlloc_1433_;
goto v_reusejp_1429_;
}
v_reusejp_1429_:
{
lean_object* v___x_1431_; uint8_t v_tag_1432_; 
v___x_1431_ = lean_st_ref_put(v___y_1400_, v___x_1430_);
v_tag_1432_ = 0;
struct lean_results_1 _res = {v___x_1425_, v_tag_1432_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0___redArg___boxed(lean_object* v_mvarId_1437_, lean_object* v_val_1438_, lean_object* v___y_1439_, lean_object* v___y_1440_){
_start:
{
lean_object* v_res_1441_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0___redArg(v_mvarId_1437_, v_val_1438_, v___y_1439_);
v_res_1441_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1441_, 0, _res.v0);
}
lean_dec(v___y_1439_);
return v_res_1441_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__2(lean_object* v_as_1442_, size_t v_i_1443_, size_t v_stop_1444_, lean_object* v_b_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_){
_start:
{
uint8_t v___x_1451_; 
v___x_1451_ = lean_usize_dec_eq(v_i_1443_, v_stop_1444_);
if (v___x_1451_ == 0)
{
lean_object* v___x_1452_; lean_object* v___y_1453_; uint8_t v___y_1454_; 
v___x_1452_ = lean_array_uget_borrowed(v_as_1442_, v_i_1443_);
lean_inc(v___x_1452_);
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v___x_1452_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_);
v___y_1453_ = _res.v0;
v___y_1454_ = _res.v1;
}
if (v___y_1454_ == 0)
{
lean_object* v_type_1455_; lean_object* v___x_1456_; lean_object* v___y_1457_; uint8_t v___y_1458_; 
v_type_1455_ = lean_ctor_get(v___y_1453_, 2);
lean_inc_ref(v_type_1455_);
lean_dec(v___y_1453_);
v___x_1456_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_synthInstance(v_type_1455_, v___x_1456_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_);
v___y_1457_ = _res.v0;
v___y_1458_ = _res.v1;
}
if (v___y_1458_ == 0)
{
lean_object* v___y_1459_; uint8_t v___y_1460_; 
lean_inc(v___x_1452_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0___redArg(v___x_1452_, v___y_1457_, v___y_1447_);
v___y_1459_ = _res.v0;
v___y_1460_ = _res.v1;
}
if (v___y_1460_ == 0)
{
size_t v___x_1461_; size_t v___x_1462_; 
v___x_1461_ = ((size_t)1ULL);
v___x_1462_ = lean_usize_add(v_i_1443_, v___x_1461_);
v_i_1443_ = v___x_1462_;
v_b_1445_ = v___y_1459_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1459_, v___y_1460_};
return _res;
}
}
else
{
uint8_t v_tag_1465_; 
v_tag_1465_ = 1;
struct lean_results_1 _res = {v___y_1457_, v_tag_1465_};
return _res;
}
}
else
{
uint8_t v_tag_1466_; 
v_tag_1466_ = 1;
struct lean_results_1 _res = {v___y_1453_, v_tag_1466_};
return _res;
}
}
else
{
uint8_t v_tag_1467_; 
v_tag_1467_ = 0;
struct lean_results_1 _res = {v_b_1445_, v_tag_1467_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__2___boxed(lean_object* v_as_1468_, lean_object* v_i_1469_, lean_object* v_stop_1470_, lean_object* v_b_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_){
_start:
{
size_t v_i_boxed_1477_; size_t v_stop_boxed_1478_; lean_object* v_res_1479_; 
v_i_boxed_1477_ = lean_unbox_usize(v_i_1469_);
lean_dec(v_i_1469_);
v_stop_boxed_1478_ = lean_unbox_usize(v_stop_1470_);
lean_dec(v_stop_1470_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__2(v_as_1468_, v_i_boxed_1477_, v_stop_boxed_1478_, v_b_1471_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_);
v_res_1479_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1479_, 0, _res.v0);
}
lean_dec(v___y_1475_);
lean_dec_ref(v___y_1474_);
lean_dec(v___y_1473_);
lean_dec_ref(v___y_1472_);
lean_dec_ref(v_as_1468_);
return v_res_1479_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal(lean_object* v_methodName_1485_, lean_object* v_f_1486_, lean_object* v_args_1487_, lean_object* v_instMVars_1488_, lean_object* v_a_1489_, lean_object* v_a_1490_, lean_object* v_a_1491_, lean_object* v_a_1492_){
_start:
{
lean_object* v___x_1509_; lean_object* v___x_1510_; uint8_t v___x_1511_; 
v___x_1509_ = lean_unsigned_to_nat(0u);
v___x_1510_ = lean_array_get_size(v_instMVars_1488_);
v___x_1511_ = lean_nat_dec_lt(v___x_1509_, v___x_1510_);
if (v___x_1511_ == 0)
{
goto v___jp_1494_;
}
else
{
lean_object* v___x_1512_; size_t v___x_1513_; size_t v___x_1514_; lean_object* v___y_1515_; uint8_t v___y_1516_; 
v___x_1512_ = lean_box(0);
v___x_1513_ = ((size_t)0ULL);
v___x_1514_ = lean_usize_of_nat(v___x_1510_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__2(v_instMVars_1488_, v___x_1513_, v___x_1514_, v___x_1512_, v_a_1489_, v_a_1490_, v_a_1491_, v_a_1492_);
v___y_1515_ = _res.v0;
v___y_1516_ = _res.v1;
}
if (v___y_1516_ == 0)
{
lean_dec(v___y_1515_);
goto v___jp_1494_;
}
else
{
uint8_t v_tag_1517_; 
lean_dec_ref(v_f_1486_);
lean_dec(v_methodName_1485_);
v_tag_1517_ = 1;
struct lean_results_1 _res = {v___y_1515_, v_tag_1517_};
return _res;
}
}
v___jp_1494_:
{
lean_object* v___x_1495_; lean_object* v___y_1496_; uint8_t v___y_1497_; lean_object* v___y_1498_; uint8_t v___y_1499_; 
v___x_1495_ = l_Lean_mkAppN(v_f_1486_, v_args_1487_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__1___redArg(v___x_1495_, v_a_1490_);
v___y_1496_ = _res.v0;
v___y_1497_ = _res.v1;
}
lean_inc(v___y_1496_);
{
struct lean_results_1 _res = l_Lean_Meta_hasAssignableMVar(v___y_1496_, v_a_1489_, v_a_1490_, v_a_1491_, v_a_1492_);
v___y_1498_ = _res.v0;
v___y_1499_ = _res.v1;
}
if (v___y_1499_ == 0)
{
uint8_t v___x_1500_; 
v___x_1500_ = lean_unbox(v___y_1498_);
lean_dec(v___y_1498_);
if (v___x_1500_ == 0)
{
uint8_t v_tag_1501_; 
lean_dec(v_methodName_1485_);
v_tag_1501_ = 0;
struct lean_results_1 _res = {v___y_1496_, v_tag_1501_};
return _res;
}
else
{
lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___y_1505_; uint8_t v___y_1506_; uint8_t v_tag_1507_; 
v___x_1502_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal___closed__2));
v___x_1503_ = l_Lean_indentExpr(v___y_1496_);
v___x_1504_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1504_, 0, v___x_1502_);
lean_ctor_set(v___x_1504_, 1, v___x_1503_);
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v_methodName_1485_, v___x_1504_, v_a_1489_, v_a_1490_, v_a_1491_, v_a_1492_);
v___y_1505_ = _res.v0;
v___y_1506_ = _res.v1;
}
v_tag_1507_ = 1;
struct lean_results_1 _res = {v___y_1505_, v_tag_1507_};
return _res;
}
}
else
{
uint8_t v_tag_1508_; 
lean_dec(v___y_1496_);
lean_dec(v_methodName_1485_);
v_tag_1508_ = 1;
struct lean_results_1 _res = {v___y_1498_, v_tag_1508_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal___boxed(lean_object* v_methodName_1518_, lean_object* v_f_1519_, lean_object* v_args_1520_, lean_object* v_instMVars_1521_, lean_object* v_a_1522_, lean_object* v_a_1523_, lean_object* v_a_1524_, lean_object* v_a_1525_, lean_object* v_a_1526_){
_start:
{
lean_object* v_res_1527_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal(v_methodName_1518_, v_f_1519_, v_args_1520_, v_instMVars_1521_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_);
v_res_1527_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1527_, 0, _res.v0);
}
lean_dec(v_a_1525_);
lean_dec_ref(v_a_1524_);
lean_dec(v_a_1523_);
lean_dec_ref(v_a_1522_);
lean_dec_ref(v_instMVars_1521_);
lean_dec_ref(v_args_1520_);
return v_res_1527_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0(lean_object* v_mvarId_1528_, lean_object* v_val_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_){
_start:
{
return l_Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0___redArg(v_mvarId_1528_, v_val_1529_, v___y_1531_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0___boxed(lean_object* v_mvarId_1537_, lean_object* v_val_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_){
_start:
{
lean_object* v_res_1544_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0(v_mvarId_1537_, v_val_1538_, v___y_1539_, v___y_1540_, v___y_1541_, v___y_1542_);
v_res_1544_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1544_, 0, _res.v0);
}
lean_dec(v___y_1542_);
lean_dec_ref(v___y_1541_);
lean_dec(v___y_1540_);
lean_dec_ref(v___y_1539_);
return v_res_1544_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0(lean_object* v_00_u03b2_1545_, lean_object* v_x_1546_, lean_object* v_x_1547_, lean_object* v_x_1548_){
_start:
{
lean_object* v___x_1549_; 
v___x_1549_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0___redArg(v_x_1546_, v_x_1547_, v_x_1548_);
return v___x_1549_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1550_, lean_object* v_x_1551_, size_t v_x_1552_, size_t v_x_1553_, lean_object* v_x_1554_, lean_object* v_x_1555_){
_start:
{
lean_object* v___x_1556_; 
v___x_1556_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2___redArg(v_x_1551_, v_x_1552_, v_x_1553_, v_x_1554_, v_x_1555_);
return v___x_1556_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1557_, lean_object* v_x_1558_, lean_object* v_x_1559_, lean_object* v_x_1560_, lean_object* v_x_1561_, lean_object* v_x_1562_){
_start:
{
size_t v_x_2069__boxed_1563_; size_t v_x_2070__boxed_1564_; lean_object* v_res_1565_; 
v_x_2069__boxed_1563_ = lean_unbox_usize(v_x_1559_);
lean_dec(v_x_1559_);
v_x_2070__boxed_1564_ = lean_unbox_usize(v_x_1560_);
lean_dec(v_x_1560_);
v_res_1565_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2(v_00_u03b2_1557_, v_x_1558_, v_x_2069__boxed_1563_, v_x_2070__boxed_1564_, v_x_1561_, v_x_1562_);
return v_res_1565_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2_spec__4(lean_object* v_00_u03b2_1566_, lean_object* v_n_1567_, lean_object* v_k_1568_, lean_object* v_v_1569_){
_start:
{
lean_object* v___x_1570_; 
v___x_1570_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2_spec__4___redArg(v_n_1567_, v_k_1568_, v_v_1569_);
return v___x_1570_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2_spec__5(lean_object* v_00_u03b2_1571_, size_t v_depth_1572_, lean_object* v_keys_1573_, lean_object* v_vals_1574_, lean_object* v_heq_1575_, lean_object* v_i_1576_, lean_object* v_entries_1577_){
_start:
{
lean_object* v___x_1578_; 
v___x_1578_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2_spec__5___redArg(v_depth_1572_, v_keys_1573_, v_vals_1574_, v_i_1576_, v_entries_1577_);
return v___x_1578_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2_spec__5___boxed(lean_object* v_00_u03b2_1579_, lean_object* v_depth_1580_, lean_object* v_keys_1581_, lean_object* v_vals_1582_, lean_object* v_heq_1583_, lean_object* v_i_1584_, lean_object* v_entries_1585_){
_start:
{
size_t v_depth_boxed_1586_; lean_object* v_res_1587_; 
v_depth_boxed_1586_ = lean_unbox_usize(v_depth_1580_);
lean_dec(v_depth_1580_);
v_res_1587_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2_spec__5(v_00_u03b2_1579_, v_depth_boxed_1586_, v_keys_1581_, v_vals_1582_, v_heq_1583_, v_i_1584_, v_entries_1585_);
lean_dec_ref(v_vals_1582_);
lean_dec_ref(v_keys_1581_);
return v_res_1587_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_1588_, lean_object* v_x_1589_, lean_object* v_x_1590_, lean_object* v_x_1591_, lean_object* v_x_1592_){
_start:
{
lean_object* v___x_1593_; 
v___x_1593_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(v_x_1589_, v_x_1590_, v_x_1591_, v_x_1592_);
return v___x_1593_;
}
}
static lean_object* _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__3(void){
_start:
{
lean_object* v___x_1598_; lean_object* v___x_1599_; 
v___x_1598_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__2));
v___x_1599_ = l_Lean_stringToMessageData(v___x_1598_);
return v___x_1599_;
}
}
static lean_object* _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__5(void){
_start:
{
lean_object* v___x_1601_; lean_object* v___x_1602_; 
v___x_1601_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__4));
v___x_1602_ = l_Lean_stringToMessageData(v___x_1601_);
return v___x_1602_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop(lean_object* v_f_1608_, lean_object* v_xs_1609_, lean_object* v_type_1610_, lean_object* v_i_1611_, lean_object* v_j_1612_, lean_object* v_args_1613_, lean_object* v_instMVars_1614_, lean_object* v_a_1615_, lean_object* v_a_1616_, lean_object* v_a_1617_, lean_object* v_a_1618_){
_start:
{
lean_object* v___x_1620_; uint8_t v___x_1621_; 
v___x_1620_ = lean_array_get_size(v_xs_1609_);
v___x_1621_ = lean_nat_dec_le(v___x_1620_, v_i_1611_);
if (v___x_1621_ == 0)
{
if (lean_ptr_tag(v_type_1610_) == 7)
{
lean_object* v_binderName_1622_; lean_object* v_binderType_1623_; lean_object* v_body_1624_; uint8_t v_binderInfo_1625_; lean_object* v___x_1626_; lean_object* v_d_1627_; lean_object* v___y_1629_; lean_object* v___y_1630_; lean_object* v___y_1631_; lean_object* v___y_1632_; 
v_binderName_1622_ = lean_ctor_get(v_type_1610_, 0);
lean_inc(v_binderName_1622_);
v_binderType_1623_ = lean_ctor_get(v_type_1610_, 1);
lean_inc_ref(v_binderType_1623_);
v_body_1624_ = lean_ctor_get(v_type_1610_, 2);
lean_inc_ref(v_body_1624_);
v_binderInfo_1625_ = lean_ctor_get_uint8(v_type_1610_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_type_1610_, 3);
v___x_1626_ = lean_array_get_size(v_args_1613_);
v_d_1627_ = lean_expr_instantiate_rev_range(v_binderType_1623_, v_j_1612_, v___x_1626_, v_args_1613_);
lean_dec_ref(v_binderType_1623_);
switch(v_binderInfo_1625_)
{
case 1:
{
v___y_1629_ = v_a_1615_;
v___y_1630_ = v_a_1616_;
v___y_1631_ = v_a_1617_;
v___y_1632_ = v_a_1618_;
goto v___jp_1628_;
}
case 2:
{
v___y_1629_ = v_a_1615_;
v___y_1630_ = v_a_1616_;
v___y_1631_ = v_a_1617_;
v___y_1632_ = v_a_1618_;
goto v___jp_1628_;
}
case 3:
{
lean_object* v___x_1640_; uint8_t v___x_1641_; lean_object* v___y_1642_; uint8_t v___y_1643_; 
v___x_1640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1640_, 0, v_d_1627_);
v___x_1641_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_1640_, v___x_1641_, v_binderName_1622_, v_a_1615_, v_a_1616_, v_a_1617_, v_a_1618_);
v___y_1642_ = _res.v0;
v___y_1643_ = _res.v1;
}
if (v___y_1643_ == 0)
{
lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; 
lean_inc(v___y_1642_);
v___x_1644_ = lean_array_push(v_args_1613_, v___y_1642_);
v___x_1645_ = l_Lean_Expr_mvarId_x21(v___y_1642_);
lean_dec(v___y_1642_);
v___x_1646_ = lean_array_push(v_instMVars_1614_, v___x_1645_);
v_type_1610_ = v_body_1624_;
v_args_1613_ = v___x_1644_;
v_instMVars_1614_ = v___x_1646_;
goto _start;
}
else
{
lean_dec_ref(v_body_1624_);
lean_dec_ref(v_instMVars_1614_);
lean_dec_ref(v_args_1613_);
lean_dec(v_j_1612_);
lean_dec(v_i_1611_);
lean_dec_ref(v_f_1608_);
struct lean_results_1 _res = {v___y_1642_, v___y_1643_};
return _res;
}
}
default: 
{
lean_object* v_x_1649_; lean_object* v___y_1651_; lean_object* v___x_1664_; 
lean_dec(v_binderName_1622_);
v_x_1649_ = lean_array_fget_borrowed(v_xs_1609_, v_i_1611_);
lean_inc(v_x_1649_);
v___x_1664_ = lean_infer_type(v_x_1649_, v_a_1615_, v_a_1616_, v_a_1617_, v_a_1618_);
if (lean_ptr_tag(v___x_1664_) == 0)
{
lean_object* v_a_1665_; lean_object* v___x_1666_; uint8_t v_transparency_1667_; uint8_t v___x_1668_; uint8_t v___x_1669_; 
v_a_1665_ = lean_ctor_get(v___x_1664_, 0);
lean_inc(v_a_1665_);
lean_dec_ref_known(v___x_1664_, 1);
v___x_1666_ = l_Lean_Meta_Context_config(v_a_1615_);
v_transparency_1667_ = lean_ctor_get_uint8(v___x_1666_, 9);
lean_dec_ref(v___x_1666_);
v___x_1668_ = 1;
v___x_1669_ = l_Lean_Meta_TransparencyMode_lt(v_transparency_1667_, v___x_1668_);
if (v___x_1669_ == 0)
{
lean_object* v___x_1670_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_d_1627_, v_a_1665_, v_a_1615_, v_a_1616_, v_a_1617_, v_a_1618_);
v___x_1670_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1670_, 0, _res.v0);
}
v___y_1651_ = v___x_1670_;
goto v___jp_1650_;
}
else
{
lean_object* v_keyedConfig_1671_; uint8_t v_trackZetaDelta_1672_; lean_object* v_zetaDeltaSet_1673_; lean_object* v_lctx_1674_; lean_object* v_localInstances_1675_; lean_object* v_defEqCtx_x3f_1676_; lean_object* v_synthPendingDepth_1677_; lean_object* v_customCanUnfoldPredicate_x3f_1678_; uint8_t v_univApprox_1679_; uint8_t v_inTypeClassResolution_1680_; uint8_t v_cacheInferType_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; 
v_keyedConfig_1671_ = lean_ctor_get(v_a_1615_, 0);
v_trackZetaDelta_1672_ = lean_ctor_get_uint8(v_a_1615_, sizeof(void*)*7);
v_zetaDeltaSet_1673_ = lean_ctor_get(v_a_1615_, 1);
v_lctx_1674_ = lean_ctor_get(v_a_1615_, 2);
v_localInstances_1675_ = lean_ctor_get(v_a_1615_, 3);
v_defEqCtx_x3f_1676_ = lean_ctor_get(v_a_1615_, 4);
v_synthPendingDepth_1677_ = lean_ctor_get(v_a_1615_, 5);
v_customCanUnfoldPredicate_x3f_1678_ = lean_ctor_get(v_a_1615_, 6);
v_univApprox_1679_ = lean_ctor_get_uint8(v_a_1615_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1680_ = lean_ctor_get_uint8(v_a_1615_, sizeof(void*)*7 + 2);
v_cacheInferType_1681_ = lean_ctor_get_uint8(v_a_1615_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_1671_);
v___x_1682_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_1668_, v_keyedConfig_1671_);
lean_inc(v_customCanUnfoldPredicate_x3f_1678_);
lean_inc(v_synthPendingDepth_1677_);
lean_inc(v_defEqCtx_x3f_1676_);
lean_inc_ref(v_localInstances_1675_);
lean_inc_ref(v_lctx_1674_);
lean_inc(v_zetaDeltaSet_1673_);
v___x_1683_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1683_, 0, v___x_1682_);
lean_ctor_set(v___x_1683_, 1, v_zetaDeltaSet_1673_);
lean_ctor_set(v___x_1683_, 2, v_lctx_1674_);
lean_ctor_set(v___x_1683_, 3, v_localInstances_1675_);
lean_ctor_set(v___x_1683_, 4, v_defEqCtx_x3f_1676_);
lean_ctor_set(v___x_1683_, 5, v_synthPendingDepth_1677_);
lean_ctor_set(v___x_1683_, 6, v_customCanUnfoldPredicate_x3f_1678_);
lean_ctor_set_uint8(v___x_1683_, sizeof(void*)*7, v_trackZetaDelta_1672_);
lean_ctor_set_uint8(v___x_1683_, sizeof(void*)*7 + 1, v_univApprox_1679_);
lean_ctor_set_uint8(v___x_1683_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1680_);
lean_ctor_set_uint8(v___x_1683_, sizeof(void*)*7 + 3, v_cacheInferType_1681_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_d_1627_, v_a_1665_, v___x_1683_, v_a_1616_, v_a_1617_, v_a_1618_);
v___x_1684_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1684_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1683_, 7);
v___y_1651_ = v___x_1684_;
goto v___jp_1650_;
}
}
else
{
lean_dec_ref(v_d_1627_);
lean_dec_ref(v_body_1624_);
lean_dec_ref(v_instMVars_1614_);
lean_dec_ref(v_args_1613_);
lean_dec(v_j_1612_);
lean_dec(v_i_1611_);
lean_dec_ref(v_f_1608_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1664_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1664_);
lean_dec_ref(v___x_1664_);
return _res;
}
v___jp_1650_:
{
if (lean_ptr_tag(v___y_1651_) == 0)
{
lean_object* v_a_1652_; uint8_t v___x_1653_; 
v_a_1652_ = lean_ctor_get(v___y_1651_, 0);
lean_inc(v_a_1652_);
lean_dec_ref_known(v___y_1651_, 1);
v___x_1653_ = lean_unbox(v_a_1652_);
lean_dec(v_a_1652_);
if (v___x_1653_ == 0)
{
lean_object* v___x_1654_; 
lean_dec_ref(v_body_1624_);
lean_dec_ref(v_instMVars_1614_);
lean_dec(v_j_1612_);
lean_dec(v_i_1611_);
v___x_1654_ = l_Lean_mkAppN(v_f_1608_, v_args_1613_);
lean_dec_ref(v_args_1613_);
lean_inc(v_x_1649_);
return l_Lean_Meta_throwAppTypeMismatch___redArg(v___x_1654_, v_x_1649_, v_a_1615_, v_a_1616_, v_a_1617_, v_a_1618_);
}
else
{
lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; 
v___x_1657_ = lean_unsigned_to_nat(1u);
v___x_1658_ = lean_nat_add(v_i_1611_, v___x_1657_);
lean_dec(v_i_1611_);
lean_inc(v_x_1649_);
v___x_1659_ = lean_array_push(v_args_1613_, v_x_1649_);
v_type_1610_ = v_body_1624_;
v_i_1611_ = v___x_1658_;
v_args_1613_ = v___x_1659_;
goto _start;
}
}
else
{
lean_object* v_a_1662_; uint8_t v_tag_1663_; 
lean_dec_ref(v_body_1624_);
lean_dec_ref(v_instMVars_1614_);
lean_dec_ref(v_args_1613_);
lean_dec(v_j_1612_);
lean_dec(v_i_1611_);
lean_dec_ref(v_f_1608_);
v_a_1662_ = lean_ctor_get(v___y_1651_, 0);
lean_inc(v_a_1662_);
lean_dec_ref_known(v___y_1651_, 1);
v_tag_1663_ = 1;
struct lean_results_1 _res = {v_a_1662_, v_tag_1663_};
return _res;
}
}
}
}
v___jp_1628_:
{
lean_object* v___x_1633_; uint8_t v___x_1634_; lean_object* v___y_1635_; uint8_t v___y_1636_; 
v___x_1633_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1633_, 0, v_d_1627_);
v___x_1634_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_1633_, v___x_1634_, v_binderName_1622_, v___y_1629_, v___y_1630_, v___y_1631_, v___y_1632_);
v___y_1635_ = _res.v0;
v___y_1636_ = _res.v1;
}
if (v___y_1636_ == 0)
{
lean_object* v___x_1637_; 
v___x_1637_ = lean_array_push(v_args_1613_, v___y_1635_);
v_type_1610_ = v_body_1624_;
v_args_1613_ = v___x_1637_;
v_a_1615_ = v___y_1629_;
v_a_1616_ = v___y_1630_;
v_a_1617_ = v___y_1631_;
v_a_1618_ = v___y_1632_;
goto _start;
}
else
{
lean_dec_ref(v_body_1624_);
lean_dec_ref(v_instMVars_1614_);
lean_dec_ref(v_args_1613_);
lean_dec(v_j_1612_);
lean_dec(v_i_1611_);
lean_dec_ref(v_f_1608_);
struct lean_results_1 _res = {v___y_1635_, v___y_1636_};
return _res;
}
}
}
else
{
lean_object* v___x_1685_; lean_object* v_type_1686_; lean_object* v___y_1687_; uint8_t v___y_1688_; 
v___x_1685_ = lean_array_get_size(v_args_1613_);
v_type_1686_ = lean_expr_instantiate_rev_range(v_type_1610_, v_j_1612_, v___x_1685_, v_args_1613_);
lean_dec(v_j_1612_);
lean_dec_ref(v_type_1610_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_type_1686_, v_a_1615_, v_a_1616_, v_a_1617_, v_a_1618_);
v___y_1687_ = _res.v0;
v___y_1688_ = _res.v1;
}
if (v___y_1688_ == 0)
{
uint8_t v___x_1689_; 
v___x_1689_ = l_Lean_Expr_isForall(v___y_1687_);
if (v___x_1689_ == 0)
{
lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; lean_object* v___x_1700_; 
lean_dec(v___y_1687_);
lean_dec_ref(v_instMVars_1614_);
lean_dec_ref(v_args_1613_);
lean_dec(v_i_1611_);
v___x_1690_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__1));
v___x_1691_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__3, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__3_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__3);
v___x_1692_ = l_Lean_indentExpr(v_f_1608_);
v___x_1693_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1693_, 0, v___x_1691_);
lean_ctor_set(v___x_1693_, 1, v___x_1692_);
v___x_1694_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__5, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__5_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__5);
v___x_1695_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1695_, 0, v___x_1693_);
lean_ctor_set(v___x_1695_, 1, v___x_1694_);
v___x_1696_ = lean_unsigned_to_nat(0u);
v___x_1697_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__8));
v___x_1698_ = l_Lean_MessageData_arrayExpr_toMessageData(v_xs_1609_, v___x_1696_, v___x_1697_);
v___x_1699_ = l_Lean_indentD(v___x_1698_);
v___x_1700_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1700_, 0, v___x_1695_);
lean_ctor_set(v___x_1700_, 1, v___x_1699_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v___x_1690_, v___x_1700_, v_a_1615_, v_a_1616_, v_a_1617_, v_a_1618_);
}
else
{
v_type_1610_ = v___y_1687_;
v_j_1612_ = v___x_1685_;
goto _start;
}
}
else
{
lean_dec_ref(v_instMVars_1614_);
lean_dec_ref(v_args_1613_);
lean_dec(v_i_1611_);
lean_dec_ref(v_f_1608_);
struct lean_results_1 _res = {v___y_1687_, v___y_1688_};
return _res;
}
}
}
else
{
lean_object* v___x_1705_; lean_object* v___y_1706_; uint8_t v___y_1707_; 
lean_dec(v_j_1612_);
lean_dec(v_i_1611_);
lean_dec_ref(v_type_1610_);
v___x_1705_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__1));
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal(v___x_1705_, v_f_1608_, v_args_1613_, v_instMVars_1614_, v_a_1615_, v_a_1616_, v_a_1617_, v_a_1618_);
v___y_1706_ = _res.v0;
v___y_1707_ = _res.v1;
}
lean_dec_ref(v_instMVars_1614_);
lean_dec_ref(v_args_1613_);
struct lean_results_1 _res = {v___y_1706_, v___y_1707_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___boxed(lean_object* v_f_1708_, lean_object* v_xs_1709_, lean_object* v_type_1710_, lean_object* v_i_1711_, lean_object* v_j_1712_, lean_object* v_args_1713_, lean_object* v_instMVars_1714_, lean_object* v_a_1715_, lean_object* v_a_1716_, lean_object* v_a_1717_, lean_object* v_a_1718_, lean_object* v_a_1719_){
_start:
{
lean_object* v_res_1720_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop(v_f_1708_, v_xs_1709_, v_type_1710_, v_i_1711_, v_j_1712_, v_args_1713_, v_instMVars_1714_, v_a_1715_, v_a_1716_, v_a_1717_, v_a_1718_);
v_res_1720_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1720_, 0, _res.v0);
}
lean_dec(v_a_1718_);
lean_dec_ref(v_a_1717_);
lean_dec(v_a_1716_);
lean_dec_ref(v_a_1715_);
lean_dec_ref(v_xs_1709_);
return v_res_1720_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs(lean_object* v_f_1721_, lean_object* v_fType_1722_, lean_object* v_xs_1723_, lean_object* v_a_1724_, lean_object* v_a_1725_, lean_object* v_a_1726_, lean_object* v_a_1727_){
_start:
{
lean_object* v___x_1729_; lean_object* v___x_1730_; 
v___x_1729_ = lean_unsigned_to_nat(0u);
v___x_1730_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__12));
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop(v_f_1721_, v_xs_1723_, v_fType_1722_, v___x_1729_, v___x_1729_, v___x_1730_, v___x_1730_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs___boxed(lean_object* v_f_1733_, lean_object* v_fType_1734_, lean_object* v_xs_1735_, lean_object* v_a_1736_, lean_object* v_a_1737_, lean_object* v_a_1738_, lean_object* v_a_1739_, lean_object* v_a_1740_){
_start:
{
lean_object* v_res_1741_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs(v_f_1733_, v_fType_1734_, v_xs_1735_, v_a_1736_, v_a_1737_, v_a_1738_, v_a_1739_);
v_res_1741_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1741_, 0, _res.v0);
}
lean_dec(v_a_1739_);
lean_dec_ref(v_a_1738_);
lean_dec(v_a_1737_);
lean_dec_ref(v_a_1736_);
lean_dec_ref(v_xs_1735_);
return v_res_1741_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__1(lean_object* v_x_1742_, lean_object* v_x_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_){
_start:
{
if (!lean_is_scalar(v_x_1742_))
{
lean_object* v_tail_1751_; lean_object* v___x_1753_; uint8_t v_isShared_1754_; uint8_t v_isSharedCheck_1763_; 
v_tail_1751_ = lean_ctor_get(v_x_1742_, 1);
v_isSharedCheck_1763_ = !lean_is_exclusive(v_x_1742_);
if (v_isSharedCheck_1763_ == 0)
{
lean_object* v_unused_1764_; 
v_unused_1764_ = lean_ctor_get(v_x_1742_, 0);
lean_dec(v_unused_1764_);
v___x_1753_ = v_x_1742_;
v_isShared_1754_ = v_isSharedCheck_1763_;
goto v_resetjp_1752_;
}
else
{
lean_inc(v_tail_1751_);
lean_dec(v_x_1742_);
v___x_1753_ = lean_box(0);
v_isShared_1754_ = v_isSharedCheck_1763_;
goto v_resetjp_1752_;
}
v_resetjp_1752_:
{
lean_object* v___y_1755_; uint8_t v___y_1756_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshLevelMVar(v___y_1744_, v___y_1745_, v___y_1746_, v___y_1747_);
v___y_1755_ = _res.v0;
v___y_1756_ = _res.v1;
}
if (v___y_1756_ == 0)
{
lean_object* v___x_1758_; 
if (v_isShared_1754_ == 0)
{
lean_ctor_set(v___x_1753_, 1, v_x_1743_);
lean_ctor_set(v___x_1753_, 0, v___y_1755_);
v___x_1758_ = v___x_1753_;
goto v_reusejp_1757_;
}
else
{
lean_object* v_reuseFailAlloc_1761_; 
v_reuseFailAlloc_1761_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1761_, 0, v___y_1755_);
lean_ctor_set(v_reuseFailAlloc_1761_, 1, v_x_1743_);
v___x_1758_ = v_reuseFailAlloc_1761_;
goto v_reusejp_1757_;
}
v_reusejp_1757_:
{
v_x_1742_ = v_tail_1751_;
v_x_1743_ = v___x_1758_;
goto _start;
}
}
else
{
uint8_t v_tag_1762_; 
lean_del_object(v___x_1753_);
lean_dec(v_tail_1751_);
lean_dec(v_x_1743_);
v_tag_1762_ = 1;
struct lean_results_1 _res = {v___y_1755_, v_tag_1762_};
return _res;
}
}
}
else
{
lean_object* v___x_1749_; uint8_t v_tag_1750_; 
v___x_1749_ = l_List_reverse___redArg(v_x_1743_);
v_tag_1750_ = 0;
struct lean_results_1 _res = {v___x_1749_, v_tag_1750_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__1___boxed(lean_object* v_x_1765_, lean_object* v_x_1766_, lean_object* v___y_1767_, lean_object* v___y_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_, lean_object* v___y_1771_){
_start:
{
lean_object* v_res_1772_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__1(v_x_1765_, v_x_1766_, v___y_1767_, v___y_1768_, v___y_1769_, v___y_1770_);
v_res_1772_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1772_, 0, _res.v0);
}
lean_dec(v___y_1770_);
lean_dec_ref(v___y_1769_);
lean_dec(v___y_1768_);
lean_dec_ref(v___y_1767_);
return v_res_1772_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_1773_; 
v___x_1773_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1773_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_1774_; lean_object* v___x_1775_; 
v___x_1774_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0);
v___x_1775_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1775_, 0, v___x_1774_);
return v___x_1775_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__2(void){
_start:
{
lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; 
v___x_1776_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1);
v___x_1777_ = lean_unsigned_to_nat(0u);
v___x_1778_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1778_, 0, v___x_1777_);
lean_ctor_set(v___x_1778_, 1, v___x_1777_);
lean_ctor_set(v___x_1778_, 2, v___x_1777_);
lean_ctor_set(v___x_1778_, 3, v___x_1777_);
lean_ctor_set(v___x_1778_, 4, v___x_1776_);
lean_ctor_set(v___x_1778_, 5, v___x_1776_);
lean_ctor_set(v___x_1778_, 6, v___x_1776_);
lean_ctor_set(v___x_1778_, 7, v___x_1776_);
lean_ctor_set(v___x_1778_, 8, v___x_1776_);
lean_ctor_set(v___x_1778_, 9, v___x_1776_);
lean_ctor_set(v___x_1778_, 10, v___x_1776_);
return v___x_1778_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__3(void){
_start:
{
lean_object* v___x_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; 
v___x_1779_ = lean_unsigned_to_nat(32u);
v___x_1780_ = lean_mk_empty_array_with_capacity(v___x_1779_);
v___x_1781_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1781_, 0, v___x_1780_);
return v___x_1781_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__4(void){
_start:
{
size_t v___x_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; 
v___x_1782_ = ((size_t)5ULL);
v___x_1783_ = lean_unsigned_to_nat(0u);
v___x_1784_ = lean_unsigned_to_nat(32u);
v___x_1785_ = lean_mk_empty_array_with_capacity(v___x_1784_);
v___x_1786_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__3);
v___x_1787_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1787_, 0, v___x_1786_);
lean_ctor_set(v___x_1787_, 1, v___x_1785_);
lean_ctor_set(v___x_1787_, 2, v___x_1783_);
lean_ctor_set(v___x_1787_, 3, v___x_1783_);
lean_ctor_set_usize(v___x_1787_, 4, v___x_1782_);
return v___x_1787_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__5(void){
_start:
{
lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; 
v___x_1788_ = lean_box(1);
v___x_1789_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__4);
v___x_1790_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1);
v___x_1791_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1791_, 0, v___x_1790_);
lean_ctor_set(v___x_1791_, 1, v___x_1789_);
lean_ctor_set(v___x_1791_, 2, v___x_1788_);
return v___x_1791_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7(void){
_start:
{
lean_object* v___x_1793_; lean_object* v___x_1794_; 
v___x_1793_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__6));
v___x_1794_ = l_Lean_stringToMessageData(v___x_1793_);
return v___x_1794_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__9(void){
_start:
{
lean_object* v___x_1796_; lean_object* v___x_1797_; 
v___x_1796_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__8));
v___x_1797_ = l_Lean_stringToMessageData(v___x_1796_);
return v___x_1797_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__11(void){
_start:
{
lean_object* v___x_1799_; lean_object* v___x_1800_; 
v___x_1799_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__10));
v___x_1800_ = l_Lean_stringToMessageData(v___x_1799_);
return v___x_1800_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__13(void){
_start:
{
lean_object* v___x_1802_; lean_object* v___x_1803_; 
v___x_1802_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__12));
v___x_1803_ = l_Lean_stringToMessageData(v___x_1802_);
return v___x_1803_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__15(void){
_start:
{
lean_object* v___x_1805_; lean_object* v___x_1806_; 
v___x_1805_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__14));
v___x_1806_ = l_Lean_stringToMessageData(v___x_1805_);
return v___x_1806_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__17(void){
_start:
{
lean_object* v___x_1808_; lean_object* v___x_1809_; 
v___x_1808_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__16));
v___x_1809_ = l_Lean_stringToMessageData(v___x_1808_);
return v___x_1809_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__19(void){
_start:
{
lean_object* v___x_1811_; lean_object* v___x_1812_; 
v___x_1811_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__18));
v___x_1812_ = l_Lean_stringToMessageData(v___x_1811_);
return v___x_1812_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__21(void){
_start:
{
lean_object* v___x_1814_; lean_object* v___x_1815_; 
v___x_1814_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__20));
v___x_1815_ = l_Lean_stringToMessageData(v___x_1814_);
return v___x_1815_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__23(void){
_start:
{
lean_object* v___x_1817_; lean_object* v___x_1818_; 
v___x_1817_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__22));
v___x_1818_ = l_Lean_stringToMessageData(v___x_1817_);
return v___x_1818_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__25(void){
_start:
{
lean_object* v___x_1820_; lean_object* v___x_1821_; 
v___x_1820_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__24));
v___x_1821_ = l_Lean_stringToMessageData(v___x_1820_);
return v___x_1821_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__27(void){
_start:
{
lean_object* v___x_1823_; lean_object* v___x_1824_; 
v___x_1823_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__26));
v___x_1824_ = l_Lean_stringToMessageData(v___x_1823_);
return v___x_1824_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg(lean_object* v_msg_1825_, lean_object* v_declHint_1826_, lean_object* v___y_1827_){
_start:
{
lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v_env_1831_; uint8_t v___x_1832_; 
v___x_1829_ = lean_box(0);
v___x_1830_ = lean_st_ref_get(v___y_1827_);
v_env_1831_ = lean_ctor_get(v___x_1830_, 0);
lean_inc_ref(v_env_1831_);
lean_dec(v___x_1830_);
v___x_1832_ = l_Lean_Name_isAnonymous(v_declHint_1826_);
if (v___x_1832_ == 0)
{
uint8_t v_isExporting_1833_; 
v_isExporting_1833_ = lean_ctor_get_uint8(v_env_1831_, sizeof(void*)*13);
if (v_isExporting_1833_ == 0)
{
uint8_t v_tag_1834_; 
lean_dec_ref(v_env_1831_);
lean_dec(v_declHint_1826_);
v_tag_1834_ = 0;
struct lean_results_1 _res = {v_msg_1825_, v_tag_1834_};
return _res;
}
else
{
lean_object* v___x_1835_; uint8_t v___x_1836_; 
lean_inc_ref(v_env_1831_);
v___x_1835_ = l_Lean_Environment_setExporting(v_env_1831_, v___x_1832_);
v___x_1836_ = l_Lean_Environment_contains(v___x_1835_, v_declHint_1826_, v_isExporting_1833_);
if (v___x_1836_ == 0)
{
uint8_t v_tag_1837_; 
lean_dec_ref(v___x_1835_);
lean_dec_ref(v_env_1831_);
lean_dec(v_declHint_1826_);
v_tag_1837_ = 0;
struct lean_results_1 _res = {v_msg_1825_, v_tag_1837_};
return _res;
}
else
{
lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v_c_1843_; lean_object* v___x_1844_; 
v___x_1838_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__2);
v___x_1839_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__5);
v___x_1840_ = l_Lean_Options_empty;
lean_inc_ref(v___x_1835_);
v___x_1841_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1841_, 0, v___x_1835_);
lean_ctor_set(v___x_1841_, 1, v___x_1838_);
lean_ctor_set(v___x_1841_, 2, v___x_1839_);
lean_ctor_set(v___x_1841_, 3, v___x_1840_);
lean_inc(v_declHint_1826_);
v___x_1842_ = l_Lean_MessageData_ofConstName(v_declHint_1826_, v___x_1832_);
v_c_1843_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_1843_, 0, v___x_1841_);
lean_ctor_set(v_c_1843_, 1, v___x_1842_);
v___x_1844_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_1835_, v_declHint_1826_);
lean_dec_ref(v___x_1835_);
if (!lean_is_scalar(v___x_1844_))
{
lean_object* v_val_1852_; lean_object* v___x_1853_; lean_object* v_modules_1854_; lean_object* v_moduleNames_1855_; lean_object* v_mod_1856_; uint8_t v___x_1869_; 
v_val_1852_ = lean_ctor_get(v___x_1844_, 0);
lean_inc(v_val_1852_);
lean_dec_ref_known(v___x_1844_, 1);
v___x_1853_ = l_Lean_Environment_header(v_env_1831_);
lean_dec_ref(v_env_1831_);
v_modules_1854_ = lean_ctor_get(v___x_1853_, 3);
lean_inc_ref(v_modules_1854_);
v_moduleNames_1855_ = lean_ctor_get(v___x_1853_, 4);
lean_inc_ref(v_moduleNames_1855_);
lean_dec_ref(v___x_1853_);
v_mod_1856_ = lean_array_get(v___x_1829_, v_moduleNames_1855_, v_val_1852_);
lean_dec_ref(v_moduleNames_1855_);
v___x_1869_ = l_Lean_isPrivateName(v_declHint_1826_);
lean_dec(v_declHint_1826_);
if (v___x_1869_ == 0)
{
lean_object* v___x_1870_; uint8_t v___x_1871_; 
v___x_1870_ = lean_array_get_size(v_modules_1854_);
v___x_1871_ = lean_nat_dec_lt(v_val_1852_, v___x_1870_);
if (v___x_1871_ == 0)
{
lean_dec_ref(v_modules_1854_);
lean_dec(v_val_1852_);
goto v___jp_1857_;
}
else
{
lean_object* v___x_1872_; lean_object* v_toImport_1873_; uint8_t v_isExported_1874_; 
v___x_1872_ = lean_array_fget(v_modules_1854_, v_val_1852_);
lean_dec(v_val_1852_);
lean_dec_ref(v_modules_1854_);
v_toImport_1873_ = lean_ctor_get(v___x_1872_, 0);
lean_inc_ref(v_toImport_1873_);
lean_dec(v___x_1872_);
v_isExported_1874_ = lean_ctor_get_uint8(v_toImport_1873_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1873_);
if (v_isExported_1874_ == 0)
{
goto v___jp_1857_;
}
else
{
lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; uint8_t v_tag_1888_; 
v___x_1875_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__17);
v___x_1876_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1876_, 0, v___x_1875_);
lean_ctor_set(v___x_1876_, 1, v_c_1843_);
v___x_1877_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__19);
v___x_1878_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1878_, 0, v___x_1876_);
lean_ctor_set(v___x_1878_, 1, v___x_1877_);
v___x_1879_ = l_Lean_MessageData_ofName(v_mod_1856_);
lean_inc_ref(v___x_1879_);
v___x_1880_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1880_, 0, v___x_1878_);
lean_ctor_set(v___x_1880_, 1, v___x_1879_);
v___x_1881_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__21);
v___x_1882_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1882_, 0, v___x_1880_);
lean_ctor_set(v___x_1882_, 1, v___x_1881_);
v___x_1883_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1883_, 0, v___x_1882_);
lean_ctor_set(v___x_1883_, 1, v___x_1879_);
v___x_1884_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__23);
v___x_1885_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1885_, 0, v___x_1883_);
lean_ctor_set(v___x_1885_, 1, v___x_1884_);
v___x_1886_ = l_Lean_MessageData_note(v___x_1885_);
v___x_1887_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1887_, 0, v_msg_1825_);
lean_ctor_set(v___x_1887_, 1, v___x_1886_);
v_tag_1888_ = 0;
struct lean_results_1 _res = {v___x_1887_, v_tag_1888_};
return _res;
}
}
}
else
{
lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; uint8_t v_tag_1899_; 
lean_dec_ref(v_modules_1854_);
lean_dec(v_val_1852_);
v___x_1889_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7);
v___x_1890_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1890_, 0, v___x_1889_);
lean_ctor_set(v___x_1890_, 1, v_c_1843_);
v___x_1891_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__25);
v___x_1892_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1892_, 0, v___x_1890_);
lean_ctor_set(v___x_1892_, 1, v___x_1891_);
v___x_1893_ = l_Lean_MessageData_ofName(v_mod_1856_);
v___x_1894_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1894_, 0, v___x_1892_);
lean_ctor_set(v___x_1894_, 1, v___x_1893_);
v___x_1895_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__27);
v___x_1896_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1896_, 0, v___x_1894_);
lean_ctor_set(v___x_1896_, 1, v___x_1895_);
v___x_1897_ = l_Lean_MessageData_note(v___x_1896_);
v___x_1898_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1898_, 0, v_msg_1825_);
lean_ctor_set(v___x_1898_, 1, v___x_1897_);
v_tag_1899_ = 0;
struct lean_results_1 _res = {v___x_1898_, v_tag_1899_};
return _res;
}
v___jp_1857_:
{
lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; uint8_t v_tag_1868_; 
v___x_1858_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__11);
v___x_1859_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1859_, 0, v___x_1858_);
lean_ctor_set(v___x_1859_, 1, v_c_1843_);
v___x_1860_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__13);
v___x_1861_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1861_, 0, v___x_1859_);
lean_ctor_set(v___x_1861_, 1, v___x_1860_);
v___x_1862_ = l_Lean_MessageData_ofName(v_mod_1856_);
v___x_1863_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1863_, 0, v___x_1861_);
lean_ctor_set(v___x_1863_, 1, v___x_1862_);
v___x_1864_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__15);
v___x_1865_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1865_, 0, v___x_1863_);
lean_ctor_set(v___x_1865_, 1, v___x_1864_);
v___x_1866_ = l_Lean_MessageData_note(v___x_1865_);
v___x_1867_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1867_, 0, v_msg_1825_);
lean_ctor_set(v___x_1867_, 1, v___x_1866_);
v_tag_1868_ = 0;
struct lean_results_1 _res = {v___x_1867_, v_tag_1868_};
return _res;
}
}
else
{
lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; uint8_t v_tag_1851_; 
lean_dec_ref(v_env_1831_);
lean_dec(v_declHint_1826_);
v___x_1845_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7);
v___x_1846_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1846_, 0, v___x_1845_);
lean_ctor_set(v___x_1846_, 1, v_c_1843_);
v___x_1847_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__9);
v___x_1848_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1848_, 0, v___x_1846_);
lean_ctor_set(v___x_1848_, 1, v___x_1847_);
v___x_1849_ = l_Lean_MessageData_note(v___x_1848_);
v___x_1850_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1850_, 0, v_msg_1825_);
lean_ctor_set(v___x_1850_, 1, v___x_1849_);
v_tag_1851_ = 0;
struct lean_results_1 _res = {v___x_1850_, v_tag_1851_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1900_; 
lean_dec_ref(v_env_1831_);
lean_dec(v_declHint_1826_);
v_tag_1900_ = 0;
struct lean_results_1 _res = {v_msg_1825_, v_tag_1900_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___boxed(lean_object* v_msg_1901_, lean_object* v_declHint_1902_, lean_object* v___y_1903_, lean_object* v___y_1904_){
_start:
{
lean_object* v_res_1905_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg(v_msg_1901_, v_declHint_1902_, v___y_1903_);
v_res_1905_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1905_, 0, _res.v0);
}
lean_dec(v___y_1903_);
return v_res_1905_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4(lean_object* v_msg_1906_, lean_object* v_declHint_1907_, lean_object* v___y_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_){
_start:
{
lean_object* v___y_1913_; uint8_t v___y_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; uint8_t v_tag_1917_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg(v_msg_1906_, v_declHint_1907_, v___y_1911_);
v___y_1913_ = _res.v0;
v___y_1914_ = _res.v1;
}
v___x_1915_ = l_Lean_unknownIdentifierMessageTag;
v___x_1916_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1916_, 0, v___x_1915_);
lean_ctor_set(v___x_1916_, 1, v___y_1913_);
v_tag_1917_ = 0;
struct lean_results_1 _res = {v___x_1916_, v_tag_1917_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4___boxed(lean_object* v_msg_1918_, lean_object* v_declHint_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_, lean_object* v___y_1923_, lean_object* v___y_1924_){
_start:
{
lean_object* v_res_1925_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4(v_msg_1918_, v_declHint_1919_, v___y_1920_, v___y_1921_, v___y_1922_, v___y_1923_);
v_res_1925_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1925_, 0, _res.v0);
}
lean_dec(v___y_1923_);
lean_dec_ref(v___y_1922_);
lean_dec(v___y_1921_);
lean_dec_ref(v___y_1920_);
return v_res_1925_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(lean_object* v_ref_1926_, lean_object* v_msg_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_){
_start:
{
lean_object* v_toCold_1933_; lean_object* v_currRecDepth_1934_; lean_object* v_ref_1935_; uint16_t v_optionFlags_1936_; uint8_t v_suppressElabErrors_1937_; uint8_t v_checkDeprecated_1938_; uint8_t v_isRecordingDeps_1939_; lean_object* v_ref_1940_; lean_object* v___x_1941_; lean_object* v___y_1942_; uint8_t v___y_1943_; 
v_toCold_1933_ = lean_ctor_get(v___y_1930_, 0);
v_currRecDepth_1934_ = lean_ctor_get(v___y_1930_, 1);
v_ref_1935_ = lean_ctor_get(v___y_1930_, 2);
v_optionFlags_1936_ = lean_ctor_get_uint16(v___y_1930_, sizeof(void*)*3);
v_suppressElabErrors_1937_ = lean_ctor_get_uint8(v___y_1930_, sizeof(void*)*3 + 2);
v_checkDeprecated_1938_ = lean_ctor_get_uint8(v___y_1930_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1939_ = lean_ctor_get_uint8(v___y_1930_, sizeof(void*)*3 + 4);
v_ref_1940_ = l_Lean_replaceRef(v_ref_1926_, v_ref_1935_);
lean_inc(v_currRecDepth_1934_);
lean_inc_ref(v_toCold_1933_);
v___x_1941_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1941_, 0, v_toCold_1933_);
lean_ctor_set(v___x_1941_, 1, v_currRecDepth_1934_);
lean_ctor_set(v___x_1941_, 2, v_ref_1940_);
lean_ctor_set_uint16(v___x_1941_, sizeof(void*)*3, v_optionFlags_1936_);
lean_ctor_set_uint8(v___x_1941_, sizeof(void*)*3 + 2, v_suppressElabErrors_1937_);
lean_ctor_set_uint8(v___x_1941_, sizeof(void*)*3 + 3, v_checkDeprecated_1938_);
lean_ctor_set_uint8(v___x_1941_, sizeof(void*)*3 + 4, v_isRecordingDeps_1939_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException_spec__0___redArg(v_msg_1927_, v___y_1928_, v___y_1929_, v___x_1941_, v___y_1931_);
v___y_1942_ = _res.v0;
v___y_1943_ = _res.v1;
}
lean_dec_ref_known(v___x_1941_, 3);
struct lean_results_1 _res = {v___y_1942_, v___y_1943_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__5___redArg___boxed(lean_object* v_ref_1944_, lean_object* v_msg_1945_, lean_object* v___y_1946_, lean_object* v___y_1947_, lean_object* v___y_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_){
_start:
{
lean_object* v_res_1951_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(v_ref_1944_, v_msg_1945_, v___y_1946_, v___y_1947_, v___y_1948_, v___y_1949_);
v_res_1951_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1951_, 0, _res.v0);
}
lean_dec(v___y_1949_);
lean_dec_ref(v___y_1948_);
lean_dec(v___y_1947_);
lean_dec_ref(v___y_1946_);
lean_dec(v_ref_1944_);
return v_res_1951_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_ref_1952_, lean_object* v_msg_1953_, lean_object* v_declHint_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_, lean_object* v___y_1958_){
_start:
{
lean_object* v___y_1960_; uint8_t v___y_1961_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4(v_msg_1953_, v_declHint_1954_, v___y_1955_, v___y_1956_, v___y_1957_, v___y_1958_);
v___y_1960_ = _res.v0;
v___y_1961_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(v_ref_1952_, v___y_1960_, v___y_1955_, v___y_1956_, v___y_1957_, v___y_1958_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_ref_1964_, lean_object* v_msg_1965_, lean_object* v_declHint_1966_, lean_object* v___y_1967_, lean_object* v___y_1968_, lean_object* v___y_1969_, lean_object* v___y_1970_, lean_object* v___y_1971_){
_start:
{
lean_object* v_res_1972_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3___redArg(v_ref_1964_, v_msg_1965_, v_declHint_1966_, v___y_1967_, v___y_1968_, v___y_1969_, v___y_1970_);
v_res_1972_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1972_, 0, _res.v0);
}
lean_dec(v___y_1970_);
lean_dec_ref(v___y_1969_);
lean_dec(v___y_1968_);
lean_dec_ref(v___y_1967_);
lean_dec(v_ref_1964_);
return v_res_1972_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_1974_; lean_object* v___x_1975_; 
v___x_1974_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1___redArg___closed__0));
v___x_1975_ = l_Lean_stringToMessageData(v___x_1974_);
return v___x_1975_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_1977_; lean_object* v___x_1978_; 
v___x_1977_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1___redArg___closed__2));
v___x_1978_ = l_Lean_stringToMessageData(v___x_1977_);
return v___x_1978_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1___redArg(lean_object* v_ref_1979_, lean_object* v_constName_1980_, lean_object* v___y_1981_, lean_object* v___y_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_){
_start:
{
lean_object* v___x_1986_; uint8_t v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; 
v___x_1986_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1___redArg___closed__1);
v___x_1987_ = 0;
lean_inc(v_constName_1980_);
v___x_1988_ = l_Lean_MessageData_ofConstName(v_constName_1980_, v___x_1987_);
v___x_1989_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1989_, 0, v___x_1986_);
lean_ctor_set(v___x_1989_, 1, v___x_1988_);
v___x_1990_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1___redArg___closed__3);
v___x_1991_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1991_, 0, v___x_1989_);
lean_ctor_set(v___x_1991_, 1, v___x_1990_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3___redArg(v_ref_1979_, v___x_1991_, v_constName_1980_, v___y_1981_, v___y_1982_, v___y_1983_, v___y_1984_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_ref_1994_, lean_object* v_constName_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_, lean_object* v___y_2000_){
_start:
{
lean_object* v_res_2001_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1___redArg(v_ref_1994_, v_constName_1995_, v___y_1996_, v___y_1997_, v___y_1998_, v___y_1999_);
v_res_2001_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2001_, 0, _res.v0);
}
lean_dec(v___y_1999_);
lean_dec_ref(v___y_1998_);
lean_dec(v___y_1997_);
lean_dec_ref(v___y_1996_);
lean_dec(v_ref_1994_);
return v_res_2001_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0___redArg(lean_object* v_constName_2002_, lean_object* v___y_2003_, lean_object* v___y_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_){
_start:
{
lean_object* v_ref_2008_; 
v_ref_2008_ = lean_ctor_get(v___y_2005_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1___redArg(v_ref_2008_, v_constName_2002_, v___y_2003_, v___y_2004_, v___y_2005_, v___y_2006_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0___redArg___boxed(lean_object* v_constName_2011_, lean_object* v___y_2012_, lean_object* v___y_2013_, lean_object* v___y_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_){
_start:
{
lean_object* v_res_2017_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0___redArg(v_constName_2011_, v___y_2012_, v___y_2013_, v___y_2014_, v___y_2015_);
v_res_2017_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2017_, 0, _res.v0);
}
lean_dec(v___y_2015_);
lean_dec_ref(v___y_2014_);
lean_dec(v___y_2013_);
lean_dec_ref(v___y_2012_);
return v_res_2017_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0(lean_object* v_constName_2018_, lean_object* v___y_2019_, lean_object* v___y_2020_, lean_object* v___y_2021_, lean_object* v___y_2022_){
_start:
{
lean_object* v___x_2024_; lean_object* v_env_2025_; uint8_t v___x_2026_; lean_object* v___x_2027_; 
v___x_2024_ = lean_st_ref_get(v___y_2022_);
v_env_2025_ = lean_ctor_get(v___x_2024_, 0);
lean_inc_ref(v_env_2025_);
lean_dec(v___x_2024_);
v___x_2026_ = 0;
v___x_2027_ = l_Lean_Environment_findConstVal_x3f(v_env_2025_, v_constName_2018_, v___x_2026_);
lean_dec_ref(v_env_2025_);
if (!lean_is_scalar(v___x_2027_))
{
lean_object* v_val_2030_; uint8_t v_tag_2031_; 
lean_dec(v_constName_2018_);
v_val_2030_ = lean_ctor_get(v___x_2027_, 0);
lean_inc(v_val_2030_);
lean_dec_ref_known(v___x_2027_, 1);
v_tag_2031_ = 0;
struct lean_results_1 _res = {v_val_2030_, v_tag_2031_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0___redArg(v_constName_2018_, v___y_2019_, v___y_2020_, v___y_2021_, v___y_2022_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0___boxed(lean_object* v_constName_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_){
_start:
{
lean_object* v_res_2038_; 
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0(v_constName_2032_, v___y_2033_, v___y_2034_, v___y_2035_, v___y_2036_);
v_res_2038_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2038_, 0, _res.v0);
}
lean_dec(v___y_2036_);
lean_dec_ref(v___y_2035_);
lean_dec(v___y_2034_);
lean_dec_ref(v___y_2033_);
return v_res_2038_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun(lean_object* v_constName_2039_, lean_object* v_a_2040_, lean_object* v_a_2041_, lean_object* v_a_2042_, lean_object* v_a_2043_){
_start:
{
lean_object* v___y_2045_; uint8_t v___y_2046_; 
lean_inc(v_constName_2039_);
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0(v_constName_2039_, v_a_2040_, v_a_2041_, v_a_2042_, v_a_2043_);
v___y_2045_ = _res.v0;
v___y_2046_ = _res.v1;
}
if (v___y_2046_ == 0)
{
lean_object* v_levelParams_2047_; lean_object* v___x_2048_; lean_object* v___y_2049_; uint8_t v___y_2050_; 
v_levelParams_2047_ = lean_ctor_get(v___y_2045_, 1);
v___x_2048_ = lean_box(0);
lean_inc(v_levelParams_2047_);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__1(v_levelParams_2047_, v___x_2048_, v_a_2040_, v_a_2041_, v_a_2042_, v_a_2043_);
v___y_2049_ = _res.v0;
v___y_2050_ = _res.v1;
}
if (v___y_2050_ == 0)
{
lean_object* v___x_2051_; lean_object* v___y_2052_; uint8_t v___y_2053_; 
lean_inc(v___y_2049_);
v___x_2051_ = l_Lean_mkConst(v_constName_2039_, v___y_2049_);
{
struct lean_results_1 _res = l_Lean_Core_instantiateTypeLevelParams___redArg(v___y_2045_, v___y_2049_, v_a_2043_);
v___y_2052_ = _res.v0;
v___y_2053_ = _res.v1;
}
if (v___y_2053_ == 0)
{
lean_object* v___x_2054_; uint8_t v_tag_2055_; 
v___x_2054_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2054_, 0, v___x_2051_);
lean_ctor_set(v___x_2054_, 1, v___y_2052_);
v_tag_2055_ = 0;
struct lean_results_1 _res = {v___x_2054_, v_tag_2055_};
return _res;
}
else
{
uint8_t v_tag_2056_; 
lean_dec_ref(v___x_2051_);
v_tag_2056_ = 1;
struct lean_results_1 _res = {v___y_2052_, v_tag_2056_};
return _res;
}
}
else
{
uint8_t v_tag_2057_; 
lean_dec(v___y_2045_);
lean_dec(v_constName_2039_);
v_tag_2057_ = 1;
struct lean_results_1 _res = {v___y_2049_, v_tag_2057_};
return _res;
}
}
else
{
uint8_t v_tag_2058_; 
lean_dec(v_constName_2039_);
v_tag_2058_ = 1;
struct lean_results_1 _res = {v___y_2045_, v_tag_2058_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun___boxed(lean_object* v_constName_2059_, lean_object* v_a_2060_, lean_object* v_a_2061_, lean_object* v_a_2062_, lean_object* v_a_2063_, lean_object* v_a_2064_){
_start:
{
lean_object* v_res_2065_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun(v_constName_2059_, v_a_2060_, v_a_2061_, v_a_2062_, v_a_2063_);
v_res_2065_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2065_, 0, _res.v0);
}
lean_dec(v_a_2063_);
lean_dec_ref(v_a_2062_);
lean_dec(v_a_2061_);
lean_dec_ref(v_a_2060_);
return v_res_2065_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0(lean_object* v_00_u03b1_2066_, lean_object* v_constName_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0___redArg(v_constName_2067_, v___y_2068_, v___y_2069_, v___y_2070_, v___y_2071_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2075_, lean_object* v_constName_2076_, lean_object* v___y_2077_, lean_object* v___y_2078_, lean_object* v___y_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_){
_start:
{
lean_object* v_res_2082_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0(v_00_u03b1_2075_, v_constName_2076_, v___y_2077_, v___y_2078_, v___y_2079_, v___y_2080_);
v_res_2082_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2082_, 0, _res.v0);
}
lean_dec(v___y_2080_);
lean_dec_ref(v___y_2079_);
lean_dec(v___y_2078_);
lean_dec_ref(v___y_2077_);
return v_res_2082_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_2083_, lean_object* v_ref_2084_, lean_object* v_constName_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_, lean_object* v___y_2088_, lean_object* v___y_2089_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1___redArg(v_ref_2084_, v_constName_2085_, v___y_2086_, v___y_2087_, v___y_2088_, v___y_2089_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_2093_, lean_object* v_ref_2094_, lean_object* v_constName_2095_, lean_object* v___y_2096_, lean_object* v___y_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_, lean_object* v___y_2100_){
_start:
{
lean_object* v_res_2101_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1(v_00_u03b1_2093_, v_ref_2094_, v_constName_2095_, v___y_2096_, v___y_2097_, v___y_2098_, v___y_2099_);
v_res_2101_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2101_, 0, _res.v0);
}
lean_dec(v___y_2099_);
lean_dec_ref(v___y_2098_);
lean_dec(v___y_2097_);
lean_dec_ref(v___y_2096_);
lean_dec(v_ref_2094_);
return v_res_2101_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b1_2102_, lean_object* v_ref_2103_, lean_object* v_msg_2104_, lean_object* v_declHint_2105_, lean_object* v___y_2106_, lean_object* v___y_2107_, lean_object* v___y_2108_, lean_object* v___y_2109_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3___redArg(v_ref_2103_, v_msg_2104_, v_declHint_2105_, v___y_2106_, v___y_2107_, v___y_2108_, v___y_2109_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b1_2113_, lean_object* v_ref_2114_, lean_object* v_msg_2115_, lean_object* v_declHint_2116_, lean_object* v___y_2117_, lean_object* v___y_2118_, lean_object* v___y_2119_, lean_object* v___y_2120_, lean_object* v___y_2121_){
_start:
{
lean_object* v_res_2122_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3(v_00_u03b1_2113_, v_ref_2114_, v_msg_2115_, v_declHint_2116_, v___y_2117_, v___y_2118_, v___y_2119_, v___y_2120_);
v_res_2122_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2122_, 0, _res.v0);
}
lean_dec(v___y_2120_);
lean_dec_ref(v___y_2119_);
lean_dec(v___y_2118_);
lean_dec_ref(v___y_2117_);
lean_dec(v_ref_2114_);
return v_res_2122_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5(lean_object* v_msg_2123_, lean_object* v_declHint_2124_, lean_object* v___y_2125_, lean_object* v___y_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg(v_msg_2123_, v_declHint_2124_, v___y_2128_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___boxed(lean_object* v_msg_2132_, lean_object* v_declHint_2133_, lean_object* v___y_2134_, lean_object* v___y_2135_, lean_object* v___y_2136_, lean_object* v___y_2137_, lean_object* v___y_2138_){
_start:
{
lean_object* v_res_2139_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5(v_msg_2132_, v_declHint_2133_, v___y_2134_, v___y_2135_, v___y_2136_, v___y_2137_);
v_res_2139_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2139_, 0, _res.v0);
}
lean_dec(v___y_2137_);
lean_dec_ref(v___y_2136_);
lean_dec(v___y_2135_);
lean_dec_ref(v___y_2134_);
return v_res_2139_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__5(lean_object* v_00_u03b1_2140_, lean_object* v_ref_2141_, lean_object* v_msg_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(v_ref_2141_, v_msg_2142_, v___y_2143_, v___y_2144_, v___y_2145_, v___y_2146_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__5___boxed(lean_object* v_00_u03b1_2150_, lean_object* v_ref_2151_, lean_object* v_msg_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_, lean_object* v___y_2157_){
_start:
{
lean_object* v_res_2158_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0_spec__0_spec__1_spec__3_spec__5(v_00_u03b1_2150_, v_ref_2151_, v_msg_2152_, v___y_2153_, v___y_2154_, v___y_2155_, v___y_2156_);
v_res_2158_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2158_, 0, _res.v0);
}
lean_dec(v___y_2156_);
lean_dec_ref(v___y_2155_);
lean_dec(v___y_2154_);
lean_dec_ref(v___y_2153_);
lean_dec(v_ref_2151_);
return v_res_2158_;
}
}
static lean_object* _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2160_; lean_object* v___x_2161_; 
v___x_2160_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__0));
v___x_2161_ = l_Lean_stringToMessageData(v___x_2160_);
return v___x_2161_;
}
}
static lean_object* _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_2163_; lean_object* v___x_2164_; 
v___x_2163_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__2));
v___x_2164_ = l_Lean_stringToMessageData(v___x_2163_);
return v___x_2164_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0(lean_object* v_inst_2165_, lean_object* v_f_2166_, lean_object* v_inst_2167_, lean_object* v_xs_2168_, lean_object* v_x_2169_, lean_object* v___y_2170_, lean_object* v___y_2171_, lean_object* v___y_2172_, lean_object* v___y_2173_){
_start:
{
lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; uint8_t v_tag_2182_; 
v___x_2175_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__1, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__1_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__1);
v___x_2176_ = lean_apply_1(v_inst_2165_, v_f_2166_);
v___x_2177_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2177_, 0, v___x_2175_);
lean_ctor_set(v___x_2177_, 1, v___x_2176_);
v___x_2178_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__3, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__3_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__3);
v___x_2179_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2179_, 0, v___x_2177_);
lean_ctor_set(v___x_2179_, 1, v___x_2178_);
v___x_2180_ = lean_apply_1(v_inst_2167_, v_xs_2168_);
v___x_2181_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2181_, 0, v___x_2179_);
lean_ctor_set(v___x_2181_, 1, v___x_2180_);
v_tag_2182_ = 0;
struct lean_results_1 _res = {v___x_2181_, v_tag_2182_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___boxed(lean_object* v_inst_2183_, lean_object* v_f_2184_, lean_object* v_inst_2185_, lean_object* v_xs_2186_, lean_object* v_x_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_, lean_object* v___y_2192_){
_start:
{
lean_object* v_res_2193_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0(v_inst_2183_, v_f_2184_, v_inst_2185_, v_xs_2186_, v_x_2187_, v___y_2188_, v___y_2189_, v___y_2190_, v___y_2191_);
v_res_2193_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2193_, 0, _res.v0);
}
lean_dec(v___y_2191_);
lean_dec_ref(v___y_2190_);
lean_dec(v___y_2189_);
lean_dec_ref(v___y_2188_);
lean_dec_ref(v_x_2187_);
return v_res_2193_;
}
}
static lean_object* _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__0(void){
_start:
{
lean_object* v___x_2194_; 
v___x_2194_ = l_instMonadEIO___redArg();
return v___x_2194_;
}
}
static lean_object* _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__1(void){
_start:
{
lean_object* v___x_2195_; lean_object* v___x_2196_; 
v___x_2195_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__0, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__0_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__0);
v___x_2196_ = l_StateRefT_x27_instMonad___redArg(v___x_2195_);
return v___x_2196_;
}
}
static lean_object* _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__8(void){
_start:
{
lean_object* v___x_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; 
v___x_2203_ = l_Lean_Core_instMonadTraceCoreM;
v___x_2204_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__7));
v___x_2205_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___x_2204_, v___x_2203_);
return v___x_2205_;
}
}
static lean_object* _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__9(void){
_start:
{
lean_object* v___x_2206_; lean_object* v___f_2207_; lean_object* v___x_2208_; 
v___x_2206_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__8, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__8_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__8);
v___f_2207_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__6));
v___x_2208_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___f_2207_, v___x_2206_);
return v___x_2208_;
}
}
static lean_object* _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__12(void){
_start:
{
lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; 
v___x_2211_ = l_Lean_Core_instMonadQuotationCoreM;
v___x_2212_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__7));
v___x_2213_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__11));
v___x_2214_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_2213_, v___x_2212_, v___x_2211_);
return v___x_2214_;
}
}
static lean_object* _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__13(void){
_start:
{
lean_object* v___x_2215_; lean_object* v___f_2216_; lean_object* v___f_2217_; lean_object* v___x_2218_; 
v___x_2215_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__12, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__12_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__12);
v___f_2216_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__6));
v___f_2217_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__10));
v___x_2218_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_2217_, v___f_2216_, v___x_2215_);
return v___x_2218_;
}
}
static lean_object* _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__14(void){
_start:
{
lean_object* v___x_2219_; 
v___x_2219_ = l_instMonadExceptOfEIO___redArg();
return v___x_2219_;
}
}
static lean_object* _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__15(void){
_start:
{
lean_object* v___x_2220_; lean_object* v___x_2221_; 
v___x_2220_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__14, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__14_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__14);
v___x_2221_ = l_Lean_instMonadAlwaysExceptStateRefT_x27___redArg(v___x_2220_);
return v___x_2221_;
}
}
static lean_object* _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__16(void){
_start:
{
lean_object* v___x_2222_; lean_object* v___x_2223_; 
v___x_2222_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__15, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__15_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__15);
v___x_2223_ = l_Lean_instMonadAlwaysExceptReaderT___redArg(v___x_2222_);
return v___x_2223_;
}
}
static lean_object* _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__17(void){
_start:
{
lean_object* v___x_2224_; lean_object* v___x_2225_; 
v___x_2224_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__16, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__16_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__16);
v___x_2225_ = l_Lean_instMonadAlwaysExceptStateRefT_x27___redArg(v___x_2224_);
return v___x_2225_;
}
}
static lean_object* _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__18(void){
_start:
{
lean_object* v___x_2226_; lean_object* v___x_2227_; 
v___x_2226_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__17, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__17_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__17);
v___x_2227_ = l_Lean_instMonadAlwaysExceptReaderT___redArg(v___x_2226_);
return v___x_2227_;
}
}
static lean_object* _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25(void){
_start:
{
lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; 
v___x_2238_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__22));
v___x_2239_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__24));
v___x_2240_ = l_Lean_Name_append(v___x_2239_, v___x_2238_);
return v___x_2240_;
}
}
static lean_object* _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__29(void){
_start:
{
lean_object* v___x_2246_; lean_object* v___x_2247_; lean_object* v___x_2248_; 
v___x_2246_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__27));
v___x_2247_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__24));
v___x_2248_ = l_Lean_Name_append(v___x_2247_, v___x_2246_);
return v___x_2248_;
}
}
static lean_object* _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32(void){
_start:
{
lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; 
v___x_2254_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__31));
v___x_2255_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__24));
v___x_2256_ = l_Lean_Name_append(v___x_2255_, v___x_2254_);
return v___x_2256_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg(lean_object* v_inst_2257_, lean_object* v_inst_2258_, lean_object* v_f_2259_, lean_object* v_xs_2260_, lean_object* v_k_2261_, lean_object* v_a_2262_, lean_object* v_a_2263_, lean_object* v_a_2264_, lean_object* v_a_2265_){
_start:
{
lean_object* v___x_2267_; lean_object* v_toApplicative_2268_; lean_object* v_toFunctor_2269_; lean_object* v_toSeq_2270_; lean_object* v_toSeqLeft_2271_; lean_object* v_toSeqRight_2272_; lean_object* v___f_2273_; lean_object* v___f_2274_; lean_object* v___f_2275_; lean_object* v___f_2276_; lean_object* v___x_2277_; lean_object* v___f_2278_; lean_object* v___f_2279_; lean_object* v___f_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v_toApplicative_2284_; lean_object* v___x_2286_; uint8_t v_isShared_2287_; uint8_t v_isSharedCheck_2474_; 
v___x_2267_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__1, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__1_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__1);
v_toApplicative_2268_ = lean_ctor_get(v___x_2267_, 0);
v_toFunctor_2269_ = lean_ctor_get(v_toApplicative_2268_, 0);
v_toSeq_2270_ = lean_ctor_get(v_toApplicative_2268_, 2);
v_toSeqLeft_2271_ = lean_ctor_get(v_toApplicative_2268_, 3);
v_toSeqRight_2272_ = lean_ctor_get(v_toApplicative_2268_, 4);
v___f_2273_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__2));
v___f_2274_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_2269_, 2);
v___f_2275_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2275_, 0, v_toFunctor_2269_);
v___f_2276_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2276_, 0, v_toFunctor_2269_);
v___x_2277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2277_, 0, v___f_2275_);
lean_ctor_set(v___x_2277_, 1, v___f_2276_);
lean_inc(v_toSeqRight_2272_);
v___f_2278_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2278_, 0, v_toSeqRight_2272_);
lean_inc(v_toSeqLeft_2271_);
v___f_2279_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2279_, 0, v_toSeqLeft_2271_);
lean_inc(v_toSeq_2270_);
v___f_2280_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2280_, 0, v_toSeq_2270_);
v___x_2281_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2281_, 0, v___x_2277_);
lean_ctor_set(v___x_2281_, 1, v___f_2273_);
lean_ctor_set(v___x_2281_, 2, v___f_2280_);
lean_ctor_set(v___x_2281_, 3, v___f_2279_);
lean_ctor_set(v___x_2281_, 4, v___f_2278_);
v___x_2282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2282_, 0, v___x_2281_);
lean_ctor_set(v___x_2282_, 1, v___f_2274_);
v___x_2283_ = l_StateRefT_x27_instMonad___redArg(v___x_2282_);
v_toApplicative_2284_ = lean_ctor_get(v___x_2283_, 0);
v_isSharedCheck_2474_ = !lean_is_exclusive(v___x_2283_);
if (v_isSharedCheck_2474_ == 0)
{
lean_object* v_unused_2475_; 
v_unused_2475_ = lean_ctor_get(v___x_2283_, 1);
lean_dec(v_unused_2475_);
v___x_2286_ = v___x_2283_;
v_isShared_2287_ = v_isSharedCheck_2474_;
goto v_resetjp_2285_;
}
else
{
lean_inc(v_toApplicative_2284_);
lean_dec(v___x_2283_);
v___x_2286_ = lean_box(0);
v_isShared_2287_ = v_isSharedCheck_2474_;
goto v_resetjp_2285_;
}
v_resetjp_2285_:
{
lean_object* v_toFunctor_2288_; lean_object* v_toSeq_2289_; lean_object* v_toSeqLeft_2290_; lean_object* v_toSeqRight_2291_; lean_object* v___x_2293_; uint8_t v_isShared_2294_; uint8_t v_isSharedCheck_2472_; 
v_toFunctor_2288_ = lean_ctor_get(v_toApplicative_2284_, 0);
v_toSeq_2289_ = lean_ctor_get(v_toApplicative_2284_, 2);
v_toSeqLeft_2290_ = lean_ctor_get(v_toApplicative_2284_, 3);
v_toSeqRight_2291_ = lean_ctor_get(v_toApplicative_2284_, 4);
v_isSharedCheck_2472_ = !lean_is_exclusive(v_toApplicative_2284_);
if (v_isSharedCheck_2472_ == 0)
{
lean_object* v_unused_2473_; 
v_unused_2473_ = lean_ctor_get(v_toApplicative_2284_, 1);
lean_dec(v_unused_2473_);
v___x_2293_ = v_toApplicative_2284_;
v_isShared_2294_ = v_isSharedCheck_2472_;
goto v_resetjp_2292_;
}
else
{
lean_inc(v_toSeqRight_2291_);
lean_inc(v_toSeqLeft_2290_);
lean_inc(v_toSeq_2289_);
lean_inc(v_toFunctor_2288_);
lean_dec(v_toApplicative_2284_);
v___x_2293_ = lean_box(0);
v_isShared_2294_ = v_isSharedCheck_2472_;
goto v_resetjp_2292_;
}
v_resetjp_2292_:
{
lean_object* v___f_2295_; lean_object* v___f_2296_; lean_object* v___f_2297_; lean_object* v___f_2298_; lean_object* v___x_2299_; lean_object* v___f_2300_; lean_object* v___f_2301_; lean_object* v___f_2302_; lean_object* v___x_2304_; 
v___f_2295_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__4));
v___f_2296_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__5));
lean_inc_ref(v_toFunctor_2288_);
v___f_2297_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2297_, 0, v_toFunctor_2288_);
v___f_2298_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2298_, 0, v_toFunctor_2288_);
v___x_2299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2299_, 0, v___f_2297_);
lean_ctor_set(v___x_2299_, 1, v___f_2298_);
v___f_2300_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2300_, 0, v_toSeqRight_2291_);
v___f_2301_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2301_, 0, v_toSeqLeft_2290_);
v___f_2302_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2302_, 0, v_toSeq_2289_);
if (v_isShared_2294_ == 0)
{
lean_ctor_set(v___x_2293_, 4, v___f_2300_);
lean_ctor_set(v___x_2293_, 3, v___f_2301_);
lean_ctor_set(v___x_2293_, 2, v___f_2302_);
lean_ctor_set(v___x_2293_, 1, v___f_2295_);
lean_ctor_set(v___x_2293_, 0, v___x_2299_);
v___x_2304_ = v___x_2293_;
goto v_reusejp_2303_;
}
else
{
lean_object* v_reuseFailAlloc_2471_; 
v_reuseFailAlloc_2471_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2471_, 0, v___x_2299_);
lean_ctor_set(v_reuseFailAlloc_2471_, 1, v___f_2295_);
lean_ctor_set(v_reuseFailAlloc_2471_, 2, v___f_2302_);
lean_ctor_set(v_reuseFailAlloc_2471_, 3, v___f_2301_);
lean_ctor_set(v_reuseFailAlloc_2471_, 4, v___f_2300_);
v___x_2304_ = v_reuseFailAlloc_2471_;
goto v_reusejp_2303_;
}
v_reusejp_2303_:
{
lean_object* v___x_2306_; 
if (v_isShared_2287_ == 0)
{
lean_ctor_set(v___x_2286_, 1, v___f_2296_);
lean_ctor_set(v___x_2286_, 0, v___x_2304_);
v___x_2306_ = v___x_2286_;
goto v_reusejp_2305_;
}
else
{
lean_object* v_reuseFailAlloc_2470_; 
v_reuseFailAlloc_2470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2470_, 0, v___x_2304_);
lean_ctor_set(v_reuseFailAlloc_2470_, 1, v___f_2296_);
v___x_2306_ = v_reuseFailAlloc_2470_;
goto v_reusejp_2305_;
}
v_reusejp_2305_:
{
lean_object* v___x_2307_; lean_object* v___x_2308_; lean_object* v_toMonadRef_2309_; lean_object* v___x_2310_; lean_object* v___x_2311_; lean_object* v_toCold_2312_; lean_object* v_options_2313_; uint8_t v_hasTrace_2314_; 
v___x_2307_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__9, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__9_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__9);
v___x_2308_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__13, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__13_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__13);
v_toMonadRef_2309_ = lean_ctor_get(v___x_2308_, 0);
v___x_2310_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__18, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__18_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__18);
v___x_2311_ = l_Lean_KVMap_instValueBool;
v_toCold_2312_ = lean_ctor_get(v_a_2264_, 0);
v_options_2313_ = lean_ctor_get(v_toCold_2312_, 2);
v_hasTrace_2314_ = lean_ctor_get_uint8(v_options_2313_, sizeof(void*)*1);
if (v_hasTrace_2314_ == 0)
{
lean_object* v___x_2315_; 
lean_dec_ref(v___x_2306_);
lean_dec(v_xs_2260_);
lean_dec(v_f_2259_);
lean_dec_ref(v_inst_2258_);
lean_dec_ref(v_inst_2257_);
lean_inc(v_a_2265_);
lean_inc_ref(v_a_2264_);
lean_inc(v_a_2263_);
lean_inc_ref(v_a_2262_);
v___x_2315_ = lean_apply_5(v_k_2261_, v_a_2262_, v_a_2263_, v_a_2264_, v_a_2265_, lean_box(0));
if (lean_ptr_tag(v___x_2315_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2315_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2315_);
lean_dec_ref(v___x_2315_);
return _res;
}
else
{
lean_object* v_a_2316_; uint8_t v___x_2317_; 
v_a_2316_ = lean_ctor_get(v___x_2315_, 0);
lean_inc(v_a_2316_);
v___x_2317_ = l_Lean_Exception_isInterrupt(v_a_2316_);
if (v___x_2317_ == 0)
{
uint8_t v___x_2318_; 
lean_inc(v_a_2316_);
v___x_2318_ = l_Lean_Exception_isRuntime(v_a_2316_);
if (v___x_2318_ == 0)
{
uint8_t v_tag_2319_; 
lean_dec_ref_known(v___x_2315_, 1);
v_tag_2319_ = 1;
struct lean_results_1 _res = {v_a_2316_, v_tag_2319_};
return _res;
}
else
{
lean_dec(v_a_2316_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2315_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2315_);
lean_dec_ref(v___x_2315_);
return _res;
}
}
else
{
lean_dec(v_a_2316_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2315_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2315_);
lean_dec_ref(v___x_2315_);
return _res;
}
}
}
else
{
lean_object* v_inheritedTraceOptions_2320_; lean_object* v___x_2321_; lean_object* v___y_2323_; lean_object* v_a_2324_; lean_object* v___f_2337_; lean_object* v___f_2338_; lean_object* v___x_2339_; lean_object* v___x_2340_; lean_object* v___x_2341_; uint8_t v___x_2342_; lean_object* v___y_2344_; lean_object* v___y_2345_; lean_object* v_a_2346_; lean_object* v___y_2360_; lean_object* v___y_2361_; lean_object* v_a_2362_; lean_object* v___y_2365_; lean_object* v___y_2366_; lean_object* v_a_2367_; lean_object* v___y_2370_; lean_object* v___y_2371_; lean_object* v_a_2372_; lean_object* v___y_2383_; lean_object* v___y_2384_; lean_object* v_a_2385_; lean_object* v___y_2396_; lean_object* v___y_2397_; lean_object* v_a_2398_; lean_object* v___y_2401_; lean_object* v___y_2402_; lean_object* v_a_2403_; lean_object* v___y_2406_; lean_object* v___y_2407_; lean_object* v_a_2408_; 
v_inheritedTraceOptions_2320_ = lean_ctor_get(v_toCold_2312_, 11);
v___x_2321_ = l_Lean_Meta_instAddMessageContextMetaM;
v___f_2337_ = lean_alloc_closure((void*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___boxed), 10, 4);
lean_closure_set(v___f_2337_, 0, v_inst_2257_);
lean_closure_set(v___f_2337_, 1, v_f_2259_);
lean_closure_set(v___f_2337_, 2, v_inst_2258_);
lean_closure_set(v___f_2337_, 3, v_xs_2260_);
v___f_2338_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__26));
v___x_2339_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__27));
v___x_2340_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__28));
v___x_2341_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__29, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__29_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__29);
v___x_2342_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2320_, v_options_2313_, v___x_2341_);
if (v___x_2342_ == 0)
{
lean_object* v___x_2449_; lean_object* v___x_2450_; uint8_t v___x_2451_; 
v___x_2449_ = l_Lean_trace_profiler;
v___x_2450_ = l_Lean_Option_get___redArg(v___x_2311_, v_options_2313_, v___x_2449_);
v___x_2451_ = lean_unbox(v___x_2450_);
lean_dec(v___x_2450_);
if (v___x_2451_ == 0)
{
lean_object* v___x_2452_; 
lean_dec_ref(v___f_2337_);
lean_inc(v_a_2265_);
lean_inc_ref(v_a_2264_);
lean_inc(v_a_2263_);
lean_inc_ref(v_a_2262_);
v___x_2452_ = lean_apply_5(v_k_2261_, v_a_2262_, v_a_2263_, v_a_2264_, v_a_2265_, lean_box(0));
if (lean_ptr_tag(v___x_2452_) == 0)
{
lean_object* v_a_2453_; lean_object* v___x_2454_; lean_object* v___x_2455_; uint8_t v___x_2456_; 
v_a_2453_ = lean_ctor_get(v___x_2452_, 0);
lean_inc(v_a_2453_);
v___x_2454_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__31));
v___x_2455_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32);
v___x_2456_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2320_, v_options_2313_, v___x_2455_);
if (v___x_2456_ == 0)
{
lean_dec(v_a_2453_);
lean_dec_ref(v___x_2306_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2452_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2452_);
lean_dec_ref(v___x_2452_);
return _res;
}
else
{
lean_object* v___x_2457_; lean_object* v___x_8238__overap_2458_; lean_object* v___x_2459_; 
lean_dec_ref_known(v___x_2452_, 1);
lean_inc(v_a_2453_);
v___x_2457_ = l_Lean_MessageData_ofExpr(v_a_2453_);
lean_inc_ref(v_toMonadRef_2309_);
lean_inc_ref(v___x_2306_);
v___x_8238__overap_2458_ = l_Lean_addTrace___redArg(v___x_2306_, v___x_2307_, v_toMonadRef_2309_, v___x_2321_, v___x_2454_, v___x_2457_);
lean_inc(v_a_2265_);
lean_inc_ref(v_a_2264_);
lean_inc(v_a_2263_);
lean_inc_ref(v_a_2262_);
v___x_2459_ = lean_apply_5(v___x_8238__overap_2458_, v_a_2262_, v_a_2263_, v_a_2264_, v_a_2265_, lean_box(0));
if (lean_obj_tag(v___x_2459_) == 0)
{
uint8_t v_tag_2460_; 
lean_dec_ref_known(v___x_2459_, 1);
lean_dec_ref(v___x_2306_);
v_tag_2460_ = 0;
struct lean_results_1 _res = {v_a_2453_, v_tag_2460_};
return _res;
}
else
{
lean_object* v_a_2461_; lean_object* v___x_2463_; uint8_t v_isShared_2464_; uint8_t v_isSharedCheck_2468_; 
lean_dec(v_a_2453_);
v_a_2461_ = lean_ctor_get(v___x_2459_, 0);
v_isSharedCheck_2468_ = !lean_is_exclusive(v___x_2459_);
if (v_isSharedCheck_2468_ == 0)
{
v___x_2463_ = v___x_2459_;
v_isShared_2464_ = v_isSharedCheck_2468_;
goto v_resetjp_2462_;
}
else
{
lean_inc(v_a_2461_);
lean_dec(v___x_2459_);
v___x_2463_ = lean_box(0);
v_isShared_2464_ = v_isSharedCheck_2468_;
goto v_resetjp_2462_;
}
v_resetjp_2462_:
{
lean_object* v___x_2466_; 
lean_inc(v_a_2461_);
if (v_isShared_2464_ == 0)
{
v___x_2466_ = v___x_2463_;
goto v_reusejp_2465_;
}
else
{
lean_object* v_reuseFailAlloc_2467_; 
v_reuseFailAlloc_2467_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2467_, 0, v_a_2461_);
v___x_2466_ = v_reuseFailAlloc_2467_;
goto v_reusejp_2465_;
}
v_reusejp_2465_:
{
v___y_2323_ = v___x_2466_;
v_a_2324_ = v_a_2461_;
goto v___jp_2322_;
}
}
}
}
}
else
{
lean_object* v_a_2469_; 
v_a_2469_ = lean_ctor_get(v___x_2452_, 0);
lean_inc(v_a_2469_);
v___y_2323_ = v___x_2452_;
v_a_2324_ = v_a_2469_;
goto v___jp_2322_;
}
}
else
{
goto v___jp_2418_;
}
}
else
{
goto v___jp_2418_;
}
v___jp_2322_:
{
uint8_t v___x_2325_; 
v___x_2325_ = l_Lean_Exception_isInterrupt(v_a_2324_);
if (v___x_2325_ == 0)
{
uint8_t v___x_2326_; 
lean_inc_ref(v_a_2324_);
v___x_2326_ = l_Lean_Exception_isRuntime(v_a_2324_);
if (v___x_2326_ == 0)
{
lean_object* v___x_2327_; lean_object* v___x_2328_; uint8_t v___x_2329_; 
lean_dec_ref(v___y_2323_);
v___x_2327_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__22));
v___x_2328_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25);
v___x_2329_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2320_, v_options_2313_, v___x_2328_);
if (v___x_2329_ == 0)
{
uint8_t v_tag_2330_; 
lean_dec_ref(v___x_2306_);
v_tag_2330_ = 1;
struct lean_results_1 _res = {v_a_2324_, v_tag_2330_};
return _res;
}
else
{
lean_object* v___x_2331_; lean_object* v___x_8056__overap_2332_; lean_object* v___x_2333_; 
v___x_2331_ = l_Lean_Exception_toMessageData(v_a_2324_);
lean_inc_ref(v_toMonadRef_2309_);
v___x_8056__overap_2332_ = l_Lean_addTrace___redArg(v___x_2306_, v___x_2307_, v_toMonadRef_2309_, v___x_2321_, v___x_2327_, v___x_2331_);
lean_inc(v_a_2265_);
lean_inc_ref(v_a_2264_);
lean_inc(v_a_2263_);
lean_inc_ref(v_a_2262_);
v___x_2333_ = lean_apply_5(v___x_8056__overap_2332_, v_a_2262_, v_a_2263_, v_a_2264_, v_a_2265_, lean_box(0));
if (lean_obj_tag(v___x_2333_) == 0)
{
uint8_t v_tag_2334_; 
lean_dec_ref_known(v___x_2333_, 1);
v_tag_2334_ = 1;
struct lean_results_1 _res = {v_a_2324_, v_tag_2334_};
return _res;
}
else
{
lean_object* v_a_2335_; uint8_t v_tag_2336_; 
lean_dec_ref(v_a_2324_);
v_a_2335_ = lean_ctor_get(v___x_2333_, 0);
lean_inc(v_a_2335_);
lean_dec_ref_known(v___x_2333_, 1);
v_tag_2336_ = 1;
struct lean_results_1 _res = {v_a_2335_, v_tag_2336_};
return _res;
}
}
}
else
{
lean_dec_ref(v_a_2324_);
lean_dec_ref(v___x_2306_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2323_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2323_);
lean_dec_ref(v___y_2323_);
return _res;
}
}
else
{
lean_dec_ref(v_a_2324_);
lean_dec_ref(v___x_2306_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2323_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2323_);
lean_dec_ref(v___y_2323_);
return _res;
}
}
v___jp_2343_:
{
lean_object* v___x_2347_; double v___x_2348_; double v___x_2349_; double v___x_2350_; double v___x_2351_; double v___x_2352_; lean_object* v___x_2353_; lean_object* v___x_2354_; lean_object* v___x_2355_; lean_object* v___x_2356_; lean_object* v___x_8114__overap_2357_; lean_object* v___x_2358_; 
v___x_2347_ = lean_io_mono_nanos_now();
v___x_2348_ = lean_float_of_nat(v___y_2344_);
lean_dec(v___y_2344_);
v___x_2349_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2350_ = lean_float_div(v___x_2348_, v___x_2349_);
v___x_2351_ = lean_float_of_nat(v___x_2347_);
lean_dec(v___x_2347_);
v___x_2352_ = lean_float_div(v___x_2351_, v___x_2349_);
v___x_2353_ = lean_box_float(v___x_2350_);
v___x_2354_ = lean_box_float(v___x_2352_);
v___x_2355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2355_, 0, v___x_2353_);
lean_ctor_set(v___x_2355_, 1, v___x_2354_);
v___x_2356_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2356_, 0, v_a_2346_);
lean_ctor_set(v___x_2356_, 1, v___x_2355_);
lean_inc_ref(v_toMonadRef_2309_);
v___x_8114__overap_2357_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback(lean_box(0), lean_box(0), v___x_2306_, v___x_2307_, v_toMonadRef_2309_, v___x_2321_, lean_box(0), v___x_2310_, v___f_2338_, v___x_2339_, v_hasTrace_2314_, v___x_2340_, v_options_2313_, v___x_2342_, v___y_2345_, v___f_2337_, v___x_2356_);
lean_inc(v_a_2265_);
lean_inc_ref(v_a_2264_);
lean_inc(v_a_2263_);
lean_inc_ref(v_a_2262_);
v___x_2358_ = lean_apply_5(v___x_8114__overap_2357_, v_a_2262_, v_a_2263_, v_a_2264_, v_a_2265_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2358_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2358_);
lean_dec_ref(v___x_2358_);
return _res;
}
v___jp_2359_:
{
lean_object* v___x_2363_; 
v___x_2363_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2363_, 0, v_a_2362_);
v___y_2344_ = v___y_2360_;
v___y_2345_ = v___y_2361_;
v_a_2346_ = v___x_2363_;
goto v___jp_2343_;
}
v___jp_2364_:
{
lean_object* v___x_2368_; 
v___x_2368_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2368_, 0, v_a_2367_);
v___y_2344_ = v___y_2365_;
v___y_2345_ = v___y_2366_;
v_a_2346_ = v___x_2368_;
goto v___jp_2343_;
}
v___jp_2369_:
{
uint8_t v___x_2373_; 
v___x_2373_ = l_Lean_Exception_isInterrupt(v_a_2372_);
if (v___x_2373_ == 0)
{
uint8_t v___x_2374_; 
lean_inc_ref(v_a_2372_);
v___x_2374_ = l_Lean_Exception_isRuntime(v_a_2372_);
if (v___x_2374_ == 0)
{
lean_object* v___x_2375_; lean_object* v___x_2376_; uint8_t v___x_2377_; 
v___x_2375_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__22));
v___x_2376_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25);
v___x_2377_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2320_, v_options_2313_, v___x_2376_);
if (v___x_2377_ == 0)
{
v___y_2365_ = v___y_2370_;
v___y_2366_ = v___y_2371_;
v_a_2367_ = v_a_2372_;
goto v___jp_2364_;
}
else
{
lean_object* v___x_2378_; lean_object* v___x_8133__overap_2379_; lean_object* v___x_2380_; 
v___x_2378_ = l_Lean_Exception_toMessageData(v_a_2372_);
lean_inc_ref(v_toMonadRef_2309_);
lean_inc_ref(v___x_2306_);
v___x_8133__overap_2379_ = l_Lean_addTrace___redArg(v___x_2306_, v___x_2307_, v_toMonadRef_2309_, v___x_2321_, v___x_2375_, v___x_2378_);
lean_inc(v_a_2265_);
lean_inc_ref(v_a_2264_);
lean_inc(v_a_2263_);
lean_inc_ref(v_a_2262_);
v___x_2380_ = lean_apply_5(v___x_8133__overap_2379_, v_a_2262_, v_a_2263_, v_a_2264_, v_a_2265_, lean_box(0));
if (lean_obj_tag(v___x_2380_) == 0)
{
lean_dec_ref_known(v___x_2380_, 1);
v___y_2365_ = v___y_2370_;
v___y_2366_ = v___y_2371_;
v_a_2367_ = v_a_2372_;
goto v___jp_2364_;
}
else
{
lean_object* v_a_2381_; 
lean_dec_ref(v_a_2372_);
v_a_2381_ = lean_ctor_get(v___x_2380_, 0);
lean_inc(v_a_2381_);
lean_dec_ref_known(v___x_2380_, 1);
v___y_2365_ = v___y_2370_;
v___y_2366_ = v___y_2371_;
v_a_2367_ = v_a_2381_;
goto v___jp_2364_;
}
}
}
else
{
v___y_2365_ = v___y_2370_;
v___y_2366_ = v___y_2371_;
v_a_2367_ = v_a_2372_;
goto v___jp_2364_;
}
}
else
{
v___y_2365_ = v___y_2370_;
v___y_2366_ = v___y_2371_;
v_a_2367_ = v_a_2372_;
goto v___jp_2364_;
}
}
v___jp_2382_:
{
lean_object* v___x_2386_; double v___x_2387_; double v___x_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; lean_object* v___x_8174__overap_2393_; lean_object* v___x_2394_; 
v___x_2386_ = lean_io_get_num_heartbeats();
v___x_2387_ = lean_float_of_nat(v___y_2383_);
lean_dec(v___y_2383_);
v___x_2388_ = lean_float_of_nat(v___x_2386_);
lean_dec(v___x_2386_);
v___x_2389_ = lean_box_float(v___x_2387_);
v___x_2390_ = lean_box_float(v___x_2388_);
v___x_2391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2391_, 0, v___x_2389_);
lean_ctor_set(v___x_2391_, 1, v___x_2390_);
v___x_2392_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2392_, 0, v_a_2385_);
lean_ctor_set(v___x_2392_, 1, v___x_2391_);
lean_inc_ref(v_toMonadRef_2309_);
v___x_8174__overap_2393_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback(lean_box(0), lean_box(0), v___x_2306_, v___x_2307_, v_toMonadRef_2309_, v___x_2321_, lean_box(0), v___x_2310_, v___f_2338_, v___x_2339_, v_hasTrace_2314_, v___x_2340_, v_options_2313_, v___x_2342_, v___y_2384_, v___f_2337_, v___x_2392_);
lean_inc(v_a_2265_);
lean_inc_ref(v_a_2264_);
lean_inc(v_a_2263_);
lean_inc_ref(v_a_2262_);
v___x_2394_ = lean_apply_5(v___x_8174__overap_2393_, v_a_2262_, v_a_2263_, v_a_2264_, v_a_2265_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2394_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2394_);
lean_dec_ref(v___x_2394_);
return _res;
}
v___jp_2395_:
{
lean_object* v___x_2399_; 
v___x_2399_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2399_, 0, v_a_2398_);
v___y_2383_ = v___y_2396_;
v___y_2384_ = v___y_2397_;
v_a_2385_ = v___x_2399_;
goto v___jp_2382_;
}
v___jp_2400_:
{
lean_object* v___x_2404_; 
v___x_2404_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2404_, 0, v_a_2403_);
v___y_2383_ = v___y_2401_;
v___y_2384_ = v___y_2402_;
v_a_2385_ = v___x_2404_;
goto v___jp_2382_;
}
v___jp_2405_:
{
uint8_t v___x_2409_; 
v___x_2409_ = l_Lean_Exception_isInterrupt(v_a_2408_);
if (v___x_2409_ == 0)
{
uint8_t v___x_2410_; 
lean_inc_ref(v_a_2408_);
v___x_2410_ = l_Lean_Exception_isRuntime(v_a_2408_);
if (v___x_2410_ == 0)
{
lean_object* v___x_2411_; lean_object* v___x_2412_; uint8_t v___x_2413_; 
v___x_2411_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__22));
v___x_2412_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25);
v___x_2413_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2320_, v_options_2313_, v___x_2412_);
if (v___x_2413_ == 0)
{
v___y_2401_ = v___y_2406_;
v___y_2402_ = v___y_2407_;
v_a_2403_ = v_a_2408_;
goto v___jp_2400_;
}
else
{
lean_object* v___x_2414_; lean_object* v___x_8193__overap_2415_; lean_object* v___x_2416_; 
v___x_2414_ = l_Lean_Exception_toMessageData(v_a_2408_);
lean_inc_ref(v_toMonadRef_2309_);
lean_inc_ref(v___x_2306_);
v___x_8193__overap_2415_ = l_Lean_addTrace___redArg(v___x_2306_, v___x_2307_, v_toMonadRef_2309_, v___x_2321_, v___x_2411_, v___x_2414_);
lean_inc(v_a_2265_);
lean_inc_ref(v_a_2264_);
lean_inc(v_a_2263_);
lean_inc_ref(v_a_2262_);
v___x_2416_ = lean_apply_5(v___x_8193__overap_2415_, v_a_2262_, v_a_2263_, v_a_2264_, v_a_2265_, lean_box(0));
if (lean_obj_tag(v___x_2416_) == 0)
{
lean_dec_ref_known(v___x_2416_, 1);
v___y_2401_ = v___y_2406_;
v___y_2402_ = v___y_2407_;
v_a_2403_ = v_a_2408_;
goto v___jp_2400_;
}
else
{
lean_object* v_a_2417_; 
lean_dec_ref(v_a_2408_);
v_a_2417_ = lean_ctor_get(v___x_2416_, 0);
lean_inc(v_a_2417_);
lean_dec_ref_known(v___x_2416_, 1);
v___y_2401_ = v___y_2406_;
v___y_2402_ = v___y_2407_;
v_a_2403_ = v_a_2417_;
goto v___jp_2400_;
}
}
}
else
{
v___y_2401_ = v___y_2406_;
v___y_2402_ = v___y_2407_;
v_a_2403_ = v_a_2408_;
goto v___jp_2400_;
}
}
else
{
v___y_2401_ = v___y_2406_;
v___y_2402_ = v___y_2407_;
v_a_2403_ = v_a_2408_;
goto v___jp_2400_;
}
}
v___jp_2418_:
{
lean_object* v___x_8093__overap_2419_; lean_object* v___x_2420_; 
lean_inc_ref(v___x_2306_);
v___x_8093__overap_2419_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces(lean_box(0), v___x_2306_, v___x_2307_);
lean_inc(v_a_2265_);
lean_inc_ref(v_a_2264_);
lean_inc(v_a_2263_);
lean_inc_ref(v_a_2262_);
v___x_2420_ = lean_apply_5(v___x_8093__overap_2419_, v_a_2262_, v_a_2263_, v_a_2264_, v_a_2265_, lean_box(0));
if (lean_ptr_tag(v___x_2420_) == 0)
{
lean_object* v_a_2421_; lean_object* v___x_2422_; lean_object* v___x_2423_; uint8_t v___x_2424_; 
v_a_2421_ = lean_ctor_get(v___x_2420_, 0);
lean_inc(v_a_2421_);
lean_dec_ref_known(v___x_2420_, 1);
v___x_2422_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2423_ = l_Lean_Option_get___redArg(v___x_2311_, v_options_2313_, v___x_2422_);
v___x_2424_ = lean_unbox(v___x_2423_);
lean_dec(v___x_2423_);
if (v___x_2424_ == 0)
{
lean_object* v___x_2425_; lean_object* v___x_2426_; 
v___x_2425_ = lean_io_mono_nanos_now();
lean_inc(v_a_2265_);
lean_inc_ref(v_a_2264_);
lean_inc(v_a_2263_);
lean_inc_ref(v_a_2262_);
v___x_2426_ = lean_apply_5(v_k_2261_, v_a_2262_, v_a_2263_, v_a_2264_, v_a_2265_, lean_box(0));
if (lean_ptr_tag(v___x_2426_) == 0)
{
lean_object* v_a_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; uint8_t v___x_2430_; 
v_a_2427_ = lean_ctor_get(v___x_2426_, 0);
lean_inc(v_a_2427_);
lean_dec_ref_known(v___x_2426_, 1);
v___x_2428_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__31));
v___x_2429_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32);
v___x_2430_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2320_, v_options_2313_, v___x_2429_);
if (v___x_2430_ == 0)
{
v___y_2360_ = v___x_2425_;
v___y_2361_ = v_a_2421_;
v_a_2362_ = v_a_2427_;
goto v___jp_2359_;
}
else
{
lean_object* v___x_2431_; lean_object* v___x_8154__overap_2432_; lean_object* v___x_2433_; 
lean_inc(v_a_2427_);
v___x_2431_ = l_Lean_MessageData_ofExpr(v_a_2427_);
lean_inc_ref(v_toMonadRef_2309_);
lean_inc_ref(v___x_2306_);
v___x_8154__overap_2432_ = l_Lean_addTrace___redArg(v___x_2306_, v___x_2307_, v_toMonadRef_2309_, v___x_2321_, v___x_2428_, v___x_2431_);
lean_inc(v_a_2265_);
lean_inc_ref(v_a_2264_);
lean_inc(v_a_2263_);
lean_inc_ref(v_a_2262_);
v___x_2433_ = lean_apply_5(v___x_8154__overap_2432_, v_a_2262_, v_a_2263_, v_a_2264_, v_a_2265_, lean_box(0));
if (lean_obj_tag(v___x_2433_) == 0)
{
lean_dec_ref_known(v___x_2433_, 1);
v___y_2360_ = v___x_2425_;
v___y_2361_ = v_a_2421_;
v_a_2362_ = v_a_2427_;
goto v___jp_2359_;
}
else
{
lean_object* v_a_2434_; 
lean_dec(v_a_2427_);
v_a_2434_ = lean_ctor_get(v___x_2433_, 0);
lean_inc(v_a_2434_);
lean_dec_ref_known(v___x_2433_, 1);
v___y_2370_ = v___x_2425_;
v___y_2371_ = v_a_2421_;
v_a_2372_ = v_a_2434_;
goto v___jp_2369_;
}
}
}
else
{
lean_object* v_a_2435_; 
v_a_2435_ = lean_ctor_get(v___x_2426_, 0);
lean_inc(v_a_2435_);
lean_dec_ref_known(v___x_2426_, 1);
v___y_2370_ = v___x_2425_;
v___y_2371_ = v_a_2421_;
v_a_2372_ = v_a_2435_;
goto v___jp_2369_;
}
}
else
{
lean_object* v___x_2436_; lean_object* v___x_2437_; 
v___x_2436_ = lean_io_get_num_heartbeats();
lean_inc(v_a_2265_);
lean_inc_ref(v_a_2264_);
lean_inc(v_a_2263_);
lean_inc_ref(v_a_2262_);
v___x_2437_ = lean_apply_5(v_k_2261_, v_a_2262_, v_a_2263_, v_a_2264_, v_a_2265_, lean_box(0));
if (lean_ptr_tag(v___x_2437_) == 0)
{
lean_object* v_a_2438_; lean_object* v___x_2439_; lean_object* v___x_2440_; uint8_t v___x_2441_; 
v_a_2438_ = lean_ctor_get(v___x_2437_, 0);
lean_inc(v_a_2438_);
lean_dec_ref_known(v___x_2437_, 1);
v___x_2439_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__31));
v___x_2440_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32);
v___x_2441_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2320_, v_options_2313_, v___x_2440_);
if (v___x_2441_ == 0)
{
v___y_2396_ = v___x_2436_;
v___y_2397_ = v_a_2421_;
v_a_2398_ = v_a_2438_;
goto v___jp_2395_;
}
else
{
lean_object* v___x_2442_; lean_object* v___x_8214__overap_2443_; lean_object* v___x_2444_; 
lean_inc(v_a_2438_);
v___x_2442_ = l_Lean_MessageData_ofExpr(v_a_2438_);
lean_inc_ref(v_toMonadRef_2309_);
lean_inc_ref(v___x_2306_);
v___x_8214__overap_2443_ = l_Lean_addTrace___redArg(v___x_2306_, v___x_2307_, v_toMonadRef_2309_, v___x_2321_, v___x_2439_, v___x_2442_);
lean_inc(v_a_2265_);
lean_inc_ref(v_a_2264_);
lean_inc(v_a_2263_);
lean_inc_ref(v_a_2262_);
v___x_2444_ = lean_apply_5(v___x_8214__overap_2443_, v_a_2262_, v_a_2263_, v_a_2264_, v_a_2265_, lean_box(0));
if (lean_obj_tag(v___x_2444_) == 0)
{
lean_dec_ref_known(v___x_2444_, 1);
v___y_2396_ = v___x_2436_;
v___y_2397_ = v_a_2421_;
v_a_2398_ = v_a_2438_;
goto v___jp_2395_;
}
else
{
lean_object* v_a_2445_; 
lean_dec(v_a_2438_);
v_a_2445_ = lean_ctor_get(v___x_2444_, 0);
lean_inc(v_a_2445_);
lean_dec_ref_known(v___x_2444_, 1);
v___y_2406_ = v___x_2436_;
v___y_2407_ = v_a_2421_;
v_a_2408_ = v_a_2445_;
goto v___jp_2405_;
}
}
}
else
{
lean_object* v_a_2446_; 
v_a_2446_ = lean_ctor_get(v___x_2437_, 0);
lean_inc(v_a_2446_);
lean_dec_ref_known(v___x_2437_, 1);
v___y_2406_ = v___x_2436_;
v___y_2407_ = v_a_2421_;
v_a_2408_ = v_a_2446_;
goto v___jp_2405_;
}
}
}
else
{
lean_object* v_a_2447_; uint8_t v_tag_2448_; 
lean_dec_ref(v___f_2337_);
lean_dec_ref(v___x_2306_);
lean_dec_ref(v_k_2261_);
v_a_2447_ = lean_ctor_get(v___x_2420_, 0);
lean_inc(v_a_2447_);
lean_dec_ref_known(v___x_2420_, 1);
v_tag_2448_ = 1;
struct lean_results_1 _res = {v_a_2447_, v_tag_2448_};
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___boxed(lean_object* v_inst_2476_, lean_object* v_inst_2477_, lean_object* v_f_2478_, lean_object* v_xs_2479_, lean_object* v_k_2480_, lean_object* v_a_2481_, lean_object* v_a_2482_, lean_object* v_a_2483_, lean_object* v_a_2484_, lean_object* v_a_2485_){
_start:
{
lean_object* v_res_2486_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg(v_inst_2476_, v_inst_2477_, v_f_2478_, v_xs_2479_, v_k_2480_, v_a_2481_, v_a_2482_, v_a_2483_, v_a_2484_);
v_res_2486_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2486_, 0, _res.v0);
}
lean_dec(v_a_2484_);
lean_dec_ref(v_a_2483_);
lean_dec(v_a_2482_);
lean_dec_ref(v_a_2481_);
return v_res_2486_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace(lean_object* v_00_u03b1_2487_, lean_object* v_00_u03b2_2488_, lean_object* v_inst_2489_, lean_object* v_inst_2490_, lean_object* v_f_2491_, lean_object* v_xs_2492_, lean_object* v_k_2493_, lean_object* v_a_2494_, lean_object* v_a_2495_, lean_object* v_a_2496_, lean_object* v_a_2497_){
_start:
{
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg(v_inst_2489_, v_inst_2490_, v_f_2491_, v_xs_2492_, v_k_2493_, v_a_2494_, v_a_2495_, v_a_2496_, v_a_2497_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___boxed(lean_object* v_00_u03b1_2501_, lean_object* v_00_u03b2_2502_, lean_object* v_inst_2503_, lean_object* v_inst_2504_, lean_object* v_f_2505_, lean_object* v_xs_2506_, lean_object* v_k_2507_, lean_object* v_a_2508_, lean_object* v_a_2509_, lean_object* v_a_2510_, lean_object* v_a_2511_, lean_object* v_a_2512_){
_start:
{
lean_object* v_res_2513_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace(v_00_u03b1_2501_, v_00_u03b2_2502_, v_inst_2503_, v_inst_2504_, v_f_2505_, v_xs_2506_, v_k_2507_, v_a_2508_, v_a_2509_, v_a_2510_, v_a_2511_);
v_res_2513_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2513_, 0, _res.v0);
}
lean_dec(v_a_2511_);
lean_dec_ref(v_a_2510_);
lean_dec(v_a_2509_);
lean_dec_ref(v_a_2508_);
return v_res_2513_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkAppM_spec__0___redArg(lean_object* v_k_2514_, uint8_t v_allowLevelAssignments_2515_, lean_object* v___y_2516_, lean_object* v___y_2517_, lean_object* v___y_2518_, lean_object* v___y_2519_){
_start:
{
lean_object* v___y_2521_; uint8_t v___y_2522_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_box(0), v_allowLevelAssignments_2515_, v_k_2514_, v___y_2516_, v___y_2517_, v___y_2518_, v___y_2519_);
v___y_2521_ = _res.v0;
v___y_2522_ = _res.v1;
}
if (v___y_2522_ == 0)
{
uint8_t v_tag_2523_; 
v_tag_2523_ = 0;
struct lean_results_1 _res = {v___y_2521_, v_tag_2523_};
return _res;
}
else
{
uint8_t v_tag_2524_; 
v_tag_2524_ = 1;
struct lean_results_1 _res = {v___y_2521_, v_tag_2524_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkAppM_spec__0___redArg___boxed(lean_object* v_k_2525_, lean_object* v_allowLevelAssignments_2526_, lean_object* v___y_2527_, lean_object* v___y_2528_, lean_object* v___y_2529_, lean_object* v___y_2530_, lean_object* v___y_2531_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_2532_; lean_object* v_res_2533_; 
v_allowLevelAssignments_boxed_2532_ = lean_unbox(v_allowLevelAssignments_2526_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkAppM_spec__0___redArg(v_k_2525_, v_allowLevelAssignments_boxed_2532_, v___y_2527_, v___y_2528_, v___y_2529_, v___y_2530_);
v_res_2533_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2533_, 0, _res.v0);
}
lean_dec(v___y_2530_);
lean_dec_ref(v___y_2529_);
lean_dec(v___y_2528_);
lean_dec_ref(v___y_2527_);
return v_res_2533_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkAppM_spec__0(lean_object* v_00_u03b1_2534_, lean_object* v_k_2535_, uint8_t v_allowLevelAssignments_2536_, lean_object* v___y_2537_, lean_object* v___y_2538_, lean_object* v___y_2539_, lean_object* v___y_2540_){
_start:
{
return l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkAppM_spec__0___redArg(v_k_2535_, v_allowLevelAssignments_2536_, v___y_2537_, v___y_2538_, v___y_2539_, v___y_2540_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkAppM_spec__0___boxed(lean_object* v_00_u03b1_2544_, lean_object* v_k_2545_, lean_object* v_allowLevelAssignments_2546_, lean_object* v___y_2547_, lean_object* v___y_2548_, lean_object* v___y_2549_, lean_object* v___y_2550_, lean_object* v___y_2551_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_2552_; lean_object* v_res_2553_; 
v_allowLevelAssignments_boxed_2552_ = lean_unbox(v_allowLevelAssignments_2546_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkAppM_spec__0(v_00_u03b1_2544_, v_k_2545_, v_allowLevelAssignments_boxed_2552_, v___y_2547_, v___y_2548_, v___y_2549_, v___y_2550_);
v_res_2553_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2553_, 0, _res.v0);
}
lean_dec(v___y_2550_);
lean_dec_ref(v___y_2549_);
lean_dec(v___y_2548_);
lean_dec_ref(v___y_2547_);
return v_res_2553_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAppM___lam__0(lean_object* v_constName_2554_, lean_object* v_xs_2555_, lean_object* v___y_2556_, lean_object* v___y_2557_, lean_object* v___y_2558_, lean_object* v___y_2559_){
_start:
{
lean_object* v___y_2561_; uint8_t v___y_2562_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun(v_constName_2554_, v___y_2556_, v___y_2557_, v___y_2558_, v___y_2559_);
v___y_2561_ = _res.v0;
v___y_2562_ = _res.v1;
}
if (v___y_2562_ == 0)
{
lean_object* v_fst_2563_; lean_object* v_snd_2564_; 
v_fst_2563_ = lean_ctor_get(v___y_2561_, 0);
lean_inc(v_fst_2563_);
v_snd_2564_ = lean_ctor_get(v___y_2561_, 1);
lean_inc(v_snd_2564_);
lean_dec(v___y_2561_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs(v_fst_2563_, v_snd_2564_, v_xs_2555_, v___y_2556_, v___y_2557_, v___y_2558_, v___y_2559_);
}
else
{
uint8_t v_tag_2567_; 
v_tag_2567_ = 1;
struct lean_results_1 _res = {v___y_2561_, v_tag_2567_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAppM___lam__0___boxed(lean_object* v_constName_2568_, lean_object* v_xs_2569_, lean_object* v___y_2570_, lean_object* v___y_2571_, lean_object* v___y_2572_, lean_object* v___y_2573_, lean_object* v___y_2574_){
_start:
{
lean_object* v_res_2575_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM___lam__0(v_constName_2568_, v_xs_2569_, v___y_2570_, v___y_2571_, v___y_2572_, v___y_2573_);
v_res_2575_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2575_, 0, _res.v0);
}
lean_dec(v___y_2573_);
lean_dec_ref(v___y_2572_);
lean_dec(v___y_2571_);
lean_dec_ref(v___y_2570_);
lean_dec_ref(v_xs_2569_);
return v_res_2575_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_2576_; lean_object* v___x_2577_; lean_object* v___x_2578_; 
v___x_2576_ = lean_unsigned_to_nat(32u);
v___x_2577_ = lean_mk_empty_array_with_capacity(v___x_2576_);
v___x_2578_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2578_, 0, v___x_2577_);
return v___x_2578_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__3___redArg___closed__1(void){
_start:
{
size_t v___x_2579_; lean_object* v___x_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; lean_object* v___x_2583_; lean_object* v___x_2584_; 
v___x_2579_ = ((size_t)5ULL);
v___x_2580_ = lean_unsigned_to_nat(0u);
v___x_2581_ = lean_unsigned_to_nat(32u);
v___x_2582_ = lean_mk_empty_array_with_capacity(v___x_2581_);
v___x_2583_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__3___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__3___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__3___redArg___closed__0);
v___x_2584_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2584_, 0, v___x_2583_);
lean_ctor_set(v___x_2584_, 1, v___x_2582_);
lean_ctor_set(v___x_2584_, 2, v___x_2580_);
lean_ctor_set(v___x_2584_, 3, v___x_2580_);
lean_ctor_set_usize(v___x_2584_, 4, v___x_2579_);
return v___x_2584_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__3___redArg(lean_object* v___y_2585_){
_start:
{
lean_object* v___x_2587_; lean_object* v_traceState_2588_; lean_object* v_traces_2589_; lean_object* v___x_2590_; lean_object* v_traceState_2591_; lean_object* v_env_2592_; lean_object* v_nextMacroScope_2593_; lean_object* v_ngen_2594_; lean_object* v_auxDeclNGen_2595_; lean_object* v_cache_2596_; lean_object* v_recordedDeps_2597_; lean_object* v_messages_2598_; lean_object* v_infoState_2599_; lean_object* v_snapshotTasks_2600_; lean_object* v___x_2602_; uint8_t v_isShared_2603_; uint8_t v_isSharedCheck_2619_; 
v___x_2587_ = lean_st_ref_get(v___y_2585_);
v_traceState_2588_ = lean_ctor_get(v___x_2587_, 4);
lean_inc_ref(v_traceState_2588_);
lean_dec(v___x_2587_);
v_traces_2589_ = lean_ctor_get(v_traceState_2588_, 0);
lean_inc_ref(v_traces_2589_);
lean_dec_ref(v_traceState_2588_);
v___x_2590_ = lean_st_ref_take(v___y_2585_);
v_traceState_2591_ = lean_ctor_get(v___x_2590_, 4);
v_env_2592_ = lean_ctor_get(v___x_2590_, 0);
v_nextMacroScope_2593_ = lean_ctor_get(v___x_2590_, 1);
v_ngen_2594_ = lean_ctor_get(v___x_2590_, 2);
v_auxDeclNGen_2595_ = lean_ctor_get(v___x_2590_, 3);
v_cache_2596_ = lean_ctor_get(v___x_2590_, 5);
v_recordedDeps_2597_ = lean_ctor_get(v___x_2590_, 6);
v_messages_2598_ = lean_ctor_get(v___x_2590_, 7);
v_infoState_2599_ = lean_ctor_get(v___x_2590_, 8);
v_snapshotTasks_2600_ = lean_ctor_get(v___x_2590_, 9);
v_isSharedCheck_2619_ = !lean_is_exclusive(v___x_2590_);
if (v_isSharedCheck_2619_ == 0)
{
v___x_2602_ = v___x_2590_;
v_isShared_2603_ = v_isSharedCheck_2619_;
goto v_resetjp_2601_;
}
else
{
lean_inc(v_snapshotTasks_2600_);
lean_inc(v_infoState_2599_);
lean_inc(v_messages_2598_);
lean_inc(v_recordedDeps_2597_);
lean_inc(v_cache_2596_);
lean_inc(v_traceState_2591_);
lean_inc(v_auxDeclNGen_2595_);
lean_inc(v_ngen_2594_);
lean_inc(v_nextMacroScope_2593_);
lean_inc(v_env_2592_);
lean_dec(v___x_2590_);
v___x_2602_ = lean_box(0);
v_isShared_2603_ = v_isSharedCheck_2619_;
goto v_resetjp_2601_;
}
v_resetjp_2601_:
{
uint64_t v_tid_2604_; lean_object* v___x_2606_; uint8_t v_isShared_2607_; uint8_t v_isSharedCheck_2617_; 
v_tid_2604_ = lean_ctor_get_uint64(v_traceState_2591_, sizeof(void*)*1);
v_isSharedCheck_2617_ = !lean_is_exclusive(v_traceState_2591_);
if (v_isSharedCheck_2617_ == 0)
{
lean_object* v_unused_2618_; 
v_unused_2618_ = lean_ctor_get(v_traceState_2591_, 0);
lean_dec(v_unused_2618_);
v___x_2606_ = v_traceState_2591_;
v_isShared_2607_ = v_isSharedCheck_2617_;
goto v_resetjp_2605_;
}
else
{
lean_dec(v_traceState_2591_);
v___x_2606_ = lean_box(0);
v_isShared_2607_ = v_isSharedCheck_2617_;
goto v_resetjp_2605_;
}
v_resetjp_2605_:
{
lean_object* v___x_2608_; lean_object* v___x_2610_; 
v___x_2608_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__3___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__3___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__3___redArg___closed__1);
if (v_isShared_2607_ == 0)
{
lean_ctor_set(v___x_2606_, 0, v___x_2608_);
v___x_2610_ = v___x_2606_;
goto v_reusejp_2609_;
}
else
{
lean_object* v_reuseFailAlloc_2616_; 
v_reuseFailAlloc_2616_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2616_, 0, v___x_2608_);
lean_ctor_set_uint64(v_reuseFailAlloc_2616_, sizeof(void*)*1, v_tid_2604_);
v___x_2610_ = v_reuseFailAlloc_2616_;
goto v_reusejp_2609_;
}
v_reusejp_2609_:
{
lean_object* v___x_2612_; 
if (v_isShared_2603_ == 0)
{
lean_ctor_set(v___x_2602_, 4, v___x_2610_);
v___x_2612_ = v___x_2602_;
goto v_reusejp_2611_;
}
else
{
lean_object* v_reuseFailAlloc_2615_; 
v_reuseFailAlloc_2615_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2615_, 0, v_env_2592_);
lean_ctor_set(v_reuseFailAlloc_2615_, 1, v_nextMacroScope_2593_);
lean_ctor_set(v_reuseFailAlloc_2615_, 2, v_ngen_2594_);
lean_ctor_set(v_reuseFailAlloc_2615_, 3, v_auxDeclNGen_2595_);
lean_ctor_set(v_reuseFailAlloc_2615_, 4, v___x_2610_);
lean_ctor_set(v_reuseFailAlloc_2615_, 5, v_cache_2596_);
lean_ctor_set(v_reuseFailAlloc_2615_, 6, v_recordedDeps_2597_);
lean_ctor_set(v_reuseFailAlloc_2615_, 7, v_messages_2598_);
lean_ctor_set(v_reuseFailAlloc_2615_, 8, v_infoState_2599_);
lean_ctor_set(v_reuseFailAlloc_2615_, 9, v_snapshotTasks_2600_);
v___x_2612_ = v_reuseFailAlloc_2615_;
goto v_reusejp_2611_;
}
v_reusejp_2611_:
{
lean_object* v___x_2613_; uint8_t v_tag_2614_; 
v___x_2613_ = lean_st_ref_put(v___y_2585_, v___x_2612_);
v_tag_2614_ = 0;
struct lean_results_1 _res = {v_traces_2589_, v_tag_2614_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__3___redArg___boxed(lean_object* v___y_2620_, lean_object* v___y_2621_){
_start:
{
lean_object* v_res_2622_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__3___redArg(v___y_2620_);
v_res_2622_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2622_, 0, _res.v0);
}
lean_dec(v___y_2620_);
return v_res_2622_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__9(lean_object* v_opts_2623_, lean_object* v_opt_2624_){
_start:
{
lean_object* v_name_2625_; lean_object* v_defValue_2626_; lean_object* v_map_2627_; lean_object* v___x_2628_; 
v_name_2625_ = lean_ctor_get(v_opt_2624_, 0);
v_defValue_2626_ = lean_ctor_get(v_opt_2624_, 1);
v_map_2627_ = lean_ctor_get(v_opts_2623_, 0);
v___x_2628_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2627_, v_name_2625_);
if (!lean_is_scalar(v___x_2628_))
{
lean_object* v_val_2629_; 
v_val_2629_ = lean_ctor_get(v___x_2628_, 0);
lean_inc(v_val_2629_);
lean_dec_ref_known(v___x_2628_, 1);
if (lean_obj_tag(v_val_2629_) == 3)
{
lean_object* v_v_2630_; 
v_v_2630_ = lean_ctor_get(v_val_2629_, 0);
lean_inc(v_v_2630_);
lean_dec_ref_known(v_val_2629_, 1);
return v_v_2630_;
}
else
{
lean_dec(v_val_2629_);
lean_inc(v_defValue_2626_);
return v_defValue_2626_;
}
}
else
{
lean_inc(v_defValue_2626_);
return v_defValue_2626_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__9___boxed(lean_object* v_opts_2631_, lean_object* v_opt_2632_){
_start:
{
lean_object* v_res_2633_; 
v_res_2633_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__9(v_opts_2631_, v_opt_2632_);
lean_dec_ref(v_opt_2632_);
lean_dec_ref(v_opts_2631_);
return v_res_2633_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__4(lean_object* v_opts_2634_, lean_object* v_opt_2635_){
_start:
{
lean_object* v_name_2636_; lean_object* v_defValue_2637_; lean_object* v_map_2638_; lean_object* v___x_2639_; 
v_name_2636_ = lean_ctor_get(v_opt_2635_, 0);
v_defValue_2637_ = lean_ctor_get(v_opt_2635_, 1);
v_map_2638_ = lean_ctor_get(v_opts_2634_, 0);
v___x_2639_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2638_, v_name_2636_);
if (!lean_is_scalar(v___x_2639_))
{
lean_object* v_val_2641_; 
v_val_2641_ = lean_ctor_get(v___x_2639_, 0);
lean_inc(v_val_2641_);
lean_dec_ref_known(v___x_2639_, 1);
if (lean_obj_tag(v_val_2641_) == 1)
{
uint8_t v_v_2642_; 
v_v_2642_ = lean_ctor_get_uint8(v_val_2641_, 0);
lean_dec_ref_known(v_val_2641_, 0);
return v_v_2642_;
}
else
{
uint8_t v___x_2643_; 
lean_dec(v_val_2641_);
v___x_2643_ = lean_unbox(v_defValue_2637_);
return v___x_2643_;
}
}
else
{
uint8_t v___x_2640_; 
v___x_2640_ = lean_unbox(v_defValue_2637_);
return v___x_2640_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__4___boxed(lean_object* v_opts_2644_, lean_object* v_opt_2645_){
_start:
{
uint8_t v_res_2646_; lean_object* v_r_2647_; 
v_res_2646_ = l_Lean_Option_get___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__4(v_opts_2644_, v_opt_2645_);
lean_dec_ref(v_opt_2645_);
lean_dec_ref(v_opts_2644_);
v_r_2647_ = lean_box(v_res_2646_);
return v_r_2647_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__8(lean_object* v_e_2648_){
_start:
{
if (lean_ptr_tag(v_e_2648_) == 0)
{
uint8_t v___x_2649_; 
v___x_2649_ = 2;
return v___x_2649_;
}
else
{
lean_object* v_a_2650_; uint8_t v___x_2651_; 
v_a_2650_ = lean_ctor_get(v_e_2648_, 0);
v___x_2651_ = l_Lean_Expr_hasSyntheticSorry(v_a_2650_);
if (v___x_2651_ == 0)
{
uint8_t v___x_2652_; 
v___x_2652_ = 0;
return v___x_2652_;
}
else
{
uint8_t v___x_2653_; 
v___x_2653_ = 1;
return v___x_2653_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__8___boxed(lean_object* v_e_2654_){
_start:
{
uint8_t v_res_2655_; lean_object* v_r_2656_; 
v_res_2655_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__8(v_e_2654_);
lean_dec_ref(v_e_2654_);
v_r_2656_ = lean_box(v_res_2655_);
return v_r_2656_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__6_spec__7(size_t v_sz_2657_, size_t v_i_2658_, lean_object* v_bs_2659_){
_start:
{
uint8_t v___x_2660_; 
v___x_2660_ = lean_usize_dec_lt(v_i_2658_, v_sz_2657_);
if (v___x_2660_ == 0)
{
return v_bs_2659_;
}
else
{
lean_object* v_v_2661_; lean_object* v_msg_2662_; lean_object* v___x_2663_; lean_object* v_bs_x27_2664_; size_t v___x_2665_; size_t v___x_2666_; lean_object* v___x_2667_; 
v_v_2661_ = lean_array_uget_borrowed(v_bs_2659_, v_i_2658_);
v_msg_2662_ = lean_ctor_get(v_v_2661_, 1);
lean_inc_ref(v_msg_2662_);
v___x_2663_ = lean_unsigned_to_nat(0u);
v_bs_x27_2664_ = lean_array_uset(v_bs_2659_, v_i_2658_, v___x_2663_);
v___x_2665_ = ((size_t)1ULL);
v___x_2666_ = lean_usize_add(v_i_2658_, v___x_2665_);
v___x_2667_ = lean_array_uset(v_bs_x27_2664_, v_i_2658_, v_msg_2662_);
v_i_2658_ = v___x_2666_;
v_bs_2659_ = v___x_2667_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__6_spec__7___boxed(lean_object* v_sz_2669_, lean_object* v_i_2670_, lean_object* v_bs_2671_){
_start:
{
size_t v_sz_boxed_2672_; size_t v_i_boxed_2673_; lean_object* v_res_2674_; 
v_sz_boxed_2672_ = lean_unbox_usize(v_sz_2669_);
lean_dec(v_sz_2669_);
v_i_boxed_2673_ = lean_unbox_usize(v_i_2670_);
lean_dec(v_i_2670_);
v_res_2674_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__6_spec__7(v_sz_boxed_2672_, v_i_boxed_2673_, v_bs_2671_);
return v_res_2674_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__6(lean_object* v_oldTraces_2675_, lean_object* v_data_2676_, lean_object* v_ref_2677_, lean_object* v_msg_2678_, lean_object* v___y_2679_, lean_object* v___y_2680_, lean_object* v___y_2681_, lean_object* v___y_2682_){
_start:
{
lean_object* v_toCold_2684_; lean_object* v_currRecDepth_2685_; lean_object* v_ref_2686_; uint16_t v_optionFlags_2687_; uint8_t v_suppressElabErrors_2688_; uint8_t v_checkDeprecated_2689_; uint8_t v_isRecordingDeps_2690_; lean_object* v_ref_2691_; lean_object* v___x_2692_; lean_object* v___x_2693_; lean_object* v_traceState_2694_; lean_object* v_traces_2695_; lean_object* v___x_2696_; size_t v_sz_2697_; size_t v___x_2698_; lean_object* v___x_2699_; lean_object* v_msg_2700_; lean_object* v___y_2701_; uint8_t v___y_2702_; lean_object* v___x_2703_; lean_object* v_traceState_2704_; lean_object* v_env_2705_; lean_object* v_nextMacroScope_2706_; lean_object* v_ngen_2707_; lean_object* v_auxDeclNGen_2708_; lean_object* v_cache_2709_; lean_object* v_recordedDeps_2710_; lean_object* v_messages_2711_; lean_object* v_infoState_2712_; lean_object* v_snapshotTasks_2713_; lean_object* v___x_2715_; uint8_t v_isShared_2716_; uint8_t v_isSharedCheck_2734_; 
v_toCold_2684_ = lean_ctor_get(v___y_2681_, 0);
v_currRecDepth_2685_ = lean_ctor_get(v___y_2681_, 1);
v_ref_2686_ = lean_ctor_get(v___y_2681_, 2);
v_optionFlags_2687_ = lean_ctor_get_uint16(v___y_2681_, sizeof(void*)*3);
v_suppressElabErrors_2688_ = lean_ctor_get_uint8(v___y_2681_, sizeof(void*)*3 + 2);
v_checkDeprecated_2689_ = lean_ctor_get_uint8(v___y_2681_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2690_ = lean_ctor_get_uint8(v___y_2681_, sizeof(void*)*3 + 4);
v_ref_2691_ = l_Lean_replaceRef(v_ref_2677_, v_ref_2686_);
lean_inc(v_currRecDepth_2685_);
lean_inc_ref(v_toCold_2684_);
v___x_2692_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2692_, 0, v_toCold_2684_);
lean_ctor_set(v___x_2692_, 1, v_currRecDepth_2685_);
lean_ctor_set(v___x_2692_, 2, v_ref_2691_);
lean_ctor_set_uint16(v___x_2692_, sizeof(void*)*3, v_optionFlags_2687_);
lean_ctor_set_uint8(v___x_2692_, sizeof(void*)*3 + 2, v_suppressElabErrors_2688_);
lean_ctor_set_uint8(v___x_2692_, sizeof(void*)*3 + 3, v_checkDeprecated_2689_);
lean_ctor_set_uint8(v___x_2692_, sizeof(void*)*3 + 4, v_isRecordingDeps_2690_);
v___x_2693_ = lean_st_ref_get(v___y_2682_);
v_traceState_2694_ = lean_ctor_get(v___x_2693_, 4);
lean_inc_ref(v_traceState_2694_);
lean_dec(v___x_2693_);
v_traces_2695_ = lean_ctor_get(v_traceState_2694_, 0);
lean_inc_ref(v_traces_2695_);
lean_dec_ref(v_traceState_2694_);
v___x_2696_ = l_Lean_PersistentArray_toArray___redArg(v_traces_2695_);
lean_dec_ref(v_traces_2695_);
v_sz_2697_ = lean_array_size(v___x_2696_);
v___x_2698_ = ((size_t)0ULL);
v___x_2699_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__6_spec__7(v_sz_2697_, v___x_2698_, v___x_2696_);
v_msg_2700_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_2700_, 0, v_data_2676_);
lean_ctor_set(v_msg_2700_, 1, v_msg_2678_);
lean_ctor_set(v_msg_2700_, 2, v___x_2699_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException_spec__0_spec__0(v_msg_2700_, v___y_2679_, v___y_2680_, v___x_2692_, v___y_2682_);
v___y_2701_ = _res.v0;
v___y_2702_ = _res.v1;
}
lean_dec_ref_known(v___x_2692_, 3);
v___x_2703_ = lean_st_ref_take(v___y_2682_);
v_traceState_2704_ = lean_ctor_get(v___x_2703_, 4);
v_env_2705_ = lean_ctor_get(v___x_2703_, 0);
v_nextMacroScope_2706_ = lean_ctor_get(v___x_2703_, 1);
v_ngen_2707_ = lean_ctor_get(v___x_2703_, 2);
v_auxDeclNGen_2708_ = lean_ctor_get(v___x_2703_, 3);
v_cache_2709_ = lean_ctor_get(v___x_2703_, 5);
v_recordedDeps_2710_ = lean_ctor_get(v___x_2703_, 6);
v_messages_2711_ = lean_ctor_get(v___x_2703_, 7);
v_infoState_2712_ = lean_ctor_get(v___x_2703_, 8);
v_snapshotTasks_2713_ = lean_ctor_get(v___x_2703_, 9);
v_isSharedCheck_2734_ = !lean_is_exclusive(v___x_2703_);
if (v_isSharedCheck_2734_ == 0)
{
v___x_2715_ = v___x_2703_;
v_isShared_2716_ = v_isSharedCheck_2734_;
goto v_resetjp_2714_;
}
else
{
lean_inc(v_snapshotTasks_2713_);
lean_inc(v_infoState_2712_);
lean_inc(v_messages_2711_);
lean_inc(v_recordedDeps_2710_);
lean_inc(v_cache_2709_);
lean_inc(v_traceState_2704_);
lean_inc(v_auxDeclNGen_2708_);
lean_inc(v_ngen_2707_);
lean_inc(v_nextMacroScope_2706_);
lean_inc(v_env_2705_);
lean_dec(v___x_2703_);
v___x_2715_ = lean_box(0);
v_isShared_2716_ = v_isSharedCheck_2734_;
goto v_resetjp_2714_;
}
v_resetjp_2714_:
{
uint64_t v_tid_2717_; lean_object* v___x_2719_; uint8_t v_isShared_2720_; uint8_t v_isSharedCheck_2732_; 
v_tid_2717_ = lean_ctor_get_uint64(v_traceState_2704_, sizeof(void*)*1);
v_isSharedCheck_2732_ = !lean_is_exclusive(v_traceState_2704_);
if (v_isSharedCheck_2732_ == 0)
{
lean_object* v_unused_2733_; 
v_unused_2733_ = lean_ctor_get(v_traceState_2704_, 0);
lean_dec(v_unused_2733_);
v___x_2719_ = v_traceState_2704_;
v_isShared_2720_ = v_isSharedCheck_2732_;
goto v_resetjp_2718_;
}
else
{
lean_dec(v_traceState_2704_);
v___x_2719_ = lean_box(0);
v_isShared_2720_ = v_isSharedCheck_2732_;
goto v_resetjp_2718_;
}
v_resetjp_2718_:
{
lean_object* v___x_2721_; lean_object* v___x_2722_; lean_object* v___x_2723_; lean_object* v___x_2725_; 
v___x_2721_ = lean_box(0);
v___x_2722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2722_, 0, v_ref_2677_);
lean_ctor_set(v___x_2722_, 1, v___y_2701_);
v___x_2723_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_2675_, v___x_2722_);
if (v_isShared_2720_ == 0)
{
lean_ctor_set(v___x_2719_, 0, v___x_2723_);
v___x_2725_ = v___x_2719_;
goto v_reusejp_2724_;
}
else
{
lean_object* v_reuseFailAlloc_2731_; 
v_reuseFailAlloc_2731_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2731_, 0, v___x_2723_);
lean_ctor_set_uint64(v_reuseFailAlloc_2731_, sizeof(void*)*1, v_tid_2717_);
v___x_2725_ = v_reuseFailAlloc_2731_;
goto v_reusejp_2724_;
}
v_reusejp_2724_:
{
lean_object* v___x_2727_; 
if (v_isShared_2716_ == 0)
{
lean_ctor_set(v___x_2715_, 4, v___x_2725_);
v___x_2727_ = v___x_2715_;
goto v_reusejp_2726_;
}
else
{
lean_object* v_reuseFailAlloc_2730_; 
v_reuseFailAlloc_2730_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2730_, 0, v_env_2705_);
lean_ctor_set(v_reuseFailAlloc_2730_, 1, v_nextMacroScope_2706_);
lean_ctor_set(v_reuseFailAlloc_2730_, 2, v_ngen_2707_);
lean_ctor_set(v_reuseFailAlloc_2730_, 3, v_auxDeclNGen_2708_);
lean_ctor_set(v_reuseFailAlloc_2730_, 4, v___x_2725_);
lean_ctor_set(v_reuseFailAlloc_2730_, 5, v_cache_2709_);
lean_ctor_set(v_reuseFailAlloc_2730_, 6, v_recordedDeps_2710_);
lean_ctor_set(v_reuseFailAlloc_2730_, 7, v_messages_2711_);
lean_ctor_set(v_reuseFailAlloc_2730_, 8, v_infoState_2712_);
lean_ctor_set(v_reuseFailAlloc_2730_, 9, v_snapshotTasks_2713_);
v___x_2727_ = v_reuseFailAlloc_2730_;
goto v_reusejp_2726_;
}
v_reusejp_2726_:
{
lean_object* v___x_2728_; uint8_t v_tag_2729_; 
v___x_2728_ = lean_st_ref_put(v___y_2682_, v___x_2727_);
v_tag_2729_ = 0;
struct lean_results_1 _res = {v___x_2721_, v_tag_2729_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__6___boxed(lean_object* v_oldTraces_2735_, lean_object* v_data_2736_, lean_object* v_ref_2737_, lean_object* v_msg_2738_, lean_object* v___y_2739_, lean_object* v___y_2740_, lean_object* v___y_2741_, lean_object* v___y_2742_, lean_object* v___y_2743_){
_start:
{
lean_object* v_res_2744_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__6(v_oldTraces_2735_, v_data_2736_, v_ref_2737_, v_msg_2738_, v___y_2739_, v___y_2740_, v___y_2741_, v___y_2742_);
v_res_2744_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2744_, 0, _res.v0);
}
lean_dec(v___y_2742_);
lean_dec_ref(v___y_2741_);
lean_dec(v___y_2740_);
lean_dec_ref(v___y_2739_);
return v_res_2744_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__7___redArg(lean_object* v_x_2745_){
_start:
{
if (lean_ptr_tag(v_x_2745_) == 0)
{
lean_object* v_a_2747_; uint8_t v_tag_2748_; 
v_a_2747_ = lean_ctor_get(v_x_2745_, 0);
v_tag_2748_ = 1;
lean_inc(v_a_2747_);
struct lean_results_1 _res = {v_a_2747_, v_tag_2748_};
return _res;
}
else
{
lean_object* v_a_2749_; uint8_t v_tag_2750_; 
v_a_2749_ = lean_ctor_get(v_x_2745_, 0);
v_tag_2750_ = 0;
lean_inc(v_a_2749_);
struct lean_results_1 _res = {v_a_2749_, v_tag_2750_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__7___redArg___boxed(lean_object* v_x_2751_, lean_object* v___y_2752_){
_start:
{
lean_object* v_res_2753_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__7___redArg(v_x_2751_);
v_res_2753_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2753_, 0, _res.v0);
}
lean_dec_ref(v_x_2751_);
return v_res_2753_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5___closed__1(void){
_start:
{
lean_object* v___x_2755_; lean_object* v___x_2756_; 
v___x_2755_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5___closed__0));
v___x_2756_ = l_Lean_stringToMessageData(v___x_2755_);
return v___x_2756_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5(lean_object* v_cls_2757_, uint8_t v_collapsed_2758_, lean_object* v_tag_2759_, lean_object* v_opts_2760_, uint8_t v_clsEnabled_2761_, lean_object* v_oldTraces_2762_, lean_object* v_msg_2763_, lean_object* v_resStartStop_2764_, lean_object* v___y_2765_, lean_object* v___y_2766_, lean_object* v___y_2767_, lean_object* v___y_2768_){
_start:
{
lean_object* v_fst_2770_; lean_object* v_snd_2771_; lean_object* v___y_2773_; lean_object* v___y_2774_; lean_object* v_data_2775_; lean_object* v_fst_2781_; lean_object* v_snd_2782_; lean_object* v___x_2783_; uint8_t v___x_2784_; lean_object* v___y_2786_; lean_object* v_a_2787_; uint8_t v___y_2802_; double v___y_2835_; 
v_fst_2770_ = lean_ctor_get(v_resStartStop_2764_, 0);
lean_inc(v_fst_2770_);
v_snd_2771_ = lean_ctor_get(v_resStartStop_2764_, 1);
lean_inc(v_snd_2771_);
lean_dec_ref(v_resStartStop_2764_);
v_fst_2781_ = lean_ctor_get(v_snd_2771_, 0);
lean_inc(v_fst_2781_);
v_snd_2782_ = lean_ctor_get(v_snd_2771_, 1);
lean_inc(v_snd_2782_);
lean_dec(v_snd_2771_);
v___x_2783_ = l_Lean_trace_profiler;
v___x_2784_ = l_Lean_Option_get___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__4(v_opts_2760_, v___x_2783_);
if (v___x_2784_ == 0)
{
v___y_2802_ = v___x_2784_;
goto v___jp_2801_;
}
else
{
lean_object* v___x_2840_; uint8_t v___x_2841_; 
v___x_2840_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2841_ = l_Lean_Option_get___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__4(v_opts_2760_, v___x_2840_);
if (v___x_2841_ == 0)
{
lean_object* v___x_2842_; lean_object* v___x_2843_; double v___x_2844_; double v___x_2845_; double v___x_2846_; 
v___x_2842_ = l_Lean_trace_profiler_threshold;
v___x_2843_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__9(v_opts_2760_, v___x_2842_);
v___x_2844_ = lean_float_of_nat(v___x_2843_);
lean_dec(v___x_2843_);
v___x_2845_ = lean_float_of_bits(4652007308841189376ULL);
v___x_2846_ = lean_float_div(v___x_2844_, v___x_2845_);
v___y_2835_ = v___x_2846_;
goto v___jp_2834_;
}
else
{
lean_object* v___x_2847_; lean_object* v___x_2848_; double v___x_2849_; 
v___x_2847_ = l_Lean_trace_profiler_threshold;
v___x_2848_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__9(v_opts_2760_, v___x_2847_);
v___x_2849_ = lean_float_of_nat(v___x_2848_);
lean_dec(v___x_2848_);
v___y_2835_ = v___x_2849_;
goto v___jp_2834_;
}
}
v___jp_2772_:
{
lean_object* v___y_2776_; uint8_t v___y_2777_; 
lean_inc(v___y_2774_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__6(v_oldTraces_2762_, v_data_2775_, v___y_2774_, v___y_2773_, v___y_2765_, v___y_2766_, v___y_2767_, v___y_2768_);
v___y_2776_ = _res.v0;
v___y_2777_ = _res.v1;
}
if (v___y_2777_ == 0)
{
lean_object* v___y_2778_; uint8_t v___y_2779_; 
lean_dec(v___y_2776_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__7___redArg(v_fst_2770_);
v___y_2778_ = _res.v0;
v___y_2779_ = _res.v1;
}
lean_dec(v_fst_2770_);
struct lean_results_1 _res = {v___y_2778_, v___y_2779_};
return _res;
}
else
{
uint8_t v_tag_2780_; 
lean_dec(v_fst_2770_);
v_tag_2780_ = 1;
struct lean_results_1 _res = {v___y_2776_, v_tag_2780_};
return _res;
}
}
v___jp_2785_:
{
uint8_t v_result_2788_; lean_object* v___x_2789_; lean_object* v___x_2790_; double v___x_2791_; lean_object* v_data_2792_; 
v_result_2788_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__8(v_fst_2770_);
v___x_2789_ = lean_box(v_result_2788_);
v___x_2790_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2790_, 0, v___x_2789_);
v___x_2791_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_2759_);
lean_inc_ref(v___x_2790_);
lean_inc(v_cls_2757_);
v_data_2792_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2792_, 0, v_cls_2757_);
lean_ctor_set(v_data_2792_, 1, v___x_2790_);
lean_ctor_set(v_data_2792_, 2, v_tag_2759_);
lean_ctor_set_float(v_data_2792_, sizeof(void*)*3, v___x_2791_);
lean_ctor_set_float(v_data_2792_, sizeof(void*)*3 + 8, v___x_2791_);
lean_ctor_set_uint8(v_data_2792_, sizeof(void*)*3 + 16, v_collapsed_2758_);
if (v___x_2784_ == 0)
{
lean_dec_ref_known(v___x_2790_, 1);
lean_dec(v_snd_2782_);
lean_dec(v_fst_2781_);
lean_dec_ref(v_tag_2759_);
lean_dec(v_cls_2757_);
v___y_2773_ = v_a_2787_;
v___y_2774_ = v___y_2786_;
v_data_2775_ = v_data_2792_;
goto v___jp_2772_;
}
else
{
lean_object* v_data_2793_; double v___x_2794_; double v___x_2795_; 
lean_dec_ref_known(v_data_2792_, 3);
v_data_2793_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2793_, 0, v_cls_2757_);
lean_ctor_set(v_data_2793_, 1, v___x_2790_);
lean_ctor_set(v_data_2793_, 2, v_tag_2759_);
v___x_2794_ = lean_unbox_float(v_fst_2781_);
lean_dec(v_fst_2781_);
lean_ctor_set_float(v_data_2793_, sizeof(void*)*3, v___x_2794_);
v___x_2795_ = lean_unbox_float(v_snd_2782_);
lean_dec(v_snd_2782_);
lean_ctor_set_float(v_data_2793_, sizeof(void*)*3 + 8, v___x_2795_);
lean_ctor_set_uint8(v_data_2793_, sizeof(void*)*3 + 16, v_collapsed_2758_);
v___y_2773_ = v_a_2787_;
v___y_2774_ = v___y_2786_;
v_data_2775_ = v_data_2793_;
goto v___jp_2772_;
}
}
v___jp_2796_:
{
lean_object* v_ref_2797_; lean_object* v___x_2798_; 
v_ref_2797_ = lean_ctor_get(v___y_2767_, 2);
lean_inc(v___y_2768_);
lean_inc_ref(v___y_2767_);
lean_inc(v___y_2766_);
lean_inc_ref(v___y_2765_);
lean_inc(v_fst_2770_);
v___x_2798_ = lean_apply_6(v_msg_2763_, v_fst_2770_, v___y_2765_, v___y_2766_, v___y_2767_, v___y_2768_, lean_box(0));
if (lean_ptr_tag(v___x_2798_) == 0)
{
lean_object* v_a_2799_; 
v_a_2799_ = lean_ctor_get(v___x_2798_, 0);
lean_inc(v_a_2799_);
lean_dec_ref_known(v___x_2798_, 1);
v___y_2786_ = v_ref_2797_;
v_a_2787_ = v_a_2799_;
goto v___jp_2785_;
}
else
{
lean_object* v___x_2800_; 
lean_dec_ref_known(v___x_2798_, 1);
v___x_2800_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5___closed__1);
v___y_2786_ = v_ref_2797_;
v_a_2787_ = v___x_2800_;
goto v___jp_2785_;
}
}
v___jp_2801_:
{
if (v_clsEnabled_2761_ == 0)
{
if (v___y_2802_ == 0)
{
lean_object* v___x_2803_; lean_object* v_traceState_2804_; lean_object* v_env_2805_; lean_object* v_nextMacroScope_2806_; lean_object* v_ngen_2807_; lean_object* v_auxDeclNGen_2808_; lean_object* v_cache_2809_; lean_object* v_recordedDeps_2810_; lean_object* v_messages_2811_; lean_object* v_infoState_2812_; lean_object* v_snapshotTasks_2813_; lean_object* v___x_2815_; uint8_t v_isShared_2816_; uint8_t v_isSharedCheck_2833_; 
lean_dec(v_snd_2782_);
lean_dec(v_fst_2781_);
lean_dec_ref(v_msg_2763_);
lean_dec_ref(v_tag_2759_);
lean_dec(v_cls_2757_);
v___x_2803_ = lean_st_ref_take(v___y_2768_);
v_traceState_2804_ = lean_ctor_get(v___x_2803_, 4);
v_env_2805_ = lean_ctor_get(v___x_2803_, 0);
v_nextMacroScope_2806_ = lean_ctor_get(v___x_2803_, 1);
v_ngen_2807_ = lean_ctor_get(v___x_2803_, 2);
v_auxDeclNGen_2808_ = lean_ctor_get(v___x_2803_, 3);
v_cache_2809_ = lean_ctor_get(v___x_2803_, 5);
v_recordedDeps_2810_ = lean_ctor_get(v___x_2803_, 6);
v_messages_2811_ = lean_ctor_get(v___x_2803_, 7);
v_infoState_2812_ = lean_ctor_get(v___x_2803_, 8);
v_snapshotTasks_2813_ = lean_ctor_get(v___x_2803_, 9);
v_isSharedCheck_2833_ = !lean_is_exclusive(v___x_2803_);
if (v_isSharedCheck_2833_ == 0)
{
v___x_2815_ = v___x_2803_;
v_isShared_2816_ = v_isSharedCheck_2833_;
goto v_resetjp_2814_;
}
else
{
lean_inc(v_snapshotTasks_2813_);
lean_inc(v_infoState_2812_);
lean_inc(v_messages_2811_);
lean_inc(v_recordedDeps_2810_);
lean_inc(v_cache_2809_);
lean_inc(v_traceState_2804_);
lean_inc(v_auxDeclNGen_2808_);
lean_inc(v_ngen_2807_);
lean_inc(v_nextMacroScope_2806_);
lean_inc(v_env_2805_);
lean_dec(v___x_2803_);
v___x_2815_ = lean_box(0);
v_isShared_2816_ = v_isSharedCheck_2833_;
goto v_resetjp_2814_;
}
v_resetjp_2814_:
{
uint64_t v_tid_2817_; lean_object* v_traces_2818_; lean_object* v___x_2820_; uint8_t v_isShared_2821_; uint8_t v_isSharedCheck_2832_; 
v_tid_2817_ = lean_ctor_get_uint64(v_traceState_2804_, sizeof(void*)*1);
v_traces_2818_ = lean_ctor_get(v_traceState_2804_, 0);
v_isSharedCheck_2832_ = !lean_is_exclusive(v_traceState_2804_);
if (v_isSharedCheck_2832_ == 0)
{
v___x_2820_ = v_traceState_2804_;
v_isShared_2821_ = v_isSharedCheck_2832_;
goto v_resetjp_2819_;
}
else
{
lean_inc(v_traces_2818_);
lean_dec(v_traceState_2804_);
v___x_2820_ = lean_box(0);
v_isShared_2821_ = v_isSharedCheck_2832_;
goto v_resetjp_2819_;
}
v_resetjp_2819_:
{
lean_object* v___x_2822_; lean_object* v___x_2824_; 
v___x_2822_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_2762_, v_traces_2818_);
lean_dec_ref(v_traces_2818_);
if (v_isShared_2821_ == 0)
{
lean_ctor_set(v___x_2820_, 0, v___x_2822_);
v___x_2824_ = v___x_2820_;
goto v_reusejp_2823_;
}
else
{
lean_object* v_reuseFailAlloc_2831_; 
v_reuseFailAlloc_2831_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2831_, 0, v___x_2822_);
lean_ctor_set_uint64(v_reuseFailAlloc_2831_, sizeof(void*)*1, v_tid_2817_);
v___x_2824_ = v_reuseFailAlloc_2831_;
goto v_reusejp_2823_;
}
v_reusejp_2823_:
{
lean_object* v___x_2826_; 
if (v_isShared_2816_ == 0)
{
lean_ctor_set(v___x_2815_, 4, v___x_2824_);
v___x_2826_ = v___x_2815_;
goto v_reusejp_2825_;
}
else
{
lean_object* v_reuseFailAlloc_2830_; 
v_reuseFailAlloc_2830_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2830_, 0, v_env_2805_);
lean_ctor_set(v_reuseFailAlloc_2830_, 1, v_nextMacroScope_2806_);
lean_ctor_set(v_reuseFailAlloc_2830_, 2, v_ngen_2807_);
lean_ctor_set(v_reuseFailAlloc_2830_, 3, v_auxDeclNGen_2808_);
lean_ctor_set(v_reuseFailAlloc_2830_, 4, v___x_2824_);
lean_ctor_set(v_reuseFailAlloc_2830_, 5, v_cache_2809_);
lean_ctor_set(v_reuseFailAlloc_2830_, 6, v_recordedDeps_2810_);
lean_ctor_set(v_reuseFailAlloc_2830_, 7, v_messages_2811_);
lean_ctor_set(v_reuseFailAlloc_2830_, 8, v_infoState_2812_);
lean_ctor_set(v_reuseFailAlloc_2830_, 9, v_snapshotTasks_2813_);
v___x_2826_ = v_reuseFailAlloc_2830_;
goto v_reusejp_2825_;
}
v_reusejp_2825_:
{
lean_object* v___x_2827_; lean_object* v___y_2828_; uint8_t v___y_2829_; 
v___x_2827_ = lean_st_ref_put(v___y_2768_, v___x_2826_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__7___redArg(v_fst_2770_);
v___y_2828_ = _res.v0;
v___y_2829_ = _res.v1;
}
lean_dec(v_fst_2770_);
struct lean_results_1 _res = {v___y_2828_, v___y_2829_};
return _res;
}
}
}
}
}
else
{
goto v___jp_2796_;
}
}
else
{
goto v___jp_2796_;
}
}
v___jp_2834_:
{
double v___x_2836_; double v___x_2837_; double v___x_2838_; uint8_t v___x_2839_; 
v___x_2836_ = lean_unbox_float(v_snd_2782_);
v___x_2837_ = lean_unbox_float(v_fst_2781_);
v___x_2838_ = lean_float_sub(v___x_2836_, v___x_2837_);
v___x_2839_ = lean_float_decLt(v___y_2835_, v___x_2838_);
v___y_2802_ = v___x_2839_;
goto v___jp_2801_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5___boxed(lean_object* v_cls_2850_, lean_object* v_collapsed_2851_, lean_object* v_tag_2852_, lean_object* v_opts_2853_, lean_object* v_clsEnabled_2854_, lean_object* v_oldTraces_2855_, lean_object* v_msg_2856_, lean_object* v_resStartStop_2857_, lean_object* v___y_2858_, lean_object* v___y_2859_, lean_object* v___y_2860_, lean_object* v___y_2861_, lean_object* v___y_2862_){
_start:
{
uint8_t v_collapsed_boxed_2863_; uint8_t v_clsEnabled_boxed_2864_; lean_object* v_res_2865_; 
v_collapsed_boxed_2863_ = lean_unbox(v_collapsed_2851_);
v_clsEnabled_boxed_2864_ = lean_unbox(v_clsEnabled_2854_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5(v_cls_2850_, v_collapsed_boxed_2863_, v_tag_2852_, v_opts_2853_, v_clsEnabled_boxed_2864_, v_oldTraces_2855_, v_msg_2856_, v_resStartStop_2857_, v___y_2858_, v___y_2859_, v___y_2860_, v___y_2861_);
v_res_2865_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2865_, 0, _res.v0);
}
lean_dec(v___y_2861_);
lean_dec_ref(v___y_2860_);
lean_dec(v___y_2859_);
lean_dec_ref(v___y_2858_);
lean_dec_ref(v_opts_2853_);
return v_res_2865_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__1(lean_object* v_a_2866_, lean_object* v_a_2867_){
_start:
{
if (!lean_is_scalar(v_a_2866_))
{
lean_object* v_head_2869_; lean_object* v_tail_2870_; lean_object* v___x_2872_; uint8_t v_isShared_2873_; uint8_t v_isSharedCheck_2879_; 
v_head_2869_ = lean_ctor_get(v_a_2866_, 0);
v_tail_2870_ = lean_ctor_get(v_a_2866_, 1);
v_isSharedCheck_2879_ = !lean_is_exclusive(v_a_2866_);
if (v_isSharedCheck_2879_ == 0)
{
v___x_2872_ = v_a_2866_;
v_isShared_2873_ = v_isSharedCheck_2879_;
goto v_resetjp_2871_;
}
else
{
lean_inc(v_tail_2870_);
lean_inc(v_head_2869_);
lean_dec(v_a_2866_);
v___x_2872_ = lean_box(0);
v_isShared_2873_ = v_isSharedCheck_2879_;
goto v_resetjp_2871_;
}
v_resetjp_2871_:
{
lean_object* v___x_2874_; lean_object* v___x_2876_; 
v___x_2874_ = l_Lean_MessageData_ofExpr(v_head_2869_);
if (v_isShared_2873_ == 0)
{
lean_ctor_set(v___x_2872_, 1, v_a_2867_);
lean_ctor_set(v___x_2872_, 0, v___x_2874_);
v___x_2876_ = v___x_2872_;
goto v_reusejp_2875_;
}
else
{
lean_object* v_reuseFailAlloc_2878_; 
v_reuseFailAlloc_2878_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2878_, 0, v___x_2874_);
lean_ctor_set(v_reuseFailAlloc_2878_, 1, v_a_2867_);
v___x_2876_ = v_reuseFailAlloc_2878_;
goto v_reusejp_2875_;
}
v_reusejp_2875_:
{
v_a_2866_ = v_tail_2870_;
v_a_2867_ = v___x_2876_;
goto _start;
}
}
}
else
{
lean_object* v___x_2868_; 
v___x_2868_ = l_List_reverse___redArg(v_a_2867_);
return v___x_2868_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1___lam__0(lean_object* v_f_2880_, lean_object* v_xs_2881_, lean_object* v_x_2882_, lean_object* v___y_2883_, lean_object* v___y_2884_, lean_object* v___y_2885_, lean_object* v___y_2886_){
_start:
{
lean_object* v___x_2888_; lean_object* v___x_2889_; lean_object* v___x_2890_; lean_object* v___x_2891_; lean_object* v___x_2892_; lean_object* v___x_2893_; lean_object* v___x_2894_; lean_object* v___x_2895_; lean_object* v___x_2896_; lean_object* v___x_2897_; uint8_t v_tag_2898_; 
v___x_2888_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__1, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__1_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__1);
v___x_2889_ = l_Lean_MessageData_ofName(v_f_2880_);
v___x_2890_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2890_, 0, v___x_2888_);
lean_ctor_set(v___x_2890_, 1, v___x_2889_);
v___x_2891_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__3, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__3_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__3);
v___x_2892_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2892_, 0, v___x_2890_);
lean_ctor_set(v___x_2892_, 1, v___x_2891_);
v___x_2893_ = lean_array_to_list(v_xs_2881_);
v___x_2894_ = lean_box(0);
v___x_2895_ = l_List_mapTR_loop___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__1(v___x_2893_, v___x_2894_);
v___x_2896_ = l_Lean_MessageData_ofList(v___x_2895_);
v___x_2897_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2897_, 0, v___x_2892_);
lean_ctor_set(v___x_2897_, 1, v___x_2896_);
v_tag_2898_ = 0;
struct lean_results_1 _res = {v___x_2897_, v_tag_2898_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1___lam__0___boxed(lean_object* v_f_2899_, lean_object* v_xs_2900_, lean_object* v_x_2901_, lean_object* v___y_2902_, lean_object* v___y_2903_, lean_object* v___y_2904_, lean_object* v___y_2905_, lean_object* v___y_2906_){
_start:
{
lean_object* v_res_2907_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1___lam__0(v_f_2899_, v_xs_2900_, v_x_2901_, v___y_2902_, v___y_2903_, v___y_2904_, v___y_2905_);
v_res_2907_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2907_, 0, _res.v0);
}
lean_dec(v___y_2905_);
lean_dec_ref(v___y_2904_);
lean_dec(v___y_2903_);
lean_dec_ref(v___y_2902_);
lean_dec_ref(v_x_2901_);
return v_res_2907_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2(lean_object* v_cls_2910_, lean_object* v_msg_2911_, lean_object* v___y_2912_, lean_object* v___y_2913_, lean_object* v___y_2914_, lean_object* v___y_2915_){
_start:
{
lean_object* v_ref_2917_; lean_object* v___y_2918_; uint8_t v___y_2919_; lean_object* v___x_2920_; lean_object* v_traceState_2921_; lean_object* v_env_2922_; lean_object* v_nextMacroScope_2923_; lean_object* v_ngen_2924_; lean_object* v_auxDeclNGen_2925_; lean_object* v_cache_2926_; lean_object* v_recordedDeps_2927_; lean_object* v_messages_2928_; lean_object* v_infoState_2929_; lean_object* v_snapshotTasks_2930_; lean_object* v___x_2932_; uint8_t v_isShared_2933_; uint8_t v_isSharedCheck_2958_; 
v_ref_2917_ = lean_ctor_get(v___y_2914_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException_spec__0_spec__0(v_msg_2911_, v___y_2912_, v___y_2913_, v___y_2914_, v___y_2915_);
v___y_2918_ = _res.v0;
v___y_2919_ = _res.v1;
}
v___x_2920_ = lean_st_ref_take(v___y_2915_);
v_traceState_2921_ = lean_ctor_get(v___x_2920_, 4);
v_env_2922_ = lean_ctor_get(v___x_2920_, 0);
v_nextMacroScope_2923_ = lean_ctor_get(v___x_2920_, 1);
v_ngen_2924_ = lean_ctor_get(v___x_2920_, 2);
v_auxDeclNGen_2925_ = lean_ctor_get(v___x_2920_, 3);
v_cache_2926_ = lean_ctor_get(v___x_2920_, 5);
v_recordedDeps_2927_ = lean_ctor_get(v___x_2920_, 6);
v_messages_2928_ = lean_ctor_get(v___x_2920_, 7);
v_infoState_2929_ = lean_ctor_get(v___x_2920_, 8);
v_snapshotTasks_2930_ = lean_ctor_get(v___x_2920_, 9);
v_isSharedCheck_2958_ = !lean_is_exclusive(v___x_2920_);
if (v_isSharedCheck_2958_ == 0)
{
v___x_2932_ = v___x_2920_;
v_isShared_2933_ = v_isSharedCheck_2958_;
goto v_resetjp_2931_;
}
else
{
lean_inc(v_snapshotTasks_2930_);
lean_inc(v_infoState_2929_);
lean_inc(v_messages_2928_);
lean_inc(v_recordedDeps_2927_);
lean_inc(v_cache_2926_);
lean_inc(v_traceState_2921_);
lean_inc(v_auxDeclNGen_2925_);
lean_inc(v_ngen_2924_);
lean_inc(v_nextMacroScope_2923_);
lean_inc(v_env_2922_);
lean_dec(v___x_2920_);
v___x_2932_ = lean_box(0);
v_isShared_2933_ = v_isSharedCheck_2958_;
goto v_resetjp_2931_;
}
v_resetjp_2931_:
{
uint64_t v_tid_2934_; lean_object* v_traces_2935_; lean_object* v___x_2937_; uint8_t v_isShared_2938_; uint8_t v_isSharedCheck_2957_; 
v_tid_2934_ = lean_ctor_get_uint64(v_traceState_2921_, sizeof(void*)*1);
v_traces_2935_ = lean_ctor_get(v_traceState_2921_, 0);
v_isSharedCheck_2957_ = !lean_is_exclusive(v_traceState_2921_);
if (v_isSharedCheck_2957_ == 0)
{
v___x_2937_ = v_traceState_2921_;
v_isShared_2938_ = v_isSharedCheck_2957_;
goto v_resetjp_2936_;
}
else
{
lean_inc(v_traces_2935_);
lean_dec(v_traceState_2921_);
v___x_2937_ = lean_box(0);
v_isShared_2938_ = v_isSharedCheck_2957_;
goto v_resetjp_2936_;
}
v_resetjp_2936_:
{
lean_object* v___x_2939_; lean_object* v___x_2940_; double v___x_2941_; uint8_t v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v___x_2945_; lean_object* v___x_2946_; lean_object* v___x_2947_; lean_object* v___x_2948_; lean_object* v___x_2950_; 
v___x_2939_ = lean_box(0);
v___x_2940_ = lean_box(0);
v___x_2941_ = lean_float_of_bits(0ULL);
v___x_2942_ = 0;
v___x_2943_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__28));
v___x_2944_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2944_, 0, v_cls_2910_);
lean_ctor_set(v___x_2944_, 1, v___x_2940_);
lean_ctor_set(v___x_2944_, 2, v___x_2943_);
lean_ctor_set_float(v___x_2944_, sizeof(void*)*3, v___x_2941_);
lean_ctor_set_float(v___x_2944_, sizeof(void*)*3 + 8, v___x_2941_);
lean_ctor_set_uint8(v___x_2944_, sizeof(void*)*3 + 16, v___x_2942_);
v___x_2945_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2___closed__0));
v___x_2946_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2946_, 0, v___x_2944_);
lean_ctor_set(v___x_2946_, 1, v___y_2918_);
lean_ctor_set(v___x_2946_, 2, v___x_2945_);
lean_inc(v_ref_2917_);
v___x_2947_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2947_, 0, v_ref_2917_);
lean_ctor_set(v___x_2947_, 1, v___x_2946_);
v___x_2948_ = l_Lean_PersistentArray_push___redArg(v_traces_2935_, v___x_2947_);
if (v_isShared_2938_ == 0)
{
lean_ctor_set(v___x_2937_, 0, v___x_2948_);
v___x_2950_ = v___x_2937_;
goto v_reusejp_2949_;
}
else
{
lean_object* v_reuseFailAlloc_2956_; 
v_reuseFailAlloc_2956_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2956_, 0, v___x_2948_);
lean_ctor_set_uint64(v_reuseFailAlloc_2956_, sizeof(void*)*1, v_tid_2934_);
v___x_2950_ = v_reuseFailAlloc_2956_;
goto v_reusejp_2949_;
}
v_reusejp_2949_:
{
lean_object* v___x_2952_; 
if (v_isShared_2933_ == 0)
{
lean_ctor_set(v___x_2932_, 4, v___x_2950_);
v___x_2952_ = v___x_2932_;
goto v_reusejp_2951_;
}
else
{
lean_object* v_reuseFailAlloc_2955_; 
v_reuseFailAlloc_2955_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2955_, 0, v_env_2922_);
lean_ctor_set(v_reuseFailAlloc_2955_, 1, v_nextMacroScope_2923_);
lean_ctor_set(v_reuseFailAlloc_2955_, 2, v_ngen_2924_);
lean_ctor_set(v_reuseFailAlloc_2955_, 3, v_auxDeclNGen_2925_);
lean_ctor_set(v_reuseFailAlloc_2955_, 4, v___x_2950_);
lean_ctor_set(v_reuseFailAlloc_2955_, 5, v_cache_2926_);
lean_ctor_set(v_reuseFailAlloc_2955_, 6, v_recordedDeps_2927_);
lean_ctor_set(v_reuseFailAlloc_2955_, 7, v_messages_2928_);
lean_ctor_set(v_reuseFailAlloc_2955_, 8, v_infoState_2929_);
lean_ctor_set(v_reuseFailAlloc_2955_, 9, v_snapshotTasks_2930_);
v___x_2952_ = v_reuseFailAlloc_2955_;
goto v_reusejp_2951_;
}
v_reusejp_2951_:
{
lean_object* v___x_2953_; uint8_t v_tag_2954_; 
v___x_2953_ = lean_st_ref_put(v___y_2915_, v___x_2952_);
v_tag_2954_ = 0;
struct lean_results_1 _res = {v___x_2939_, v_tag_2954_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2___boxed(lean_object* v_cls_2959_, lean_object* v_msg_2960_, lean_object* v___y_2961_, lean_object* v___y_2962_, lean_object* v___y_2963_, lean_object* v___y_2964_, lean_object* v___y_2965_){
_start:
{
lean_object* v_res_2966_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2(v_cls_2959_, v_msg_2960_, v___y_2961_, v___y_2962_, v___y_2963_, v___y_2964_);
v_res_2966_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2966_, 0, _res.v0);
}
lean_dec(v___y_2964_);
lean_dec_ref(v___y_2963_);
lean_dec(v___y_2962_);
lean_dec_ref(v___y_2961_);
return v_res_2966_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1(lean_object* v_f_2967_, lean_object* v_xs_2968_, lean_object* v_k_2969_, lean_object* v_a_2970_, lean_object* v_a_2971_, lean_object* v_a_2972_, lean_object* v_a_2973_){
_start:
{
lean_object* v_toCold_2975_; lean_object* v_options_2976_; uint8_t v_hasTrace_2977_; 
v_toCold_2975_ = lean_ctor_get(v_a_2972_, 0);
v_options_2976_ = lean_ctor_get(v_toCold_2975_, 2);
v_hasTrace_2977_ = lean_ctor_get_uint8(v_options_2976_, sizeof(void*)*1);
if (v_hasTrace_2977_ == 0)
{
lean_object* v___x_2978_; 
lean_dec_ref(v_xs_2968_);
lean_dec(v_f_2967_);
lean_inc(v_a_2973_);
lean_inc_ref(v_a_2972_);
lean_inc(v_a_2971_);
lean_inc_ref(v_a_2970_);
v___x_2978_ = lean_apply_5(v_k_2969_, v_a_2970_, v_a_2971_, v_a_2972_, v_a_2973_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2978_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2978_);
lean_dec_ref(v___x_2978_);
return _res;
}
else
{
lean_object* v_inheritedTraceOptions_2979_; lean_object* v___f_2980_; lean_object* v___y_2982_; lean_object* v_a_2983_; lean_object* v___x_2995_; lean_object* v___x_2996_; lean_object* v___x_2997_; uint8_t v___x_2998_; lean_object* v___y_3000_; lean_object* v___y_3001_; lean_object* v_a_3002_; lean_object* v___y_3016_; lean_object* v___y_3017_; lean_object* v_a_3018_; lean_object* v___y_3021_; lean_object* v___y_3022_; lean_object* v_a_3023_; lean_object* v___y_3026_; lean_object* v___y_3027_; lean_object* v_a_3028_; lean_object* v___y_3038_; lean_object* v___y_3039_; lean_object* v_a_3040_; lean_object* v___y_3051_; lean_object* v___y_3052_; lean_object* v_a_3053_; lean_object* v___y_3056_; lean_object* v___y_3057_; lean_object* v_a_3058_; lean_object* v___y_3061_; lean_object* v___y_3062_; lean_object* v_a_3063_; 
v_inheritedTraceOptions_2979_ = lean_ctor_get(v_toCold_2975_, 11);
v___f_2980_ = lean_alloc_closure((void*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1___lam__0___boxed), 8, 2);
lean_closure_set(v___f_2980_, 0, v_f_2967_);
lean_closure_set(v___f_2980_, 1, v_xs_2968_);
v___x_2995_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__27));
v___x_2996_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__28));
v___x_2997_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__29, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__29_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__29);
v___x_2998_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2979_, v_options_2976_, v___x_2997_);
if (v___x_2998_ == 0)
{
lean_object* v___x_3097_; uint8_t v___x_3098_; 
v___x_3097_ = l_Lean_trace_profiler;
v___x_3098_ = l_Lean_Option_get___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__4(v_options_2976_, v___x_3097_);
if (v___x_3098_ == 0)
{
lean_object* v___x_3099_; 
lean_dec_ref(v___f_2980_);
lean_inc(v_a_2973_);
lean_inc_ref(v_a_2972_);
lean_inc(v_a_2971_);
lean_inc_ref(v_a_2970_);
v___x_3099_ = lean_apply_5(v_k_2969_, v_a_2970_, v_a_2971_, v_a_2972_, v_a_2973_, lean_box(0));
if (lean_ptr_tag(v___x_3099_) == 0)
{
lean_object* v_a_3100_; lean_object* v___x_3101_; lean_object* v___x_3102_; uint8_t v___x_3103_; 
v_a_3100_ = lean_ctor_get(v___x_3099_, 0);
lean_inc(v_a_3100_);
v___x_3101_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__31));
v___x_3102_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32);
v___x_3103_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2979_, v_options_2976_, v___x_3102_);
if (v___x_3103_ == 0)
{
lean_dec(v_a_3100_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3099_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3099_);
lean_dec_ref(v___x_3099_);
return _res;
}
else
{
lean_object* v___x_3105_; uint8_t v_isShared_3106_; uint8_t v_isSharedCheck_3114_; 
v_isSharedCheck_3114_ = !lean_is_exclusive(v___x_3099_);
if (v_isSharedCheck_3114_ == 0)
{
lean_object* v_unused_3115_; 
v_unused_3115_ = lean_ctor_get(v___x_3099_, 0);
lean_dec(v_unused_3115_);
v___x_3105_ = v___x_3099_;
v_isShared_3106_ = v_isSharedCheck_3114_;
goto v_resetjp_3104_;
}
else
{
lean_dec(v___x_3099_);
v___x_3105_ = lean_box(0);
v_isShared_3106_ = v_isSharedCheck_3114_;
goto v_resetjp_3104_;
}
v_resetjp_3104_:
{
lean_object* v___x_3107_; lean_object* v___y_3108_; uint8_t v___y_3109_; 
lean_inc(v_a_3100_);
v___x_3107_ = l_Lean_MessageData_ofExpr(v_a_3100_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2(v___x_3101_, v___x_3107_, v_a_2970_, v_a_2971_, v_a_2972_, v_a_2973_);
v___y_3108_ = _res.v0;
v___y_3109_ = _res.v1;
}
if (v___y_3109_ == 0)
{
uint8_t v_tag_3110_; 
lean_dec(v___y_3108_);
lean_del_object(v___x_3105_);
v_tag_3110_ = 0;
struct lean_results_1 _res = {v_a_3100_, v_tag_3110_};
return _res;
}
else
{
lean_object* v___x_3112_; 
lean_dec(v_a_3100_);
lean_inc(v___y_3108_);
if (v_isShared_3106_ == 0)
{
lean_ctor_set_tag(v___x_3105_, 1);
lean_ctor_set(v___x_3105_, 0, v___y_3108_);
v___x_3112_ = v___x_3105_;
goto v_reusejp_3111_;
}
else
{
lean_object* v_reuseFailAlloc_3113_; 
v_reuseFailAlloc_3113_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3113_, 0, v___y_3108_);
v___x_3112_ = v_reuseFailAlloc_3113_;
goto v_reusejp_3111_;
}
v_reusejp_3111_:
{
v___y_2982_ = v___x_3112_;
v_a_2983_ = v___y_3108_;
goto v___jp_2981_;
}
}
}
}
}
else
{
lean_object* v_a_3116_; 
v_a_3116_ = lean_ctor_get(v___x_3099_, 0);
lean_inc(v_a_3116_);
v___y_2982_ = v___x_3099_;
v_a_2983_ = v_a_3116_;
goto v___jp_2981_;
}
}
else
{
goto v___jp_3072_;
}
}
else
{
goto v___jp_3072_;
}
v___jp_2981_:
{
uint8_t v___x_2984_; 
v___x_2984_ = l_Lean_Exception_isInterrupt(v_a_2983_);
if (v___x_2984_ == 0)
{
uint8_t v___x_2985_; 
lean_inc_ref(v_a_2983_);
v___x_2985_ = l_Lean_Exception_isRuntime(v_a_2983_);
if (v___x_2985_ == 0)
{
lean_object* v___x_2986_; lean_object* v___x_2987_; uint8_t v___x_2988_; 
lean_dec_ref(v___y_2982_);
v___x_2986_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__22));
v___x_2987_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25);
v___x_2988_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2979_, v_options_2976_, v___x_2987_);
if (v___x_2988_ == 0)
{
uint8_t v_tag_2989_; 
v_tag_2989_ = 1;
struct lean_results_1 _res = {v_a_2983_, v_tag_2989_};
return _res;
}
else
{
lean_object* v___x_2990_; lean_object* v___y_2991_; uint8_t v___y_2992_; 
v___x_2990_ = l_Lean_Exception_toMessageData(v_a_2983_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2(v___x_2986_, v___x_2990_, v_a_2970_, v_a_2971_, v_a_2972_, v_a_2973_);
v___y_2991_ = _res.v0;
v___y_2992_ = _res.v1;
}
if (v___y_2992_ == 0)
{
uint8_t v_tag_2993_; 
lean_dec(v___y_2991_);
v_tag_2993_ = 1;
struct lean_results_1 _res = {v_a_2983_, v_tag_2993_};
return _res;
}
else
{
uint8_t v_tag_2994_; 
lean_dec_ref(v_a_2983_);
v_tag_2994_ = 1;
struct lean_results_1 _res = {v___y_2991_, v_tag_2994_};
return _res;
}
}
}
else
{
lean_dec_ref(v_a_2983_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2982_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2982_);
lean_dec_ref(v___y_2982_);
return _res;
}
}
else
{
lean_dec_ref(v_a_2983_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2982_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2982_);
lean_dec_ref(v___y_2982_);
return _res;
}
}
v___jp_2999_:
{
lean_object* v___x_3003_; double v___x_3004_; double v___x_3005_; double v___x_3006_; double v___x_3007_; double v___x_3008_; lean_object* v___x_3009_; lean_object* v___x_3010_; lean_object* v___x_3011_; lean_object* v___x_3012_; 
v___x_3003_ = lean_io_mono_nanos_now();
v___x_3004_ = lean_float_of_nat(v___y_3000_);
lean_dec(v___y_3000_);
v___x_3005_ = lean_float_of_bits(4741671816366391296ULL);
v___x_3006_ = lean_float_div(v___x_3004_, v___x_3005_);
v___x_3007_ = lean_float_of_nat(v___x_3003_);
lean_dec(v___x_3003_);
v___x_3008_ = lean_float_div(v___x_3007_, v___x_3005_);
v___x_3009_ = lean_box_float(v___x_3006_);
v___x_3010_ = lean_box_float(v___x_3008_);
v___x_3011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3011_, 0, v___x_3009_);
lean_ctor_set(v___x_3011_, 1, v___x_3010_);
v___x_3012_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3012_, 0, v_a_3002_);
lean_ctor_set(v___x_3012_, 1, v___x_3011_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5(v___x_2995_, v_hasTrace_2977_, v___x_2996_, v_options_2976_, v___x_2998_, v___y_3001_, v___f_2980_, v___x_3012_, v_a_2970_, v_a_2971_, v_a_2972_, v_a_2973_);
}
v___jp_3015_:
{
lean_object* v___x_3019_; 
v___x_3019_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3019_, 0, v_a_3018_);
v___y_3000_ = v___y_3016_;
v___y_3001_ = v___y_3017_;
v_a_3002_ = v___x_3019_;
goto v___jp_2999_;
}
v___jp_3020_:
{
lean_object* v___x_3024_; 
v___x_3024_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3024_, 0, v_a_3023_);
v___y_3000_ = v___y_3021_;
v___y_3001_ = v___y_3022_;
v_a_3002_ = v___x_3024_;
goto v___jp_2999_;
}
v___jp_3025_:
{
uint8_t v___x_3029_; 
v___x_3029_ = l_Lean_Exception_isInterrupt(v_a_3028_);
if (v___x_3029_ == 0)
{
uint8_t v___x_3030_; 
lean_inc_ref(v_a_3028_);
v___x_3030_ = l_Lean_Exception_isRuntime(v_a_3028_);
if (v___x_3030_ == 0)
{
lean_object* v___x_3031_; lean_object* v___x_3032_; uint8_t v___x_3033_; 
v___x_3031_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__22));
v___x_3032_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25);
v___x_3033_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2979_, v_options_2976_, v___x_3032_);
if (v___x_3033_ == 0)
{
v___y_3021_ = v___y_3026_;
v___y_3022_ = v___y_3027_;
v_a_3023_ = v_a_3028_;
goto v___jp_3020_;
}
else
{
lean_object* v___x_3034_; lean_object* v___y_3035_; uint8_t v___y_3036_; 
v___x_3034_ = l_Lean_Exception_toMessageData(v_a_3028_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2(v___x_3031_, v___x_3034_, v_a_2970_, v_a_2971_, v_a_2972_, v_a_2973_);
v___y_3035_ = _res.v0;
v___y_3036_ = _res.v1;
}
if (v___y_3036_ == 0)
{
lean_dec(v___y_3035_);
v___y_3021_ = v___y_3026_;
v___y_3022_ = v___y_3027_;
v_a_3023_ = v_a_3028_;
goto v___jp_3020_;
}
else
{
lean_dec_ref(v_a_3028_);
v___y_3021_ = v___y_3026_;
v___y_3022_ = v___y_3027_;
v_a_3023_ = v___y_3035_;
goto v___jp_3020_;
}
}
}
else
{
v___y_3021_ = v___y_3026_;
v___y_3022_ = v___y_3027_;
v_a_3023_ = v_a_3028_;
goto v___jp_3020_;
}
}
else
{
v___y_3021_ = v___y_3026_;
v___y_3022_ = v___y_3027_;
v_a_3023_ = v_a_3028_;
goto v___jp_3020_;
}
}
v___jp_3037_:
{
lean_object* v___x_3041_; double v___x_3042_; double v___x_3043_; lean_object* v___x_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; lean_object* v___x_3047_; 
v___x_3041_ = lean_io_get_num_heartbeats();
v___x_3042_ = lean_float_of_nat(v___y_3039_);
lean_dec(v___y_3039_);
v___x_3043_ = lean_float_of_nat(v___x_3041_);
lean_dec(v___x_3041_);
v___x_3044_ = lean_box_float(v___x_3042_);
v___x_3045_ = lean_box_float(v___x_3043_);
v___x_3046_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3046_, 0, v___x_3044_);
lean_ctor_set(v___x_3046_, 1, v___x_3045_);
v___x_3047_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3047_, 0, v_a_3040_);
lean_ctor_set(v___x_3047_, 1, v___x_3046_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5(v___x_2995_, v_hasTrace_2977_, v___x_2996_, v_options_2976_, v___x_2998_, v___y_3038_, v___f_2980_, v___x_3047_, v_a_2970_, v_a_2971_, v_a_2972_, v_a_2973_);
}
v___jp_3050_:
{
lean_object* v___x_3054_; 
v___x_3054_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3054_, 0, v_a_3053_);
v___y_3038_ = v___y_3051_;
v___y_3039_ = v___y_3052_;
v_a_3040_ = v___x_3054_;
goto v___jp_3037_;
}
v___jp_3055_:
{
lean_object* v___x_3059_; 
v___x_3059_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3059_, 0, v_a_3058_);
v___y_3038_ = v___y_3056_;
v___y_3039_ = v___y_3057_;
v_a_3040_ = v___x_3059_;
goto v___jp_3037_;
}
v___jp_3060_:
{
uint8_t v___x_3064_; 
v___x_3064_ = l_Lean_Exception_isInterrupt(v_a_3063_);
if (v___x_3064_ == 0)
{
uint8_t v___x_3065_; 
lean_inc_ref(v_a_3063_);
v___x_3065_ = l_Lean_Exception_isRuntime(v_a_3063_);
if (v___x_3065_ == 0)
{
lean_object* v___x_3066_; lean_object* v___x_3067_; uint8_t v___x_3068_; 
v___x_3066_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__22));
v___x_3067_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25);
v___x_3068_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2979_, v_options_2976_, v___x_3067_);
if (v___x_3068_ == 0)
{
v___y_3056_ = v___y_3061_;
v___y_3057_ = v___y_3062_;
v_a_3058_ = v_a_3063_;
goto v___jp_3055_;
}
else
{
lean_object* v___x_3069_; lean_object* v___y_3070_; uint8_t v___y_3071_; 
v___x_3069_ = l_Lean_Exception_toMessageData(v_a_3063_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2(v___x_3066_, v___x_3069_, v_a_2970_, v_a_2971_, v_a_2972_, v_a_2973_);
v___y_3070_ = _res.v0;
v___y_3071_ = _res.v1;
}
if (v___y_3071_ == 0)
{
lean_dec(v___y_3070_);
v___y_3056_ = v___y_3061_;
v___y_3057_ = v___y_3062_;
v_a_3058_ = v_a_3063_;
goto v___jp_3055_;
}
else
{
lean_dec_ref(v_a_3063_);
v___y_3056_ = v___y_3061_;
v___y_3057_ = v___y_3062_;
v_a_3058_ = v___y_3070_;
goto v___jp_3055_;
}
}
}
else
{
v___y_3056_ = v___y_3061_;
v___y_3057_ = v___y_3062_;
v_a_3058_ = v_a_3063_;
goto v___jp_3055_;
}
}
else
{
v___y_3056_ = v___y_3061_;
v___y_3057_ = v___y_3062_;
v_a_3058_ = v_a_3063_;
goto v___jp_3055_;
}
}
v___jp_3072_:
{
lean_object* v___y_3073_; uint8_t v___y_3074_; lean_object* v___x_3075_; uint8_t v___x_3076_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__3___redArg(v_a_2973_);
v___y_3073_ = _res.v0;
v___y_3074_ = _res.v1;
}
v___x_3075_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3076_ = l_Lean_Option_get___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__4(v_options_2976_, v___x_3075_);
if (v___x_3076_ == 0)
{
lean_object* v___x_3077_; lean_object* v___x_3078_; 
v___x_3077_ = lean_io_mono_nanos_now();
lean_inc(v_a_2973_);
lean_inc_ref(v_a_2972_);
lean_inc(v_a_2971_);
lean_inc_ref(v_a_2970_);
v___x_3078_ = lean_apply_5(v_k_2969_, v_a_2970_, v_a_2971_, v_a_2972_, v_a_2973_, lean_box(0));
if (lean_ptr_tag(v___x_3078_) == 0)
{
lean_object* v_a_3079_; lean_object* v___x_3080_; lean_object* v___x_3081_; uint8_t v___x_3082_; 
v_a_3079_ = lean_ctor_get(v___x_3078_, 0);
lean_inc(v_a_3079_);
lean_dec_ref_known(v___x_3078_, 1);
v___x_3080_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__31));
v___x_3081_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32);
v___x_3082_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2979_, v_options_2976_, v___x_3081_);
if (v___x_3082_ == 0)
{
v___y_3016_ = v___x_3077_;
v___y_3017_ = v___y_3073_;
v_a_3018_ = v_a_3079_;
goto v___jp_3015_;
}
else
{
lean_object* v___x_3083_; lean_object* v___y_3084_; uint8_t v___y_3085_; 
lean_inc(v_a_3079_);
v___x_3083_ = l_Lean_MessageData_ofExpr(v_a_3079_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2(v___x_3080_, v___x_3083_, v_a_2970_, v_a_2971_, v_a_2972_, v_a_2973_);
v___y_3084_ = _res.v0;
v___y_3085_ = _res.v1;
}
if (v___y_3085_ == 0)
{
lean_dec(v___y_3084_);
v___y_3016_ = v___x_3077_;
v___y_3017_ = v___y_3073_;
v_a_3018_ = v_a_3079_;
goto v___jp_3015_;
}
else
{
lean_dec(v_a_3079_);
v___y_3026_ = v___x_3077_;
v___y_3027_ = v___y_3073_;
v_a_3028_ = v___y_3084_;
goto v___jp_3025_;
}
}
}
else
{
lean_object* v_a_3086_; 
v_a_3086_ = lean_ctor_get(v___x_3078_, 0);
lean_inc(v_a_3086_);
lean_dec_ref_known(v___x_3078_, 1);
v___y_3026_ = v___x_3077_;
v___y_3027_ = v___y_3073_;
v_a_3028_ = v_a_3086_;
goto v___jp_3025_;
}
}
else
{
lean_object* v___x_3087_; lean_object* v___x_3088_; 
v___x_3087_ = lean_io_get_num_heartbeats();
lean_inc(v_a_2973_);
lean_inc_ref(v_a_2972_);
lean_inc(v_a_2971_);
lean_inc_ref(v_a_2970_);
v___x_3088_ = lean_apply_5(v_k_2969_, v_a_2970_, v_a_2971_, v_a_2972_, v_a_2973_, lean_box(0));
if (lean_ptr_tag(v___x_3088_) == 0)
{
lean_object* v_a_3089_; lean_object* v___x_3090_; lean_object* v___x_3091_; uint8_t v___x_3092_; 
v_a_3089_ = lean_ctor_get(v___x_3088_, 0);
lean_inc(v_a_3089_);
lean_dec_ref_known(v___x_3088_, 1);
v___x_3090_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__31));
v___x_3091_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32);
v___x_3092_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2979_, v_options_2976_, v___x_3091_);
if (v___x_3092_ == 0)
{
v___y_3051_ = v___y_3073_;
v___y_3052_ = v___x_3087_;
v_a_3053_ = v_a_3089_;
goto v___jp_3050_;
}
else
{
lean_object* v___x_3093_; lean_object* v___y_3094_; uint8_t v___y_3095_; 
lean_inc(v_a_3089_);
v___x_3093_ = l_Lean_MessageData_ofExpr(v_a_3089_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2(v___x_3090_, v___x_3093_, v_a_2970_, v_a_2971_, v_a_2972_, v_a_2973_);
v___y_3094_ = _res.v0;
v___y_3095_ = _res.v1;
}
if (v___y_3095_ == 0)
{
lean_dec(v___y_3094_);
v___y_3051_ = v___y_3073_;
v___y_3052_ = v___x_3087_;
v_a_3053_ = v_a_3089_;
goto v___jp_3050_;
}
else
{
lean_dec(v_a_3089_);
v___y_3061_ = v___y_3073_;
v___y_3062_ = v___x_3087_;
v_a_3063_ = v___y_3094_;
goto v___jp_3060_;
}
}
}
else
{
lean_object* v_a_3096_; 
v_a_3096_ = lean_ctor_get(v___x_3088_, 0);
lean_inc(v_a_3096_);
lean_dec_ref_known(v___x_3088_, 1);
v___y_3061_ = v___y_3073_;
v___y_3062_ = v___x_3087_;
v_a_3063_ = v_a_3096_;
goto v___jp_3060_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1___boxed(lean_object* v_f_3117_, lean_object* v_xs_3118_, lean_object* v_k_3119_, lean_object* v_a_3120_, lean_object* v_a_3121_, lean_object* v_a_3122_, lean_object* v_a_3123_, lean_object* v_a_3124_){
_start:
{
lean_object* v_res_3125_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1(v_f_3117_, v_xs_3118_, v_k_3119_, v_a_3120_, v_a_3121_, v_a_3122_, v_a_3123_);
v_res_3125_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3125_, 0, _res.v0);
}
lean_dec(v_a_3123_);
lean_dec_ref(v_a_3122_);
lean_dec(v_a_3121_);
lean_dec_ref(v_a_3120_);
return v_res_3125_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAppM(lean_object* v_constName_3126_, lean_object* v_xs_3127_, lean_object* v_a_3128_, lean_object* v_a_3129_, lean_object* v_a_3130_, lean_object* v_a_3131_){
_start:
{
lean_object* v___f_3133_; uint8_t v___x_3134_; lean_object* v___x_3135_; lean_object* v___x_3136_; 
lean_inc_ref(v_xs_3127_);
lean_inc(v_constName_3126_);
v___f_3133_ = lean_alloc_closure((void*)(l_Lean_Meta_mkAppM___lam__0___boxed), 7, 2);
lean_closure_set(v___f_3133_, 0, v_constName_3126_);
lean_closure_set(v___f_3133_, 1, v_xs_3127_);
v___x_3134_ = 0;
v___x_3135_ = lean_box(v___x_3134_);
v___x_3136_ = lean_alloc_closure((void*)(l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkAppM_spec__0___boxed), 8, 3);
lean_closure_set(v___x_3136_, 0, lean_box(0));
lean_closure_set(v___x_3136_, 1, v___f_3133_);
lean_closure_set(v___x_3136_, 2, v___x_3135_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1(v_constName_3126_, v_xs_3127_, v___x_3136_, v_a_3128_, v_a_3129_, v_a_3130_, v_a_3131_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAppM___boxed(lean_object* v_constName_3139_, lean_object* v_xs_3140_, lean_object* v_a_3141_, lean_object* v_a_3142_, lean_object* v_a_3143_, lean_object* v_a_3144_, lean_object* v_a_3145_){
_start:
{
lean_object* v_res_3146_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v_constName_3139_, v_xs_3140_, v_a_3141_, v_a_3142_, v_a_3143_, v_a_3144_);
v_res_3146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3146_, 0, _res.v0);
}
lean_dec(v_a_3144_);
lean_dec_ref(v_a_3143_);
lean_dec(v_a_3142_);
lean_dec_ref(v_a_3141_);
return v_res_3146_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__3(lean_object* v___y_3147_, lean_object* v___y_3148_, lean_object* v___y_3149_, lean_object* v___y_3150_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__3___redArg(v___y_3150_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__3___boxed(lean_object* v___y_3154_, lean_object* v___y_3155_, lean_object* v___y_3156_, lean_object* v___y_3157_, lean_object* v___y_3158_){
_start:
{
lean_object* v_res_3159_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__3(v___y_3154_, v___y_3155_, v___y_3156_, v___y_3157_);
v_res_3159_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3159_, 0, _res.v0);
}
lean_dec(v___y_3157_);
lean_dec_ref(v___y_3156_);
lean_dec(v___y_3155_);
lean_dec_ref(v___y_3154_);
return v_res_3159_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__7(lean_object* v_00_u03b1_3160_, lean_object* v_x_3161_, lean_object* v___y_3162_, lean_object* v___y_3163_, lean_object* v___y_3164_, lean_object* v___y_3165_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__7___redArg(v_x_3161_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__7___boxed(lean_object* v_00_u03b1_3169_, lean_object* v_x_3170_, lean_object* v___y_3171_, lean_object* v___y_3172_, lean_object* v___y_3173_, lean_object* v___y_3174_, lean_object* v___y_3175_){
_start:
{
lean_object* v_res_3176_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5_spec__7(v_00_u03b1_3169_, v_x_3170_, v___y_3171_, v___y_3172_, v___y_3173_, v___y_3174_);
v_res_3176_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3176_, 0, _res.v0);
}
lean_dec(v___y_3174_);
lean_dec_ref(v___y_3173_);
lean_dec(v___y_3172_);
lean_dec_ref(v___y_3171_);
lean_dec_ref(v_x_3170_);
return v_res_3176_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_x27_spec__0___lam__0(lean_object* v_f_3177_, lean_object* v_xs_3178_, lean_object* v_x_3179_, lean_object* v___y_3180_, lean_object* v___y_3181_, lean_object* v___y_3182_, lean_object* v___y_3183_){
_start:
{
lean_object* v___x_3185_; lean_object* v___x_3186_; lean_object* v___x_3187_; lean_object* v___x_3188_; lean_object* v___x_3189_; lean_object* v___x_3190_; lean_object* v___x_3191_; lean_object* v___x_3192_; lean_object* v___x_3193_; lean_object* v___x_3194_; uint8_t v_tag_3195_; 
v___x_3185_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__1, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__1_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__1);
v___x_3186_ = l_Lean_MessageData_ofExpr(v_f_3177_);
v___x_3187_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3187_, 0, v___x_3185_);
lean_ctor_set(v___x_3187_, 1, v___x_3186_);
v___x_3188_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__3, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__3_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__3);
v___x_3189_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3189_, 0, v___x_3187_);
lean_ctor_set(v___x_3189_, 1, v___x_3188_);
v___x_3190_ = lean_array_to_list(v_xs_3178_);
v___x_3191_ = lean_box(0);
v___x_3192_ = l_List_mapTR_loop___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__1(v___x_3190_, v___x_3191_);
v___x_3193_ = l_Lean_MessageData_ofList(v___x_3192_);
v___x_3194_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3194_, 0, v___x_3189_);
lean_ctor_set(v___x_3194_, 1, v___x_3193_);
v_tag_3195_ = 0;
struct lean_results_1 _res = {v___x_3194_, v_tag_3195_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_x27_spec__0___lam__0___boxed(lean_object* v_f_3196_, lean_object* v_xs_3197_, lean_object* v_x_3198_, lean_object* v___y_3199_, lean_object* v___y_3200_, lean_object* v___y_3201_, lean_object* v___y_3202_, lean_object* v___y_3203_){
_start:
{
lean_object* v_res_3204_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_x27_spec__0___lam__0(v_f_3196_, v_xs_3197_, v_x_3198_, v___y_3199_, v___y_3200_, v___y_3201_, v___y_3202_);
v_res_3204_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3204_, 0, _res.v0);
}
lean_dec(v___y_3202_);
lean_dec_ref(v___y_3201_);
lean_dec(v___y_3200_);
lean_dec_ref(v___y_3199_);
lean_dec_ref(v_x_3198_);
return v_res_3204_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_x27_spec__0(lean_object* v_f_3205_, lean_object* v_xs_3206_, lean_object* v_k_3207_, lean_object* v_a_3208_, lean_object* v_a_3209_, lean_object* v_a_3210_, lean_object* v_a_3211_){
_start:
{
lean_object* v_toCold_3213_; lean_object* v_options_3214_; uint8_t v_hasTrace_3215_; 
v_toCold_3213_ = lean_ctor_get(v_a_3210_, 0);
v_options_3214_ = lean_ctor_get(v_toCold_3213_, 2);
v_hasTrace_3215_ = lean_ctor_get_uint8(v_options_3214_, sizeof(void*)*1);
if (v_hasTrace_3215_ == 0)
{
lean_object* v___x_3216_; 
lean_dec_ref(v_xs_3206_);
lean_dec_ref(v_f_3205_);
lean_inc(v_a_3211_);
lean_inc_ref(v_a_3210_);
lean_inc(v_a_3209_);
lean_inc_ref(v_a_3208_);
v___x_3216_ = lean_apply_5(v_k_3207_, v_a_3208_, v_a_3209_, v_a_3210_, v_a_3211_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3216_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3216_);
lean_dec_ref(v___x_3216_);
return _res;
}
else
{
lean_object* v_inheritedTraceOptions_3217_; lean_object* v___f_3218_; lean_object* v___y_3220_; lean_object* v_a_3221_; lean_object* v___x_3233_; lean_object* v___x_3234_; lean_object* v___x_3235_; uint8_t v___x_3236_; lean_object* v___y_3238_; lean_object* v___y_3239_; lean_object* v_a_3240_; lean_object* v___y_3254_; lean_object* v___y_3255_; lean_object* v_a_3256_; lean_object* v___y_3259_; lean_object* v___y_3260_; lean_object* v_a_3261_; lean_object* v___y_3264_; lean_object* v___y_3265_; lean_object* v_a_3266_; lean_object* v___y_3276_; lean_object* v___y_3277_; lean_object* v_a_3278_; lean_object* v___y_3289_; lean_object* v___y_3290_; lean_object* v_a_3291_; lean_object* v___y_3294_; lean_object* v___y_3295_; lean_object* v_a_3296_; lean_object* v___y_3299_; lean_object* v___y_3300_; lean_object* v_a_3301_; 
v_inheritedTraceOptions_3217_ = lean_ctor_get(v_toCold_3213_, 11);
v___f_3218_ = lean_alloc_closure((void*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_x27_spec__0___lam__0___boxed), 8, 2);
lean_closure_set(v___f_3218_, 0, v_f_3205_);
lean_closure_set(v___f_3218_, 1, v_xs_3206_);
v___x_3233_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__27));
v___x_3234_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__28));
v___x_3235_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__29, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__29_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__29);
v___x_3236_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3217_, v_options_3214_, v___x_3235_);
if (v___x_3236_ == 0)
{
lean_object* v___x_3335_; uint8_t v___x_3336_; 
v___x_3335_ = l_Lean_trace_profiler;
v___x_3336_ = l_Lean_Option_get___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__4(v_options_3214_, v___x_3335_);
if (v___x_3336_ == 0)
{
lean_object* v___x_3337_; 
lean_dec_ref(v___f_3218_);
lean_inc(v_a_3211_);
lean_inc_ref(v_a_3210_);
lean_inc(v_a_3209_);
lean_inc_ref(v_a_3208_);
v___x_3337_ = lean_apply_5(v_k_3207_, v_a_3208_, v_a_3209_, v_a_3210_, v_a_3211_, lean_box(0));
if (lean_ptr_tag(v___x_3337_) == 0)
{
lean_object* v_a_3338_; lean_object* v___x_3339_; lean_object* v___x_3340_; uint8_t v___x_3341_; 
v_a_3338_ = lean_ctor_get(v___x_3337_, 0);
lean_inc(v_a_3338_);
v___x_3339_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__31));
v___x_3340_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32);
v___x_3341_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3217_, v_options_3214_, v___x_3340_);
if (v___x_3341_ == 0)
{
lean_dec(v_a_3338_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3337_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3337_);
lean_dec_ref(v___x_3337_);
return _res;
}
else
{
lean_object* v___x_3343_; uint8_t v_isShared_3344_; uint8_t v_isSharedCheck_3352_; 
v_isSharedCheck_3352_ = !lean_is_exclusive(v___x_3337_);
if (v_isSharedCheck_3352_ == 0)
{
lean_object* v_unused_3353_; 
v_unused_3353_ = lean_ctor_get(v___x_3337_, 0);
lean_dec(v_unused_3353_);
v___x_3343_ = v___x_3337_;
v_isShared_3344_ = v_isSharedCheck_3352_;
goto v_resetjp_3342_;
}
else
{
lean_dec(v___x_3337_);
v___x_3343_ = lean_box(0);
v_isShared_3344_ = v_isSharedCheck_3352_;
goto v_resetjp_3342_;
}
v_resetjp_3342_:
{
lean_object* v___x_3345_; lean_object* v___y_3346_; uint8_t v___y_3347_; 
lean_inc(v_a_3338_);
v___x_3345_ = l_Lean_MessageData_ofExpr(v_a_3338_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2(v___x_3339_, v___x_3345_, v_a_3208_, v_a_3209_, v_a_3210_, v_a_3211_);
v___y_3346_ = _res.v0;
v___y_3347_ = _res.v1;
}
if (v___y_3347_ == 0)
{
uint8_t v_tag_3348_; 
lean_dec(v___y_3346_);
lean_del_object(v___x_3343_);
v_tag_3348_ = 0;
struct lean_results_1 _res = {v_a_3338_, v_tag_3348_};
return _res;
}
else
{
lean_object* v___x_3350_; 
lean_dec(v_a_3338_);
lean_inc(v___y_3346_);
if (v_isShared_3344_ == 0)
{
lean_ctor_set_tag(v___x_3343_, 1);
lean_ctor_set(v___x_3343_, 0, v___y_3346_);
v___x_3350_ = v___x_3343_;
goto v_reusejp_3349_;
}
else
{
lean_object* v_reuseFailAlloc_3351_; 
v_reuseFailAlloc_3351_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3351_, 0, v___y_3346_);
v___x_3350_ = v_reuseFailAlloc_3351_;
goto v_reusejp_3349_;
}
v_reusejp_3349_:
{
v___y_3220_ = v___x_3350_;
v_a_3221_ = v___y_3346_;
goto v___jp_3219_;
}
}
}
}
}
else
{
lean_object* v_a_3354_; 
v_a_3354_ = lean_ctor_get(v___x_3337_, 0);
lean_inc(v_a_3354_);
v___y_3220_ = v___x_3337_;
v_a_3221_ = v_a_3354_;
goto v___jp_3219_;
}
}
else
{
goto v___jp_3310_;
}
}
else
{
goto v___jp_3310_;
}
v___jp_3219_:
{
uint8_t v___x_3222_; 
v___x_3222_ = l_Lean_Exception_isInterrupt(v_a_3221_);
if (v___x_3222_ == 0)
{
uint8_t v___x_3223_; 
lean_inc_ref(v_a_3221_);
v___x_3223_ = l_Lean_Exception_isRuntime(v_a_3221_);
if (v___x_3223_ == 0)
{
lean_object* v___x_3224_; lean_object* v___x_3225_; uint8_t v___x_3226_; 
lean_dec_ref(v___y_3220_);
v___x_3224_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__22));
v___x_3225_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25);
v___x_3226_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3217_, v_options_3214_, v___x_3225_);
if (v___x_3226_ == 0)
{
uint8_t v_tag_3227_; 
v_tag_3227_ = 1;
struct lean_results_1 _res = {v_a_3221_, v_tag_3227_};
return _res;
}
else
{
lean_object* v___x_3228_; lean_object* v___y_3229_; uint8_t v___y_3230_; 
v___x_3228_ = l_Lean_Exception_toMessageData(v_a_3221_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2(v___x_3224_, v___x_3228_, v_a_3208_, v_a_3209_, v_a_3210_, v_a_3211_);
v___y_3229_ = _res.v0;
v___y_3230_ = _res.v1;
}
if (v___y_3230_ == 0)
{
uint8_t v_tag_3231_; 
lean_dec(v___y_3229_);
v_tag_3231_ = 1;
struct lean_results_1 _res = {v_a_3221_, v_tag_3231_};
return _res;
}
else
{
uint8_t v_tag_3232_; 
lean_dec_ref(v_a_3221_);
v_tag_3232_ = 1;
struct lean_results_1 _res = {v___y_3229_, v_tag_3232_};
return _res;
}
}
}
else
{
lean_dec_ref(v_a_3221_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3220_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3220_);
lean_dec_ref(v___y_3220_);
return _res;
}
}
else
{
lean_dec_ref(v_a_3221_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3220_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3220_);
lean_dec_ref(v___y_3220_);
return _res;
}
}
v___jp_3237_:
{
lean_object* v___x_3241_; double v___x_3242_; double v___x_3243_; double v___x_3244_; double v___x_3245_; double v___x_3246_; lean_object* v___x_3247_; lean_object* v___x_3248_; lean_object* v___x_3249_; lean_object* v___x_3250_; 
v___x_3241_ = lean_io_mono_nanos_now();
v___x_3242_ = lean_float_of_nat(v___y_3239_);
lean_dec(v___y_3239_);
v___x_3243_ = lean_float_of_bits(4741671816366391296ULL);
v___x_3244_ = lean_float_div(v___x_3242_, v___x_3243_);
v___x_3245_ = lean_float_of_nat(v___x_3241_);
lean_dec(v___x_3241_);
v___x_3246_ = lean_float_div(v___x_3245_, v___x_3243_);
v___x_3247_ = lean_box_float(v___x_3244_);
v___x_3248_ = lean_box_float(v___x_3246_);
v___x_3249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3249_, 0, v___x_3247_);
lean_ctor_set(v___x_3249_, 1, v___x_3248_);
v___x_3250_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3250_, 0, v_a_3240_);
lean_ctor_set(v___x_3250_, 1, v___x_3249_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5(v___x_3233_, v_hasTrace_3215_, v___x_3234_, v_options_3214_, v___x_3236_, v___y_3238_, v___f_3218_, v___x_3250_, v_a_3208_, v_a_3209_, v_a_3210_, v_a_3211_);
}
v___jp_3253_:
{
lean_object* v___x_3257_; 
v___x_3257_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3257_, 0, v_a_3256_);
v___y_3238_ = v___y_3254_;
v___y_3239_ = v___y_3255_;
v_a_3240_ = v___x_3257_;
goto v___jp_3237_;
}
v___jp_3258_:
{
lean_object* v___x_3262_; 
v___x_3262_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3262_, 0, v_a_3261_);
v___y_3238_ = v___y_3259_;
v___y_3239_ = v___y_3260_;
v_a_3240_ = v___x_3262_;
goto v___jp_3237_;
}
v___jp_3263_:
{
uint8_t v___x_3267_; 
v___x_3267_ = l_Lean_Exception_isInterrupt(v_a_3266_);
if (v___x_3267_ == 0)
{
uint8_t v___x_3268_; 
lean_inc_ref(v_a_3266_);
v___x_3268_ = l_Lean_Exception_isRuntime(v_a_3266_);
if (v___x_3268_ == 0)
{
lean_object* v___x_3269_; lean_object* v___x_3270_; uint8_t v___x_3271_; 
v___x_3269_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__22));
v___x_3270_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25);
v___x_3271_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3217_, v_options_3214_, v___x_3270_);
if (v___x_3271_ == 0)
{
v___y_3259_ = v___y_3264_;
v___y_3260_ = v___y_3265_;
v_a_3261_ = v_a_3266_;
goto v___jp_3258_;
}
else
{
lean_object* v___x_3272_; lean_object* v___y_3273_; uint8_t v___y_3274_; 
v___x_3272_ = l_Lean_Exception_toMessageData(v_a_3266_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2(v___x_3269_, v___x_3272_, v_a_3208_, v_a_3209_, v_a_3210_, v_a_3211_);
v___y_3273_ = _res.v0;
v___y_3274_ = _res.v1;
}
if (v___y_3274_ == 0)
{
lean_dec(v___y_3273_);
v___y_3259_ = v___y_3264_;
v___y_3260_ = v___y_3265_;
v_a_3261_ = v_a_3266_;
goto v___jp_3258_;
}
else
{
lean_dec_ref(v_a_3266_);
v___y_3259_ = v___y_3264_;
v___y_3260_ = v___y_3265_;
v_a_3261_ = v___y_3273_;
goto v___jp_3258_;
}
}
}
else
{
v___y_3259_ = v___y_3264_;
v___y_3260_ = v___y_3265_;
v_a_3261_ = v_a_3266_;
goto v___jp_3258_;
}
}
else
{
v___y_3259_ = v___y_3264_;
v___y_3260_ = v___y_3265_;
v_a_3261_ = v_a_3266_;
goto v___jp_3258_;
}
}
v___jp_3275_:
{
lean_object* v___x_3279_; double v___x_3280_; double v___x_3281_; lean_object* v___x_3282_; lean_object* v___x_3283_; lean_object* v___x_3284_; lean_object* v___x_3285_; 
v___x_3279_ = lean_io_get_num_heartbeats();
v___x_3280_ = lean_float_of_nat(v___y_3277_);
lean_dec(v___y_3277_);
v___x_3281_ = lean_float_of_nat(v___x_3279_);
lean_dec(v___x_3279_);
v___x_3282_ = lean_box_float(v___x_3280_);
v___x_3283_ = lean_box_float(v___x_3281_);
v___x_3284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3284_, 0, v___x_3282_);
lean_ctor_set(v___x_3284_, 1, v___x_3283_);
v___x_3285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3285_, 0, v_a_3278_);
lean_ctor_set(v___x_3285_, 1, v___x_3284_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5(v___x_3233_, v_hasTrace_3215_, v___x_3234_, v_options_3214_, v___x_3236_, v___y_3276_, v___f_3218_, v___x_3285_, v_a_3208_, v_a_3209_, v_a_3210_, v_a_3211_);
}
v___jp_3288_:
{
lean_object* v___x_3292_; 
v___x_3292_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3292_, 0, v_a_3291_);
v___y_3276_ = v___y_3289_;
v___y_3277_ = v___y_3290_;
v_a_3278_ = v___x_3292_;
goto v___jp_3275_;
}
v___jp_3293_:
{
lean_object* v___x_3297_; 
v___x_3297_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3297_, 0, v_a_3296_);
v___y_3276_ = v___y_3294_;
v___y_3277_ = v___y_3295_;
v_a_3278_ = v___x_3297_;
goto v___jp_3275_;
}
v___jp_3298_:
{
uint8_t v___x_3302_; 
v___x_3302_ = l_Lean_Exception_isInterrupt(v_a_3301_);
if (v___x_3302_ == 0)
{
uint8_t v___x_3303_; 
lean_inc_ref(v_a_3301_);
v___x_3303_ = l_Lean_Exception_isRuntime(v_a_3301_);
if (v___x_3303_ == 0)
{
lean_object* v___x_3304_; lean_object* v___x_3305_; uint8_t v___x_3306_; 
v___x_3304_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__22));
v___x_3305_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25);
v___x_3306_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3217_, v_options_3214_, v___x_3305_);
if (v___x_3306_ == 0)
{
v___y_3294_ = v___y_3299_;
v___y_3295_ = v___y_3300_;
v_a_3296_ = v_a_3301_;
goto v___jp_3293_;
}
else
{
lean_object* v___x_3307_; lean_object* v___y_3308_; uint8_t v___y_3309_; 
v___x_3307_ = l_Lean_Exception_toMessageData(v_a_3301_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2(v___x_3304_, v___x_3307_, v_a_3208_, v_a_3209_, v_a_3210_, v_a_3211_);
v___y_3308_ = _res.v0;
v___y_3309_ = _res.v1;
}
if (v___y_3309_ == 0)
{
lean_dec(v___y_3308_);
v___y_3294_ = v___y_3299_;
v___y_3295_ = v___y_3300_;
v_a_3296_ = v_a_3301_;
goto v___jp_3293_;
}
else
{
lean_dec_ref(v_a_3301_);
v___y_3294_ = v___y_3299_;
v___y_3295_ = v___y_3300_;
v_a_3296_ = v___y_3308_;
goto v___jp_3293_;
}
}
}
else
{
v___y_3294_ = v___y_3299_;
v___y_3295_ = v___y_3300_;
v_a_3296_ = v_a_3301_;
goto v___jp_3293_;
}
}
else
{
v___y_3294_ = v___y_3299_;
v___y_3295_ = v___y_3300_;
v_a_3296_ = v_a_3301_;
goto v___jp_3293_;
}
}
v___jp_3310_:
{
lean_object* v___y_3311_; uint8_t v___y_3312_; lean_object* v___x_3313_; uint8_t v___x_3314_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__3___redArg(v_a_3211_);
v___y_3311_ = _res.v0;
v___y_3312_ = _res.v1;
}
v___x_3313_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3314_ = l_Lean_Option_get___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__4(v_options_3214_, v___x_3313_);
if (v___x_3314_ == 0)
{
lean_object* v___x_3315_; lean_object* v___x_3316_; 
v___x_3315_ = lean_io_mono_nanos_now();
lean_inc(v_a_3211_);
lean_inc_ref(v_a_3210_);
lean_inc(v_a_3209_);
lean_inc_ref(v_a_3208_);
v___x_3316_ = lean_apply_5(v_k_3207_, v_a_3208_, v_a_3209_, v_a_3210_, v_a_3211_, lean_box(0));
if (lean_ptr_tag(v___x_3316_) == 0)
{
lean_object* v_a_3317_; lean_object* v___x_3318_; lean_object* v___x_3319_; uint8_t v___x_3320_; 
v_a_3317_ = lean_ctor_get(v___x_3316_, 0);
lean_inc(v_a_3317_);
lean_dec_ref_known(v___x_3316_, 1);
v___x_3318_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__31));
v___x_3319_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32);
v___x_3320_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3217_, v_options_3214_, v___x_3319_);
if (v___x_3320_ == 0)
{
v___y_3254_ = v___y_3311_;
v___y_3255_ = v___x_3315_;
v_a_3256_ = v_a_3317_;
goto v___jp_3253_;
}
else
{
lean_object* v___x_3321_; lean_object* v___y_3322_; uint8_t v___y_3323_; 
lean_inc(v_a_3317_);
v___x_3321_ = l_Lean_MessageData_ofExpr(v_a_3317_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2(v___x_3318_, v___x_3321_, v_a_3208_, v_a_3209_, v_a_3210_, v_a_3211_);
v___y_3322_ = _res.v0;
v___y_3323_ = _res.v1;
}
if (v___y_3323_ == 0)
{
lean_dec(v___y_3322_);
v___y_3254_ = v___y_3311_;
v___y_3255_ = v___x_3315_;
v_a_3256_ = v_a_3317_;
goto v___jp_3253_;
}
else
{
lean_dec(v_a_3317_);
v___y_3264_ = v___y_3311_;
v___y_3265_ = v___x_3315_;
v_a_3266_ = v___y_3322_;
goto v___jp_3263_;
}
}
}
else
{
lean_object* v_a_3324_; 
v_a_3324_ = lean_ctor_get(v___x_3316_, 0);
lean_inc(v_a_3324_);
lean_dec_ref_known(v___x_3316_, 1);
v___y_3264_ = v___y_3311_;
v___y_3265_ = v___x_3315_;
v_a_3266_ = v_a_3324_;
goto v___jp_3263_;
}
}
else
{
lean_object* v___x_3325_; lean_object* v___x_3326_; 
v___x_3325_ = lean_io_get_num_heartbeats();
lean_inc(v_a_3211_);
lean_inc_ref(v_a_3210_);
lean_inc(v_a_3209_);
lean_inc_ref(v_a_3208_);
v___x_3326_ = lean_apply_5(v_k_3207_, v_a_3208_, v_a_3209_, v_a_3210_, v_a_3211_, lean_box(0));
if (lean_ptr_tag(v___x_3326_) == 0)
{
lean_object* v_a_3327_; lean_object* v___x_3328_; lean_object* v___x_3329_; uint8_t v___x_3330_; 
v_a_3327_ = lean_ctor_get(v___x_3326_, 0);
lean_inc(v_a_3327_);
lean_dec_ref_known(v___x_3326_, 1);
v___x_3328_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__31));
v___x_3329_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32);
v___x_3330_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3217_, v_options_3214_, v___x_3329_);
if (v___x_3330_ == 0)
{
v___y_3289_ = v___y_3311_;
v___y_3290_ = v___x_3325_;
v_a_3291_ = v_a_3327_;
goto v___jp_3288_;
}
else
{
lean_object* v___x_3331_; lean_object* v___y_3332_; uint8_t v___y_3333_; 
lean_inc(v_a_3327_);
v___x_3331_ = l_Lean_MessageData_ofExpr(v_a_3327_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2(v___x_3328_, v___x_3331_, v_a_3208_, v_a_3209_, v_a_3210_, v_a_3211_);
v___y_3332_ = _res.v0;
v___y_3333_ = _res.v1;
}
if (v___y_3333_ == 0)
{
lean_dec(v___y_3332_);
v___y_3289_ = v___y_3311_;
v___y_3290_ = v___x_3325_;
v_a_3291_ = v_a_3327_;
goto v___jp_3288_;
}
else
{
lean_dec(v_a_3327_);
v___y_3299_ = v___y_3311_;
v___y_3300_ = v___x_3325_;
v_a_3301_ = v___y_3332_;
goto v___jp_3298_;
}
}
}
else
{
lean_object* v_a_3334_; 
v_a_3334_ = lean_ctor_get(v___x_3326_, 0);
lean_inc(v_a_3334_);
lean_dec_ref_known(v___x_3326_, 1);
v___y_3299_ = v___y_3311_;
v___y_3300_ = v___x_3325_;
v_a_3301_ = v_a_3334_;
goto v___jp_3298_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_x27_spec__0___boxed(lean_object* v_f_3355_, lean_object* v_xs_3356_, lean_object* v_k_3357_, lean_object* v_a_3358_, lean_object* v_a_3359_, lean_object* v_a_3360_, lean_object* v_a_3361_, lean_object* v_a_3362_){
_start:
{
lean_object* v_res_3363_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_x27_spec__0(v_f_3355_, v_xs_3356_, v_k_3357_, v_a_3358_, v_a_3359_, v_a_3360_, v_a_3361_);
v_res_3363_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3363_, 0, _res.v0);
}
lean_dec(v_a_3361_);
lean_dec_ref(v_a_3360_);
lean_dec(v_a_3359_);
lean_dec_ref(v_a_3358_);
return v_res_3363_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAppM_x27(lean_object* v_f_3364_, lean_object* v_xs_3365_, lean_object* v_a_3366_, lean_object* v_a_3367_, lean_object* v_a_3368_, lean_object* v_a_3369_){
_start:
{
lean_object* v___x_3371_; 
lean_inc_ref(v_f_3364_);
v___x_3371_ = lean_infer_type(v_f_3364_, v_a_3366_, v_a_3367_, v_a_3368_, v_a_3369_);
if (lean_ptr_tag(v___x_3371_) == 0)
{
lean_object* v_a_3372_; lean_object* v___x_3373_; uint8_t v___x_3374_; lean_object* v___x_3375_; lean_object* v___x_3376_; 
v_a_3372_ = lean_ctor_get(v___x_3371_, 0);
lean_inc(v_a_3372_);
lean_dec_ref_known(v___x_3371_, 1);
lean_inc_ref(v_xs_3365_);
lean_inc_ref(v_f_3364_);
v___x_3373_ = lean_alloc_closure((void*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs___boxed), 8, 3);
lean_closure_set(v___x_3373_, 0, v_f_3364_);
lean_closure_set(v___x_3373_, 1, v_a_3372_);
lean_closure_set(v___x_3373_, 2, v_xs_3365_);
v___x_3374_ = 0;
v___x_3375_ = lean_box(v___x_3374_);
v___x_3376_ = lean_alloc_closure((void*)(l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkAppM_spec__0___boxed), 8, 3);
lean_closure_set(v___x_3376_, 0, lean_box(0));
lean_closure_set(v___x_3376_, 1, v___x_3373_);
lean_closure_set(v___x_3376_, 2, v___x_3375_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_x27_spec__0(v_f_3364_, v_xs_3365_, v___x_3376_, v_a_3366_, v_a_3367_, v_a_3368_, v_a_3369_);
}
else
{
lean_dec_ref(v_xs_3365_);
lean_dec_ref(v_f_3364_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3371_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3371_);
lean_dec_ref(v___x_3371_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAppM_x27___boxed(lean_object* v_f_3379_, lean_object* v_xs_3380_, lean_object* v_a_3381_, lean_object* v_a_3382_, lean_object* v_a_3383_, lean_object* v_a_3384_, lean_object* v_a_3385_){
_start:
{
lean_object* v_res_3386_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM_x27(v_f_3379_, v_xs_3380_, v_a_3381_, v_a_3382_, v_a_3383_, v_a_3384_);
v_res_3386_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3386_, 0, _res.v0);
}
lean_dec(v_a_3384_);
lean_dec_ref(v_a_3383_);
lean_dec(v_a_3382_);
lean_dec_ref(v_a_3381_);
return v_res_3386_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux_spec__0(lean_object* v_as_3387_, size_t v_i_3388_, size_t v_stop_3389_, lean_object* v_b_3390_){
_start:
{
lean_object* v___y_3392_; uint8_t v___x_3396_; 
v___x_3396_ = lean_usize_dec_eq(v_i_3388_, v_stop_3389_);
if (v___x_3396_ == 0)
{
lean_object* v___x_3397_; 
v___x_3397_ = lean_array_uget_borrowed(v_as_3387_, v_i_3388_);
if (!lean_is_scalar(v___x_3397_))
{
lean_object* v_val_3398_; lean_object* v___x_3399_; 
v_val_3398_ = lean_ctor_get(v___x_3397_, 0);
lean_inc(v_val_3398_);
v___x_3399_ = lean_array_push(v_b_3390_, v_val_3398_);
v___y_3392_ = v___x_3399_;
goto v___jp_3391_;
}
else
{
v___y_3392_ = v_b_3390_;
goto v___jp_3391_;
}
}
else
{
return v_b_3390_;
}
v___jp_3391_:
{
size_t v___x_3393_; size_t v___x_3394_; 
v___x_3393_ = ((size_t)1ULL);
v___x_3394_ = lean_usize_add(v_i_3388_, v___x_3393_);
v_i_3388_ = v___x_3394_;
v_b_3390_ = v___y_3392_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux_spec__0___boxed(lean_object* v_as_3400_, lean_object* v_i_3401_, lean_object* v_stop_3402_, lean_object* v_b_3403_){
_start:
{
size_t v_i_boxed_3404_; size_t v_stop_boxed_3405_; lean_object* v_res_3406_; 
v_i_boxed_3404_ = lean_unbox_usize(v_i_3401_);
lean_dec(v_i_3401_);
v_stop_boxed_3405_ = lean_unbox_usize(v_stop_3402_);
lean_dec(v_stop_3402_);
v_res_3406_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux_spec__0(v_as_3400_, v_i_boxed_3404_, v_stop_boxed_3405_, v_b_3403_);
lean_dec_ref(v_as_3400_);
return v_res_3406_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux(lean_object* v_f_3422_, lean_object* v_xs_3423_, lean_object* v_x_3424_, lean_object* v_x_3425_, lean_object* v_x_3426_, lean_object* v_x_3427_, lean_object* v_x_3428_, lean_object* v_a_3429_, lean_object* v_a_3430_, lean_object* v_a_3431_, lean_object* v_a_3432_){
_start:
{
if (lean_ptr_tag(v_x_3428_) == 7)
{
lean_object* v_binderName_3434_; lean_object* v_binderType_3435_; lean_object* v_body_3436_; uint8_t v_binderInfo_3437_; lean_object* v___x_3438_; uint8_t v___x_3439_; 
v_binderName_3434_ = lean_ctor_get(v_x_3428_, 0);
lean_inc(v_binderName_3434_);
v_binderType_3435_ = lean_ctor_get(v_x_3428_, 1);
lean_inc_ref(v_binderType_3435_);
v_body_3436_ = lean_ctor_get(v_x_3428_, 2);
lean_inc_ref(v_body_3436_);
v_binderInfo_3437_ = lean_ctor_get_uint8(v_x_3428_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_x_3428_, 3);
v___x_3438_ = lean_array_get_size(v_xs_3423_);
v___x_3439_ = lean_nat_dec_lt(v_x_3424_, v___x_3438_);
if (v___x_3439_ == 0)
{
lean_object* v___x_3440_; lean_object* v___y_3441_; uint8_t v___y_3442_; 
lean_dec_ref(v_body_3436_);
lean_dec_ref(v_binderType_3435_);
lean_dec(v_binderName_3434_);
lean_dec(v_x_3426_);
lean_dec(v_x_3424_);
v___x_3440_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__1));
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal(v___x_3440_, v_f_3422_, v_x_3425_, v_x_3427_, v_a_3429_, v_a_3430_, v_a_3431_, v_a_3432_);
v___y_3441_ = _res.v0;
v___y_3442_ = _res.v1;
}
lean_dec_ref(v_x_3427_);
lean_dec_ref(v_x_3425_);
struct lean_results_1 _res = {v___y_3441_, v___y_3442_};
return _res;
}
else
{
lean_object* v___x_3443_; lean_object* v_d_3444_; lean_object* v___x_3445_; 
v___x_3443_ = lean_array_get_size(v_x_3425_);
v_d_3444_ = lean_expr_instantiate_rev_range(v_binderType_3435_, v_x_3426_, v___x_3443_, v_x_3425_);
lean_dec_ref(v_binderType_3435_);
v___x_3445_ = lean_array_fget_borrowed(v_xs_3423_, v_x_3424_);
if (!lean_is_scalar(v___x_3445_))
{
lean_object* v_val_3466_; lean_object* v___x_3467_; 
lean_dec(v_binderName_3434_);
v_val_3466_ = lean_ctor_get(v___x_3445_, 0);
lean_inc(v_val_3466_);
v___x_3467_ = lean_infer_type(v_val_3466_, v_a_3429_, v_a_3430_, v_a_3431_, v_a_3432_);
if (lean_ptr_tag(v___x_3467_) == 0)
{
lean_object* v_a_3468_; lean_object* v___y_3469_; uint8_t v___y_3470_; 
v_a_3468_ = lean_ctor_get(v___x_3467_, 0);
lean_inc(v_a_3468_);
lean_dec_ref_known(v___x_3467_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_d_3444_, v_a_3468_, v_a_3429_, v_a_3430_, v_a_3431_, v_a_3432_);
v___y_3469_ = _res.v0;
v___y_3470_ = _res.v1;
}
if (v___y_3470_ == 0)
{
uint8_t v___x_3471_; 
v___x_3471_ = lean_unbox(v___y_3469_);
lean_dec(v___y_3469_);
if (v___x_3471_ == 0)
{
lean_object* v___x_3472_; 
lean_dec_ref(v_body_3436_);
lean_dec_ref(v_x_3427_);
lean_dec(v_x_3426_);
lean_dec(v_x_3424_);
v___x_3472_ = l_Lean_mkAppN(v_f_3422_, v_x_3425_);
lean_dec_ref(v_x_3425_);
lean_inc(v_val_3466_);
return l_Lean_Meta_throwAppTypeMismatch___redArg(v___x_3472_, v_val_3466_, v_a_3429_, v_a_3430_, v_a_3431_, v_a_3432_);
}
else
{
lean_object* v___x_3475_; lean_object* v___x_3476_; lean_object* v___x_3477_; 
v___x_3475_ = lean_unsigned_to_nat(1u);
v___x_3476_ = lean_nat_add(v_x_3424_, v___x_3475_);
lean_dec(v_x_3424_);
lean_inc(v_val_3466_);
v___x_3477_ = lean_array_push(v_x_3425_, v_val_3466_);
v_x_3424_ = v___x_3476_;
v_x_3425_ = v___x_3477_;
v_x_3428_ = v_body_3436_;
goto _start;
}
}
else
{
uint8_t v_tag_3480_; 
lean_dec_ref(v_body_3436_);
lean_dec_ref(v_x_3427_);
lean_dec(v_x_3426_);
lean_dec_ref(v_x_3425_);
lean_dec(v_x_3424_);
lean_dec_ref(v_f_3422_);
v_tag_3480_ = 1;
struct lean_results_1 _res = {v___y_3469_, v_tag_3480_};
return _res;
}
}
else
{
lean_dec_ref(v_d_3444_);
lean_dec_ref(v_body_3436_);
lean_dec_ref(v_x_3427_);
lean_dec(v_x_3426_);
lean_dec_ref(v_x_3425_);
lean_dec(v_x_3424_);
lean_dec_ref(v_f_3422_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3467_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3467_);
lean_dec_ref(v___x_3467_);
return _res;
}
}
else
{
if (v_binderInfo_3437_ == 3)
{
lean_object* v___x_3446_; uint8_t v___x_3447_; lean_object* v___y_3448_; uint8_t v___y_3449_; 
v___x_3446_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3446_, 0, v_d_3444_);
v___x_3447_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_3446_, v___x_3447_, v_binderName_3434_, v_a_3429_, v_a_3430_, v_a_3431_, v_a_3432_);
v___y_3448_ = _res.v0;
v___y_3449_ = _res.v1;
}
if (v___y_3449_ == 0)
{
lean_object* v___x_3450_; lean_object* v___x_3451_; lean_object* v___x_3452_; lean_object* v___x_3453_; lean_object* v___x_3454_; 
v___x_3450_ = lean_unsigned_to_nat(1u);
v___x_3451_ = lean_nat_add(v_x_3424_, v___x_3450_);
lean_dec(v_x_3424_);
lean_inc(v___y_3448_);
v___x_3452_ = lean_array_push(v_x_3425_, v___y_3448_);
v___x_3453_ = l_Lean_Expr_mvarId_x21(v___y_3448_);
lean_dec(v___y_3448_);
v___x_3454_ = lean_array_push(v_x_3427_, v___x_3453_);
v_x_3424_ = v___x_3451_;
v_x_3425_ = v___x_3452_;
v_x_3427_ = v___x_3454_;
v_x_3428_ = v_body_3436_;
goto _start;
}
else
{
lean_dec_ref(v_body_3436_);
lean_dec_ref(v_x_3427_);
lean_dec(v_x_3426_);
lean_dec_ref(v_x_3425_);
lean_dec(v_x_3424_);
lean_dec_ref(v_f_3422_);
struct lean_results_1 _res = {v___y_3448_, v___y_3449_};
return _res;
}
}
else
{
lean_object* v___x_3457_; uint8_t v___x_3458_; lean_object* v___y_3459_; uint8_t v___y_3460_; 
v___x_3457_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3457_, 0, v_d_3444_);
v___x_3458_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_3457_, v___x_3458_, v_binderName_3434_, v_a_3429_, v_a_3430_, v_a_3431_, v_a_3432_);
v___y_3459_ = _res.v0;
v___y_3460_ = _res.v1;
}
if (v___y_3460_ == 0)
{
lean_object* v___x_3461_; lean_object* v___x_3462_; lean_object* v___x_3463_; 
v___x_3461_ = lean_unsigned_to_nat(1u);
v___x_3462_ = lean_nat_add(v_x_3424_, v___x_3461_);
lean_dec(v_x_3424_);
v___x_3463_ = lean_array_push(v_x_3425_, v___y_3459_);
v_x_3424_ = v___x_3462_;
v_x_3425_ = v___x_3463_;
v_x_3428_ = v_body_3436_;
goto _start;
}
else
{
lean_dec_ref(v_body_3436_);
lean_dec_ref(v_x_3427_);
lean_dec(v_x_3426_);
lean_dec_ref(v_x_3425_);
lean_dec(v_x_3424_);
lean_dec_ref(v_f_3422_);
struct lean_results_1 _res = {v___y_3459_, v___y_3460_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_3481_; lean_object* v_type_3482_; lean_object* v___y_3483_; uint8_t v___y_3484_; 
v___x_3481_ = lean_array_get_size(v_x_3425_);
v_type_3482_ = lean_expr_instantiate_rev_range(v_x_3428_, v_x_3426_, v___x_3481_, v_x_3425_);
lean_dec(v_x_3426_);
lean_dec_ref(v_x_3428_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_type_3482_, v_a_3429_, v_a_3430_, v_a_3431_, v_a_3432_);
v___y_3483_ = _res.v0;
v___y_3484_ = _res.v1;
}
if (v___y_3484_ == 0)
{
uint8_t v___x_3485_; 
v___x_3485_ = l_Lean_Expr_isForall(v___y_3483_);
if (v___x_3485_ == 0)
{
lean_object* v___x_3486_; uint8_t v___x_3487_; 
lean_dec(v___y_3483_);
v___x_3486_ = lean_array_get_size(v_xs_3423_);
v___x_3487_ = lean_nat_dec_eq(v_x_3424_, v___x_3486_);
lean_dec(v_x_3424_);
if (v___x_3487_ == 0)
{
lean_object* v___x_3488_; lean_object* v___y_3490_; lean_object* v___x_3504_; uint8_t v___x_3505_; 
lean_dec_ref(v_x_3427_);
lean_dec_ref(v_x_3425_);
v___x_3488_ = lean_unsigned_to_nat(0u);
v___x_3504_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__12));
v___x_3505_ = lean_nat_dec_lt(v___x_3488_, v___x_3486_);
if (v___x_3505_ == 0)
{
v___y_3490_ = v___x_3504_;
goto v___jp_3489_;
}
else
{
size_t v___x_3506_; size_t v___x_3507_; lean_object* v___x_3508_; 
v___x_3506_ = ((size_t)0ULL);
v___x_3507_ = lean_usize_of_nat(v___x_3486_);
v___x_3508_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux_spec__0(v_xs_3423_, v___x_3506_, v___x_3507_, v___x_3504_);
v___y_3490_ = v___x_3508_;
goto v___jp_3489_;
}
v___jp_3489_:
{
lean_object* v___x_3491_; lean_object* v___x_3492_; lean_object* v___x_3493_; lean_object* v___x_3494_; lean_object* v___x_3495_; lean_object* v___x_3496_; lean_object* v___x_3497_; lean_object* v___x_3498_; lean_object* v___x_3499_; lean_object* v___x_3500_; lean_object* v___x_3501_; 
v___x_3491_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__1));
v___x_3492_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__4));
v___x_3493_ = l_Lean_indentExpr(v_f_3422_);
v___x_3494_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3494_, 0, v___x_3492_);
lean_ctor_set(v___x_3494_, 1, v___x_3493_);
v___x_3495_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__5));
v___x_3496_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3496_, 0, v___x_3494_);
lean_ctor_set(v___x_3496_, 1, v___x_3495_);
v___x_3497_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__8));
v___x_3498_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3498_, 0, v___x_3496_);
lean_ctor_set(v___x_3498_, 1, v___x_3497_);
v___x_3499_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMArgs_loop___closed__8));
v___x_3500_ = l_Lean_MessageData_arrayExpr_toMessageData(v___y_3490_, v___x_3488_, v___x_3499_);
lean_dec_ref(v___y_3490_);
v___x_3501_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3501_, 0, v___x_3498_);
lean_ctor_set(v___x_3501_, 1, v___x_3500_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v___x_3491_, v___x_3501_, v_a_3429_, v_a_3430_, v_a_3431_, v_a_3432_);
}
}
else
{
lean_object* v___x_3509_; lean_object* v___y_3510_; uint8_t v___y_3511_; 
v___x_3509_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___closed__1));
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppMFinal(v___x_3509_, v_f_3422_, v_x_3425_, v_x_3427_, v_a_3429_, v_a_3430_, v_a_3431_, v_a_3432_);
v___y_3510_ = _res.v0;
v___y_3511_ = _res.v1;
}
lean_dec_ref(v_x_3427_);
lean_dec_ref(v_x_3425_);
struct lean_results_1 _res = {v___y_3510_, v___y_3511_};
return _res;
}
}
else
{
v_x_3426_ = v___x_3481_;
v_x_3428_ = v___y_3483_;
goto _start;
}
}
else
{
lean_dec_ref(v_x_3427_);
lean_dec_ref(v_x_3425_);
lean_dec(v_x_3424_);
lean_dec_ref(v_f_3422_);
struct lean_results_1 _res = {v___y_3483_, v___y_3484_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___boxed(lean_object* v_f_3514_, lean_object* v_xs_3515_, lean_object* v_x_3516_, lean_object* v_x_3517_, lean_object* v_x_3518_, lean_object* v_x_3519_, lean_object* v_x_3520_, lean_object* v_a_3521_, lean_object* v_a_3522_, lean_object* v_a_3523_, lean_object* v_a_3524_, lean_object* v_a_3525_){
_start:
{
lean_object* v_res_3526_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux(v_f_3514_, v_xs_3515_, v_x_3516_, v_x_3517_, v_x_3518_, v_x_3519_, v_x_3520_, v_a_3521_, v_a_3522_, v_a_3523_, v_a_3524_);
v_res_3526_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3526_, 0, _res.v0);
}
lean_dec(v_a_3524_);
lean_dec_ref(v_a_3523_);
lean_dec(v_a_3522_);
lean_dec_ref(v_a_3521_);
lean_dec_ref(v_xs_3515_);
return v_res_3526_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAppOptM___lam__0(lean_object* v_constName_3527_, lean_object* v_xs_3528_, lean_object* v___y_3529_, lean_object* v___y_3530_, lean_object* v___y_3531_, lean_object* v___y_3532_){
_start:
{
lean_object* v___y_3534_; uint8_t v___y_3535_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun(v_constName_3527_, v___y_3529_, v___y_3530_, v___y_3531_, v___y_3532_);
v___y_3534_ = _res.v0;
v___y_3535_ = _res.v1;
}
if (v___y_3535_ == 0)
{
lean_object* v_fst_3536_; lean_object* v_snd_3537_; lean_object* v___x_3538_; lean_object* v___x_3539_; 
v_fst_3536_ = lean_ctor_get(v___y_3534_, 0);
lean_inc(v_fst_3536_);
v_snd_3537_ = lean_ctor_get(v___y_3534_, 1);
lean_inc(v_snd_3537_);
lean_dec(v___y_3534_);
v___x_3538_ = lean_unsigned_to_nat(0u);
v___x_3539_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__12));
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux(v_fst_3536_, v_xs_3528_, v___x_3538_, v___x_3539_, v___x_3538_, v___x_3539_, v_snd_3537_, v___y_3529_, v___y_3530_, v___y_3531_, v___y_3532_);
}
else
{
uint8_t v_tag_3542_; 
v_tag_3542_ = 1;
struct lean_results_1 _res = {v___y_3534_, v_tag_3542_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAppOptM___lam__0___boxed(lean_object* v_constName_3543_, lean_object* v_xs_3544_, lean_object* v___y_3545_, lean_object* v___y_3546_, lean_object* v___y_3547_, lean_object* v___y_3548_, lean_object* v___y_3549_){
_start:
{
lean_object* v_res_3550_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkAppOptM___lam__0(v_constName_3543_, v_xs_3544_, v___y_3545_, v___y_3546_, v___y_3547_, v___y_3548_);
v_res_3550_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3550_, 0, _res.v0);
}
lean_dec(v___y_3548_);
lean_dec_ref(v___y_3547_);
lean_dec(v___y_3546_);
lean_dec_ref(v___y_3545_);
lean_dec_ref(v_xs_3544_);
return v_res_3550_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_spec__0_spec__0(lean_object* v_a_3556_, lean_object* v_a_3557_){
_start:
{
if (!lean_is_scalar(v_a_3556_))
{
lean_object* v_head_3559_; lean_object* v_tail_3560_; lean_object* v___x_3562_; uint8_t v_isShared_3563_; uint8_t v_isSharedCheck_3573_; 
v_head_3559_ = lean_ctor_get(v_a_3556_, 0);
v_tail_3560_ = lean_ctor_get(v_a_3556_, 1);
v_isSharedCheck_3573_ = !lean_is_exclusive(v_a_3556_);
if (v_isSharedCheck_3573_ == 0)
{
v___x_3562_ = v_a_3556_;
v_isShared_3563_ = v_isSharedCheck_3573_;
goto v_resetjp_3561_;
}
else
{
lean_inc(v_tail_3560_);
lean_inc(v_head_3559_);
lean_dec(v_a_3556_);
v___x_3562_ = lean_box(0);
v_isShared_3563_ = v_isSharedCheck_3573_;
goto v_resetjp_3561_;
}
v_resetjp_3561_:
{
lean_object* v___y_3565_; 
if (!lean_is_scalar(v_head_3559_))
{
lean_object* v_val_3571_; lean_object* v___x_3572_; 
v_val_3571_ = lean_ctor_get(v_head_3559_, 0);
lean_inc(v_val_3571_);
lean_dec_ref_known(v_head_3559_, 1);
v___x_3572_ = l_Lean_MessageData_ofExpr(v_val_3571_);
v___y_3565_ = v___x_3572_;
goto v___jp_3564_;
}
else
{
lean_object* v___x_3570_; 
v___x_3570_ = ((lean_object*)(l_List_mapTR_loop___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_spec__0_spec__0___closed__2));
v___y_3565_ = v___x_3570_;
goto v___jp_3564_;
}
v___jp_3564_:
{
lean_object* v___x_3567_; 
if (v_isShared_3563_ == 0)
{
lean_ctor_set(v___x_3562_, 1, v_a_3557_);
lean_ctor_set(v___x_3562_, 0, v___y_3565_);
v___x_3567_ = v___x_3562_;
goto v_reusejp_3566_;
}
else
{
lean_object* v_reuseFailAlloc_3569_; 
v_reuseFailAlloc_3569_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3569_, 0, v___y_3565_);
lean_ctor_set(v_reuseFailAlloc_3569_, 1, v_a_3557_);
v___x_3567_ = v_reuseFailAlloc_3569_;
goto v_reusejp_3566_;
}
v_reusejp_3566_:
{
v_a_3556_ = v_tail_3560_;
v_a_3557_ = v___x_3567_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_3558_; 
v___x_3558_ = l_List_reverse___redArg(v_a_3557_);
return v___x_3558_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_spec__0___lam__0(lean_object* v_f_3574_, lean_object* v_xs_3575_, lean_object* v_x_3576_, lean_object* v___y_3577_, lean_object* v___y_3578_, lean_object* v___y_3579_, lean_object* v___y_3580_){
_start:
{
lean_object* v___x_3582_; lean_object* v___x_3583_; lean_object* v___x_3584_; lean_object* v___x_3585_; lean_object* v___x_3586_; lean_object* v___x_3587_; lean_object* v___x_3588_; lean_object* v___x_3589_; lean_object* v___x_3590_; lean_object* v___x_3591_; uint8_t v_tag_3592_; 
v___x_3582_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__1, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__1_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__1);
v___x_3583_ = l_Lean_MessageData_ofName(v_f_3574_);
v___x_3584_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3584_, 0, v___x_3582_);
lean_ctor_set(v___x_3584_, 1, v___x_3583_);
v___x_3585_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__3, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__3_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__3);
v___x_3586_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3586_, 0, v___x_3584_);
lean_ctor_set(v___x_3586_, 1, v___x_3585_);
v___x_3587_ = lean_array_to_list(v_xs_3575_);
v___x_3588_ = lean_box(0);
v___x_3589_ = l_List_mapTR_loop___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_spec__0_spec__0(v___x_3587_, v___x_3588_);
v___x_3590_ = l_Lean_MessageData_ofList(v___x_3589_);
v___x_3591_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3591_, 0, v___x_3586_);
lean_ctor_set(v___x_3591_, 1, v___x_3590_);
v_tag_3592_ = 0;
struct lean_results_1 _res = {v___x_3591_, v_tag_3592_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_spec__0___lam__0___boxed(lean_object* v_f_3593_, lean_object* v_xs_3594_, lean_object* v_x_3595_, lean_object* v___y_3596_, lean_object* v___y_3597_, lean_object* v___y_3598_, lean_object* v___y_3599_, lean_object* v___y_3600_){
_start:
{
lean_object* v_res_3601_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_spec__0___lam__0(v_f_3593_, v_xs_3594_, v_x_3595_, v___y_3596_, v___y_3597_, v___y_3598_, v___y_3599_);
v_res_3601_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3601_, 0, _res.v0);
}
lean_dec(v___y_3599_);
lean_dec_ref(v___y_3598_);
lean_dec(v___y_3597_);
lean_dec_ref(v___y_3596_);
lean_dec_ref(v_x_3595_);
return v_res_3601_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_spec__0(lean_object* v_f_3602_, lean_object* v_xs_3603_, lean_object* v_k_3604_, lean_object* v_a_3605_, lean_object* v_a_3606_, lean_object* v_a_3607_, lean_object* v_a_3608_){
_start:
{
lean_object* v_toCold_3610_; lean_object* v_options_3611_; uint8_t v_hasTrace_3612_; 
v_toCold_3610_ = lean_ctor_get(v_a_3607_, 0);
v_options_3611_ = lean_ctor_get(v_toCold_3610_, 2);
v_hasTrace_3612_ = lean_ctor_get_uint8(v_options_3611_, sizeof(void*)*1);
if (v_hasTrace_3612_ == 0)
{
lean_object* v___x_3613_; 
lean_dec_ref(v_xs_3603_);
lean_dec(v_f_3602_);
lean_inc(v_a_3608_);
lean_inc_ref(v_a_3607_);
lean_inc(v_a_3606_);
lean_inc_ref(v_a_3605_);
v___x_3613_ = lean_apply_5(v_k_3604_, v_a_3605_, v_a_3606_, v_a_3607_, v_a_3608_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3613_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3613_);
lean_dec_ref(v___x_3613_);
return _res;
}
else
{
lean_object* v_inheritedTraceOptions_3614_; lean_object* v___f_3615_; lean_object* v___y_3617_; lean_object* v_a_3618_; lean_object* v___x_3630_; lean_object* v___x_3631_; lean_object* v___x_3632_; uint8_t v___x_3633_; lean_object* v___y_3635_; lean_object* v___y_3636_; lean_object* v_a_3637_; lean_object* v___y_3651_; lean_object* v___y_3652_; lean_object* v_a_3653_; lean_object* v___y_3656_; lean_object* v___y_3657_; lean_object* v_a_3658_; lean_object* v___y_3661_; lean_object* v___y_3662_; lean_object* v_a_3663_; lean_object* v___y_3673_; lean_object* v___y_3674_; lean_object* v_a_3675_; lean_object* v___y_3686_; lean_object* v___y_3687_; lean_object* v_a_3688_; lean_object* v___y_3691_; lean_object* v___y_3692_; lean_object* v_a_3693_; lean_object* v___y_3696_; lean_object* v___y_3697_; lean_object* v_a_3698_; 
v_inheritedTraceOptions_3614_ = lean_ctor_get(v_toCold_3610_, 11);
v___f_3615_ = lean_alloc_closure((void*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_spec__0___lam__0___boxed), 8, 2);
lean_closure_set(v___f_3615_, 0, v_f_3602_);
lean_closure_set(v___f_3615_, 1, v_xs_3603_);
v___x_3630_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__27));
v___x_3631_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__28));
v___x_3632_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__29, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__29_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__29);
v___x_3633_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3614_, v_options_3611_, v___x_3632_);
if (v___x_3633_ == 0)
{
lean_object* v___x_3732_; uint8_t v___x_3733_; 
v___x_3732_ = l_Lean_trace_profiler;
v___x_3733_ = l_Lean_Option_get___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__4(v_options_3611_, v___x_3732_);
if (v___x_3733_ == 0)
{
lean_object* v___x_3734_; 
lean_dec_ref(v___f_3615_);
lean_inc(v_a_3608_);
lean_inc_ref(v_a_3607_);
lean_inc(v_a_3606_);
lean_inc_ref(v_a_3605_);
v___x_3734_ = lean_apply_5(v_k_3604_, v_a_3605_, v_a_3606_, v_a_3607_, v_a_3608_, lean_box(0));
if (lean_ptr_tag(v___x_3734_) == 0)
{
lean_object* v_a_3735_; lean_object* v___x_3736_; lean_object* v___x_3737_; uint8_t v___x_3738_; 
v_a_3735_ = lean_ctor_get(v___x_3734_, 0);
lean_inc(v_a_3735_);
v___x_3736_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__31));
v___x_3737_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32);
v___x_3738_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3614_, v_options_3611_, v___x_3737_);
if (v___x_3738_ == 0)
{
lean_dec(v_a_3735_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3734_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3734_);
lean_dec_ref(v___x_3734_);
return _res;
}
else
{
lean_object* v___x_3740_; uint8_t v_isShared_3741_; uint8_t v_isSharedCheck_3749_; 
v_isSharedCheck_3749_ = !lean_is_exclusive(v___x_3734_);
if (v_isSharedCheck_3749_ == 0)
{
lean_object* v_unused_3750_; 
v_unused_3750_ = lean_ctor_get(v___x_3734_, 0);
lean_dec(v_unused_3750_);
v___x_3740_ = v___x_3734_;
v_isShared_3741_ = v_isSharedCheck_3749_;
goto v_resetjp_3739_;
}
else
{
lean_dec(v___x_3734_);
v___x_3740_ = lean_box(0);
v_isShared_3741_ = v_isSharedCheck_3749_;
goto v_resetjp_3739_;
}
v_resetjp_3739_:
{
lean_object* v___x_3742_; lean_object* v___y_3743_; uint8_t v___y_3744_; 
lean_inc(v_a_3735_);
v___x_3742_ = l_Lean_MessageData_ofExpr(v_a_3735_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2(v___x_3736_, v___x_3742_, v_a_3605_, v_a_3606_, v_a_3607_, v_a_3608_);
v___y_3743_ = _res.v0;
v___y_3744_ = _res.v1;
}
if (v___y_3744_ == 0)
{
uint8_t v_tag_3745_; 
lean_dec(v___y_3743_);
lean_del_object(v___x_3740_);
v_tag_3745_ = 0;
struct lean_results_1 _res = {v_a_3735_, v_tag_3745_};
return _res;
}
else
{
lean_object* v___x_3747_; 
lean_dec(v_a_3735_);
lean_inc(v___y_3743_);
if (v_isShared_3741_ == 0)
{
lean_ctor_set_tag(v___x_3740_, 1);
lean_ctor_set(v___x_3740_, 0, v___y_3743_);
v___x_3747_ = v___x_3740_;
goto v_reusejp_3746_;
}
else
{
lean_object* v_reuseFailAlloc_3748_; 
v_reuseFailAlloc_3748_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3748_, 0, v___y_3743_);
v___x_3747_ = v_reuseFailAlloc_3748_;
goto v_reusejp_3746_;
}
v_reusejp_3746_:
{
v___y_3617_ = v___x_3747_;
v_a_3618_ = v___y_3743_;
goto v___jp_3616_;
}
}
}
}
}
else
{
lean_object* v_a_3751_; 
v_a_3751_ = lean_ctor_get(v___x_3734_, 0);
lean_inc(v_a_3751_);
v___y_3617_ = v___x_3734_;
v_a_3618_ = v_a_3751_;
goto v___jp_3616_;
}
}
else
{
goto v___jp_3707_;
}
}
else
{
goto v___jp_3707_;
}
v___jp_3616_:
{
uint8_t v___x_3619_; 
v___x_3619_ = l_Lean_Exception_isInterrupt(v_a_3618_);
if (v___x_3619_ == 0)
{
uint8_t v___x_3620_; 
lean_inc_ref(v_a_3618_);
v___x_3620_ = l_Lean_Exception_isRuntime(v_a_3618_);
if (v___x_3620_ == 0)
{
lean_object* v___x_3621_; lean_object* v___x_3622_; uint8_t v___x_3623_; 
lean_dec_ref(v___y_3617_);
v___x_3621_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__22));
v___x_3622_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25);
v___x_3623_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3614_, v_options_3611_, v___x_3622_);
if (v___x_3623_ == 0)
{
uint8_t v_tag_3624_; 
v_tag_3624_ = 1;
struct lean_results_1 _res = {v_a_3618_, v_tag_3624_};
return _res;
}
else
{
lean_object* v___x_3625_; lean_object* v___y_3626_; uint8_t v___y_3627_; 
v___x_3625_ = l_Lean_Exception_toMessageData(v_a_3618_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2(v___x_3621_, v___x_3625_, v_a_3605_, v_a_3606_, v_a_3607_, v_a_3608_);
v___y_3626_ = _res.v0;
v___y_3627_ = _res.v1;
}
if (v___y_3627_ == 0)
{
uint8_t v_tag_3628_; 
lean_dec(v___y_3626_);
v_tag_3628_ = 1;
struct lean_results_1 _res = {v_a_3618_, v_tag_3628_};
return _res;
}
else
{
uint8_t v_tag_3629_; 
lean_dec_ref(v_a_3618_);
v_tag_3629_ = 1;
struct lean_results_1 _res = {v___y_3626_, v_tag_3629_};
return _res;
}
}
}
else
{
lean_dec_ref(v_a_3618_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3617_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3617_);
lean_dec_ref(v___y_3617_);
return _res;
}
}
else
{
lean_dec_ref(v_a_3618_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3617_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3617_);
lean_dec_ref(v___y_3617_);
return _res;
}
}
v___jp_3634_:
{
lean_object* v___x_3638_; double v___x_3639_; double v___x_3640_; double v___x_3641_; double v___x_3642_; double v___x_3643_; lean_object* v___x_3644_; lean_object* v___x_3645_; lean_object* v___x_3646_; lean_object* v___x_3647_; 
v___x_3638_ = lean_io_mono_nanos_now();
v___x_3639_ = lean_float_of_nat(v___y_3635_);
lean_dec(v___y_3635_);
v___x_3640_ = lean_float_of_bits(4741671816366391296ULL);
v___x_3641_ = lean_float_div(v___x_3639_, v___x_3640_);
v___x_3642_ = lean_float_of_nat(v___x_3638_);
lean_dec(v___x_3638_);
v___x_3643_ = lean_float_div(v___x_3642_, v___x_3640_);
v___x_3644_ = lean_box_float(v___x_3641_);
v___x_3645_ = lean_box_float(v___x_3643_);
v___x_3646_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3646_, 0, v___x_3644_);
lean_ctor_set(v___x_3646_, 1, v___x_3645_);
v___x_3647_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3647_, 0, v_a_3637_);
lean_ctor_set(v___x_3647_, 1, v___x_3646_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5(v___x_3630_, v_hasTrace_3612_, v___x_3631_, v_options_3611_, v___x_3633_, v___y_3636_, v___f_3615_, v___x_3647_, v_a_3605_, v_a_3606_, v_a_3607_, v_a_3608_);
}
v___jp_3650_:
{
lean_object* v___x_3654_; 
v___x_3654_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3654_, 0, v_a_3653_);
v___y_3635_ = v___y_3651_;
v___y_3636_ = v___y_3652_;
v_a_3637_ = v___x_3654_;
goto v___jp_3634_;
}
v___jp_3655_:
{
lean_object* v___x_3659_; 
v___x_3659_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3659_, 0, v_a_3658_);
v___y_3635_ = v___y_3656_;
v___y_3636_ = v___y_3657_;
v_a_3637_ = v___x_3659_;
goto v___jp_3634_;
}
v___jp_3660_:
{
uint8_t v___x_3664_; 
v___x_3664_ = l_Lean_Exception_isInterrupt(v_a_3663_);
if (v___x_3664_ == 0)
{
uint8_t v___x_3665_; 
lean_inc_ref(v_a_3663_);
v___x_3665_ = l_Lean_Exception_isRuntime(v_a_3663_);
if (v___x_3665_ == 0)
{
lean_object* v___x_3666_; lean_object* v___x_3667_; uint8_t v___x_3668_; 
v___x_3666_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__22));
v___x_3667_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25);
v___x_3668_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3614_, v_options_3611_, v___x_3667_);
if (v___x_3668_ == 0)
{
v___y_3656_ = v___y_3661_;
v___y_3657_ = v___y_3662_;
v_a_3658_ = v_a_3663_;
goto v___jp_3655_;
}
else
{
lean_object* v___x_3669_; lean_object* v___y_3670_; uint8_t v___y_3671_; 
v___x_3669_ = l_Lean_Exception_toMessageData(v_a_3663_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2(v___x_3666_, v___x_3669_, v_a_3605_, v_a_3606_, v_a_3607_, v_a_3608_);
v___y_3670_ = _res.v0;
v___y_3671_ = _res.v1;
}
if (v___y_3671_ == 0)
{
lean_dec(v___y_3670_);
v___y_3656_ = v___y_3661_;
v___y_3657_ = v___y_3662_;
v_a_3658_ = v_a_3663_;
goto v___jp_3655_;
}
else
{
lean_dec_ref(v_a_3663_);
v___y_3656_ = v___y_3661_;
v___y_3657_ = v___y_3662_;
v_a_3658_ = v___y_3670_;
goto v___jp_3655_;
}
}
}
else
{
v___y_3656_ = v___y_3661_;
v___y_3657_ = v___y_3662_;
v_a_3658_ = v_a_3663_;
goto v___jp_3655_;
}
}
else
{
v___y_3656_ = v___y_3661_;
v___y_3657_ = v___y_3662_;
v_a_3658_ = v_a_3663_;
goto v___jp_3655_;
}
}
v___jp_3672_:
{
lean_object* v___x_3676_; double v___x_3677_; double v___x_3678_; lean_object* v___x_3679_; lean_object* v___x_3680_; lean_object* v___x_3681_; lean_object* v___x_3682_; 
v___x_3676_ = lean_io_get_num_heartbeats();
v___x_3677_ = lean_float_of_nat(v___y_3673_);
lean_dec(v___y_3673_);
v___x_3678_ = lean_float_of_nat(v___x_3676_);
lean_dec(v___x_3676_);
v___x_3679_ = lean_box_float(v___x_3677_);
v___x_3680_ = lean_box_float(v___x_3678_);
v___x_3681_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3681_, 0, v___x_3679_);
lean_ctor_set(v___x_3681_, 1, v___x_3680_);
v___x_3682_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3682_, 0, v_a_3675_);
lean_ctor_set(v___x_3682_, 1, v___x_3681_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5(v___x_3630_, v_hasTrace_3612_, v___x_3631_, v_options_3611_, v___x_3633_, v___y_3674_, v___f_3615_, v___x_3682_, v_a_3605_, v_a_3606_, v_a_3607_, v_a_3608_);
}
v___jp_3685_:
{
lean_object* v___x_3689_; 
v___x_3689_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3689_, 0, v_a_3688_);
v___y_3673_ = v___y_3686_;
v___y_3674_ = v___y_3687_;
v_a_3675_ = v___x_3689_;
goto v___jp_3672_;
}
v___jp_3690_:
{
lean_object* v___x_3694_; 
v___x_3694_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3694_, 0, v_a_3693_);
v___y_3673_ = v___y_3691_;
v___y_3674_ = v___y_3692_;
v_a_3675_ = v___x_3694_;
goto v___jp_3672_;
}
v___jp_3695_:
{
uint8_t v___x_3699_; 
v___x_3699_ = l_Lean_Exception_isInterrupt(v_a_3698_);
if (v___x_3699_ == 0)
{
uint8_t v___x_3700_; 
lean_inc_ref(v_a_3698_);
v___x_3700_ = l_Lean_Exception_isRuntime(v_a_3698_);
if (v___x_3700_ == 0)
{
lean_object* v___x_3701_; lean_object* v___x_3702_; uint8_t v___x_3703_; 
v___x_3701_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__22));
v___x_3702_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25);
v___x_3703_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3614_, v_options_3611_, v___x_3702_);
if (v___x_3703_ == 0)
{
v___y_3691_ = v___y_3696_;
v___y_3692_ = v___y_3697_;
v_a_3693_ = v_a_3698_;
goto v___jp_3690_;
}
else
{
lean_object* v___x_3704_; lean_object* v___y_3705_; uint8_t v___y_3706_; 
v___x_3704_ = l_Lean_Exception_toMessageData(v_a_3698_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2(v___x_3701_, v___x_3704_, v_a_3605_, v_a_3606_, v_a_3607_, v_a_3608_);
v___y_3705_ = _res.v0;
v___y_3706_ = _res.v1;
}
if (v___y_3706_ == 0)
{
lean_dec(v___y_3705_);
v___y_3691_ = v___y_3696_;
v___y_3692_ = v___y_3697_;
v_a_3693_ = v_a_3698_;
goto v___jp_3690_;
}
else
{
lean_dec_ref(v_a_3698_);
v___y_3691_ = v___y_3696_;
v___y_3692_ = v___y_3697_;
v_a_3693_ = v___y_3705_;
goto v___jp_3690_;
}
}
}
else
{
v___y_3691_ = v___y_3696_;
v___y_3692_ = v___y_3697_;
v_a_3693_ = v_a_3698_;
goto v___jp_3690_;
}
}
else
{
v___y_3691_ = v___y_3696_;
v___y_3692_ = v___y_3697_;
v_a_3693_ = v_a_3698_;
goto v___jp_3690_;
}
}
v___jp_3707_:
{
lean_object* v___y_3708_; uint8_t v___y_3709_; lean_object* v___x_3710_; uint8_t v___x_3711_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__3___redArg(v_a_3608_);
v___y_3708_ = _res.v0;
v___y_3709_ = _res.v1;
}
v___x_3710_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3711_ = l_Lean_Option_get___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__4(v_options_3611_, v___x_3710_);
if (v___x_3711_ == 0)
{
lean_object* v___x_3712_; lean_object* v___x_3713_; 
v___x_3712_ = lean_io_mono_nanos_now();
lean_inc(v_a_3608_);
lean_inc_ref(v_a_3607_);
lean_inc(v_a_3606_);
lean_inc_ref(v_a_3605_);
v___x_3713_ = lean_apply_5(v_k_3604_, v_a_3605_, v_a_3606_, v_a_3607_, v_a_3608_, lean_box(0));
if (lean_ptr_tag(v___x_3713_) == 0)
{
lean_object* v_a_3714_; lean_object* v___x_3715_; lean_object* v___x_3716_; uint8_t v___x_3717_; 
v_a_3714_ = lean_ctor_get(v___x_3713_, 0);
lean_inc(v_a_3714_);
lean_dec_ref_known(v___x_3713_, 1);
v___x_3715_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__31));
v___x_3716_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32);
v___x_3717_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3614_, v_options_3611_, v___x_3716_);
if (v___x_3717_ == 0)
{
v___y_3651_ = v___x_3712_;
v___y_3652_ = v___y_3708_;
v_a_3653_ = v_a_3714_;
goto v___jp_3650_;
}
else
{
lean_object* v___x_3718_; lean_object* v___y_3719_; uint8_t v___y_3720_; 
lean_inc(v_a_3714_);
v___x_3718_ = l_Lean_MessageData_ofExpr(v_a_3714_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2(v___x_3715_, v___x_3718_, v_a_3605_, v_a_3606_, v_a_3607_, v_a_3608_);
v___y_3719_ = _res.v0;
v___y_3720_ = _res.v1;
}
if (v___y_3720_ == 0)
{
lean_dec(v___y_3719_);
v___y_3651_ = v___x_3712_;
v___y_3652_ = v___y_3708_;
v_a_3653_ = v_a_3714_;
goto v___jp_3650_;
}
else
{
lean_dec(v_a_3714_);
v___y_3661_ = v___x_3712_;
v___y_3662_ = v___y_3708_;
v_a_3663_ = v___y_3719_;
goto v___jp_3660_;
}
}
}
else
{
lean_object* v_a_3721_; 
v_a_3721_ = lean_ctor_get(v___x_3713_, 0);
lean_inc(v_a_3721_);
lean_dec_ref_known(v___x_3713_, 1);
v___y_3661_ = v___x_3712_;
v___y_3662_ = v___y_3708_;
v_a_3663_ = v_a_3721_;
goto v___jp_3660_;
}
}
else
{
lean_object* v___x_3722_; lean_object* v___x_3723_; 
v___x_3722_ = lean_io_get_num_heartbeats();
lean_inc(v_a_3608_);
lean_inc_ref(v_a_3607_);
lean_inc(v_a_3606_);
lean_inc_ref(v_a_3605_);
v___x_3723_ = lean_apply_5(v_k_3604_, v_a_3605_, v_a_3606_, v_a_3607_, v_a_3608_, lean_box(0));
if (lean_ptr_tag(v___x_3723_) == 0)
{
lean_object* v_a_3724_; lean_object* v___x_3725_; lean_object* v___x_3726_; uint8_t v___x_3727_; 
v_a_3724_ = lean_ctor_get(v___x_3723_, 0);
lean_inc(v_a_3724_);
lean_dec_ref_known(v___x_3723_, 1);
v___x_3725_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__31));
v___x_3726_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32);
v___x_3727_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3614_, v_options_3611_, v___x_3726_);
if (v___x_3727_ == 0)
{
v___y_3686_ = v___x_3722_;
v___y_3687_ = v___y_3708_;
v_a_3688_ = v_a_3724_;
goto v___jp_3685_;
}
else
{
lean_object* v___x_3728_; lean_object* v___y_3729_; uint8_t v___y_3730_; 
lean_inc(v_a_3724_);
v___x_3728_ = l_Lean_MessageData_ofExpr(v_a_3724_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2(v___x_3725_, v___x_3728_, v_a_3605_, v_a_3606_, v_a_3607_, v_a_3608_);
v___y_3729_ = _res.v0;
v___y_3730_ = _res.v1;
}
if (v___y_3730_ == 0)
{
lean_dec(v___y_3729_);
v___y_3686_ = v___x_3722_;
v___y_3687_ = v___y_3708_;
v_a_3688_ = v_a_3724_;
goto v___jp_3685_;
}
else
{
lean_dec(v_a_3724_);
v___y_3696_ = v___x_3722_;
v___y_3697_ = v___y_3708_;
v_a_3698_ = v___y_3729_;
goto v___jp_3695_;
}
}
}
else
{
lean_object* v_a_3731_; 
v_a_3731_ = lean_ctor_get(v___x_3723_, 0);
lean_inc(v_a_3731_);
lean_dec_ref_known(v___x_3723_, 1);
v___y_3696_ = v___x_3722_;
v___y_3697_ = v___y_3708_;
v_a_3698_ = v_a_3731_;
goto v___jp_3695_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_spec__0___boxed(lean_object* v_f_3752_, lean_object* v_xs_3753_, lean_object* v_k_3754_, lean_object* v_a_3755_, lean_object* v_a_3756_, lean_object* v_a_3757_, lean_object* v_a_3758_, lean_object* v_a_3759_){
_start:
{
lean_object* v_res_3760_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_spec__0(v_f_3752_, v_xs_3753_, v_k_3754_, v_a_3755_, v_a_3756_, v_a_3757_, v_a_3758_);
v_res_3760_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3760_, 0, _res.v0);
}
lean_dec(v_a_3758_);
lean_dec_ref(v_a_3757_);
lean_dec(v_a_3756_);
lean_dec_ref(v_a_3755_);
return v_res_3760_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAppOptM(lean_object* v_constName_3761_, lean_object* v_xs_3762_, lean_object* v_a_3763_, lean_object* v_a_3764_, lean_object* v_a_3765_, lean_object* v_a_3766_){
_start:
{
lean_object* v___f_3768_; uint8_t v___x_3769_; lean_object* v___x_3770_; lean_object* v___x_3771_; 
lean_inc_ref(v_xs_3762_);
lean_inc(v_constName_3761_);
v___f_3768_ = lean_alloc_closure((void*)(l_Lean_Meta_mkAppOptM___lam__0___boxed), 7, 2);
lean_closure_set(v___f_3768_, 0, v_constName_3761_);
lean_closure_set(v___f_3768_, 1, v_xs_3762_);
v___x_3769_ = 0;
v___x_3770_ = lean_box(v___x_3769_);
v___x_3771_ = lean_alloc_closure((void*)(l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkAppM_spec__0___boxed), 8, 3);
lean_closure_set(v___x_3771_, 0, lean_box(0));
lean_closure_set(v___x_3771_, 1, v___f_3768_);
lean_closure_set(v___x_3771_, 2, v___x_3770_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_spec__0(v_constName_3761_, v_xs_3762_, v___x_3771_, v_a_3763_, v_a_3764_, v_a_3765_, v_a_3766_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAppOptM___boxed(lean_object* v_constName_3774_, lean_object* v_xs_3775_, lean_object* v_a_3776_, lean_object* v_a_3777_, lean_object* v_a_3778_, lean_object* v_a_3779_, lean_object* v_a_3780_){
_start:
{
lean_object* v_res_3781_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkAppOptM(v_constName_3774_, v_xs_3775_, v_a_3776_, v_a_3777_, v_a_3778_, v_a_3779_);
v_res_3781_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3781_, 0, _res.v0);
}
lean_dec(v_a_3779_);
lean_dec_ref(v_a_3778_);
lean_dec(v_a_3777_);
lean_dec_ref(v_a_3776_);
return v_res_3781_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_x27_spec__0___lam__0(lean_object* v_f_3782_, lean_object* v_xs_3783_, lean_object* v_x_3784_, lean_object* v___y_3785_, lean_object* v___y_3786_, lean_object* v___y_3787_, lean_object* v___y_3788_){
_start:
{
lean_object* v___x_3790_; lean_object* v___x_3791_; lean_object* v___x_3792_; lean_object* v___x_3793_; lean_object* v___x_3794_; lean_object* v___x_3795_; lean_object* v___x_3796_; lean_object* v___x_3797_; lean_object* v___x_3798_; lean_object* v___x_3799_; uint8_t v_tag_3800_; 
v___x_3790_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__1, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__1_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__1);
v___x_3791_ = l_Lean_MessageData_ofExpr(v_f_3782_);
v___x_3792_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3792_, 0, v___x_3790_);
lean_ctor_set(v___x_3792_, 1, v___x_3791_);
v___x_3793_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__3, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__3_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___lam__0___closed__3);
v___x_3794_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3794_, 0, v___x_3792_);
lean_ctor_set(v___x_3794_, 1, v___x_3793_);
v___x_3795_ = lean_array_to_list(v_xs_3783_);
v___x_3796_ = lean_box(0);
v___x_3797_ = l_List_mapTR_loop___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_spec__0_spec__0(v___x_3795_, v___x_3796_);
v___x_3798_ = l_Lean_MessageData_ofList(v___x_3797_);
v___x_3799_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3799_, 0, v___x_3794_);
lean_ctor_set(v___x_3799_, 1, v___x_3798_);
v_tag_3800_ = 0;
struct lean_results_1 _res = {v___x_3799_, v_tag_3800_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_x27_spec__0___lam__0___boxed(lean_object* v_f_3801_, lean_object* v_xs_3802_, lean_object* v_x_3803_, lean_object* v___y_3804_, lean_object* v___y_3805_, lean_object* v___y_3806_, lean_object* v___y_3807_, lean_object* v___y_3808_){
_start:
{
lean_object* v_res_3809_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_x27_spec__0___lam__0(v_f_3801_, v_xs_3802_, v_x_3803_, v___y_3804_, v___y_3805_, v___y_3806_, v___y_3807_);
v_res_3809_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3809_, 0, _res.v0);
}
lean_dec(v___y_3807_);
lean_dec_ref(v___y_3806_);
lean_dec(v___y_3805_);
lean_dec_ref(v___y_3804_);
lean_dec_ref(v_x_3803_);
return v_res_3809_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_x27_spec__0(lean_object* v_f_3810_, lean_object* v_xs_3811_, lean_object* v_k_3812_, lean_object* v_a_3813_, lean_object* v_a_3814_, lean_object* v_a_3815_, lean_object* v_a_3816_){
_start:
{
lean_object* v_toCold_3818_; lean_object* v_options_3819_; uint8_t v_hasTrace_3820_; 
v_toCold_3818_ = lean_ctor_get(v_a_3815_, 0);
v_options_3819_ = lean_ctor_get(v_toCold_3818_, 2);
v_hasTrace_3820_ = lean_ctor_get_uint8(v_options_3819_, sizeof(void*)*1);
if (v_hasTrace_3820_ == 0)
{
lean_object* v___x_3821_; 
lean_dec_ref(v_xs_3811_);
lean_dec_ref(v_f_3810_);
lean_inc(v_a_3816_);
lean_inc_ref(v_a_3815_);
lean_inc(v_a_3814_);
lean_inc_ref(v_a_3813_);
v___x_3821_ = lean_apply_5(v_k_3812_, v_a_3813_, v_a_3814_, v_a_3815_, v_a_3816_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3821_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3821_);
lean_dec_ref(v___x_3821_);
return _res;
}
else
{
lean_object* v_inheritedTraceOptions_3822_; lean_object* v___f_3823_; lean_object* v___y_3825_; lean_object* v_a_3826_; lean_object* v___x_3838_; lean_object* v___x_3839_; lean_object* v___x_3840_; uint8_t v___x_3841_; lean_object* v___y_3843_; lean_object* v___y_3844_; lean_object* v_a_3845_; lean_object* v___y_3859_; lean_object* v___y_3860_; lean_object* v_a_3861_; lean_object* v___y_3864_; lean_object* v___y_3865_; lean_object* v_a_3866_; lean_object* v___y_3869_; lean_object* v___y_3870_; lean_object* v_a_3871_; lean_object* v___y_3881_; lean_object* v___y_3882_; lean_object* v_a_3883_; lean_object* v___y_3894_; lean_object* v___y_3895_; lean_object* v_a_3896_; lean_object* v___y_3899_; lean_object* v___y_3900_; lean_object* v_a_3901_; lean_object* v___y_3904_; lean_object* v___y_3905_; lean_object* v_a_3906_; 
v_inheritedTraceOptions_3822_ = lean_ctor_get(v_toCold_3818_, 11);
v___f_3823_ = lean_alloc_closure((void*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_x27_spec__0___lam__0___boxed), 8, 2);
lean_closure_set(v___f_3823_, 0, v_f_3810_);
lean_closure_set(v___f_3823_, 1, v_xs_3811_);
v___x_3838_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__27));
v___x_3839_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__28));
v___x_3840_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__29, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__29_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__29);
v___x_3841_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3822_, v_options_3819_, v___x_3840_);
if (v___x_3841_ == 0)
{
lean_object* v___x_3940_; uint8_t v___x_3941_; 
v___x_3940_ = l_Lean_trace_profiler;
v___x_3941_ = l_Lean_Option_get___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__4(v_options_3819_, v___x_3940_);
if (v___x_3941_ == 0)
{
lean_object* v___x_3942_; 
lean_dec_ref(v___f_3823_);
lean_inc(v_a_3816_);
lean_inc_ref(v_a_3815_);
lean_inc(v_a_3814_);
lean_inc_ref(v_a_3813_);
v___x_3942_ = lean_apply_5(v_k_3812_, v_a_3813_, v_a_3814_, v_a_3815_, v_a_3816_, lean_box(0));
if (lean_ptr_tag(v___x_3942_) == 0)
{
lean_object* v_a_3943_; lean_object* v___x_3944_; lean_object* v___x_3945_; uint8_t v___x_3946_; 
v_a_3943_ = lean_ctor_get(v___x_3942_, 0);
lean_inc(v_a_3943_);
v___x_3944_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__31));
v___x_3945_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32);
v___x_3946_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3822_, v_options_3819_, v___x_3945_);
if (v___x_3946_ == 0)
{
lean_dec(v_a_3943_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3942_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3942_);
lean_dec_ref(v___x_3942_);
return _res;
}
else
{
lean_object* v___x_3948_; uint8_t v_isShared_3949_; uint8_t v_isSharedCheck_3957_; 
v_isSharedCheck_3957_ = !lean_is_exclusive(v___x_3942_);
if (v_isSharedCheck_3957_ == 0)
{
lean_object* v_unused_3958_; 
v_unused_3958_ = lean_ctor_get(v___x_3942_, 0);
lean_dec(v_unused_3958_);
v___x_3948_ = v___x_3942_;
v_isShared_3949_ = v_isSharedCheck_3957_;
goto v_resetjp_3947_;
}
else
{
lean_dec(v___x_3942_);
v___x_3948_ = lean_box(0);
v_isShared_3949_ = v_isSharedCheck_3957_;
goto v_resetjp_3947_;
}
v_resetjp_3947_:
{
lean_object* v___x_3950_; lean_object* v___y_3951_; uint8_t v___y_3952_; 
lean_inc(v_a_3943_);
v___x_3950_ = l_Lean_MessageData_ofExpr(v_a_3943_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2(v___x_3944_, v___x_3950_, v_a_3813_, v_a_3814_, v_a_3815_, v_a_3816_);
v___y_3951_ = _res.v0;
v___y_3952_ = _res.v1;
}
if (v___y_3952_ == 0)
{
uint8_t v_tag_3953_; 
lean_dec(v___y_3951_);
lean_del_object(v___x_3948_);
v_tag_3953_ = 0;
struct lean_results_1 _res = {v_a_3943_, v_tag_3953_};
return _res;
}
else
{
lean_object* v___x_3955_; 
lean_dec(v_a_3943_);
lean_inc(v___y_3951_);
if (v_isShared_3949_ == 0)
{
lean_ctor_set_tag(v___x_3948_, 1);
lean_ctor_set(v___x_3948_, 0, v___y_3951_);
v___x_3955_ = v___x_3948_;
goto v_reusejp_3954_;
}
else
{
lean_object* v_reuseFailAlloc_3956_; 
v_reuseFailAlloc_3956_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3956_, 0, v___y_3951_);
v___x_3955_ = v_reuseFailAlloc_3956_;
goto v_reusejp_3954_;
}
v_reusejp_3954_:
{
v___y_3825_ = v___x_3955_;
v_a_3826_ = v___y_3951_;
goto v___jp_3824_;
}
}
}
}
}
else
{
lean_object* v_a_3959_; 
v_a_3959_ = lean_ctor_get(v___x_3942_, 0);
lean_inc(v_a_3959_);
v___y_3825_ = v___x_3942_;
v_a_3826_ = v_a_3959_;
goto v___jp_3824_;
}
}
else
{
goto v___jp_3915_;
}
}
else
{
goto v___jp_3915_;
}
v___jp_3824_:
{
uint8_t v___x_3827_; 
v___x_3827_ = l_Lean_Exception_isInterrupt(v_a_3826_);
if (v___x_3827_ == 0)
{
uint8_t v___x_3828_; 
lean_inc_ref(v_a_3826_);
v___x_3828_ = l_Lean_Exception_isRuntime(v_a_3826_);
if (v___x_3828_ == 0)
{
lean_object* v___x_3829_; lean_object* v___x_3830_; uint8_t v___x_3831_; 
lean_dec_ref(v___y_3825_);
v___x_3829_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__22));
v___x_3830_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25);
v___x_3831_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3822_, v_options_3819_, v___x_3830_);
if (v___x_3831_ == 0)
{
uint8_t v_tag_3832_; 
v_tag_3832_ = 1;
struct lean_results_1 _res = {v_a_3826_, v_tag_3832_};
return _res;
}
else
{
lean_object* v___x_3833_; lean_object* v___y_3834_; uint8_t v___y_3835_; 
v___x_3833_ = l_Lean_Exception_toMessageData(v_a_3826_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2(v___x_3829_, v___x_3833_, v_a_3813_, v_a_3814_, v_a_3815_, v_a_3816_);
v___y_3834_ = _res.v0;
v___y_3835_ = _res.v1;
}
if (v___y_3835_ == 0)
{
uint8_t v_tag_3836_; 
lean_dec(v___y_3834_);
v_tag_3836_ = 1;
struct lean_results_1 _res = {v_a_3826_, v_tag_3836_};
return _res;
}
else
{
uint8_t v_tag_3837_; 
lean_dec_ref(v_a_3826_);
v_tag_3837_ = 1;
struct lean_results_1 _res = {v___y_3834_, v_tag_3837_};
return _res;
}
}
}
else
{
lean_dec_ref(v_a_3826_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3825_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3825_);
lean_dec_ref(v___y_3825_);
return _res;
}
}
else
{
lean_dec_ref(v_a_3826_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3825_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3825_);
lean_dec_ref(v___y_3825_);
return _res;
}
}
v___jp_3842_:
{
lean_object* v___x_3846_; double v___x_3847_; double v___x_3848_; double v___x_3849_; double v___x_3850_; double v___x_3851_; lean_object* v___x_3852_; lean_object* v___x_3853_; lean_object* v___x_3854_; lean_object* v___x_3855_; 
v___x_3846_ = lean_io_mono_nanos_now();
v___x_3847_ = lean_float_of_nat(v___y_3844_);
lean_dec(v___y_3844_);
v___x_3848_ = lean_float_of_bits(4741671816366391296ULL);
v___x_3849_ = lean_float_div(v___x_3847_, v___x_3848_);
v___x_3850_ = lean_float_of_nat(v___x_3846_);
lean_dec(v___x_3846_);
v___x_3851_ = lean_float_div(v___x_3850_, v___x_3848_);
v___x_3852_ = lean_box_float(v___x_3849_);
v___x_3853_ = lean_box_float(v___x_3851_);
v___x_3854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3854_, 0, v___x_3852_);
lean_ctor_set(v___x_3854_, 1, v___x_3853_);
v___x_3855_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3855_, 0, v_a_3845_);
lean_ctor_set(v___x_3855_, 1, v___x_3854_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5(v___x_3838_, v_hasTrace_3820_, v___x_3839_, v_options_3819_, v___x_3841_, v___y_3843_, v___f_3823_, v___x_3855_, v_a_3813_, v_a_3814_, v_a_3815_, v_a_3816_);
}
v___jp_3858_:
{
lean_object* v___x_3862_; 
v___x_3862_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3862_, 0, v_a_3861_);
v___y_3843_ = v___y_3859_;
v___y_3844_ = v___y_3860_;
v_a_3845_ = v___x_3862_;
goto v___jp_3842_;
}
v___jp_3863_:
{
lean_object* v___x_3867_; 
v___x_3867_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3867_, 0, v_a_3866_);
v___y_3843_ = v___y_3864_;
v___y_3844_ = v___y_3865_;
v_a_3845_ = v___x_3867_;
goto v___jp_3842_;
}
v___jp_3868_:
{
uint8_t v___x_3872_; 
v___x_3872_ = l_Lean_Exception_isInterrupt(v_a_3871_);
if (v___x_3872_ == 0)
{
uint8_t v___x_3873_; 
lean_inc_ref(v_a_3871_);
v___x_3873_ = l_Lean_Exception_isRuntime(v_a_3871_);
if (v___x_3873_ == 0)
{
lean_object* v___x_3874_; lean_object* v___x_3875_; uint8_t v___x_3876_; 
v___x_3874_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__22));
v___x_3875_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25);
v___x_3876_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3822_, v_options_3819_, v___x_3875_);
if (v___x_3876_ == 0)
{
v___y_3864_ = v___y_3869_;
v___y_3865_ = v___y_3870_;
v_a_3866_ = v_a_3871_;
goto v___jp_3863_;
}
else
{
lean_object* v___x_3877_; lean_object* v___y_3878_; uint8_t v___y_3879_; 
v___x_3877_ = l_Lean_Exception_toMessageData(v_a_3871_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2(v___x_3874_, v___x_3877_, v_a_3813_, v_a_3814_, v_a_3815_, v_a_3816_);
v___y_3878_ = _res.v0;
v___y_3879_ = _res.v1;
}
if (v___y_3879_ == 0)
{
lean_dec(v___y_3878_);
v___y_3864_ = v___y_3869_;
v___y_3865_ = v___y_3870_;
v_a_3866_ = v_a_3871_;
goto v___jp_3863_;
}
else
{
lean_dec_ref(v_a_3871_);
v___y_3864_ = v___y_3869_;
v___y_3865_ = v___y_3870_;
v_a_3866_ = v___y_3878_;
goto v___jp_3863_;
}
}
}
else
{
v___y_3864_ = v___y_3869_;
v___y_3865_ = v___y_3870_;
v_a_3866_ = v_a_3871_;
goto v___jp_3863_;
}
}
else
{
v___y_3864_ = v___y_3869_;
v___y_3865_ = v___y_3870_;
v_a_3866_ = v_a_3871_;
goto v___jp_3863_;
}
}
v___jp_3880_:
{
lean_object* v___x_3884_; double v___x_3885_; double v___x_3886_; lean_object* v___x_3887_; lean_object* v___x_3888_; lean_object* v___x_3889_; lean_object* v___x_3890_; 
v___x_3884_ = lean_io_get_num_heartbeats();
v___x_3885_ = lean_float_of_nat(v___y_3882_);
lean_dec(v___y_3882_);
v___x_3886_ = lean_float_of_nat(v___x_3884_);
lean_dec(v___x_3884_);
v___x_3887_ = lean_box_float(v___x_3885_);
v___x_3888_ = lean_box_float(v___x_3886_);
v___x_3889_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3889_, 0, v___x_3887_);
lean_ctor_set(v___x_3889_, 1, v___x_3888_);
v___x_3890_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3890_, 0, v_a_3883_);
lean_ctor_set(v___x_3890_, 1, v___x_3889_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__5(v___x_3838_, v_hasTrace_3820_, v___x_3839_, v_options_3819_, v___x_3841_, v___y_3881_, v___f_3823_, v___x_3890_, v_a_3813_, v_a_3814_, v_a_3815_, v_a_3816_);
}
v___jp_3893_:
{
lean_object* v___x_3897_; 
v___x_3897_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3897_, 0, v_a_3896_);
v___y_3881_ = v___y_3895_;
v___y_3882_ = v___y_3894_;
v_a_3883_ = v___x_3897_;
goto v___jp_3880_;
}
v___jp_3898_:
{
lean_object* v___x_3902_; 
v___x_3902_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3902_, 0, v_a_3901_);
v___y_3881_ = v___y_3900_;
v___y_3882_ = v___y_3899_;
v_a_3883_ = v___x_3902_;
goto v___jp_3880_;
}
v___jp_3903_:
{
uint8_t v___x_3907_; 
v___x_3907_ = l_Lean_Exception_isInterrupt(v_a_3906_);
if (v___x_3907_ == 0)
{
uint8_t v___x_3908_; 
lean_inc_ref(v_a_3906_);
v___x_3908_ = l_Lean_Exception_isRuntime(v_a_3906_);
if (v___x_3908_ == 0)
{
lean_object* v___x_3909_; lean_object* v___x_3910_; uint8_t v___x_3911_; 
v___x_3909_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__22));
v___x_3910_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__25);
v___x_3911_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3822_, v_options_3819_, v___x_3910_);
if (v___x_3911_ == 0)
{
v___y_3899_ = v___y_3905_;
v___y_3900_ = v___y_3904_;
v_a_3901_ = v_a_3906_;
goto v___jp_3898_;
}
else
{
lean_object* v___x_3912_; lean_object* v___y_3913_; uint8_t v___y_3914_; 
v___x_3912_ = l_Lean_Exception_toMessageData(v_a_3906_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2(v___x_3909_, v___x_3912_, v_a_3813_, v_a_3814_, v_a_3815_, v_a_3816_);
v___y_3913_ = _res.v0;
v___y_3914_ = _res.v1;
}
if (v___y_3914_ == 0)
{
lean_dec(v___y_3913_);
v___y_3899_ = v___y_3905_;
v___y_3900_ = v___y_3904_;
v_a_3901_ = v_a_3906_;
goto v___jp_3898_;
}
else
{
lean_dec_ref(v_a_3906_);
v___y_3899_ = v___y_3905_;
v___y_3900_ = v___y_3904_;
v_a_3901_ = v___y_3913_;
goto v___jp_3898_;
}
}
}
else
{
v___y_3899_ = v___y_3905_;
v___y_3900_ = v___y_3904_;
v_a_3901_ = v_a_3906_;
goto v___jp_3898_;
}
}
else
{
v___y_3899_ = v___y_3905_;
v___y_3900_ = v___y_3904_;
v_a_3901_ = v_a_3906_;
goto v___jp_3898_;
}
}
v___jp_3915_:
{
lean_object* v___y_3916_; uint8_t v___y_3917_; lean_object* v___x_3918_; uint8_t v___x_3919_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__3___redArg(v_a_3816_);
v___y_3916_ = _res.v0;
v___y_3917_ = _res.v1;
}
v___x_3918_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3919_ = l_Lean_Option_get___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__4(v_options_3819_, v___x_3918_);
if (v___x_3919_ == 0)
{
lean_object* v___x_3920_; lean_object* v___x_3921_; 
v___x_3920_ = lean_io_mono_nanos_now();
lean_inc(v_a_3816_);
lean_inc_ref(v_a_3815_);
lean_inc(v_a_3814_);
lean_inc_ref(v_a_3813_);
v___x_3921_ = lean_apply_5(v_k_3812_, v_a_3813_, v_a_3814_, v_a_3815_, v_a_3816_, lean_box(0));
if (lean_ptr_tag(v___x_3921_) == 0)
{
lean_object* v_a_3922_; lean_object* v___x_3923_; lean_object* v___x_3924_; uint8_t v___x_3925_; 
v_a_3922_ = lean_ctor_get(v___x_3921_, 0);
lean_inc(v_a_3922_);
lean_dec_ref_known(v___x_3921_, 1);
v___x_3923_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__31));
v___x_3924_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32);
v___x_3925_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3822_, v_options_3819_, v___x_3924_);
if (v___x_3925_ == 0)
{
v___y_3859_ = v___y_3916_;
v___y_3860_ = v___x_3920_;
v_a_3861_ = v_a_3922_;
goto v___jp_3858_;
}
else
{
lean_object* v___x_3926_; lean_object* v___y_3927_; uint8_t v___y_3928_; 
lean_inc(v_a_3922_);
v___x_3926_ = l_Lean_MessageData_ofExpr(v_a_3922_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2(v___x_3923_, v___x_3926_, v_a_3813_, v_a_3814_, v_a_3815_, v_a_3816_);
v___y_3927_ = _res.v0;
v___y_3928_ = _res.v1;
}
if (v___y_3928_ == 0)
{
lean_dec(v___y_3927_);
v___y_3859_ = v___y_3916_;
v___y_3860_ = v___x_3920_;
v_a_3861_ = v_a_3922_;
goto v___jp_3858_;
}
else
{
lean_dec(v_a_3922_);
v___y_3869_ = v___y_3916_;
v___y_3870_ = v___x_3920_;
v_a_3871_ = v___y_3927_;
goto v___jp_3868_;
}
}
}
else
{
lean_object* v_a_3929_; 
v_a_3929_ = lean_ctor_get(v___x_3921_, 0);
lean_inc(v_a_3929_);
lean_dec_ref_known(v___x_3921_, 1);
v___y_3869_ = v___y_3916_;
v___y_3870_ = v___x_3920_;
v_a_3871_ = v_a_3929_;
goto v___jp_3868_;
}
}
else
{
lean_object* v___x_3930_; lean_object* v___x_3931_; 
v___x_3930_ = lean_io_get_num_heartbeats();
lean_inc(v_a_3816_);
lean_inc_ref(v_a_3815_);
lean_inc(v_a_3814_);
lean_inc_ref(v_a_3813_);
v___x_3931_ = lean_apply_5(v_k_3812_, v_a_3813_, v_a_3814_, v_a_3815_, v_a_3816_, lean_box(0));
if (lean_ptr_tag(v___x_3931_) == 0)
{
lean_object* v_a_3932_; lean_object* v___x_3933_; lean_object* v___x_3934_; uint8_t v___x_3935_; 
v_a_3932_ = lean_ctor_get(v___x_3931_, 0);
lean_inc(v_a_3932_);
lean_dec_ref_known(v___x_3931_, 1);
v___x_3933_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__31));
v___x_3934_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__32);
v___x_3935_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3822_, v_options_3819_, v___x_3934_);
if (v___x_3935_ == 0)
{
v___y_3894_ = v___x_3930_;
v___y_3895_ = v___y_3916_;
v_a_3896_ = v_a_3932_;
goto v___jp_3893_;
}
else
{
lean_object* v___x_3936_; lean_object* v___y_3937_; uint8_t v___y_3938_; 
lean_inc(v_a_3932_);
v___x_3936_ = l_Lean_MessageData_ofExpr(v_a_3932_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppM_spec__1_spec__2(v___x_3933_, v___x_3936_, v_a_3813_, v_a_3814_, v_a_3815_, v_a_3816_);
v___y_3937_ = _res.v0;
v___y_3938_ = _res.v1;
}
if (v___y_3938_ == 0)
{
lean_dec(v___y_3937_);
v___y_3894_ = v___x_3930_;
v___y_3895_ = v___y_3916_;
v_a_3896_ = v_a_3932_;
goto v___jp_3893_;
}
else
{
lean_dec(v_a_3932_);
v___y_3904_ = v___y_3916_;
v___y_3905_ = v___x_3930_;
v_a_3906_ = v___y_3937_;
goto v___jp_3903_;
}
}
}
else
{
lean_object* v_a_3939_; 
v_a_3939_ = lean_ctor_get(v___x_3931_, 0);
lean_inc(v_a_3939_);
lean_dec_ref_known(v___x_3931_, 1);
v___y_3904_ = v___y_3916_;
v___y_3905_ = v___x_3930_;
v_a_3906_ = v_a_3939_;
goto v___jp_3903_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_x27_spec__0___boxed(lean_object* v_f_3960_, lean_object* v_xs_3961_, lean_object* v_k_3962_, lean_object* v_a_3963_, lean_object* v_a_3964_, lean_object* v_a_3965_, lean_object* v_a_3966_, lean_object* v_a_3967_){
_start:
{
lean_object* v_res_3968_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_x27_spec__0(v_f_3960_, v_xs_3961_, v_k_3962_, v_a_3963_, v_a_3964_, v_a_3965_, v_a_3966_);
v_res_3968_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3968_, 0, _res.v0);
}
lean_dec(v_a_3966_);
lean_dec_ref(v_a_3965_);
lean_dec(v_a_3964_);
lean_dec_ref(v_a_3963_);
return v_res_3968_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAppOptM_x27(lean_object* v_f_3969_, lean_object* v_xs_3970_, lean_object* v_a_3971_, lean_object* v_a_3972_, lean_object* v_a_3973_, lean_object* v_a_3974_){
_start:
{
lean_object* v___x_3976_; 
lean_inc_ref(v_f_3969_);
v___x_3976_ = lean_infer_type(v_f_3969_, v_a_3971_, v_a_3972_, v_a_3973_, v_a_3974_);
if (lean_ptr_tag(v___x_3976_) == 0)
{
lean_object* v_a_3977_; lean_object* v___x_3978_; lean_object* v___x_3979_; lean_object* v___x_3980_; uint8_t v___x_3981_; lean_object* v___x_3982_; lean_object* v___x_3983_; 
v_a_3977_ = lean_ctor_get(v___x_3976_, 0);
lean_inc(v_a_3977_);
lean_dec_ref_known(v___x_3976_, 1);
v___x_3978_ = lean_unsigned_to_nat(0u);
v___x_3979_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__12));
lean_inc_ref(v_xs_3970_);
lean_inc_ref(v_f_3969_);
v___x_3980_ = lean_alloc_closure((void*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAppOptMAux___boxed), 12, 7);
lean_closure_set(v___x_3980_, 0, v_f_3969_);
lean_closure_set(v___x_3980_, 1, v_xs_3970_);
lean_closure_set(v___x_3980_, 2, v___x_3978_);
lean_closure_set(v___x_3980_, 3, v___x_3979_);
lean_closure_set(v___x_3980_, 4, v___x_3978_);
lean_closure_set(v___x_3980_, 5, v___x_3979_);
lean_closure_set(v___x_3980_, 6, v_a_3977_);
v___x_3981_ = 0;
v___x_3982_ = lean_box(v___x_3981_);
v___x_3983_ = lean_alloc_closure((void*)(l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkAppM_spec__0___boxed), 8, 3);
lean_closure_set(v___x_3983_, 0, lean_box(0));
lean_closure_set(v___x_3983_, 1, v___x_3980_);
lean_closure_set(v___x_3983_, 2, v___x_3982_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___at___00Lean_Meta_mkAppOptM_x27_spec__0(v_f_3969_, v_xs_3970_, v___x_3983_, v_a_3971_, v_a_3972_, v_a_3973_, v_a_3974_);
}
else
{
lean_dec_ref(v_xs_3970_);
lean_dec_ref(v_f_3969_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3976_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3976_);
lean_dec_ref(v___x_3976_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAppOptM_x27___boxed(lean_object* v_f_3986_, lean_object* v_xs_3987_, lean_object* v_a_3988_, lean_object* v_a_3989_, lean_object* v_a_3990_, lean_object* v_a_3991_, lean_object* v_a_3992_){
_start:
{
lean_object* v_res_3993_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkAppOptM_x27(v_f_3986_, v_xs_3987_, v_a_3988_, v_a_3989_, v_a_3990_, v_a_3991_);
v_res_3993_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3993_, 0, _res.v0);
}
lean_dec(v_a_3991_);
lean_dec_ref(v_a_3990_);
lean_dec(v_a_3989_);
lean_dec_ref(v_a_3988_);
return v_res_3993_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEqNDRec(lean_object* v_motive_4003_, lean_object* v_h1_4004_, lean_object* v_h2_4005_, lean_object* v_a_4006_, lean_object* v_a_4007_, lean_object* v_a_4008_, lean_object* v_a_4009_){
_start:
{
lean_object* v___y_4012_; lean_object* v___y_4013_; lean_object* v___y_4014_; lean_object* v___y_4015_; lean_object* v___x_4022_; uint8_t v___x_4023_; 
v___x_4022_ = ((lean_object*)(l_Lean_Meta_mkEqRefl___closed__1));
v___x_4023_ = l_Lean_Expr_isAppOf(v_h2_4005_, v___x_4022_);
if (v___x_4023_ == 0)
{
lean_object* v___y_4024_; uint8_t v___y_4025_; 
lean_inc_ref(v_h2_4005_);
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_infer(v_h2_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_);
v___y_4024_ = _res.v0;
v___y_4025_ = _res.v1;
}
if (v___y_4025_ == 0)
{
lean_object* v___x_4026_; lean_object* v___x_4027_; uint8_t v___x_4028_; 
v___x_4026_ = ((lean_object*)(l_Lean_Meta_mkEq___closed__1));
v___x_4027_ = lean_unsigned_to_nat(3u);
v___x_4028_ = l_Lean_Expr_isAppOfArity(v___y_4024_, v___x_4026_, v___x_4027_);
if (v___x_4028_ == 0)
{
lean_object* v___x_4029_; lean_object* v___x_4030_; lean_object* v___x_4031_; lean_object* v___x_4032_; 
lean_dec_ref(v_h1_4004_);
lean_dec_ref(v_motive_4003_);
v___x_4029_ = ((lean_object*)(l_Lean_Meta_mkEqNDRec___closed__1));
v___x_4030_ = ((lean_object*)(l_Lean_Meta_mkEqSymm___closed__4));
v___x_4031_ = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg(v_h2_4005_, v___y_4024_);
v___x_4032_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4032_, 0, v___x_4030_);
lean_ctor_set(v___x_4032_, 1, v___x_4031_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v___x_4029_, v___x_4032_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_);
}
else
{
lean_object* v___x_4035_; lean_object* v___x_4036_; lean_object* v___x_4037_; lean_object* v___x_4038_; lean_object* v___x_4039_; lean_object* v___y_4040_; uint8_t v___y_4041_; 
v___x_4035_ = l_Lean_Expr_appFn_x21(v___y_4024_);
v___x_4036_ = l_Lean_Expr_appFn_x21(v___x_4035_);
v___x_4037_ = l_Lean_Expr_appArg_x21(v___x_4036_);
lean_dec_ref(v___x_4036_);
v___x_4038_ = l_Lean_Expr_appArg_x21(v___x_4035_);
lean_dec_ref(v___x_4035_);
v___x_4039_ = l_Lean_Expr_appArg_x21(v___y_4024_);
lean_dec(v___y_4024_);
lean_inc_ref(v___x_4037_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___x_4037_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_);
v___y_4040_ = _res.v0;
v___y_4041_ = _res.v1;
}
if (v___y_4041_ == 0)
{
lean_object* v___y_4042_; uint8_t v___y_4043_; 
lean_inc_ref(v_motive_4003_);
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_infer(v_motive_4003_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_);
v___y_4042_ = _res.v0;
v___y_4043_ = _res.v1;
}
if (v___y_4043_ == 0)
{
if (lean_obj_tag(v___y_4042_) == 7)
{
lean_object* v_body_4044_; 
v_body_4044_ = lean_ctor_get(v___y_4042_, 2);
lean_inc_ref(v_body_4044_);
lean_dec_ref_known(v___y_4042_, 3);
if (lean_ptr_tag(v_body_4044_) == 3)
{
lean_object* v_u_4045_; lean_object* v___x_4046_; lean_object* v___x_4047_; lean_object* v___x_4048_; lean_object* v___x_4049_; lean_object* v___x_4050_; lean_object* v___x_4051_; lean_object* v___x_4052_; lean_object* v___x_4053_; lean_object* v___x_4054_; lean_object* v___x_4055_; lean_object* v___x_4056_; lean_object* v___x_4057_; lean_object* v___x_4058_; lean_object* v___x_4059_; uint8_t v_tag_4060_; 
v_u_4045_ = lean_ctor_get(v_body_4044_, 0);
lean_inc(v_u_4045_);
lean_dec_ref_known(v_body_4044_, 1);
v___x_4046_ = ((lean_object*)(l_Lean_Meta_mkEqNDRec___closed__1));
v___x_4047_ = lean_box(0);
v___x_4048_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4048_, 0, v___y_4040_);
lean_ctor_set(v___x_4048_, 1, v___x_4047_);
v___x_4049_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4049_, 0, v_u_4045_);
lean_ctor_set(v___x_4049_, 1, v___x_4048_);
v___x_4050_ = l_Lean_mkConst(v___x_4046_, v___x_4049_);
v___x_4051_ = lean_unsigned_to_nat(6u);
v___x_4052_ = lean_mk_empty_array_with_capacity(v___x_4051_);
v___x_4053_ = lean_array_push(v___x_4052_, v___x_4037_);
v___x_4054_ = lean_array_push(v___x_4053_, v___x_4038_);
v___x_4055_ = lean_array_push(v___x_4054_, v_motive_4003_);
v___x_4056_ = lean_array_push(v___x_4055_, v_h1_4004_);
v___x_4057_ = lean_array_push(v___x_4056_, v___x_4039_);
v___x_4058_ = lean_array_push(v___x_4057_, v_h2_4005_);
v___x_4059_ = l_Lean_mkAppN(v___x_4050_, v___x_4058_);
lean_dec_ref(v___x_4058_);
v_tag_4060_ = 0;
struct lean_results_1 _res = {v___x_4059_, v_tag_4060_};
return _res;
}
else
{
lean_dec_ref(v_body_4044_);
lean_dec(v___y_4040_);
lean_dec_ref(v___x_4039_);
lean_dec_ref(v___x_4038_);
lean_dec_ref(v___x_4037_);
lean_dec_ref(v_h2_4005_);
lean_dec_ref(v_h1_4004_);
v___y_4012_ = v_a_4006_;
v___y_4013_ = v_a_4007_;
v___y_4014_ = v_a_4008_;
v___y_4015_ = v_a_4009_;
goto v___jp_4011_;
}
}
else
{
lean_dec(v___y_4042_);
lean_dec(v___y_4040_);
lean_dec_ref(v___x_4039_);
lean_dec_ref(v___x_4038_);
lean_dec_ref(v___x_4037_);
lean_dec_ref(v_h2_4005_);
lean_dec_ref(v_h1_4004_);
v___y_4012_ = v_a_4006_;
v___y_4013_ = v_a_4007_;
v___y_4014_ = v_a_4008_;
v___y_4015_ = v_a_4009_;
goto v___jp_4011_;
}
}
else
{
lean_dec(v___y_4040_);
lean_dec_ref(v___x_4039_);
lean_dec_ref(v___x_4038_);
lean_dec_ref(v___x_4037_);
lean_dec_ref(v_h2_4005_);
lean_dec_ref(v_h1_4004_);
lean_dec_ref(v_motive_4003_);
struct lean_results_1 _res = {v___y_4042_, v___y_4043_};
return _res;
}
}
else
{
uint8_t v_tag_4061_; 
lean_dec_ref(v___x_4039_);
lean_dec_ref(v___x_4038_);
lean_dec_ref(v___x_4037_);
lean_dec_ref(v_h2_4005_);
lean_dec_ref(v_h1_4004_);
lean_dec_ref(v_motive_4003_);
v_tag_4061_ = 1;
struct lean_results_1 _res = {v___y_4040_, v_tag_4061_};
return _res;
}
}
}
else
{
lean_dec_ref(v_h2_4005_);
lean_dec_ref(v_h1_4004_);
lean_dec_ref(v_motive_4003_);
struct lean_results_1 _res = {v___y_4024_, v___y_4025_};
return _res;
}
}
else
{
uint8_t v_tag_4062_; 
lean_dec_ref(v_h2_4005_);
lean_dec_ref(v_motive_4003_);
v_tag_4062_ = 0;
struct lean_results_1 _res = {v_h1_4004_, v_tag_4062_};
return _res;
}
v___jp_4011_:
{
lean_object* v___x_4016_; lean_object* v___x_4017_; lean_object* v___x_4018_; lean_object* v___x_4019_; 
v___x_4016_ = ((lean_object*)(l_Lean_Meta_mkEqNDRec___closed__1));
v___x_4017_ = ((lean_object*)(l_Lean_Meta_mkEqNDRec___closed__4));
v___x_4018_ = l_Lean_indentExpr(v_motive_4003_);
v___x_4019_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4019_, 0, v___x_4017_);
lean_ctor_set(v___x_4019_, 1, v___x_4018_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v___x_4016_, v___x_4019_, v___y_4012_, v___y_4013_, v___y_4014_, v___y_4015_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqNDRec___boxed(lean_object* v_motive_4063_, lean_object* v_h1_4064_, lean_object* v_h2_4065_, lean_object* v_a_4066_, lean_object* v_a_4067_, lean_object* v_a_4068_, lean_object* v_a_4069_, lean_object* v_a_4070_){
_start:
{
lean_object* v_res_4071_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqNDRec(v_motive_4063_, v_h1_4064_, v_h2_4065_, v_a_4066_, v_a_4067_, v_a_4068_, v_a_4069_);
v_res_4071_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4071_, 0, _res.v0);
}
lean_dec(v_a_4069_);
lean_dec_ref(v_a_4068_);
lean_dec(v_a_4067_);
lean_dec_ref(v_a_4066_);
return v_res_4071_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEqRec(lean_object* v_motive_4076_, lean_object* v_h1_4077_, lean_object* v_h2_4078_, lean_object* v_a_4079_, lean_object* v_a_4080_, lean_object* v_a_4081_, lean_object* v_a_4082_){
_start:
{
lean_object* v___y_4085_; lean_object* v___y_4086_; lean_object* v___y_4087_; lean_object* v___y_4088_; lean_object* v___x_4095_; uint8_t v___x_4096_; 
v___x_4095_ = ((lean_object*)(l_Lean_Meta_mkEqRefl___closed__1));
v___x_4096_ = l_Lean_Expr_isAppOf(v_h2_4078_, v___x_4095_);
if (v___x_4096_ == 0)
{
lean_object* v___y_4097_; uint8_t v___y_4098_; 
lean_inc_ref(v_h2_4078_);
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_infer(v_h2_4078_, v_a_4079_, v_a_4080_, v_a_4081_, v_a_4082_);
v___y_4097_ = _res.v0;
v___y_4098_ = _res.v1;
}
if (v___y_4098_ == 0)
{
lean_object* v___x_4099_; lean_object* v___x_4100_; uint8_t v___x_4101_; 
v___x_4099_ = ((lean_object*)(l_Lean_Meta_mkEq___closed__1));
v___x_4100_ = lean_unsigned_to_nat(3u);
v___x_4101_ = l_Lean_Expr_isAppOfArity(v___y_4097_, v___x_4099_, v___x_4100_);
if (v___x_4101_ == 0)
{
lean_object* v___x_4102_; lean_object* v___x_4103_; lean_object* v___x_4104_; lean_object* v___x_4105_; 
lean_dec(v___y_4097_);
lean_dec_ref(v_h1_4077_);
lean_dec_ref(v_motive_4076_);
v___x_4102_ = ((lean_object*)(l_Lean_Meta_mkEqRec___closed__1));
v___x_4103_ = ((lean_object*)(l_Lean_Meta_mkEqSymm___closed__4));
v___x_4104_ = l_Lean_indentExpr(v_h2_4078_);
v___x_4105_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4105_, 0, v___x_4103_);
lean_ctor_set(v___x_4105_, 1, v___x_4104_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v___x_4102_, v___x_4105_, v_a_4079_, v_a_4080_, v_a_4081_, v_a_4082_);
}
else
{
lean_object* v___x_4108_; lean_object* v___x_4109_; lean_object* v___x_4110_; lean_object* v___x_4111_; lean_object* v___x_4112_; lean_object* v___y_4113_; uint8_t v___y_4114_; 
v___x_4108_ = l_Lean_Expr_appFn_x21(v___y_4097_);
v___x_4109_ = l_Lean_Expr_appFn_x21(v___x_4108_);
v___x_4110_ = l_Lean_Expr_appArg_x21(v___x_4109_);
lean_dec_ref(v___x_4109_);
v___x_4111_ = l_Lean_Expr_appArg_x21(v___x_4108_);
lean_dec_ref(v___x_4108_);
v___x_4112_ = l_Lean_Expr_appArg_x21(v___y_4097_);
lean_dec(v___y_4097_);
lean_inc_ref(v___x_4110_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___x_4110_, v_a_4079_, v_a_4080_, v_a_4081_, v_a_4082_);
v___y_4113_ = _res.v0;
v___y_4114_ = _res.v1;
}
if (v___y_4114_ == 0)
{
lean_object* v___y_4115_; uint8_t v___y_4116_; 
lean_inc_ref(v_motive_4076_);
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_infer(v_motive_4076_, v_a_4079_, v_a_4080_, v_a_4081_, v_a_4082_);
v___y_4115_ = _res.v0;
v___y_4116_ = _res.v1;
}
if (v___y_4116_ == 0)
{
if (lean_obj_tag(v___y_4115_) == 7)
{
lean_object* v_body_4117_; 
v_body_4117_ = lean_ctor_get(v___y_4115_, 2);
lean_inc_ref(v_body_4117_);
lean_dec_ref_known(v___y_4115_, 3);
if (lean_ptr_tag(v_body_4117_) == 7)
{
lean_object* v_body_4118_; 
v_body_4118_ = lean_ctor_get(v_body_4117_, 2);
lean_inc_ref(v_body_4118_);
lean_dec_ref_known(v_body_4117_, 3);
if (lean_ptr_tag(v_body_4118_) == 3)
{
lean_object* v_u_4119_; lean_object* v___x_4120_; lean_object* v___x_4121_; lean_object* v___x_4122_; lean_object* v___x_4123_; lean_object* v___x_4124_; lean_object* v___x_4125_; lean_object* v___x_4126_; lean_object* v___x_4127_; lean_object* v___x_4128_; lean_object* v___x_4129_; lean_object* v___x_4130_; lean_object* v___x_4131_; lean_object* v___x_4132_; lean_object* v___x_4133_; uint8_t v_tag_4134_; 
v_u_4119_ = lean_ctor_get(v_body_4118_, 0);
lean_inc(v_u_4119_);
lean_dec_ref_known(v_body_4118_, 1);
v___x_4120_ = ((lean_object*)(l_Lean_Meta_mkEqRec___closed__1));
v___x_4121_ = lean_box(0);
v___x_4122_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4122_, 0, v___y_4113_);
lean_ctor_set(v___x_4122_, 1, v___x_4121_);
v___x_4123_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4123_, 0, v_u_4119_);
lean_ctor_set(v___x_4123_, 1, v___x_4122_);
v___x_4124_ = l_Lean_mkConst(v___x_4120_, v___x_4123_);
v___x_4125_ = lean_unsigned_to_nat(6u);
v___x_4126_ = lean_mk_empty_array_with_capacity(v___x_4125_);
v___x_4127_ = lean_array_push(v___x_4126_, v___x_4110_);
v___x_4128_ = lean_array_push(v___x_4127_, v___x_4111_);
v___x_4129_ = lean_array_push(v___x_4128_, v_motive_4076_);
v___x_4130_ = lean_array_push(v___x_4129_, v_h1_4077_);
v___x_4131_ = lean_array_push(v___x_4130_, v___x_4112_);
v___x_4132_ = lean_array_push(v___x_4131_, v_h2_4078_);
v___x_4133_ = l_Lean_mkAppN(v___x_4124_, v___x_4132_);
lean_dec_ref(v___x_4132_);
v_tag_4134_ = 0;
struct lean_results_1 _res = {v___x_4133_, v_tag_4134_};
return _res;
}
else
{
lean_dec_ref(v_body_4118_);
lean_dec(v___y_4113_);
lean_dec_ref(v___x_4112_);
lean_dec_ref(v___x_4111_);
lean_dec_ref(v___x_4110_);
lean_dec_ref(v_h2_4078_);
lean_dec_ref(v_h1_4077_);
v___y_4085_ = v_a_4079_;
v___y_4086_ = v_a_4080_;
v___y_4087_ = v_a_4081_;
v___y_4088_ = v_a_4082_;
goto v___jp_4084_;
}
}
else
{
lean_dec_ref(v_body_4117_);
lean_dec(v___y_4113_);
lean_dec_ref(v___x_4112_);
lean_dec_ref(v___x_4111_);
lean_dec_ref(v___x_4110_);
lean_dec_ref(v_h2_4078_);
lean_dec_ref(v_h1_4077_);
v___y_4085_ = v_a_4079_;
v___y_4086_ = v_a_4080_;
v___y_4087_ = v_a_4081_;
v___y_4088_ = v_a_4082_;
goto v___jp_4084_;
}
}
else
{
lean_dec(v___y_4115_);
lean_dec(v___y_4113_);
lean_dec_ref(v___x_4112_);
lean_dec_ref(v___x_4111_);
lean_dec_ref(v___x_4110_);
lean_dec_ref(v_h2_4078_);
lean_dec_ref(v_h1_4077_);
v___y_4085_ = v_a_4079_;
v___y_4086_ = v_a_4080_;
v___y_4087_ = v_a_4081_;
v___y_4088_ = v_a_4082_;
goto v___jp_4084_;
}
}
else
{
lean_dec(v___y_4113_);
lean_dec_ref(v___x_4112_);
lean_dec_ref(v___x_4111_);
lean_dec_ref(v___x_4110_);
lean_dec_ref(v_h2_4078_);
lean_dec_ref(v_h1_4077_);
lean_dec_ref(v_motive_4076_);
struct lean_results_1 _res = {v___y_4115_, v___y_4116_};
return _res;
}
}
else
{
uint8_t v_tag_4135_; 
lean_dec_ref(v___x_4112_);
lean_dec_ref(v___x_4111_);
lean_dec_ref(v___x_4110_);
lean_dec_ref(v_h2_4078_);
lean_dec_ref(v_h1_4077_);
lean_dec_ref(v_motive_4076_);
v_tag_4135_ = 1;
struct lean_results_1 _res = {v___y_4113_, v_tag_4135_};
return _res;
}
}
}
else
{
lean_dec_ref(v_h2_4078_);
lean_dec_ref(v_h1_4077_);
lean_dec_ref(v_motive_4076_);
struct lean_results_1 _res = {v___y_4097_, v___y_4098_};
return _res;
}
}
else
{
uint8_t v_tag_4136_; 
lean_dec_ref(v_h2_4078_);
lean_dec_ref(v_motive_4076_);
v_tag_4136_ = 0;
struct lean_results_1 _res = {v_h1_4077_, v_tag_4136_};
return _res;
}
v___jp_4084_:
{
lean_object* v___x_4089_; lean_object* v___x_4090_; lean_object* v___x_4091_; lean_object* v___x_4092_; 
v___x_4089_ = ((lean_object*)(l_Lean_Meta_mkEqRec___closed__1));
v___x_4090_ = ((lean_object*)(l_Lean_Meta_mkEqNDRec___closed__4));
v___x_4091_ = l_Lean_indentExpr(v_motive_4076_);
v___x_4092_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4092_, 0, v___x_4090_);
lean_ctor_set(v___x_4092_, 1, v___x_4091_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v___x_4089_, v___x_4092_, v___y_4085_, v___y_4086_, v___y_4087_, v___y_4088_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqRec___boxed(lean_object* v_motive_4137_, lean_object* v_h1_4138_, lean_object* v_h2_4139_, lean_object* v_a_4140_, lean_object* v_a_4141_, lean_object* v_a_4142_, lean_object* v_a_4143_, lean_object* v_a_4144_){
_start:
{
lean_object* v_res_4145_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRec(v_motive_4137_, v_h1_4138_, v_h2_4139_, v_a_4140_, v_a_4141_, v_a_4142_, v_a_4143_);
v_res_4145_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4145_, 0, _res.v0);
}
lean_dec(v_a_4143_);
lean_dec_ref(v_a_4142_);
lean_dec(v_a_4141_);
lean_dec_ref(v_a_4140_);
return v_res_4145_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEqMPCore(lean_object* v_00_u03b1_4150_, lean_object* v_00_u03b2_4151_, lean_object* v_h_4152_, lean_object* v_a_4153_, lean_object* v_a_4154_, lean_object* v_a_4155_, lean_object* v_a_4156_, lean_object* v_a_4157_){
_start:
{
lean_object* v___y_4159_; uint8_t v___y_4160_; 
lean_inc_ref(v_00_u03b1_4150_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_00_u03b1_4150_, v_a_4154_, v_a_4155_, v_a_4156_, v_a_4157_);
v___y_4159_ = _res.v0;
v___y_4160_ = _res.v1;
}
if (v___y_4160_ == 0)
{
lean_object* v___x_4161_; lean_object* v___x_4162_; lean_object* v___x_4163_; lean_object* v___x_4164_; lean_object* v___x_4165_; uint8_t v_tag_4166_; 
v___x_4161_ = ((lean_object*)(l_Lean_Meta_mkEqMPCore___closed__1));
v___x_4162_ = lean_box(0);
v___x_4163_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4163_, 0, v___y_4159_);
lean_ctor_set(v___x_4163_, 1, v___x_4162_);
v___x_4164_ = l_Lean_mkConst(v___x_4161_, v___x_4163_);
v___x_4165_ = l_Lean_mkApp4(v___x_4164_, v_00_u03b1_4150_, v_00_u03b2_4151_, v_h_4152_, v_a_4153_);
v_tag_4166_ = 0;
struct lean_results_1 _res = {v___x_4165_, v_tag_4166_};
return _res;
}
else
{
uint8_t v_tag_4167_; 
lean_dec_ref(v_a_4153_);
lean_dec_ref(v_h_4152_);
lean_dec_ref(v_00_u03b2_4151_);
lean_dec_ref(v_00_u03b1_4150_);
v_tag_4167_ = 1;
struct lean_results_1 _res = {v___y_4159_, v_tag_4167_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqMPCore___boxed(lean_object* v_00_u03b1_4168_, lean_object* v_00_u03b2_4169_, lean_object* v_h_4170_, lean_object* v_a_4171_, lean_object* v_a_4172_, lean_object* v_a_4173_, lean_object* v_a_4174_, lean_object* v_a_4175_, lean_object* v_a_4176_){
_start:
{
lean_object* v_res_4177_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqMPCore(v_00_u03b1_4168_, v_00_u03b2_4169_, v_h_4170_, v_a_4171_, v_a_4172_, v_a_4173_, v_a_4174_, v_a_4175_);
v_res_4177_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4177_, 0, _res.v0);
}
lean_dec(v_a_4175_);
lean_dec_ref(v_a_4174_);
lean_dec(v_a_4173_);
lean_dec_ref(v_a_4172_);
return v_res_4177_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEqMP(lean_object* v_eqProof_4178_, lean_object* v_pr_4179_, lean_object* v_a_4180_, lean_object* v_a_4181_, lean_object* v_a_4182_, lean_object* v_a_4183_){
_start:
{
lean_object* v___y_4185_; uint8_t v___y_4186_; 
lean_inc_ref(v_eqProof_4178_);
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_infer(v_eqProof_4178_, v_a_4180_, v_a_4181_, v_a_4182_, v_a_4183_);
v___y_4185_ = _res.v0;
v___y_4186_ = _res.v1;
}
if (v___y_4186_ == 0)
{
lean_object* v___x_4187_; lean_object* v___x_4188_; uint8_t v___x_4189_; 
v___x_4187_ = ((lean_object*)(l_Lean_Meta_mkEq___closed__1));
v___x_4188_ = lean_unsigned_to_nat(3u);
v___x_4189_ = l_Lean_Expr_isAppOfArity(v___y_4185_, v___x_4187_, v___x_4188_);
if (v___x_4189_ == 0)
{
lean_object* v___x_4190_; lean_object* v___x_4191_; lean_object* v___x_4192_; lean_object* v___x_4193_; 
lean_dec_ref(v_pr_4179_);
v___x_4190_ = ((lean_object*)(l_Lean_Meta_mkEqMPCore___closed__1));
v___x_4191_ = ((lean_object*)(l_Lean_Meta_mkEqSymm___closed__4));
v___x_4192_ = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg(v_eqProof_4178_, v___y_4185_);
v___x_4193_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4193_, 0, v___x_4191_);
lean_ctor_set(v___x_4193_, 1, v___x_4192_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v___x_4190_, v___x_4193_, v_a_4180_, v_a_4181_, v_a_4182_, v_a_4183_);
}
else
{
lean_object* v___x_4196_; lean_object* v___x_4197_; lean_object* v___x_4198_; 
v___x_4196_ = l_Lean_Expr_appFn_x21(v___y_4185_);
v___x_4197_ = l_Lean_Expr_appArg_x21(v___x_4196_);
lean_dec_ref(v___x_4196_);
v___x_4198_ = l_Lean_Expr_appArg_x21(v___y_4185_);
lean_dec(v___y_4185_);
return l_Lean_Meta_mkEqMPCore(v___x_4197_, v___x_4198_, v_eqProof_4178_, v_pr_4179_, v_a_4180_, v_a_4181_, v_a_4182_, v_a_4183_);
}
}
else
{
lean_dec_ref(v_pr_4179_);
lean_dec_ref(v_eqProof_4178_);
struct lean_results_1 _res = {v___y_4185_, v___y_4186_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqMP___boxed(lean_object* v_eqProof_4201_, lean_object* v_pr_4202_, lean_object* v_a_4203_, lean_object* v_a_4204_, lean_object* v_a_4205_, lean_object* v_a_4206_, lean_object* v_a_4207_){
_start:
{
lean_object* v_res_4208_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqMP(v_eqProof_4201_, v_pr_4202_, v_a_4203_, v_a_4204_, v_a_4205_, v_a_4206_);
v_res_4208_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4208_, 0, _res.v0);
}
lean_dec(v_a_4206_);
lean_dec_ref(v_a_4205_);
lean_dec(v_a_4204_);
lean_dec_ref(v_a_4203_);
return v_res_4208_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEqMPR(lean_object* v_eqProof_4213_, lean_object* v_pr_4214_, lean_object* v_a_4215_, lean_object* v_a_4216_, lean_object* v_a_4217_, lean_object* v_a_4218_){
_start:
{
lean_object* v___x_4220_; lean_object* v___x_4221_; lean_object* v___x_4222_; lean_object* v___x_4223_; lean_object* v___x_4224_; 
v___x_4220_ = ((lean_object*)(l_Lean_Meta_mkEqMPR___closed__1));
v___x_4221_ = lean_unsigned_to_nat(2u);
v___x_4222_ = lean_mk_empty_array_with_capacity(v___x_4221_);
v___x_4223_ = lean_array_push(v___x_4222_, v_eqProof_4213_);
v___x_4224_ = lean_array_push(v___x_4223_, v_pr_4214_);
return l_Lean_Meta_mkAppM(v___x_4220_, v___x_4224_, v_a_4215_, v_a_4216_, v_a_4217_, v_a_4218_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqMPR___boxed(lean_object* v_eqProof_4227_, lean_object* v_pr_4228_, lean_object* v_a_4229_, lean_object* v_a_4230_, lean_object* v_a_4231_, lean_object* v_a_4232_, lean_object* v_a_4233_){
_start:
{
lean_object* v_res_4234_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqMPR(v_eqProof_4227_, v_pr_4228_, v_a_4229_, v_a_4230_, v_a_4231_, v_a_4232_);
v_res_4234_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4234_, 0, _res.v0);
}
lean_dec(v_a_4232_);
lean_dec_ref(v_a_4231_);
lean_dec(v_a_4230_);
lean_dec_ref(v_a_4229_);
return v_res_4234_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_mkNoConfusion_spec__0(lean_object* v_msg_4235_, lean_object* v___y_4236_, lean_object* v___y_4237_, lean_object* v___y_4238_, lean_object* v___y_4239_){
_start:
{
lean_object* v___f_4241_; lean_object* v___x_11973__overap_4242_; lean_object* v___x_4243_; 
v___f_4241_ = ((lean_object*)(l_panic___at___00Lean_Meta_congrArg_x3f_spec__0___closed__0));
v___x_11973__overap_4242_ = lean_panic_fn_borrowed(v___f_4241_, v_msg_4235_);
lean_inc(v___y_4239_);
lean_inc_ref(v___y_4238_);
lean_inc(v___y_4237_);
lean_inc_ref(v___y_4236_);
v___x_4243_ = lean_apply_5(v___x_11973__overap_4242_, v___y_4236_, v___y_4237_, v___y_4238_, v___y_4239_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4243_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4243_);
lean_dec_ref(v___x_4243_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_mkNoConfusion_spec__0___boxed(lean_object* v_msg_4244_, lean_object* v___y_4245_, lean_object* v___y_4246_, lean_object* v___y_4247_, lean_object* v___y_4248_, lean_object* v___y_4249_){
_start:
{
lean_object* v_res_4250_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_mkNoConfusion_spec__0(v_msg_4244_, v___y_4245_, v___y_4246_, v___y_4247_, v___y_4248_);
v_res_4250_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4250_, 0, _res.v0);
}
lean_dec(v___y_4248_);
lean_dec_ref(v___y_4247_);
lean_dec(v___y_4246_);
lean_dec_ref(v___y_4245_);
return v_res_4250_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_hasConst___at___00Lean_Meta_mkNoConfusion_spec__2___redArg(lean_object* v_constName_4251_, uint8_t v_skipRealize_4252_, lean_object* v___y_4253_){
_start:
{
lean_object* v___x_4255_; lean_object* v_env_4256_; uint8_t v___x_4257_; uint8_t v_tag_4258_; lean_object* v___x_4259_; 
v___x_4255_ = lean_st_ref_get(v___y_4253_);
v_env_4256_ = lean_ctor_get(v___x_4255_, 0);
lean_inc_ref(v_env_4256_);
lean_dec(v___x_4255_);
v___x_4257_ = l_Lean_Environment_contains(v_env_4256_, v_constName_4251_, v_skipRealize_4252_);
lean_dec_ref(v_env_4256_);
v_tag_4258_ = 0;
v___x_4259_ = lean_box(v___x_4257_);
struct lean_results_1 _res = {v___x_4259_, v_tag_4258_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_Meta_mkNoConfusion_spec__2___redArg___boxed(lean_object* v_constName_4260_, lean_object* v_skipRealize_4261_, lean_object* v___y_4262_, lean_object* v___y_4263_){
_start:
{
uint8_t v_skipRealize_boxed_4264_; lean_object* v_res_4265_; 
v_skipRealize_boxed_4264_ = lean_unbox(v_skipRealize_4261_);
{
struct lean_results_1 _res = l_Lean_hasConst___at___00Lean_Meta_mkNoConfusion_spec__2___redArg(v_constName_4260_, v_skipRealize_boxed_4264_, v___y_4262_);
v_res_4265_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4265_, 0, _res.v0);
}
lean_dec(v___y_4262_);
lean_dec(v_constName_4260_);
return v_res_4265_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_hasConst___at___00Lean_Meta_mkNoConfusion_spec__2(lean_object* v_constName_4266_, uint8_t v_skipRealize_4267_, lean_object* v___y_4268_, lean_object* v___y_4269_, lean_object* v___y_4270_, lean_object* v___y_4271_){
_start:
{
return l_Lean_hasConst___at___00Lean_Meta_mkNoConfusion_spec__2___redArg(v_constName_4266_, v_skipRealize_4267_, v___y_4271_);
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_Meta_mkNoConfusion_spec__2___boxed(lean_object* v_constName_4275_, lean_object* v_skipRealize_4276_, lean_object* v___y_4277_, lean_object* v___y_4278_, lean_object* v___y_4279_, lean_object* v___y_4280_, lean_object* v___y_4281_){
_start:
{
uint8_t v_skipRealize_boxed_4282_; lean_object* v_res_4283_; 
v_skipRealize_boxed_4282_ = lean_unbox(v_skipRealize_4276_);
{
struct lean_results_1 _res = l_Lean_hasConst___at___00Lean_Meta_mkNoConfusion_spec__2(v_constName_4275_, v_skipRealize_boxed_4282_, v___y_4277_, v___y_4278_, v___y_4279_, v___y_4280_);
v_res_4283_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4283_, 0, _res.v0);
}
lean_dec(v___y_4280_);
lean_dec_ref(v___y_4279_);
lean_dec(v___y_4278_);
lean_dec_ref(v___y_4277_);
lean_dec(v_constName_4275_);
return v_res_4283_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkNoConfusion___lam__0(uint8_t v___x_4284_, uint8_t v___x_4285_, lean_object* v_P_4286_, lean_object* v___y_4287_, lean_object* v___y_4288_, lean_object* v___y_4289_, lean_object* v___y_4290_){
_start:
{
lean_object* v___x_4292_; lean_object* v___x_4293_; lean_object* v___x_4294_; uint8_t v___x_4295_; lean_object* v___y_4296_; uint8_t v___y_4297_; 
v___x_4292_ = lean_unsigned_to_nat(1u);
v___x_4293_ = lean_mk_empty_array_with_capacity(v___x_4292_);
lean_inc_ref(v_P_4286_);
v___x_4294_ = lean_array_push(v___x_4293_, v_P_4286_);
v___x_4295_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_4294_, v_P_4286_, v___x_4284_, v___x_4285_, v___x_4284_, v___x_4285_, v___x_4295_, v___y_4287_, v___y_4288_, v___y_4289_, v___y_4290_);
v___y_4296_ = _res.v0;
v___y_4297_ = _res.v1;
}
lean_dec_ref(v___x_4294_);
struct lean_results_1 _res = {v___y_4296_, v___y_4297_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkNoConfusion___lam__0___boxed(lean_object* v___x_4298_, lean_object* v___x_4299_, lean_object* v_P_4300_, lean_object* v___y_4301_, lean_object* v___y_4302_, lean_object* v___y_4303_, lean_object* v___y_4304_, lean_object* v___y_4305_){
_start:
{
uint8_t v___x_13159__boxed_4306_; uint8_t v___x_13160__boxed_4307_; lean_object* v_res_4308_; 
v___x_13159__boxed_4306_ = lean_unbox(v___x_4298_);
v___x_13160__boxed_4307_ = lean_unbox(v___x_4299_);
{
struct lean_results_1 _res = l_Lean_Meta_mkNoConfusion___lam__0(v___x_13159__boxed_4306_, v___x_13160__boxed_4307_, v_P_4300_, v___y_4301_, v___y_4302_, v___y_4303_, v___y_4304_);
v_res_4308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4308_, 0, _res.v0);
}
lean_dec(v___y_4304_);
lean_dec_ref(v___y_4303_);
lean_dec(v___y_4302_);
lean_dec_ref(v___y_4301_);
return v_res_4308_;
}
}
static lean_object* _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_4310_; lean_object* v___x_4311_; 
v___x_4310_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1___redArg___closed__0));
v___x_4311_ = l_Lean_stringToMessageData(v___x_4310_);
return v___x_4311_;
}
}
static lean_object* _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_4313_; lean_object* v___x_4314_; 
v___x_4313_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1___redArg___closed__2));
v___x_4314_ = l_Lean_stringToMessageData(v___x_4313_);
return v___x_4314_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1___redArg(lean_object* v_range_4315_, lean_object* v_b_4316_, lean_object* v_i_4317_, lean_object* v___y_4318_, lean_object* v___y_4319_, lean_object* v___y_4320_, lean_object* v___y_4321_){
_start:
{
lean_object* v_stop_4323_; lean_object* v_step_4324_; lean_object* v_a_4326_; uint8_t v___x_4330_; 
v_stop_4323_ = lean_ctor_get(v_range_4315_, 1);
v_step_4324_ = lean_ctor_get(v_range_4315_, 2);
v___x_4330_ = lean_nat_dec_lt(v_i_4317_, v_stop_4323_);
if (v___x_4330_ == 0)
{
uint8_t v_tag_4331_; 
lean_dec(v_i_4317_);
v_tag_4331_ = 0;
struct lean_results_1 _res = {v_b_4316_, v_tag_4331_};
return _res;
}
else
{
lean_object* v___x_4332_; 
lean_inc_ref(v_b_4316_);
v___x_4332_ = lean_infer_type(v_b_4316_, v___y_4318_, v___y_4319_, v___y_4320_, v___y_4321_);
if (lean_ptr_tag(v___x_4332_) == 0)
{
lean_object* v_a_4333_; lean_object* v___y_4334_; uint8_t v___y_4335_; 
v_a_4333_ = lean_ctor_get(v___x_4332_, 0);
lean_inc(v_a_4333_);
lean_dec_ref_known(v___x_4332_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_whnfForall(v_a_4333_, v___y_4318_, v___y_4319_, v___y_4320_, v___y_4321_);
v___y_4334_ = _res.v0;
v___y_4335_ = _res.v1;
}
if (v___y_4335_ == 0)
{
lean_object* v___x_4336_; lean_object* v___x_4337_; 
v___x_4336_ = l_Lean_Expr_bindingDomain_x21(v___y_4334_);
lean_dec(v___y_4334_);
v___x_4337_ = lean_whnf(v___x_4336_, v___y_4318_, v___y_4319_, v___y_4320_, v___y_4321_);
if (lean_ptr_tag(v___x_4337_) == 0)
{
lean_object* v_a_4338_; lean_object* v___x_4339_; lean_object* v___x_4340_; uint8_t v___x_4341_; 
v_a_4338_ = lean_ctor_get(v___x_4337_, 0);
lean_inc(v_a_4338_);
lean_dec_ref_known(v___x_4337_, 1);
v___x_4339_ = ((lean_object*)(l_Lean_Meta_mkHEq___closed__1));
v___x_4340_ = lean_unsigned_to_nat(4u);
v___x_4341_ = l_Lean_Expr_isAppOfArity(v_a_4338_, v___x_4339_, v___x_4340_);
if (v___x_4341_ == 0)
{
lean_object* v___x_4342_; lean_object* v___x_4343_; uint8_t v___x_4344_; 
v___x_4342_ = ((lean_object*)(l_Lean_Meta_mkEq___closed__1));
v___x_4343_ = lean_unsigned_to_nat(3u);
v___x_4344_ = l_Lean_Expr_isAppOfArity(v_a_4338_, v___x_4342_, v___x_4343_);
if (v___x_4344_ == 0)
{
lean_object* v___x_4345_; 
lean_dec(v_i_4317_);
v___x_4345_ = lean_infer_type(v_b_4316_, v___y_4318_, v___y_4319_, v___y_4320_, v___y_4321_);
if (lean_ptr_tag(v___x_4345_) == 0)
{
lean_object* v_a_4346_; lean_object* v___x_4347_; lean_object* v___x_4348_; lean_object* v___x_4349_; lean_object* v___x_4350_; lean_object* v___x_4351_; lean_object* v___x_4352_; lean_object* v___x_4353_; lean_object* v___x_4354_; lean_object* v___y_4355_; uint8_t v___y_4356_; uint8_t v_tag_4357_; 
v_a_4346_ = lean_ctor_get(v___x_4345_, 0);
lean_inc(v_a_4346_);
lean_dec_ref_known(v___x_4345_, 1);
v___x_4347_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1___redArg___closed__1, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1___redArg___closed__1_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1___redArg___closed__1);
v___x_4348_ = l_Lean_MessageData_ofExpr(v_a_4338_);
v___x_4349_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4349_, 0, v___x_4347_);
lean_ctor_set(v___x_4349_, 1, v___x_4348_);
v___x_4350_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1___redArg___closed__3, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1___redArg___closed__3_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1___redArg___closed__3);
v___x_4351_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4351_, 0, v___x_4349_);
lean_ctor_set(v___x_4351_, 1, v___x_4350_);
v___x_4352_ = lean_unsigned_to_nat(30u);
v___x_4353_ = l_Lean_inlineExpr(v_a_4346_, v___x_4352_);
v___x_4354_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4354_, 0, v___x_4351_);
lean_ctor_set(v___x_4354_, 1, v___x_4353_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException_spec__0___redArg(v___x_4354_, v___y_4318_, v___y_4319_, v___y_4320_, v___y_4321_);
v___y_4355_ = _res.v0;
v___y_4356_ = _res.v1;
}
v_tag_4357_ = 1;
struct lean_results_1 _res = {v___y_4355_, v_tag_4357_};
return _res;
}
else
{
lean_dec(v_a_4338_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4345_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4345_);
lean_dec_ref(v___x_4345_);
return _res;
}
}
else
{
lean_object* v___x_4358_; lean_object* v___x_4359_; lean_object* v___y_4360_; uint8_t v___y_4361_; 
v___x_4358_ = l_Lean_Expr_appFn_x21(v_a_4338_);
lean_dec(v_a_4338_);
v___x_4359_ = l_Lean_Expr_appArg_x21(v___x_4358_);
lean_dec_ref(v___x_4358_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v___x_4359_, v___y_4318_, v___y_4319_, v___y_4320_, v___y_4321_);
v___y_4360_ = _res.v0;
v___y_4361_ = _res.v1;
}
if (v___y_4361_ == 0)
{
lean_object* v___x_4362_; 
v___x_4362_ = l_Lean_Expr_app___override(v_b_4316_, v___y_4360_);
v_a_4326_ = v___x_4362_;
goto v___jp_4325_;
}
else
{
lean_dec(v_i_4317_);
lean_dec_ref(v_b_4316_);
struct lean_results_1 _res = {v___y_4360_, v___y_4361_};
return _res;
}
}
}
else
{
lean_object* v___x_4363_; lean_object* v___x_4364_; lean_object* v___x_4365_; lean_object* v___y_4366_; uint8_t v___y_4367_; 
v___x_4363_ = l_Lean_Expr_appFn_x21(v_a_4338_);
lean_dec(v_a_4338_);
v___x_4364_ = l_Lean_Expr_appFn_x21(v___x_4363_);
lean_dec_ref(v___x_4363_);
v___x_4365_ = l_Lean_Expr_appArg_x21(v___x_4364_);
lean_dec_ref(v___x_4364_);
{
struct lean_results_1 _res = l_Lean_Meta_mkHEqRefl(v___x_4365_, v___y_4318_, v___y_4319_, v___y_4320_, v___y_4321_);
v___y_4366_ = _res.v0;
v___y_4367_ = _res.v1;
}
if (v___y_4367_ == 0)
{
lean_object* v___x_4368_; 
v___x_4368_ = l_Lean_Expr_app___override(v_b_4316_, v___y_4366_);
v_a_4326_ = v___x_4368_;
goto v___jp_4325_;
}
else
{
lean_dec(v_i_4317_);
lean_dec_ref(v_b_4316_);
struct lean_results_1 _res = {v___y_4366_, v___y_4367_};
return _res;
}
}
}
else
{
lean_dec(v_i_4317_);
lean_dec_ref(v_b_4316_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4337_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4337_);
lean_dec_ref(v___x_4337_);
return _res;
}
}
else
{
lean_dec(v_i_4317_);
lean_dec_ref(v_b_4316_);
struct lean_results_1 _res = {v___y_4334_, v___y_4335_};
return _res;
}
}
else
{
lean_dec(v_i_4317_);
lean_dec_ref(v_b_4316_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4332_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4332_);
lean_dec_ref(v___x_4332_);
return _res;
}
}
v___jp_4325_:
{
lean_object* v___x_4327_; 
v___x_4327_ = lean_nat_add(v_i_4317_, v_step_4324_);
lean_dec(v_i_4317_);
v_b_4316_ = v_a_4326_;
v_i_4317_ = v___x_4327_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1___redArg___boxed(lean_object* v_range_4369_, lean_object* v_b_4370_, lean_object* v_i_4371_, lean_object* v___y_4372_, lean_object* v___y_4373_, lean_object* v___y_4374_, lean_object* v___y_4375_, lean_object* v___y_4376_){
_start:
{
lean_object* v_res_4377_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1___redArg(v_range_4369_, v_b_4370_, v_i_4371_, v___y_4372_, v___y_4373_, v___y_4374_, v___y_4375_);
v_res_4377_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4377_, 0, _res.v0);
}
lean_dec(v___y_4375_);
lean_dec_ref(v___y_4374_);
lean_dec(v___y_4373_);
lean_dec_ref(v___y_4372_);
lean_dec_ref(v_range_4369_);
return v_res_4377_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3_spec__3___redArg___lam__0(lean_object* v_k_4378_, lean_object* v_b_4379_, lean_object* v___y_4380_, lean_object* v___y_4381_, lean_object* v___y_4382_, lean_object* v___y_4383_){
_start:
{
lean_object* v___x_4385_; 
lean_inc(v___y_4383_);
lean_inc_ref(v___y_4382_);
lean_inc(v___y_4381_);
lean_inc_ref(v___y_4380_);
v___x_4385_ = lean_apply_6(v_k_4378_, v_b_4379_, v___y_4380_, v___y_4381_, v___y_4382_, v___y_4383_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4385_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4385_);
lean_dec_ref(v___x_4385_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3_spec__3___redArg___lam__0___boxed(lean_object* v_k_4386_, lean_object* v_b_4387_, lean_object* v___y_4388_, lean_object* v___y_4389_, lean_object* v___y_4390_, lean_object* v___y_4391_, lean_object* v___y_4392_){
_start:
{
lean_object* v_res_4393_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3_spec__3___redArg___lam__0(v_k_4386_, v_b_4387_, v___y_4388_, v___y_4389_, v___y_4390_, v___y_4391_);
v_res_4393_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4393_, 0, _res.v0);
}
lean_dec(v___y_4391_);
lean_dec_ref(v___y_4390_);
lean_dec(v___y_4389_);
lean_dec_ref(v___y_4388_);
return v_res_4393_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3_spec__3___redArg(lean_object* v_name_4394_, uint8_t v_bi_4395_, lean_object* v_type_4396_, lean_object* v_k_4397_, uint8_t v_kind_4398_, lean_object* v___y_4399_, lean_object* v___y_4400_, lean_object* v___y_4401_, lean_object* v___y_4402_){
_start:
{
lean_object* v___f_4404_; lean_object* v___y_4405_; uint8_t v___y_4406_; 
v___f_4404_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3_spec__3___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_4404_, 0, v_k_4397_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_4394_, v_bi_4395_, v_type_4396_, v___f_4404_, v_kind_4398_, v___y_4399_, v___y_4400_, v___y_4401_, v___y_4402_);
v___y_4405_ = _res.v0;
v___y_4406_ = _res.v1;
}
if (v___y_4406_ == 0)
{
uint8_t v_tag_4407_; 
v_tag_4407_ = 0;
struct lean_results_1 _res = {v___y_4405_, v_tag_4407_};
return _res;
}
else
{
uint8_t v_tag_4408_; 
v_tag_4408_ = 1;
struct lean_results_1 _res = {v___y_4405_, v_tag_4408_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3_spec__3___redArg___boxed(lean_object* v_name_4409_, lean_object* v_bi_4410_, lean_object* v_type_4411_, lean_object* v_k_4412_, lean_object* v_kind_4413_, lean_object* v___y_4414_, lean_object* v___y_4415_, lean_object* v___y_4416_, lean_object* v___y_4417_, lean_object* v___y_4418_){
_start:
{
uint8_t v_bi_boxed_4419_; uint8_t v_kind_boxed_4420_; lean_object* v_res_4421_; 
v_bi_boxed_4419_ = lean_unbox(v_bi_4410_);
v_kind_boxed_4420_ = lean_unbox(v_kind_4413_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3_spec__3___redArg(v_name_4409_, v_bi_boxed_4419_, v_type_4411_, v_k_4412_, v_kind_boxed_4420_, v___y_4414_, v___y_4415_, v___y_4416_, v___y_4417_);
v_res_4421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4421_, 0, _res.v0);
}
lean_dec(v___y_4417_);
lean_dec_ref(v___y_4416_);
lean_dec(v___y_4415_);
lean_dec_ref(v___y_4414_);
return v_res_4421_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3___redArg(lean_object* v_name_4422_, lean_object* v_type_4423_, lean_object* v_k_4424_, lean_object* v___y_4425_, lean_object* v___y_4426_, lean_object* v___y_4427_, lean_object* v___y_4428_){
_start:
{
uint8_t v___x_4430_; uint8_t v___x_4431_; 
v___x_4430_ = 0;
v___x_4431_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3_spec__3___redArg(v_name_4422_, v___x_4430_, v_type_4423_, v_k_4424_, v___x_4431_, v___y_4425_, v___y_4426_, v___y_4427_, v___y_4428_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3___redArg___boxed(lean_object* v_name_4434_, lean_object* v_type_4435_, lean_object* v_k_4436_, lean_object* v___y_4437_, lean_object* v___y_4438_, lean_object* v___y_4439_, lean_object* v___y_4440_, lean_object* v___y_4441_){
_start:
{
lean_object* v_res_4442_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3___redArg(v_name_4434_, v_type_4435_, v_k_4436_, v___y_4437_, v___y_4438_, v___y_4439_, v___y_4440_);
v_res_4442_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4442_, 0, _res.v0);
}
lean_dec(v___y_4440_);
lean_dec_ref(v___y_4439_);
lean_dec(v___y_4438_);
lean_dec_ref(v___y_4437_);
return v_res_4442_;
}
}
static lean_object* _init_l_Lean_Meta_mkNoConfusion___closed__6(void){
_start:
{
lean_object* v___x_4452_; lean_object* v___x_4453_; 
v___x_4452_ = ((lean_object*)(l_Lean_Meta_mkNoConfusion___closed__5));
v___x_4453_ = l_Lean_stringToMessageData(v___x_4452_);
return v___x_4453_;
}
}
static lean_object* _init_l_Lean_Meta_mkNoConfusion___closed__8(void){
_start:
{
lean_object* v___x_4455_; lean_object* v___x_4456_; 
v___x_4455_ = ((lean_object*)(l_Lean_Meta_mkNoConfusion___closed__7));
v___x_4456_ = l_Lean_stringToMessageData(v___x_4455_);
return v___x_4456_;
}
}
static lean_object* _init_l_Lean_Meta_mkNoConfusion___closed__16(void){
_start:
{
lean_object* v___x_4467_; lean_object* v___x_4468_; 
v___x_4467_ = ((lean_object*)(l_Lean_Meta_mkNoConfusion___closed__15));
v___x_4468_ = l_Lean_stringToMessageData(v___x_4467_);
return v___x_4468_;
}
}
static lean_object* _init_l_Lean_Meta_mkNoConfusion___closed__18(void){
_start:
{
lean_object* v___x_4470_; lean_object* v___x_4471_; 
v___x_4470_ = ((lean_object*)(l_Lean_Meta_mkNoConfusion___closed__17));
v___x_4471_ = l_Lean_stringToMessageData(v___x_4470_);
return v___x_4471_;
}
}
static lean_object* _init_l_Lean_Meta_mkNoConfusion___closed__19(void){
_start:
{
lean_object* v___x_4472_; lean_object* v___x_4473_; 
v___x_4472_ = ((lean_object*)(l_Lean_Meta_mkNoConfusion___closed__14));
v___x_4473_ = l_Lean_MessageData_ofName(v___x_4472_);
return v___x_4473_;
}
}
static lean_object* _init_l_Lean_Meta_mkNoConfusion___closed__22(void){
_start:
{
lean_object* v___x_4476_; lean_object* v___x_4477_; lean_object* v___x_4478_; lean_object* v___x_4479_; lean_object* v___x_4480_; lean_object* v___x_4481_; 
v___x_4476_ = ((lean_object*)(l_Lean_Meta_mkNoConfusion___closed__21));
v___x_4477_ = lean_unsigned_to_nat(10u);
v___x_4478_ = lean_unsigned_to_nat(511u);
v___x_4479_ = ((lean_object*)(l_Lean_Meta_mkNoConfusion___closed__20));
v___x_4480_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__0));
v___x_4481_ = l_mkPanicMessageWithDecl(v___x_4480_, v___x_4479_, v___x_4478_, v___x_4477_, v___x_4476_);
return v___x_4481_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkNoConfusion(lean_object* v_target_4485_, lean_object* v_h_4486_, lean_object* v_a_4487_, lean_object* v_a_4488_, lean_object* v_a_4489_, lean_object* v_a_4490_){
_start:
{
lean_object* v___x_4492_; 
lean_inc_ref(v_h_4486_);
v___x_4492_ = lean_infer_type(v_h_4486_, v_a_4487_, v_a_4488_, v_a_4489_, v_a_4490_);
if (lean_ptr_tag(v___x_4492_) == 0)
{
lean_object* v_a_4493_; lean_object* v___x_4494_; 
v_a_4493_ = lean_ctor_get(v___x_4492_, 0);
lean_inc(v_a_4493_);
lean_dec_ref_known(v___x_4492_, 1);
v___x_4494_ = lean_whnf(v_a_4493_, v_a_4487_, v_a_4488_, v_a_4489_, v_a_4490_);
if (lean_ptr_tag(v___x_4494_) == 0)
{
lean_object* v_a_4495_; lean_object* v___x_4496_; lean_object* v___x_4497_; uint8_t v___x_4498_; 
v_a_4495_ = lean_ctor_get(v___x_4494_, 0);
lean_inc(v_a_4495_);
lean_dec_ref_known(v___x_4494_, 1);
v___x_4496_ = ((lean_object*)(l_Lean_Meta_mkEq___closed__1));
v___x_4497_ = lean_unsigned_to_nat(3u);
v___x_4498_ = l_Lean_Expr_isAppOfArity(v_a_4495_, v___x_4496_, v___x_4497_);
if (v___x_4498_ == 0)
{
lean_object* v___x_4499_; lean_object* v___x_4500_; lean_object* v___x_4501_; lean_object* v___x_4502_; 
lean_dec_ref(v_target_4485_);
v___x_4499_ = ((lean_object*)(l_Lean_Meta_mkNoConfusion___closed__1));
v___x_4500_ = ((lean_object*)(l_Lean_Meta_mkNoConfusion___closed__4));
v___x_4501_ = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg(v_h_4486_, v_a_4495_);
v___x_4502_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4502_, 0, v___x_4500_);
lean_ctor_set(v___x_4502_, 1, v___x_4501_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v___x_4499_, v___x_4502_, v_a_4487_, v_a_4488_, v_a_4489_, v_a_4490_);
}
else
{
lean_object* v___x_4505_; lean_object* v___x_4506_; lean_object* v___x_4507_; lean_object* v___x_4508_; lean_object* v___x_4509_; lean_object* v___y_4511_; lean_object* v___y_4512_; lean_object* v___y_4513_; lean_object* v___y_4514_; lean_object* v___y_4524_; uint8_t v___y_4525_; 
v___x_4505_ = l_Lean_Expr_appFn_x21(v_a_4495_);
v___x_4506_ = l_Lean_Expr_appFn_x21(v___x_4505_);
v___x_4507_ = l_Lean_Expr_appArg_x21(v___x_4506_);
lean_dec_ref(v___x_4506_);
v___x_4508_ = l_Lean_Expr_appArg_x21(v___x_4505_);
lean_dec_ref(v___x_4505_);
v___x_4509_ = l_Lean_Expr_appArg_x21(v_a_4495_);
lean_dec(v_a_4495_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v___x_4507_, v_a_4487_, v_a_4488_, v_a_4489_, v_a_4490_);
v___y_4524_ = _res.v0;
v___y_4525_ = _res.v1;
}
if (v___y_4525_ == 0)
{
lean_object* v___y_4527_; lean_object* v___y_4528_; lean_object* v___y_4529_; lean_object* v___y_4530_; lean_object* v___x_4537_; 
v___x_4537_ = l_Lean_Expr_getAppFn(v___y_4524_);
if (lean_ptr_tag(v___x_4537_) == 4)
{
lean_object* v_declName_4538_; lean_object* v_us_4539_; lean_object* v___x_4540_; lean_object* v_env_4541_; uint8_t v___x_4542_; lean_object* v___x_4543_; 
v_declName_4538_ = lean_ctor_get(v___x_4537_, 0);
lean_inc(v_declName_4538_);
v_us_4539_ = lean_ctor_get(v___x_4537_, 1);
lean_inc(v_us_4539_);
lean_dec_ref_known(v___x_4537_, 2);
v___x_4540_ = lean_st_ref_get(v_a_4490_);
v_env_4541_ = lean_ctor_get(v___x_4540_, 0);
lean_inc_ref(v_env_4541_);
lean_dec(v___x_4540_);
v___x_4542_ = 0;
v___x_4543_ = l_Lean_Environment_find_x3f(v_env_4541_, v_declName_4538_, v___x_4542_);
lean_dec(v_declName_4538_);
lean_dec_ref(v_env_4541_);
if (!lean_is_scalar(v___x_4543_))
{
lean_object* v_val_4544_; 
v_val_4544_ = lean_ctor_get(v___x_4543_, 0);
lean_inc(v_val_4544_);
lean_dec_ref_known(v___x_4543_, 1);
if (lean_obj_tag(v_val_4544_) == 5)
{
lean_object* v_val_4545_; lean_object* v___y_4546_; uint8_t v___y_4547_; 
v_val_4545_ = lean_ctor_get(v_val_4544_, 0);
lean_inc_ref(v_val_4545_);
lean_dec_ref_known(v_val_4544_, 1);
lean_inc_ref(v_target_4485_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_target_4485_, v_a_4487_, v_a_4488_, v_a_4489_, v_a_4490_);
v___y_4546_ = _res.v0;
v___y_4547_ = _res.v1;
}
if (v___y_4547_ == 0)
{
lean_object* v___y_4548_; uint8_t v___y_4549_; 
lean_inc_ref(v___x_4508_);
{
struct lean_results_1 _res = l_Lean_Meta_constructorApp_x27_x3f(v___x_4508_, v_a_4487_, v_a_4488_, v_a_4489_, v_a_4490_);
v___y_4548_ = _res.v0;
v___y_4549_ = _res.v1;
}
if (v___y_4549_ == 0)
{
if (lean_obj_tag(v___y_4548_) == 1)
{
lean_object* v_val_4550_; lean_object* v_fst_4551_; lean_object* v_snd_4552_; lean_object* v___x_4554_; uint8_t v_isShared_4555_; uint8_t v_isSharedCheck_4723_; 
v_val_4550_ = lean_ctor_get(v___y_4548_, 0);
lean_inc(v_val_4550_);
lean_dec_ref_known(v___y_4548_, 1);
v_fst_4551_ = lean_ctor_get(v_val_4550_, 0);
v_snd_4552_ = lean_ctor_get(v_val_4550_, 1);
v_isSharedCheck_4723_ = !lean_is_exclusive(v_val_4550_);
if (v_isSharedCheck_4723_ == 0)
{
v___x_4554_ = v_val_4550_;
v_isShared_4555_ = v_isSharedCheck_4723_;
goto v_resetjp_4553_;
}
else
{
lean_inc(v_snd_4552_);
lean_inc(v_fst_4551_);
lean_dec(v_val_4550_);
v___x_4554_ = lean_box(0);
v_isShared_4555_ = v_isSharedCheck_4723_;
goto v_resetjp_4553_;
}
v_resetjp_4553_:
{
lean_object* v___y_4556_; uint8_t v___y_4557_; 
lean_inc_ref(v___x_4509_);
{
struct lean_results_1 _res = l_Lean_Meta_constructorApp_x27_x3f(v___x_4509_, v_a_4487_, v_a_4488_, v_a_4489_, v_a_4490_);
v___y_4556_ = _res.v0;
v___y_4557_ = _res.v1;
}
if (v___y_4557_ == 0)
{
if (lean_obj_tag(v___y_4556_) == 1)
{
lean_object* v_val_4558_; lean_object* v_fst_4559_; lean_object* v_snd_4560_; lean_object* v___x_4562_; uint8_t v_isShared_4563_; uint8_t v_isSharedCheck_4721_; 
v_val_4558_ = lean_ctor_get(v___y_4556_, 0);
lean_inc(v_val_4558_);
lean_dec_ref_known(v___y_4556_, 1);
v_fst_4559_ = lean_ctor_get(v_val_4558_, 0);
v_snd_4560_ = lean_ctor_get(v_val_4558_, 1);
v_isSharedCheck_4721_ = !lean_is_exclusive(v_val_4558_);
if (v_isSharedCheck_4721_ == 0)
{
v___x_4562_ = v_val_4558_;
v_isShared_4563_ = v_isSharedCheck_4721_;
goto v_resetjp_4561_;
}
else
{
lean_inc(v_snd_4560_);
lean_inc(v_fst_4559_);
lean_dec(v_val_4558_);
v___x_4562_ = lean_box(0);
v_isShared_4563_ = v_isSharedCheck_4721_;
goto v_resetjp_4561_;
}
v_resetjp_4561_:
{
lean_object* v_toConstantVal_4564_; lean_object* v_cidx_4565_; lean_object* v_numParams_4566_; lean_object* v_numFields_4567_; lean_object* v_cidx_4568_; uint8_t v___x_4569_; 
v_toConstantVal_4564_ = lean_ctor_get(v_fst_4551_, 0);
lean_inc_ref(v_toConstantVal_4564_);
v_cidx_4565_ = lean_ctor_get(v_fst_4551_, 2);
lean_inc(v_cidx_4565_);
v_numParams_4566_ = lean_ctor_get(v_fst_4551_, 3);
lean_inc(v_numParams_4566_);
v_numFields_4567_ = lean_ctor_get(v_fst_4551_, 4);
lean_inc(v_numFields_4567_);
lean_dec(v_fst_4551_);
v_cidx_4568_ = lean_ctor_get(v_fst_4559_, 2);
lean_inc(v_cidx_4568_);
lean_dec(v_fst_4559_);
v___x_4569_ = lean_nat_dec_eq(v_cidx_4565_, v_cidx_4568_);
lean_dec(v_cidx_4568_);
lean_dec(v_cidx_4565_);
if (v___x_4569_ == 0)
{
lean_object* v_toConstantVal_4570_; lean_object* v_name_4571_; lean_object* v___x_4572_; lean_object* v___x_4573_; lean_object* v___y_4574_; uint8_t v___y_4575_; lean_object* v___x_4576_; lean_object* v___y_4577_; uint8_t v___y_4578_; uint8_t v___x_4594_; 
lean_dec(v_numFields_4567_);
lean_dec(v_numParams_4566_);
lean_dec_ref(v_toConstantVal_4564_);
lean_dec(v_snd_4560_);
lean_dec(v_snd_4552_);
v_toConstantVal_4570_ = lean_ctor_get(v_val_4545_, 0);
lean_inc_ref(v_toConstantVal_4570_);
lean_dec_ref(v_val_4545_);
v_name_4571_ = lean_ctor_get(v_toConstantVal_4570_, 0);
lean_inc(v_name_4571_);
lean_dec_ref(v_toConstantVal_4570_);
v___x_4572_ = ((lean_object*)(l_Lean_Meta_mkNoConfusion___closed__12));
v___x_4573_ = l_Lean_Name_str___override(v_name_4571_, v___x_4572_);
{
struct lean_results_1 _res = l_Lean_hasConst___at___00Lean_Meta_mkNoConfusion_spec__2___redArg(v___x_4573_, v___x_4498_, v_a_4490_);
v___y_4574_ = _res.v0;
v___y_4575_ = _res.v1;
}
v___x_4576_ = ((lean_object*)(l_Lean_Meta_mkNoConfusion___closed__14));
{
struct lean_results_1 _res = l_Lean_hasConst___at___00Lean_Meta_mkNoConfusion_spec__2___redArg(v___x_4576_, v___x_4498_, v_a_4490_);
v___y_4577_ = _res.v0;
v___y_4578_ = _res.v1;
}
v___x_4594_ = lean_unbox(v___y_4574_);
lean_dec(v___y_4574_);
if (v___x_4594_ == 0)
{
lean_dec(v___y_4577_);
lean_dec(v___y_4546_);
lean_dec(v_us_4539_);
lean_dec(v___y_4524_);
lean_dec_ref(v___x_4509_);
lean_dec_ref(v___x_4508_);
lean_dec_ref(v_h_4486_);
lean_dec_ref(v_target_4485_);
goto v___jp_4579_;
}
else
{
uint8_t v___x_4595_; 
v___x_4595_ = lean_unbox(v___y_4577_);
lean_dec(v___y_4577_);
if (v___x_4595_ == 0)
{
lean_dec(v___y_4546_);
lean_dec(v_us_4539_);
lean_dec(v___y_4524_);
lean_dec_ref(v___x_4509_);
lean_dec_ref(v___x_4508_);
lean_dec_ref(v_h_4486_);
lean_dec_ref(v_target_4485_);
goto v___jp_4579_;
}
else
{
lean_object* v___x_4596_; lean_object* v___y_4598_; uint8_t v___x_4619_; 
lean_del_object(v___x_4562_);
lean_del_object(v___x_4554_);
v___x_4596_ = l_Lean_mkConst(v___x_4573_, v_us_4539_);
v___x_4619_ = l_Lean_Expr_isApp(v___y_4524_);
if (v___x_4619_ == 0)
{
lean_object* v___x_4620_; 
v___x_4620_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__12));
v___y_4598_ = v___x_4620_;
goto v___jp_4597_;
}
else
{
lean_object* v___x_4621_; lean_object* v___x_4622_; 
v___x_4621_ = l_Lean_Expr_getAppNumArgs(v___y_4524_);
v___x_4622_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_4621_, v___y_4524_);
lean_dec(v___x_4621_);
v___y_4598_ = v___x_4622_;
goto v___jp_4597_;
}
v___jp_4597_:
{
lean_object* v___x_4599_; lean_object* v___y_4600_; uint8_t v___y_4601_; 
v___x_4599_ = l_Lean_mkAppN(v___x_4596_, v___y_4598_);
lean_dec_ref(v___y_4598_);
lean_inc(v___y_4524_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___y_4524_, v_a_4487_, v_a_4488_, v_a_4489_, v_a_4490_);
v___y_4600_ = _res.v0;
v___y_4601_ = _res.v1;
}
if (v___y_4601_ == 0)
{
lean_object* v___x_4602_; lean_object* v___x_4603_; lean_object* v___x_4604_; lean_object* v___x_4605_; lean_object* v___x_4606_; lean_object* v___x_4607_; lean_object* v___x_4608_; lean_object* v___x_4609_; lean_object* v___x_4610_; lean_object* v___x_4611_; lean_object* v___x_4612_; lean_object* v___x_4613_; lean_object* v___x_4614_; lean_object* v___x_4615_; lean_object* v___x_4616_; uint8_t v_tag_4617_; 
v___x_4602_ = ((lean_object*)(l_Lean_Meta_mkFalseElim___closed__2));
v___x_4603_ = lean_box(0);
v___x_4604_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4604_, 0, v___y_4546_);
lean_ctor_set(v___x_4604_, 1, v___x_4603_);
v___x_4605_ = l_Lean_mkConst(v___x_4602_, v___x_4604_);
v___x_4606_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4606_, 0, v___y_4600_);
lean_ctor_set(v___x_4606_, 1, v___x_4603_);
v___x_4607_ = l_Lean_mkConst(v___x_4576_, v___x_4606_);
v___x_4608_ = lean_unsigned_to_nat(5u);
v___x_4609_ = lean_mk_empty_array_with_capacity(v___x_4608_);
v___x_4610_ = lean_array_push(v___x_4609_, v___y_4524_);
v___x_4611_ = lean_array_push(v___x_4610_, v___x_4599_);
v___x_4612_ = lean_array_push(v___x_4611_, v___x_4508_);
v___x_4613_ = lean_array_push(v___x_4612_, v___x_4509_);
v___x_4614_ = lean_array_push(v___x_4613_, v_h_4486_);
v___x_4615_ = l_Lean_mkAppN(v___x_4607_, v___x_4614_);
lean_dec_ref(v___x_4614_);
v___x_4616_ = l_Lean_mkAppB(v___x_4605_, v_target_4485_, v___x_4615_);
v_tag_4617_ = 0;
struct lean_results_1 _res = {v___x_4616_, v_tag_4617_};
return _res;
}
else
{
uint8_t v_tag_4618_; 
lean_dec_ref(v___x_4599_);
lean_dec(v___y_4546_);
lean_dec(v___y_4524_);
lean_dec_ref(v___x_4509_);
lean_dec_ref(v___x_4508_);
lean_dec_ref(v_h_4486_);
lean_dec_ref(v_target_4485_);
v_tag_4618_ = 1;
struct lean_results_1 _res = {v___y_4600_, v_tag_4618_};
return _res;
}
}
}
}
v___jp_4579_:
{
lean_object* v___x_4580_; lean_object* v___x_4581_; lean_object* v___x_4583_; 
v___x_4580_ = lean_obj_once(&l_Lean_Meta_mkNoConfusion___closed__16, &l_Lean_Meta_mkNoConfusion___closed__16_once, _init_l_Lean_Meta_mkNoConfusion___closed__16);
v___x_4581_ = l_Lean_MessageData_ofName(v___x_4573_);
if (v_isShared_4563_ == 0)
{
lean_ctor_set_tag(v___x_4562_, 8);
lean_ctor_set(v___x_4562_, 1, v___x_4581_);
lean_ctor_set(v___x_4562_, 0, v___x_4580_);
v___x_4583_ = v___x_4562_;
goto v_reusejp_4582_;
}
else
{
lean_object* v_reuseFailAlloc_4593_; 
v_reuseFailAlloc_4593_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4593_, 0, v___x_4580_);
lean_ctor_set(v_reuseFailAlloc_4593_, 1, v___x_4581_);
v___x_4583_ = v_reuseFailAlloc_4593_;
goto v_reusejp_4582_;
}
v_reusejp_4582_:
{
lean_object* v___x_4584_; lean_object* v___x_4586_; 
v___x_4584_ = lean_obj_once(&l_Lean_Meta_mkNoConfusion___closed__18, &l_Lean_Meta_mkNoConfusion___closed__18_once, _init_l_Lean_Meta_mkNoConfusion___closed__18);
if (v_isShared_4555_ == 0)
{
lean_ctor_set_tag(v___x_4554_, 8);
lean_ctor_set(v___x_4554_, 1, v___x_4584_);
lean_ctor_set(v___x_4554_, 0, v___x_4583_);
v___x_4586_ = v___x_4554_;
goto v_reusejp_4585_;
}
else
{
lean_object* v_reuseFailAlloc_4592_; 
v_reuseFailAlloc_4592_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4592_, 0, v___x_4583_);
lean_ctor_set(v_reuseFailAlloc_4592_, 1, v___x_4584_);
v___x_4586_ = v_reuseFailAlloc_4592_;
goto v_reusejp_4585_;
}
v_reusejp_4585_:
{
lean_object* v___x_4587_; lean_object* v___x_4588_; lean_object* v___y_4589_; uint8_t v___y_4590_; uint8_t v_tag_4591_; 
v___x_4587_ = lean_obj_once(&l_Lean_Meta_mkNoConfusion___closed__19, &l_Lean_Meta_mkNoConfusion___closed__19_once, _init_l_Lean_Meta_mkNoConfusion___closed__19);
v___x_4588_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4588_, 0, v___x_4586_);
lean_ctor_set(v___x_4588_, 1, v___x_4587_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException_spec__0___redArg(v___x_4588_, v_a_4487_, v_a_4488_, v_a_4489_, v_a_4490_);
v___y_4589_ = _res.v0;
v___y_4590_ = _res.v1;
}
v_tag_4591_ = 1;
struct lean_results_1 _res = {v___y_4589_, v_tag_4591_};
return _res;
}
}
}
}
else
{
lean_object* v___x_4623_; uint8_t v___x_4624_; 
lean_dec_ref(v_val_4545_);
lean_dec_ref(v___x_4509_);
lean_dec_ref(v___x_4508_);
v___x_4623_ = lean_unsigned_to_nat(0u);
v___x_4624_ = lean_nat_dec_eq(v_numFields_4567_, v___x_4623_);
lean_dec(v_numFields_4567_);
if (v___x_4624_ == 0)
{
lean_object* v_name_4625_; lean_object* v___x_4626_; lean_object* v___x_4627_; lean_object* v___y_4629_; lean_object* v___y_4630_; lean_object* v___y_4631_; lean_object* v___y_4632_; lean_object* v___y_4633_; lean_object* v___y_4634_; lean_object* v___y_4693_; lean_object* v___y_4694_; lean_object* v___y_4695_; lean_object* v___y_4696_; lean_object* v___y_4704_; uint8_t v___y_4705_; uint8_t v___x_4706_; 
v_name_4625_ = lean_ctor_get(v_toConstantVal_4564_, 0);
lean_inc(v_name_4625_);
lean_dec_ref(v_toConstantVal_4564_);
v___x_4626_ = ((lean_object*)(l_Lean_Meta_mkNoConfusion___closed__0));
v___x_4627_ = l_Lean_Name_str___override(v_name_4625_, v___x_4626_);
{
struct lean_results_1 _res = l_Lean_hasConst___at___00Lean_Meta_mkNoConfusion_spec__2___redArg(v___x_4627_, v___x_4498_, v_a_4490_);
v___y_4704_ = _res.v0;
v___y_4705_ = _res.v1;
}
v___x_4706_ = lean_unbox(v___y_4704_);
lean_dec(v___y_4704_);
if (v___x_4706_ == 0)
{
lean_object* v___x_4707_; lean_object* v___x_4708_; lean_object* v___x_4710_; 
lean_dec(v_numParams_4566_);
lean_del_object(v___x_4562_);
lean_dec(v_snd_4560_);
lean_dec(v_snd_4552_);
lean_dec(v___y_4546_);
lean_dec(v_us_4539_);
lean_dec(v___y_4524_);
lean_dec_ref(v_h_4486_);
lean_dec_ref(v_target_4485_);
v___x_4707_ = lean_obj_once(&l_Lean_Meta_mkNoConfusion___closed__16, &l_Lean_Meta_mkNoConfusion___closed__16_once, _init_l_Lean_Meta_mkNoConfusion___closed__16);
v___x_4708_ = l_Lean_MessageData_ofName(v___x_4627_);
if (v_isShared_4555_ == 0)
{
lean_ctor_set_tag(v___x_4554_, 8);
lean_ctor_set(v___x_4554_, 1, v___x_4708_);
lean_ctor_set(v___x_4554_, 0, v___x_4707_);
v___x_4710_ = v___x_4554_;
goto v_reusejp_4709_;
}
else
{
lean_object* v_reuseFailAlloc_4714_; 
v_reuseFailAlloc_4714_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4714_, 0, v___x_4707_);
lean_ctor_set(v_reuseFailAlloc_4714_, 1, v___x_4708_);
v___x_4710_ = v_reuseFailAlloc_4714_;
goto v_reusejp_4709_;
}
v_reusejp_4709_:
{
lean_object* v___y_4711_; uint8_t v___y_4712_; uint8_t v_tag_4713_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException_spec__0___redArg(v___x_4710_, v_a_4487_, v_a_4488_, v_a_4489_, v_a_4490_);
v___y_4711_ = _res.v0;
v___y_4712_ = _res.v1;
}
v_tag_4713_ = 1;
struct lean_results_1 _res = {v___y_4711_, v_tag_4713_};
return _res;
}
}
else
{
lean_del_object(v___x_4554_);
v___y_4693_ = v_a_4487_;
v___y_4694_ = v_a_4488_;
v___y_4695_ = v_a_4489_;
v___y_4696_ = v_a_4490_;
goto v___jp_4692_;
}
v___jp_4628_:
{
lean_object* v___x_4635_; lean_object* v___x_4636_; lean_object* v_type_4637_; lean_object* v___x_4639_; uint8_t v_isShared_4640_; uint8_t v_isSharedCheck_4689_; 
lean_inc(v_numParams_4566_);
v___x_4635_ = l_Array_toSubarray___redArg(v___y_4634_, v___x_4623_, v_numParams_4566_);
v___x_4636_ = lean_array_get_size(v_snd_4552_);
v_type_4637_ = lean_ctor_get(v___y_4631_, 2);
v_isSharedCheck_4689_ = !lean_is_exclusive(v___y_4631_);
if (v_isSharedCheck_4689_ == 0)
{
lean_object* v_unused_4690_; lean_object* v_unused_4691_; 
v_unused_4690_ = lean_ctor_get(v___y_4631_, 1);
lean_dec(v_unused_4690_);
v_unused_4691_ = lean_ctor_get(v___y_4631_, 0);
lean_dec(v_unused_4691_);
v___x_4639_ = v___y_4631_;
v_isShared_4640_ = v_isSharedCheck_4689_;
goto v_resetjp_4638_;
}
else
{
lean_inc(v_type_4637_);
lean_dec(v___y_4631_);
v___x_4639_ = lean_box(0);
v_isShared_4640_ = v_isSharedCheck_4689_;
goto v_resetjp_4638_;
}
v_resetjp_4638_:
{
lean_object* v_start_4641_; lean_object* v_stop_4642_; lean_object* v___x_4643_; lean_object* v___x_4644_; lean_object* v___x_4645_; lean_object* v___x_4646_; lean_object* v___x_4647_; lean_object* v___x_4648_; lean_object* v___x_4649_; lean_object* v___x_4650_; lean_object* v___x_4651_; lean_object* v___x_4652_; lean_object* v___x_4653_; lean_object* v___x_4654_; uint8_t v___x_4655_; 
v_start_4641_ = lean_ctor_get(v___x_4635_, 1);
v_stop_4642_ = lean_ctor_get(v___x_4635_, 2);
lean_inc(v_numParams_4566_);
v___x_4643_ = l_Array_toSubarray___redArg(v_snd_4552_, v_numParams_4566_, v___x_4636_);
v___x_4644_ = lean_array_get_size(v_snd_4560_);
v___x_4645_ = l_Subarray_copy___redArg(v___x_4643_);
v___x_4646_ = l_Array_toSubarray___redArg(v_snd_4560_, v_numParams_4566_, v___x_4644_);
v___x_4647_ = l_Subarray_copy___redArg(v___x_4646_);
v___x_4648_ = l_Lean_Expr_getNumHeadForalls(v_type_4637_);
lean_dec_ref(v_type_4637_);
v___x_4649_ = lean_nat_sub(v_stop_4642_, v_start_4641_);
v___x_4650_ = lean_array_get_size(v___x_4645_);
v___x_4651_ = lean_nat_add(v___x_4649_, v___x_4650_);
lean_dec(v___x_4649_);
v___x_4652_ = lean_array_get_size(v___x_4647_);
v___x_4653_ = lean_nat_add(v___x_4651_, v___x_4652_);
lean_dec(v___x_4651_);
v___x_4654_ = lean_nat_add(v___x_4653_, v___x_4497_);
lean_dec(v___x_4653_);
v___x_4655_ = lean_nat_dec_le(v___x_4654_, v___x_4648_);
if (v___x_4655_ == 0)
{
lean_object* v___x_4656_; 
lean_dec(v___x_4654_);
lean_dec(v___x_4648_);
lean_dec_ref(v___x_4647_);
lean_dec_ref(v___x_4645_);
lean_del_object(v___x_4639_);
lean_dec_ref(v___x_4635_);
lean_dec(v___x_4627_);
lean_del_object(v___x_4562_);
lean_dec(v___y_4546_);
lean_dec(v_us_4539_);
lean_dec_ref(v_h_4486_);
lean_dec_ref(v_target_4485_);
v___x_4656_ = lean_obj_once(&l_Lean_Meta_mkNoConfusion___closed__22, &l_Lean_Meta_mkNoConfusion___closed__22_once, _init_l_Lean_Meta_mkNoConfusion___closed__22);
return l_panic___at___00Lean_Meta_mkNoConfusion_spec__0(v___x_4656_, v___y_4632_, v___y_4629_, v___y_4630_, v___y_4633_);
}
else
{
lean_object* v___x_4660_; 
if (v_isShared_4563_ == 0)
{
lean_ctor_set_tag(v___x_4562_, 1);
lean_ctor_set(v___x_4562_, 1, v_us_4539_);
lean_ctor_set(v___x_4562_, 0, v___y_4546_);
v___x_4660_ = v___x_4562_;
goto v_reusejp_4659_;
}
else
{
lean_object* v_reuseFailAlloc_4688_; 
v_reuseFailAlloc_4688_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4688_, 0, v___y_4546_);
lean_ctor_set(v_reuseFailAlloc_4688_, 1, v_us_4539_);
v___x_4660_ = v_reuseFailAlloc_4688_;
goto v_reusejp_4659_;
}
v_reusejp_4659_:
{
lean_object* v___x_4661_; lean_object* v___x_4662_; lean_object* v___x_4663_; lean_object* v___x_4664_; lean_object* v___x_4665_; lean_object* v___x_4666_; lean_object* v___x_4667_; lean_object* v___x_4668_; lean_object* v___x_4669_; lean_object* v___x_4670_; lean_object* v___x_4672_; 
v___x_4661_ = l_Lean_mkConst(v___x_4627_, v___x_4660_);
v___x_4662_ = l_Subarray_copy___redArg(v___x_4635_);
v___x_4663_ = l_Lean_mkAppN(v___x_4661_, v___x_4662_);
lean_dec_ref(v___x_4662_);
v___x_4664_ = lean_unsigned_to_nat(1u);
v___x_4665_ = lean_mk_empty_array_with_capacity(v___x_4664_);
v___x_4666_ = lean_array_push(v___x_4665_, v_target_4485_);
v___x_4667_ = l_Array_append___redArg(v___x_4666_, v___x_4645_);
lean_dec_ref(v___x_4645_);
v___x_4668_ = l_Array_append___redArg(v___x_4667_, v___x_4647_);
lean_dec_ref(v___x_4647_);
v___x_4669_ = l_Lean_mkAppN(v___x_4663_, v___x_4668_);
lean_dec_ref(v___x_4668_);
v___x_4670_ = lean_nat_sub(v___x_4648_, v___x_4654_);
lean_dec(v___x_4654_);
lean_dec(v___x_4648_);
if (v_isShared_4640_ == 0)
{
lean_ctor_set(v___x_4639_, 2, v___x_4664_);
lean_ctor_set(v___x_4639_, 1, v___x_4670_);
lean_ctor_set(v___x_4639_, 0, v___x_4623_);
v___x_4672_ = v___x_4639_;
goto v_reusejp_4671_;
}
else
{
lean_object* v_reuseFailAlloc_4687_; 
v_reuseFailAlloc_4687_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4687_, 0, v___x_4623_);
lean_ctor_set(v_reuseFailAlloc_4687_, 1, v___x_4670_);
lean_ctor_set(v_reuseFailAlloc_4687_, 2, v___x_4664_);
v___x_4672_ = v_reuseFailAlloc_4687_;
goto v_reusejp_4671_;
}
v_reusejp_4671_:
{
lean_object* v___y_4673_; uint8_t v___y_4674_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1___redArg(v___x_4672_, v___x_4669_, v___x_4623_, v___y_4632_, v___y_4629_, v___y_4630_, v___y_4633_);
v___y_4673_ = _res.v0;
v___y_4674_ = _res.v1;
}
lean_dec_ref(v___x_4672_);
if (v___y_4674_ == 0)
{
lean_object* v___x_4675_; 
lean_inc(v___y_4673_);
v___x_4675_ = lean_infer_type(v___y_4673_, v___y_4632_, v___y_4629_, v___y_4630_, v___y_4633_);
if (lean_ptr_tag(v___x_4675_) == 0)
{
lean_object* v_a_4676_; lean_object* v___y_4677_; uint8_t v___y_4678_; 
v_a_4676_ = lean_ctor_get(v___x_4675_, 0);
lean_inc(v_a_4676_);
lean_dec_ref_known(v___x_4675_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_whnfForall(v_a_4676_, v___y_4632_, v___y_4629_, v___y_4630_, v___y_4633_);
v___y_4677_ = _res.v0;
v___y_4678_ = _res.v1;
}
if (v___y_4678_ == 0)
{
lean_object* v___x_4679_; uint8_t v___x_4680_; 
v___x_4679_ = l_Lean_Expr_bindingDomain_x21(v___y_4677_);
lean_dec(v___y_4677_);
v___x_4680_ = l_Lean_Expr_isHEq(v___x_4679_);
lean_dec_ref(v___x_4679_);
if (v___x_4680_ == 0)
{
lean_object* v___x_4681_; uint8_t v_tag_4682_; 
v___x_4681_ = l_Lean_Expr_app___override(v___y_4673_, v_h_4486_);
v_tag_4682_ = 0;
struct lean_results_1 _res = {v___x_4681_, v_tag_4682_};
return _res;
}
else
{
lean_object* v___y_4683_; uint8_t v___y_4684_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkHEqOfEq(v_h_4486_, v___y_4632_, v___y_4629_, v___y_4630_, v___y_4633_);
v___y_4683_ = _res.v0;
v___y_4684_ = _res.v1;
}
if (v___y_4684_ == 0)
{
lean_object* v___x_4685_; uint8_t v_tag_4686_; 
v___x_4685_ = l_Lean_Expr_app___override(v___y_4673_, v___y_4683_);
v_tag_4686_ = 0;
struct lean_results_1 _res = {v___x_4685_, v_tag_4686_};
return _res;
}
else
{
lean_dec(v___y_4673_);
struct lean_results_1 _res = {v___y_4683_, v___y_4684_};
return _res;
}
}
}
else
{
lean_dec(v___y_4673_);
lean_dec_ref(v_h_4486_);
struct lean_results_1 _res = {v___y_4677_, v___y_4678_};
return _res;
}
}
else
{
lean_dec(v___y_4673_);
lean_dec_ref(v_h_4486_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4675_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4675_);
lean_dec_ref(v___x_4675_);
return _res;
}
}
else
{
lean_dec_ref(v_h_4486_);
struct lean_results_1 _res = {v___y_4673_, v___y_4674_};
return _res;
}
}
}
}
}
}
v___jp_4692_:
{
lean_object* v___y_4697_; uint8_t v___y_4698_; 
lean_inc(v___x_4627_);
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_mkFun_spec__0(v___x_4627_, v___y_4693_, v___y_4694_, v___y_4695_, v___y_4696_);
v___y_4697_ = _res.v0;
v___y_4698_ = _res.v1;
}
if (v___y_4698_ == 0)
{
uint8_t v___x_4699_; 
v___x_4699_ = l_Lean_Expr_isApp(v___y_4524_);
if (v___x_4699_ == 0)
{
lean_object* v___x_4700_; 
lean_dec(v___y_4524_);
v___x_4700_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__12));
v___y_4629_ = v___y_4694_;
v___y_4630_ = v___y_4695_;
v___y_4631_ = v___y_4697_;
v___y_4632_ = v___y_4693_;
v___y_4633_ = v___y_4696_;
v___y_4634_ = v___x_4700_;
goto v___jp_4628_;
}
else
{
lean_object* v___x_4701_; lean_object* v___x_4702_; 
v___x_4701_ = l_Lean_Expr_getAppNumArgs(v___y_4524_);
v___x_4702_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_4701_, v___y_4524_);
lean_dec(v___y_4524_);
lean_dec(v___x_4701_);
v___y_4629_ = v___y_4694_;
v___y_4630_ = v___y_4695_;
v___y_4631_ = v___y_4697_;
v___y_4632_ = v___y_4693_;
v___y_4633_ = v___y_4696_;
v___y_4634_ = v___x_4702_;
goto v___jp_4628_;
}
}
else
{
uint8_t v_tag_4703_; 
lean_dec(v___x_4627_);
lean_dec(v_numParams_4566_);
lean_del_object(v___x_4562_);
lean_dec(v_snd_4560_);
lean_dec(v_snd_4552_);
lean_dec(v___y_4546_);
lean_dec(v_us_4539_);
lean_dec(v___y_4524_);
lean_dec_ref(v_h_4486_);
lean_dec_ref(v_target_4485_);
v_tag_4703_ = 1;
struct lean_results_1 _res = {v___y_4697_, v_tag_4703_};
return _res;
}
}
}
else
{
lean_object* v___x_4715_; lean_object* v___x_4716_; lean_object* v___f_4717_; lean_object* v___x_4718_; 
lean_dec(v_numParams_4566_);
lean_dec_ref(v_toConstantVal_4564_);
lean_del_object(v___x_4562_);
lean_dec(v_snd_4560_);
lean_del_object(v___x_4554_);
lean_dec(v_snd_4552_);
lean_dec(v___y_4546_);
lean_dec(v_us_4539_);
lean_dec(v___y_4524_);
lean_dec_ref(v_h_4486_);
v___x_4715_ = lean_box(v___x_4542_);
v___x_4716_ = lean_box(v___x_4624_);
v___f_4717_ = lean_alloc_closure((void*)(l_Lean_Meta_mkNoConfusion___lam__0___boxed), 8, 2);
lean_closure_set(v___f_4717_, 0, v___x_4715_);
lean_closure_set(v___f_4717_, 1, v___x_4716_);
v___x_4718_ = ((lean_object*)(l_Lean_Meta_mkNoConfusion___closed__24));
return l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3___redArg(v___x_4718_, v_target_4485_, v___f_4717_, v_a_4487_, v_a_4488_, v_a_4489_, v_a_4490_);
}
}
}
}
else
{
lean_dec(v___y_4556_);
lean_del_object(v___x_4554_);
lean_dec(v_snd_4552_);
lean_dec(v_fst_4551_);
lean_dec(v___y_4546_);
lean_dec_ref(v_val_4545_);
lean_dec(v_us_4539_);
lean_dec(v___y_4524_);
lean_dec_ref(v_h_4486_);
lean_dec_ref(v_target_4485_);
v___y_4511_ = v_a_4487_;
v___y_4512_ = v_a_4488_;
v___y_4513_ = v_a_4489_;
v___y_4514_ = v_a_4490_;
goto v___jp_4510_;
}
}
else
{
uint8_t v_tag_4722_; 
lean_del_object(v___x_4554_);
lean_dec(v_snd_4552_);
lean_dec(v_fst_4551_);
lean_dec(v___y_4546_);
lean_dec_ref(v_val_4545_);
lean_dec(v_us_4539_);
lean_dec(v___y_4524_);
lean_dec_ref(v___x_4509_);
lean_dec_ref(v___x_4508_);
lean_dec_ref(v_h_4486_);
lean_dec_ref(v_target_4485_);
v_tag_4722_ = 1;
struct lean_results_1 _res = {v___y_4556_, v_tag_4722_};
return _res;
}
}
}
else
{
lean_dec(v___y_4548_);
lean_dec(v___y_4546_);
lean_dec_ref(v_val_4545_);
lean_dec(v_us_4539_);
lean_dec(v___y_4524_);
lean_dec_ref(v_h_4486_);
lean_dec_ref(v_target_4485_);
v___y_4511_ = v_a_4487_;
v___y_4512_ = v_a_4488_;
v___y_4513_ = v_a_4489_;
v___y_4514_ = v_a_4490_;
goto v___jp_4510_;
}
}
else
{
uint8_t v_tag_4724_; 
lean_dec(v___y_4546_);
lean_dec_ref(v_val_4545_);
lean_dec(v_us_4539_);
lean_dec(v___y_4524_);
lean_dec_ref(v___x_4509_);
lean_dec_ref(v___x_4508_);
lean_dec_ref(v_h_4486_);
lean_dec_ref(v_target_4485_);
v_tag_4724_ = 1;
struct lean_results_1 _res = {v___y_4548_, v_tag_4724_};
return _res;
}
}
else
{
uint8_t v_tag_4725_; 
lean_dec_ref(v_val_4545_);
lean_dec(v_us_4539_);
lean_dec(v___y_4524_);
lean_dec_ref(v___x_4509_);
lean_dec_ref(v___x_4508_);
lean_dec_ref(v_h_4486_);
lean_dec_ref(v_target_4485_);
v_tag_4725_ = 1;
struct lean_results_1 _res = {v___y_4546_, v_tag_4725_};
return _res;
}
}
else
{
lean_dec(v_val_4544_);
lean_dec(v_us_4539_);
lean_dec_ref(v___x_4509_);
lean_dec_ref(v___x_4508_);
lean_dec_ref(v_h_4486_);
lean_dec_ref(v_target_4485_);
v___y_4527_ = v_a_4487_;
v___y_4528_ = v_a_4488_;
v___y_4529_ = v_a_4489_;
v___y_4530_ = v_a_4490_;
goto v___jp_4526_;
}
}
else
{
lean_dec(v_us_4539_);
lean_dec_ref(v___x_4509_);
lean_dec_ref(v___x_4508_);
lean_dec_ref(v_h_4486_);
lean_dec_ref(v_target_4485_);
v___y_4527_ = v_a_4487_;
v___y_4528_ = v_a_4488_;
v___y_4529_ = v_a_4489_;
v___y_4530_ = v_a_4490_;
goto v___jp_4526_;
}
}
else
{
lean_dec_ref(v___x_4537_);
lean_dec_ref(v___x_4509_);
lean_dec_ref(v___x_4508_);
lean_dec_ref(v_h_4486_);
lean_dec_ref(v_target_4485_);
v___y_4527_ = v_a_4487_;
v___y_4528_ = v_a_4488_;
v___y_4529_ = v_a_4489_;
v___y_4530_ = v_a_4490_;
goto v___jp_4526_;
}
v___jp_4526_:
{
lean_object* v___x_4531_; lean_object* v___x_4532_; lean_object* v___x_4533_; lean_object* v___x_4534_; 
v___x_4531_ = ((lean_object*)(l_Lean_Meta_mkNoConfusion___closed__1));
v___x_4532_ = ((lean_object*)(l_Lean_Meta_mkNoConfusion___closed__11));
v___x_4533_ = l_Lean_indentExpr(v___y_4524_);
v___x_4534_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4534_, 0, v___x_4532_);
lean_ctor_set(v___x_4534_, 1, v___x_4533_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v___x_4531_, v___x_4534_, v___y_4527_, v___y_4528_, v___y_4529_, v___y_4530_);
}
}
else
{
lean_dec_ref(v___x_4509_);
lean_dec_ref(v___x_4508_);
lean_dec_ref(v_h_4486_);
lean_dec_ref(v_target_4485_);
struct lean_results_1 _res = {v___y_4524_, v___y_4525_};
return _res;
}
v___jp_4510_:
{
lean_object* v___x_4515_; lean_object* v___x_4516_; lean_object* v___x_4517_; lean_object* v___x_4518_; lean_object* v___x_4519_; lean_object* v___x_4520_; lean_object* v___x_4521_; 
v___x_4515_ = lean_obj_once(&l_Lean_Meta_mkNoConfusion___closed__6, &l_Lean_Meta_mkNoConfusion___closed__6_once, _init_l_Lean_Meta_mkNoConfusion___closed__6);
v___x_4516_ = l_Lean_MessageData_ofExpr(v___x_4508_);
v___x_4517_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4517_, 0, v___x_4515_);
lean_ctor_set(v___x_4517_, 1, v___x_4516_);
v___x_4518_ = lean_obj_once(&l_Lean_Meta_mkNoConfusion___closed__8, &l_Lean_Meta_mkNoConfusion___closed__8_once, _init_l_Lean_Meta_mkNoConfusion___closed__8);
v___x_4519_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4519_, 0, v___x_4517_);
lean_ctor_set(v___x_4519_, 1, v___x_4518_);
v___x_4520_ = l_Lean_MessageData_ofExpr(v___x_4509_);
v___x_4521_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4521_, 0, v___x_4519_);
lean_ctor_set(v___x_4521_, 1, v___x_4520_);
return l_Lean_throwError___at___00__private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException_spec__0___redArg(v___x_4521_, v___y_4511_, v___y_4512_, v___y_4513_, v___y_4514_);
}
}
}
else
{
lean_dec_ref(v_h_4486_);
lean_dec_ref(v_target_4485_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4494_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4494_);
lean_dec_ref(v___x_4494_);
return _res;
}
}
else
{
lean_dec_ref(v_h_4486_);
lean_dec_ref(v_target_4485_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4492_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4492_);
lean_dec_ref(v___x_4492_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkNoConfusion___boxed(lean_object* v_target_4726_, lean_object* v_h_4727_, lean_object* v_a_4728_, lean_object* v_a_4729_, lean_object* v_a_4730_, lean_object* v_a_4731_, lean_object* v_a_4732_){
_start:
{
lean_object* v_res_4733_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkNoConfusion(v_target_4726_, v_h_4727_, v_a_4728_, v_a_4729_, v_a_4730_, v_a_4731_);
v_res_4733_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4733_, 0, _res.v0);
}
lean_dec(v_a_4731_);
lean_dec_ref(v_a_4730_);
lean_dec(v_a_4729_);
lean_dec_ref(v_a_4728_);
return v_res_4733_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1(lean_object* v_range_4734_, lean_object* v_b_4735_, lean_object* v_i_4736_, lean_object* v_hs_4737_, lean_object* v_hl_4738_, lean_object* v___y_4739_, lean_object* v___y_4740_, lean_object* v___y_4741_, lean_object* v___y_4742_){
_start:
{
return l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1___redArg(v_range_4734_, v_b_4735_, v_i_4736_, v___y_4739_, v___y_4740_, v___y_4741_, v___y_4742_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1___boxed(lean_object* v_range_4746_, lean_object* v_b_4747_, lean_object* v_i_4748_, lean_object* v_hs_4749_, lean_object* v_hl_4750_, lean_object* v___y_4751_, lean_object* v___y_4752_, lean_object* v___y_4753_, lean_object* v___y_4754_, lean_object* v___y_4755_){
_start:
{
lean_object* v_res_4756_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_mkNoConfusion_spec__1(v_range_4746_, v_b_4747_, v_i_4748_, v_hs_4749_, v_hl_4750_, v___y_4751_, v___y_4752_, v___y_4753_, v___y_4754_);
v_res_4756_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4756_, 0, _res.v0);
}
lean_dec(v___y_4754_);
lean_dec_ref(v___y_4753_);
lean_dec(v___y_4752_);
lean_dec_ref(v___y_4751_);
lean_dec_ref(v_range_4746_);
return v_res_4756_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3_spec__3(lean_object* v_00_u03b1_4757_, lean_object* v_name_4758_, uint8_t v_bi_4759_, lean_object* v_type_4760_, lean_object* v_k_4761_, uint8_t v_kind_4762_, lean_object* v___y_4763_, lean_object* v___y_4764_, lean_object* v___y_4765_, lean_object* v___y_4766_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3_spec__3___redArg(v_name_4758_, v_bi_4759_, v_type_4760_, v_k_4761_, v_kind_4762_, v___y_4763_, v___y_4764_, v___y_4765_, v___y_4766_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3_spec__3___boxed(lean_object* v_00_u03b1_4770_, lean_object* v_name_4771_, lean_object* v_bi_4772_, lean_object* v_type_4773_, lean_object* v_k_4774_, lean_object* v_kind_4775_, lean_object* v___y_4776_, lean_object* v___y_4777_, lean_object* v___y_4778_, lean_object* v___y_4779_, lean_object* v___y_4780_){
_start:
{
uint8_t v_bi_boxed_4781_; uint8_t v_kind_boxed_4782_; lean_object* v_res_4783_; 
v_bi_boxed_4781_ = lean_unbox(v_bi_4772_);
v_kind_boxed_4782_ = lean_unbox(v_kind_4775_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3_spec__3(v_00_u03b1_4770_, v_name_4771_, v_bi_boxed_4781_, v_type_4773_, v_k_4774_, v_kind_boxed_4782_, v___y_4776_, v___y_4777_, v___y_4778_, v___y_4779_);
v_res_4783_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4783_, 0, _res.v0);
}
lean_dec(v___y_4779_);
lean_dec_ref(v___y_4778_);
lean_dec(v___y_4777_);
lean_dec_ref(v___y_4776_);
return v_res_4783_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3(lean_object* v_00_u03b1_4784_, lean_object* v_name_4785_, lean_object* v_type_4786_, lean_object* v_k_4787_, lean_object* v___y_4788_, lean_object* v___y_4789_, lean_object* v___y_4790_, lean_object* v___y_4791_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3___redArg(v_name_4785_, v_type_4786_, v_k_4787_, v___y_4788_, v___y_4789_, v___y_4790_, v___y_4791_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3___boxed(lean_object* v_00_u03b1_4795_, lean_object* v_name_4796_, lean_object* v_type_4797_, lean_object* v_k_4798_, lean_object* v___y_4799_, lean_object* v___y_4800_, lean_object* v___y_4801_, lean_object* v___y_4802_, lean_object* v___y_4803_){
_start:
{
lean_object* v_res_4804_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_mkNoConfusion_spec__3(v_00_u03b1_4795_, v_name_4796_, v_type_4797_, v_k_4798_, v___y_4799_, v___y_4800_, v___y_4801_, v___y_4802_);
v_res_4804_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4804_, 0, _res.v0);
}
lean_dec(v___y_4802_);
lean_dec_ref(v___y_4801_);
lean_dec(v___y_4800_);
lean_dec_ref(v___y_4799_);
return v_res_4804_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__0(lean_object* v_toPure_4805_, lean_object* v_____s_4806_){
_start:
{
lean_object* v_snd_4807_; lean_object* v___x_4808_; 
v_snd_4807_ = lean_ctor_get(v_____s_4806_, 1);
lean_inc(v_snd_4807_);
lean_dec_ref(v_____s_4806_);
v___x_4808_ = lean_apply_2(v_toPure_4805_, lean_box(0), v_snd_4807_);
return v___x_4808_;
}
}
static lean_object* _init_l_Lean_Meta_mkCasesOnAppAux___redArg___lam__1___closed__2(void){
_start:
{
lean_object* v___x_4812_; lean_object* v___x_4813_; 
v___x_4812_ = ((lean_object*)(l_Lean_Meta_mkNoConfusion___closed__9));
v___x_4813_ = l_Lean_stringToMessageData(v___x_4812_);
return v___x_4813_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__1(lean_object* v_discrType_4814_, lean_object* v_inst_4815_, lean_object* v_x_4816_){
_start:
{
lean_object* v___x_4817_; lean_object* v___x_4818_; lean_object* v___x_4819_; lean_object* v___x_4820_; lean_object* v___x_4821_; lean_object* v___x_4822_; 
v___x_4817_ = ((lean_object*)(l_Lean_Meta_mkCasesOnAppAux___redArg___lam__1___closed__1));
v___x_4818_ = lean_obj_once(&l_Lean_Meta_mkCasesOnAppAux___redArg___lam__1___closed__2, &l_Lean_Meta_mkCasesOnAppAux___redArg___lam__1___closed__2_once, _init_l_Lean_Meta_mkCasesOnAppAux___redArg___lam__1___closed__2);
v___x_4819_ = l_Lean_indentExpr(v_discrType_4814_);
v___x_4820_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4820_, 0, v___x_4818_);
lean_ctor_set(v___x_4820_, 1, v___x_4819_);
v___x_4821_ = lean_alloc_closure((void*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___boxed), 8, 3);
lean_closure_set(v___x_4821_, 0, lean_box(0));
lean_closure_set(v___x_4821_, 1, v___x_4817_);
lean_closure_set(v___x_4821_, 2, v___x_4820_);
v___x_4822_ = lean_apply_2(v_inst_4815_, lean_box(0), v___x_4821_);
return v___x_4822_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__2(lean_object* v_snd_4823_, lean_object* v_body_4824_, lean_object* v_toPure_4825_, lean_object* v_minor_4826_){
_start:
{
lean_object* v___x_4827_; lean_object* v___x_4828_; lean_object* v___x_4829_; lean_object* v___x_4830_; 
v___x_4827_ = l_Lean_Expr_app___override(v_snd_4823_, v_minor_4826_);
v___x_4828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4828_, 0, v_body_4824_);
lean_ctor_set(v___x_4828_, 1, v___x_4827_);
v___x_4829_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4829_, 0, v___x_4828_);
v___x_4830_ = lean_apply_2(v_toPure_4825_, lean_box(0), v___x_4829_);
return v___x_4830_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__3(lean_object* v_fields_4831_, uint8_t v___x_4832_, lean_object* v_inst_4833_, lean_object* v_____do__lift_4834_){
_start:
{
uint8_t v___x_4835_; uint8_t v___x_4836_; lean_object* v___x_4837_; lean_object* v___x_4838_; lean_object* v___x_4839_; lean_object* v___x_4840_; lean_object* v___x_4841_; lean_object* v___x_4842_; lean_object* v___x_4843_; 
v___x_4835_ = 1;
v___x_4836_ = 1;
v___x_4837_ = lean_box(v___x_4832_);
v___x_4838_ = lean_box(v___x_4835_);
v___x_4839_ = lean_box(v___x_4832_);
v___x_4840_ = lean_box(v___x_4835_);
v___x_4841_ = lean_box(v___x_4836_);
v___x_4842_ = lean_alloc_closure((void*)(l_Lean_Meta_mkLambdaFVars___boxed), 12, 7);
lean_closure_set(v___x_4842_, 0, v_fields_4831_);
lean_closure_set(v___x_4842_, 1, v_____do__lift_4834_);
lean_closure_set(v___x_4842_, 2, v___x_4837_);
lean_closure_set(v___x_4842_, 3, v___x_4838_);
lean_closure_set(v___x_4842_, 4, v___x_4839_);
lean_closure_set(v___x_4842_, 5, v___x_4840_);
lean_closure_set(v___x_4842_, 6, v___x_4841_);
v___x_4843_ = lean_apply_2(v_inst_4833_, lean_box(0), v___x_4842_);
return v___x_4843_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__3___boxed(lean_object* v_fields_4844_, lean_object* v___x_4845_, lean_object* v_inst_4846_, lean_object* v_____do__lift_4847_){
_start:
{
uint8_t v___x_1077__boxed_4848_; lean_object* v_res_4849_; 
v___x_1077__boxed_4848_ = lean_unbox(v___x_4845_);
v_res_4849_ = l_Lean_Meta_mkCasesOnAppAux___redArg___lam__3(v_fields_4844_, v___x_1077__boxed_4848_, v_inst_4846_, v_____do__lift_4847_);
return v_res_4849_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__4(uint8_t v___x_4850_, lean_object* v_inst_4851_, lean_object* v_a_4852_, lean_object* v_us_4853_, lean_object* v_params_4854_, lean_object* v_alt_4855_, lean_object* v_val_4856_, lean_object* v_ctorInfo_4857_, lean_object* v_toBind_4858_, lean_object* v_fields_4859_, lean_object* v_tgt_4860_){
_start:
{
lean_object* v___x_4861_; lean_object* v___f_4862_; lean_object* v___x_4863_; lean_object* v___x_4864_; lean_object* v___x_4865_; lean_object* v___x_4866_; lean_object* v___x_4867_; lean_object* v___x_4868_; 
v___x_4861_ = lean_box(v___x_4850_);
lean_inc_ref(v_fields_4859_);
v___f_4862_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCasesOnAppAux___redArg___lam__3___boxed), 4, 3);
lean_closure_set(v___f_4862_, 0, v_fields_4859_);
lean_closure_set(v___f_4862_, 1, v___x_4861_);
lean_closure_set(v___f_4862_, 2, v_inst_4851_);
v___x_4863_ = l_Lean_Expr_const___override(v_a_4852_, v_us_4853_);
v___x_4864_ = l_Lean_mkAppN(v___x_4863_, v_params_4854_);
v___x_4865_ = l_Lean_mkAppN(v___x_4864_, v_fields_4859_);
v___x_4866_ = l_Lean_Expr_headBeta(v_tgt_4860_);
v___x_4867_ = lean_apply_5(v_alt_4855_, v_val_4856_, v_ctorInfo_4857_, v_fields_4859_, v___x_4865_, v___x_4866_);
v___x_4868_ = lean_apply_4(v_toBind_4858_, lean_box(0), lean_box(0), v___x_4867_, v___f_4862_);
return v___x_4868_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__4___boxed(lean_object* v___x_4869_, lean_object* v_inst_4870_, lean_object* v_a_4871_, lean_object* v_us_4872_, lean_object* v_params_4873_, lean_object* v_alt_4874_, lean_object* v_val_4875_, lean_object* v_ctorInfo_4876_, lean_object* v_toBind_4877_, lean_object* v_fields_4878_, lean_object* v_tgt_4879_){
_start:
{
uint8_t v___x_1104__boxed_4880_; lean_object* v_res_4881_; 
v___x_1104__boxed_4880_ = lean_unbox(v___x_4869_);
v_res_4881_ = l_Lean_Meta_mkCasesOnAppAux___redArg___lam__4(v___x_1104__boxed_4880_, v_inst_4870_, v_a_4871_, v_us_4872_, v_params_4873_, v_alt_4874_, v_val_4875_, v_ctorInfo_4876_, v_toBind_4877_, v_fields_4878_, v_tgt_4879_);
lean_dec_ref(v_tgt_4879_);
lean_dec_ref(v_params_4873_);
return v_res_4881_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__5(uint8_t v___x_4882_, lean_object* v_inst_4883_, lean_object* v_a_4884_, lean_object* v_us_4885_, lean_object* v_params_4886_, lean_object* v_alt_4887_, lean_object* v_val_4888_, lean_object* v_toBind_4889_, lean_object* v_inst_4890_, lean_object* v_inst_4891_, lean_object* v_binderType_4892_, lean_object* v___f_4893_, lean_object* v_ctorInfo_4894_){
_start:
{
lean_object* v_numFields_4895_; lean_object* v___x_4896_; lean_object* v___f_4897_; lean_object* v___x_4898_; lean_object* v___x_4899_; lean_object* v___x_4900_; 
v_numFields_4895_ = lean_ctor_get(v_ctorInfo_4894_, 4);
lean_inc(v_numFields_4895_);
v___x_4896_ = lean_box(v___x_4882_);
lean_inc(v_toBind_4889_);
v___f_4897_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCasesOnAppAux___redArg___lam__4___boxed), 11, 9);
lean_closure_set(v___f_4897_, 0, v___x_4896_);
lean_closure_set(v___f_4897_, 1, v_inst_4883_);
lean_closure_set(v___f_4897_, 2, v_a_4884_);
lean_closure_set(v___f_4897_, 3, v_us_4885_);
lean_closure_set(v___f_4897_, 4, v_params_4886_);
lean_closure_set(v___f_4897_, 5, v_alt_4887_);
lean_closure_set(v___f_4897_, 6, v_val_4888_);
lean_closure_set(v___f_4897_, 7, v_ctorInfo_4894_);
lean_closure_set(v___f_4897_, 8, v_toBind_4889_);
v___x_4898_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4898_, 0, v_numFields_4895_);
v___x_4899_ = l_Lean_Meta_forallBoundedTelescope___redArg(v_inst_4890_, v_inst_4891_, v_binderType_4892_, v___x_4898_, v___f_4897_, v___x_4882_, v___x_4882_);
v___x_4900_ = lean_apply_4(v_toBind_4889_, lean_box(0), lean_box(0), v___x_4899_, v___f_4893_);
return v___x_4900_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__5___boxed(lean_object* v___x_4901_, lean_object* v_inst_4902_, lean_object* v_a_4903_, lean_object* v_us_4904_, lean_object* v_params_4905_, lean_object* v_alt_4906_, lean_object* v_val_4907_, lean_object* v_toBind_4908_, lean_object* v_inst_4909_, lean_object* v_inst_4910_, lean_object* v_binderType_4911_, lean_object* v___f_4912_, lean_object* v_ctorInfo_4913_){
_start:
{
uint8_t v___x_1132__boxed_4914_; lean_object* v_res_4915_; 
v___x_1132__boxed_4914_ = lean_unbox(v___x_4901_);
v_res_4915_ = l_Lean_Meta_mkCasesOnAppAux___redArg___lam__5(v___x_1132__boxed_4914_, v_inst_4902_, v_a_4903_, v_us_4904_, v_params_4905_, v_alt_4906_, v_val_4907_, v_toBind_4908_, v_inst_4909_, v_inst_4910_, v_binderType_4911_, v___f_4912_, v_ctorInfo_4913_);
return v_res_4915_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__6(lean_object* v_fst_4916_, lean_object* v_snd_4917_, lean_object* v_toPure_4918_, lean_object* v_____r_4919_){
_start:
{
lean_object* v___x_4920_; lean_object* v___x_4921_; lean_object* v___x_4922_; 
v___x_4920_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4920_, 0, v_fst_4916_);
lean_ctor_set(v___x_4920_, 1, v_snd_4917_);
v___x_4921_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4921_, 0, v___x_4920_);
v___x_4922_ = lean_apply_2(v_toPure_4918_, lean_box(0), v___x_4921_);
return v___x_4922_;
}
}
static lean_object* _init_l_Lean_Meta_mkCasesOnAppAux___redArg___lam__7___closed__1(void){
_start:
{
lean_object* v___x_4924_; lean_object* v___x_4925_; lean_object* v___x_4926_; lean_object* v___x_4927_; lean_object* v___x_4928_; lean_object* v___x_4929_; 
v___x_4924_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__2));
v___x_4925_ = lean_unsigned_to_nat(47u);
v___x_4926_ = lean_unsigned_to_nat(569u);
v___x_4927_ = ((lean_object*)(l_Lean_Meta_mkCasesOnAppAux___redArg___lam__7___closed__0));
v___x_4928_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__0));
v___x_4929_ = l_mkPanicMessageWithDecl(v___x_4928_, v___x_4927_, v___x_4926_, v___x_4925_, v___x_4924_);
return v___x_4929_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__7(lean_object* v_toPure_4930_, uint8_t v___x_4931_, lean_object* v_inst_4932_, lean_object* v_us_4933_, lean_object* v_params_4934_, lean_object* v_alt_4935_, lean_object* v_val_4936_, lean_object* v_toBind_4937_, lean_object* v_inst_4938_, lean_object* v_inst_4939_, lean_object* v_inst_4940_, lean_object* v_inst_4941_, lean_object* v___x_4942_, lean_object* v_a_4943_, lean_object* v_x_4944_, lean_object* v___y_4945_){
_start:
{
lean_object* v_fst_4946_; 
v_fst_4946_ = lean_ctor_get(v___y_4945_, 0);
lean_inc(v_fst_4946_);
if (lean_obj_tag(v_fst_4946_) == 7)
{
lean_object* v_snd_4947_; lean_object* v_binderType_4948_; lean_object* v_body_4949_; lean_object* v___f_4950_; lean_object* v___x_4951_; lean_object* v___f_4952_; lean_object* v___x_4953_; lean_object* v___x_4954_; 
v_snd_4947_ = lean_ctor_get(v___y_4945_, 1);
lean_inc(v_snd_4947_);
lean_dec_ref(v___y_4945_);
v_binderType_4948_ = lean_ctor_get(v_fst_4946_, 1);
lean_inc_ref(v_binderType_4948_);
v_body_4949_ = lean_ctor_get(v_fst_4946_, 2);
lean_inc_ref(v_body_4949_);
lean_dec_ref_known(v_fst_4946_, 3);
v___f_4950_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCasesOnAppAux___redArg___lam__2), 4, 3);
lean_closure_set(v___f_4950_, 0, v_snd_4947_);
lean_closure_set(v___f_4950_, 1, v_body_4949_);
lean_closure_set(v___f_4950_, 2, v_toPure_4930_);
v___x_4951_ = lean_box(v___x_4931_);
lean_inc_ref(v_inst_4939_);
lean_inc(v_toBind_4937_);
lean_inc(v_a_4943_);
v___f_4952_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCasesOnAppAux___redArg___lam__5___boxed), 13, 12);
lean_closure_set(v___f_4952_, 0, v___x_4951_);
lean_closure_set(v___f_4952_, 1, v_inst_4932_);
lean_closure_set(v___f_4952_, 2, v_a_4943_);
lean_closure_set(v___f_4952_, 3, v_us_4933_);
lean_closure_set(v___f_4952_, 4, v_params_4934_);
lean_closure_set(v___f_4952_, 5, v_alt_4935_);
lean_closure_set(v___f_4952_, 6, v_val_4936_);
lean_closure_set(v___f_4952_, 7, v_toBind_4937_);
lean_closure_set(v___f_4952_, 8, v_inst_4938_);
lean_closure_set(v___f_4952_, 9, v_inst_4939_);
lean_closure_set(v___f_4952_, 10, v_binderType_4948_);
lean_closure_set(v___f_4952_, 11, v___f_4950_);
v___x_4953_ = l_Lean_getConstInfoCtor___redArg(v_inst_4939_, v_inst_4940_, v_inst_4941_, v_a_4943_);
v___x_4954_ = lean_apply_4(v_toBind_4937_, lean_box(0), lean_box(0), v___x_4953_, v___f_4952_);
return v___x_4954_;
}
else
{
lean_object* v_snd_4955_; lean_object* v___f_4956_; lean_object* v___x_4957_; lean_object* v___x_4958_; lean_object* v___x_4959_; 
lean_dec(v_a_4943_);
lean_dec_ref(v_inst_4941_);
lean_dec_ref(v_inst_4940_);
lean_dec_ref(v_inst_4939_);
lean_dec_ref(v_inst_4938_);
lean_dec_ref(v_val_4936_);
lean_dec(v_alt_4935_);
lean_dec_ref(v_params_4934_);
lean_dec(v_us_4933_);
lean_dec(v_inst_4932_);
v_snd_4955_ = lean_ctor_get(v___y_4945_, 1);
lean_inc(v_snd_4955_);
lean_dec_ref(v___y_4945_);
v___f_4956_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCasesOnAppAux___redArg___lam__6), 4, 3);
lean_closure_set(v___f_4956_, 0, v_fst_4946_);
lean_closure_set(v___f_4956_, 1, v_snd_4955_);
lean_closure_set(v___f_4956_, 2, v_toPure_4930_);
v___x_4957_ = lean_obj_once(&l_Lean_Meta_mkCasesOnAppAux___redArg___lam__7___closed__1, &l_Lean_Meta_mkCasesOnAppAux___redArg___lam__7___closed__1_once, _init_l_Lean_Meta_mkCasesOnAppAux___redArg___lam__7___closed__1);
v___x_4958_ = l_panic___redArg(v___x_4942_, v___x_4957_);
v___x_4959_ = lean_apply_4(v_toBind_4937_, lean_box(0), lean_box(0), v___x_4958_, v___f_4956_);
return v___x_4959_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__7___boxed(lean_object* v_toPure_4960_, lean_object* v___x_4961_, lean_object* v_inst_4962_, lean_object* v_us_4963_, lean_object* v_params_4964_, lean_object* v_alt_4965_, lean_object* v_val_4966_, lean_object* v_toBind_4967_, lean_object* v_inst_4968_, lean_object* v_inst_4969_, lean_object* v_inst_4970_, lean_object* v_inst_4971_, lean_object* v___x_4972_, lean_object* v_a_4973_, lean_object* v_x_4974_, lean_object* v___y_4975_){
_start:
{
uint8_t v___x_1190__boxed_4976_; lean_object* v_res_4977_; 
v___x_1190__boxed_4976_ = lean_unbox(v___x_4961_);
v_res_4977_ = l_Lean_Meta_mkCasesOnAppAux___redArg___lam__7(v_toPure_4960_, v___x_1190__boxed_4976_, v_inst_4962_, v_us_4963_, v_params_4964_, v_alt_4965_, v_val_4966_, v_toBind_4967_, v_inst_4968_, v_inst_4969_, v_inst_4970_, v_inst_4971_, v___x_4972_, v_a_4973_, v_x_4974_, v___y_4975_);
lean_dec(v___x_4972_);
return v_res_4977_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__8(lean_object* v_casesOnApp_4978_, lean_object* v_motive_4979_, lean_object* v_vars_4980_, lean_object* v_inst_4981_, lean_object* v___f_4982_, lean_object* v_ctors_4983_, lean_object* v_toBind_4984_, lean_object* v___f_4985_, lean_object* v_body_4986_){
_start:
{
lean_object* v___x_4987_; lean_object* v_casesOnApp_4988_; lean_object* v___x_4989_; lean_object* v___x_4990_; lean_object* v___x_4991_; 
v___x_4987_ = l_Lean_Expr_app___override(v_casesOnApp_4978_, v_motive_4979_);
v_casesOnApp_4988_ = l_Lean_mkAppN(v___x_4987_, v_vars_4980_);
v___x_4989_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4989_, 0, v_body_4986_);
lean_ctor_set(v___x_4989_, 1, v_casesOnApp_4988_);
v___x_4990_ = l_List_forIn_x27_loop___redArg(v_inst_4981_, v___f_4982_, v_ctors_4983_, v___x_4989_);
v___x_4991_ = lean_apply_4(v_toBind_4984_, lean_box(0), lean_box(0), v___x_4990_, v___f_4985_);
return v___x_4991_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__8___boxed(lean_object* v_casesOnApp_4992_, lean_object* v_motive_4993_, lean_object* v_vars_4994_, lean_object* v_inst_4995_, lean_object* v___f_4996_, lean_object* v_ctors_4997_, lean_object* v_toBind_4998_, lean_object* v___f_4999_, lean_object* v_body_5000_){
_start:
{
lean_object* v_res_5001_; 
v_res_5001_ = l_Lean_Meta_mkCasesOnAppAux___redArg___lam__8(v_casesOnApp_4992_, v_motive_4993_, v_vars_4994_, v_inst_4995_, v___f_4996_, v_ctors_4997_, v_toBind_4998_, v___f_4999_, v_body_5000_);
lean_dec(v_ctors_4997_);
lean_dec_ref(v_vars_4994_);
return v_res_5001_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__9(lean_object* v_body_5002_, lean_object* v_indices_5003_, lean_object* v_discr_5004_, lean_object* v_casesOnApp_5005_, lean_object* v_inst_5006_, lean_object* v___f_5007_, lean_object* v_ctors_5008_, lean_object* v_toBind_5009_, lean_object* v___f_5010_, lean_object* v_inst_5011_, lean_object* v_motive_5012_){
_start:
{
lean_object* v_body_5013_; lean_object* v_vars_5014_; lean_object* v___f_5015_; lean_object* v___x_5016_; lean_object* v___x_5017_; lean_object* v___x_5018_; 
v_body_5013_ = lean_expr_instantiate1(v_body_5002_, v_motive_5012_);
v_vars_5014_ = lean_array_push(v_indices_5003_, v_discr_5004_);
lean_inc(v_toBind_5009_);
lean_inc_ref(v_vars_5014_);
v___f_5015_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCasesOnAppAux___redArg___lam__8___boxed), 9, 8);
lean_closure_set(v___f_5015_, 0, v_casesOnApp_5005_);
lean_closure_set(v___f_5015_, 1, v_motive_5012_);
lean_closure_set(v___f_5015_, 2, v_vars_5014_);
lean_closure_set(v___f_5015_, 3, v_inst_5006_);
lean_closure_set(v___f_5015_, 4, v___f_5007_);
lean_closure_set(v___f_5015_, 5, v_ctors_5008_);
lean_closure_set(v___f_5015_, 6, v_toBind_5009_);
lean_closure_set(v___f_5015_, 7, v___f_5010_);
v___x_5016_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateForall___boxed), 7, 2);
lean_closure_set(v___x_5016_, 0, v_body_5013_);
lean_closure_set(v___x_5016_, 1, v_vars_5014_);
v___x_5017_ = lean_apply_2(v_inst_5011_, lean_box(0), v___x_5016_);
v___x_5018_ = lean_apply_4(v_toBind_5009_, lean_box(0), lean_box(0), v___x_5017_, v___f_5015_);
return v___x_5018_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__9___boxed(lean_object* v_body_5019_, lean_object* v_indices_5020_, lean_object* v_discr_5021_, lean_object* v_casesOnApp_5022_, lean_object* v_inst_5023_, lean_object* v___f_5024_, lean_object* v_ctors_5025_, lean_object* v_toBind_5026_, lean_object* v___f_5027_, lean_object* v_inst_5028_, lean_object* v_motive_5029_){
_start:
{
lean_object* v_res_5030_; 
v_res_5030_ = l_Lean_Meta_mkCasesOnAppAux___redArg___lam__9(v_body_5019_, v_indices_5020_, v_discr_5021_, v_casesOnApp_5022_, v_inst_5023_, v___f_5024_, v_ctors_5025_, v_toBind_5026_, v___f_5027_, v_inst_5028_, v_motive_5029_);
lean_dec_ref(v_body_5019_);
return v_res_5030_;
}
}
static lean_object* _init_l_Lean_Meta_mkCasesOnAppAux___redArg___lam__10___closed__0(void){
_start:
{
lean_object* v___x_5031_; lean_object* v___x_5032_; lean_object* v___x_5033_; lean_object* v___x_5034_; lean_object* v___x_5035_; lean_object* v___x_5036_; 
v___x_5031_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__2));
v___x_5032_ = lean_unsigned_to_nat(54u);
v___x_5033_ = lean_unsigned_to_nat(562u);
v___x_5034_ = ((lean_object*)(l_Lean_Meta_mkCasesOnAppAux___redArg___lam__7___closed__0));
v___x_5035_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__0));
v___x_5036_ = l_mkPanicMessageWithDecl(v___x_5035_, v___x_5034_, v___x_5033_, v___x_5032_, v___x_5031_);
return v___x_5036_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__10(lean_object* v_indices_5037_, lean_object* v_discr_5038_, lean_object* v_casesOnApp_5039_, lean_object* v_inst_5040_, lean_object* v___f_5041_, lean_object* v_ctors_5042_, lean_object* v_toBind_5043_, lean_object* v___f_5044_, lean_object* v_inst_5045_, lean_object* v_computeMotive_5046_, lean_object* v___x_5047_, lean_object* v_casesOnType_5048_){
_start:
{
if (lean_ptr_tag(v_casesOnType_5048_) == 7)
{
lean_object* v_binderType_5049_; lean_object* v_body_5050_; lean_object* v___f_5051_; lean_object* v___x_5052_; lean_object* v___x_5053_; 
v_binderType_5049_ = lean_ctor_get(v_casesOnType_5048_, 1);
lean_inc_ref(v_binderType_5049_);
v_body_5050_ = lean_ctor_get(v_casesOnType_5048_, 2);
lean_inc_ref(v_body_5050_);
lean_dec_ref_known(v_casesOnType_5048_, 3);
lean_inc(v_toBind_5043_);
lean_inc_ref(v_indices_5037_);
v___f_5051_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCasesOnAppAux___redArg___lam__9___boxed), 11, 10);
lean_closure_set(v___f_5051_, 0, v_body_5050_);
lean_closure_set(v___f_5051_, 1, v_indices_5037_);
lean_closure_set(v___f_5051_, 2, v_discr_5038_);
lean_closure_set(v___f_5051_, 3, v_casesOnApp_5039_);
lean_closure_set(v___f_5051_, 4, v_inst_5040_);
lean_closure_set(v___f_5051_, 5, v___f_5041_);
lean_closure_set(v___f_5051_, 6, v_ctors_5042_);
lean_closure_set(v___f_5051_, 7, v_toBind_5043_);
lean_closure_set(v___f_5051_, 8, v___f_5044_);
lean_closure_set(v___f_5051_, 9, v_inst_5045_);
v___x_5052_ = lean_apply_2(v_computeMotive_5046_, v_binderType_5049_, v_indices_5037_);
v___x_5053_ = lean_apply_4(v_toBind_5043_, lean_box(0), lean_box(0), v___x_5052_, v___f_5051_);
return v___x_5053_;
}
else
{
lean_object* v___x_5054_; lean_object* v___x_5055_; 
lean_dec_ref(v_casesOnType_5048_);
lean_dec(v_computeMotive_5046_);
lean_dec(v_inst_5045_);
lean_dec(v___f_5044_);
lean_dec(v_toBind_5043_);
lean_dec(v_ctors_5042_);
lean_dec(v___f_5041_);
lean_dec_ref(v_inst_5040_);
lean_dec_ref(v_casesOnApp_5039_);
lean_dec_ref(v_discr_5038_);
lean_dec_ref(v_indices_5037_);
v___x_5054_ = lean_obj_once(&l_Lean_Meta_mkCasesOnAppAux___redArg___lam__10___closed__0, &l_Lean_Meta_mkCasesOnAppAux___redArg___lam__10___closed__0_once, _init_l_Lean_Meta_mkCasesOnAppAux___redArg___lam__10___closed__0);
v___x_5055_ = l_panic___redArg(v___x_5047_, v___x_5054_);
return v___x_5055_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__10___boxed(lean_object* v_indices_5056_, lean_object* v_discr_5057_, lean_object* v_casesOnApp_5058_, lean_object* v_inst_5059_, lean_object* v___f_5060_, lean_object* v_ctors_5061_, lean_object* v_toBind_5062_, lean_object* v___f_5063_, lean_object* v_inst_5064_, lean_object* v_computeMotive_5065_, lean_object* v___x_5066_, lean_object* v_casesOnType_5067_){
_start:
{
lean_object* v_res_5068_; 
v_res_5068_ = l_Lean_Meta_mkCasesOnAppAux___redArg___lam__10(v_indices_5056_, v_discr_5057_, v_casesOnApp_5058_, v_inst_5059_, v___f_5060_, v_ctors_5061_, v_toBind_5062_, v___f_5063_, v_inst_5064_, v_computeMotive_5065_, v___x_5066_, v_casesOnType_5067_);
lean_dec(v___x_5066_);
return v_res_5068_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__11(lean_object* v___x_5069_, lean_object* v_params_5070_, lean_object* v_indices_5071_, lean_object* v_discr_5072_, lean_object* v_inst_5073_, lean_object* v___f_5074_, lean_object* v_ctors_5075_, lean_object* v_toBind_5076_, lean_object* v___f_5077_, lean_object* v_inst_5078_, lean_object* v_computeMotive_5079_, lean_object* v___x_5080_, lean_object* v_____r_5081_, lean_object* v_casesOnLevels_5082_){
_start:
{
lean_object* v___x_5083_; lean_object* v_casesOnApp_5084_; lean_object* v___f_5085_; lean_object* v___x_5086_; lean_object* v___x_5087_; lean_object* v___x_5088_; 
v___x_5083_ = l_Lean_Expr_const___override(v___x_5069_, v_casesOnLevels_5082_);
v_casesOnApp_5084_ = l_Lean_mkAppN(v___x_5083_, v_params_5070_);
lean_inc(v_inst_5078_);
lean_inc(v_toBind_5076_);
lean_inc_ref(v_casesOnApp_5084_);
v___f_5085_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCasesOnAppAux___redArg___lam__10___boxed), 12, 11);
lean_closure_set(v___f_5085_, 0, v_indices_5071_);
lean_closure_set(v___f_5085_, 1, v_discr_5072_);
lean_closure_set(v___f_5085_, 2, v_casesOnApp_5084_);
lean_closure_set(v___f_5085_, 3, v_inst_5073_);
lean_closure_set(v___f_5085_, 4, v___f_5074_);
lean_closure_set(v___f_5085_, 5, v_ctors_5075_);
lean_closure_set(v___f_5085_, 6, v_toBind_5076_);
lean_closure_set(v___f_5085_, 7, v___f_5077_);
lean_closure_set(v___f_5085_, 8, v_inst_5078_);
lean_closure_set(v___f_5085_, 9, v_computeMotive_5079_);
lean_closure_set(v___f_5085_, 10, v___x_5080_);
v___x_5086_ = lean_alloc_closure((void*)(l_Lean_Meta_inferType___boxed), 6, 1);
lean_closure_set(v___x_5086_, 0, v_casesOnApp_5084_);
v___x_5087_ = lean_apply_2(v_inst_5078_, lean_box(0), v___x_5086_);
v___x_5088_ = lean_apply_4(v_toBind_5076_, lean_box(0), lean_box(0), v___x_5087_, v___f_5085_);
return v___x_5088_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__11___boxed(lean_object* v___x_5089_, lean_object* v_params_5090_, lean_object* v_indices_5091_, lean_object* v_discr_5092_, lean_object* v_inst_5093_, lean_object* v___f_5094_, lean_object* v_ctors_5095_, lean_object* v_toBind_5096_, lean_object* v___f_5097_, lean_object* v_inst_5098_, lean_object* v_computeMotive_5099_, lean_object* v___x_5100_, lean_object* v_____r_5101_, lean_object* v_casesOnLevels_5102_){
_start:
{
lean_object* v_res_5103_; 
v_res_5103_ = l_Lean_Meta_mkCasesOnAppAux___redArg___lam__11(v___x_5089_, v_params_5090_, v_indices_5091_, v_discr_5092_, v_inst_5093_, v___f_5094_, v_ctors_5095_, v_toBind_5096_, v___f_5097_, v_inst_5098_, v_computeMotive_5099_, v___x_5100_, v_____r_5101_, v_casesOnLevels_5102_);
lean_dec_ref(v_params_5090_);
return v_res_5103_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__12(lean_object* v___f_5104_, lean_object* v_us_5105_, lean_object* v_____r_5106_){
_start:
{
lean_object* v___x_5107_; 
v___x_5107_ = lean_apply_2(v___f_5104_, v_____r_5106_, v_us_5105_);
return v___x_5107_;
}
}
static lean_object* _init_l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__1(void){
_start:
{
lean_object* v___x_5109_; lean_object* v___x_5110_; 
v___x_5109_ = ((lean_object*)(l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__0));
v___x_5110_ = l_Lean_stringToMessageData(v___x_5109_);
return v___x_5110_;
}
}
static lean_object* _init_l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__6(void){
_start:
{
lean_object* v___x_5118_; lean_object* v___x_5119_; 
v___x_5118_ = ((lean_object*)(l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__5));
v___x_5119_ = l_Lean_stringToMessageData(v___x_5118_);
return v___x_5119_;
}
}
static lean_object* _init_l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__8(void){
_start:
{
lean_object* v___x_5121_; lean_object* v___x_5122_; 
v___x_5121_ = ((lean_object*)(l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__7));
v___x_5122_ = l_Lean_stringToMessageData(v___x_5121_);
return v___x_5122_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13(lean_object* v_levelParams_5123_, lean_object* v_resultSort_5124_, lean_object* v_name_5125_, lean_object* v_inst_5126_, lean_object* v_inst_5127_, lean_object* v_toBind_5128_, lean_object* v___f_5129_, lean_object* v___f_5130_, lean_object* v_us_5131_, lean_object* v_casesOnVal_5132_){
_start:
{
lean_object* v_levelParams_5133_; lean_object* v___x_5134_; lean_object* v___x_5135_; lean_object* v___x_5136_; lean_object* v___x_5137_; uint8_t v___x_5138_; 
v_levelParams_5133_ = lean_ctor_get(v_casesOnVal_5132_, 1);
v___x_5134_ = l_List_lengthTR___redArg(v_levelParams_5133_);
v___x_5135_ = l_List_lengthTR___redArg(v_levelParams_5123_);
v___x_5136_ = lean_unsigned_to_nat(1u);
v___x_5137_ = lean_nat_add(v___x_5135_, v___x_5136_);
lean_dec(v___x_5135_);
v___x_5138_ = lean_nat_dec_eq(v___x_5134_, v___x_5137_);
lean_dec(v___x_5137_);
lean_dec(v___x_5134_);
if (v___x_5138_ == 0)
{
uint8_t v___x_5139_; 
v___x_5139_ = l_Lean_Level_isAlwaysZero(v_resultSort_5124_);
lean_dec(v_resultSort_5124_);
if (v___x_5139_ == 0)
{
lean_object* v___x_5140_; lean_object* v___x_5141_; lean_object* v___x_5142_; lean_object* v___x_5143_; lean_object* v___x_5144_; lean_object* v___x_5145_; lean_object* v___x_5146_; lean_object* v___x_5147_; lean_object* v___x_5148_; lean_object* v___x_5149_; lean_object* v___x_5150_; lean_object* v___x_5151_; 
lean_dec(v_us_5131_);
lean_dec(v___f_5130_);
v___x_5140_ = lean_obj_once(&l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__1, &l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__1_once, _init_l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__1);
v___x_5141_ = ((lean_object*)(l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__4));
v___x_5142_ = l_Lean_MessageData_ofConstName(v___x_5141_, v___x_5138_);
v___x_5143_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5143_, 0, v___x_5140_);
lean_ctor_set(v___x_5143_, 1, v___x_5142_);
v___x_5144_ = lean_obj_once(&l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__6, &l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__6_once, _init_l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__6);
v___x_5145_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5145_, 0, v___x_5143_);
lean_ctor_set(v___x_5145_, 1, v___x_5144_);
v___x_5146_ = l_Lean_MessageData_ofConstName(v_name_5125_, v___x_5138_);
v___x_5147_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5147_, 0, v___x_5145_);
lean_ctor_set(v___x_5147_, 1, v___x_5146_);
v___x_5148_ = lean_obj_once(&l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__8, &l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__8_once, _init_l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___closed__8);
v___x_5149_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5149_, 0, v___x_5147_);
lean_ctor_set(v___x_5149_, 1, v___x_5148_);
v___x_5150_ = l_Lean_throwError___redArg(v_inst_5126_, v_inst_5127_, v___x_5149_);
v___x_5151_ = lean_apply_4(v_toBind_5128_, lean_box(0), lean_box(0), v___x_5150_, v___f_5129_);
return v___x_5151_;
}
else
{
lean_object* v___x_5152_; lean_object* v___x_5153_; 
lean_dec(v___f_5129_);
lean_dec(v_toBind_5128_);
lean_dec_ref(v_inst_5127_);
lean_dec_ref(v_inst_5126_);
lean_dec(v_name_5125_);
v___x_5152_ = lean_box(0);
v___x_5153_ = lean_apply_2(v___f_5130_, v___x_5152_, v_us_5131_);
return v___x_5153_;
}
}
else
{
lean_object* v_casesOnLevels_5154_; lean_object* v___x_5155_; lean_object* v___x_5156_; 
lean_dec(v___f_5129_);
lean_dec(v_toBind_5128_);
lean_dec_ref(v_inst_5127_);
lean_dec_ref(v_inst_5126_);
lean_dec(v_name_5125_);
v_casesOnLevels_5154_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_casesOnLevels_5154_, 0, v_resultSort_5124_);
lean_ctor_set(v_casesOnLevels_5154_, 1, v_us_5131_);
v___x_5155_ = lean_box(0);
v___x_5156_ = lean_apply_2(v___f_5130_, v___x_5155_, v_casesOnLevels_5154_);
return v___x_5156_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___boxed(lean_object* v_levelParams_5157_, lean_object* v_resultSort_5158_, lean_object* v_name_5159_, lean_object* v_inst_5160_, lean_object* v_inst_5161_, lean_object* v_toBind_5162_, lean_object* v___f_5163_, lean_object* v___f_5164_, lean_object* v_us_5165_, lean_object* v_casesOnVal_5166_){
_start:
{
lean_object* v_res_5167_; 
v_res_5167_ = l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13(v_levelParams_5157_, v_resultSort_5158_, v_name_5159_, v_inst_5160_, v_inst_5161_, v_toBind_5162_, v___f_5163_, v___f_5164_, v_us_5165_, v_casesOnVal_5166_);
lean_dec_ref(v_casesOnVal_5166_);
lean_dec(v_levelParams_5157_);
return v_res_5167_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__14(lean_object* v_name_5168_, lean_object* v_params_5169_, lean_object* v_indices_5170_, lean_object* v_discr_5171_, lean_object* v_inst_5172_, lean_object* v___f_5173_, lean_object* v_ctors_5174_, lean_object* v_toBind_5175_, lean_object* v___f_5176_, lean_object* v_inst_5177_, lean_object* v_computeMotive_5178_, lean_object* v___x_5179_, lean_object* v_us_5180_, lean_object* v_levelParams_5181_, lean_object* v_inst_5182_, lean_object* v_inst_5183_, lean_object* v_resultSort_5184_){
_start:
{
lean_object* v___x_5185_; lean_object* v___f_5186_; lean_object* v___f_5187_; lean_object* v___f_5188_; lean_object* v___x_5189_; lean_object* v___x_5190_; 
lean_inc(v_name_5168_);
v___x_5185_ = l_Lean_mkCasesOnName(v_name_5168_);
lean_inc_n(v_toBind_5175_, 2);
lean_inc_ref_n(v_inst_5172_, 2);
lean_inc(v___x_5185_);
v___f_5186_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCasesOnAppAux___redArg___lam__11___boxed), 14, 12);
lean_closure_set(v___f_5186_, 0, v___x_5185_);
lean_closure_set(v___f_5186_, 1, v_params_5169_);
lean_closure_set(v___f_5186_, 2, v_indices_5170_);
lean_closure_set(v___f_5186_, 3, v_discr_5171_);
lean_closure_set(v___f_5186_, 4, v_inst_5172_);
lean_closure_set(v___f_5186_, 5, v___f_5173_);
lean_closure_set(v___f_5186_, 6, v_ctors_5174_);
lean_closure_set(v___f_5186_, 7, v_toBind_5175_);
lean_closure_set(v___f_5186_, 8, v___f_5176_);
lean_closure_set(v___f_5186_, 9, v_inst_5177_);
lean_closure_set(v___f_5186_, 10, v_computeMotive_5178_);
lean_closure_set(v___f_5186_, 11, v___x_5179_);
lean_inc(v_us_5180_);
lean_inc_ref(v___f_5186_);
v___f_5187_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCasesOnAppAux___redArg___lam__12), 3, 2);
lean_closure_set(v___f_5187_, 0, v___f_5186_);
lean_closure_set(v___f_5187_, 1, v_us_5180_);
lean_inc_ref(v_inst_5182_);
v___f_5188_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCasesOnAppAux___redArg___lam__13___boxed), 10, 9);
lean_closure_set(v___f_5188_, 0, v_levelParams_5181_);
lean_closure_set(v___f_5188_, 1, v_resultSort_5184_);
lean_closure_set(v___f_5188_, 2, v_name_5168_);
lean_closure_set(v___f_5188_, 3, v_inst_5172_);
lean_closure_set(v___f_5188_, 4, v_inst_5182_);
lean_closure_set(v___f_5188_, 5, v_toBind_5175_);
lean_closure_set(v___f_5188_, 6, v___f_5187_);
lean_closure_set(v___f_5188_, 7, v___f_5186_);
lean_closure_set(v___f_5188_, 8, v_us_5180_);
v___x_5189_ = l_Lean_getConstVal___redArg(v_inst_5172_, v_inst_5183_, v_inst_5182_, v___x_5185_);
v___x_5190_ = lean_apply_4(v_toBind_5175_, lean_box(0), lean_box(0), v___x_5189_, v___f_5188_);
return v___x_5190_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__14___boxed(lean_object** _args){
lean_object* v_name_5191_ = _args[0];
lean_object* v_params_5192_ = _args[1];
lean_object* v_indices_5193_ = _args[2];
lean_object* v_discr_5194_ = _args[3];
lean_object* v_inst_5195_ = _args[4];
lean_object* v___f_5196_ = _args[5];
lean_object* v_ctors_5197_ = _args[6];
lean_object* v_toBind_5198_ = _args[7];
lean_object* v___f_5199_ = _args[8];
lean_object* v_inst_5200_ = _args[9];
lean_object* v_computeMotive_5201_ = _args[10];
lean_object* v___x_5202_ = _args[11];
lean_object* v_us_5203_ = _args[12];
lean_object* v_levelParams_5204_ = _args[13];
lean_object* v_inst_5205_ = _args[14];
lean_object* v_inst_5206_ = _args[15];
lean_object* v_resultSort_5207_ = _args[16];
_start:
{
lean_object* v_res_5208_; 
v_res_5208_ = l_Lean_Meta_mkCasesOnAppAux___redArg___lam__14(v_name_5191_, v_params_5192_, v_indices_5193_, v_discr_5194_, v_inst_5195_, v___f_5196_, v_ctors_5197_, v_toBind_5198_, v___f_5199_, v_inst_5200_, v_computeMotive_5201_, v___x_5202_, v_us_5203_, v_levelParams_5204_, v_inst_5205_, v_inst_5206_, v_resultSort_5207_);
return v_res_5208_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__15(lean_object* v_declName_5209_, lean_object* v___f_5210_, lean_object* v_args_5211_, lean_object* v_toPure_5212_, lean_object* v_inst_5213_, lean_object* v_us_5214_, lean_object* v_alt_5215_, lean_object* v_toBind_5216_, lean_object* v_inst_5217_, lean_object* v_inst_5218_, lean_object* v_inst_5219_, lean_object* v_inst_5220_, lean_object* v___x_5221_, lean_object* v_discr_5222_, lean_object* v___f_5223_, lean_object* v_computeMotive_5224_, lean_object* v___x_5225_, lean_object* v_resultType_5226_, lean_object* v_____do__lift_5227_){
_start:
{
uint8_t v___x_5228_; lean_object* v___x_5229_; 
v___x_5228_ = 0;
v___x_5229_ = l_Lean_Environment_find_x3f(v_____do__lift_5227_, v_declName_5209_, v___x_5228_);
if (!lean_is_scalar(v___x_5229_))
{
lean_object* v_val_5232_; 
v_val_5232_ = lean_ctor_get(v___x_5229_, 0);
lean_inc(v_val_5232_);
lean_dec_ref_known(v___x_5229_, 1);
if (lean_obj_tag(v_val_5232_) == 5)
{
lean_object* v_val_5233_; lean_object* v_toConstantVal_5234_; lean_object* v_numParams_5235_; lean_object* v_ctors_5236_; lean_object* v_name_5237_; lean_object* v_levelParams_5238_; lean_object* v___x_5239_; lean_object* v_params_5240_; lean_object* v___x_5241_; lean_object* v___f_5242_; lean_object* v___x_5243_; lean_object* v_indices_5244_; lean_object* v___f_5245_; lean_object* v___x_5246_; lean_object* v___x_5247_; lean_object* v___x_5248_; 
lean_dec(v___f_5210_);
v_val_5233_ = lean_ctor_get(v_val_5232_, 0);
lean_inc_ref(v_val_5233_);
lean_dec_ref_known(v_val_5232_, 1);
v_toConstantVal_5234_ = lean_ctor_get(v_val_5233_, 0);
v_numParams_5235_ = lean_ctor_get(v_val_5233_, 1);
lean_inc_n(v_numParams_5235_, 2);
v_ctors_5236_ = lean_ctor_get(v_val_5233_, 4);
lean_inc(v_ctors_5236_);
v_name_5237_ = lean_ctor_get(v_toConstantVal_5234_, 0);
lean_inc(v_name_5237_);
v_levelParams_5238_ = lean_ctor_get(v_toConstantVal_5234_, 1);
lean_inc(v_levelParams_5238_);
v___x_5239_ = lean_unsigned_to_nat(0u);
v_params_5240_ = l_Array_extract___redArg(v_args_5211_, v___x_5239_, v_numParams_5235_);
v___x_5241_ = lean_box(v___x_5228_);
lean_inc_ref(v_inst_5220_);
lean_inc_ref(v_inst_5219_);
lean_inc_ref(v_inst_5218_);
lean_inc_n(v_toBind_5216_, 2);
lean_inc_ref(v_params_5240_);
lean_inc(v_us_5214_);
lean_inc_n(v_inst_5213_, 2);
v___f_5242_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCasesOnAppAux___redArg___lam__7___boxed), 16, 13);
lean_closure_set(v___f_5242_, 0, v_toPure_5212_);
lean_closure_set(v___f_5242_, 1, v___x_5241_);
lean_closure_set(v___f_5242_, 2, v_inst_5213_);
lean_closure_set(v___f_5242_, 3, v_us_5214_);
lean_closure_set(v___f_5242_, 4, v_params_5240_);
lean_closure_set(v___f_5242_, 5, v_alt_5215_);
lean_closure_set(v___f_5242_, 6, v_val_5233_);
lean_closure_set(v___f_5242_, 7, v_toBind_5216_);
lean_closure_set(v___f_5242_, 8, v_inst_5217_);
lean_closure_set(v___f_5242_, 9, v_inst_5218_);
lean_closure_set(v___f_5242_, 10, v_inst_5219_);
lean_closure_set(v___f_5242_, 11, v_inst_5220_);
lean_closure_set(v___f_5242_, 12, v___x_5221_);
v___x_5243_ = lean_array_get_size(v_args_5211_);
v_indices_5244_ = l_Array_extract___redArg(v_args_5211_, v_numParams_5235_, v___x_5243_);
v___f_5245_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCasesOnAppAux___redArg___lam__14___boxed), 17, 16);
lean_closure_set(v___f_5245_, 0, v_name_5237_);
lean_closure_set(v___f_5245_, 1, v_params_5240_);
lean_closure_set(v___f_5245_, 2, v_indices_5244_);
lean_closure_set(v___f_5245_, 3, v_discr_5222_);
lean_closure_set(v___f_5245_, 4, v_inst_5218_);
lean_closure_set(v___f_5245_, 5, v___f_5242_);
lean_closure_set(v___f_5245_, 6, v_ctors_5236_);
lean_closure_set(v___f_5245_, 7, v_toBind_5216_);
lean_closure_set(v___f_5245_, 8, v___f_5223_);
lean_closure_set(v___f_5245_, 9, v_inst_5213_);
lean_closure_set(v___f_5245_, 10, v_computeMotive_5224_);
lean_closure_set(v___f_5245_, 11, v___x_5225_);
lean_closure_set(v___f_5245_, 12, v_us_5214_);
lean_closure_set(v___f_5245_, 13, v_levelParams_5238_);
lean_closure_set(v___f_5245_, 14, v_inst_5220_);
lean_closure_set(v___f_5245_, 15, v_inst_5219_);
v___x_5246_ = lean_alloc_closure((void*)(l_Lean_Meta_getLevel___boxed), 6, 1);
lean_closure_set(v___x_5246_, 0, v_resultType_5226_);
v___x_5247_ = lean_apply_2(v_inst_5213_, lean_box(0), v___x_5246_);
v___x_5248_ = lean_apply_4(v_toBind_5216_, lean_box(0), lean_box(0), v___x_5247_, v___f_5245_);
return v___x_5248_;
}
else
{
lean_object* v___x_5249_; lean_object* v___x_5250_; 
lean_dec(v_val_5232_);
lean_dec_ref(v_resultType_5226_);
lean_dec(v___x_5225_);
lean_dec(v_computeMotive_5224_);
lean_dec(v___f_5223_);
lean_dec_ref(v_discr_5222_);
lean_dec(v___x_5221_);
lean_dec_ref(v_inst_5220_);
lean_dec_ref(v_inst_5219_);
lean_dec_ref(v_inst_5218_);
lean_dec_ref(v_inst_5217_);
lean_dec(v_toBind_5216_);
lean_dec(v_alt_5215_);
lean_dec(v_us_5214_);
lean_dec(v_inst_5213_);
lean_dec(v_toPure_5212_);
v___x_5249_ = lean_box(0);
v___x_5250_ = lean_apply_1(v___f_5210_, v___x_5249_);
return v___x_5250_;
}
}
else
{
lean_object* v___x_5230_; lean_object* v___x_5231_; 
lean_dec_ref(v_resultType_5226_);
lean_dec(v___x_5225_);
lean_dec(v_computeMotive_5224_);
lean_dec(v___f_5223_);
lean_dec_ref(v_discr_5222_);
lean_dec(v___x_5221_);
lean_dec_ref(v_inst_5220_);
lean_dec_ref(v_inst_5219_);
lean_dec_ref(v_inst_5218_);
lean_dec_ref(v_inst_5217_);
lean_dec(v_toBind_5216_);
lean_dec(v_alt_5215_);
lean_dec(v_us_5214_);
lean_dec(v_inst_5213_);
lean_dec(v_toPure_5212_);
v___x_5230_ = lean_box(0);
v___x_5231_ = lean_apply_1(v___f_5210_, v___x_5230_);
return v___x_5231_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__15___boxed(lean_object** _args){
lean_object* v_declName_5251_ = _args[0];
lean_object* v___f_5252_ = _args[1];
lean_object* v_args_5253_ = _args[2];
lean_object* v_toPure_5254_ = _args[3];
lean_object* v_inst_5255_ = _args[4];
lean_object* v_us_5256_ = _args[5];
lean_object* v_alt_5257_ = _args[6];
lean_object* v_toBind_5258_ = _args[7];
lean_object* v_inst_5259_ = _args[8];
lean_object* v_inst_5260_ = _args[9];
lean_object* v_inst_5261_ = _args[10];
lean_object* v_inst_5262_ = _args[11];
lean_object* v___x_5263_ = _args[12];
lean_object* v_discr_5264_ = _args[13];
lean_object* v___f_5265_ = _args[14];
lean_object* v_computeMotive_5266_ = _args[15];
lean_object* v___x_5267_ = _args[16];
lean_object* v_resultType_5268_ = _args[17];
lean_object* v_____do__lift_5269_ = _args[18];
_start:
{
lean_object* v_res_5270_; 
v_res_5270_ = l_Lean_Meta_mkCasesOnAppAux___redArg___lam__15(v_declName_5251_, v___f_5252_, v_args_5253_, v_toPure_5254_, v_inst_5255_, v_us_5256_, v_alt_5257_, v_toBind_5258_, v_inst_5259_, v_inst_5260_, v_inst_5261_, v_inst_5262_, v___x_5263_, v_discr_5264_, v___f_5265_, v_computeMotive_5266_, v___x_5267_, v_resultType_5268_, v_____do__lift_5269_);
lean_dec_ref(v_____do__lift_5269_);
lean_dec_ref(v_args_5253_);
lean_dec(v_declName_5251_);
return v_res_5270_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__16(lean_object* v_inst_5271_, lean_object* v_inst_5272_, lean_object* v_toPure_5273_, lean_object* v_alt_5274_, lean_object* v_toBind_5275_, lean_object* v_inst_5276_, lean_object* v_inst_5277_, lean_object* v_inst_5278_, lean_object* v___x_5279_, lean_object* v_discr_5280_, lean_object* v___f_5281_, lean_object* v_computeMotive_5282_, lean_object* v___x_5283_, lean_object* v_resultType_5284_, lean_object* v_discrType_5285_){
_start:
{
lean_object* v___f_5286_; lean_object* v_fn_5288_; lean_object* v_args_5289_; lean_object* v___x_5297_; uint8_t v___x_5298_; 
lean_inc(v_inst_5271_);
lean_inc_ref(v_discrType_5285_);
v___f_5286_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCasesOnAppAux___redArg___lam__1), 3, 2);
lean_closure_set(v___f_5286_, 0, v_discrType_5285_);
lean_closure_set(v___f_5286_, 1, v_inst_5271_);
v___x_5297_ = l_Lean_Expr_getAppFn(v_discrType_5285_);
v___x_5298_ = l_Lean_Expr_isApp(v_discrType_5285_);
if (v___x_5298_ == 0)
{
lean_object* v___x_5299_; 
v___x_5299_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__12));
v_fn_5288_ = v___x_5297_;
v_args_5289_ = v___x_5299_;
goto v___jp_5287_;
}
else
{
lean_object* v___x_5300_; lean_object* v___x_5301_; 
v___x_5300_ = l_Lean_Expr_getAppNumArgs(v_discrType_5285_);
v___x_5301_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_5300_, v_discrType_5285_);
lean_dec(v___x_5300_);
v_fn_5288_ = v___x_5297_;
v_args_5289_ = v___x_5301_;
goto v___jp_5287_;
}
v___jp_5287_:
{
if (lean_ptr_tag(v_fn_5288_) == 4)
{
lean_object* v_declName_5290_; lean_object* v_us_5291_; lean_object* v_getEnv_5292_; lean_object* v___f_5293_; lean_object* v___x_5294_; 
lean_dec_ref(v_discrType_5285_);
v_declName_5290_ = lean_ctor_get(v_fn_5288_, 0);
lean_inc(v_declName_5290_);
v_us_5291_ = lean_ctor_get(v_fn_5288_, 1);
lean_inc(v_us_5291_);
lean_dec_ref_known(v_fn_5288_, 2);
v_getEnv_5292_ = lean_ctor_get(v_inst_5272_, 0);
lean_inc(v_getEnv_5292_);
lean_inc(v_toBind_5275_);
v___f_5293_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCasesOnAppAux___redArg___lam__15___boxed), 19, 18);
lean_closure_set(v___f_5293_, 0, v_declName_5290_);
lean_closure_set(v___f_5293_, 1, v___f_5286_);
lean_closure_set(v___f_5293_, 2, v_args_5289_);
lean_closure_set(v___f_5293_, 3, v_toPure_5273_);
lean_closure_set(v___f_5293_, 4, v_inst_5271_);
lean_closure_set(v___f_5293_, 5, v_us_5291_);
lean_closure_set(v___f_5293_, 6, v_alt_5274_);
lean_closure_set(v___f_5293_, 7, v_toBind_5275_);
lean_closure_set(v___f_5293_, 8, v_inst_5276_);
lean_closure_set(v___f_5293_, 9, v_inst_5277_);
lean_closure_set(v___f_5293_, 10, v_inst_5272_);
lean_closure_set(v___f_5293_, 11, v_inst_5278_);
lean_closure_set(v___f_5293_, 12, v___x_5279_);
lean_closure_set(v___f_5293_, 13, v_discr_5280_);
lean_closure_set(v___f_5293_, 14, v___f_5281_);
lean_closure_set(v___f_5293_, 15, v_computeMotive_5282_);
lean_closure_set(v___f_5293_, 16, v___x_5283_);
lean_closure_set(v___f_5293_, 17, v_resultType_5284_);
v___x_5294_ = lean_apply_4(v_toBind_5275_, lean_box(0), lean_box(0), v_getEnv_5292_, v___f_5293_);
return v___x_5294_;
}
else
{
lean_object* v___x_5295_; lean_object* v___x_5296_; 
lean_dec_ref(v_args_5289_);
lean_dec_ref(v_fn_5288_);
lean_dec_ref(v___f_5286_);
lean_dec_ref(v_resultType_5284_);
lean_dec(v___x_5283_);
lean_dec(v_computeMotive_5282_);
lean_dec(v___f_5281_);
lean_dec_ref(v_discr_5280_);
lean_dec(v___x_5279_);
lean_dec_ref(v_inst_5278_);
lean_dec_ref(v_inst_5277_);
lean_dec_ref(v_inst_5276_);
lean_dec(v_toBind_5275_);
lean_dec(v_alt_5274_);
lean_dec(v_toPure_5273_);
lean_dec_ref(v_inst_5272_);
v___x_5295_ = lean_box(0);
v___x_5296_ = l_Lean_Meta_mkCasesOnAppAux___redArg___lam__1(v_discrType_5285_, v_inst_5271_, v___x_5295_);
return v___x_5296_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg___lam__17(lean_object* v_inst_5302_, lean_object* v_toBind_5303_, lean_object* v___f_5304_, lean_object* v_____do__lift_5305_){
_start:
{
lean_object* v___x_5306_; lean_object* v___x_5307_; lean_object* v___x_5308_; 
v___x_5306_ = lean_alloc_closure((void*)(l_Lean_Meta_whnfD___boxed), 6, 1);
lean_closure_set(v___x_5306_, 0, v_____do__lift_5305_);
v___x_5307_ = lean_apply_2(v_inst_5302_, lean_box(0), v___x_5306_);
v___x_5308_ = lean_apply_4(v_toBind_5303_, lean_box(0), lean_box(0), v___x_5307_, v___f_5304_);
return v___x_5308_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux___redArg(lean_object* v_inst_5309_, lean_object* v_inst_5310_, lean_object* v_inst_5311_, lean_object* v_inst_5312_, lean_object* v_inst_5313_, lean_object* v_discr_5314_, lean_object* v_resultType_5315_, lean_object* v_alt_5316_, lean_object* v_computeMotive_5317_){
_start:
{
lean_object* v_toApplicative_5318_; lean_object* v_toBind_5319_; lean_object* v_toPure_5320_; lean_object* v___x_5321_; lean_object* v___x_5322_; lean_object* v___x_5323_; lean_object* v___x_5324_; lean_object* v___f_5325_; lean_object* v___x_5326_; lean_object* v___x_5327_; lean_object* v___f_5328_; lean_object* v___f_5329_; lean_object* v___x_5330_; 
v_toApplicative_5318_ = lean_ctor_get(v_inst_5309_, 0);
v_toBind_5319_ = lean_ctor_get(v_inst_5309_, 1);
lean_inc_n(v_toBind_5319_, 3);
v_toPure_5320_ = lean_ctor_get(v_toApplicative_5318_, 1);
lean_inc_n(v_toPure_5320_, 2);
v___x_5321_ = lean_box(0);
v___x_5322_ = l_Lean_instInhabitedExpr;
lean_inc_ref(v_discr_5314_);
v___x_5323_ = lean_alloc_closure((void*)(l_Lean_Meta_inferType___boxed), 6, 1);
lean_closure_set(v___x_5323_, 0, v_discr_5314_);
lean_inc_n(v_inst_5313_, 2);
v___x_5324_ = lean_apply_2(v_inst_5313_, lean_box(0), v___x_5323_);
v___f_5325_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCasesOnAppAux___redArg___lam__0), 2, 1);
lean_closure_set(v___f_5325_, 0, v_toPure_5320_);
lean_inc_ref_n(v_inst_5309_, 2);
v___x_5326_ = l_instInhabitedOfMonad___redArg(v_inst_5309_, v___x_5321_);
v___x_5327_ = l_instInhabitedOfMonad___redArg(v_inst_5309_, v___x_5322_);
v___f_5328_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCasesOnAppAux___redArg___lam__16), 15, 14);
lean_closure_set(v___f_5328_, 0, v_inst_5313_);
lean_closure_set(v___f_5328_, 1, v_inst_5310_);
lean_closure_set(v___f_5328_, 2, v_toPure_5320_);
lean_closure_set(v___f_5328_, 3, v_alt_5316_);
lean_closure_set(v___f_5328_, 4, v_toBind_5319_);
lean_closure_set(v___f_5328_, 5, v_inst_5312_);
lean_closure_set(v___f_5328_, 6, v_inst_5309_);
lean_closure_set(v___f_5328_, 7, v_inst_5311_);
lean_closure_set(v___f_5328_, 8, v___x_5326_);
lean_closure_set(v___f_5328_, 9, v_discr_5314_);
lean_closure_set(v___f_5328_, 10, v___f_5325_);
lean_closure_set(v___f_5328_, 11, v_computeMotive_5317_);
lean_closure_set(v___f_5328_, 12, v___x_5327_);
lean_closure_set(v___f_5328_, 13, v_resultType_5315_);
v___f_5329_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCasesOnAppAux___redArg___lam__17), 4, 3);
lean_closure_set(v___f_5329_, 0, v_inst_5313_);
lean_closure_set(v___f_5329_, 1, v_toBind_5319_);
lean_closure_set(v___f_5329_, 2, v___f_5328_);
v___x_5330_ = lean_apply_4(v_toBind_5319_, lean_box(0), lean_box(0), v___x_5324_, v___f_5329_);
return v___x_5330_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCasesOnAppAux(lean_object* v_m_5331_, lean_object* v_inst_5332_, lean_object* v_inst_5333_, lean_object* v_inst_5334_, lean_object* v_inst_5335_, lean_object* v_inst_5336_, lean_object* v_discr_5337_, lean_object* v_resultType_5338_, lean_object* v_alt_5339_, lean_object* v_computeMotive_5340_){
_start:
{
lean_object* v___x_5341_; 
v___x_5341_ = l_Lean_Meta_mkCasesOnAppAux___redArg(v_inst_5332_, v_inst_5333_, v_inst_5334_, v_inst_5335_, v_inst_5336_, v_discr_5337_, v_resultType_5338_, v_alt_5339_, v_computeMotive_5340_);
return v___x_5341_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCases___redArg___lam__0(lean_object* v_alt_5342_, lean_object* v_ival_5343_, lean_object* v_cval_5344_, lean_object* v_fields_5345_, lean_object* v_ctorApp_5346_, lean_object* v_x_5347_){
_start:
{
lean_object* v___x_5348_; 
v___x_5348_ = lean_apply_4(v_alt_5342_, v_ival_5343_, v_cval_5344_, v_fields_5345_, v_ctorApp_5346_);
return v___x_5348_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCases___redArg___lam__0___boxed(lean_object* v_alt_5349_, lean_object* v_ival_5350_, lean_object* v_cval_5351_, lean_object* v_fields_5352_, lean_object* v_ctorApp_5353_, lean_object* v_x_5354_){
_start:
{
lean_object* v_res_5355_; 
v_res_5355_ = l_Lean_Meta_mkNondepCases___redArg___lam__0(v_alt_5349_, v_ival_5350_, v_cval_5351_, v_fields_5352_, v_ctorApp_5353_, v_x_5354_);
lean_dec_ref(v_x_5354_);
return v_res_5355_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCases___redArg___lam__1(lean_object* v_resultType_5356_, lean_object* v_inst_5357_, lean_object* v_xs_5358_, lean_object* v_x_5359_){
_start:
{
uint8_t v___x_5360_; uint8_t v___x_5361_; uint8_t v___x_5362_; lean_object* v___x_5363_; lean_object* v___x_5364_; lean_object* v___x_5365_; lean_object* v___x_5366_; lean_object* v___x_5367_; lean_object* v___x_5368_; lean_object* v___x_5369_; 
v___x_5360_ = 0;
v___x_5361_ = 1;
v___x_5362_ = 1;
v___x_5363_ = lean_box(v___x_5360_);
v___x_5364_ = lean_box(v___x_5361_);
v___x_5365_ = lean_box(v___x_5360_);
v___x_5366_ = lean_box(v___x_5361_);
v___x_5367_ = lean_box(v___x_5362_);
v___x_5368_ = lean_alloc_closure((void*)(l_Lean_Meta_mkLambdaFVars___boxed), 12, 7);
lean_closure_set(v___x_5368_, 0, v_xs_5358_);
lean_closure_set(v___x_5368_, 1, v_resultType_5356_);
lean_closure_set(v___x_5368_, 2, v___x_5363_);
lean_closure_set(v___x_5368_, 3, v___x_5364_);
lean_closure_set(v___x_5368_, 4, v___x_5365_);
lean_closure_set(v___x_5368_, 5, v___x_5366_);
lean_closure_set(v___x_5368_, 6, v___x_5367_);
v___x_5369_ = lean_apply_2(v_inst_5357_, lean_box(0), v___x_5368_);
return v___x_5369_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCases___redArg___lam__1___boxed(lean_object* v_resultType_5370_, lean_object* v_inst_5371_, lean_object* v_xs_5372_, lean_object* v_x_5373_){
_start:
{
lean_object* v_res_5374_; 
v_res_5374_ = l_Lean_Meta_mkNondepCases___redArg___lam__1(v_resultType_5370_, v_inst_5371_, v_xs_5372_, v_x_5373_);
lean_dec_ref(v_x_5373_);
return v_res_5374_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCases___redArg___lam__2(lean_object* v_inst_5375_, lean_object* v_inst_5376_, lean_object* v___f_5377_, lean_object* v_motiveType_5378_, lean_object* v_x_5379_){
_start:
{
uint8_t v___x_5380_; lean_object* v___x_5381_; 
v___x_5380_ = 0;
v___x_5381_ = l_Lean_Meta_forallTelescope___redArg(v_inst_5375_, v_inst_5376_, v_motiveType_5378_, v___f_5377_, v___x_5380_);
return v___x_5381_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCases___redArg___lam__2___boxed(lean_object* v_inst_5382_, lean_object* v_inst_5383_, lean_object* v___f_5384_, lean_object* v_motiveType_5385_, lean_object* v_x_5386_){
_start:
{
lean_object* v_res_5387_; 
v_res_5387_ = l_Lean_Meta_mkNondepCases___redArg___lam__2(v_inst_5382_, v_inst_5383_, v___f_5384_, v_motiveType_5385_, v_x_5386_);
lean_dec_ref(v_x_5386_);
return v_res_5387_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCases___redArg(lean_object* v_inst_5388_, lean_object* v_inst_5389_, lean_object* v_inst_5390_, lean_object* v_inst_5391_, lean_object* v_inst_5392_, lean_object* v_discr_5393_, lean_object* v_resultType_5394_, lean_object* v_alt_5395_){
_start:
{
lean_object* v___f_5396_; lean_object* v___f_5397_; lean_object* v___f_5398_; lean_object* v___x_5399_; 
v___f_5396_ = lean_alloc_closure((void*)(l_Lean_Meta_mkNondepCases___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_5396_, 0, v_alt_5395_);
lean_inc(v_inst_5392_);
lean_inc_ref(v_resultType_5394_);
v___f_5397_ = lean_alloc_closure((void*)(l_Lean_Meta_mkNondepCases___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_5397_, 0, v_resultType_5394_);
lean_closure_set(v___f_5397_, 1, v_inst_5392_);
lean_inc_ref(v_inst_5388_);
lean_inc_ref(v_inst_5391_);
v___f_5398_ = lean_alloc_closure((void*)(l_Lean_Meta_mkNondepCases___redArg___lam__2___boxed), 5, 3);
lean_closure_set(v___f_5398_, 0, v_inst_5391_);
lean_closure_set(v___f_5398_, 1, v_inst_5388_);
lean_closure_set(v___f_5398_, 2, v___f_5397_);
v___x_5399_ = l_Lean_Meta_mkCasesOnAppAux___redArg(v_inst_5388_, v_inst_5389_, v_inst_5390_, v_inst_5391_, v_inst_5392_, v_discr_5393_, v_resultType_5394_, v___f_5396_, v___f_5398_);
return v___x_5399_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCases(lean_object* v_m_5400_, lean_object* v_inst_5401_, lean_object* v_inst_5402_, lean_object* v_inst_5403_, lean_object* v_inst_5404_, lean_object* v_inst_5405_, lean_object* v_discr_5406_, lean_object* v_resultType_5407_, lean_object* v_alt_5408_){
_start:
{
lean_object* v___x_5409_; 
v___x_5409_ = l_Lean_Meta_mkNondepCases___redArg(v_inst_5401_, v_inst_5402_, v_inst_5403_, v_inst_5404_, v_inst_5405_, v_discr_5406_, v_resultType_5407_, v_alt_5408_);
return v___x_5409_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkDepCases___redArg___lam__0(lean_object* v_discr_5410_, lean_object* v_resultType_5411_, lean_object* v_inst_5412_, lean_object* v_x_5413_, lean_object* v_indices_5414_){
_start:
{
lean_object* v___x_5415_; uint8_t v___x_5416_; uint8_t v___x_5417_; uint8_t v___x_5418_; lean_object* v___x_5419_; lean_object* v___x_5420_; lean_object* v___x_5421_; lean_object* v___x_5422_; lean_object* v___x_5423_; lean_object* v___x_5424_; lean_object* v___x_5425_; 
v___x_5415_ = lean_array_push(v_indices_5414_, v_discr_5410_);
v___x_5416_ = 0;
v___x_5417_ = 1;
v___x_5418_ = 1;
v___x_5419_ = lean_box(v___x_5416_);
v___x_5420_ = lean_box(v___x_5417_);
v___x_5421_ = lean_box(v___x_5416_);
v___x_5422_ = lean_box(v___x_5417_);
v___x_5423_ = lean_box(v___x_5418_);
v___x_5424_ = lean_alloc_closure((void*)(l_Lean_Meta_mkLambdaFVars___boxed), 12, 7);
lean_closure_set(v___x_5424_, 0, v___x_5415_);
lean_closure_set(v___x_5424_, 1, v_resultType_5411_);
lean_closure_set(v___x_5424_, 2, v___x_5419_);
lean_closure_set(v___x_5424_, 3, v___x_5420_);
lean_closure_set(v___x_5424_, 4, v___x_5421_);
lean_closure_set(v___x_5424_, 5, v___x_5422_);
lean_closure_set(v___x_5424_, 6, v___x_5423_);
v___x_5425_ = lean_apply_2(v_inst_5412_, lean_box(0), v___x_5424_);
return v___x_5425_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkDepCases___redArg___lam__0___boxed(lean_object* v_discr_5426_, lean_object* v_resultType_5427_, lean_object* v_inst_5428_, lean_object* v_x_5429_, lean_object* v_indices_5430_){
_start:
{
lean_object* v_res_5431_; 
v_res_5431_ = l_Lean_Meta_mkDepCases___redArg___lam__0(v_discr_5426_, v_resultType_5427_, v_inst_5428_, v_x_5429_, v_indices_5430_);
lean_dec_ref(v_x_5429_);
return v_res_5431_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkDepCases___redArg(lean_object* v_inst_5432_, lean_object* v_inst_5433_, lean_object* v_inst_5434_, lean_object* v_inst_5435_, lean_object* v_inst_5436_, lean_object* v_discr_5437_, lean_object* v_resultType_5438_, lean_object* v_alt_5439_){
_start:
{
lean_object* v___f_5440_; lean_object* v___x_5441_; 
lean_inc(v_inst_5436_);
lean_inc_ref(v_resultType_5438_);
lean_inc_ref(v_discr_5437_);
v___f_5440_ = lean_alloc_closure((void*)(l_Lean_Meta_mkDepCases___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_5440_, 0, v_discr_5437_);
lean_closure_set(v___f_5440_, 1, v_resultType_5438_);
lean_closure_set(v___f_5440_, 2, v_inst_5436_);
v___x_5441_ = l_Lean_Meta_mkCasesOnAppAux___redArg(v_inst_5432_, v_inst_5433_, v_inst_5434_, v_inst_5435_, v_inst_5436_, v_discr_5437_, v_resultType_5438_, v_alt_5439_, v___f_5440_);
return v___x_5441_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkDepCases(lean_object* v_m_5442_, lean_object* v_inst_5443_, lean_object* v_inst_5444_, lean_object* v_inst_5445_, lean_object* v_inst_5446_, lean_object* v_inst_5447_, lean_object* v_discr_5448_, lean_object* v_resultType_5449_, lean_object* v_alt_5450_){
_start:
{
lean_object* v___x_5451_; 
v___x_5451_ = l_Lean_Meta_mkDepCases___redArg(v_inst_5443_, v_inst_5444_, v_inst_5445_, v_inst_5446_, v_inst_5447_, v_discr_5448_, v_resultType_5449_, v_alt_5450_);
return v___x_5451_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkPure(lean_object* v_monad_5457_, lean_object* v_e_5458_, lean_object* v_a_5459_, lean_object* v_a_5460_, lean_object* v_a_5461_, lean_object* v_a_5462_){
_start:
{
lean_object* v___x_5464_; lean_object* v___x_5465_; lean_object* v___x_5466_; lean_object* v___x_5467_; lean_object* v___x_5468_; lean_object* v___x_5469_; lean_object* v___x_5470_; lean_object* v___x_5471_; lean_object* v___x_5472_; lean_object* v___x_5473_; 
v___x_5464_ = ((lean_object*)(l_Lean_Meta_mkPure___closed__2));
v___x_5465_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5465_, 0, v_monad_5457_);
v___x_5466_ = lean_box(0);
v___x_5467_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5467_, 0, v_e_5458_);
v___x_5468_ = lean_unsigned_to_nat(4u);
v___x_5469_ = lean_mk_empty_array_with_capacity(v___x_5468_);
v___x_5470_ = lean_array_push(v___x_5469_, v___x_5465_);
v___x_5471_ = lean_array_push(v___x_5470_, v___x_5466_);
v___x_5472_ = lean_array_push(v___x_5471_, v___x_5466_);
v___x_5473_ = lean_array_push(v___x_5472_, v___x_5467_);
return l_Lean_Meta_mkAppOptM(v___x_5464_, v___x_5473_, v_a_5459_, v_a_5460_, v_a_5461_, v_a_5462_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkPure___boxed(lean_object* v_monad_5476_, lean_object* v_e_5477_, lean_object* v_a_5478_, lean_object* v_a_5479_, lean_object* v_a_5480_, lean_object* v_a_5481_, lean_object* v_a_5482_){
_start:
{
lean_object* v_res_5483_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkPure(v_monad_5476_, v_e_5477_, v_a_5478_, v_a_5479_, v_a_5480_, v_a_5481_);
v_res_5483_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5483_, 0, _res.v0);
}
lean_dec(v_a_5481_);
lean_dec_ref(v_a_5480_);
lean_dec(v_a_5479_);
lean_dec_ref(v_a_5478_);
return v_res_5483_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkProjection(lean_object* v_s_5505_, lean_object* v_fieldName_5506_, lean_object* v_a_5507_, lean_object* v_a_5508_, lean_object* v_a_5509_, lean_object* v_a_5510_){
_start:
{
lean_object* v___x_5512_; 
lean_inc_ref(v_s_5505_);
v___x_5512_ = lean_infer_type(v_s_5505_, v_a_5507_, v_a_5508_, v_a_5509_, v_a_5510_);
if (lean_ptr_tag(v___x_5512_) == 0)
{
lean_object* v_a_5513_; lean_object* v___x_5515_; uint8_t v_isShared_5516_; uint8_t v_isSharedCheck_5593_; 
v_a_5513_ = lean_ctor_get(v___x_5512_, 0);
v_isSharedCheck_5593_ = !lean_is_exclusive(v___x_5512_);
if (v_isSharedCheck_5593_ == 0)
{
v___x_5515_ = v___x_5512_;
v_isShared_5516_ = v_isSharedCheck_5593_;
goto v_resetjp_5514_;
}
else
{
lean_inc(v_a_5513_);
lean_dec(v___x_5512_);
v___x_5515_ = lean_box(0);
v_isShared_5516_ = v_isSharedCheck_5593_;
goto v_resetjp_5514_;
}
v_resetjp_5514_:
{
lean_object* v___x_5517_; 
v___x_5517_ = lean_whnf(v_a_5513_, v_a_5507_, v_a_5508_, v_a_5509_, v_a_5510_);
if (lean_ptr_tag(v___x_5517_) == 0)
{
lean_object* v_a_5518_; lean_object* v___x_5520_; uint8_t v_isShared_5521_; uint8_t v_isSharedCheck_5592_; 
v_a_5518_ = lean_ctor_get(v___x_5517_, 0);
v_isSharedCheck_5592_ = !lean_is_exclusive(v___x_5517_);
if (v_isSharedCheck_5592_ == 0)
{
v___x_5520_ = v___x_5517_;
v_isShared_5521_ = v_isSharedCheck_5592_;
goto v_resetjp_5519_;
}
else
{
lean_inc(v_a_5518_);
lean_dec(v___x_5517_);
v___x_5520_ = lean_box(0);
v_isShared_5521_ = v_isSharedCheck_5592_;
goto v_resetjp_5519_;
}
v_resetjp_5519_:
{
lean_object* v___y_5523_; lean_object* v___y_5524_; lean_object* v___y_5525_; lean_object* v___y_5526_; lean_object* v___x_5544_; 
v___x_5544_ = l_Lean_Expr_getAppFn(v_a_5518_);
if (lean_ptr_tag(v___x_5544_) == 4)
{
lean_object* v_declName_5545_; lean_object* v_us_5546_; lean_object* v___y_5548_; lean_object* v___y_5549_; lean_object* v___x_5554_; lean_object* v_env_5555_; lean_object* v___y_5557_; lean_object* v___y_5558_; lean_object* v___y_5559_; lean_object* v___y_5560_; uint8_t v___x_5578_; 
v_declName_5545_ = lean_ctor_get(v___x_5544_, 0);
lean_inc_n(v_declName_5545_, 2);
v_us_5546_ = lean_ctor_get(v___x_5544_, 1);
lean_inc(v_us_5546_);
lean_dec_ref_known(v___x_5544_, 2);
v___x_5554_ = lean_st_ref_get(v_a_5510_);
v_env_5555_ = lean_ctor_get(v___x_5554_, 0);
lean_inc_ref(v_env_5555_);
lean_dec(v___x_5554_);
v___x_5578_ = l_Lean_isStructure(v_env_5555_, v_declName_5545_);
if (v___x_5578_ == 0)
{
lean_object* v___x_5579_; lean_object* v___x_5580_; lean_object* v___x_5581_; lean_object* v___x_5582_; lean_object* v___y_5583_; uint8_t v___y_5584_; 
v___x_5579_ = ((lean_object*)(l_Lean_Meta_mkProjection___closed__1));
v___x_5580_ = ((lean_object*)(l_Lean_Meta_mkProjection___closed__10));
lean_inc(v_a_5518_);
lean_inc_ref(v_s_5505_);
v___x_5581_ = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg(v_s_5505_, v_a_5518_);
v___x_5582_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5582_, 0, v___x_5580_);
lean_ctor_set(v___x_5582_, 1, v___x_5581_);
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v___x_5579_, v___x_5582_, v_a_5507_, v_a_5508_, v_a_5509_, v_a_5510_);
v___y_5583_ = _res.v0;
v___y_5584_ = _res.v1;
}
if (v___y_5584_ == 0)
{
lean_dec(v___y_5583_);
v___y_5557_ = v_a_5507_;
v___y_5558_ = v_a_5508_;
v___y_5559_ = v_a_5509_;
v___y_5560_ = v_a_5510_;
goto v___jp_5556_;
}
else
{
uint8_t v_tag_5585_; 
lean_dec_ref(v_env_5555_);
lean_dec(v_us_5546_);
lean_dec(v_declName_5545_);
lean_del_object(v___x_5520_);
lean_dec(v_a_5518_);
lean_del_object(v___x_5515_);
lean_dec(v_fieldName_5506_);
lean_dec_ref(v_s_5505_);
v_tag_5585_ = 1;
struct lean_results_1 _res = {v___y_5583_, v_tag_5585_};
return _res;
}
}
else
{
v___y_5557_ = v_a_5507_;
v___y_5558_ = v_a_5508_;
v___y_5559_ = v_a_5509_;
v___y_5560_ = v_a_5510_;
goto v___jp_5556_;
}
v___jp_5547_:
{
lean_object* v___x_5550_; lean_object* v___x_5551_; lean_object* v___x_5552_; uint8_t v_tag_5553_; 
v___x_5550_ = l_Lean_mkConst(v___y_5548_, v_us_5546_);
v___x_5551_ = l_Lean_mkAppN(v___x_5550_, v___y_5549_);
lean_dec_ref(v___y_5549_);
v___x_5552_ = l_Lean_Expr_app___override(v___x_5551_, v_s_5505_);
v_tag_5553_ = 0;
struct lean_results_1 _res = {v___x_5552_, v_tag_5553_};
return _res;
}
v___jp_5556_:
{
lean_object* v___x_5561_; 
lean_inc(v_fieldName_5506_);
lean_inc(v_declName_5545_);
v___x_5561_ = l_Lean_getProjFnForField_x3f(v_env_5555_, v_declName_5545_, v_fieldName_5506_);
if (!lean_is_scalar(v___x_5561_))
{
lean_object* v_val_5573_; uint8_t v___x_5574_; 
lean_dec_ref(v_env_5555_);
lean_dec(v_declName_5545_);
lean_del_object(v___x_5520_);
lean_del_object(v___x_5515_);
lean_dec(v_fieldName_5506_);
v_val_5573_ = lean_ctor_get(v___x_5561_, 0);
lean_inc(v_val_5573_);
lean_dec_ref_known(v___x_5561_, 1);
v___x_5574_ = l_Lean_Expr_isApp(v_a_5518_);
if (v___x_5574_ == 0)
{
lean_object* v___x_5575_; 
lean_dec(v_a_5518_);
v___x_5575_ = ((lean_object*)(l_Lean_Meta_congrArg_x3f___closed__12));
v___y_5548_ = v_val_5573_;
v___y_5549_ = v___x_5575_;
goto v___jp_5547_;
}
else
{
lean_object* v___x_5576_; lean_object* v___x_5577_; 
v___x_5576_ = l_Lean_Expr_getAppNumArgs(v_a_5518_);
v___x_5577_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_5576_, v_a_5518_);
lean_dec(v_a_5518_);
lean_dec(v___x_5576_);
v___y_5548_ = v_val_5573_;
v___y_5549_ = v___x_5577_;
goto v___jp_5547_;
}
}
else
{
lean_object* v___x_5562_; lean_object* v___x_5563_; size_t v_sz_5564_; size_t v___x_5565_; lean_object* v___y_5566_; uint8_t v___y_5567_; 
lean_dec(v_us_5546_);
lean_inc(v_declName_5545_);
v___x_5562_ = l_Lean_getStructureFields(v_env_5555_, v_declName_5545_);
v___x_5563_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjection_spec__0___closed__0));
v_sz_5564_ = lean_array_size(v___x_5562_);
v___x_5565_ = ((size_t)0ULL);
lean_inc(v_fieldName_5506_);
lean_inc_ref(v_s_5505_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjection_spec__0(v_env_5555_, v_declName_5545_, v_s_5505_, v_fieldName_5506_, v___x_5562_, v_sz_5564_, v___x_5565_, v___x_5563_, v___y_5557_, v___y_5558_, v___y_5559_, v___y_5560_);
v___y_5566_ = _res.v0;
v___y_5567_ = _res.v1;
}
lean_dec_ref(v___x_5562_);
lean_dec_ref(v_env_5555_);
if (v___y_5567_ == 0)
{
lean_object* v_fst_5568_; 
v_fst_5568_ = lean_ctor_get(v___y_5566_, 0);
lean_inc(v_fst_5568_);
lean_dec(v___y_5566_);
if (!lean_is_scalar(v_fst_5568_))
{
lean_object* v_val_5569_; 
v_val_5569_ = lean_ctor_get(v_fst_5568_, 0);
lean_inc(v_val_5569_);
lean_dec_ref_known(v_fst_5568_, 1);
if (!lean_is_scalar(v_val_5569_))
{
lean_object* v_val_5570_; uint8_t v_tag_5571_; 
lean_del_object(v___x_5520_);
lean_dec(v_a_5518_);
lean_del_object(v___x_5515_);
lean_dec(v_fieldName_5506_);
lean_dec_ref(v_s_5505_);
v_val_5570_ = lean_ctor_get(v_val_5569_, 0);
lean_inc(v_val_5570_);
lean_dec_ref_known(v_val_5569_, 1);
v_tag_5571_ = 0;
struct lean_results_1 _res = {v_val_5570_, v_tag_5571_};
return _res;
}
else
{
v___y_5523_ = v___y_5559_;
v___y_5524_ = v___y_5560_;
v___y_5525_ = v___y_5558_;
v___y_5526_ = v___y_5557_;
goto v___jp_5522_;
}
}
else
{
v___y_5523_ = v___y_5559_;
v___y_5524_ = v___y_5560_;
v___y_5525_ = v___y_5558_;
v___y_5526_ = v___y_5557_;
goto v___jp_5522_;
}
}
else
{
uint8_t v_tag_5572_; 
lean_del_object(v___x_5520_);
lean_dec(v_a_5518_);
lean_del_object(v___x_5515_);
lean_dec(v_fieldName_5506_);
lean_dec_ref(v_s_5505_);
v_tag_5572_ = 1;
struct lean_results_1 _res = {v___y_5566_, v_tag_5572_};
return _res;
}
}
}
}
else
{
lean_object* v___x_5586_; lean_object* v___x_5587_; lean_object* v___x_5588_; lean_object* v___x_5589_; 
lean_dec_ref(v___x_5544_);
lean_del_object(v___x_5520_);
lean_del_object(v___x_5515_);
lean_dec(v_fieldName_5506_);
v___x_5586_ = ((lean_object*)(l_Lean_Meta_mkProjection___closed__1));
v___x_5587_ = ((lean_object*)(l_Lean_Meta_mkProjection___closed__10));
v___x_5588_ = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg(v_s_5505_, v_a_5518_);
v___x_5589_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5589_, 0, v___x_5587_);
lean_ctor_set(v___x_5589_, 1, v___x_5588_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v___x_5586_, v___x_5589_, v_a_5507_, v_a_5508_, v_a_5509_, v_a_5510_);
}
v___jp_5522_:
{
lean_object* v___x_5527_; lean_object* v___x_5528_; uint8_t v___x_5529_; lean_object* v___x_5530_; lean_object* v___x_5532_; 
v___x_5527_ = ((lean_object*)(l_Lean_Meta_mkProjection___closed__1));
v___x_5528_ = ((lean_object*)(l_Lean_Meta_mkProjection___closed__4));
v___x_5529_ = 1;
v___x_5530_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_fieldName_5506_, v___x_5529_);
if (v_isShared_5521_ == 0)
{
lean_ctor_set_tag(v___x_5520_, 3);
lean_ctor_set(v___x_5520_, 0, v___x_5530_);
v___x_5532_ = v___x_5520_;
goto v_reusejp_5531_;
}
else
{
lean_object* v_reuseFailAlloc_5543_; 
v_reuseFailAlloc_5543_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5543_, 0, v___x_5530_);
v___x_5532_ = v_reuseFailAlloc_5543_;
goto v_reusejp_5531_;
}
v_reusejp_5531_:
{
lean_object* v___x_5534_; 
if (v_isShared_5516_ == 0)
{
lean_ctor_set(v___x_5515_, 0, v___x_5532_);
v___x_5534_ = v___x_5515_;
goto v_reusejp_5533_;
}
else
{
lean_object* v_reuseFailAlloc_5542_; 
v_reuseFailAlloc_5542_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5542_, 0, v___x_5532_);
v___x_5534_ = v_reuseFailAlloc_5542_;
goto v_reusejp_5533_;
}
v_reusejp_5533_:
{
lean_object* v___x_5535_; lean_object* v___x_5536_; lean_object* v___x_5537_; lean_object* v___x_5538_; lean_object* v___x_5539_; 
v___x_5535_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5535_, 0, v___x_5528_);
lean_ctor_set(v___x_5535_, 1, v___x_5534_);
v___x_5536_ = ((lean_object*)(l_Lean_Meta_mkProjection___closed__7));
v___x_5537_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5537_, 0, v___x_5535_);
lean_ctor_set(v___x_5537_, 1, v___x_5536_);
v___x_5538_ = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_hasTypeMsg(v_s_5505_, v_a_5518_);
v___x_5539_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5539_, 0, v___x_5537_);
lean_ctor_set(v___x_5539_, 1, v___x_5538_);
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_throwAppBuilderException___redArg(v___x_5527_, v___x_5539_, v___y_5526_, v___y_5525_, v___y_5523_, v___y_5524_);
}
}
}
}
}
else
{
lean_del_object(v___x_5515_);
lean_dec(v_fieldName_5506_);
lean_dec_ref(v_s_5505_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_5517_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_5517_);
lean_dec_ref(v___x_5517_);
return _res;
}
}
}
else
{
lean_dec(v_fieldName_5506_);
lean_dec_ref(v_s_5505_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_5512_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_5512_);
lean_dec_ref(v___x_5512_);
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjection_spec__0(lean_object* v___x_5594_, lean_object* v_declName_5595_, lean_object* v_s_5596_, lean_object* v_fieldName_5597_, lean_object* v_as_5598_, size_t v_sz_5599_, size_t v_i_5600_, lean_object* v_b_5601_, lean_object* v___y_5602_, lean_object* v___y_5603_, lean_object* v___y_5604_, lean_object* v___y_5605_){
_start:
{
lean_object* v_a_5608_; uint8_t v___x_5613_; 
v___x_5613_ = lean_usize_dec_lt(v_i_5600_, v_sz_5599_);
if (v___x_5613_ == 0)
{
uint8_t v_tag_5614_; 
lean_dec(v_fieldName_5597_);
lean_dec_ref(v_s_5596_);
lean_dec(v_declName_5595_);
v_tag_5614_ = 0;
struct lean_results_1 _res = {v_b_5601_, v_tag_5614_};
return _res;
}
else
{
lean_object* v___x_5615_; lean_object* v___x_5616_; lean_object* v_a_5617_; lean_object* v___x_5618_; 
lean_dec_ref(v_b_5601_);
v___x_5615_ = lean_box(0);
v___x_5616_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjection_spec__0___closed__0));
v_a_5617_ = lean_array_uget_borrowed(v_as_5598_, v_i_5600_);
lean_inc(v_a_5617_);
lean_inc(v_declName_5595_);
v___x_5618_ = l_Lean_isSubobjectField_x3f(v___x_5594_, v_declName_5595_, v_a_5617_);
if (!lean_is_scalar(v___x_5618_))
{
lean_object* v___x_5620_; uint8_t v_isShared_5621_; uint8_t v_isSharedCheck_5643_; 
v_isSharedCheck_5643_ = !lean_is_exclusive(v___x_5618_);
if (v_isSharedCheck_5643_ == 0)
{
lean_object* v_unused_5644_; 
v_unused_5644_ = lean_ctor_get(v___x_5618_, 0);
lean_dec(v_unused_5644_);
v___x_5620_ = v___x_5618_;
v_isShared_5621_ = v_isSharedCheck_5643_;
goto v_resetjp_5619_;
}
else
{
lean_dec(v___x_5618_);
v___x_5620_ = lean_box(0);
v_isShared_5621_ = v_isSharedCheck_5643_;
goto v_resetjp_5619_;
}
v_resetjp_5619_:
{
lean_object* v___y_5622_; uint8_t v___y_5623_; 
lean_inc(v_a_5617_);
lean_inc_ref(v_s_5596_);
{
struct lean_results_1 _res = l_Lean_Meta_mkProjection(v_s_5596_, v_a_5617_, v___y_5602_, v___y_5603_, v___y_5604_, v___y_5605_);
v___y_5622_ = _res.v0;
v___y_5623_ = _res.v1;
}
if (v___y_5623_ == 0)
{
lean_object* v___y_5624_; uint8_t v___y_5625_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_5603_, v___y_5605_);
v___y_5624_ = _res.v0;
v___y_5625_ = _res.v1;
}
if (v___y_5625_ == 0)
{
lean_object* v___y_5626_; uint8_t v___y_5627_; 
lean_inc(v_fieldName_5597_);
{
struct lean_results_1 _res = l_Lean_Meta_mkProjection(v___y_5622_, v_fieldName_5597_, v___y_5602_, v___y_5603_, v___y_5604_, v___y_5605_);
v___y_5626_ = _res.v0;
v___y_5627_ = _res.v1;
}
if (v___y_5627_ == 0)
{
lean_object* v___x_5629_; 
lean_dec(v___y_5624_);
lean_dec(v_fieldName_5597_);
lean_dec_ref(v_s_5596_);
lean_dec(v_declName_5595_);
if (v_isShared_5621_ == 0)
{
lean_ctor_set(v___x_5620_, 0, v___y_5626_);
v___x_5629_ = v___x_5620_;
goto v_reusejp_5628_;
}
else
{
lean_object* v_reuseFailAlloc_5633_; 
v_reuseFailAlloc_5633_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5633_, 0, v___y_5626_);
v___x_5629_ = v_reuseFailAlloc_5633_;
goto v_reusejp_5628_;
}
v_reusejp_5628_:
{
lean_object* v___x_5630_; lean_object* v___x_5631_; uint8_t v_tag_5632_; 
v___x_5630_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5630_, 0, v___x_5629_);
v___x_5631_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5631_, 0, v___x_5630_);
lean_ctor_set(v___x_5631_, 1, v___x_5615_);
v_tag_5632_ = 0;
struct lean_results_1 _res = {v___x_5631_, v_tag_5632_};
return _res;
}
}
else
{
uint8_t v___x_5634_; 
lean_del_object(v___x_5620_);
v___x_5634_ = l_Lean_Exception_isInterrupt(v___y_5626_);
if (v___x_5634_ == 0)
{
uint8_t v___x_5635_; 
lean_inc(v___y_5626_);
v___x_5635_ = l_Lean_Exception_isRuntime(v___y_5626_);
if (v___x_5635_ == 0)
{
lean_object* v___y_5636_; uint8_t v___y_5637_; 
lean_dec(v___y_5626_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_5624_, v___y_5603_, v___y_5605_);
v___y_5636_ = _res.v0;
v___y_5637_ = _res.v1;
}
if (v___y_5637_ == 0)
{
lean_dec(v___y_5636_);
v_a_5608_ = v___x_5616_;
goto v___jp_5607_;
}
else
{
uint8_t v_tag_5638_; 
lean_dec(v_fieldName_5597_);
lean_dec_ref(v_s_5596_);
lean_dec(v_declName_5595_);
v_tag_5638_ = 1;
struct lean_results_1 _res = {v___y_5636_, v_tag_5638_};
return _res;
}
}
else
{
uint8_t v_tag_5639_; 
lean_dec(v___y_5624_);
lean_dec(v_fieldName_5597_);
lean_dec_ref(v_s_5596_);
lean_dec(v_declName_5595_);
v_tag_5639_ = 1;
struct lean_results_1 _res = {v___y_5626_, v_tag_5639_};
return _res;
}
}
else
{
uint8_t v_tag_5640_; 
lean_dec(v___y_5624_);
lean_dec(v_fieldName_5597_);
lean_dec_ref(v_s_5596_);
lean_dec(v_declName_5595_);
v_tag_5640_ = 1;
struct lean_results_1 _res = {v___y_5626_, v_tag_5640_};
return _res;
}
}
}
else
{
uint8_t v_tag_5641_; 
lean_dec(v___y_5622_);
lean_del_object(v___x_5620_);
lean_dec(v_fieldName_5597_);
lean_dec_ref(v_s_5596_);
lean_dec(v_declName_5595_);
v_tag_5641_ = 1;
struct lean_results_1 _res = {v___y_5624_, v_tag_5641_};
return _res;
}
}
else
{
uint8_t v_tag_5642_; 
lean_del_object(v___x_5620_);
lean_dec(v_fieldName_5597_);
lean_dec_ref(v_s_5596_);
lean_dec(v_declName_5595_);
v_tag_5642_ = 1;
struct lean_results_1 _res = {v___y_5622_, v_tag_5642_};
return _res;
}
}
}
else
{
v_a_5608_ = v___x_5616_;
goto v___jp_5607_;
}
}
v___jp_5607_:
{
size_t v___x_5609_; size_t v___x_5610_; 
v___x_5609_ = ((size_t)1ULL);
v___x_5610_ = lean_usize_add(v_i_5600_, v___x_5609_);
lean_inc_ref(v_a_5608_);
v_i_5600_ = v___x_5610_;
v_b_5601_ = v_a_5608_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjection_spec__0___boxed(lean_object* v___x_5645_, lean_object* v_declName_5646_, lean_object* v_s_5647_, lean_object* v_fieldName_5648_, lean_object* v_as_5649_, lean_object* v_sz_5650_, lean_object* v_i_5651_, lean_object* v_b_5652_, lean_object* v___y_5653_, lean_object* v___y_5654_, lean_object* v___y_5655_, lean_object* v___y_5656_, lean_object* v___y_5657_){
_start:
{
size_t v_sz_boxed_5658_; size_t v_i_boxed_5659_; lean_object* v_res_5660_; 
v_sz_boxed_5658_ = lean_unbox_usize(v_sz_5650_);
lean_dec(v_sz_5650_);
v_i_boxed_5659_ = lean_unbox_usize(v_i_5651_);
lean_dec(v_i_5651_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkProjection_spec__0(v___x_5645_, v_declName_5646_, v_s_5647_, v_fieldName_5648_, v_as_5649_, v_sz_boxed_5658_, v_i_boxed_5659_, v_b_5652_, v___y_5653_, v___y_5654_, v___y_5655_, v___y_5656_);
v_res_5660_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5660_, 0, _res.v0);
}
lean_dec(v___y_5656_);
lean_dec_ref(v___y_5655_);
lean_dec(v___y_5654_);
lean_dec_ref(v___y_5653_);
lean_dec_ref(v_as_5649_);
lean_dec_ref(v___x_5645_);
return v_res_5660_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkProjection___boxed(lean_object* v_s_5661_, lean_object* v_fieldName_5662_, lean_object* v_a_5663_, lean_object* v_a_5664_, lean_object* v_a_5665_, lean_object* v_a_5666_, lean_object* v_a_5667_){
_start:
{
lean_object* v_res_5668_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkProjection(v_s_5661_, v_fieldName_5662_, v_a_5663_, v_a_5664_, v_a_5665_, v_a_5666_);
v_res_5668_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5668_, 0, _res.v0);
}
lean_dec(v_a_5666_);
lean_dec_ref(v_a_5665_);
lean_dec(v_a_5664_);
lean_dec_ref(v_a_5663_);
return v_res_5668_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkListLitAux(lean_object* v_nil_5669_, lean_object* v_cons_5670_, lean_object* v_x_5671_){
_start:
{
if (!lean_is_scalar(v_x_5671_))
{
lean_object* v_head_5672_; lean_object* v_tail_5673_; lean_object* v___x_5674_; lean_object* v___x_5675_; lean_object* v___x_5676_; 
v_head_5672_ = lean_ctor_get(v_x_5671_, 0);
lean_inc(v_head_5672_);
v_tail_5673_ = lean_ctor_get(v_x_5671_, 1);
lean_inc(v_tail_5673_);
lean_dec_ref_known(v_x_5671_, 2);
lean_inc_ref(v_cons_5670_);
v___x_5674_ = l_Lean_Expr_app___override(v_cons_5670_, v_head_5672_);
v___x_5675_ = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkListLitAux(v_nil_5669_, v_cons_5670_, v_tail_5673_);
v___x_5676_ = l_Lean_Expr_app___override(v___x_5674_, v___x_5675_);
return v___x_5676_;
}
else
{
lean_dec_ref(v_cons_5670_);
lean_inc_ref(v_nil_5669_);
return v_nil_5669_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkListLitAux___boxed(lean_object* v_nil_5677_, lean_object* v_cons_5678_, lean_object* v_x_5679_){
_start:
{
lean_object* v_res_5680_; 
v_res_5680_ = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkListLitAux(v_nil_5677_, v_cons_5678_, v_x_5679_);
lean_dec_ref(v_nil_5677_);
return v_res_5680_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkListLit(lean_object* v_type_5690_, lean_object* v_xs_5691_, lean_object* v_a_5692_, lean_object* v_a_5693_, lean_object* v_a_5694_, lean_object* v_a_5695_){
_start:
{
lean_object* v___y_5697_; uint8_t v___y_5698_; 
lean_inc_ref(v_type_5690_);
{
struct lean_results_1 _res = l_Lean_Meta_getDecLevel(v_type_5690_, v_a_5692_, v_a_5693_, v_a_5694_, v_a_5695_);
v___y_5697_ = _res.v0;
v___y_5698_ = _res.v1;
}
if (v___y_5698_ == 0)
{
lean_object* v___x_5699_; lean_object* v___x_5700_; lean_object* v___x_5701_; lean_object* v___x_5702_; lean_object* v___x_5703_; 
v___x_5699_ = ((lean_object*)(l_Lean_Meta_mkListLit___closed__2));
v___x_5700_ = lean_box(0);
v___x_5701_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5701_, 0, v___y_5697_);
lean_ctor_set(v___x_5701_, 1, v___x_5700_);
lean_inc_ref(v___x_5701_);
v___x_5702_ = l_Lean_mkConst(v___x_5699_, v___x_5701_);
lean_inc_ref(v_type_5690_);
v___x_5703_ = l_Lean_Expr_app___override(v___x_5702_, v_type_5690_);
if (lean_obj_tag(v_xs_5691_) == 0)
{
uint8_t v_tag_5704_; 
lean_dec_ref_known(v___x_5701_, 2);
lean_dec_ref(v_type_5690_);
v_tag_5704_ = 0;
struct lean_results_1 _res = {v___x_5703_, v_tag_5704_};
return _res;
}
else
{
lean_object* v___x_5705_; lean_object* v___x_5706_; lean_object* v___x_5707_; lean_object* v___x_5708_; uint8_t v_tag_5709_; 
v___x_5705_ = ((lean_object*)(l_Lean_Meta_mkListLit___closed__4));
v___x_5706_ = l_Lean_mkConst(v___x_5705_, v___x_5701_);
v___x_5707_ = l_Lean_Expr_app___override(v___x_5706_, v_type_5690_);
v___x_5708_ = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkListLitAux(v___x_5703_, v___x_5707_, v_xs_5691_);
lean_dec_ref(v___x_5703_);
v_tag_5709_ = 0;
struct lean_results_1 _res = {v___x_5708_, v_tag_5709_};
return _res;
}
}
else
{
uint8_t v_tag_5710_; 
lean_dec(v_xs_5691_);
lean_dec_ref(v_type_5690_);
v_tag_5710_ = 1;
struct lean_results_1 _res = {v___y_5697_, v_tag_5710_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkListLit___boxed(lean_object* v_type_5711_, lean_object* v_xs_5712_, lean_object* v_a_5713_, lean_object* v_a_5714_, lean_object* v_a_5715_, lean_object* v_a_5716_, lean_object* v_a_5717_){
_start:
{
lean_object* v_res_5718_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkListLit(v_type_5711_, v_xs_5712_, v_a_5713_, v_a_5714_, v_a_5715_, v_a_5716_);
v_res_5718_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5718_, 0, _res.v0);
}
lean_dec(v_a_5716_);
lean_dec_ref(v_a_5715_);
lean_dec(v_a_5714_);
lean_dec_ref(v_a_5713_);
return v_res_5718_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkArrayLit(lean_object* v_type_5723_, lean_object* v_xs_5724_, lean_object* v_a_5725_, lean_object* v_a_5726_, lean_object* v_a_5727_, lean_object* v_a_5728_){
_start:
{
lean_object* v___y_5730_; uint8_t v___y_5731_; 
lean_inc_ref(v_type_5723_);
{
struct lean_results_1 _res = l_Lean_Meta_getDecLevel(v_type_5723_, v_a_5725_, v_a_5726_, v_a_5727_, v_a_5728_);
v___y_5730_ = _res.v0;
v___y_5731_ = _res.v1;
}
if (v___y_5731_ == 0)
{
lean_object* v___y_5732_; uint8_t v___y_5733_; 
lean_inc_ref(v_type_5723_);
{
struct lean_results_1 _res = l_Lean_Meta_mkListLit(v_type_5723_, v_xs_5724_, v_a_5725_, v_a_5726_, v_a_5727_, v_a_5728_);
v___y_5732_ = _res.v0;
v___y_5733_ = _res.v1;
}
if (v___y_5733_ == 0)
{
lean_object* v___x_5734_; lean_object* v___x_5735_; lean_object* v___x_5736_; lean_object* v___x_5737_; lean_object* v___x_5738_; lean_object* v___x_5739_; uint8_t v_tag_5740_; 
v___x_5734_ = ((lean_object*)(l_Lean_Meta_mkArrayLit___closed__1));
v___x_5735_ = lean_box(0);
v___x_5736_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5736_, 0, v___y_5730_);
lean_ctor_set(v___x_5736_, 1, v___x_5735_);
v___x_5737_ = l_Lean_mkConst(v___x_5734_, v___x_5736_);
v___x_5738_ = l_Lean_Expr_app___override(v___x_5737_, v_type_5723_);
v___x_5739_ = l_Lean_Expr_app___override(v___x_5738_, v___y_5732_);
v_tag_5740_ = 0;
struct lean_results_1 _res = {v___x_5739_, v_tag_5740_};
return _res;
}
else
{
lean_dec(v___y_5730_);
lean_dec_ref(v_type_5723_);
struct lean_results_1 _res = {v___y_5732_, v___y_5733_};
return _res;
}
}
else
{
uint8_t v_tag_5741_; 
lean_dec(v_xs_5724_);
lean_dec_ref(v_type_5723_);
v_tag_5741_ = 1;
struct lean_results_1 _res = {v___y_5730_, v_tag_5741_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkArrayLit___boxed(lean_object* v_type_5742_, lean_object* v_xs_5743_, lean_object* v_a_5744_, lean_object* v_a_5745_, lean_object* v_a_5746_, lean_object* v_a_5747_, lean_object* v_a_5748_){
_start:
{
lean_object* v_res_5749_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkArrayLit(v_type_5742_, v_xs_5743_, v_a_5744_, v_a_5745_, v_a_5746_, v_a_5747_);
v_res_5749_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5749_, 0, _res.v0);
}
lean_dec(v_a_5747_);
lean_dec_ref(v_a_5746_);
lean_dec(v_a_5745_);
lean_dec_ref(v_a_5744_);
return v_res_5749_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkNone(lean_object* v_type_5755_, lean_object* v_a_5756_, lean_object* v_a_5757_, lean_object* v_a_5758_, lean_object* v_a_5759_){
_start:
{
lean_object* v___y_5761_; uint8_t v___y_5762_; 
lean_inc_ref(v_type_5755_);
{
struct lean_results_1 _res = l_Lean_Meta_getDecLevel(v_type_5755_, v_a_5756_, v_a_5757_, v_a_5758_, v_a_5759_);
v___y_5761_ = _res.v0;
v___y_5762_ = _res.v1;
}
if (v___y_5762_ == 0)
{
lean_object* v___x_5763_; lean_object* v___x_5764_; lean_object* v___x_5765_; lean_object* v___x_5766_; lean_object* v___x_5767_; uint8_t v_tag_5768_; 
v___x_5763_ = ((lean_object*)(l_Lean_Meta_mkNone___closed__2));
v___x_5764_ = lean_box(0);
v___x_5765_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5765_, 0, v___y_5761_);
lean_ctor_set(v___x_5765_, 1, v___x_5764_);
v___x_5766_ = l_Lean_mkConst(v___x_5763_, v___x_5765_);
v___x_5767_ = l_Lean_Expr_app___override(v___x_5766_, v_type_5755_);
v_tag_5768_ = 0;
struct lean_results_1 _res = {v___x_5767_, v_tag_5768_};
return _res;
}
else
{
uint8_t v_tag_5769_; 
lean_dec_ref(v_type_5755_);
v_tag_5769_ = 1;
struct lean_results_1 _res = {v___y_5761_, v_tag_5769_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkNone___boxed(lean_object* v_type_5770_, lean_object* v_a_5771_, lean_object* v_a_5772_, lean_object* v_a_5773_, lean_object* v_a_5774_, lean_object* v_a_5775_){
_start:
{
lean_object* v_res_5776_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkNone(v_type_5770_, v_a_5771_, v_a_5772_, v_a_5773_, v_a_5774_);
v_res_5776_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5776_, 0, _res.v0);
}
lean_dec(v_a_5774_);
lean_dec_ref(v_a_5773_);
lean_dec(v_a_5772_);
lean_dec_ref(v_a_5771_);
return v_res_5776_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkSome(lean_object* v_type_5781_, lean_object* v_value_5782_, lean_object* v_a_5783_, lean_object* v_a_5784_, lean_object* v_a_5785_, lean_object* v_a_5786_){
_start:
{
lean_object* v___y_5788_; uint8_t v___y_5789_; 
lean_inc_ref(v_type_5781_);
{
struct lean_results_1 _res = l_Lean_Meta_getDecLevel(v_type_5781_, v_a_5783_, v_a_5784_, v_a_5785_, v_a_5786_);
v___y_5788_ = _res.v0;
v___y_5789_ = _res.v1;
}
if (v___y_5789_ == 0)
{
lean_object* v___x_5790_; lean_object* v___x_5791_; lean_object* v___x_5792_; lean_object* v___x_5793_; lean_object* v___x_5794_; uint8_t v_tag_5795_; 
v___x_5790_ = ((lean_object*)(l_Lean_Meta_mkSome___closed__1));
v___x_5791_ = lean_box(0);
v___x_5792_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5792_, 0, v___y_5788_);
lean_ctor_set(v___x_5792_, 1, v___x_5791_);
v___x_5793_ = l_Lean_mkConst(v___x_5790_, v___x_5792_);
v___x_5794_ = l_Lean_mkAppB(v___x_5793_, v_type_5781_, v_value_5782_);
v_tag_5795_ = 0;
struct lean_results_1 _res = {v___x_5794_, v_tag_5795_};
return _res;
}
else
{
uint8_t v_tag_5796_; 
lean_dec_ref(v_value_5782_);
lean_dec_ref(v_type_5781_);
v_tag_5796_ = 1;
struct lean_results_1 _res = {v___y_5788_, v_tag_5796_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkSome___boxed(lean_object* v_type_5797_, lean_object* v_value_5798_, lean_object* v_a_5799_, lean_object* v_a_5800_, lean_object* v_a_5801_, lean_object* v_a_5802_, lean_object* v_a_5803_){
_start:
{
lean_object* v_res_5804_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkSome(v_type_5797_, v_value_5798_, v_a_5799_, v_a_5800_, v_a_5801_, v_a_5802_);
v_res_5804_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5804_, 0, _res.v0);
}
lean_dec(v_a_5802_);
lean_dec_ref(v_a_5801_);
lean_dec(v_a_5800_);
lean_dec_ref(v_a_5799_);
return v_res_5804_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkDecide(lean_object* v_p_5810_, lean_object* v_a_5811_, lean_object* v_a_5812_, lean_object* v_a_5813_, lean_object* v_a_5814_){
_start:
{
lean_object* v___x_5816_; lean_object* v___x_5817_; lean_object* v___x_5818_; lean_object* v___x_5819_; lean_object* v___x_5820_; lean_object* v___x_5821_; lean_object* v___x_5822_; 
v___x_5816_ = ((lean_object*)(l_Lean_Meta_mkDecide___closed__2));
v___x_5817_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5817_, 0, v_p_5810_);
v___x_5818_ = lean_box(0);
v___x_5819_ = lean_unsigned_to_nat(2u);
v___x_5820_ = lean_mk_empty_array_with_capacity(v___x_5819_);
v___x_5821_ = lean_array_push(v___x_5820_, v___x_5817_);
v___x_5822_ = lean_array_push(v___x_5821_, v___x_5818_);
return l_Lean_Meta_mkAppOptM(v___x_5816_, v___x_5822_, v_a_5811_, v_a_5812_, v_a_5813_, v_a_5814_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkDecide___boxed(lean_object* v_p_5825_, lean_object* v_a_5826_, lean_object* v_a_5827_, lean_object* v_a_5828_, lean_object* v_a_5829_, lean_object* v_a_5830_){
_start:
{
lean_object* v_res_5831_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkDecide(v_p_5825_, v_a_5826_, v_a_5827_, v_a_5828_, v_a_5829_);
v_res_5831_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5831_, 0, _res.v0);
}
lean_dec(v_a_5829_);
lean_dec_ref(v_a_5828_);
lean_dec(v_a_5827_);
lean_dec_ref(v_a_5826_);
return v_res_5831_;
}
}
static lean_object* _init_l_Lean_Meta_mkDecideProof___closed__3(void){
_start:
{
lean_object* v___x_5837_; lean_object* v___x_5838_; lean_object* v___x_5839_; 
v___x_5837_ = lean_box(0);
v___x_5838_ = ((lean_object*)(l_Lean_Meta_mkDecideProof___closed__2));
v___x_5839_ = l_Lean_mkConst(v___x_5838_, v___x_5837_);
return v___x_5839_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkDecideProof(lean_object* v_p_5843_, lean_object* v_a_5844_, lean_object* v_a_5845_, lean_object* v_a_5846_, lean_object* v_a_5847_){
_start:
{
lean_object* v___y_5849_; uint8_t v___y_5850_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkDecide(v_p_5843_, v_a_5844_, v_a_5845_, v_a_5846_, v_a_5847_);
v___y_5849_ = _res.v0;
v___y_5850_ = _res.v1;
}
if (v___y_5850_ == 0)
{
lean_object* v___x_5851_; lean_object* v___y_5852_; uint8_t v___y_5853_; 
v___x_5851_ = lean_obj_once(&l_Lean_Meta_mkDecideProof___closed__3, &l_Lean_Meta_mkDecideProof___closed__3_once, _init_l_Lean_Meta_mkDecideProof___closed__3);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___y_5849_, v___x_5851_, v_a_5844_, v_a_5845_, v_a_5846_, v_a_5847_);
v___y_5852_ = _res.v0;
v___y_5853_ = _res.v1;
}
if (v___y_5853_ == 0)
{
lean_object* v___y_5854_; uint8_t v___y_5855_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v___x_5851_, v_a_5844_, v_a_5845_, v_a_5846_, v_a_5847_);
v___y_5854_ = _res.v0;
v___y_5855_ = _res.v1;
}
if (v___y_5855_ == 0)
{
lean_object* v___x_5856_; lean_object* v___x_5857_; lean_object* v___x_5858_; lean_object* v___x_5859_; lean_object* v___x_5860_; 
v___x_5856_ = l_Lean_Meta_mkExpectedPropHint(v___y_5854_, v___y_5852_);
v___x_5857_ = ((lean_object*)(l_Lean_Meta_mkDecideProof___closed__5));
v___x_5858_ = lean_unsigned_to_nat(1u);
v___x_5859_ = lean_mk_empty_array_with_capacity(v___x_5858_);
v___x_5860_ = lean_array_push(v___x_5859_, v___x_5856_);
return l_Lean_Meta_mkAppM(v___x_5857_, v___x_5860_, v_a_5844_, v_a_5845_, v_a_5846_, v_a_5847_);
}
else
{
lean_dec(v___y_5852_);
struct lean_results_1 _res = {v___y_5854_, v___y_5855_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_5852_, v___y_5853_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_5849_, v___y_5850_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkDecideProof___boxed(lean_object* v_p_5863_, lean_object* v_a_5864_, lean_object* v_a_5865_, lean_object* v_a_5866_, lean_object* v_a_5867_, lean_object* v_a_5868_){
_start:
{
lean_object* v_res_5869_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkDecideProof(v_p_5863_, v_a_5864_, v_a_5865_, v_a_5866_, v_a_5867_);
v_res_5869_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5869_, 0, _res.v0);
}
lean_dec(v_a_5867_);
lean_dec_ref(v_a_5866_);
lean_dec(v_a_5865_);
lean_dec_ref(v_a_5864_);
return v_res_5869_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkLt(lean_object* v_a_5875_, lean_object* v_b_5876_, lean_object* v_a_5877_, lean_object* v_a_5878_, lean_object* v_a_5879_, lean_object* v_a_5880_){
_start:
{
lean_object* v___x_5882_; lean_object* v___x_5883_; lean_object* v___x_5884_; lean_object* v___x_5885_; lean_object* v___x_5886_; 
v___x_5882_ = ((lean_object*)(l_Lean_Meta_mkLt___closed__2));
v___x_5883_ = lean_unsigned_to_nat(2u);
v___x_5884_ = lean_mk_empty_array_with_capacity(v___x_5883_);
v___x_5885_ = lean_array_push(v___x_5884_, v_a_5875_);
v___x_5886_ = lean_array_push(v___x_5885_, v_b_5876_);
return l_Lean_Meta_mkAppM(v___x_5882_, v___x_5886_, v_a_5877_, v_a_5878_, v_a_5879_, v_a_5880_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkLt___boxed(lean_object* v_a_5889_, lean_object* v_b_5890_, lean_object* v_a_5891_, lean_object* v_a_5892_, lean_object* v_a_5893_, lean_object* v_a_5894_, lean_object* v_a_5895_){
_start:
{
lean_object* v_res_5896_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLt(v_a_5889_, v_b_5890_, v_a_5891_, v_a_5892_, v_a_5893_, v_a_5894_);
v_res_5896_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5896_, 0, _res.v0);
}
lean_dec(v_a_5894_);
lean_dec_ref(v_a_5893_);
lean_dec(v_a_5892_);
lean_dec_ref(v_a_5891_);
return v_res_5896_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkLe(lean_object* v_a_5902_, lean_object* v_b_5903_, lean_object* v_a_5904_, lean_object* v_a_5905_, lean_object* v_a_5906_, lean_object* v_a_5907_){
_start:
{
lean_object* v___x_5909_; lean_object* v___x_5910_; lean_object* v___x_5911_; lean_object* v___x_5912_; lean_object* v___x_5913_; 
v___x_5909_ = ((lean_object*)(l_Lean_Meta_mkLe___closed__2));
v___x_5910_ = lean_unsigned_to_nat(2u);
v___x_5911_ = lean_mk_empty_array_with_capacity(v___x_5910_);
v___x_5912_ = lean_array_push(v___x_5911_, v_a_5902_);
v___x_5913_ = lean_array_push(v___x_5912_, v_b_5903_);
return l_Lean_Meta_mkAppM(v___x_5909_, v___x_5913_, v_a_5904_, v_a_5905_, v_a_5906_, v_a_5907_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkLe___boxed(lean_object* v_a_5916_, lean_object* v_b_5917_, lean_object* v_a_5918_, lean_object* v_a_5919_, lean_object* v_a_5920_, lean_object* v_a_5921_, lean_object* v_a_5922_){
_start:
{
lean_object* v_res_5923_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLe(v_a_5916_, v_b_5917_, v_a_5918_, v_a_5919_, v_a_5920_, v_a_5921_);
v_res_5923_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5923_, 0, _res.v0);
}
lean_dec(v_a_5921_);
lean_dec_ref(v_a_5920_);
lean_dec(v_a_5919_);
lean_dec_ref(v_a_5918_);
return v_res_5923_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkDefault(lean_object* v_00_u03b1_5929_, lean_object* v_a_5930_, lean_object* v_a_5931_, lean_object* v_a_5932_, lean_object* v_a_5933_){
_start:
{
lean_object* v___x_5935_; lean_object* v___x_5936_; lean_object* v___x_5937_; lean_object* v___x_5938_; lean_object* v___x_5939_; lean_object* v___x_5940_; lean_object* v___x_5941_; 
v___x_5935_ = ((lean_object*)(l_Lean_Meta_mkDefault___closed__2));
v___x_5936_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5936_, 0, v_00_u03b1_5929_);
v___x_5937_ = lean_box(0);
v___x_5938_ = lean_unsigned_to_nat(2u);
v___x_5939_ = lean_mk_empty_array_with_capacity(v___x_5938_);
v___x_5940_ = lean_array_push(v___x_5939_, v___x_5936_);
v___x_5941_ = lean_array_push(v___x_5940_, v___x_5937_);
return l_Lean_Meta_mkAppOptM(v___x_5935_, v___x_5941_, v_a_5930_, v_a_5931_, v_a_5932_, v_a_5933_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkDefault___boxed(lean_object* v_00_u03b1_5944_, lean_object* v_a_5945_, lean_object* v_a_5946_, lean_object* v_a_5947_, lean_object* v_a_5948_, lean_object* v_a_5949_){
_start:
{
lean_object* v_res_5950_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkDefault(v_00_u03b1_5944_, v_a_5945_, v_a_5946_, v_a_5947_, v_a_5948_);
v_res_5950_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5950_, 0, _res.v0);
}
lean_dec(v_a_5948_);
lean_dec_ref(v_a_5947_);
lean_dec(v_a_5946_);
lean_dec_ref(v_a_5945_);
return v_res_5950_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkOfNonempty(lean_object* v_00_u03b1_5956_, lean_object* v_a_5957_, lean_object* v_a_5958_, lean_object* v_a_5959_, lean_object* v_a_5960_){
_start:
{
lean_object* v___x_5962_; lean_object* v___x_5963_; lean_object* v___x_5964_; lean_object* v___x_5965_; lean_object* v___x_5966_; lean_object* v___x_5967_; lean_object* v___x_5968_; 
v___x_5962_ = ((lean_object*)(l_Lean_Meta_mkOfNonempty___closed__2));
v___x_5963_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5963_, 0, v_00_u03b1_5956_);
v___x_5964_ = lean_box(0);
v___x_5965_ = lean_unsigned_to_nat(2u);
v___x_5966_ = lean_mk_empty_array_with_capacity(v___x_5965_);
v___x_5967_ = lean_array_push(v___x_5966_, v___x_5963_);
v___x_5968_ = lean_array_push(v___x_5967_, v___x_5964_);
return l_Lean_Meta_mkAppOptM(v___x_5962_, v___x_5968_, v_a_5957_, v_a_5958_, v_a_5959_, v_a_5960_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkOfNonempty___boxed(lean_object* v_00_u03b1_5971_, lean_object* v_a_5972_, lean_object* v_a_5973_, lean_object* v_a_5974_, lean_object* v_a_5975_, lean_object* v_a_5976_){
_start:
{
lean_object* v_res_5977_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkOfNonempty(v_00_u03b1_5971_, v_a_5972_, v_a_5973_, v_a_5974_, v_a_5975_);
v_res_5977_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5977_, 0, _res.v0);
}
lean_dec(v_a_5975_);
lean_dec_ref(v_a_5974_);
lean_dec(v_a_5973_);
lean_dec_ref(v_a_5972_);
return v_res_5977_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkFunExt(lean_object* v_h_5981_, lean_object* v_a_5982_, lean_object* v_a_5983_, lean_object* v_a_5984_, lean_object* v_a_5985_){
_start:
{
lean_object* v___x_5987_; lean_object* v___x_5988_; lean_object* v___x_5989_; lean_object* v___x_5990_; 
v___x_5987_ = ((lean_object*)(l_Lean_Meta_mkFunExt___closed__1));
v___x_5988_ = lean_unsigned_to_nat(1u);
v___x_5989_ = lean_mk_empty_array_with_capacity(v___x_5988_);
v___x_5990_ = lean_array_push(v___x_5989_, v_h_5981_);
return l_Lean_Meta_mkAppM(v___x_5987_, v___x_5990_, v_a_5982_, v_a_5983_, v_a_5984_, v_a_5985_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkFunExt___boxed(lean_object* v_h_5993_, lean_object* v_a_5994_, lean_object* v_a_5995_, lean_object* v_a_5996_, lean_object* v_a_5997_, lean_object* v_a_5998_){
_start:
{
lean_object* v_res_5999_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFunExt(v_h_5993_, v_a_5994_, v_a_5995_, v_a_5996_, v_a_5997_);
v_res_5999_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5999_, 0, _res.v0);
}
lean_dec(v_a_5997_);
lean_dec_ref(v_a_5996_);
lean_dec(v_a_5995_);
lean_dec_ref(v_a_5994_);
return v_res_5999_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkPropExt(lean_object* v_h_6003_, lean_object* v_a_6004_, lean_object* v_a_6005_, lean_object* v_a_6006_, lean_object* v_a_6007_){
_start:
{
lean_object* v___x_6009_; lean_object* v___x_6010_; lean_object* v___x_6011_; lean_object* v___x_6012_; 
v___x_6009_ = ((lean_object*)(l_Lean_Meta_mkPropExt___closed__1));
v___x_6010_ = lean_unsigned_to_nat(1u);
v___x_6011_ = lean_mk_empty_array_with_capacity(v___x_6010_);
v___x_6012_ = lean_array_push(v___x_6011_, v_h_6003_);
return l_Lean_Meta_mkAppM(v___x_6009_, v___x_6012_, v_a_6004_, v_a_6005_, v_a_6006_, v_a_6007_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkPropExt___boxed(lean_object* v_h_6015_, lean_object* v_a_6016_, lean_object* v_a_6017_, lean_object* v_a_6018_, lean_object* v_a_6019_, lean_object* v_a_6020_){
_start:
{
lean_object* v_res_6021_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkPropExt(v_h_6015_, v_a_6016_, v_a_6017_, v_a_6018_, v_a_6019_);
v_res_6021_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6021_, 0, _res.v0);
}
lean_dec(v_a_6019_);
lean_dec_ref(v_a_6018_);
lean_dec(v_a_6017_);
lean_dec_ref(v_a_6016_);
return v_res_6021_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkLetCongr(lean_object* v_h_u2081_6025_, lean_object* v_h_u2082_6026_, lean_object* v_a_6027_, lean_object* v_a_6028_, lean_object* v_a_6029_, lean_object* v_a_6030_){
_start:
{
lean_object* v___x_6032_; lean_object* v___x_6033_; lean_object* v___x_6034_; lean_object* v___x_6035_; lean_object* v___x_6036_; 
v___x_6032_ = ((lean_object*)(l_Lean_Meta_mkLetCongr___closed__1));
v___x_6033_ = lean_unsigned_to_nat(2u);
v___x_6034_ = lean_mk_empty_array_with_capacity(v___x_6033_);
v___x_6035_ = lean_array_push(v___x_6034_, v_h_u2081_6025_);
v___x_6036_ = lean_array_push(v___x_6035_, v_h_u2082_6026_);
return l_Lean_Meta_mkAppM(v___x_6032_, v___x_6036_, v_a_6027_, v_a_6028_, v_a_6029_, v_a_6030_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkLetCongr___boxed(lean_object* v_h_u2081_6039_, lean_object* v_h_u2082_6040_, lean_object* v_a_6041_, lean_object* v_a_6042_, lean_object* v_a_6043_, lean_object* v_a_6044_, lean_object* v_a_6045_){
_start:
{
lean_object* v_res_6046_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLetCongr(v_h_u2081_6039_, v_h_u2082_6040_, v_a_6041_, v_a_6042_, v_a_6043_, v_a_6044_);
v_res_6046_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6046_, 0, _res.v0);
}
lean_dec(v_a_6044_);
lean_dec_ref(v_a_6043_);
lean_dec(v_a_6042_);
lean_dec_ref(v_a_6041_);
return v_res_6046_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkLetValCongr(lean_object* v_b_6050_, lean_object* v_h_6051_, lean_object* v_a_6052_, lean_object* v_a_6053_, lean_object* v_a_6054_, lean_object* v_a_6055_){
_start:
{
lean_object* v___x_6057_; lean_object* v___x_6058_; lean_object* v___x_6059_; lean_object* v___x_6060_; lean_object* v___x_6061_; 
v___x_6057_ = ((lean_object*)(l_Lean_Meta_mkLetValCongr___closed__1));
v___x_6058_ = lean_unsigned_to_nat(2u);
v___x_6059_ = lean_mk_empty_array_with_capacity(v___x_6058_);
v___x_6060_ = lean_array_push(v___x_6059_, v_b_6050_);
v___x_6061_ = lean_array_push(v___x_6060_, v_h_6051_);
return l_Lean_Meta_mkAppM(v___x_6057_, v___x_6061_, v_a_6052_, v_a_6053_, v_a_6054_, v_a_6055_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkLetValCongr___boxed(lean_object* v_b_6064_, lean_object* v_h_6065_, lean_object* v_a_6066_, lean_object* v_a_6067_, lean_object* v_a_6068_, lean_object* v_a_6069_, lean_object* v_a_6070_){
_start:
{
lean_object* v_res_6071_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLetValCongr(v_b_6064_, v_h_6065_, v_a_6066_, v_a_6067_, v_a_6068_, v_a_6069_);
v_res_6071_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6071_, 0, _res.v0);
}
lean_dec(v_a_6069_);
lean_dec_ref(v_a_6068_);
lean_dec(v_a_6067_);
lean_dec_ref(v_a_6066_);
return v_res_6071_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkLetBodyCongr(lean_object* v_a_6075_, lean_object* v_h_6076_, lean_object* v_a_6077_, lean_object* v_a_6078_, lean_object* v_a_6079_, lean_object* v_a_6080_){
_start:
{
lean_object* v___x_6082_; lean_object* v___x_6083_; lean_object* v___x_6084_; lean_object* v___x_6085_; lean_object* v___x_6086_; 
v___x_6082_ = ((lean_object*)(l_Lean_Meta_mkLetBodyCongr___closed__1));
v___x_6083_ = lean_unsigned_to_nat(2u);
v___x_6084_ = lean_mk_empty_array_with_capacity(v___x_6083_);
v___x_6085_ = lean_array_push(v___x_6084_, v_a_6075_);
v___x_6086_ = lean_array_push(v___x_6085_, v_h_6076_);
return l_Lean_Meta_mkAppM(v___x_6082_, v___x_6086_, v_a_6077_, v_a_6078_, v_a_6079_, v_a_6080_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkLetBodyCongr___boxed(lean_object* v_a_6089_, lean_object* v_h_6090_, lean_object* v_a_6091_, lean_object* v_a_6092_, lean_object* v_a_6093_, lean_object* v_a_6094_, lean_object* v_a_6095_){
_start:
{
lean_object* v_res_6096_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLetBodyCongr(v_a_6089_, v_h_6090_, v_a_6091_, v_a_6092_, v_a_6093_, v_a_6094_);
v_res_6096_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6096_, 0, _res.v0);
}
lean_dec(v_a_6094_);
lean_dec_ref(v_a_6093_);
lean_dec(v_a_6092_);
lean_dec_ref(v_a_6091_);
return v_res_6096_;
}
}
static lean_object* _init_l_Lean_Meta_mkOfEqFalseCore___closed__2(void){
_start:
{
lean_object* v___x_6100_; lean_object* v___x_6101_; lean_object* v___x_6102_; 
v___x_6100_ = lean_box(0);
v___x_6101_ = ((lean_object*)(l_Lean_Meta_mkOfEqFalseCore___closed__1));
v___x_6102_ = l_Lean_mkConst(v___x_6101_, v___x_6100_);
return v___x_6102_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkOfEqFalseCore(lean_object* v_p_6106_, lean_object* v_h_6107_){
_start:
{
lean_object* v___x_6111_; uint8_t v___x_6112_; 
v___x_6111_ = l_Lean_Expr_cleanupAnnotations(v_h_6107_);
v___x_6112_ = l_Lean_Expr_isApp(v___x_6111_);
if (v___x_6112_ == 0)
{
lean_dec_ref(v___x_6111_);
goto v___jp_6108_;
}
else
{
lean_object* v___x_6113_; uint8_t v___x_6114_; 
v___x_6113_ = l_Lean_Expr_appFnCleanup___redArg(v___x_6111_);
v___x_6114_ = l_Lean_Expr_isApp(v___x_6113_);
if (v___x_6114_ == 0)
{
lean_dec_ref(v___x_6113_);
lean_dec_ref(v___x_6111_);
goto v___jp_6108_;
}
else
{
lean_object* v___x_6115_; lean_object* v___x_6116_; uint8_t v___x_6117_; 
v___x_6115_ = l_Lean_Expr_appFnCleanup___redArg(v___x_6113_);
lean_dec_ref(v___x_6113_);
v___x_6116_ = ((lean_object*)(l_Lean_Meta_mkOfEqFalseCore___closed__4));
v___x_6117_ = l_Lean_Expr_isConstOf(v___x_6115_, v___x_6116_);
lean_dec_ref(v___x_6115_);
if (v___x_6117_ == 0)
{
lean_dec_ref(v___x_6111_);
goto v___jp_6108_;
}
else
{
lean_object* v_arg_6118_; 
lean_dec_ref(v_h_6107_);
lean_dec_ref(v_p_6106_);
v_arg_6118_ = lean_ctor_get(v___x_6111_, 1);
lean_inc_ref(v_arg_6118_);
lean_dec_ref(v___x_6111_);
return v_arg_6118_;
}
}
}
v___jp_6108_:
{
lean_object* v___x_6109_; lean_object* v___x_6110_; 
v___x_6109_ = lean_obj_once(&l_Lean_Meta_mkOfEqFalseCore___closed__2, &l_Lean_Meta_mkOfEqFalseCore___closed__2_once, _init_l_Lean_Meta_mkOfEqFalseCore___closed__2);
v___x_6110_ = l_Lean_mkAppB(v___x_6109_, v_p_6106_, v_h_6107_);
return v___x_6110_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkOfEqFalse(lean_object* v_h_6119_, lean_object* v_a_6120_, lean_object* v_a_6121_, lean_object* v_a_6122_, lean_object* v_a_6123_){
_start:
{
lean_object* v___y_6126_; lean_object* v___y_6127_; lean_object* v___y_6128_; lean_object* v___y_6129_; lean_object* v___y_6136_; uint8_t v___y_6137_; 
lean_inc_ref(v_h_6119_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_h_6119_, v_a_6121_);
v___y_6136_ = _res.v0;
v___y_6137_ = _res.v1;
}
if (v___y_6137_ == 0)
{
lean_object* v___x_6138_; uint8_t v___x_6139_; 
v___x_6138_ = l_Lean_Expr_cleanupAnnotations(v___y_6136_);
lean_dec(v___y_6136_);
v___x_6139_ = l_Lean_Expr_isApp(v___x_6138_);
if (v___x_6139_ == 0)
{
lean_dec_ref(v___x_6138_);
v___y_6126_ = v_a_6120_;
v___y_6127_ = v_a_6121_;
v___y_6128_ = v_a_6122_;
v___y_6129_ = v_a_6123_;
goto v___jp_6125_;
}
else
{
lean_object* v___x_6140_; uint8_t v___x_6141_; 
v___x_6140_ = l_Lean_Expr_appFnCleanup___redArg(v___x_6138_);
v___x_6141_ = l_Lean_Expr_isApp(v___x_6140_);
if (v___x_6141_ == 0)
{
lean_dec_ref(v___x_6140_);
lean_dec_ref(v___x_6138_);
v___y_6126_ = v_a_6120_;
v___y_6127_ = v_a_6121_;
v___y_6128_ = v_a_6122_;
v___y_6129_ = v_a_6123_;
goto v___jp_6125_;
}
else
{
lean_object* v___x_6142_; lean_object* v___x_6143_; uint8_t v___x_6144_; 
v___x_6142_ = l_Lean_Expr_appFnCleanup___redArg(v___x_6140_);
lean_dec_ref(v___x_6140_);
v___x_6143_ = ((lean_object*)(l_Lean_Meta_mkOfEqFalseCore___closed__4));
v___x_6144_ = l_Lean_Expr_isConstOf(v___x_6142_, v___x_6143_);
lean_dec_ref(v___x_6142_);
if (v___x_6144_ == 0)
{
lean_dec_ref(v___x_6138_);
v___y_6126_ = v_a_6120_;
v___y_6127_ = v_a_6121_;
v___y_6128_ = v_a_6122_;
v___y_6129_ = v_a_6123_;
goto v___jp_6125_;
}
else
{
lean_object* v_arg_6145_; uint8_t v_tag_6146_; 
lean_dec_ref(v_h_6119_);
v_arg_6145_ = lean_ctor_get(v___x_6138_, 1);
lean_inc_ref(v_arg_6145_);
lean_dec_ref(v___x_6138_);
v_tag_6146_ = 0;
struct lean_results_1 _res = {v_arg_6145_, v_tag_6146_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_h_6119_);
struct lean_results_1 _res = {v___y_6136_, v___y_6137_};
return _res;
}
v___jp_6125_:
{
lean_object* v___x_6130_; lean_object* v___x_6131_; lean_object* v___x_6132_; lean_object* v___x_6133_; 
v___x_6130_ = ((lean_object*)(l_Lean_Meta_mkOfEqFalseCore___closed__1));
v___x_6131_ = lean_unsigned_to_nat(1u);
v___x_6132_ = lean_mk_empty_array_with_capacity(v___x_6131_);
v___x_6133_ = lean_array_push(v___x_6132_, v_h_6119_);
return l_Lean_Meta_mkAppM(v___x_6130_, v___x_6133_, v___y_6126_, v___y_6127_, v___y_6128_, v___y_6129_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkOfEqFalse___boxed(lean_object* v_h_6147_, lean_object* v_a_6148_, lean_object* v_a_6149_, lean_object* v_a_6150_, lean_object* v_a_6151_, lean_object* v_a_6152_){
_start:
{
lean_object* v_res_6153_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkOfEqFalse(v_h_6147_, v_a_6148_, v_a_6149_, v_a_6150_, v_a_6151_);
v_res_6153_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6153_, 0, _res.v0);
}
lean_dec(v_a_6151_);
lean_dec_ref(v_a_6150_);
lean_dec(v_a_6149_);
lean_dec_ref(v_a_6148_);
return v_res_6153_;
}
}
static lean_object* _init_l_Lean_Meta_mkOfEqTrueCore___closed__2(void){
_start:
{
lean_object* v___x_6157_; lean_object* v___x_6158_; lean_object* v___x_6159_; 
v___x_6157_ = lean_box(0);
v___x_6158_ = ((lean_object*)(l_Lean_Meta_mkOfEqTrueCore___closed__1));
v___x_6159_ = l_Lean_mkConst(v___x_6158_, v___x_6157_);
return v___x_6159_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkOfEqTrueCore(lean_object* v_p_6163_, lean_object* v_h_6164_){
_start:
{
lean_object* v___x_6168_; uint8_t v___x_6169_; 
v___x_6168_ = l_Lean_Expr_cleanupAnnotations(v_h_6164_);
v___x_6169_ = l_Lean_Expr_isApp(v___x_6168_);
if (v___x_6169_ == 0)
{
lean_dec_ref(v___x_6168_);
goto v___jp_6165_;
}
else
{
lean_object* v___x_6170_; uint8_t v___x_6171_; 
v___x_6170_ = l_Lean_Expr_appFnCleanup___redArg(v___x_6168_);
v___x_6171_ = l_Lean_Expr_isApp(v___x_6170_);
if (v___x_6171_ == 0)
{
lean_dec_ref(v___x_6170_);
lean_dec_ref(v___x_6168_);
goto v___jp_6165_;
}
else
{
lean_object* v___x_6172_; lean_object* v___x_6173_; uint8_t v___x_6174_; 
v___x_6172_ = l_Lean_Expr_appFnCleanup___redArg(v___x_6170_);
lean_dec_ref(v___x_6170_);
v___x_6173_ = ((lean_object*)(l_Lean_Meta_mkOfEqTrueCore___closed__4));
v___x_6174_ = l_Lean_Expr_isConstOf(v___x_6172_, v___x_6173_);
lean_dec_ref(v___x_6172_);
if (v___x_6174_ == 0)
{
lean_dec_ref(v___x_6168_);
goto v___jp_6165_;
}
else
{
lean_object* v_arg_6175_; 
lean_dec_ref(v_h_6164_);
lean_dec_ref(v_p_6163_);
v_arg_6175_ = lean_ctor_get(v___x_6168_, 1);
lean_inc_ref(v_arg_6175_);
lean_dec_ref(v___x_6168_);
return v_arg_6175_;
}
}
}
v___jp_6165_:
{
lean_object* v___x_6166_; lean_object* v___x_6167_; 
v___x_6166_ = lean_obj_once(&l_Lean_Meta_mkOfEqTrueCore___closed__2, &l_Lean_Meta_mkOfEqTrueCore___closed__2_once, _init_l_Lean_Meta_mkOfEqTrueCore___closed__2);
v___x_6167_ = l_Lean_mkAppB(v___x_6166_, v_p_6163_, v_h_6164_);
return v___x_6167_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkOfEqTrue(lean_object* v_h_6176_, lean_object* v_a_6177_, lean_object* v_a_6178_, lean_object* v_a_6179_, lean_object* v_a_6180_){
_start:
{
lean_object* v___y_6183_; lean_object* v___y_6184_; lean_object* v___y_6185_; lean_object* v___y_6186_; lean_object* v___y_6193_; uint8_t v___y_6194_; 
lean_inc_ref(v_h_6176_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_h_6176_, v_a_6178_);
v___y_6193_ = _res.v0;
v___y_6194_ = _res.v1;
}
if (v___y_6194_ == 0)
{
lean_object* v___x_6195_; uint8_t v___x_6196_; 
v___x_6195_ = l_Lean_Expr_cleanupAnnotations(v___y_6193_);
lean_dec(v___y_6193_);
v___x_6196_ = l_Lean_Expr_isApp(v___x_6195_);
if (v___x_6196_ == 0)
{
lean_dec_ref(v___x_6195_);
v___y_6183_ = v_a_6177_;
v___y_6184_ = v_a_6178_;
v___y_6185_ = v_a_6179_;
v___y_6186_ = v_a_6180_;
goto v___jp_6182_;
}
else
{
lean_object* v___x_6197_; uint8_t v___x_6198_; 
v___x_6197_ = l_Lean_Expr_appFnCleanup___redArg(v___x_6195_);
v___x_6198_ = l_Lean_Expr_isApp(v___x_6197_);
if (v___x_6198_ == 0)
{
lean_dec_ref(v___x_6197_);
lean_dec_ref(v___x_6195_);
v___y_6183_ = v_a_6177_;
v___y_6184_ = v_a_6178_;
v___y_6185_ = v_a_6179_;
v___y_6186_ = v_a_6180_;
goto v___jp_6182_;
}
else
{
lean_object* v___x_6199_; lean_object* v___x_6200_; uint8_t v___x_6201_; 
v___x_6199_ = l_Lean_Expr_appFnCleanup___redArg(v___x_6197_);
lean_dec_ref(v___x_6197_);
v___x_6200_ = ((lean_object*)(l_Lean_Meta_mkOfEqTrueCore___closed__4));
v___x_6201_ = l_Lean_Expr_isConstOf(v___x_6199_, v___x_6200_);
lean_dec_ref(v___x_6199_);
if (v___x_6201_ == 0)
{
lean_dec_ref(v___x_6195_);
v___y_6183_ = v_a_6177_;
v___y_6184_ = v_a_6178_;
v___y_6185_ = v_a_6179_;
v___y_6186_ = v_a_6180_;
goto v___jp_6182_;
}
else
{
lean_object* v_arg_6202_; uint8_t v_tag_6203_; 
lean_dec_ref(v_h_6176_);
v_arg_6202_ = lean_ctor_get(v___x_6195_, 1);
lean_inc_ref(v_arg_6202_);
lean_dec_ref(v___x_6195_);
v_tag_6203_ = 0;
struct lean_results_1 _res = {v_arg_6202_, v_tag_6203_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_h_6176_);
struct lean_results_1 _res = {v___y_6193_, v___y_6194_};
return _res;
}
v___jp_6182_:
{
lean_object* v___x_6187_; lean_object* v___x_6188_; lean_object* v___x_6189_; lean_object* v___x_6190_; 
v___x_6187_ = ((lean_object*)(l_Lean_Meta_mkOfEqTrueCore___closed__1));
v___x_6188_ = lean_unsigned_to_nat(1u);
v___x_6189_ = lean_mk_empty_array_with_capacity(v___x_6188_);
v___x_6190_ = lean_array_push(v___x_6189_, v_h_6176_);
return l_Lean_Meta_mkAppM(v___x_6187_, v___x_6190_, v___y_6183_, v___y_6184_, v___y_6185_, v___y_6186_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkOfEqTrue___boxed(lean_object* v_h_6204_, lean_object* v_a_6205_, lean_object* v_a_6206_, lean_object* v_a_6207_, lean_object* v_a_6208_, lean_object* v_a_6209_){
_start:
{
lean_object* v_res_6210_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkOfEqTrue(v_h_6204_, v_a_6205_, v_a_6206_, v_a_6207_, v_a_6208_);
v_res_6210_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6210_, 0, _res.v0);
}
lean_dec(v_a_6208_);
lean_dec_ref(v_a_6207_);
lean_dec(v_a_6206_);
lean_dec_ref(v_a_6205_);
return v_res_6210_;
}
}
static lean_object* _init_l_Lean_Meta_mkEqTrueCore___closed__0(void){
_start:
{
lean_object* v___x_6211_; lean_object* v___x_6212_; lean_object* v___x_6213_; 
v___x_6211_ = lean_box(0);
v___x_6212_ = ((lean_object*)(l_Lean_Meta_mkOfEqTrueCore___closed__4));
v___x_6213_ = l_Lean_mkConst(v___x_6212_, v___x_6211_);
return v___x_6213_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqTrueCore(lean_object* v_p_6214_, lean_object* v_h_6215_){
_start:
{
lean_object* v___x_6219_; uint8_t v___x_6220_; 
v___x_6219_ = l_Lean_Expr_cleanupAnnotations(v_h_6215_);
v___x_6220_ = l_Lean_Expr_isApp(v___x_6219_);
if (v___x_6220_ == 0)
{
lean_dec_ref(v___x_6219_);
goto v___jp_6216_;
}
else
{
lean_object* v___x_6221_; uint8_t v___x_6222_; 
v___x_6221_ = l_Lean_Expr_appFnCleanup___redArg(v___x_6219_);
v___x_6222_ = l_Lean_Expr_isApp(v___x_6221_);
if (v___x_6222_ == 0)
{
lean_dec_ref(v___x_6221_);
lean_dec_ref(v___x_6219_);
goto v___jp_6216_;
}
else
{
lean_object* v___x_6223_; lean_object* v___x_6224_; uint8_t v___x_6225_; 
v___x_6223_ = l_Lean_Expr_appFnCleanup___redArg(v___x_6221_);
lean_dec_ref(v___x_6221_);
v___x_6224_ = ((lean_object*)(l_Lean_Meta_mkOfEqTrueCore___closed__1));
v___x_6225_ = l_Lean_Expr_isConstOf(v___x_6223_, v___x_6224_);
lean_dec_ref(v___x_6223_);
if (v___x_6225_ == 0)
{
lean_dec_ref(v___x_6219_);
goto v___jp_6216_;
}
else
{
lean_object* v_arg_6226_; 
lean_dec_ref(v_h_6215_);
lean_dec_ref(v_p_6214_);
v_arg_6226_ = lean_ctor_get(v___x_6219_, 1);
lean_inc_ref(v_arg_6226_);
lean_dec_ref(v___x_6219_);
return v_arg_6226_;
}
}
}
v___jp_6216_:
{
lean_object* v___x_6217_; lean_object* v___x_6218_; 
v___x_6217_ = lean_obj_once(&l_Lean_Meta_mkEqTrueCore___closed__0, &l_Lean_Meta_mkEqTrueCore___closed__0_once, _init_l_Lean_Meta_mkEqTrueCore___closed__0);
v___x_6218_ = l_Lean_mkAppB(v___x_6217_, v_p_6214_, v_h_6215_);
return v___x_6218_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEqTrue(lean_object* v_h_6227_, lean_object* v_a_6228_, lean_object* v_a_6229_, lean_object* v_a_6230_, lean_object* v_a_6231_){
_start:
{
lean_object* v___y_6234_; lean_object* v___y_6235_; lean_object* v___y_6236_; lean_object* v___y_6237_; lean_object* v___y_6243_; uint8_t v___y_6244_; 
lean_inc_ref(v_h_6227_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_h_6227_, v_a_6229_);
v___y_6243_ = _res.v0;
v___y_6244_ = _res.v1;
}
if (v___y_6244_ == 0)
{
lean_object* v___x_6245_; uint8_t v___x_6246_; 
v___x_6245_ = l_Lean_Expr_cleanupAnnotations(v___y_6243_);
lean_dec(v___y_6243_);
v___x_6246_ = l_Lean_Expr_isApp(v___x_6245_);
if (v___x_6246_ == 0)
{
lean_dec_ref(v___x_6245_);
v___y_6234_ = v_a_6228_;
v___y_6235_ = v_a_6229_;
v___y_6236_ = v_a_6230_;
v___y_6237_ = v_a_6231_;
goto v___jp_6233_;
}
else
{
lean_object* v___x_6247_; uint8_t v___x_6248_; 
v___x_6247_ = l_Lean_Expr_appFnCleanup___redArg(v___x_6245_);
v___x_6248_ = l_Lean_Expr_isApp(v___x_6247_);
if (v___x_6248_ == 0)
{
lean_dec_ref(v___x_6247_);
lean_dec_ref(v___x_6245_);
v___y_6234_ = v_a_6228_;
v___y_6235_ = v_a_6229_;
v___y_6236_ = v_a_6230_;
v___y_6237_ = v_a_6231_;
goto v___jp_6233_;
}
else
{
lean_object* v___x_6249_; lean_object* v___x_6250_; uint8_t v___x_6251_; 
v___x_6249_ = l_Lean_Expr_appFnCleanup___redArg(v___x_6247_);
lean_dec_ref(v___x_6247_);
v___x_6250_ = ((lean_object*)(l_Lean_Meta_mkOfEqTrueCore___closed__1));
v___x_6251_ = l_Lean_Expr_isConstOf(v___x_6249_, v___x_6250_);
lean_dec_ref(v___x_6249_);
if (v___x_6251_ == 0)
{
lean_dec_ref(v___x_6245_);
v___y_6234_ = v_a_6228_;
v___y_6235_ = v_a_6229_;
v___y_6236_ = v_a_6230_;
v___y_6237_ = v_a_6231_;
goto v___jp_6233_;
}
else
{
lean_object* v_arg_6252_; uint8_t v_tag_6253_; 
lean_dec_ref(v_h_6227_);
v_arg_6252_ = lean_ctor_get(v___x_6245_, 1);
lean_inc_ref(v_arg_6252_);
lean_dec_ref(v___x_6245_);
v_tag_6253_ = 0;
struct lean_results_1 _res = {v_arg_6252_, v_tag_6253_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_h_6227_);
struct lean_results_1 _res = {v___y_6243_, v___y_6244_};
return _res;
}
v___jp_6233_:
{
lean_object* v___x_6238_; 
lean_inc_ref(v_h_6227_);
v___x_6238_ = lean_infer_type(v_h_6227_, v___y_6234_, v___y_6235_, v___y_6236_, v___y_6237_);
if (lean_ptr_tag(v___x_6238_) == 0)
{
lean_object* v_a_6239_; lean_object* v___x_6240_; lean_object* v___x_6241_; uint8_t v_tag_6242_; 
v_a_6239_ = lean_ctor_get(v___x_6238_, 0);
lean_inc(v_a_6239_);
lean_dec_ref_known(v___x_6238_, 1);
v___x_6240_ = lean_obj_once(&l_Lean_Meta_mkEqTrueCore___closed__0, &l_Lean_Meta_mkEqTrueCore___closed__0_once, _init_l_Lean_Meta_mkEqTrueCore___closed__0);
v___x_6241_ = l_Lean_mkAppB(v___x_6240_, v_a_6239_, v_h_6227_);
v_tag_6242_ = 0;
struct lean_results_1 _res = {v___x_6241_, v_tag_6242_};
return _res;
}
else
{
lean_dec_ref(v_h_6227_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_6238_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_6238_);
lean_dec_ref(v___x_6238_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqTrue___boxed(lean_object* v_h_6254_, lean_object* v_a_6255_, lean_object* v_a_6256_, lean_object* v_a_6257_, lean_object* v_a_6258_, lean_object* v_a_6259_){
_start:
{
lean_object* v_res_6260_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqTrue(v_h_6254_, v_a_6255_, v_a_6256_, v_a_6257_, v_a_6258_);
v_res_6260_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6260_, 0, _res.v0);
}
lean_dec(v_a_6258_);
lean_dec_ref(v_a_6257_);
lean_dec(v_a_6256_);
lean_dec_ref(v_a_6255_);
return v_res_6260_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEqFalse(lean_object* v_h_6261_, lean_object* v_a_6262_, lean_object* v_a_6263_, lean_object* v_a_6264_, lean_object* v_a_6265_){
_start:
{
lean_object* v___y_6268_; lean_object* v___y_6269_; lean_object* v___y_6270_; lean_object* v___y_6271_; lean_object* v___x_6278_; uint8_t v___x_6279_; 
v___x_6278_ = l_Lean_Expr_cleanupAnnotations(v_h_6261_);
v___x_6279_ = l_Lean_Expr_isApp(v___x_6278_);
if (v___x_6279_ == 0)
{
lean_dec_ref(v___x_6278_);
v___y_6268_ = v_a_6262_;
v___y_6269_ = v_a_6263_;
v___y_6270_ = v_a_6264_;
v___y_6271_ = v_a_6265_;
goto v___jp_6267_;
}
else
{
lean_object* v___x_6280_; uint8_t v___x_6281_; 
v___x_6280_ = l_Lean_Expr_appFnCleanup___redArg(v___x_6278_);
v___x_6281_ = l_Lean_Expr_isApp(v___x_6280_);
if (v___x_6281_ == 0)
{
lean_dec_ref(v___x_6280_);
lean_dec_ref(v___x_6278_);
v___y_6268_ = v_a_6262_;
v___y_6269_ = v_a_6263_;
v___y_6270_ = v_a_6264_;
v___y_6271_ = v_a_6265_;
goto v___jp_6267_;
}
else
{
lean_object* v___x_6282_; lean_object* v___x_6283_; uint8_t v___x_6284_; 
v___x_6282_ = l_Lean_Expr_appFnCleanup___redArg(v___x_6280_);
lean_dec_ref(v___x_6280_);
v___x_6283_ = ((lean_object*)(l_Lean_Meta_mkOfEqFalseCore___closed__1));
v___x_6284_ = l_Lean_Expr_isConstOf(v___x_6282_, v___x_6283_);
lean_dec_ref(v___x_6282_);
if (v___x_6284_ == 0)
{
lean_dec_ref(v___x_6278_);
v___y_6268_ = v_a_6262_;
v___y_6269_ = v_a_6263_;
v___y_6270_ = v_a_6264_;
v___y_6271_ = v_a_6265_;
goto v___jp_6267_;
}
else
{
lean_object* v_arg_6285_; uint8_t v_tag_6286_; 
lean_dec_ref(v_h_6261_);
v_arg_6285_ = lean_ctor_get(v___x_6278_, 1);
lean_inc_ref(v_arg_6285_);
lean_dec_ref(v___x_6278_);
v_tag_6286_ = 0;
struct lean_results_1 _res = {v_arg_6285_, v_tag_6286_};
return _res;
}
}
}
v___jp_6267_:
{
lean_object* v___x_6272_; lean_object* v___x_6273_; lean_object* v___x_6274_; lean_object* v___x_6275_; 
v___x_6272_ = ((lean_object*)(l_Lean_Meta_mkOfEqFalseCore___closed__4));
v___x_6273_ = lean_unsigned_to_nat(1u);
v___x_6274_ = lean_mk_empty_array_with_capacity(v___x_6273_);
v___x_6275_ = lean_array_push(v___x_6274_, v_h_6261_);
return l_Lean_Meta_mkAppM(v___x_6272_, v___x_6275_, v___y_6268_, v___y_6269_, v___y_6270_, v___y_6271_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqFalse___boxed(lean_object* v_h_6287_, lean_object* v_a_6288_, lean_object* v_a_6289_, lean_object* v_a_6290_, lean_object* v_a_6291_, lean_object* v_a_6292_){
_start:
{
lean_object* v_res_6293_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqFalse(v_h_6287_, v_a_6288_, v_a_6289_, v_a_6290_, v_a_6291_);
v_res_6293_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6293_, 0, _res.v0);
}
lean_dec(v_a_6291_);
lean_dec_ref(v_a_6290_);
lean_dec(v_a_6289_);
lean_dec_ref(v_a_6288_);
return v_res_6293_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkEqFalse_x27(lean_object* v_h_6297_, lean_object* v_a_6298_, lean_object* v_a_6299_, lean_object* v_a_6300_, lean_object* v_a_6301_){
_start:
{
lean_object* v___x_6303_; lean_object* v___x_6304_; lean_object* v___x_6305_; lean_object* v___x_6306_; 
v___x_6303_ = ((lean_object*)(l_Lean_Meta_mkEqFalse_x27___closed__1));
v___x_6304_ = lean_unsigned_to_nat(1u);
v___x_6305_ = lean_mk_empty_array_with_capacity(v___x_6304_);
v___x_6306_ = lean_array_push(v___x_6305_, v_h_6297_);
return l_Lean_Meta_mkAppM(v___x_6303_, v___x_6306_, v_a_6298_, v_a_6299_, v_a_6300_, v_a_6301_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkEqFalse_x27___boxed(lean_object* v_h_6309_, lean_object* v_a_6310_, lean_object* v_a_6311_, lean_object* v_a_6312_, lean_object* v_a_6313_, lean_object* v_a_6314_){
_start:
{
lean_object* v_res_6315_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqFalse_x27(v_h_6309_, v_a_6310_, v_a_6311_, v_a_6312_, v_a_6313_);
v_res_6315_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6315_, 0, _res.v0);
}
lean_dec(v_a_6313_);
lean_dec_ref(v_a_6312_);
lean_dec(v_a_6311_);
lean_dec_ref(v_a_6310_);
return v_res_6315_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkImpCongr(lean_object* v_h_u2081_6319_, lean_object* v_h_u2082_6320_, lean_object* v_a_6321_, lean_object* v_a_6322_, lean_object* v_a_6323_, lean_object* v_a_6324_){
_start:
{
lean_object* v___x_6326_; lean_object* v___x_6327_; lean_object* v___x_6328_; lean_object* v___x_6329_; lean_object* v___x_6330_; 
v___x_6326_ = ((lean_object*)(l_Lean_Meta_mkImpCongr___closed__1));
v___x_6327_ = lean_unsigned_to_nat(2u);
v___x_6328_ = lean_mk_empty_array_with_capacity(v___x_6327_);
v___x_6329_ = lean_array_push(v___x_6328_, v_h_u2081_6319_);
v___x_6330_ = lean_array_push(v___x_6329_, v_h_u2082_6320_);
return l_Lean_Meta_mkAppM(v___x_6326_, v___x_6330_, v_a_6321_, v_a_6322_, v_a_6323_, v_a_6324_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkImpCongr___boxed(lean_object* v_h_u2081_6333_, lean_object* v_h_u2082_6334_, lean_object* v_a_6335_, lean_object* v_a_6336_, lean_object* v_a_6337_, lean_object* v_a_6338_, lean_object* v_a_6339_){
_start:
{
lean_object* v_res_6340_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkImpCongr(v_h_u2081_6333_, v_h_u2082_6334_, v_a_6335_, v_a_6336_, v_a_6337_, v_a_6338_);
v_res_6340_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6340_, 0, _res.v0);
}
lean_dec(v_a_6338_);
lean_dec_ref(v_a_6337_);
lean_dec(v_a_6336_);
lean_dec_ref(v_a_6335_);
return v_res_6340_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkImpCongrCtx(lean_object* v_h_u2081_6344_, lean_object* v_h_u2082_6345_, lean_object* v_a_6346_, lean_object* v_a_6347_, lean_object* v_a_6348_, lean_object* v_a_6349_){
_start:
{
lean_object* v___x_6351_; lean_object* v___x_6352_; lean_object* v___x_6353_; lean_object* v___x_6354_; lean_object* v___x_6355_; 
v___x_6351_ = ((lean_object*)(l_Lean_Meta_mkImpCongrCtx___closed__1));
v___x_6352_ = lean_unsigned_to_nat(2u);
v___x_6353_ = lean_mk_empty_array_with_capacity(v___x_6352_);
v___x_6354_ = lean_array_push(v___x_6353_, v_h_u2081_6344_);
v___x_6355_ = lean_array_push(v___x_6354_, v_h_u2082_6345_);
return l_Lean_Meta_mkAppM(v___x_6351_, v___x_6355_, v_a_6346_, v_a_6347_, v_a_6348_, v_a_6349_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkImpCongrCtx___boxed(lean_object* v_h_u2081_6358_, lean_object* v_h_u2082_6359_, lean_object* v_a_6360_, lean_object* v_a_6361_, lean_object* v_a_6362_, lean_object* v_a_6363_, lean_object* v_a_6364_){
_start:
{
lean_object* v_res_6365_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkImpCongrCtx(v_h_u2081_6358_, v_h_u2082_6359_, v_a_6360_, v_a_6361_, v_a_6362_, v_a_6363_);
v_res_6365_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6365_, 0, _res.v0);
}
lean_dec(v_a_6363_);
lean_dec_ref(v_a_6362_);
lean_dec(v_a_6361_);
lean_dec_ref(v_a_6360_);
return v_res_6365_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkImpDepCongrCtx(lean_object* v_h_u2081_6369_, lean_object* v_h_u2082_6370_, lean_object* v_a_6371_, lean_object* v_a_6372_, lean_object* v_a_6373_, lean_object* v_a_6374_){
_start:
{
lean_object* v___x_6376_; lean_object* v___x_6377_; lean_object* v___x_6378_; lean_object* v___x_6379_; lean_object* v___x_6380_; 
v___x_6376_ = ((lean_object*)(l_Lean_Meta_mkImpDepCongrCtx___closed__1));
v___x_6377_ = lean_unsigned_to_nat(2u);
v___x_6378_ = lean_mk_empty_array_with_capacity(v___x_6377_);
v___x_6379_ = lean_array_push(v___x_6378_, v_h_u2081_6369_);
v___x_6380_ = lean_array_push(v___x_6379_, v_h_u2082_6370_);
return l_Lean_Meta_mkAppM(v___x_6376_, v___x_6380_, v_a_6371_, v_a_6372_, v_a_6373_, v_a_6374_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkImpDepCongrCtx___boxed(lean_object* v_h_u2081_6383_, lean_object* v_h_u2082_6384_, lean_object* v_a_6385_, lean_object* v_a_6386_, lean_object* v_a_6387_, lean_object* v_a_6388_, lean_object* v_a_6389_){
_start:
{
lean_object* v_res_6390_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkImpDepCongrCtx(v_h_u2081_6383_, v_h_u2082_6384_, v_a_6385_, v_a_6386_, v_a_6387_, v_a_6388_);
v_res_6390_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6390_, 0, _res.v0);
}
lean_dec(v_a_6388_);
lean_dec_ref(v_a_6387_);
lean_dec(v_a_6386_);
lean_dec_ref(v_a_6385_);
return v_res_6390_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkPiCongr(lean_object* v_h_6394_, lean_object* v_a_6395_, lean_object* v_a_6396_, lean_object* v_a_6397_, lean_object* v_a_6398_){
_start:
{
lean_object* v___x_6400_; lean_object* v___x_6401_; lean_object* v___x_6402_; lean_object* v___x_6403_; 
v___x_6400_ = ((lean_object*)(l_Lean_Meta_mkPiCongr___closed__1));
v___x_6401_ = lean_unsigned_to_nat(1u);
v___x_6402_ = lean_mk_empty_array_with_capacity(v___x_6401_);
v___x_6403_ = lean_array_push(v___x_6402_, v_h_6394_);
return l_Lean_Meta_mkAppM(v___x_6400_, v___x_6403_, v_a_6395_, v_a_6396_, v_a_6397_, v_a_6398_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkPiCongr___boxed(lean_object* v_h_6406_, lean_object* v_a_6407_, lean_object* v_a_6408_, lean_object* v_a_6409_, lean_object* v_a_6410_, lean_object* v_a_6411_){
_start:
{
lean_object* v_res_6412_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkPiCongr(v_h_6406_, v_a_6407_, v_a_6408_, v_a_6409_, v_a_6410_);
v_res_6412_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6412_, 0, _res.v0);
}
lean_dec(v_a_6410_);
lean_dec_ref(v_a_6409_);
lean_dec(v_a_6408_);
lean_dec_ref(v_a_6407_);
return v_res_6412_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isMonad_x3f(lean_object* v_m_6416_, lean_object* v_a_6417_, lean_object* v_a_6418_, lean_object* v_a_6419_, lean_object* v_a_6420_){
_start:
{
lean_object* v___y_6423_; lean_object* v_a_6424_; lean_object* v___x_6429_; lean_object* v___x_6430_; lean_object* v___x_6431_; lean_object* v___x_6432_; lean_object* v___y_6433_; uint8_t v___y_6434_; 
v___x_6429_ = ((lean_object*)(l_Lean_Meta_isMonad_x3f___closed__1));
v___x_6430_ = lean_unsigned_to_nat(1u);
v___x_6431_ = lean_mk_empty_array_with_capacity(v___x_6430_);
v___x_6432_ = lean_array_push(v___x_6431_, v_m_6416_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v___x_6429_, v___x_6432_, v_a_6417_, v_a_6418_, v_a_6419_, v_a_6420_);
v___y_6433_ = _res.v0;
v___y_6434_ = _res.v1;
}
if (v___y_6434_ == 0)
{
lean_object* v___x_6435_; lean_object* v___y_6436_; uint8_t v___y_6437_; 
v___x_6435_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_trySynthInstance(v___y_6433_, v___x_6435_, v_a_6417_, v_a_6418_, v_a_6419_, v_a_6420_);
v___y_6436_ = _res.v0;
v___y_6437_ = _res.v1;
}
if (v___y_6437_ == 0)
{
if (lean_obj_tag(v___y_6436_) == 1)
{
lean_object* v_a_6438_; lean_object* v___x_6440_; uint8_t v_isShared_6441_; uint8_t v_isSharedCheck_6446_; 
v_a_6438_ = lean_ctor_get(v___y_6436_, 0);
v_isSharedCheck_6446_ = !lean_is_exclusive(v___y_6436_);
if (v_isSharedCheck_6446_ == 0)
{
v___x_6440_ = v___y_6436_;
v_isShared_6441_ = v_isSharedCheck_6446_;
goto v_resetjp_6439_;
}
else
{
lean_inc(v_a_6438_);
lean_dec(v___y_6436_);
v___x_6440_ = lean_box(0);
v_isShared_6441_ = v_isSharedCheck_6446_;
goto v_resetjp_6439_;
}
v_resetjp_6439_:
{
lean_object* v___x_6443_; 
if (v_isShared_6441_ == 0)
{
v___x_6443_ = v___x_6440_;
goto v_reusejp_6442_;
}
else
{
lean_object* v_reuseFailAlloc_6445_; 
v_reuseFailAlloc_6445_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6445_, 0, v_a_6438_);
v___x_6443_ = v_reuseFailAlloc_6445_;
goto v_reusejp_6442_;
}
v_reusejp_6442_:
{
uint8_t v_tag_6444_; 
v_tag_6444_ = 0;
struct lean_results_1 _res = {v___x_6443_, v_tag_6444_};
return _res;
}
}
}
else
{
uint8_t v_tag_6447_; 
lean_dec(v___y_6436_);
v_tag_6447_ = 0;
struct lean_results_1 _res = {v___x_6435_, v_tag_6447_};
return _res;
}
}
else
{
lean_object* v___x_6448_; 
lean_inc(v___y_6436_);
v___x_6448_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6448_, 0, v___y_6436_);
v___y_6423_ = v___x_6448_;
v_a_6424_ = v___y_6436_;
goto v___jp_6422_;
}
}
else
{
lean_object* v___x_6449_; 
lean_inc(v___y_6433_);
v___x_6449_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6449_, 0, v___y_6433_);
v___y_6423_ = v___x_6449_;
v_a_6424_ = v___y_6433_;
goto v___jp_6422_;
}
v___jp_6422_:
{
uint8_t v___x_6425_; 
v___x_6425_ = l_Lean_Exception_isInterrupt(v_a_6424_);
if (v___x_6425_ == 0)
{
uint8_t v___x_6426_; 
v___x_6426_ = l_Lean_Exception_isRuntime(v_a_6424_);
if (v___x_6426_ == 0)
{
lean_object* v___x_6427_; uint8_t v_tag_6428_; 
lean_dec_ref(v___y_6423_);
v___x_6427_ = lean_box(0);
v_tag_6428_ = 0;
struct lean_results_1 _res = {v___x_6427_, v_tag_6428_};
return _res;
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_6423_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_6423_);
lean_dec_ref(v___y_6423_);
return _res;
}
}
else
{
lean_dec_ref(v_a_6424_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_6423_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_6423_);
lean_dec_ref(v___y_6423_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isMonad_x3f___boxed(lean_object* v_m_6450_, lean_object* v_a_6451_, lean_object* v_a_6452_, lean_object* v_a_6453_, lean_object* v_a_6454_, lean_object* v_a_6455_){
_start:
{
lean_object* v_res_6456_; 
{
struct lean_results_1 _res = l_Lean_Meta_isMonad_x3f(v_m_6450_, v_a_6451_, v_a_6452_, v_a_6453_, v_a_6454_);
v_res_6456_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6456_, 0, _res.v0);
}
lean_dec(v_a_6454_);
lean_dec_ref(v_a_6453_);
lean_dec(v_a_6452_);
lean_dec_ref(v_a_6451_);
return v_res_6456_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkNumeral(lean_object* v_type_6464_, lean_object* v_n_6465_, lean_object* v_a_6466_, lean_object* v_a_6467_, lean_object* v_a_6468_, lean_object* v_a_6469_){
_start:
{
lean_object* v___y_6471_; uint8_t v___y_6472_; 
lean_inc_ref(v_type_6464_);
{
struct lean_results_1 _res = l_Lean_Meta_getDecLevel(v_type_6464_, v_a_6466_, v_a_6467_, v_a_6468_, v_a_6469_);
v___y_6471_ = _res.v0;
v___y_6472_ = _res.v1;
}
if (v___y_6472_ == 0)
{
lean_object* v___x_6473_; lean_object* v___x_6474_; lean_object* v___x_6475_; lean_object* v___x_6476_; lean_object* v___x_6477_; lean_object* v___x_6478_; lean_object* v___x_6479_; lean_object* v___y_6480_; uint8_t v___y_6481_; 
v___x_6473_ = ((lean_object*)(l_Lean_Meta_mkNumeral___closed__1));
v___x_6474_ = lean_box(0);
v___x_6475_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6475_, 0, v___y_6471_);
lean_ctor_set(v___x_6475_, 1, v___x_6474_);
lean_inc_ref(v___x_6475_);
v___x_6476_ = l_Lean_mkConst(v___x_6473_, v___x_6475_);
v___x_6477_ = l_Lean_mkRawNatLit(v_n_6465_);
lean_inc_ref(v___x_6477_);
lean_inc_ref(v_type_6464_);
v___x_6478_ = l_Lean_mkAppB(v___x_6476_, v_type_6464_, v___x_6477_);
v___x_6479_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_synthInstance(v___x_6478_, v___x_6479_, v_a_6466_, v_a_6467_, v_a_6468_, v_a_6469_);
v___y_6480_ = _res.v0;
v___y_6481_ = _res.v1;
}
if (v___y_6481_ == 0)
{
lean_object* v___x_6482_; lean_object* v___x_6483_; lean_object* v___x_6484_; uint8_t v_tag_6485_; 
v___x_6482_ = ((lean_object*)(l_Lean_Meta_mkNumeral___closed__3));
v___x_6483_ = l_Lean_mkConst(v___x_6482_, v___x_6475_);
v___x_6484_ = l_Lean_mkApp3(v___x_6483_, v_type_6464_, v___x_6477_, v___y_6480_);
v_tag_6485_ = 0;
struct lean_results_1 _res = {v___x_6484_, v_tag_6485_};
return _res;
}
else
{
lean_dec_ref(v___x_6477_);
lean_dec_ref_known(v___x_6475_, 2);
lean_dec_ref(v_type_6464_);
struct lean_results_1 _res = {v___y_6480_, v___y_6481_};
return _res;
}
}
else
{
uint8_t v_tag_6486_; 
lean_dec(v_n_6465_);
lean_dec_ref(v_type_6464_);
v_tag_6486_ = 1;
struct lean_results_1 _res = {v___y_6471_, v_tag_6486_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkNumeral___boxed(lean_object* v_type_6487_, lean_object* v_n_6488_, lean_object* v_a_6489_, lean_object* v_a_6490_, lean_object* v_a_6491_, lean_object* v_a_6492_, lean_object* v_a_6493_){
_start:
{
lean_object* v_res_6494_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkNumeral(v_type_6487_, v_n_6488_, v_a_6489_, v_a_6490_, v_a_6491_, v_a_6492_);
v_res_6494_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6494_, 0, _res.v0);
}
lean_dec(v_a_6492_);
lean_dec_ref(v_a_6491_);
lean_dec(v_a_6490_);
lean_dec_ref(v_a_6489_);
return v_res_6494_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkBinaryOp(lean_object* v_className_6495_, lean_object* v_opName_6496_, lean_object* v_a_6497_, lean_object* v_b_6498_, lean_object* v_a_6499_, lean_object* v_a_6500_, lean_object* v_a_6501_, lean_object* v_a_6502_){
_start:
{
lean_object* v___x_6504_; 
lean_inc_ref(v_a_6497_);
v___x_6504_ = lean_infer_type(v_a_6497_, v_a_6499_, v_a_6500_, v_a_6501_, v_a_6502_);
if (lean_ptr_tag(v___x_6504_) == 0)
{
lean_object* v_a_6505_; lean_object* v___y_6506_; uint8_t v___y_6507_; 
v_a_6505_ = lean_ctor_get(v___x_6504_, 0);
lean_inc_n(v_a_6505_, 2);
lean_dec_ref_known(v___x_6504_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getDecLevel(v_a_6505_, v_a_6499_, v_a_6500_, v_a_6501_, v_a_6502_);
v___y_6506_ = _res.v0;
v___y_6507_ = _res.v1;
}
if (v___y_6507_ == 0)
{
lean_object* v___x_6508_; lean_object* v___x_6509_; lean_object* v___x_6510_; lean_object* v___x_6511_; lean_object* v___x_6512_; lean_object* v___x_6513_; lean_object* v___x_6514_; lean_object* v___y_6515_; uint8_t v___y_6516_; 
v___x_6508_ = lean_box(0);
lean_inc_n(v___y_6506_, 2);
v___x_6509_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6509_, 0, v___y_6506_);
lean_ctor_set(v___x_6509_, 1, v___x_6508_);
v___x_6510_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6510_, 0, v___y_6506_);
lean_ctor_set(v___x_6510_, 1, v___x_6509_);
v___x_6511_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6511_, 0, v___y_6506_);
lean_ctor_set(v___x_6511_, 1, v___x_6510_);
lean_inc_ref(v___x_6511_);
v___x_6512_ = l_Lean_mkConst(v_className_6495_, v___x_6511_);
lean_inc_n(v_a_6505_, 3);
v___x_6513_ = l_Lean_mkApp3(v___x_6512_, v_a_6505_, v_a_6505_, v_a_6505_);
v___x_6514_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_synthInstance(v___x_6513_, v___x_6514_, v_a_6499_, v_a_6500_, v_a_6501_, v_a_6502_);
v___y_6515_ = _res.v0;
v___y_6516_ = _res.v1;
}
if (v___y_6516_ == 0)
{
lean_object* v___x_6517_; lean_object* v___x_6518_; uint8_t v_tag_6519_; 
v___x_6517_ = l_Lean_mkConst(v_opName_6496_, v___x_6511_);
lean_inc_n(v_a_6505_, 2);
v___x_6518_ = l_Lean_mkApp6(v___x_6517_, v_a_6505_, v_a_6505_, v_a_6505_, v___y_6515_, v_a_6497_, v_b_6498_);
v_tag_6519_ = 0;
struct lean_results_1 _res = {v___x_6518_, v_tag_6519_};
return _res;
}
else
{
lean_dec_ref_known(v___x_6511_, 2);
lean_dec(v_a_6505_);
lean_dec_ref(v_b_6498_);
lean_dec_ref(v_a_6497_);
lean_dec(v_opName_6496_);
struct lean_results_1 _res = {v___y_6515_, v___y_6516_};
return _res;
}
}
else
{
uint8_t v_tag_6520_; 
lean_dec(v_a_6505_);
lean_dec_ref(v_b_6498_);
lean_dec_ref(v_a_6497_);
lean_dec(v_opName_6496_);
lean_dec(v_className_6495_);
v_tag_6520_ = 1;
struct lean_results_1 _res = {v___y_6506_, v_tag_6520_};
return _res;
}
}
else
{
lean_dec_ref(v_b_6498_);
lean_dec_ref(v_a_6497_);
lean_dec(v_opName_6496_);
lean_dec(v_className_6495_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_6504_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_6504_);
lean_dec_ref(v___x_6504_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkBinaryOp___boxed(lean_object* v_className_6521_, lean_object* v_opName_6522_, lean_object* v_a_6523_, lean_object* v_b_6524_, lean_object* v_a_6525_, lean_object* v_a_6526_, lean_object* v_a_6527_, lean_object* v_a_6528_, lean_object* v_a_6529_){
_start:
{
lean_object* v_res_6530_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkBinaryOp(v_className_6521_, v_opName_6522_, v_a_6523_, v_b_6524_, v_a_6525_, v_a_6526_, v_a_6527_, v_a_6528_);
v_res_6530_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6530_, 0, _res.v0);
}
lean_dec(v_a_6528_);
lean_dec_ref(v_a_6527_);
lean_dec(v_a_6526_);
lean_dec_ref(v_a_6525_);
return v_res_6530_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAdd(lean_object* v_a_6538_, lean_object* v_b_6539_, lean_object* v_a_6540_, lean_object* v_a_6541_, lean_object* v_a_6542_, lean_object* v_a_6543_){
_start:
{
lean_object* v___x_6545_; lean_object* v___x_6546_; 
v___x_6545_ = ((lean_object*)(l_Lean_Meta_mkAdd___closed__1));
v___x_6546_ = ((lean_object*)(l_Lean_Meta_mkAdd___closed__3));
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkBinaryOp(v___x_6545_, v___x_6546_, v_a_6538_, v_b_6539_, v_a_6540_, v_a_6541_, v_a_6542_, v_a_6543_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAdd___boxed(lean_object* v_a_6549_, lean_object* v_b_6550_, lean_object* v_a_6551_, lean_object* v_a_6552_, lean_object* v_a_6553_, lean_object* v_a_6554_, lean_object* v_a_6555_){
_start:
{
lean_object* v_res_6556_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkAdd(v_a_6549_, v_b_6550_, v_a_6551_, v_a_6552_, v_a_6553_, v_a_6554_);
v_res_6556_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6556_, 0, _res.v0);
}
lean_dec(v_a_6554_);
lean_dec_ref(v_a_6553_);
lean_dec(v_a_6552_);
lean_dec_ref(v_a_6551_);
return v_res_6556_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkSub(lean_object* v_a_6564_, lean_object* v_b_6565_, lean_object* v_a_6566_, lean_object* v_a_6567_, lean_object* v_a_6568_, lean_object* v_a_6569_){
_start:
{
lean_object* v___x_6571_; lean_object* v___x_6572_; 
v___x_6571_ = ((lean_object*)(l_Lean_Meta_mkSub___closed__1));
v___x_6572_ = ((lean_object*)(l_Lean_Meta_mkSub___closed__3));
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkBinaryOp(v___x_6571_, v___x_6572_, v_a_6564_, v_b_6565_, v_a_6566_, v_a_6567_, v_a_6568_, v_a_6569_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkSub___boxed(lean_object* v_a_6575_, lean_object* v_b_6576_, lean_object* v_a_6577_, lean_object* v_a_6578_, lean_object* v_a_6579_, lean_object* v_a_6580_, lean_object* v_a_6581_){
_start:
{
lean_object* v_res_6582_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkSub(v_a_6575_, v_b_6576_, v_a_6577_, v_a_6578_, v_a_6579_, v_a_6580_);
v_res_6582_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6582_, 0, _res.v0);
}
lean_dec(v_a_6580_);
lean_dec_ref(v_a_6579_);
lean_dec(v_a_6578_);
lean_dec_ref(v_a_6577_);
return v_res_6582_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkMul(lean_object* v_a_6590_, lean_object* v_b_6591_, lean_object* v_a_6592_, lean_object* v_a_6593_, lean_object* v_a_6594_, lean_object* v_a_6595_){
_start:
{
lean_object* v___x_6597_; lean_object* v___x_6598_; 
v___x_6597_ = ((lean_object*)(l_Lean_Meta_mkMul___closed__1));
v___x_6598_ = ((lean_object*)(l_Lean_Meta_mkMul___closed__3));
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkBinaryOp(v___x_6597_, v___x_6598_, v_a_6590_, v_b_6591_, v_a_6592_, v_a_6593_, v_a_6594_, v_a_6595_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkMul___boxed(lean_object* v_a_6601_, lean_object* v_b_6602_, lean_object* v_a_6603_, lean_object* v_a_6604_, lean_object* v_a_6605_, lean_object* v_a_6606_, lean_object* v_a_6607_){
_start:
{
lean_object* v_res_6608_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkMul(v_a_6601_, v_b_6602_, v_a_6603_, v_a_6604_, v_a_6605_, v_a_6606_);
v_res_6608_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6608_, 0, _res.v0);
}
lean_dec(v_a_6606_);
lean_dec_ref(v_a_6605_);
lean_dec(v_a_6604_);
lean_dec_ref(v_a_6603_);
return v_res_6608_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkBinaryRel(lean_object* v_className_6609_, lean_object* v_rName_6610_, lean_object* v_a_6611_, lean_object* v_b_6612_, lean_object* v_a_6613_, lean_object* v_a_6614_, lean_object* v_a_6615_, lean_object* v_a_6616_){
_start:
{
lean_object* v___x_6618_; 
lean_inc_ref(v_a_6611_);
v___x_6618_ = lean_infer_type(v_a_6611_, v_a_6613_, v_a_6614_, v_a_6615_, v_a_6616_);
if (lean_ptr_tag(v___x_6618_) == 0)
{
lean_object* v_a_6619_; lean_object* v___y_6620_; uint8_t v___y_6621_; 
v_a_6619_ = lean_ctor_get(v___x_6618_, 0);
lean_inc_n(v_a_6619_, 2);
lean_dec_ref_known(v___x_6618_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getDecLevel(v_a_6619_, v_a_6613_, v_a_6614_, v_a_6615_, v_a_6616_);
v___y_6620_ = _res.v0;
v___y_6621_ = _res.v1;
}
if (v___y_6621_ == 0)
{
lean_object* v___x_6622_; lean_object* v___x_6623_; lean_object* v___x_6624_; lean_object* v___x_6625_; lean_object* v___x_6626_; lean_object* v___y_6627_; uint8_t v___y_6628_; 
v___x_6622_ = lean_box(0);
v___x_6623_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6623_, 0, v___y_6620_);
lean_ctor_set(v___x_6623_, 1, v___x_6622_);
lean_inc_ref(v___x_6623_);
v___x_6624_ = l_Lean_mkConst(v_className_6609_, v___x_6623_);
lean_inc(v_a_6619_);
v___x_6625_ = l_Lean_Expr_app___override(v___x_6624_, v_a_6619_);
v___x_6626_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_synthInstance(v___x_6625_, v___x_6626_, v_a_6613_, v_a_6614_, v_a_6615_, v_a_6616_);
v___y_6627_ = _res.v0;
v___y_6628_ = _res.v1;
}
if (v___y_6628_ == 0)
{
lean_object* v___x_6629_; lean_object* v___x_6630_; uint8_t v_tag_6631_; 
v___x_6629_ = l_Lean_mkConst(v_rName_6610_, v___x_6623_);
v___x_6630_ = l_Lean_mkApp4(v___x_6629_, v_a_6619_, v___y_6627_, v_a_6611_, v_b_6612_);
v_tag_6631_ = 0;
struct lean_results_1 _res = {v___x_6630_, v_tag_6631_};
return _res;
}
else
{
lean_dec_ref_known(v___x_6623_, 2);
lean_dec(v_a_6619_);
lean_dec_ref(v_b_6612_);
lean_dec_ref(v_a_6611_);
lean_dec(v_rName_6610_);
struct lean_results_1 _res = {v___y_6627_, v___y_6628_};
return _res;
}
}
else
{
uint8_t v_tag_6632_; 
lean_dec(v_a_6619_);
lean_dec_ref(v_b_6612_);
lean_dec_ref(v_a_6611_);
lean_dec(v_rName_6610_);
lean_dec(v_className_6609_);
v_tag_6632_ = 1;
struct lean_results_1 _res = {v___y_6620_, v_tag_6632_};
return _res;
}
}
else
{
lean_dec_ref(v_b_6612_);
lean_dec_ref(v_a_6611_);
lean_dec(v_rName_6610_);
lean_dec(v_className_6609_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_6618_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_6618_);
lean_dec_ref(v___x_6618_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkBinaryRel___boxed(lean_object* v_className_6633_, lean_object* v_rName_6634_, lean_object* v_a_6635_, lean_object* v_b_6636_, lean_object* v_a_6637_, lean_object* v_a_6638_, lean_object* v_a_6639_, lean_object* v_a_6640_, lean_object* v_a_6641_){
_start:
{
lean_object* v_res_6642_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkBinaryRel(v_className_6633_, v_rName_6634_, v_a_6635_, v_b_6636_, v_a_6637_, v_a_6638_, v_a_6639_, v_a_6640_);
v_res_6642_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6642_, 0, _res.v0);
}
lean_dec(v_a_6640_);
lean_dec_ref(v_a_6639_);
lean_dec(v_a_6638_);
lean_dec_ref(v_a_6637_);
return v_res_6642_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkLE(lean_object* v_a_6645_, lean_object* v_b_6646_, lean_object* v_a_6647_, lean_object* v_a_6648_, lean_object* v_a_6649_, lean_object* v_a_6650_){
_start:
{
lean_object* v___x_6652_; lean_object* v___x_6653_; 
v___x_6652_ = ((lean_object*)(l_Lean_Meta_mkLE___closed__0));
v___x_6653_ = ((lean_object*)(l_Lean_Meta_mkLe___closed__2));
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkBinaryRel(v___x_6652_, v___x_6653_, v_a_6645_, v_b_6646_, v_a_6647_, v_a_6648_, v_a_6649_, v_a_6650_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkLE___boxed(lean_object* v_a_6656_, lean_object* v_b_6657_, lean_object* v_a_6658_, lean_object* v_a_6659_, lean_object* v_a_6660_, lean_object* v_a_6661_, lean_object* v_a_6662_){
_start:
{
lean_object* v_res_6663_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLE(v_a_6656_, v_b_6657_, v_a_6658_, v_a_6659_, v_a_6660_, v_a_6661_);
v_res_6663_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6663_, 0, _res.v0);
}
lean_dec(v_a_6661_);
lean_dec_ref(v_a_6660_);
lean_dec(v_a_6659_);
lean_dec_ref(v_a_6658_);
return v_res_6663_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkLT(lean_object* v_a_6666_, lean_object* v_b_6667_, lean_object* v_a_6668_, lean_object* v_a_6669_, lean_object* v_a_6670_, lean_object* v_a_6671_){
_start:
{
lean_object* v___x_6673_; lean_object* v___x_6674_; 
v___x_6673_ = ((lean_object*)(l_Lean_Meta_mkLT___closed__0));
v___x_6674_ = ((lean_object*)(l_Lean_Meta_mkLt___closed__2));
return l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkBinaryRel(v___x_6673_, v___x_6674_, v_a_6666_, v_b_6667_, v_a_6668_, v_a_6669_, v_a_6670_, v_a_6671_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkLT___boxed(lean_object* v_a_6677_, lean_object* v_b_6678_, lean_object* v_a_6679_, lean_object* v_a_6680_, lean_object* v_a_6681_, lean_object* v_a_6682_, lean_object* v_a_6683_){
_start:
{
lean_object* v_res_6684_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLT(v_a_6677_, v_b_6678_, v_a_6679_, v_a_6680_, v_a_6681_, v_a_6682_);
v_res_6684_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6684_, 0, _res.v0);
}
lean_dec(v_a_6682_);
lean_dec_ref(v_a_6681_);
lean_dec(v_a_6680_);
lean_dec_ref(v_a_6679_);
return v_res_6684_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkIffOfEq(lean_object* v_h_6690_, lean_object* v_a_6691_, lean_object* v_a_6692_, lean_object* v_a_6693_, lean_object* v_a_6694_){
_start:
{
lean_object* v___x_6696_; lean_object* v___x_6697_; uint8_t v___x_6698_; 
v___x_6696_ = ((lean_object*)(l_Lean_Meta_mkPropExt___closed__1));
v___x_6697_ = lean_unsigned_to_nat(3u);
v___x_6698_ = l_Lean_Expr_isAppOfArity(v_h_6690_, v___x_6696_, v___x_6697_);
if (v___x_6698_ == 0)
{
lean_object* v___x_6699_; lean_object* v___x_6700_; lean_object* v___x_6701_; lean_object* v___x_6702_; 
v___x_6699_ = ((lean_object*)(l_Lean_Meta_mkIffOfEq___closed__2));
v___x_6700_ = lean_unsigned_to_nat(1u);
v___x_6701_ = lean_mk_empty_array_with_capacity(v___x_6700_);
v___x_6702_ = lean_array_push(v___x_6701_, v_h_6690_);
return l_Lean_Meta_mkAppM(v___x_6699_, v___x_6702_, v_a_6691_, v_a_6692_, v_a_6693_, v_a_6694_);
}
else
{
lean_object* v___x_6705_; uint8_t v_tag_6706_; 
v___x_6705_ = l_Lean_Expr_appArg_x21(v_h_6690_);
lean_dec_ref(v_h_6690_);
v_tag_6706_ = 0;
struct lean_results_1 _res = {v___x_6705_, v_tag_6706_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkIffOfEq___boxed(lean_object* v_h_6707_, lean_object* v_a_6708_, lean_object* v_a_6709_, lean_object* v_a_6710_, lean_object* v_a_6711_, lean_object* v_a_6712_){
_start:
{
lean_object* v_res_6713_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkIffOfEq(v_h_6707_, v_a_6708_, v_a_6709_, v_a_6710_, v_a_6711_);
v_res_6713_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6713_, 0, _res.v0);
}
lean_dec(v_a_6711_);
lean_dec_ref(v_a_6710_);
lean_dec(v_a_6709_);
lean_dec_ref(v_a_6708_);
return v_res_6713_;
}
}
static lean_object* _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__3(void){
_start:
{
lean_object* v___x_6719_; lean_object* v___x_6720_; lean_object* v___x_6721_; 
v___x_6719_ = lean_box(0);
v___x_6720_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__2));
v___x_6721_ = l_Lean_mkConst(v___x_6720_, v___x_6719_);
return v___x_6721_;
}
}
static lean_object* _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__5(void){
_start:
{
lean_object* v___x_6724_; lean_object* v___x_6725_; lean_object* v___x_6726_; 
v___x_6724_ = lean_box(0);
v___x_6725_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__4));
v___x_6726_ = l_Lean_mkConst(v___x_6725_, v___x_6724_);
return v___x_6726_;
}
}
static lean_object* _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__6(void){
_start:
{
lean_object* v___x_6727_; lean_object* v___x_6728_; lean_object* v___x_6729_; 
v___x_6727_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__5, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__5_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__5);
v___x_6728_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__3, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__3_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__3);
v___x_6729_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6729_, 0, v___x_6728_);
lean_ctor_set(v___x_6729_, 1, v___x_6727_);
return v___x_6729_;
}
}
static lean_object* _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__9(void){
_start:
{
lean_object* v___x_6734_; lean_object* v___x_6735_; lean_object* v___x_6736_; 
v___x_6734_ = lean_box(0);
v___x_6735_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__8));
v___x_6736_ = l_Lean_mkConst(v___x_6735_, v___x_6734_);
return v___x_6736_;
}
}
static lean_object* _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__11(void){
_start:
{
lean_object* v___x_6739_; lean_object* v___x_6740_; lean_object* v___x_6741_; 
v___x_6739_ = lean_box(0);
v___x_6740_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__10));
v___x_6741_ = l_Lean_mkConst(v___x_6740_, v___x_6739_);
return v___x_6741_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go(lean_object* v_a_6742_, lean_object* v_a_6743_, lean_object* v_a_6744_, lean_object* v_a_6745_, lean_object* v_a_6746_){
_start:
{
if (!lean_is_scalar(v_a_6742_))
{
lean_object* v_tail_6750_; 
v_tail_6750_ = lean_ctor_get(v_a_6742_, 1);
if (lean_obj_tag(v_tail_6750_) == 0)
{
lean_object* v_head_6751_; lean_object* v___x_6753_; uint8_t v_isShared_6754_; uint8_t v_isSharedCheck_6763_; 
v_head_6751_ = lean_ctor_get(v_a_6742_, 0);
v_isSharedCheck_6763_ = !lean_is_exclusive(v_a_6742_);
if (v_isSharedCheck_6763_ == 0)
{
lean_object* v_unused_6764_; 
v_unused_6764_ = lean_ctor_get(v_a_6742_, 1);
lean_dec(v_unused_6764_);
v___x_6753_ = v_a_6742_;
v_isShared_6754_ = v_isSharedCheck_6763_;
goto v_resetjp_6752_;
}
else
{
lean_inc(v_head_6751_);
lean_dec(v_a_6742_);
v___x_6753_ = lean_box(0);
v_isShared_6754_ = v_isSharedCheck_6763_;
goto v_resetjp_6752_;
}
v_resetjp_6752_:
{
lean_object* v___x_6755_; 
lean_inc(v_head_6751_);
v___x_6755_ = lean_infer_type(v_head_6751_, v_a_6743_, v_a_6744_, v_a_6745_, v_a_6746_);
if (lean_ptr_tag(v___x_6755_) == 0)
{
lean_object* v_a_6756_; lean_object* v___x_6758_; 
v_a_6756_ = lean_ctor_get(v___x_6755_, 0);
lean_inc(v_a_6756_);
lean_dec_ref_known(v___x_6755_, 1);
if (v_isShared_6754_ == 0)
{
lean_ctor_set_tag(v___x_6753_, 0);
lean_ctor_set(v___x_6753_, 1, v_a_6756_);
v___x_6758_ = v___x_6753_;
goto v_reusejp_6757_;
}
else
{
lean_object* v_reuseFailAlloc_6760_; 
v_reuseFailAlloc_6760_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6760_, 0, v_head_6751_);
lean_ctor_set(v_reuseFailAlloc_6760_, 1, v_a_6756_);
v___x_6758_ = v_reuseFailAlloc_6760_;
goto v_reusejp_6757_;
}
v_reusejp_6757_:
{
uint8_t v_tag_6759_; 
v_tag_6759_ = 0;
struct lean_results_1 _res = {v___x_6758_, v_tag_6759_};
return _res;
}
}
else
{
lean_object* v_a_6761_; uint8_t v_tag_6762_; 
lean_del_object(v___x_6753_);
lean_dec(v_head_6751_);
v_a_6761_ = lean_ctor_get(v___x_6755_, 0);
lean_inc(v_a_6761_);
lean_dec_ref_known(v___x_6755_, 1);
v_tag_6762_ = 1;
struct lean_results_1 _res = {v_a_6761_, v_tag_6762_};
return _res;
}
}
}
else
{
lean_object* v_head_6765_; lean_object* v___y_6766_; uint8_t v___y_6767_; 
lean_inc(v_tail_6750_);
v_head_6765_ = lean_ctor_get(v_a_6742_, 0);
lean_inc(v_head_6765_);
lean_dec_ref_known(v_a_6742_, 2);
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go(v_tail_6750_, v_a_6743_, v_a_6744_, v_a_6745_, v_a_6746_);
v___y_6766_ = _res.v0;
v___y_6767_ = _res.v1;
}
if (v___y_6767_ == 0)
{
lean_object* v_fst_6768_; lean_object* v_snd_6769_; lean_object* v___x_6771_; uint8_t v_isShared_6772_; uint8_t v_isSharedCheck_6785_; 
v_fst_6768_ = lean_ctor_get(v___y_6766_, 0);
v_snd_6769_ = lean_ctor_get(v___y_6766_, 1);
v_isSharedCheck_6785_ = !lean_is_exclusive(v___y_6766_);
if (v_isSharedCheck_6785_ == 0)
{
v___x_6771_ = v___y_6766_;
v_isShared_6772_ = v_isSharedCheck_6785_;
goto v_resetjp_6770_;
}
else
{
lean_inc(v_snd_6769_);
lean_inc(v_fst_6768_);
lean_dec(v___y_6766_);
v___x_6771_ = lean_box(0);
v_isShared_6772_ = v_isSharedCheck_6785_;
goto v_resetjp_6770_;
}
v_resetjp_6770_:
{
lean_object* v___x_6773_; 
lean_inc(v_head_6765_);
v___x_6773_ = lean_infer_type(v_head_6765_, v_a_6743_, v_a_6744_, v_a_6745_, v_a_6746_);
if (lean_ptr_tag(v___x_6773_) == 0)
{
lean_object* v_a_6774_; lean_object* v___x_6775_; lean_object* v___x_6776_; lean_object* v___x_6777_; lean_object* v___x_6778_; lean_object* v___x_6780_; 
v_a_6774_ = lean_ctor_get(v___x_6773_, 0);
lean_inc_n(v_a_6774_, 2);
lean_dec_ref_known(v___x_6773_, 1);
v___x_6775_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__9, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__9_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__9);
lean_inc(v_snd_6769_);
v___x_6776_ = l_Lean_mkApp4(v___x_6775_, v_a_6774_, v_snd_6769_, v_head_6765_, v_fst_6768_);
v___x_6777_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__11, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__11_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__11);
v___x_6778_ = l_Lean_mkAppB(v___x_6777_, v_a_6774_, v_snd_6769_);
if (v_isShared_6772_ == 0)
{
lean_ctor_set(v___x_6771_, 1, v___x_6778_);
lean_ctor_set(v___x_6771_, 0, v___x_6776_);
v___x_6780_ = v___x_6771_;
goto v_reusejp_6779_;
}
else
{
lean_object* v_reuseFailAlloc_6782_; 
v_reuseFailAlloc_6782_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6782_, 0, v___x_6776_);
lean_ctor_set(v_reuseFailAlloc_6782_, 1, v___x_6778_);
v___x_6780_ = v_reuseFailAlloc_6782_;
goto v_reusejp_6779_;
}
v_reusejp_6779_:
{
uint8_t v_tag_6781_; 
v_tag_6781_ = 0;
struct lean_results_1 _res = {v___x_6780_, v_tag_6781_};
return _res;
}
}
else
{
lean_object* v_a_6783_; uint8_t v_tag_6784_; 
lean_del_object(v___x_6771_);
lean_dec(v_snd_6769_);
lean_dec(v_fst_6768_);
lean_dec(v_head_6765_);
v_a_6783_ = lean_ctor_get(v___x_6773_, 0);
lean_inc(v_a_6783_);
lean_dec_ref_known(v___x_6773_, 1);
v_tag_6784_ = 1;
struct lean_results_1 _res = {v_a_6783_, v_tag_6784_};
return _res;
}
}
}
else
{
lean_dec(v_head_6765_);
struct lean_results_1 _res = {v___y_6766_, v___y_6767_};
return _res;
}
}
}
else
{
lean_object* v___x_6748_; uint8_t v_tag_6749_; 
v___x_6748_ = lean_obj_once(&l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__6, &l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__6_once, _init_l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___closed__6);
v_tag_6749_ = 0;
struct lean_results_1 _res = {v___x_6748_, v_tag_6749_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go___boxed(lean_object* v_a_6786_, lean_object* v_a_6787_, lean_object* v_a_6788_, lean_object* v_a_6789_, lean_object* v_a_6790_, lean_object* v_a_6791_){
_start:
{
lean_object* v_res_6792_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go(v_a_6786_, v_a_6787_, v_a_6788_, v_a_6789_, v_a_6790_);
v_res_6792_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6792_, 0, _res.v0);
}
lean_dec(v_a_6790_);
lean_dec_ref(v_a_6789_);
lean_dec(v_a_6788_);
lean_dec_ref(v_a_6787_);
return v_res_6792_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkAndIntroN(lean_object* v_hs_6793_, lean_object* v_a_6794_, lean_object* v_a_6795_, lean_object* v_a_6796_, lean_object* v_a_6797_){
_start:
{
lean_object* v___y_6799_; uint8_t v___y_6800_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_mkAndIntroN_go(v_hs_6793_, v_a_6794_, v_a_6795_, v_a_6796_, v_a_6797_);
v___y_6799_ = _res.v0;
v___y_6800_ = _res.v1;
}
if (v___y_6800_ == 0)
{
lean_object* v_fst_6801_; uint8_t v_tag_6802_; 
v_fst_6801_ = lean_ctor_get(v___y_6799_, 0);
lean_inc(v_fst_6801_);
lean_dec(v___y_6799_);
v_tag_6802_ = 0;
struct lean_results_1 _res = {v_fst_6801_, v_tag_6802_};
return _res;
}
else
{
uint8_t v_tag_6803_; 
v_tag_6803_ = 1;
struct lean_results_1 _res = {v___y_6799_, v_tag_6803_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkAndIntroN___boxed(lean_object* v_hs_6804_, lean_object* v_a_6805_, lean_object* v_a_6806_, lean_object* v_a_6807_, lean_object* v_a_6808_, lean_object* v_a_6809_){
_start:
{
lean_object* v_res_6810_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkAndIntroN(v_hs_6804_, v_a_6805_, v_a_6806_, v_a_6807_, v_a_6808_);
v_res_6810_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6810_, 0, _res.v0);
}
lean_dec(v_a_6808_);
lean_dec_ref(v_a_6807_);
lean_dec(v_a_6806_);
lean_dec_ref(v_a_6805_);
return v_res_6810_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_6866_; uint8_t v___x_6867_; lean_object* v___x_6868_; lean_object* v___y_6869_; uint8_t v___y_6870_; 
v___x_6866_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__27));
v___x_6867_ = 0;
v___x_6868_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2_));
{
struct lean_results_1 _res = l_Lean_registerTraceClass(v___x_6866_, v___x_6867_, v___x_6868_);
v___y_6869_ = _res.v0;
v___y_6870_ = _res.v1;
}
if (v___y_6870_ == 0)
{
lean_object* v___x_6871_; uint8_t v___x_6872_; lean_object* v___y_6873_; uint8_t v___y_6874_; 
lean_dec(v___y_6869_);
v___x_6871_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__31));
v___x_6872_ = 1;
{
struct lean_results_1 _res = l_Lean_registerTraceClass(v___x_6871_, v___x_6872_, v___x_6868_);
v___y_6873_ = _res.v0;
v___y_6874_ = _res.v1;
}
if (v___y_6874_ == 0)
{
lean_object* v___x_6875_; 
lean_dec(v___y_6873_);
v___x_6875_ = ((lean_object*)(l___private_Lean_Meta_AppBuilder_0__Lean_Meta_withAppBuilderTrace___redArg___closed__22));
return l_Lean_registerTraceClass(v___x_6875_, v___x_6872_, v___x_6868_);
}
else
{
struct lean_results_1 _res = {v___y_6873_, v___y_6874_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_6869_, v___y_6870_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2____boxed(lean_object* v_a_6878_){
_start:
{
lean_object* v_res_6879_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2_();
v_res_6879_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6879_, 0, _res.v0);
}
return v_res_6879_;
}
}
lean_object* runtime_initialize_Lean_Meta_SynthInstance(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_DecLevel(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_CtorRecognizer(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_HasAssignableMVar(uint8_t builtin);
lean_object* runtime_initialize_Lean_Structure(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_DecLevel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_CtorRecognizer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_HasAssignableMVar(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Structure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_AppBuilder_0__Lean_Meta_initFn_00___x40_Lean_Meta_AppBuilder_902289040____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_AppBuilder(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_SynthInstance(uint8_t builtin);
lean_object* initialize_Lean_Meta_DecLevel(uint8_t builtin);
lean_object* initialize_Lean_Meta_CtorRecognizer(uint8_t builtin);
lean_object* initialize_Lean_Meta_HasAssignableMVar(uint8_t builtin);
lean_object* initialize_Lean_Structure(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_DecLevel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_CtorRecognizer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_HasAssignableMVar(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Structure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_AppBuilder(builtin);
}
#ifdef __cplusplus
}
#endif
