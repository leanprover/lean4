// Lean compiler output
// Module: Lean.Meta.Constructions.CasesOn
// Imports: public import Lean.AddDecl public import Lean.Meta.Basic public import Lean.Meta.InferType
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
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_mkCasesOnName(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l___private_Lean_ReducibilityAttrs_0__Lean_setReducibilityStatusCore(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_markAuxRecursor(lean_object*, lean_object*);
struct lean_results_1 l_Lean_enableRealizationsForConst(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_InductiveVal_numCtors(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isPropFormerType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_isInductiveCore_x3f(lean_object*, lean_object*);
lean_object* l_Lean_mkRecName(lean_object*);
lean_object* l_Lean_Environment_findAsync_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_AsyncConstantInfo_toConstantInfo(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_head_x21___redArg(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Array_range(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Environment_hasUnsafe(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_sortLevel_x21(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_RecursorVal_getFirstMinorIdx(lean_object*);
lean_object* l_Lean_RecursorVal_getFirstIndexIdx(lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_Level_param___override(lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Subarray_get___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getForallBody(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
uint8_t l_Lean_LocalDecl_binderInfo(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_get_num_heartbeats();
double lean_float_of_nat(lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
double lean_float_div(double, double);
lean_object* lean_io_mono_nanos_now();
lean_object* l_Lean_Expr_eqv___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_ReaderT_pure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadControlTOfPure___redArg(lean_object*);
uint8_t l_Array_contains___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_withLocalDecl___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Meta_forallTelescope___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__2(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__1;
static const lean_closure_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__2 = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__2_value;
static const lean_closure_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__3 = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__3_value;
static const lean_closure_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__4 = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__4_value;
static const lean_closure_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__5 = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__5_value;
static const lean_closure_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_eqv___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__6 = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__1___boxed(lean_object**);
static const lean_array_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__4(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__4___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnFromRec___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnFromRec___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkCasesOnFromRec_spec__3___lam__0(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkCasesOnFromRec_spec__3___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkCasesOnFromRec_spec__3(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkCasesOnFromRec_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_mkCasesOnFromRec_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_mkCasesOnFromRec_spec__2(lean_object*, lean_object*);
static const lean_string_object l_Lean_mkCasesOnFromRec___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "PUnit"};
static const lean_object* l_Lean_mkCasesOnFromRec___lam__1___closed__0 = (const lean_object*)&l_Lean_mkCasesOnFromRec___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_mkCasesOnFromRec___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkCasesOnFromRec___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(23, 153, 158, 141, 176, 162, 235, 153)}};
static const lean_object* l_Lean_mkCasesOnFromRec___lam__1___closed__1 = (const lean_object*)&l_Lean_mkCasesOnFromRec___lam__1___closed__1_value;
static const lean_string_object l_Lean_mkCasesOnFromRec___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "unit"};
static const lean_object* l_Lean_mkCasesOnFromRec___lam__1___closed__2 = (const lean_object*)&l_Lean_mkCasesOnFromRec___lam__1___closed__2_value;
static const lean_ctor_object l_Lean_mkCasesOnFromRec___lam__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkCasesOnFromRec___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(23, 153, 158, 141, 176, 162, 235, 153)}};
static const lean_ctor_object l_Lean_mkCasesOnFromRec___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkCasesOnFromRec___lam__1___closed__3_value_aux_0),((lean_object*)&l_Lean_mkCasesOnFromRec___lam__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(146, 91, 82, 196, 249, 72, 203, 194)}};
static const lean_object* l_Lean_mkCasesOnFromRec___lam__1___closed__3 = (const lean_object*)&l_Lean_mkCasesOnFromRec___lam__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnFromRec___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnFromRec___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__0 = (const lean_object*)&l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__1;
static const lean_string_object l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "` is not a recursor"};
static const lean_object* l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__2 = (const lean_object*)&l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__2_value;
static lean_once_cell_t l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__3;
static const lean_string_object l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Lean.MonadEnv"};
static const lean_object* l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__4 = (const lean_object*)&l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__4_value;
static const lean_string_object l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Lean.isRec\?"};
static const lean_object* l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__5 = (const lean_object*)&l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__5_value;
static const lean_string_object l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__6 = (const lean_object*)&l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__6_value;
static lean_once_cell_t l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_mkCasesOnFromRec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_mkCasesOnFromRec___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_mkCasesOnFromRec___closed__0 = (const lean_object*)&l_Lean_mkCasesOnFromRec___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnFromRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnFromRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_mkCasesOnFromRec_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__4;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__21;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__22 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__22_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__23;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__24 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__24_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__25;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__26 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__26_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__27;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isLargeEliminating___at___00Lean_isCasesOnViaProjs_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_isCasesOnViaProjs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isCasesOnViaProjs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isCasesOnViaProjs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnViaProjs_x3f_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnViaProjs_x3f_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnViaProjs_x3f_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnViaProjs_x3f_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnViaProjs_x3f_spec__4___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnViaProjs_x3f_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnViaProjs_x3f_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnViaProjs_x3f_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_mkCasesOnViaProjs_x3f_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_mkCasesOnViaProjs_x3f_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_mkCasesOnViaProjs_x3f_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_mkCasesOnViaProjs_x3f_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_mkCasesOnViaProjs_x3f_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_mkCasesOnViaProjs_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnViaProjs_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnViaProjs_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnViaProjs_x3f___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnViaProjs_x3f___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "` is not a constructor"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__0 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__1;
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Lean.isCtor\?"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__2 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__2_value;
static lean_once_cell_t l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "` is not an inductive type"};
static const lean_object* l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0___closed__0 = (const lean_object*)&l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkCasesOnViaProjs_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkCasesOnViaProjs_x3f___closed__0;
static lean_once_cell_t l_Lean_mkCasesOnViaProjs_x3f___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkCasesOnViaProjs_x3f___closed__1;
static const lean_array_object l_Lean_mkCasesOnViaProjs_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_mkCasesOnViaProjs_x3f___closed__2 = (const lean_object*)&l_Lean_mkCasesOnViaProjs_x3f___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnViaProjs_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnViaProjs_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2(lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_mkCasesOn_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_mkCasesOn_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOn___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOn___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1_spec__2___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1_spec__2___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__0;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__2;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__3;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__4;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__5;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOn___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOn___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOn___lam__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOn___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__7_spec__8(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__7_spec__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__10___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__9(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__9___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__8___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__8___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_mkCasesOn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l_Lean_mkCasesOn___closed__0 = (const lean_object*)&l_Lean_mkCasesOn___closed__0_value;
static const lean_string_object l_Lean_mkCasesOn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "mkCasesOn"};
static const lean_object* l_Lean_mkCasesOn___closed__1 = (const lean_object*)&l_Lean_mkCasesOn___closed__1_value;
static const lean_ctor_object l_Lean_mkCasesOn___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkCasesOn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l_Lean_mkCasesOn___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_mkCasesOn___closed__2_value_aux_0),((lean_object*)&l_Lean_mkCasesOn___closed__1_value),LEAN_SCALAR_PTR_LITERAL(210, 62, 169, 32, 175, 179, 252, 201)}};
static const lean_object* l_Lean_mkCasesOn___closed__2 = (const lean_object*)&l_Lean_mkCasesOn___closed__2_value;
static const lean_string_object l_Lean_mkCasesOn___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_mkCasesOn___closed__3 = (const lean_object*)&l_Lean_mkCasesOn___closed__3_value;
static const lean_string_object l_Lean_mkCasesOn___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_mkCasesOn___closed__4 = (const lean_object*)&l_Lean_mkCasesOn___closed__4_value;
static const lean_ctor_object l_Lean_mkCasesOn___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkCasesOn___closed__4_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_mkCasesOn___closed__5 = (const lean_object*)&l_Lean_mkCasesOn___closed__5_value;
static lean_once_cell_t l_Lean_mkCasesOn___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkCasesOn___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1(lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__0_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__0_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__0_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__1_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__0_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__1_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__1_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__3_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__1_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__3_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__3_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__4_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__3_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value),((lean_object*)&l_Lean_mkCasesOn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__4_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__4_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__5_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Constructions"};
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__5_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__5_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__6_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__4_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__5_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(224, 107, 212, 234, 74, 49, 105, 87)}};
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__6_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__6_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__7_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "CasesOn"};
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__7_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__7_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__8_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__6_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__7_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(169, 138, 163, 69, 218, 172, 3, 193)}};
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__8_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__8_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__9_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__8_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(236, 93, 225, 44, 98, 194, 222, 198)}};
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__9_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__9_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__10_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__9_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(237, 210, 255, 39, 71, 150, 217, 233)}};
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__10_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__10_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__11_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__11_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__11_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__12_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__10_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__11_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(196, 108, 49, 213, 198, 16, 112, 74)}};
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__12_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__12_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__13_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__13_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__13_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__14_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__12_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__13_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(77, 136, 138, 61, 141, 154, 156, 94)}};
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__14_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__14_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__15_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__14_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(56, 243, 213, 167, 134, 227, 5, 96)}};
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__15_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__15_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__16_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__15_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value),((lean_object*)&l_Lean_mkCasesOn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 216, 218, 215, 246, 206, 35, 172)}};
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__16_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__16_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__17_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__16_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__5_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(50, 250, 31, 145, 63, 77, 70, 221)}};
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__17_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__17_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__18_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__17_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__7_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(99, 98, 44, 117, 252, 253, 129, 45)}};
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__18_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__18_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__19_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__18_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value),((lean_object*)(((size_t)(989523109) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(33, 63, 231, 116, 95, 206, 102, 190)}};
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__19_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__19_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__20_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__20_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__20_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__21_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__19_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__20_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(162, 168, 149, 82, 136, 252, 169, 218)}};
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__21_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__21_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__22_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__22_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__22_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__23_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__21_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__22_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(46, 82, 99, 185, 147, 204, 210, 220)}};
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__23_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__23_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__24_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__23_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(191, 22, 202, 159, 104, 165, 236, 145)}};
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__24_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__24_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__2(lean_object* v_unit_1_, uint8_t v___x_2_, uint8_t v___x_3_, lean_object* v_vars_4_, lean_object* v_x_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_, lean_object* v___y_9_){
_start:
{
uint8_t v___x_11_; 
v___x_11_ = 1;
return l_Lean_Meta_mkForallFVars(v_vars_4_, v_unit_1_, v___x_2_, v___x_3_, v___x_3_, v___x_11_, v___y_6_, v___y_7_, v___y_8_, v___y_9_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__2___boxed(lean_object* v_unit_14_, lean_object* v___x_15_, lean_object* v___x_16_, lean_object* v_vars_17_, lean_object* v_x_18_, lean_object* v___y_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_){
_start:
{
uint8_t v___x_465__boxed_24_; uint8_t v___x_466__boxed_25_; lean_object* v_res_26_; 
v___x_465__boxed_24_ = lean_unbox(v___x_15_);
v___x_466__boxed_25_ = lean_unbox(v___x_16_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__2(v_unit_14_, v___x_465__boxed_24_, v___x_466__boxed_25_, v_vars_17_, v_x_18_, v___y_19_, v___y_20_, v___y_21_, v___y_22_);
v_res_26_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_26_, 0, _res.v0);
}
lean_dec(v___y_22_);
lean_dec_ref(v___y_21_);
lean_dec(v___y_20_);
lean_dec_ref(v___y_19_);
lean_dec_ref(v_x_18_);
lean_dec_ref(v_vars_17_);
return v_res_26_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__0(void){
_start:
{
lean_object* v___x_27_; 
v___x_27_ = l_instMonadEIO___redArg();
return v___x_27_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__1(void){
_start:
{
lean_object* v___x_28_; lean_object* v___x_29_; 
v___x_28_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__0, &l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__0_once, _init_l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__0);
v___x_29_ = l_StateRefT_x27_instMonad___redArg(v___x_28_);
return v___x_29_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__0(lean_object* v_minorVars_35_, lean_object* v_fields_36_, lean_object* v_motives_37_, lean_object* v_ourMotive_38_, lean_object* v_unit_39_, lean_object* v_body_40_, lean_object* v_k_41_, lean_object* v_var_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_){
_start:
{
lean_object* v___x_48_; lean_object* v___x_49_; 
lean_inc_ref(v_var_42_);
v___x_48_ = lean_array_push(v_minorVars_35_, v_var_42_);
v___x_49_ = lean_array_push(v_fields_36_, v_var_42_);
return l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor(v_motives_37_, v_ourMotive_38_, v_unit_39_, v_body_40_, v___x_48_, v___x_49_, v_k_41_, v___y_43_, v___y_44_, v___y_45_, v___y_46_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__0___boxed(lean_object* v_minorVars_52_, lean_object* v_fields_53_, lean_object* v_motives_54_, lean_object* v_ourMotive_55_, lean_object* v_unit_56_, lean_object* v_body_57_, lean_object* v_k_58_, lean_object* v_var_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_){
_start:
{
lean_object* v_res_65_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__0(v_minorVars_52_, v_fields_53_, v_motives_54_, v_ourMotive_55_, v_unit_56_, v_body_57_, v_k_58_, v_var_59_, v___y_60_, v___y_61_, v___y_62_, v___y_63_);
v_res_65_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_65_, 0, _res.v0);
}
lean_dec(v___y_63_);
lean_dec_ref(v___y_62_);
lean_dec(v___y_61_);
lean_dec_ref(v___y_60_);
return v_res_65_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__1___boxed(lean_object* v_minorVars_66_, lean_object* v_motives_67_, lean_object* v_ourMotive_68_, lean_object* v_unit_69_, lean_object* v_body_70_, lean_object* v_fields_71_, lean_object* v_k_72_, lean_object* v_var_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_){
_start:
{
lean_object* v_res_79_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__1(v_minorVars_66_, v_motives_67_, v_ourMotive_68_, v_unit_69_, v_body_70_, v_fields_71_, v_k_72_, v_var_73_, v___y_74_, v___y_75_, v___y_76_, v___y_77_);
v_res_79_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_79_, 0, _res.v0);
}
lean_dec(v___y_77_);
lean_dec_ref(v___y_76_);
lean_dec(v___y_75_);
lean_dec_ref(v___y_74_);
return v_res_79_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor(lean_object* v_motives_80_, lean_object* v_ourMotive_81_, lean_object* v_unit_82_, lean_object* v_type_83_, lean_object* v_minorVars_84_, lean_object* v_fields_85_, lean_object* v_k_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_){
_start:
{
lean_object* v___x_92_; lean_object* v_toApplicative_93_; lean_object* v_toFunctor_94_; lean_object* v_toSeq_95_; lean_object* v_toSeqLeft_96_; lean_object* v_toSeqRight_97_; lean_object* v___f_98_; lean_object* v___f_99_; lean_object* v___f_100_; lean_object* v___f_101_; lean_object* v___x_102_; lean_object* v___f_103_; lean_object* v___f_104_; lean_object* v___f_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v_toApplicative_109_; lean_object* v___x_111_; uint8_t v_isShared_112_; uint8_t v_isSharedCheck_184_; 
v___x_92_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__1, &l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__1_once, _init_l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__1);
v_toApplicative_93_ = lean_ctor_get(v___x_92_, 0);
v_toFunctor_94_ = lean_ctor_get(v_toApplicative_93_, 0);
v_toSeq_95_ = lean_ctor_get(v_toApplicative_93_, 2);
v_toSeqLeft_96_ = lean_ctor_get(v_toApplicative_93_, 3);
v_toSeqRight_97_ = lean_ctor_get(v_toApplicative_93_, 4);
v___f_98_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__2));
v___f_99_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__3));
lean_inc_ref_n(v_toFunctor_94_, 2);
v___f_100_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_100_, 0, v_toFunctor_94_);
v___f_101_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_101_, 0, v_toFunctor_94_);
v___x_102_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_102_, 0, v___f_100_);
lean_ctor_set(v___x_102_, 1, v___f_101_);
lean_inc(v_toSeqRight_97_);
v___f_103_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_103_, 0, v_toSeqRight_97_);
lean_inc(v_toSeqLeft_96_);
v___f_104_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_104_, 0, v_toSeqLeft_96_);
lean_inc(v_toSeq_95_);
v___f_105_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_105_, 0, v_toSeq_95_);
v___x_106_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_106_, 0, v___x_102_);
lean_ctor_set(v___x_106_, 1, v___f_98_);
lean_ctor_set(v___x_106_, 2, v___f_105_);
lean_ctor_set(v___x_106_, 3, v___f_104_);
lean_ctor_set(v___x_106_, 4, v___f_103_);
v___x_107_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_107_, 0, v___x_106_);
lean_ctor_set(v___x_107_, 1, v___f_99_);
v___x_108_ = l_StateRefT_x27_instMonad___redArg(v___x_107_);
v_toApplicative_109_ = lean_ctor_get(v___x_108_, 0);
v_isSharedCheck_184_ = !lean_is_exclusive(v___x_108_);
if (v_isSharedCheck_184_ == 0)
{
lean_object* v_unused_185_; 
v_unused_185_ = lean_ctor_get(v___x_108_, 1);
lean_dec(v_unused_185_);
v___x_111_ = v___x_108_;
v_isShared_112_ = v_isSharedCheck_184_;
goto v_resetjp_110_;
}
else
{
lean_inc(v_toApplicative_109_);
lean_dec(v___x_108_);
v___x_111_ = lean_box(0);
v_isShared_112_ = v_isSharedCheck_184_;
goto v_resetjp_110_;
}
v_resetjp_110_:
{
lean_object* v_toFunctor_113_; lean_object* v_toSeq_114_; lean_object* v_toSeqLeft_115_; lean_object* v_toSeqRight_116_; lean_object* v___x_118_; uint8_t v_isShared_119_; uint8_t v_isSharedCheck_182_; 
v_toFunctor_113_ = lean_ctor_get(v_toApplicative_109_, 0);
v_toSeq_114_ = lean_ctor_get(v_toApplicative_109_, 2);
v_toSeqLeft_115_ = lean_ctor_get(v_toApplicative_109_, 3);
v_toSeqRight_116_ = lean_ctor_get(v_toApplicative_109_, 4);
v_isSharedCheck_182_ = !lean_is_exclusive(v_toApplicative_109_);
if (v_isSharedCheck_182_ == 0)
{
lean_object* v_unused_183_; 
v_unused_183_ = lean_ctor_get(v_toApplicative_109_, 1);
lean_dec(v_unused_183_);
v___x_118_ = v_toApplicative_109_;
v_isShared_119_ = v_isSharedCheck_182_;
goto v_resetjp_117_;
}
else
{
lean_inc(v_toSeqRight_116_);
lean_inc(v_toSeqLeft_115_);
lean_inc(v_toSeq_114_);
lean_inc(v_toFunctor_113_);
lean_dec(v_toApplicative_109_);
v___x_118_ = lean_box(0);
v_isShared_119_ = v_isSharedCheck_182_;
goto v_resetjp_117_;
}
v_resetjp_117_:
{
lean_object* v___f_120_; lean_object* v___f_121_; lean_object* v___f_122_; lean_object* v___f_123_; lean_object* v___x_124_; lean_object* v___f_125_; lean_object* v___f_126_; lean_object* v___f_127_; lean_object* v___x_129_; 
v___f_120_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__4));
v___f_121_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__5));
lean_inc_ref(v_toFunctor_113_);
v___f_122_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_122_, 0, v_toFunctor_113_);
v___f_123_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_123_, 0, v_toFunctor_113_);
v___x_124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_124_, 0, v___f_122_);
lean_ctor_set(v___x_124_, 1, v___f_123_);
v___f_125_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_125_, 0, v_toSeqRight_116_);
v___f_126_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_126_, 0, v_toSeqLeft_115_);
v___f_127_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_127_, 0, v_toSeq_114_);
if (v_isShared_119_ == 0)
{
lean_ctor_set(v___x_118_, 4, v___f_125_);
lean_ctor_set(v___x_118_, 3, v___f_126_);
lean_ctor_set(v___x_118_, 2, v___f_127_);
lean_ctor_set(v___x_118_, 1, v___f_120_);
lean_ctor_set(v___x_118_, 0, v___x_124_);
v___x_129_ = v___x_118_;
goto v_reusejp_128_;
}
else
{
lean_object* v_reuseFailAlloc_181_; 
v_reuseFailAlloc_181_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_181_, 0, v___x_124_);
lean_ctor_set(v_reuseFailAlloc_181_, 1, v___f_120_);
lean_ctor_set(v_reuseFailAlloc_181_, 2, v___f_127_);
lean_ctor_set(v_reuseFailAlloc_181_, 3, v___f_126_);
lean_ctor_set(v_reuseFailAlloc_181_, 4, v___f_125_);
v___x_129_ = v_reuseFailAlloc_181_;
goto v_reusejp_128_;
}
v_reusejp_128_:
{
lean_object* v___x_131_; 
if (v_isShared_112_ == 0)
{
lean_ctor_set(v___x_111_, 1, v___f_121_);
lean_ctor_set(v___x_111_, 0, v___x_129_);
v___x_131_ = v___x_111_;
goto v_reusejp_130_;
}
else
{
lean_object* v_reuseFailAlloc_180_; 
v_reuseFailAlloc_180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_180_, 0, v___x_129_);
lean_ctor_set(v_reuseFailAlloc_180_, 1, v___f_121_);
v___x_131_ = v_reuseFailAlloc_180_;
goto v_reusejp_130_;
}
v_reusejp_130_:
{
lean_object* v_toApplicative_132_; lean_object* v_toFunctor_133_; lean_object* v_toSeq_134_; lean_object* v_toSeqLeft_135_; lean_object* v_toSeqRight_136_; lean_object* v___f_137_; lean_object* v___f_138_; lean_object* v___x_139_; lean_object* v___f_140_; lean_object* v___f_141_; lean_object* v___f_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; 
v_toApplicative_132_ = lean_ctor_get(v___x_92_, 0);
v_toFunctor_133_ = lean_ctor_get(v_toApplicative_132_, 0);
v_toSeq_134_ = lean_ctor_get(v_toApplicative_132_, 2);
v_toSeqLeft_135_ = lean_ctor_get(v_toApplicative_132_, 3);
v_toSeqRight_136_ = lean_ctor_get(v_toApplicative_132_, 4);
lean_inc_ref_n(v_toFunctor_133_, 2);
v___f_137_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_137_, 0, v_toFunctor_133_);
v___f_138_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_138_, 0, v_toFunctor_133_);
v___x_139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_139_, 0, v___f_137_);
lean_ctor_set(v___x_139_, 1, v___f_138_);
lean_inc(v_toSeqRight_136_);
v___f_140_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_140_, 0, v_toSeqRight_136_);
lean_inc(v_toSeqLeft_135_);
v___f_141_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_141_, 0, v_toSeqLeft_135_);
lean_inc(v_toSeq_134_);
v___f_142_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_142_, 0, v_toSeq_134_);
v___x_143_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_143_, 0, v___x_139_);
lean_ctor_set(v___x_143_, 1, v___f_98_);
lean_ctor_set(v___x_143_, 2, v___f_142_);
lean_ctor_set(v___x_143_, 3, v___f_141_);
lean_ctor_set(v___x_143_, 4, v___f_140_);
v___x_144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_144_, 0, v___x_143_);
lean_ctor_set(v___x_144_, 1, v___f_99_);
v___x_145_ = l_StateRefT_x27_instMonad___redArg(v___x_144_);
v___x_146_ = lean_alloc_closure((void*)(l_ReaderT_pure___boxed), 6, 3);
lean_closure_set(v___x_146_, 0, lean_box(0));
lean_closure_set(v___x_146_, 1, lean_box(0));
lean_closure_set(v___x_146_, 2, v___x_145_);
v___x_147_ = l_instMonadControlTOfPure___redArg(v___x_146_);
if (lean_ptr_tag(v_type_83_) == 7)
{
lean_object* v_binderName_148_; lean_object* v_binderType_149_; lean_object* v_body_150_; uint8_t v_binderInfo_151_; lean_object* v___x_152_; lean_object* v_t_153_; lean_object* v___x_154_; lean_object* v_head_155_; uint8_t v___x_156_; 
v_binderName_148_ = lean_ctor_get(v_type_83_, 0);
lean_inc(v_binderName_148_);
v_binderType_149_ = lean_ctor_get(v_type_83_, 1);
lean_inc_ref(v_binderType_149_);
v_body_150_ = lean_ctor_get(v_type_83_, 2);
lean_inc_ref(v_body_150_);
v_binderInfo_151_ = lean_ctor_get_uint8(v_type_83_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_type_83_, 3);
v___x_152_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__6));
v_t_153_ = lean_expr_instantiate_rev(v_binderType_149_, v_minorVars_84_);
lean_dec_ref(v_binderType_149_);
v___x_154_ = l_Lean_Expr_getForallBody(v_t_153_);
v_head_155_ = l_Lean_Expr_getAppFn(v___x_154_);
lean_dec_ref(v___x_154_);
lean_inc_ref(v_head_155_);
lean_inc_ref(v_motives_80_);
v___x_156_ = l_Array_contains___redArg(v___x_152_, v_motives_80_, v_head_155_);
if (v___x_156_ == 0)
{
lean_object* v___f_157_; uint8_t v___x_158_; lean_object* v___x_421__overap_159_; lean_object* v___x_160_; 
lean_dec_ref(v_head_155_);
v___f_157_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__0___boxed), 13, 7);
lean_closure_set(v___f_157_, 0, v_minorVars_84_);
lean_closure_set(v___f_157_, 1, v_fields_85_);
lean_closure_set(v___f_157_, 2, v_motives_80_);
lean_closure_set(v___f_157_, 3, v_ourMotive_81_);
lean_closure_set(v___f_157_, 4, v_unit_82_);
lean_closure_set(v___f_157_, 5, v_body_150_);
lean_closure_set(v___f_157_, 6, v_k_86_);
v___x_158_ = 0;
v___x_421__overap_159_ = l_Lean_Meta_withLocalDecl___redArg(v___x_147_, v___x_131_, v_binderName_148_, v_binderInfo_151_, v_t_153_, v___f_157_, v___x_158_);
lean_inc(v_a_90_);
lean_inc_ref(v_a_89_);
lean_inc(v_a_88_);
lean_inc_ref(v_a_87_);
v___x_160_ = lean_apply_5(v___x_421__overap_159_, v_a_87_, v_a_88_, v_a_89_, v_a_90_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_160_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_160_);
lean_dec_ref(v___x_160_);
return _res;
}
else
{
uint8_t v___x_161_; 
v___x_161_ = lean_expr_eqv(v_ourMotive_81_, v_head_155_);
lean_dec_ref(v_head_155_);
if (v___x_161_ == 0)
{
lean_object* v___f_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___f_165_; lean_object* v___x_423__overap_166_; lean_object* v___x_167_; 
lean_inc_ref(v_unit_82_);
v___f_162_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__1___boxed), 13, 7);
lean_closure_set(v___f_162_, 0, v_minorVars_84_);
lean_closure_set(v___f_162_, 1, v_motives_80_);
lean_closure_set(v___f_162_, 2, v_ourMotive_81_);
lean_closure_set(v___f_162_, 3, v_unit_82_);
lean_closure_set(v___f_162_, 4, v_body_150_);
lean_closure_set(v___f_162_, 5, v_fields_85_);
lean_closure_set(v___f_162_, 6, v_k_86_);
v___x_163_ = lean_box(v___x_161_);
v___x_164_ = lean_box(v___x_156_);
v___f_165_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__2___boxed), 10, 3);
lean_closure_set(v___f_165_, 0, v_unit_82_);
lean_closure_set(v___f_165_, 1, v___x_163_);
lean_closure_set(v___f_165_, 2, v___x_164_);
lean_inc_ref(v___x_131_);
lean_inc_ref(v___x_147_);
v___x_423__overap_166_ = l_Lean_Meta_forallTelescope___redArg(v___x_147_, v___x_131_, v_t_153_, v___f_165_, v___x_161_);
lean_inc(v_a_90_);
lean_inc_ref(v_a_89_);
lean_inc(v_a_88_);
lean_inc_ref(v_a_87_);
v___x_167_ = lean_apply_5(v___x_423__overap_166_, v_a_87_, v_a_88_, v_a_89_, v_a_90_, lean_box(0));
if (lean_obj_tag(v___x_167_) == 0)
{
lean_object* v_a_168_; uint8_t v___x_169_; lean_object* v___x_425__overap_170_; lean_object* v___x_171_; 
v_a_168_ = lean_ctor_get(v___x_167_, 0);
lean_inc(v_a_168_);
lean_dec_ref_known(v___x_167_, 1);
v___x_169_ = 0;
v___x_425__overap_170_ = l_Lean_Meta_withLocalDecl___redArg(v___x_147_, v___x_131_, v_binderName_148_, v_binderInfo_151_, v_a_168_, v___f_162_, v___x_169_);
lean_inc(v_a_90_);
lean_inc_ref(v_a_89_);
lean_inc(v_a_88_);
lean_inc_ref(v_a_87_);
v___x_171_ = lean_apply_5(v___x_425__overap_170_, v_a_87_, v_a_88_, v_a_89_, v_a_90_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_171_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_171_);
lean_dec_ref(v___x_171_);
return _res;
}
else
{
lean_object* v_a_172_; uint8_t v_tag_173_; 
lean_dec_ref(v___f_162_);
lean_dec(v_binderName_148_);
lean_dec_ref(v___x_147_);
lean_dec_ref(v___x_131_);
v_a_172_ = lean_ctor_get(v___x_167_, 0);
lean_inc(v_a_172_);
lean_dec_ref_known(v___x_167_, 1);
v_tag_173_ = 1;
struct lean_results_1 _res = {v_a_172_, v_tag_173_};
return _res;
}
}
else
{
lean_object* v___f_174_; uint8_t v___x_175_; lean_object* v___x_427__overap_176_; lean_object* v___x_177_; 
v___f_174_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__1___boxed), 13, 7);
lean_closure_set(v___f_174_, 0, v_minorVars_84_);
lean_closure_set(v___f_174_, 1, v_motives_80_);
lean_closure_set(v___f_174_, 2, v_ourMotive_81_);
lean_closure_set(v___f_174_, 3, v_unit_82_);
lean_closure_set(v___f_174_, 4, v_body_150_);
lean_closure_set(v___f_174_, 5, v_fields_85_);
lean_closure_set(v___f_174_, 6, v_k_86_);
v___x_175_ = 0;
v___x_427__overap_176_ = l_Lean_Meta_withLocalDecl___redArg(v___x_147_, v___x_131_, v_binderName_148_, v_binderInfo_151_, v_t_153_, v___f_174_, v___x_175_);
lean_inc(v_a_90_);
lean_inc_ref(v_a_89_);
lean_inc(v_a_88_);
lean_inc_ref(v_a_87_);
v___x_177_ = lean_apply_5(v___x_427__overap_176_, v_a_87_, v_a_88_, v_a_89_, v_a_90_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_177_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_177_);
lean_dec_ref(v___x_177_);
return _res;
}
}
}
else
{
lean_object* v___x_178_; lean_object* v___x_179_; 
lean_dec_ref(v___x_147_);
lean_dec_ref(v___x_131_);
lean_dec_ref(v_unit_82_);
lean_dec_ref(v_ourMotive_81_);
lean_dec_ref(v_motives_80_);
v___x_178_ = lean_expr_instantiate_rev(v_type_83_, v_minorVars_84_);
lean_dec_ref(v_type_83_);
lean_inc(v_a_90_);
lean_inc_ref(v_a_89_);
lean_inc(v_a_88_);
lean_inc_ref(v_a_87_);
v___x_179_ = lean_apply_8(v_k_86_, v_minorVars_84_, v_fields_85_, v___x_178_, v_a_87_, v_a_88_, v_a_89_, v_a_90_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_179_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_179_);
lean_dec_ref(v___x_179_);
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__1(lean_object* v_minorVars_186_, lean_object* v_motives_187_, lean_object* v_ourMotive_188_, lean_object* v_unit_189_, lean_object* v_body_190_, lean_object* v_fields_191_, lean_object* v_k_192_, lean_object* v_var_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_, lean_object* v___y_197_){
_start:
{
lean_object* v___x_199_; 
v___x_199_ = lean_array_push(v_minorVars_186_, v_var_193_);
return l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor(v_motives_187_, v_ourMotive_188_, v_unit_189_, v_body_190_, v___x_199_, v_fields_191_, v_k_192_, v___y_194_, v___y_195_, v___y_196_, v___y_197_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___boxed(lean_object* v_motives_202_, lean_object* v_ourMotive_203_, lean_object* v_unit_204_, lean_object* v_type_205_, lean_object* v_minorVars_206_, lean_object* v_fields_207_, lean_object* v_k_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_, lean_object* v_a_213_){
_start:
{
lean_object* v_res_214_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor(v_motives_202_, v_ourMotive_203_, v_unit_204_, v_type_205_, v_minorVars_206_, v_fields_207_, v_k_208_, v_a_209_, v_a_210_, v_a_211_, v_a_212_);
v_res_214_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_214_, 0, _res.v0);
}
lean_dec(v_a_212_);
lean_dec_ref(v_a_211_);
lean_dec(v_a_210_);
lean_dec_ref(v_a_209_);
return v_res_214_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg___lam__0(lean_object* v_k_215_, lean_object* v_b_216_, lean_object* v___y_217_, lean_object* v___y_218_, lean_object* v___y_219_, lean_object* v___y_220_){
_start:
{
lean_object* v___x_222_; 
lean_inc(v___y_220_);
lean_inc_ref(v___y_219_);
lean_inc(v___y_218_);
lean_inc_ref(v___y_217_);
v___x_222_ = lean_apply_6(v_k_215_, v_b_216_, v___y_217_, v___y_218_, v___y_219_, v___y_220_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_222_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_222_);
lean_dec_ref(v___x_222_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg___lam__0___boxed(lean_object* v_k_223_, lean_object* v_b_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_, lean_object* v___y_229_){
_start:
{
lean_object* v_res_230_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg___lam__0(v_k_223_, v_b_224_, v___y_225_, v___y_226_, v___y_227_, v___y_228_);
v_res_230_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_230_, 0, _res.v0);
}
lean_dec(v___y_228_);
lean_dec_ref(v___y_227_);
lean_dec(v___y_226_);
lean_dec_ref(v___y_225_);
return v_res_230_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg(lean_object* v_name_231_, uint8_t v_bi_232_, lean_object* v_type_233_, lean_object* v_k_234_, uint8_t v_kind_235_, lean_object* v___y_236_, lean_object* v___y_237_, lean_object* v___y_238_, lean_object* v___y_239_){
_start:
{
lean_object* v___f_241_; lean_object* v___y_242_; uint8_t v___y_243_; 
v___f_241_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_241_, 0, v_k_234_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_231_, v_bi_232_, v_type_233_, v___f_241_, v_kind_235_, v___y_236_, v___y_237_, v___y_238_, v___y_239_);
v___y_242_ = _res.v0;
v___y_243_ = _res.v1;
}
if (v___y_243_ == 0)
{
uint8_t v_tag_244_; 
v_tag_244_ = 0;
struct lean_results_1 _res = {v___y_242_, v_tag_244_};
return _res;
}
else
{
uint8_t v_tag_245_; 
v_tag_245_ = 1;
struct lean_results_1 _res = {v___y_242_, v_tag_245_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg___boxed(lean_object* v_name_246_, lean_object* v_bi_247_, lean_object* v_type_248_, lean_object* v_k_249_, lean_object* v_kind_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_){
_start:
{
uint8_t v_bi_boxed_256_; uint8_t v_kind_boxed_257_; lean_object* v_res_258_; 
v_bi_boxed_256_ = lean_unbox(v_bi_247_);
v_kind_boxed_257_ = lean_unbox(v_kind_250_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg(v_name_246_, v_bi_boxed_256_, v_type_248_, v_k_249_, v_kind_boxed_257_, v___y_251_, v___y_252_, v___y_253_, v___y_254_);
v_res_258_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_258_, 0, _res.v0);
}
lean_dec(v___y_254_);
lean_dec_ref(v___y_253_);
lean_dec(v___y_252_);
lean_dec_ref(v___y_251_);
return v_res_258_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0(lean_object* v_00_u03b1_259_, lean_object* v_name_260_, uint8_t v_bi_261_, lean_object* v_type_262_, lean_object* v_k_263_, uint8_t v_kind_264_, lean_object* v___y_265_, lean_object* v___y_266_, lean_object* v___y_267_, lean_object* v___y_268_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg(v_name_260_, v_bi_261_, v_type_262_, v_k_263_, v_kind_264_, v___y_265_, v___y_266_, v___y_267_, v___y_268_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___boxed(lean_object* v_00_u03b1_272_, lean_object* v_name_273_, lean_object* v_bi_274_, lean_object* v_type_275_, lean_object* v_k_276_, lean_object* v_kind_277_, lean_object* v___y_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_, lean_object* v___y_282_){
_start:
{
uint8_t v_bi_boxed_283_; uint8_t v_kind_boxed_284_; lean_object* v_res_285_; 
v_bi_boxed_283_ = lean_unbox(v_bi_274_);
v_kind_boxed_284_ = lean_unbox(v_kind_277_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0(v_00_u03b1_272_, v_name_273_, v_bi_boxed_283_, v_type_275_, v_k_276_, v_kind_boxed_284_, v___y_278_, v___y_279_, v___y_280_, v___y_281_);
v_res_285_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_285_, 0, _res.v0);
}
lean_dec(v___y_281_);
lean_dec_ref(v___y_280_);
lean_dec(v___y_279_);
lean_dec_ref(v___y_278_);
return v_res_285_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg___lam__0(lean_object* v_k_286_, lean_object* v_b_287_, lean_object* v_c_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_, lean_object* v___y_292_){
_start:
{
lean_object* v___x_294_; 
lean_inc(v___y_292_);
lean_inc_ref(v___y_291_);
lean_inc(v___y_290_);
lean_inc_ref(v___y_289_);
v___x_294_ = lean_apply_7(v_k_286_, v_b_287_, v_c_288_, v___y_289_, v___y_290_, v___y_291_, v___y_292_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_294_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_294_);
lean_dec_ref(v___x_294_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg___lam__0___boxed(lean_object* v_k_295_, lean_object* v_b_296_, lean_object* v_c_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_){
_start:
{
lean_object* v_res_303_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg___lam__0(v_k_295_, v_b_296_, v_c_297_, v___y_298_, v___y_299_, v___y_300_, v___y_301_);
v_res_303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_303_, 0, _res.v0);
}
lean_dec(v___y_301_);
lean_dec_ref(v___y_300_);
lean_dec(v___y_299_);
lean_dec_ref(v___y_298_);
return v_res_303_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg(lean_object* v_type_304_, lean_object* v_k_305_, uint8_t v_cleanupAnnotations_306_, lean_object* v___y_307_, lean_object* v___y_308_, lean_object* v___y_309_, lean_object* v___y_310_){
_start:
{
lean_object* v___f_312_; uint8_t v___x_313_; lean_object* v___x_314_; lean_object* v___y_315_; uint8_t v___y_316_; 
v___f_312_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_312_, 0, v_k_305_);
v___x_313_ = 0;
v___x_314_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_313_, v___x_314_, v_type_304_, v___f_312_, v_cleanupAnnotations_306_, v___x_313_, v___y_307_, v___y_308_, v___y_309_, v___y_310_);
v___y_315_ = _res.v0;
v___y_316_ = _res.v1;
}
if (v___y_316_ == 0)
{
uint8_t v_tag_317_; 
v_tag_317_ = 0;
struct lean_results_1 _res = {v___y_315_, v_tag_317_};
return _res;
}
else
{
uint8_t v_tag_318_; 
v_tag_318_ = 1;
struct lean_results_1 _res = {v___y_315_, v_tag_318_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg___boxed(lean_object* v_type_319_, lean_object* v_k_320_, lean_object* v_cleanupAnnotations_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_, lean_object* v___y_326_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_327_; lean_object* v_res_328_; 
v_cleanupAnnotations_boxed_327_ = lean_unbox(v_cleanupAnnotations_321_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg(v_type_319_, v_k_320_, v_cleanupAnnotations_boxed_327_, v___y_322_, v___y_323_, v___y_324_, v___y_325_);
v_res_328_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_328_, 0, _res.v0);
}
lean_dec(v___y_325_);
lean_dec_ref(v___y_324_);
lean_dec(v___y_323_);
lean_dec_ref(v___y_322_);
return v_res_328_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__1_spec__2(lean_object* v_a_329_, lean_object* v_as_330_, size_t v_i_331_, size_t v_stop_332_){
_start:
{
uint8_t v___x_333_; 
v___x_333_ = lean_usize_dec_eq(v_i_331_, v_stop_332_);
if (v___x_333_ == 0)
{
lean_object* v___x_334_; uint8_t v___x_335_; 
v___x_334_ = lean_array_uget_borrowed(v_as_330_, v_i_331_);
v___x_335_ = lean_expr_eqv(v_a_329_, v___x_334_);
if (v___x_335_ == 0)
{
size_t v___x_336_; size_t v___x_337_; 
v___x_336_ = ((size_t)1ULL);
v___x_337_ = lean_usize_add(v_i_331_, v___x_336_);
v_i_331_ = v___x_337_;
goto _start;
}
else
{
return v___x_335_;
}
}
else
{
uint8_t v___x_339_; 
v___x_339_ = 0;
return v___x_339_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__1_spec__2___boxed(lean_object* v_a_340_, lean_object* v_as_341_, lean_object* v_i_342_, lean_object* v_stop_343_){
_start:
{
size_t v_i_boxed_344_; size_t v_stop_boxed_345_; uint8_t v_res_346_; lean_object* v_r_347_; 
v_i_boxed_344_ = lean_unbox_usize(v_i_342_);
lean_dec(v_i_342_);
v_stop_boxed_345_ = lean_unbox_usize(v_stop_343_);
lean_dec(v_stop_343_);
v_res_346_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__1_spec__2(v_a_340_, v_as_341_, v_i_boxed_344_, v_stop_boxed_345_);
lean_dec_ref(v_as_341_);
lean_dec_ref(v_a_340_);
v_r_347_ = lean_box(v_res_346_);
return v_r_347_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__1(lean_object* v_as_348_, lean_object* v_a_349_){
_start:
{
lean_object* v___x_350_; lean_object* v___x_351_; uint8_t v___x_352_; 
v___x_350_ = lean_unsigned_to_nat(0u);
v___x_351_ = lean_array_get_size(v_as_348_);
v___x_352_ = lean_nat_dec_lt(v___x_350_, v___x_351_);
if (v___x_352_ == 0)
{
return v___x_352_;
}
else
{
size_t v___x_353_; size_t v___x_354_; uint8_t v___x_355_; 
v___x_353_ = ((size_t)0ULL);
v___x_354_ = lean_usize_of_nat(v___x_351_);
v___x_355_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__1_spec__2(v_a_349_, v_as_348_, v___x_353_, v___x_354_);
return v___x_355_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__1___boxed(lean_object* v_as_356_, lean_object* v_a_357_){
_start:
{
uint8_t v_res_358_; lean_object* v_r_359_; 
v_res_358_ = l_Array_contains___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__1(v_as_356_, v_a_357_);
lean_dec_ref(v_a_357_);
lean_dec_ref(v_as_356_);
v_r_359_ = lean_box(v_res_358_);
return v_r_359_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__0(lean_object* v_minorVars_360_, lean_object* v_fields_361_, lean_object* v_ourMotive_362_, lean_object* v_star_363_, lean_object* v_i_364_, lean_object* v___x_365_, lean_object* v_recApp_366_, lean_object* v_declName_367_, lean_object* v_recInfo_368_, lean_object* v_body_369_, lean_object* v_params_370_, lean_object* v_motives_371_, lean_object* v_minors_372_, lean_object* v_indicesMajor_373_, lean_object* v_unit_374_, lean_object* v_altVars_375_, lean_object* v_a_376_, lean_object* v_motives_377_, lean_object* v_ourMotive_378_, lean_object* v_unit_379_, lean_object* v_body_380_, lean_object* v_var_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_, lean_object* v___y_385_){
_start:
{
lean_object* v___x_387_; lean_object* v___x_388_; 
lean_inc_ref(v_var_381_);
v___x_387_ = lean_array_push(v_minorVars_360_, v_var_381_);
v___x_388_ = lean_array_push(v_fields_361_, v_var_381_);
return l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1(v_ourMotive_362_, v_star_363_, v_i_364_, v___x_365_, v_recApp_366_, v_declName_367_, v_recInfo_368_, v_body_369_, v_params_370_, v_motives_371_, v_minors_372_, v_indicesMajor_373_, v_unit_374_, v_altVars_375_, v_a_376_, v_motives_377_, v_ourMotive_378_, v_unit_379_, v_body_380_, v___x_387_, v___x_388_, v___y_382_, v___y_383_, v___y_384_, v___y_385_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__0___boxed(lean_object** _args){
lean_object* v_minorVars_391_ = _args[0];
lean_object* v_fields_392_ = _args[1];
lean_object* v_ourMotive_393_ = _args[2];
lean_object* v_star_394_ = _args[3];
lean_object* v_i_395_ = _args[4];
lean_object* v___x_396_ = _args[5];
lean_object* v_recApp_397_ = _args[6];
lean_object* v_declName_398_ = _args[7];
lean_object* v_recInfo_399_ = _args[8];
lean_object* v_body_400_ = _args[9];
lean_object* v_params_401_ = _args[10];
lean_object* v_motives_402_ = _args[11];
lean_object* v_minors_403_ = _args[12];
lean_object* v_indicesMajor_404_ = _args[13];
lean_object* v_unit_405_ = _args[14];
lean_object* v_altVars_406_ = _args[15];
lean_object* v_a_407_ = _args[16];
lean_object* v_motives_408_ = _args[17];
lean_object* v_ourMotive_409_ = _args[18];
lean_object* v_unit_410_ = _args[19];
lean_object* v_body_411_ = _args[20];
lean_object* v_var_412_ = _args[21];
lean_object* v___y_413_ = _args[22];
lean_object* v___y_414_ = _args[23];
lean_object* v___y_415_ = _args[24];
lean_object* v___y_416_ = _args[25];
lean_object* v___y_417_ = _args[26];
_start:
{
lean_object* v_res_418_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__0(v_minorVars_391_, v_fields_392_, v_ourMotive_393_, v_star_394_, v_i_395_, v___x_396_, v_recApp_397_, v_declName_398_, v_recInfo_399_, v_body_400_, v_params_401_, v_motives_402_, v_minors_403_, v_indicesMajor_404_, v_unit_405_, v_altVars_406_, v_a_407_, v_motives_408_, v_ourMotive_409_, v_unit_410_, v_body_411_, v_var_412_, v___y_413_, v___y_414_, v___y_415_, v___y_416_);
v_res_418_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_418_, 0, _res.v0);
}
lean_dec(v___y_416_);
lean_dec_ref(v___y_415_);
lean_dec(v___y_414_);
lean_dec_ref(v___y_413_);
return v_res_418_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__1___boxed(lean_object** _args){
lean_object* v_minorVars_419_ = _args[0];
lean_object* v_ourMotive_420_ = _args[1];
lean_object* v_star_421_ = _args[2];
lean_object* v_i_422_ = _args[3];
lean_object* v___x_423_ = _args[4];
lean_object* v_recApp_424_ = _args[5];
lean_object* v_declName_425_ = _args[6];
lean_object* v_recInfo_426_ = _args[7];
lean_object* v_body_427_ = _args[8];
lean_object* v_params_428_ = _args[9];
lean_object* v_motives_429_ = _args[10];
lean_object* v_minors_430_ = _args[11];
lean_object* v_indicesMajor_431_ = _args[12];
lean_object* v_unit_432_ = _args[13];
lean_object* v_altVars_433_ = _args[14];
lean_object* v_a_434_ = _args[15];
lean_object* v_motives_435_ = _args[16];
lean_object* v_ourMotive_436_ = _args[17];
lean_object* v_unit_437_ = _args[18];
lean_object* v_body_438_ = _args[19];
lean_object* v_fields_439_ = _args[20];
lean_object* v_var_440_ = _args[21];
lean_object* v___y_441_ = _args[22];
lean_object* v___y_442_ = _args[23];
lean_object* v___y_443_ = _args[24];
lean_object* v___y_444_ = _args[25];
lean_object* v___y_445_ = _args[26];
_start:
{
lean_object* v_res_446_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__1(v_minorVars_419_, v_ourMotive_420_, v_star_421_, v_i_422_, v___x_423_, v_recApp_424_, v_declName_425_, v_recInfo_426_, v_body_427_, v_params_428_, v_motives_429_, v_minors_430_, v_indicesMajor_431_, v_unit_432_, v_altVars_433_, v_a_434_, v_motives_435_, v_ourMotive_436_, v_unit_437_, v_body_438_, v_fields_439_, v_var_440_, v___y_441_, v___y_442_, v___y_443_, v___y_444_);
v_res_446_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_446_, 0, _res.v0);
}
lean_dec(v___y_444_);
lean_dec_ref(v___y_443_);
lean_dec(v___y_442_);
lean_dec_ref(v___y_441_);
return v_res_446_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors(lean_object* v_declName_449_, lean_object* v_recInfo_450_, lean_object* v_body_451_, lean_object* v_params_452_, lean_object* v_motives_453_, lean_object* v_minors_454_, lean_object* v_indicesMajor_455_, lean_object* v_ourMotive_456_, lean_object* v_unit_457_, lean_object* v_star_458_, lean_object* v_i_459_, lean_object* v_altVars_460_, lean_object* v_recApp_461_, lean_object* v_a_462_, lean_object* v_a_463_, lean_object* v_a_464_, lean_object* v_a_465_){
_start:
{
lean_object* v_start_467_; lean_object* v_stop_468_; lean_object* v___x_469_; uint8_t v___x_470_; 
v_start_467_ = lean_ctor_get(v_minors_454_, 1);
v_stop_468_ = lean_ctor_get(v_minors_454_, 2);
v___x_469_ = lean_nat_sub(v_stop_468_, v_start_467_);
v___x_470_ = lean_nat_dec_lt(v_i_459_, v___x_469_);
if (v___x_470_ == 0)
{
lean_object* v___x_471_; lean_object* v_value_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v_casesOnParams_479_; uint8_t v___x_480_; uint8_t v___x_481_; lean_object* v___y_482_; uint8_t v___y_483_; 
lean_dec(v___x_469_);
lean_dec(v_i_459_);
lean_dec_ref(v_star_458_);
lean_dec_ref(v_unit_457_);
lean_dec_ref(v_minors_454_);
lean_dec_ref(v_motives_453_);
v___x_471_ = l_Subarray_copy___redArg(v_indicesMajor_455_);
v_value_472_ = l_Lean_mkAppN(v_recApp_461_, v___x_471_);
v___x_473_ = l_Subarray_copy___redArg(v_params_452_);
v___x_474_ = lean_unsigned_to_nat(1u);
v___x_475_ = lean_mk_empty_array_with_capacity(v___x_474_);
v___x_476_ = lean_array_push(v___x_475_, v_ourMotive_456_);
v___x_477_ = l_Array_append___redArg(v___x_473_, v___x_476_);
lean_dec_ref(v___x_476_);
v___x_478_ = l_Array_append___redArg(v___x_477_, v___x_471_);
lean_dec_ref(v___x_471_);
v_casesOnParams_479_ = l_Array_append___redArg(v___x_478_, v_altVars_460_);
lean_dec_ref(v_altVars_460_);
v___x_480_ = 1;
v___x_481_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_casesOnParams_479_, v_body_451_, v___x_470_, v___x_480_, v___x_480_, v___x_481_, v_a_462_, v_a_463_, v_a_464_, v_a_465_);
v___y_482_ = _res.v0;
v___y_483_ = _res.v1;
}
if (v___y_483_ == 0)
{
lean_object* v___y_484_; uint8_t v___y_485_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_casesOnParams_479_, v_value_472_, v___x_470_, v___x_480_, v___x_470_, v___x_480_, v___x_481_, v_a_462_, v_a_463_, v_a_464_, v_a_465_);
v___y_484_ = _res.v0;
v___y_485_ = _res.v1;
}
lean_dec_ref(v_casesOnParams_479_);
if (v___y_485_ == 0)
{
lean_object* v_toConstantVal_486_; uint8_t v_isUnsafe_487_; lean_object* v_levelParams_488_; lean_object* v___x_490_; uint8_t v_isShared_491_; uint8_t v_isSharedCheck_505_; 
v_toConstantVal_486_ = lean_ctor_get(v_recInfo_450_, 0);
lean_inc_ref(v_toConstantVal_486_);
v_isUnsafe_487_ = lean_ctor_get_uint8(v_recInfo_450_, sizeof(void*)*7 + 1);
lean_dec_ref(v_recInfo_450_);
v_levelParams_488_ = lean_ctor_get(v_toConstantVal_486_, 1);
v_isSharedCheck_505_ = !lean_is_exclusive(v_toConstantVal_486_);
if (v_isSharedCheck_505_ == 0)
{
lean_object* v_unused_506_; lean_object* v_unused_507_; 
v_unused_506_ = lean_ctor_get(v_toConstantVal_486_, 2);
lean_dec(v_unused_506_);
v_unused_507_ = lean_ctor_get(v_toConstantVal_486_, 0);
lean_dec(v_unused_507_);
v___x_490_ = v_toConstantVal_486_;
v_isShared_491_ = v_isSharedCheck_505_;
goto v_resetjp_489_;
}
else
{
lean_inc(v_levelParams_488_);
lean_dec(v_toConstantVal_486_);
v___x_490_ = lean_box(0);
v_isShared_491_ = v_isSharedCheck_505_;
goto v_resetjp_489_;
}
v_resetjp_489_:
{
lean_object* v___x_492_; lean_object* v___x_494_; 
v___x_492_ = l_Lean_mkCasesOnName(v_declName_449_);
lean_inc(v___x_492_);
if (v_isShared_491_ == 0)
{
lean_ctor_set(v___x_490_, 2, v___y_482_);
lean_ctor_set(v___x_490_, 0, v___x_492_);
v___x_494_ = v___x_490_;
goto v_reusejp_493_;
}
else
{
lean_object* v_reuseFailAlloc_504_; 
v_reuseFailAlloc_504_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_504_, 0, v___x_492_);
lean_ctor_set(v_reuseFailAlloc_504_, 1, v_levelParams_488_);
lean_ctor_set(v_reuseFailAlloc_504_, 2, v___y_482_);
v___x_494_ = v_reuseFailAlloc_504_;
goto v_reusejp_493_;
}
v_reusejp_493_:
{
lean_object* v___x_495_; uint8_t v___y_497_; 
v___x_495_ = lean_box(1);
if (v_isUnsafe_487_ == 0)
{
uint8_t v___x_502_; 
v___x_502_ = 1;
v___y_497_ = v___x_502_;
goto v___jp_496_;
}
else
{
uint8_t v___x_503_; 
v___x_503_ = 0;
v___y_497_ = v___x_503_;
goto v___jp_496_;
}
v___jp_496_:
{
lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; uint8_t v_tag_501_; 
v___x_498_ = lean_box(0);
v___x_499_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_499_, 0, v___x_492_);
lean_ctor_set(v___x_499_, 1, v___x_498_);
v___x_500_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_500_, 0, v___x_494_);
lean_ctor_set(v___x_500_, 1, v___y_484_);
lean_ctor_set(v___x_500_, 2, v___x_495_);
lean_ctor_set(v___x_500_, 3, v___x_499_);
lean_ctor_set_uint8(v___x_500_, sizeof(void*)*4, v___y_497_);
v_tag_501_ = 0;
struct lean_results_1 _res = {v___x_500_, v_tag_501_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_508_; 
lean_dec(v___y_482_);
lean_dec_ref(v_recInfo_450_);
lean_dec(v_declName_449_);
v_tag_508_ = 1;
struct lean_results_1 _res = {v___y_484_, v_tag_508_};
return _res;
}
}
else
{
uint8_t v_tag_509_; 
lean_dec_ref(v_casesOnParams_479_);
lean_dec_ref(v_value_472_);
lean_dec_ref(v_recInfo_450_);
lean_dec(v_declName_449_);
v_tag_509_ = 1;
struct lean_results_1 _res = {v___y_482_, v_tag_509_};
return _res;
}
}
else
{
lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___y_512_; uint8_t v___y_513_; 
v___x_510_ = l_Subarray_get___redArg(v_minors_454_, v_i_459_);
v___x_511_ = l_Lean_Expr_fvarId_x21(v___x_510_);
lean_dec(v___x_510_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v___x_511_, v_a_462_, v_a_464_, v_a_465_);
v___y_512_ = _res.v0;
v___y_513_ = _res.v1;
}
if (v___y_513_ == 0)
{
lean_object* v___x_514_; lean_object* v___x_515_; 
v___x_514_ = l_Lean_LocalDecl_type(v___y_512_);
v___x_515_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors___closed__0));
lean_inc_ref(v_unit_457_);
lean_inc_ref(v_motives_453_);
lean_inc_ref(v_ourMotive_456_);
return l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1(v_ourMotive_456_, v_star_458_, v_i_459_, v___x_469_, v_recApp_461_, v_declName_449_, v_recInfo_450_, v_body_451_, v_params_452_, v_motives_453_, v_minors_454_, v_indicesMajor_455_, v_unit_457_, v_altVars_460_, v___y_512_, v_motives_453_, v_ourMotive_456_, v_unit_457_, v___x_514_, v___x_515_, v___x_515_, v_a_462_, v_a_463_, v_a_464_, v_a_465_);
}
else
{
uint8_t v_tag_518_; 
lean_dec(v___x_469_);
lean_dec_ref(v_recApp_461_);
lean_dec_ref(v_altVars_460_);
lean_dec(v_i_459_);
lean_dec_ref(v_star_458_);
lean_dec_ref(v_unit_457_);
lean_dec_ref(v_ourMotive_456_);
lean_dec_ref(v_indicesMajor_455_);
lean_dec_ref(v_minors_454_);
lean_dec_ref(v_motives_453_);
lean_dec_ref(v_params_452_);
lean_dec_ref(v_body_451_);
lean_dec_ref(v_recInfo_450_);
lean_dec(v_declName_449_);
v_tag_518_ = 1;
struct lean_results_1 _res = {v___y_512_, v_tag_518_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__4(lean_object* v_fields_519_, lean_object* v_minorVars_520_, uint8_t v___x_521_, uint8_t v___x_522_, uint8_t v___x_523_, lean_object* v_i_524_, lean_object* v_altVars_525_, lean_object* v_recApp_526_, lean_object* v_declName_527_, lean_object* v_recInfo_528_, lean_object* v_body_529_, lean_object* v_params_530_, lean_object* v_motives_531_, lean_object* v_minors_532_, lean_object* v_indicesMajor_533_, lean_object* v_ourMotive_534_, lean_object* v_unit_535_, lean_object* v_star_536_, lean_object* v_var_537_, lean_object* v___y_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_){
_start:
{
lean_object* v___x_543_; lean_object* v___y_544_; uint8_t v___y_545_; 
lean_inc_ref(v_var_537_);
v___x_543_ = l_Lean_mkAppN(v_var_537_, v_fields_519_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_minorVars_520_, v___x_543_, v___x_521_, v___x_522_, v___x_521_, v___x_522_, v___x_523_, v___y_538_, v___y_539_, v___y_540_, v___y_541_);
v___y_544_ = _res.v0;
v___y_545_ = _res.v1;
}
if (v___y_545_ == 0)
{
lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; 
v___x_546_ = lean_unsigned_to_nat(1u);
v___x_547_ = lean_nat_add(v_i_524_, v___x_546_);
v___x_548_ = lean_array_push(v_altVars_525_, v_var_537_);
v___x_549_ = l_Lean_Expr_app___override(v_recApp_526_, v___y_544_);
return l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors(v_declName_527_, v_recInfo_528_, v_body_529_, v_params_530_, v_motives_531_, v_minors_532_, v_indicesMajor_533_, v_ourMotive_534_, v_unit_535_, v_star_536_, v___x_547_, v___x_548_, v___x_549_, v___y_538_, v___y_539_, v___y_540_, v___y_541_);
}
else
{
uint8_t v_tag_552_; 
lean_dec_ref(v_var_537_);
lean_dec_ref(v_star_536_);
lean_dec_ref(v_unit_535_);
lean_dec_ref(v_ourMotive_534_);
lean_dec_ref(v_indicesMajor_533_);
lean_dec_ref(v_minors_532_);
lean_dec_ref(v_motives_531_);
lean_dec_ref(v_params_530_);
lean_dec_ref(v_body_529_);
lean_dec_ref(v_recInfo_528_);
lean_dec(v_declName_527_);
lean_dec_ref(v_recApp_526_);
lean_dec_ref(v_altVars_525_);
v_tag_552_ = 1;
struct lean_results_1 _res = {v___y_544_, v_tag_552_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__4___boxed(lean_object** _args){
lean_object* v_fields_553_ = _args[0];
lean_object* v_minorVars_554_ = _args[1];
lean_object* v___x_555_ = _args[2];
lean_object* v___x_556_ = _args[3];
lean_object* v___x_557_ = _args[4];
lean_object* v_i_558_ = _args[5];
lean_object* v_altVars_559_ = _args[6];
lean_object* v_recApp_560_ = _args[7];
lean_object* v_declName_561_ = _args[8];
lean_object* v_recInfo_562_ = _args[9];
lean_object* v_body_563_ = _args[10];
lean_object* v_params_564_ = _args[11];
lean_object* v_motives_565_ = _args[12];
lean_object* v_minors_566_ = _args[13];
lean_object* v_indicesMajor_567_ = _args[14];
lean_object* v_ourMotive_568_ = _args[15];
lean_object* v_unit_569_ = _args[16];
lean_object* v_star_570_ = _args[17];
lean_object* v_var_571_ = _args[18];
lean_object* v___y_572_ = _args[19];
lean_object* v___y_573_ = _args[20];
lean_object* v___y_574_ = _args[21];
lean_object* v___y_575_ = _args[22];
lean_object* v___y_576_ = _args[23];
_start:
{
uint8_t v___x_1837__boxed_577_; uint8_t v___x_1838__boxed_578_; uint8_t v___x_1839__boxed_579_; lean_object* v_res_580_; 
v___x_1837__boxed_577_ = lean_unbox(v___x_555_);
v___x_1838__boxed_578_ = lean_unbox(v___x_556_);
v___x_1839__boxed_579_ = lean_unbox(v___x_557_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__4(v_fields_553_, v_minorVars_554_, v___x_1837__boxed_577_, v___x_1838__boxed_578_, v___x_1839__boxed_579_, v_i_558_, v_altVars_559_, v_recApp_560_, v_declName_561_, v_recInfo_562_, v_body_563_, v_params_564_, v_motives_565_, v_minors_566_, v_indicesMajor_567_, v_ourMotive_568_, v_unit_569_, v_star_570_, v_var_571_, v___y_572_, v___y_573_, v___y_574_, v___y_575_);
v_res_580_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_580_, 0, _res.v0);
}
lean_dec(v___y_575_);
lean_dec_ref(v___y_574_);
lean_dec(v___y_573_);
lean_dec_ref(v___y_572_);
lean_dec(v_i_558_);
lean_dec_ref(v_minorVars_554_);
lean_dec_ref(v_fields_553_);
return v_res_580_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1(lean_object* v_ourMotive_581_, lean_object* v_star_582_, lean_object* v_i_583_, lean_object* v___x_584_, lean_object* v_recApp_585_, lean_object* v_declName_586_, lean_object* v_recInfo_587_, lean_object* v_body_588_, lean_object* v_params_589_, lean_object* v_motives_590_, lean_object* v_minors_591_, lean_object* v_indicesMajor_592_, lean_object* v_unit_593_, lean_object* v_altVars_594_, lean_object* v_a_595_, lean_object* v_motives_596_, lean_object* v_ourMotive_597_, lean_object* v_unit_598_, lean_object* v_type_599_, lean_object* v_minorVars_600_, lean_object* v_fields_601_, lean_object* v_a_602_, lean_object* v_a_603_, lean_object* v_a_604_, lean_object* v_a_605_){
_start:
{
if (lean_ptr_tag(v_type_599_) == 7)
{
lean_object* v_binderName_607_; lean_object* v_binderType_608_; lean_object* v_body_609_; uint8_t v_binderInfo_610_; lean_object* v_t_611_; lean_object* v___x_612_; lean_object* v_head_613_; uint8_t v___x_614_; 
v_binderName_607_ = lean_ctor_get(v_type_599_, 0);
lean_inc(v_binderName_607_);
v_binderType_608_ = lean_ctor_get(v_type_599_, 1);
lean_inc_ref(v_binderType_608_);
v_body_609_ = lean_ctor_get(v_type_599_, 2);
lean_inc_ref(v_body_609_);
v_binderInfo_610_ = lean_ctor_get_uint8(v_type_599_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_type_599_, 3);
v_t_611_ = lean_expr_instantiate_rev(v_binderType_608_, v_minorVars_600_);
lean_dec_ref(v_binderType_608_);
v___x_612_ = l_Lean_Expr_getForallBody(v_t_611_);
v_head_613_ = l_Lean_Expr_getAppFn(v___x_612_);
lean_dec_ref(v___x_612_);
v___x_614_ = l_Array_contains___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__1(v_motives_596_, v_head_613_);
if (v___x_614_ == 0)
{
lean_object* v___f_615_; uint8_t v___x_616_; 
lean_dec_ref(v_head_613_);
v___f_615_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__0___boxed), 27, 21);
lean_closure_set(v___f_615_, 0, v_minorVars_600_);
lean_closure_set(v___f_615_, 1, v_fields_601_);
lean_closure_set(v___f_615_, 2, v_ourMotive_581_);
lean_closure_set(v___f_615_, 3, v_star_582_);
lean_closure_set(v___f_615_, 4, v_i_583_);
lean_closure_set(v___f_615_, 5, v___x_584_);
lean_closure_set(v___f_615_, 6, v_recApp_585_);
lean_closure_set(v___f_615_, 7, v_declName_586_);
lean_closure_set(v___f_615_, 8, v_recInfo_587_);
lean_closure_set(v___f_615_, 9, v_body_588_);
lean_closure_set(v___f_615_, 10, v_params_589_);
lean_closure_set(v___f_615_, 11, v_motives_590_);
lean_closure_set(v___f_615_, 12, v_minors_591_);
lean_closure_set(v___f_615_, 13, v_indicesMajor_592_);
lean_closure_set(v___f_615_, 14, v_unit_593_);
lean_closure_set(v___f_615_, 15, v_altVars_594_);
lean_closure_set(v___f_615_, 16, v_a_595_);
lean_closure_set(v___f_615_, 17, v_motives_596_);
lean_closure_set(v___f_615_, 18, v_ourMotive_597_);
lean_closure_set(v___f_615_, 19, v_unit_598_);
lean_closure_set(v___f_615_, 20, v_body_609_);
v___x_616_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg(v_binderName_607_, v_binderInfo_610_, v_t_611_, v___f_615_, v___x_616_, v_a_602_, v_a_603_, v_a_604_, v_a_605_);
}
else
{
uint8_t v___x_619_; 
v___x_619_ = lean_expr_eqv(v_ourMotive_597_, v_head_613_);
lean_dec_ref(v_head_613_);
if (v___x_619_ == 0)
{
lean_object* v___f_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___f_623_; lean_object* v___y_624_; uint8_t v___y_625_; 
lean_inc_ref(v_unit_598_);
v___f_620_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__1___boxed), 27, 21);
lean_closure_set(v___f_620_, 0, v_minorVars_600_);
lean_closure_set(v___f_620_, 1, v_ourMotive_581_);
lean_closure_set(v___f_620_, 2, v_star_582_);
lean_closure_set(v___f_620_, 3, v_i_583_);
lean_closure_set(v___f_620_, 4, v___x_584_);
lean_closure_set(v___f_620_, 5, v_recApp_585_);
lean_closure_set(v___f_620_, 6, v_declName_586_);
lean_closure_set(v___f_620_, 7, v_recInfo_587_);
lean_closure_set(v___f_620_, 8, v_body_588_);
lean_closure_set(v___f_620_, 9, v_params_589_);
lean_closure_set(v___f_620_, 10, v_motives_590_);
lean_closure_set(v___f_620_, 11, v_minors_591_);
lean_closure_set(v___f_620_, 12, v_indicesMajor_592_);
lean_closure_set(v___f_620_, 13, v_unit_593_);
lean_closure_set(v___f_620_, 14, v_altVars_594_);
lean_closure_set(v___f_620_, 15, v_a_595_);
lean_closure_set(v___f_620_, 16, v_motives_596_);
lean_closure_set(v___f_620_, 17, v_ourMotive_597_);
lean_closure_set(v___f_620_, 18, v_unit_598_);
lean_closure_set(v___f_620_, 19, v_body_609_);
lean_closure_set(v___f_620_, 20, v_fields_601_);
v___x_621_ = lean_box(v___x_619_);
v___x_622_ = lean_box(v___x_614_);
v___f_623_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__2___boxed), 10, 3);
lean_closure_set(v___f_623_, 0, v_unit_598_);
lean_closure_set(v___f_623_, 1, v___x_621_);
lean_closure_set(v___f_623_, 2, v___x_622_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg(v_t_611_, v___f_623_, v___x_619_, v_a_602_, v_a_603_, v_a_604_, v_a_605_);
v___y_624_ = _res.v0;
v___y_625_ = _res.v1;
}
if (v___y_625_ == 0)
{
uint8_t v___x_626_; 
v___x_626_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg(v_binderName_607_, v_binderInfo_610_, v___y_624_, v___f_620_, v___x_626_, v_a_602_, v_a_603_, v_a_604_, v_a_605_);
}
else
{
uint8_t v_tag_629_; 
lean_dec_ref(v___f_620_);
lean_dec(v_binderName_607_);
v_tag_629_ = 1;
struct lean_results_1 _res = {v___y_624_, v_tag_629_};
return _res;
}
}
else
{
lean_object* v___f_630_; uint8_t v___x_631_; 
v___f_630_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__1___boxed), 27, 21);
lean_closure_set(v___f_630_, 0, v_minorVars_600_);
lean_closure_set(v___f_630_, 1, v_ourMotive_581_);
lean_closure_set(v___f_630_, 2, v_star_582_);
lean_closure_set(v___f_630_, 3, v_i_583_);
lean_closure_set(v___f_630_, 4, v___x_584_);
lean_closure_set(v___f_630_, 5, v_recApp_585_);
lean_closure_set(v___f_630_, 6, v_declName_586_);
lean_closure_set(v___f_630_, 7, v_recInfo_587_);
lean_closure_set(v___f_630_, 8, v_body_588_);
lean_closure_set(v___f_630_, 9, v_params_589_);
lean_closure_set(v___f_630_, 10, v_motives_590_);
lean_closure_set(v___f_630_, 11, v_minors_591_);
lean_closure_set(v___f_630_, 12, v_indicesMajor_592_);
lean_closure_set(v___f_630_, 13, v_unit_593_);
lean_closure_set(v___f_630_, 14, v_altVars_594_);
lean_closure_set(v___f_630_, 15, v_a_595_);
lean_closure_set(v___f_630_, 16, v_motives_596_);
lean_closure_set(v___f_630_, 17, v_ourMotive_597_);
lean_closure_set(v___f_630_, 18, v_unit_598_);
lean_closure_set(v___f_630_, 19, v_body_609_);
lean_closure_set(v___f_630_, 20, v_fields_601_);
v___x_631_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg(v_binderName_607_, v_binderInfo_610_, v_t_611_, v___f_630_, v___x_631_, v_a_602_, v_a_603_, v_a_604_, v_a_605_);
}
}
}
else
{
uint8_t v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; uint8_t v___x_637_; 
lean_dec_ref(v_unit_598_);
lean_dec_ref(v_ourMotive_597_);
lean_dec_ref(v_motives_596_);
v___x_634_ = lean_nat_dec_lt(v_i_583_, v___x_584_);
lean_dec(v___x_584_);
v___x_635_ = lean_expr_instantiate_rev(v_type_599_, v_minorVars_600_);
lean_dec_ref(v_type_599_);
v___x_636_ = l_Lean_Expr_getAppFn(v___x_635_);
v___x_637_ = lean_expr_eqv(v___x_636_, v_ourMotive_581_);
lean_dec_ref(v___x_636_);
if (v___x_637_ == 0)
{
uint8_t v___x_638_; lean_object* v___y_639_; uint8_t v___y_640_; 
lean_dec_ref(v___x_635_);
lean_dec_ref(v_fields_601_);
lean_dec_ref(v_a_595_);
v___x_638_ = 1;
lean_inc_ref(v_star_582_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_minorVars_600_, v_star_582_, v___x_637_, v___x_634_, v___x_637_, v___x_634_, v___x_638_, v_a_602_, v_a_603_, v_a_604_, v_a_605_);
v___y_639_ = _res.v0;
v___y_640_ = _res.v1;
}
lean_dec_ref(v_minorVars_600_);
if (v___y_640_ == 0)
{
lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; 
v___x_641_ = lean_unsigned_to_nat(1u);
v___x_642_ = lean_nat_add(v_i_583_, v___x_641_);
lean_dec(v_i_583_);
v___x_643_ = l_Lean_Expr_app___override(v_recApp_585_, v___y_639_);
return l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors(v_declName_586_, v_recInfo_587_, v_body_588_, v_params_589_, v_motives_590_, v_minors_591_, v_indicesMajor_592_, v_ourMotive_581_, v_unit_593_, v_star_582_, v___x_642_, v_altVars_594_, v___x_643_, v_a_602_, v_a_603_, v_a_604_, v_a_605_);
}
else
{
uint8_t v_tag_646_; 
lean_dec_ref(v_altVars_594_);
lean_dec_ref(v_unit_593_);
lean_dec_ref(v_indicesMajor_592_);
lean_dec_ref(v_minors_591_);
lean_dec_ref(v_motives_590_);
lean_dec_ref(v_params_589_);
lean_dec_ref(v_body_588_);
lean_dec_ref(v_recInfo_587_);
lean_dec(v_declName_586_);
lean_dec_ref(v_recApp_585_);
lean_dec(v_i_583_);
lean_dec_ref(v_star_582_);
lean_dec_ref(v_ourMotive_581_);
v_tag_646_ = 1;
struct lean_results_1 _res = {v___y_639_, v_tag_646_};
return _res;
}
}
else
{
uint8_t v___x_647_; uint8_t v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___f_652_; lean_object* v___y_653_; uint8_t v___y_654_; 
v___x_647_ = 0;
v___x_648_ = 1;
v___x_649_ = lean_box(v___x_647_);
v___x_650_ = lean_box(v___x_634_);
v___x_651_ = lean_box(v___x_648_);
lean_inc_ref(v_fields_601_);
v___f_652_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__4___boxed), 24, 18);
lean_closure_set(v___f_652_, 0, v_fields_601_);
lean_closure_set(v___f_652_, 1, v_minorVars_600_);
lean_closure_set(v___f_652_, 2, v___x_649_);
lean_closure_set(v___f_652_, 3, v___x_650_);
lean_closure_set(v___f_652_, 4, v___x_651_);
lean_closure_set(v___f_652_, 5, v_i_583_);
lean_closure_set(v___f_652_, 6, v_altVars_594_);
lean_closure_set(v___f_652_, 7, v_recApp_585_);
lean_closure_set(v___f_652_, 8, v_declName_586_);
lean_closure_set(v___f_652_, 9, v_recInfo_587_);
lean_closure_set(v___f_652_, 10, v_body_588_);
lean_closure_set(v___f_652_, 11, v_params_589_);
lean_closure_set(v___f_652_, 12, v_motives_590_);
lean_closure_set(v___f_652_, 13, v_minors_591_);
lean_closure_set(v___f_652_, 14, v_indicesMajor_592_);
lean_closure_set(v___f_652_, 15, v_ourMotive_581_);
lean_closure_set(v___f_652_, 16, v_unit_593_);
lean_closure_set(v___f_652_, 17, v_star_582_);
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_fields_601_, v___x_635_, v___x_647_, v___x_634_, v___x_634_, v___x_648_, v_a_602_, v_a_603_, v_a_604_, v_a_605_);
v___y_653_ = _res.v0;
v___y_654_ = _res.v1;
}
lean_dec_ref(v_fields_601_);
if (v___y_654_ == 0)
{
lean_object* v___x_655_; uint8_t v___x_656_; uint8_t v___x_657_; 
v___x_655_ = l_Lean_LocalDecl_userName(v_a_595_);
v___x_656_ = l_Lean_LocalDecl_binderInfo(v_a_595_);
lean_dec_ref(v_a_595_);
v___x_657_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg(v___x_655_, v___x_656_, v___y_653_, v___f_652_, v___x_657_, v_a_602_, v_a_603_, v_a_604_, v_a_605_);
}
else
{
uint8_t v_tag_660_; 
lean_dec_ref(v___f_652_);
lean_dec_ref(v_a_595_);
v_tag_660_ = 1;
struct lean_results_1 _res = {v___y_653_, v_tag_660_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__1(lean_object* v_minorVars_661_, lean_object* v_ourMotive_662_, lean_object* v_star_663_, lean_object* v_i_664_, lean_object* v___x_665_, lean_object* v_recApp_666_, lean_object* v_declName_667_, lean_object* v_recInfo_668_, lean_object* v_body_669_, lean_object* v_params_670_, lean_object* v_motives_671_, lean_object* v_minors_672_, lean_object* v_indicesMajor_673_, lean_object* v_unit_674_, lean_object* v_altVars_675_, lean_object* v_a_676_, lean_object* v_motives_677_, lean_object* v_ourMotive_678_, lean_object* v_unit_679_, lean_object* v_body_680_, lean_object* v_fields_681_, lean_object* v_var_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_){
_start:
{
lean_object* v___x_688_; 
v___x_688_ = lean_array_push(v_minorVars_661_, v_var_682_);
return l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1(v_ourMotive_662_, v_star_663_, v_i_664_, v___x_665_, v_recApp_666_, v_declName_667_, v_recInfo_668_, v_body_669_, v_params_670_, v_motives_671_, v_minors_672_, v_indicesMajor_673_, v_unit_674_, v_altVars_675_, v_a_676_, v_motives_677_, v_ourMotive_678_, v_unit_679_, v_body_680_, v___x_688_, v_fields_681_, v___y_683_, v___y_684_, v___y_685_, v___y_686_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors___boxed(lean_object** _args){
lean_object* v_declName_691_ = _args[0];
lean_object* v_recInfo_692_ = _args[1];
lean_object* v_body_693_ = _args[2];
lean_object* v_params_694_ = _args[3];
lean_object* v_motives_695_ = _args[4];
lean_object* v_minors_696_ = _args[5];
lean_object* v_indicesMajor_697_ = _args[6];
lean_object* v_ourMotive_698_ = _args[7];
lean_object* v_unit_699_ = _args[8];
lean_object* v_star_700_ = _args[9];
lean_object* v_i_701_ = _args[10];
lean_object* v_altVars_702_ = _args[11];
lean_object* v_recApp_703_ = _args[12];
lean_object* v_a_704_ = _args[13];
lean_object* v_a_705_ = _args[14];
lean_object* v_a_706_ = _args[15];
lean_object* v_a_707_ = _args[16];
lean_object* v_a_708_ = _args[17];
_start:
{
lean_object* v_res_709_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors(v_declName_691_, v_recInfo_692_, v_body_693_, v_params_694_, v_motives_695_, v_minors_696_, v_indicesMajor_697_, v_ourMotive_698_, v_unit_699_, v_star_700_, v_i_701_, v_altVars_702_, v_recApp_703_, v_a_704_, v_a_705_, v_a_706_, v_a_707_);
v_res_709_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_709_, 0, _res.v0);
}
lean_dec(v_a_707_);
lean_dec_ref(v_a_706_);
lean_dec(v_a_705_);
lean_dec_ref(v_a_704_);
return v_res_709_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___boxed(lean_object** _args){
lean_object* v_ourMotive_710_ = _args[0];
lean_object* v_star_711_ = _args[1];
lean_object* v_i_712_ = _args[2];
lean_object* v___x_713_ = _args[3];
lean_object* v_recApp_714_ = _args[4];
lean_object* v_declName_715_ = _args[5];
lean_object* v_recInfo_716_ = _args[6];
lean_object* v_body_717_ = _args[7];
lean_object* v_params_718_ = _args[8];
lean_object* v_motives_719_ = _args[9];
lean_object* v_minors_720_ = _args[10];
lean_object* v_indicesMajor_721_ = _args[11];
lean_object* v_unit_722_ = _args[12];
lean_object* v_altVars_723_ = _args[13];
lean_object* v_a_724_ = _args[14];
lean_object* v_motives_725_ = _args[15];
lean_object* v_ourMotive_726_ = _args[16];
lean_object* v_unit_727_ = _args[17];
lean_object* v_type_728_ = _args[18];
lean_object* v_minorVars_729_ = _args[19];
lean_object* v_fields_730_ = _args[20];
lean_object* v_a_731_ = _args[21];
lean_object* v_a_732_ = _args[22];
lean_object* v_a_733_ = _args[23];
lean_object* v_a_734_ = _args[24];
lean_object* v_a_735_ = _args[25];
_start:
{
lean_object* v_res_736_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1(v_ourMotive_710_, v_star_711_, v_i_712_, v___x_713_, v_recApp_714_, v_declName_715_, v_recInfo_716_, v_body_717_, v_params_718_, v_motives_719_, v_minors_720_, v_indicesMajor_721_, v_unit_722_, v_altVars_723_, v_a_724_, v_motives_725_, v_ourMotive_726_, v_unit_727_, v_type_728_, v_minorVars_729_, v_fields_730_, v_a_731_, v_a_732_, v_a_733_, v_a_734_);
v_res_736_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_736_, 0, _res.v0);
}
lean_dec(v_a_734_);
lean_dec_ref(v_a_733_);
lean_dec(v_a_732_);
lean_dec_ref(v_a_731_);
return v_res_736_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2(lean_object* v_00_u03b1_737_, lean_object* v_type_738_, lean_object* v_k_739_, uint8_t v_cleanupAnnotations_740_, lean_object* v___y_741_, lean_object* v___y_742_, lean_object* v___y_743_, lean_object* v___y_744_){
_start:
{
return l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg(v_type_738_, v_k_739_, v_cleanupAnnotations_740_, v___y_741_, v___y_742_, v___y_743_, v___y_744_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___boxed(lean_object* v_00_u03b1_748_, lean_object* v_type_749_, lean_object* v_k_750_, lean_object* v_cleanupAnnotations_751_, lean_object* v___y_752_, lean_object* v___y_753_, lean_object* v___y_754_, lean_object* v___y_755_, lean_object* v___y_756_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_757_; lean_object* v_res_758_; 
v_cleanupAnnotations_boxed_757_ = lean_unbox(v_cleanupAnnotations_751_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2(v_00_u03b1_748_, v_type_749_, v_k_750_, v_cleanupAnnotations_boxed_757_, v___y_752_, v___y_753_, v___y_754_, v___y_755_);
v_res_758_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_758_, 0, _res.v0);
}
lean_dec(v___y_755_);
lean_dec_ref(v___y_754_);
lean_dec(v___y_753_);
lean_dec_ref(v___y_752_);
return v_res_758_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnFromRec___lam__0(lean_object* v_x_759_, lean_object* v_s_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_, lean_object* v___y_764_){
_start:
{
lean_object* v___x_766_; uint8_t v_tag_767_; 
v___x_766_ = l_Lean_Expr_sortLevel_x21(v_s_760_);
v_tag_767_ = 0;
struct lean_results_1 _res = {v___x_766_, v_tag_767_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnFromRec___lam__0___boxed(lean_object* v_x_768_, lean_object* v_s_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_, lean_object* v___y_773_, lean_object* v___y_774_){
_start:
{
lean_object* v_res_775_; 
{
struct lean_results_1 _res = l_Lean_mkCasesOnFromRec___lam__0(v_x_768_, v_s_769_, v___y_770_, v___y_771_, v___y_772_, v___y_773_);
v_res_775_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_775_, 0, _res.v0);
}
lean_dec(v___y_773_);
lean_dec_ref(v___y_772_);
lean_dec(v___y_771_);
lean_dec_ref(v___y_770_);
lean_dec_ref(v_s_769_);
lean_dec_ref(v_x_768_);
return v_res_775_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkCasesOnFromRec_spec__3___lam__0(lean_object* v___x_776_, uint8_t v___x_777_, uint8_t v___x_778_, lean_object* v_ys_779_, lean_object* v_x_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_){
_start:
{
uint8_t v___x_786_; 
v___x_786_ = 1;
return l_Lean_Meta_mkLambdaFVars(v_ys_779_, v___x_776_, v___x_777_, v___x_778_, v___x_777_, v___x_778_, v___x_786_, v___y_781_, v___y_782_, v___y_783_, v___y_784_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkCasesOnFromRec_spec__3___lam__0___boxed(lean_object* v___x_789_, lean_object* v___x_790_, lean_object* v___x_791_, lean_object* v_ys_792_, lean_object* v_x_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_){
_start:
{
uint8_t v___x_3012__boxed_799_; uint8_t v___x_3013__boxed_800_; lean_object* v_res_801_; 
v___x_3012__boxed_799_ = lean_unbox(v___x_790_);
v___x_3013__boxed_800_ = lean_unbox(v___x_791_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkCasesOnFromRec_spec__3___lam__0(v___x_789_, v___x_3012__boxed_799_, v___x_3013__boxed_800_, v_ys_792_, v_x_793_, v___y_794_, v___y_795_, v___y_796_, v___y_797_);
v_res_801_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_801_, 0, _res.v0);
}
lean_dec(v___y_797_);
lean_dec_ref(v___y_796_);
lean_dec(v___y_795_);
lean_dec_ref(v___y_794_);
lean_dec_ref(v_x_793_);
lean_dec_ref(v_ys_792_);
return v_res_801_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkCasesOnFromRec_spec__3(lean_object* v___x_802_, lean_object* v___x_803_, lean_object* v_as_804_, size_t v_sz_805_, size_t v_i_806_, lean_object* v_b_807_, lean_object* v___y_808_, lean_object* v___y_809_, lean_object* v___y_810_, lean_object* v___y_811_){
_start:
{
lean_object* v_a_814_; uint8_t v___x_819_; 
v___x_819_ = lean_usize_dec_lt(v_i_806_, v_sz_805_);
if (v___x_819_ == 0)
{
uint8_t v_tag_820_; 
lean_dec_ref(v___x_803_);
v_tag_820_ = 0;
struct lean_results_1 _res = {v_b_807_, v_tag_820_};
return _res;
}
else
{
lean_object* v_a_821_; uint8_t v___x_822_; 
v_a_821_ = lean_array_uget_borrowed(v_as_804_, v_i_806_);
v___x_822_ = lean_expr_eqv(v_a_821_, v___x_802_);
if (v___x_822_ == 0)
{
lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___f_825_; lean_object* v___x_826_; 
v___x_823_ = lean_box(v___x_822_);
v___x_824_ = lean_box(v___x_819_);
lean_inc_ref(v___x_803_);
v___f_825_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkCasesOnFromRec_spec__3___lam__0___boxed), 10, 3);
lean_closure_set(v___f_825_, 0, v___x_803_);
lean_closure_set(v___f_825_, 1, v___x_823_);
lean_closure_set(v___f_825_, 2, v___x_824_);
lean_inc(v_a_821_);
v___x_826_ = lean_infer_type(v_a_821_, v___y_808_, v___y_809_, v___y_810_, v___y_811_);
if (lean_ptr_tag(v___x_826_) == 0)
{
lean_object* v_a_827_; lean_object* v___y_828_; uint8_t v___y_829_; 
v_a_827_ = lean_ctor_get(v___x_826_, 0);
lean_inc(v_a_827_);
lean_dec_ref_known(v___x_826_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg(v_a_827_, v___f_825_, v___x_822_, v___y_808_, v___y_809_, v___y_810_, v___y_811_);
v___y_828_ = _res.v0;
v___y_829_ = _res.v1;
}
if (v___y_829_ == 0)
{
lean_object* v___x_830_; 
v___x_830_ = l_Lean_Expr_app___override(v_b_807_, v___y_828_);
v_a_814_ = v___x_830_;
goto v___jp_813_;
}
else
{
lean_dec_ref(v_b_807_);
lean_dec_ref(v___x_803_);
struct lean_results_1 _res = {v___y_828_, v___y_829_};
return _res;
}
}
else
{
lean_dec_ref(v___f_825_);
lean_dec_ref(v_b_807_);
lean_dec_ref(v___x_803_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_826_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_826_);
lean_dec_ref(v___x_826_);
return _res;
}
}
else
{
lean_object* v___x_831_; 
lean_inc(v_a_821_);
v___x_831_ = l_Lean_Expr_app___override(v_b_807_, v_a_821_);
v_a_814_ = v___x_831_;
goto v___jp_813_;
}
}
v___jp_813_:
{
size_t v___x_815_; size_t v___x_816_; 
v___x_815_ = ((size_t)1ULL);
v___x_816_ = lean_usize_add(v_i_806_, v___x_815_);
v_i_806_ = v___x_816_;
v_b_807_ = v_a_814_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkCasesOnFromRec_spec__3___boxed(lean_object* v___x_832_, lean_object* v___x_833_, lean_object* v_as_834_, lean_object* v_sz_835_, lean_object* v_i_836_, lean_object* v_b_837_, lean_object* v___y_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_, lean_object* v___y_842_){
_start:
{
size_t v_sz_boxed_843_; size_t v_i_boxed_844_; lean_object* v_res_845_; 
v_sz_boxed_843_ = lean_unbox_usize(v_sz_835_);
lean_dec(v_sz_835_);
v_i_boxed_844_ = lean_unbox_usize(v_i_836_);
lean_dec(v_i_836_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkCasesOnFromRec_spec__3(v___x_832_, v___x_833_, v_as_834_, v_sz_boxed_843_, v_i_boxed_844_, v_b_837_, v___y_838_, v___y_839_, v___y_840_, v___y_841_);
v_res_845_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_845_, 0, _res.v0);
}
lean_dec(v___y_841_);
lean_dec_ref(v___y_840_);
lean_dec(v___y_839_);
lean_dec_ref(v___y_838_);
lean_dec_ref(v_as_834_);
lean_dec_ref(v___x_832_);
return v_res_845_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_mkCasesOnFromRec_spec__1___redArg(lean_object* v_a_846_, lean_object* v_b_847_){
_start:
{
lean_object* v_array_848_; lean_object* v_start_849_; lean_object* v_stop_850_; lean_object* v___x_852_; uint8_t v_isShared_853_; uint8_t v_isSharedCheck_863_; 
v_array_848_ = lean_ctor_get(v_a_846_, 0);
v_start_849_ = lean_ctor_get(v_a_846_, 1);
v_stop_850_ = lean_ctor_get(v_a_846_, 2);
v_isSharedCheck_863_ = !lean_is_exclusive(v_a_846_);
if (v_isSharedCheck_863_ == 0)
{
v___x_852_ = v_a_846_;
v_isShared_853_ = v_isSharedCheck_863_;
goto v_resetjp_851_;
}
else
{
lean_inc(v_stop_850_);
lean_inc(v_start_849_);
lean_inc(v_array_848_);
lean_dec(v_a_846_);
v___x_852_ = lean_box(0);
v_isShared_853_ = v_isSharedCheck_863_;
goto v_resetjp_851_;
}
v_resetjp_851_:
{
uint8_t v___x_854_; 
v___x_854_ = lean_nat_dec_lt(v_start_849_, v_stop_850_);
if (v___x_854_ == 0)
{
lean_del_object(v___x_852_);
lean_dec(v_stop_850_);
lean_dec(v_start_849_);
lean_dec_ref(v_array_848_);
return v_b_847_;
}
else
{
lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_858_; 
v___x_855_ = lean_unsigned_to_nat(1u);
v___x_856_ = lean_nat_add(v_start_849_, v___x_855_);
lean_inc_ref(v_array_848_);
if (v_isShared_853_ == 0)
{
lean_ctor_set(v___x_852_, 1, v___x_856_);
v___x_858_ = v___x_852_;
goto v_reusejp_857_;
}
else
{
lean_object* v_reuseFailAlloc_862_; 
v_reuseFailAlloc_862_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_862_, 0, v_array_848_);
lean_ctor_set(v_reuseFailAlloc_862_, 1, v___x_856_);
lean_ctor_set(v_reuseFailAlloc_862_, 2, v_stop_850_);
v___x_858_ = v_reuseFailAlloc_862_;
goto v_reusejp_857_;
}
v_reusejp_857_:
{
lean_object* v___x_859_; lean_object* v___x_860_; 
v___x_859_ = lean_array_fget(v_array_848_, v_start_849_);
lean_dec(v_start_849_);
lean_dec_ref(v_array_848_);
v___x_860_ = lean_array_push(v_b_847_, v___x_859_);
v_a_846_ = v___x_858_;
v_b_847_ = v___x_860_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_mkCasesOnFromRec_spec__2(lean_object* v_a_864_, lean_object* v_a_865_){
_start:
{
if (!lean_is_scalar(v_a_864_))
{
lean_object* v_head_867_; lean_object* v_tail_868_; lean_object* v___x_870_; uint8_t v_isShared_871_; uint8_t v_isSharedCheck_877_; 
v_head_867_ = lean_ctor_get(v_a_864_, 0);
v_tail_868_ = lean_ctor_get(v_a_864_, 1);
v_isSharedCheck_877_ = !lean_is_exclusive(v_a_864_);
if (v_isSharedCheck_877_ == 0)
{
v___x_870_ = v_a_864_;
v_isShared_871_ = v_isSharedCheck_877_;
goto v_resetjp_869_;
}
else
{
lean_inc(v_tail_868_);
lean_inc(v_head_867_);
lean_dec(v_a_864_);
v___x_870_ = lean_box(0);
v_isShared_871_ = v_isSharedCheck_877_;
goto v_resetjp_869_;
}
v_resetjp_869_:
{
lean_object* v___x_872_; lean_object* v___x_874_; 
v___x_872_ = l_Lean_Level_param___override(v_head_867_);
if (v_isShared_871_ == 0)
{
lean_ctor_set(v___x_870_, 1, v_a_865_);
lean_ctor_set(v___x_870_, 0, v___x_872_);
v___x_874_ = v___x_870_;
goto v_reusejp_873_;
}
else
{
lean_object* v_reuseFailAlloc_876_; 
v_reuseFailAlloc_876_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_876_, 0, v___x_872_);
lean_ctor_set(v_reuseFailAlloc_876_, 1, v_a_865_);
v___x_874_ = v_reuseFailAlloc_876_;
goto v_reusejp_873_;
}
v_reusejp_873_:
{
v_a_864_ = v_tail_868_;
v_a_865_ = v___x_874_;
goto _start;
}
}
}
else
{
lean_object* v___x_866_; 
v___x_866_ = l_List_reverse___redArg(v_a_865_);
return v___x_866_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnFromRec___lam__1(lean_object* v_numParams_885_, lean_object* v_a_886_, lean_object* v___f_887_, lean_object* v_levelParams_888_, lean_object* v_name_889_, lean_object* v_declName_890_, lean_object* v_xs_891_, lean_object* v_body_892_, lean_object* v___y_893_, lean_object* v___y_894_, lean_object* v___y_895_, lean_object* v___y_896_){
_start:
{
lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v_lower_907_; lean_object* v_upper_908_; lean_object* v___x_936_; uint8_t v___x_937_; 
v___x_898_ = lean_unsigned_to_nat(0u);
lean_inc(v_numParams_885_);
lean_inc_ref_n(v_xs_891_, 3);
v___x_899_ = l_Array_toSubarray___redArg(v_xs_891_, v___x_898_, v_numParams_885_);
v___x_900_ = l_Lean_RecursorVal_getFirstMinorIdx(v_a_886_);
lean_inc(v___x_900_);
v___x_901_ = l_Array_toSubarray___redArg(v_xs_891_, v_numParams_885_, v___x_900_);
v___x_902_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors___closed__0));
v___x_903_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_mkCasesOnFromRec_spec__1___redArg(v___x_901_, v___x_902_);
v___x_904_ = l_Lean_RecursorVal_getFirstIndexIdx(v_a_886_);
lean_inc(v___x_904_);
v___x_905_ = l_Array_toSubarray___redArg(v_xs_891_, v___x_900_, v___x_904_);
v___x_936_ = lean_array_get_size(v_xs_891_);
v___x_937_ = lean_nat_dec_le(v___x_904_, v___x_898_);
if (v___x_937_ == 0)
{
v_lower_907_ = v___x_904_;
v_upper_908_ = v___x_936_;
goto v___jp_906_;
}
else
{
lean_dec(v___x_904_);
v_lower_907_ = v___x_898_;
v_upper_908_ = v___x_936_;
goto v___jp_906_;
}
v___jp_906_:
{
lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; 
v___x_909_ = l_Array_toSubarray___redArg(v_xs_891_, v_lower_907_, v_upper_908_);
v___x_910_ = l_Lean_Expr_getAppFn(v_body_892_);
lean_inc_ref(v___x_910_);
v___x_911_ = lean_infer_type(v___x_910_, v___y_893_, v___y_894_, v___y_895_, v___y_896_);
if (lean_ptr_tag(v___x_911_) == 0)
{
lean_object* v_a_912_; uint8_t v___x_913_; lean_object* v___y_914_; uint8_t v___y_915_; 
v_a_912_ = lean_ctor_get(v___x_911_, 0);
lean_inc(v_a_912_);
lean_dec_ref_known(v___x_911_, 1);
v___x_913_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg(v_a_912_, v___f_887_, v___x_913_, v___y_893_, v___y_894_, v___y_895_, v___y_896_);
v___y_914_ = _res.v0;
v___y_915_ = _res.v1;
}
if (v___y_915_ == 0)
{
lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; size_t v_sz_926_; size_t v___x_927_; lean_object* v___y_928_; uint8_t v___y_929_; 
v___x_916_ = ((lean_object*)(l_Lean_mkCasesOnFromRec___lam__1___closed__1));
v___x_917_ = lean_box(0);
v___x_918_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_918_, 0, v___y_914_);
lean_ctor_set(v___x_918_, 1, v___x_917_);
lean_inc_ref(v___x_918_);
v___x_919_ = l_Lean_Expr_const___override(v___x_916_, v___x_918_);
v___x_920_ = ((lean_object*)(l_Lean_mkCasesOnFromRec___lam__1___closed__3));
v___x_921_ = l_Lean_Expr_const___override(v___x_920_, v___x_918_);
v___x_922_ = l_List_mapTR_loop___at___00Lean_mkCasesOnFromRec_spec__2(v_levelParams_888_, v___x_917_);
v___x_923_ = l_Lean_Expr_const___override(v_name_889_, v___x_922_);
lean_inc_ref(v___x_899_);
v___x_924_ = l_Subarray_copy___redArg(v___x_899_);
v___x_925_ = l_Lean_mkAppN(v___x_923_, v___x_924_);
lean_dec_ref(v___x_924_);
v_sz_926_ = lean_array_size(v___x_903_);
v___x_927_ = ((size_t)0ULL);
lean_inc_ref(v___x_919_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkCasesOnFromRec_spec__3(v___x_910_, v___x_919_, v___x_903_, v_sz_926_, v___x_927_, v___x_925_, v___y_893_, v___y_894_, v___y_895_, v___y_896_);
v___y_928_ = _res.v0;
v___y_929_ = _res.v1;
}
if (v___y_929_ == 0)
{
return l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors(v_declName_890_, v_a_886_, v_body_892_, v___x_899_, v___x_903_, v___x_905_, v___x_909_, v___x_910_, v___x_919_, v___x_921_, v___x_898_, v___x_902_, v___y_928_, v___y_893_, v___y_894_, v___y_895_, v___y_896_);
}
else
{
uint8_t v_tag_932_; 
lean_dec_ref(v___x_921_);
lean_dec_ref(v___x_919_);
lean_dec_ref(v___x_910_);
lean_dec_ref(v___x_909_);
lean_dec_ref(v___x_905_);
lean_dec_ref(v___x_903_);
lean_dec_ref(v___x_899_);
lean_dec_ref(v_body_892_);
lean_dec(v_declName_890_);
lean_dec_ref(v_a_886_);
v_tag_932_ = 1;
struct lean_results_1 _res = {v___y_928_, v_tag_932_};
return _res;
}
}
else
{
uint8_t v_tag_933_; 
lean_dec_ref(v___x_910_);
lean_dec_ref(v___x_909_);
lean_dec_ref(v___x_905_);
lean_dec_ref(v___x_903_);
lean_dec_ref(v___x_899_);
lean_dec_ref(v_body_892_);
lean_dec(v_declName_890_);
lean_dec(v_name_889_);
lean_dec(v_levelParams_888_);
lean_dec_ref(v_a_886_);
v_tag_933_ = 1;
struct lean_results_1 _res = {v___y_914_, v_tag_933_};
return _res;
}
}
else
{
lean_object* v_a_934_; uint8_t v_tag_935_; 
lean_dec_ref(v___x_910_);
lean_dec_ref(v___x_909_);
lean_dec_ref(v___x_905_);
lean_dec_ref(v___x_903_);
lean_dec_ref(v___x_899_);
lean_dec_ref(v_body_892_);
lean_dec(v_declName_890_);
lean_dec(v_name_889_);
lean_dec(v_levelParams_888_);
lean_dec_ref(v___f_887_);
lean_dec_ref(v_a_886_);
v_a_934_ = lean_ctor_get(v___x_911_, 0);
lean_inc(v_a_934_);
lean_dec_ref_known(v___x_911_, 1);
v_tag_935_ = 1;
struct lean_results_1 _res = {v_a_934_, v_tag_935_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnFromRec___lam__1___boxed(lean_object* v_numParams_938_, lean_object* v_a_939_, lean_object* v___f_940_, lean_object* v_levelParams_941_, lean_object* v_name_942_, lean_object* v_declName_943_, lean_object* v_xs_944_, lean_object* v_body_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_, lean_object* v___y_949_, lean_object* v___y_950_){
_start:
{
lean_object* v_res_951_; 
{
struct lean_results_1 _res = l_Lean_mkCasesOnFromRec___lam__1(v_numParams_938_, v_a_939_, v___f_940_, v_levelParams_941_, v_name_942_, v_declName_943_, v_xs_944_, v_body_945_, v___y_946_, v___y_947_, v___y_948_, v___y_949_);
v_res_951_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_951_, 0, _res.v0);
}
lean_dec(v___y_949_);
lean_dec_ref(v___y_948_);
lean_dec(v___y_947_);
lean_dec_ref(v___y_946_);
return v_res_951_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0_spec__1(lean_object* v_msgData_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_){
_start:
{
lean_object* v___x_958_; lean_object* v_env_959_; uint8_t v___x_960_; lean_object* v_env_961_; lean_object* v___x_962_; lean_object* v_toCold_963_; lean_object* v_mctx_964_; lean_object* v_lctx_965_; lean_object* v_options_966_; lean_object* v___x_967_; lean_object* v___x_968_; uint8_t v_tag_969_; 
v___x_958_ = lean_st_ref_get(v___y_956_);
v_env_959_ = lean_ctor_get(v___x_958_, 0);
lean_inc_ref(v_env_959_);
lean_dec(v___x_958_);
v___x_960_ = 0;
v_env_961_ = l_Lean_Environment_setRecordingDeps(v_env_959_, v___x_960_);
v___x_962_ = lean_st_ref_get(v___y_954_);
v_toCold_963_ = lean_ctor_get(v___y_955_, 0);
v_mctx_964_ = lean_ctor_get(v___x_962_, 0);
lean_inc_ref(v_mctx_964_);
lean_dec(v___x_962_);
v_lctx_965_ = lean_ctor_get(v___y_953_, 2);
v_options_966_ = lean_ctor_get(v_toCold_963_, 2);
lean_inc_ref(v_options_966_);
lean_inc_ref(v_lctx_965_);
v___x_967_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_967_, 0, v_env_961_);
lean_ctor_set(v___x_967_, 1, v_mctx_964_);
lean_ctor_set(v___x_967_, 2, v_lctx_965_);
lean_ctor_set(v___x_967_, 3, v_options_966_);
v___x_968_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_968_, 0, v___x_967_);
lean_ctor_set(v___x_968_, 1, v_msgData_952_);
v_tag_969_ = 0;
struct lean_results_1 _res = {v___x_968_, v_tag_969_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0_spec__1___boxed(lean_object* v_msgData_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_){
_start:
{
lean_object* v_res_976_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0_spec__1(v_msgData_970_, v___y_971_, v___y_972_, v___y_973_, v___y_974_);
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
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0___redArg(lean_object* v_msg_977_, lean_object* v___y_978_, lean_object* v___y_979_, lean_object* v___y_980_, lean_object* v___y_981_){
_start:
{
lean_object* v_ref_983_; lean_object* v___y_984_; uint8_t v___y_985_; lean_object* v___x_986_; uint8_t v_tag_987_; 
v_ref_983_ = lean_ctor_get(v___y_980_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0_spec__1(v_msg_977_, v___y_978_, v___y_979_, v___y_980_, v___y_981_);
v___y_984_ = _res.v0;
v___y_985_ = _res.v1;
}
lean_inc(v_ref_983_);
v___x_986_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_986_, 0, v_ref_983_);
lean_ctor_set(v___x_986_, 1, v___y_984_);
v_tag_987_ = 1;
struct lean_results_1 _res = {v___x_986_, v_tag_987_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0___redArg___boxed(lean_object* v_msg_988_, lean_object* v___y_989_, lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_, lean_object* v___y_993_){
_start:
{
lean_object* v_res_994_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0___redArg(v_msg_988_, v___y_989_, v___y_990_, v___y_991_, v___y_992_);
v_res_994_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_994_, 0, _res.v0);
}
lean_dec(v___y_992_);
lean_dec_ref(v___y_991_);
lean_dec(v___y_990_);
lean_dec_ref(v___y_989_);
return v_res_994_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__1(lean_object* v_msg_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_){
_start:
{
lean_object* v___x_1001_; lean_object* v_toApplicative_1002_; lean_object* v_toFunctor_1003_; lean_object* v_toSeq_1004_; lean_object* v_toSeqLeft_1005_; lean_object* v_toSeqRight_1006_; lean_object* v___f_1007_; lean_object* v___f_1008_; lean_object* v___f_1009_; lean_object* v___f_1010_; lean_object* v___x_1011_; lean_object* v___f_1012_; lean_object* v___f_1013_; lean_object* v___f_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v_toApplicative_1018_; lean_object* v___x_1020_; uint8_t v_isShared_1021_; uint8_t v_isSharedCheck_1049_; 
v___x_1001_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__1, &l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__1_once, _init_l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__1);
v_toApplicative_1002_ = lean_ctor_get(v___x_1001_, 0);
v_toFunctor_1003_ = lean_ctor_get(v_toApplicative_1002_, 0);
v_toSeq_1004_ = lean_ctor_get(v_toApplicative_1002_, 2);
v_toSeqLeft_1005_ = lean_ctor_get(v_toApplicative_1002_, 3);
v_toSeqRight_1006_ = lean_ctor_get(v_toApplicative_1002_, 4);
v___f_1007_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__2));
v___f_1008_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__3));
lean_inc_ref_n(v_toFunctor_1003_, 2);
v___f_1009_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1009_, 0, v_toFunctor_1003_);
v___f_1010_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1010_, 0, v_toFunctor_1003_);
v___x_1011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1011_, 0, v___f_1009_);
lean_ctor_set(v___x_1011_, 1, v___f_1010_);
lean_inc(v_toSeqRight_1006_);
v___f_1012_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1012_, 0, v_toSeqRight_1006_);
lean_inc(v_toSeqLeft_1005_);
v___f_1013_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1013_, 0, v_toSeqLeft_1005_);
lean_inc(v_toSeq_1004_);
v___f_1014_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1014_, 0, v_toSeq_1004_);
v___x_1015_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1015_, 0, v___x_1011_);
lean_ctor_set(v___x_1015_, 1, v___f_1007_);
lean_ctor_set(v___x_1015_, 2, v___f_1014_);
lean_ctor_set(v___x_1015_, 3, v___f_1013_);
lean_ctor_set(v___x_1015_, 4, v___f_1012_);
v___x_1016_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1016_, 0, v___x_1015_);
lean_ctor_set(v___x_1016_, 1, v___f_1008_);
v___x_1017_ = l_StateRefT_x27_instMonad___redArg(v___x_1016_);
v_toApplicative_1018_ = lean_ctor_get(v___x_1017_, 0);
v_isSharedCheck_1049_ = !lean_is_exclusive(v___x_1017_);
if (v_isSharedCheck_1049_ == 0)
{
lean_object* v_unused_1050_; 
v_unused_1050_ = lean_ctor_get(v___x_1017_, 1);
lean_dec(v_unused_1050_);
v___x_1020_ = v___x_1017_;
v_isShared_1021_ = v_isSharedCheck_1049_;
goto v_resetjp_1019_;
}
else
{
lean_inc(v_toApplicative_1018_);
lean_dec(v___x_1017_);
v___x_1020_ = lean_box(0);
v_isShared_1021_ = v_isSharedCheck_1049_;
goto v_resetjp_1019_;
}
v_resetjp_1019_:
{
lean_object* v_toFunctor_1022_; lean_object* v_toSeq_1023_; lean_object* v_toSeqLeft_1024_; lean_object* v_toSeqRight_1025_; lean_object* v___x_1027_; uint8_t v_isShared_1028_; uint8_t v_isSharedCheck_1047_; 
v_toFunctor_1022_ = lean_ctor_get(v_toApplicative_1018_, 0);
v_toSeq_1023_ = lean_ctor_get(v_toApplicative_1018_, 2);
v_toSeqLeft_1024_ = lean_ctor_get(v_toApplicative_1018_, 3);
v_toSeqRight_1025_ = lean_ctor_get(v_toApplicative_1018_, 4);
v_isSharedCheck_1047_ = !lean_is_exclusive(v_toApplicative_1018_);
if (v_isSharedCheck_1047_ == 0)
{
lean_object* v_unused_1048_; 
v_unused_1048_ = lean_ctor_get(v_toApplicative_1018_, 1);
lean_dec(v_unused_1048_);
v___x_1027_ = v_toApplicative_1018_;
v_isShared_1028_ = v_isSharedCheck_1047_;
goto v_resetjp_1026_;
}
else
{
lean_inc(v_toSeqRight_1025_);
lean_inc(v_toSeqLeft_1024_);
lean_inc(v_toSeq_1023_);
lean_inc(v_toFunctor_1022_);
lean_dec(v_toApplicative_1018_);
v___x_1027_ = lean_box(0);
v_isShared_1028_ = v_isSharedCheck_1047_;
goto v_resetjp_1026_;
}
v_resetjp_1026_:
{
lean_object* v___f_1029_; lean_object* v___f_1030_; lean_object* v___f_1031_; lean_object* v___f_1032_; lean_object* v___x_1033_; lean_object* v___f_1034_; lean_object* v___f_1035_; lean_object* v___f_1036_; lean_object* v___x_1038_; 
v___f_1029_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__4));
v___f_1030_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__5));
lean_inc_ref(v_toFunctor_1022_);
v___f_1031_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1031_, 0, v_toFunctor_1022_);
v___f_1032_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1032_, 0, v_toFunctor_1022_);
v___x_1033_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1033_, 0, v___f_1031_);
lean_ctor_set(v___x_1033_, 1, v___f_1032_);
v___f_1034_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1034_, 0, v_toSeqRight_1025_);
v___f_1035_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1035_, 0, v_toSeqLeft_1024_);
v___f_1036_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1036_, 0, v_toSeq_1023_);
if (v_isShared_1028_ == 0)
{
lean_ctor_set(v___x_1027_, 4, v___f_1034_);
lean_ctor_set(v___x_1027_, 3, v___f_1035_);
lean_ctor_set(v___x_1027_, 2, v___f_1036_);
lean_ctor_set(v___x_1027_, 1, v___f_1029_);
lean_ctor_set(v___x_1027_, 0, v___x_1033_);
v___x_1038_ = v___x_1027_;
goto v_reusejp_1037_;
}
else
{
lean_object* v_reuseFailAlloc_1046_; 
v_reuseFailAlloc_1046_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1046_, 0, v___x_1033_);
lean_ctor_set(v_reuseFailAlloc_1046_, 1, v___f_1029_);
lean_ctor_set(v_reuseFailAlloc_1046_, 2, v___f_1036_);
lean_ctor_set(v_reuseFailAlloc_1046_, 3, v___f_1035_);
lean_ctor_set(v_reuseFailAlloc_1046_, 4, v___f_1034_);
v___x_1038_ = v_reuseFailAlloc_1046_;
goto v_reusejp_1037_;
}
v_reusejp_1037_:
{
lean_object* v___x_1040_; 
if (v_isShared_1021_ == 0)
{
lean_ctor_set(v___x_1020_, 1, v___f_1030_);
lean_ctor_set(v___x_1020_, 0, v___x_1038_);
v___x_1040_ = v___x_1020_;
goto v_reusejp_1039_;
}
else
{
lean_object* v_reuseFailAlloc_1045_; 
v_reuseFailAlloc_1045_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1045_, 0, v___x_1038_);
lean_ctor_set(v_reuseFailAlloc_1045_, 1, v___f_1030_);
v___x_1040_ = v_reuseFailAlloc_1045_;
goto v_reusejp_1039_;
}
v_reusejp_1039_:
{
lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_2384__overap_1043_; lean_object* v___x_1044_; 
v___x_1041_ = lean_box(0);
v___x_1042_ = l_instInhabitedOfMonad___redArg(v___x_1040_, v___x_1041_);
v___x_2384__overap_1043_ = lean_panic_fn_borrowed(v___x_1042_, v_msg_995_);
lean_dec(v___x_1042_);
lean_inc(v___y_999_);
lean_inc_ref(v___y_998_);
lean_inc(v___y_997_);
lean_inc_ref(v___y_996_);
v___x_1044_ = lean_apply_5(v___x_2384__overap_1043_, v___y_996_, v___y_997_, v___y_998_, v___y_999_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1044_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1044_);
lean_dec_ref(v___x_1044_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__1___boxed(lean_object* v_msg_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_){
_start:
{
lean_object* v_res_1057_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__1(v_msg_1051_, v___y_1052_, v___y_1053_, v___y_1054_, v___y_1055_);
v_res_1057_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1057_, 0, _res.v0);
}
lean_dec(v___y_1055_);
lean_dec_ref(v___y_1054_);
lean_dec(v___y_1053_);
lean_dec_ref(v___y_1052_);
return v_res_1057_;
}
}
static lean_object* _init_l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1059_; lean_object* v___x_1060_; 
v___x_1059_ = ((lean_object*)(l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__0));
v___x_1060_ = l_Lean_stringToMessageData(v___x_1059_);
return v___x_1060_;
}
}
static lean_object* _init_l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__3(void){
_start:
{
lean_object* v___x_1062_; lean_object* v___x_1063_; 
v___x_1062_ = ((lean_object*)(l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__2));
v___x_1063_ = l_Lean_stringToMessageData(v___x_1062_);
return v___x_1063_;
}
}
static lean_object* _init_l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__7(void){
_start:
{
lean_object* v___x_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; 
v___x_1067_ = ((lean_object*)(l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__6));
v___x_1068_ = lean_unsigned_to_nat(11u);
v___x_1069_ = lean_unsigned_to_nat(129u);
v___x_1070_ = ((lean_object*)(l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__5));
v___x_1071_ = ((lean_object*)(l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__4));
v___x_1072_ = l_mkPanicMessageWithDecl(v___x_1071_, v___x_1070_, v___x_1069_, v___x_1068_, v___x_1067_);
return v___x_1072_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0(lean_object* v_constName_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_){
_start:
{
lean_object* v___x_1088_; lean_object* v_env_1089_; uint8_t v___x_1090_; lean_object* v___x_1091_; 
v___x_1088_ = lean_st_ref_get(v___y_1077_);
v_env_1089_ = lean_ctor_get(v___x_1088_, 0);
lean_inc_ref(v_env_1089_);
lean_dec(v___x_1088_);
v___x_1090_ = 0;
v___x_1091_ = l_Lean_Environment_findAsync_x3f(v_env_1089_, v_constName_1073_, v___x_1090_);
lean_dec_ref(v_env_1089_);
if (lean_obj_tag(v___x_1091_) == 1)
{
lean_object* v_val_1092_; uint8_t v_kind_1093_; 
v_val_1092_ = lean_ctor_get(v___x_1091_, 0);
lean_inc(v_val_1092_);
lean_dec_ref_known(v___x_1091_, 1);
v_kind_1093_ = lean_ctor_get_uint8(v_val_1092_, sizeof(void*)*3);
if (v_kind_1093_ == 7)
{
lean_object* v___x_1094_; 
v___x_1094_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_1092_);
if (lean_ptr_tag(v___x_1094_) == 7)
{
lean_object* v_val_1095_; uint8_t v_tag_1096_; 
lean_dec(v_constName_1073_);
v_val_1095_ = lean_ctor_get(v___x_1094_, 0);
lean_inc_ref(v_val_1095_);
lean_dec_ref_known(v___x_1094_, 1);
v_tag_1096_ = 0;
struct lean_results_1 _res = {v_val_1095_, v_tag_1096_};
return _res;
}
else
{
lean_object* v___x_1097_; lean_object* v___y_1098_; uint8_t v___y_1099_; 
lean_dec_ref(v___x_1094_);
v___x_1097_ = lean_obj_once(&l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__7, &l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__7_once, _init_l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__7);
{
struct lean_results_1 _res = l_panic___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__1(v___x_1097_, v___y_1074_, v___y_1075_, v___y_1076_, v___y_1077_);
v___y_1098_ = _res.v0;
v___y_1099_ = _res.v1;
}
if (v___y_1099_ == 0)
{
if (!lean_is_scalar(v___y_1098_))
{
lean_object* v_val_1100_; uint8_t v_tag_1101_; 
lean_dec(v_constName_1073_);
v_val_1100_ = lean_ctor_get(v___y_1098_, 0);
lean_inc(v_val_1100_);
lean_dec_ref_known(v___y_1098_, 1);
v_tag_1101_ = 0;
struct lean_results_1 _res = {v_val_1100_, v_tag_1101_};
return _res;
}
else
{
goto v___jp_1079_;
}
}
else
{
uint8_t v_tag_1102_; 
lean_dec(v_constName_1073_);
v_tag_1102_ = 1;
struct lean_results_1 _res = {v___y_1098_, v_tag_1102_};
return _res;
}
}
}
else
{
lean_dec(v_val_1092_);
goto v___jp_1079_;
}
}
else
{
lean_dec(v___x_1091_);
goto v___jp_1079_;
}
v___jp_1079_:
{
lean_object* v___x_1080_; uint8_t v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; 
v___x_1080_ = lean_obj_once(&l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__1, &l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__1_once, _init_l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__1);
v___x_1081_ = 0;
v___x_1082_ = l_Lean_MessageData_ofConstName(v_constName_1073_, v___x_1081_);
v___x_1083_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1083_, 0, v___x_1080_);
lean_ctor_set(v___x_1083_, 1, v___x_1082_);
v___x_1084_ = lean_obj_once(&l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__3, &l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__3_once, _init_l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__3);
v___x_1085_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1085_, 0, v___x_1083_);
lean_ctor_set(v___x_1085_, 1, v___x_1084_);
return l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0___redArg(v___x_1085_, v___y_1074_, v___y_1075_, v___y_1076_, v___y_1077_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___boxed(lean_object* v_constName_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_){
_start:
{
lean_object* v_res_1109_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0(v_constName_1103_, v___y_1104_, v___y_1105_, v___y_1106_, v___y_1107_);
v_res_1109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1109_, 0, _res.v0);
}
lean_dec(v___y_1107_);
lean_dec_ref(v___y_1106_);
lean_dec(v___y_1105_);
lean_dec_ref(v___y_1104_);
return v_res_1109_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnFromRec(lean_object* v_declName_1111_, lean_object* v_a_1112_, lean_object* v_a_1113_, lean_object* v_a_1114_, lean_object* v_a_1115_){
_start:
{
lean_object* v___f_1117_; lean_object* v___x_1118_; lean_object* v___y_1119_; uint8_t v___y_1120_; 
v___f_1117_ = ((lean_object*)(l_Lean_mkCasesOnFromRec___closed__0));
lean_inc(v_declName_1111_);
v___x_1118_ = l_Lean_mkRecName(v_declName_1111_);
{
struct lean_results_1 _res = l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0(v___x_1118_, v_a_1112_, v_a_1113_, v_a_1114_, v_a_1115_);
v___y_1119_ = _res.v0;
v___y_1120_ = _res.v1;
}
if (v___y_1120_ == 0)
{
lean_object* v_toConstantVal_1121_; lean_object* v_numParams_1122_; lean_object* v_name_1123_; lean_object* v_levelParams_1124_; lean_object* v_type_1125_; lean_object* v___f_1126_; uint8_t v___x_1127_; 
v_toConstantVal_1121_ = lean_ctor_get(v___y_1119_, 0);
v_numParams_1122_ = lean_ctor_get(v___y_1119_, 2);
lean_inc(v_numParams_1122_);
v_name_1123_ = lean_ctor_get(v_toConstantVal_1121_, 0);
lean_inc(v_name_1123_);
v_levelParams_1124_ = lean_ctor_get(v_toConstantVal_1121_, 1);
lean_inc(v_levelParams_1124_);
v_type_1125_ = lean_ctor_get(v_toConstantVal_1121_, 2);
lean_inc_ref(v_type_1125_);
v___f_1126_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnFromRec___lam__1___boxed), 13, 6);
lean_closure_set(v___f_1126_, 0, v_numParams_1122_);
lean_closure_set(v___f_1126_, 1, v___y_1119_);
lean_closure_set(v___f_1126_, 2, v___f_1117_);
lean_closure_set(v___f_1126_, 3, v_levelParams_1124_);
lean_closure_set(v___f_1126_, 4, v_name_1123_);
lean_closure_set(v___f_1126_, 5, v_declName_1111_);
v___x_1127_ = 0;
return l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg(v_type_1125_, v___f_1126_, v___x_1127_, v_a_1112_, v_a_1113_, v_a_1114_, v_a_1115_);
}
else
{
uint8_t v_tag_1130_; 
lean_dec(v_declName_1111_);
v_tag_1130_ = 1;
struct lean_results_1 _res = {v___y_1119_, v_tag_1130_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnFromRec___boxed(lean_object* v_declName_1131_, lean_object* v_a_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_, lean_object* v_a_1135_, lean_object* v_a_1136_){
_start:
{
lean_object* v_res_1137_; 
{
struct lean_results_1 _res = l_Lean_mkCasesOnFromRec(v_declName_1131_, v_a_1132_, v_a_1133_, v_a_1134_, v_a_1135_);
v_res_1137_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1137_, 0, _res.v0);
}
lean_dec(v_a_1135_);
lean_dec_ref(v_a_1134_);
lean_dec(v_a_1133_);
lean_dec_ref(v_a_1132_);
return v_res_1137_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_mkCasesOnFromRec_spec__1(lean_object* v_inst_1138_, lean_object* v_R_1139_, lean_object* v_a_1140_, lean_object* v_b_1141_){
_start:
{
lean_object* v___x_1142_; 
v___x_1142_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_mkCasesOnFromRec_spec__1___redArg(v_a_1140_, v_b_1141_);
return v___x_1142_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0(lean_object* v_00_u03b1_1143_, lean_object* v_msg_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_){
_start:
{
return l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0___redArg(v_msg_1144_, v___y_1145_, v___y_1146_, v___y_1147_, v___y_1148_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1152_, lean_object* v_msg_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_){
_start:
{
lean_object* v_res_1159_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0(v_00_u03b1_1152_, v_msg_1153_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_);
v_res_1159_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1159_, 0, _res.v0);
}
lean_dec(v___y_1157_);
lean_dec_ref(v___y_1156_);
lean_dec(v___y_1155_);
lean_dec_ref(v___y_1154_);
return v_res_1159_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(lean_object* v_ref_1160_, lean_object* v_msg_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_){
_start:
{
lean_object* v_toCold_1167_; lean_object* v_currRecDepth_1168_; lean_object* v_ref_1169_; uint16_t v_optionFlags_1170_; uint8_t v_suppressElabErrors_1171_; uint8_t v_checkDeprecated_1172_; uint8_t v_isRecordingDeps_1173_; lean_object* v_ref_1174_; lean_object* v___x_1175_; lean_object* v___y_1176_; uint8_t v___y_1177_; 
v_toCold_1167_ = lean_ctor_get(v___y_1164_, 0);
v_currRecDepth_1168_ = lean_ctor_get(v___y_1164_, 1);
v_ref_1169_ = lean_ctor_get(v___y_1164_, 2);
v_optionFlags_1170_ = lean_ctor_get_uint16(v___y_1164_, sizeof(void*)*3);
v_suppressElabErrors_1171_ = lean_ctor_get_uint8(v___y_1164_, sizeof(void*)*3 + 2);
v_checkDeprecated_1172_ = lean_ctor_get_uint8(v___y_1164_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1173_ = lean_ctor_get_uint8(v___y_1164_, sizeof(void*)*3 + 4);
v_ref_1174_ = l_Lean_replaceRef(v_ref_1160_, v_ref_1169_);
lean_inc(v_currRecDepth_1168_);
lean_inc_ref(v_toCold_1167_);
v___x_1175_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1175_, 0, v_toCold_1167_);
lean_ctor_set(v___x_1175_, 1, v_currRecDepth_1168_);
lean_ctor_set(v___x_1175_, 2, v_ref_1174_);
lean_ctor_set_uint16(v___x_1175_, sizeof(void*)*3, v_optionFlags_1170_);
lean_ctor_set_uint8(v___x_1175_, sizeof(void*)*3 + 2, v_suppressElabErrors_1171_);
lean_ctor_set_uint8(v___x_1175_, sizeof(void*)*3 + 3, v_checkDeprecated_1172_);
lean_ctor_set_uint8(v___x_1175_, sizeof(void*)*3 + 4, v_isRecordingDeps_1173_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0___redArg(v_msg_1161_, v___y_1162_, v___y_1163_, v___x_1175_, v___y_1165_);
v___y_1176_ = _res.v0;
v___y_1177_ = _res.v1;
}
lean_dec_ref_known(v___x_1175_, 3);
struct lean_results_1 _res = {v___y_1176_, v___y_1177_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__5___redArg___boxed(lean_object* v_ref_1178_, lean_object* v_msg_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_){
_start:
{
lean_object* v_res_1185_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(v_ref_1178_, v_msg_1179_, v___y_1180_, v___y_1181_, v___y_1182_, v___y_1183_);
v_res_1185_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1185_, 0, _res.v0);
}
lean_dec(v___y_1183_);
lean_dec_ref(v___y_1182_);
lean_dec(v___y_1181_);
lean_dec_ref(v___y_1180_);
lean_dec(v_ref_1178_);
return v_res_1185_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_1186_; 
v___x_1186_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1186_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_1187_; lean_object* v___x_1188_; 
v___x_1187_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0);
v___x_1188_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1188_, 0, v___x_1187_);
return v___x_1188_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__2(void){
_start:
{
lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; 
v___x_1189_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1);
v___x_1190_ = lean_unsigned_to_nat(0u);
v___x_1191_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1191_, 0, v___x_1190_);
lean_ctor_set(v___x_1191_, 1, v___x_1190_);
lean_ctor_set(v___x_1191_, 2, v___x_1190_);
lean_ctor_set(v___x_1191_, 3, v___x_1190_);
lean_ctor_set(v___x_1191_, 4, v___x_1189_);
lean_ctor_set(v___x_1191_, 5, v___x_1189_);
lean_ctor_set(v___x_1191_, 6, v___x_1189_);
lean_ctor_set(v___x_1191_, 7, v___x_1189_);
lean_ctor_set(v___x_1191_, 8, v___x_1189_);
lean_ctor_set(v___x_1191_, 9, v___x_1189_);
lean_ctor_set(v___x_1191_, 10, v___x_1189_);
return v___x_1191_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__3(void){
_start:
{
lean_object* v___x_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; 
v___x_1192_ = lean_unsigned_to_nat(32u);
v___x_1193_ = lean_mk_empty_array_with_capacity(v___x_1192_);
v___x_1194_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1194_, 0, v___x_1193_);
return v___x_1194_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__4(void){
_start:
{
size_t v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; 
v___x_1195_ = ((size_t)5ULL);
v___x_1196_ = lean_unsigned_to_nat(0u);
v___x_1197_ = lean_unsigned_to_nat(32u);
v___x_1198_ = lean_mk_empty_array_with_capacity(v___x_1197_);
v___x_1199_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__3);
v___x_1200_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1200_, 0, v___x_1199_);
lean_ctor_set(v___x_1200_, 1, v___x_1198_);
lean_ctor_set(v___x_1200_, 2, v___x_1196_);
lean_ctor_set(v___x_1200_, 3, v___x_1196_);
lean_ctor_set_usize(v___x_1200_, 4, v___x_1195_);
return v___x_1200_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__5(void){
_start:
{
lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; 
v___x_1201_ = lean_box(1);
v___x_1202_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__4);
v___x_1203_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1);
v___x_1204_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1204_, 0, v___x_1203_);
lean_ctor_set(v___x_1204_, 1, v___x_1202_);
lean_ctor_set(v___x_1204_, 2, v___x_1201_);
return v___x_1204_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7(void){
_start:
{
lean_object* v___x_1206_; lean_object* v___x_1207_; 
v___x_1206_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__6));
v___x_1207_ = l_Lean_stringToMessageData(v___x_1206_);
return v___x_1207_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__9(void){
_start:
{
lean_object* v___x_1209_; lean_object* v___x_1210_; 
v___x_1209_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__8));
v___x_1210_ = l_Lean_stringToMessageData(v___x_1209_);
return v___x_1210_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__11(void){
_start:
{
lean_object* v___x_1212_; lean_object* v___x_1213_; 
v___x_1212_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__10));
v___x_1213_ = l_Lean_stringToMessageData(v___x_1212_);
return v___x_1213_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__13(void){
_start:
{
lean_object* v___x_1215_; lean_object* v___x_1216_; 
v___x_1215_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__12));
v___x_1216_ = l_Lean_stringToMessageData(v___x_1215_);
return v___x_1216_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__15(void){
_start:
{
lean_object* v___x_1218_; lean_object* v___x_1219_; 
v___x_1218_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__14));
v___x_1219_ = l_Lean_stringToMessageData(v___x_1218_);
return v___x_1219_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__17(void){
_start:
{
lean_object* v___x_1221_; lean_object* v___x_1222_; 
v___x_1221_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__16));
v___x_1222_ = l_Lean_stringToMessageData(v___x_1221_);
return v___x_1222_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__19(void){
_start:
{
lean_object* v___x_1224_; lean_object* v___x_1225_; 
v___x_1224_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__18));
v___x_1225_ = l_Lean_stringToMessageData(v___x_1224_);
return v___x_1225_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__21(void){
_start:
{
lean_object* v___x_1227_; lean_object* v___x_1228_; 
v___x_1227_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__20));
v___x_1228_ = l_Lean_stringToMessageData(v___x_1227_);
return v___x_1228_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__23(void){
_start:
{
lean_object* v___x_1230_; lean_object* v___x_1231_; 
v___x_1230_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__22));
v___x_1231_ = l_Lean_stringToMessageData(v___x_1230_);
return v___x_1231_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__25(void){
_start:
{
lean_object* v___x_1233_; lean_object* v___x_1234_; 
v___x_1233_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__24));
v___x_1234_ = l_Lean_stringToMessageData(v___x_1233_);
return v___x_1234_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__27(void){
_start:
{
lean_object* v___x_1236_; lean_object* v___x_1237_; 
v___x_1236_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__26));
v___x_1237_ = l_Lean_stringToMessageData(v___x_1236_);
return v___x_1237_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg(lean_object* v_msg_1238_, lean_object* v_declHint_1239_, lean_object* v___y_1240_){
_start:
{
lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v_env_1244_; uint8_t v___x_1245_; 
v___x_1242_ = lean_box(0);
v___x_1243_ = lean_st_ref_get(v___y_1240_);
v_env_1244_ = lean_ctor_get(v___x_1243_, 0);
lean_inc_ref(v_env_1244_);
lean_dec(v___x_1243_);
v___x_1245_ = l_Lean_Name_isAnonymous(v_declHint_1239_);
if (v___x_1245_ == 0)
{
uint8_t v_isExporting_1246_; 
v_isExporting_1246_ = lean_ctor_get_uint8(v_env_1244_, sizeof(void*)*13);
if (v_isExporting_1246_ == 0)
{
uint8_t v_tag_1247_; 
lean_dec_ref(v_env_1244_);
lean_dec(v_declHint_1239_);
v_tag_1247_ = 0;
struct lean_results_1 _res = {v_msg_1238_, v_tag_1247_};
return _res;
}
else
{
lean_object* v___x_1248_; uint8_t v___x_1249_; 
lean_inc_ref(v_env_1244_);
v___x_1248_ = l_Lean_Environment_setExporting(v_env_1244_, v___x_1245_);
v___x_1249_ = l_Lean_Environment_contains(v___x_1248_, v_declHint_1239_, v_isExporting_1246_);
if (v___x_1249_ == 0)
{
uint8_t v_tag_1250_; 
lean_dec_ref(v___x_1248_);
lean_dec_ref(v_env_1244_);
lean_dec(v_declHint_1239_);
v_tag_1250_ = 0;
struct lean_results_1 _res = {v_msg_1238_, v_tag_1250_};
return _res;
}
else
{
lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v_c_1256_; lean_object* v___x_1257_; 
v___x_1251_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__2);
v___x_1252_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__5);
v___x_1253_ = l_Lean_Options_empty;
lean_inc_ref(v___x_1248_);
v___x_1254_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1254_, 0, v___x_1248_);
lean_ctor_set(v___x_1254_, 1, v___x_1251_);
lean_ctor_set(v___x_1254_, 2, v___x_1252_);
lean_ctor_set(v___x_1254_, 3, v___x_1253_);
lean_inc(v_declHint_1239_);
v___x_1255_ = l_Lean_MessageData_ofConstName(v_declHint_1239_, v___x_1245_);
v_c_1256_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_1256_, 0, v___x_1254_);
lean_ctor_set(v_c_1256_, 1, v___x_1255_);
v___x_1257_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_1248_, v_declHint_1239_);
lean_dec_ref(v___x_1248_);
if (!lean_is_scalar(v___x_1257_))
{
lean_object* v_val_1265_; lean_object* v___x_1266_; lean_object* v_modules_1267_; lean_object* v_moduleNames_1268_; lean_object* v_mod_1269_; uint8_t v___x_1282_; 
v_val_1265_ = lean_ctor_get(v___x_1257_, 0);
lean_inc(v_val_1265_);
lean_dec_ref_known(v___x_1257_, 1);
v___x_1266_ = l_Lean_Environment_header(v_env_1244_);
lean_dec_ref(v_env_1244_);
v_modules_1267_ = lean_ctor_get(v___x_1266_, 3);
lean_inc_ref(v_modules_1267_);
v_moduleNames_1268_ = lean_ctor_get(v___x_1266_, 4);
lean_inc_ref(v_moduleNames_1268_);
lean_dec_ref(v___x_1266_);
v_mod_1269_ = lean_array_get(v___x_1242_, v_moduleNames_1268_, v_val_1265_);
lean_dec_ref(v_moduleNames_1268_);
v___x_1282_ = l_Lean_isPrivateName(v_declHint_1239_);
lean_dec(v_declHint_1239_);
if (v___x_1282_ == 0)
{
lean_object* v___x_1283_; uint8_t v___x_1284_; 
v___x_1283_ = lean_array_get_size(v_modules_1267_);
v___x_1284_ = lean_nat_dec_lt(v_val_1265_, v___x_1283_);
if (v___x_1284_ == 0)
{
lean_dec_ref(v_modules_1267_);
lean_dec(v_val_1265_);
goto v___jp_1270_;
}
else
{
lean_object* v___x_1285_; lean_object* v_toImport_1286_; uint8_t v_isExported_1287_; 
v___x_1285_ = lean_array_fget(v_modules_1267_, v_val_1265_);
lean_dec(v_val_1265_);
lean_dec_ref(v_modules_1267_);
v_toImport_1286_ = lean_ctor_get(v___x_1285_, 0);
lean_inc_ref(v_toImport_1286_);
lean_dec(v___x_1285_);
v_isExported_1287_ = lean_ctor_get_uint8(v_toImport_1286_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1286_);
if (v_isExported_1287_ == 0)
{
goto v___jp_1270_;
}
else
{
lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; uint8_t v_tag_1301_; 
v___x_1288_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__17);
v___x_1289_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1289_, 0, v___x_1288_);
lean_ctor_set(v___x_1289_, 1, v_c_1256_);
v___x_1290_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__19);
v___x_1291_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1291_, 0, v___x_1289_);
lean_ctor_set(v___x_1291_, 1, v___x_1290_);
v___x_1292_ = l_Lean_MessageData_ofName(v_mod_1269_);
lean_inc_ref(v___x_1292_);
v___x_1293_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1293_, 0, v___x_1291_);
lean_ctor_set(v___x_1293_, 1, v___x_1292_);
v___x_1294_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__21);
v___x_1295_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1295_, 0, v___x_1293_);
lean_ctor_set(v___x_1295_, 1, v___x_1294_);
v___x_1296_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1296_, 0, v___x_1295_);
lean_ctor_set(v___x_1296_, 1, v___x_1292_);
v___x_1297_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__23);
v___x_1298_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1298_, 0, v___x_1296_);
lean_ctor_set(v___x_1298_, 1, v___x_1297_);
v___x_1299_ = l_Lean_MessageData_note(v___x_1298_);
v___x_1300_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1300_, 0, v_msg_1238_);
lean_ctor_set(v___x_1300_, 1, v___x_1299_);
v_tag_1301_ = 0;
struct lean_results_1 _res = {v___x_1300_, v_tag_1301_};
return _res;
}
}
}
else
{
lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; uint8_t v_tag_1312_; 
lean_dec_ref(v_modules_1267_);
lean_dec(v_val_1265_);
v___x_1302_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7);
v___x_1303_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1303_, 0, v___x_1302_);
lean_ctor_set(v___x_1303_, 1, v_c_1256_);
v___x_1304_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__25);
v___x_1305_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1305_, 0, v___x_1303_);
lean_ctor_set(v___x_1305_, 1, v___x_1304_);
v___x_1306_ = l_Lean_MessageData_ofName(v_mod_1269_);
v___x_1307_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1307_, 0, v___x_1305_);
lean_ctor_set(v___x_1307_, 1, v___x_1306_);
v___x_1308_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__27);
v___x_1309_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1309_, 0, v___x_1307_);
lean_ctor_set(v___x_1309_, 1, v___x_1308_);
v___x_1310_ = l_Lean_MessageData_note(v___x_1309_);
v___x_1311_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1311_, 0, v_msg_1238_);
lean_ctor_set(v___x_1311_, 1, v___x_1310_);
v_tag_1312_ = 0;
struct lean_results_1 _res = {v___x_1311_, v_tag_1312_};
return _res;
}
v___jp_1270_:
{
lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; uint8_t v_tag_1281_; 
v___x_1271_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__11);
v___x_1272_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1272_, 0, v___x_1271_);
lean_ctor_set(v___x_1272_, 1, v_c_1256_);
v___x_1273_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__13);
v___x_1274_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1274_, 0, v___x_1272_);
lean_ctor_set(v___x_1274_, 1, v___x_1273_);
v___x_1275_ = l_Lean_MessageData_ofName(v_mod_1269_);
v___x_1276_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1276_, 0, v___x_1274_);
lean_ctor_set(v___x_1276_, 1, v___x_1275_);
v___x_1277_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__15);
v___x_1278_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1278_, 0, v___x_1276_);
lean_ctor_set(v___x_1278_, 1, v___x_1277_);
v___x_1279_ = l_Lean_MessageData_note(v___x_1278_);
v___x_1280_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1280_, 0, v_msg_1238_);
lean_ctor_set(v___x_1280_, 1, v___x_1279_);
v_tag_1281_ = 0;
struct lean_results_1 _res = {v___x_1280_, v_tag_1281_};
return _res;
}
}
else
{
lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; uint8_t v_tag_1264_; 
lean_dec_ref(v_env_1244_);
lean_dec(v_declHint_1239_);
v___x_1258_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7);
v___x_1259_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1259_, 0, v___x_1258_);
lean_ctor_set(v___x_1259_, 1, v_c_1256_);
v___x_1260_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__9);
v___x_1261_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1261_, 0, v___x_1259_);
lean_ctor_set(v___x_1261_, 1, v___x_1260_);
v___x_1262_ = l_Lean_MessageData_note(v___x_1261_);
v___x_1263_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1263_, 0, v_msg_1238_);
lean_ctor_set(v___x_1263_, 1, v___x_1262_);
v_tag_1264_ = 0;
struct lean_results_1 _res = {v___x_1263_, v_tag_1264_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1313_; 
lean_dec_ref(v_env_1244_);
lean_dec(v_declHint_1239_);
v_tag_1313_ = 0;
struct lean_results_1 _res = {v_msg_1238_, v_tag_1313_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___boxed(lean_object* v_msg_1314_, lean_object* v_declHint_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_){
_start:
{
lean_object* v_res_1318_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg(v_msg_1314_, v_declHint_1315_, v___y_1316_);
v_res_1318_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1318_, 0, _res.v0);
}
lean_dec(v___y_1316_);
return v_res_1318_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4(lean_object* v_msg_1319_, lean_object* v_declHint_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_){
_start:
{
lean_object* v___y_1326_; uint8_t v___y_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; uint8_t v_tag_1330_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg(v_msg_1319_, v_declHint_1320_, v___y_1324_);
v___y_1326_ = _res.v0;
v___y_1327_ = _res.v1;
}
v___x_1328_ = l_Lean_unknownIdentifierMessageTag;
v___x_1329_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1329_, 0, v___x_1328_);
lean_ctor_set(v___x_1329_, 1, v___y_1326_);
v_tag_1330_ = 0;
struct lean_results_1 _res = {v___x_1329_, v_tag_1330_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4___boxed(lean_object* v_msg_1331_, lean_object* v_declHint_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_){
_start:
{
lean_object* v_res_1338_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4(v_msg_1331_, v_declHint_1332_, v___y_1333_, v___y_1334_, v___y_1335_, v___y_1336_);
v_res_1338_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1338_, 0, _res.v0);
}
lean_dec(v___y_1336_);
lean_dec_ref(v___y_1335_);
lean_dec(v___y_1334_);
lean_dec_ref(v___y_1333_);
return v_res_1338_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_ref_1339_, lean_object* v_msg_1340_, lean_object* v_declHint_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_){
_start:
{
lean_object* v___y_1347_; uint8_t v___y_1348_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4(v_msg_1340_, v_declHint_1341_, v___y_1342_, v___y_1343_, v___y_1344_, v___y_1345_);
v___y_1347_ = _res.v0;
v___y_1348_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(v_ref_1339_, v___y_1347_, v___y_1342_, v___y_1343_, v___y_1344_, v___y_1345_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_ref_1351_, lean_object* v_msg_1352_, lean_object* v_declHint_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_){
_start:
{
lean_object* v_res_1359_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3___redArg(v_ref_1351_, v_msg_1352_, v_declHint_1353_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_);
v_res_1359_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1359_, 0, _res.v0);
}
lean_dec(v___y_1357_);
lean_dec_ref(v___y_1356_);
lean_dec(v___y_1355_);
lean_dec_ref(v___y_1354_);
lean_dec(v_ref_1351_);
return v_res_1359_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_1361_; lean_object* v___x_1362_; 
v___x_1361_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg___closed__0));
v___x_1362_ = l_Lean_stringToMessageData(v___x_1361_);
return v___x_1362_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg(lean_object* v_ref_1363_, lean_object* v_constName_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_){
_start:
{
lean_object* v___x_1370_; uint8_t v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; 
v___x_1370_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg___closed__1);
v___x_1371_ = 0;
lean_inc(v_constName_1364_);
v___x_1372_ = l_Lean_MessageData_ofConstName(v_constName_1364_, v___x_1371_);
v___x_1373_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1373_, 0, v___x_1370_);
lean_ctor_set(v___x_1373_, 1, v___x_1372_);
v___x_1374_ = lean_obj_once(&l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__1, &l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__1_once, _init_l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__1);
v___x_1375_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1375_, 0, v___x_1373_);
lean_ctor_set(v___x_1375_, 1, v___x_1374_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3___redArg(v_ref_1363_, v___x_1375_, v_constName_1364_, v___y_1365_, v___y_1366_, v___y_1367_, v___y_1368_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_ref_1378_, lean_object* v_constName_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_){
_start:
{
lean_object* v_res_1385_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg(v_ref_1378_, v_constName_1379_, v___y_1380_, v___y_1381_, v___y_1382_, v___y_1383_);
v_res_1385_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1385_, 0, _res.v0);
}
lean_dec(v___y_1383_);
lean_dec_ref(v___y_1382_);
lean_dec(v___y_1381_);
lean_dec_ref(v___y_1380_);
lean_dec(v_ref_1378_);
return v_res_1385_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0___redArg(lean_object* v_constName_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_){
_start:
{
lean_object* v_ref_1392_; 
v_ref_1392_ = lean_ctor_get(v___y_1389_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg(v_ref_1392_, v_constName_1386_, v___y_1387_, v___y_1388_, v___y_1389_, v___y_1390_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0___redArg___boxed(lean_object* v_constName_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_){
_start:
{
lean_object* v_res_1401_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0___redArg(v_constName_1395_, v___y_1396_, v___y_1397_, v___y_1398_, v___y_1399_);
v_res_1401_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1401_, 0, _res.v0);
}
lean_dec(v___y_1399_);
lean_dec_ref(v___y_1398_);
lean_dec(v___y_1397_);
lean_dec_ref(v___y_1396_);
return v_res_1401_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0(lean_object* v_constName_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_){
_start:
{
lean_object* v___x_1408_; lean_object* v_env_1409_; uint8_t v___x_1410_; lean_object* v___x_1411_; 
v___x_1408_ = lean_st_ref_get(v___y_1406_);
v_env_1409_ = lean_ctor_get(v___x_1408_, 0);
lean_inc_ref(v_env_1409_);
lean_dec(v___x_1408_);
v___x_1410_ = 0;
v___x_1411_ = l_Lean_Environment_find_x3f(v_env_1409_, v_constName_1402_, v___x_1410_);
lean_dec_ref(v_env_1409_);
if (!lean_is_scalar(v___x_1411_))
{
lean_object* v_val_1414_; uint8_t v_tag_1415_; 
lean_dec(v_constName_1402_);
v_val_1414_ = lean_ctor_get(v___x_1411_, 0);
lean_inc(v_val_1414_);
lean_dec_ref_known(v___x_1411_, 1);
v_tag_1415_ = 0;
struct lean_results_1 _res = {v_val_1414_, v_tag_1415_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0___redArg(v_constName_1402_, v___y_1403_, v___y_1404_, v___y_1405_, v___y_1406_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0___boxed(lean_object* v_constName_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_){
_start:
{
lean_object* v_res_1422_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0(v_constName_1416_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_);
v_res_1422_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1422_, 0, _res.v0);
}
lean_dec(v___y_1420_);
lean_dec_ref(v___y_1419_);
lean_dec(v___y_1418_);
lean_dec_ref(v___y_1417_);
return v_res_1422_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isLargeEliminating___at___00Lean_isCasesOnViaProjs_spec__1(lean_object* v_declName_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_){
_start:
{
lean_object* v___y_1429_; uint8_t v___y_1430_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0(v_declName_1423_, v___y_1424_, v___y_1425_, v___y_1426_, v___y_1427_);
v___y_1429_ = _res.v0;
v___y_1430_ = _res.v1;
}
if (v___y_1430_ == 0)
{
if (lean_obj_tag(v___y_1429_) == 5)
{
lean_object* v_val_1431_; uint8_t v_hasLargeElim_1432_; uint8_t v_tag_1433_; lean_object* v___x_1434_; 
v_val_1431_ = lean_ctor_get(v___y_1429_, 0);
lean_inc_ref(v_val_1431_);
lean_dec_ref_known(v___y_1429_, 1);
v_hasLargeElim_1432_ = lean_ctor_get_uint8(v_val_1431_, sizeof(void*)*6 + 6);
lean_dec_ref(v_val_1431_);
v_tag_1433_ = 0;
v___x_1434_ = lean_box(v_hasLargeElim_1432_);
struct lean_results_1 _res = {v___x_1434_, v_tag_1433_};
return _res;
}
else
{
uint8_t v___x_1435_; uint8_t v_tag_1436_; lean_object* v___x_1437_; 
lean_dec(v___y_1429_);
v___x_1435_ = 0;
v_tag_1436_ = 0;
v___x_1437_ = lean_box(v___x_1435_);
struct lean_results_1 _res = {v___x_1437_, v_tag_1436_};
return _res;
}
}
else
{
uint8_t v_tag_1438_; 
v_tag_1438_ = 1;
struct lean_results_1 _res = {v___y_1429_, v_tag_1438_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_isCasesOnViaProjs_spec__1___boxed(lean_object* v_declName_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_){
_start:
{
lean_object* v_res_1445_; 
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00Lean_isCasesOnViaProjs_spec__1(v_declName_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_);
v_res_1445_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1445_, 0, _res.v0);
}
lean_dec(v___y_1443_);
lean_dec_ref(v___y_1442_);
lean_dec(v___y_1441_);
lean_dec_ref(v___y_1440_);
return v_res_1445_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isCasesOnViaProjs(lean_object* v_declName_1446_, lean_object* v_a_1447_, lean_object* v_a_1448_, lean_object* v_a_1449_, lean_object* v_a_1450_){
_start:
{
lean_object* v___y_1452_; uint8_t v___y_1453_; 
lean_inc(v_declName_1446_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0(v_declName_1446_, v_a_1447_, v_a_1448_, v_a_1449_, v_a_1450_);
v___y_1452_ = _res.v0;
v___y_1453_ = _res.v1;
}
if (v___y_1453_ == 0)
{
if (lean_obj_tag(v___y_1452_) == 5)
{
lean_object* v_val_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; uint8_t v___x_1457_; 
v_val_1454_ = lean_ctor_get(v___y_1452_, 0);
lean_inc_ref(v_val_1454_);
lean_dec_ref_known(v___y_1452_, 1);
v___x_1455_ = l_Lean_InductiveVal_numCtors(v_val_1454_);
v___x_1456_ = lean_unsigned_to_nat(1u);
v___x_1457_ = lean_nat_dec_eq(v___x_1455_, v___x_1456_);
lean_dec(v___x_1455_);
if (v___x_1457_ == 0)
{
uint8_t v_tag_1458_; lean_object* v___x_1459_; 
lean_dec_ref(v_val_1454_);
lean_dec(v_declName_1446_);
v_tag_1458_ = 0;
v___x_1459_ = lean_box(v___x_1457_);
struct lean_results_1 _res = {v___x_1459_, v_tag_1458_};
return _res;
}
else
{
lean_object* v_toConstantVal_1460_; lean_object* v_numIndices_1461_; uint8_t v_isRec_1462_; lean_object* v___x_1463_; uint8_t v___x_1464_; 
v_toConstantVal_1460_ = lean_ctor_get(v_val_1454_, 0);
lean_inc_ref(v_toConstantVal_1460_);
v_numIndices_1461_ = lean_ctor_get(v_val_1454_, 2);
lean_inc(v_numIndices_1461_);
v_isRec_1462_ = lean_ctor_get_uint8(v_val_1454_, sizeof(void*)*6);
lean_dec_ref(v_val_1454_);
v___x_1463_ = lean_unsigned_to_nat(0u);
v___x_1464_ = lean_nat_dec_eq(v_numIndices_1461_, v___x_1463_);
lean_dec(v_numIndices_1461_);
if (v___x_1464_ == 0)
{
uint8_t v_tag_1465_; lean_object* v___x_1466_; 
lean_dec_ref(v_toConstantVal_1460_);
lean_dec(v_declName_1446_);
v_tag_1465_ = 0;
v___x_1466_ = lean_box(v___x_1464_);
struct lean_results_1 _res = {v___x_1466_, v_tag_1465_};
return _res;
}
else
{
if (v_isRec_1462_ == 0)
{
lean_object* v_type_1467_; lean_object* v___y_1468_; uint8_t v___y_1469_; 
v_type_1467_ = lean_ctor_get(v_toConstantVal_1460_, 2);
lean_inc_ref(v_type_1467_);
lean_dec_ref(v_toConstantVal_1460_);
{
struct lean_results_1 _res = l_Lean_Meta_isPropFormerType(v_type_1467_, v_a_1447_, v_a_1448_, v_a_1449_, v_a_1450_);
v___y_1468_ = _res.v0;
v___y_1469_ = _res.v1;
}
if (v___y_1469_ == 0)
{
uint8_t v___x_1470_; 
v___x_1470_ = lean_unbox(v___y_1468_);
if (v___x_1470_ == 0)
{
lean_dec(v_declName_1446_);
struct lean_results_1 _res = {v___y_1468_, v___y_1469_};
return _res;
}
else
{
lean_dec(v___y_1468_);
return l_Lean_isLargeEliminating___at___00Lean_isCasesOnViaProjs_spec__1(v_declName_1446_, v_a_1447_, v_a_1448_, v_a_1449_, v_a_1450_);
}
}
else
{
lean_dec(v_declName_1446_);
struct lean_results_1 _res = {v___y_1468_, v___y_1469_};
return _res;
}
}
else
{
uint8_t v___x_1473_; uint8_t v_tag_1474_; lean_object* v___x_1475_; 
lean_dec_ref(v_toConstantVal_1460_);
lean_dec(v_declName_1446_);
v___x_1473_ = 0;
v_tag_1474_ = 0;
v___x_1475_ = lean_box(v___x_1473_);
struct lean_results_1 _res = {v___x_1475_, v_tag_1474_};
return _res;
}
}
}
}
else
{
uint8_t v___x_1476_; uint8_t v_tag_1477_; lean_object* v___x_1478_; 
lean_dec(v___y_1452_);
lean_dec(v_declName_1446_);
v___x_1476_ = 0;
v_tag_1477_ = 0;
v___x_1478_ = lean_box(v___x_1476_);
struct lean_results_1 _res = {v___x_1478_, v_tag_1477_};
return _res;
}
}
else
{
uint8_t v_tag_1479_; 
lean_dec(v_declName_1446_);
v_tag_1479_ = 1;
struct lean_results_1 _res = {v___y_1452_, v_tag_1479_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isCasesOnViaProjs___boxed(lean_object* v_declName_1480_, lean_object* v_a_1481_, lean_object* v_a_1482_, lean_object* v_a_1483_, lean_object* v_a_1484_, lean_object* v_a_1485_){
_start:
{
lean_object* v_res_1486_; 
{
struct lean_results_1 _res = l_Lean_isCasesOnViaProjs(v_declName_1480_, v_a_1481_, v_a_1482_, v_a_1483_, v_a_1484_);
v_res_1486_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1486_, 0, _res.v0);
}
lean_dec(v_a_1484_);
lean_dec_ref(v_a_1483_);
lean_dec(v_a_1482_);
lean_dec_ref(v_a_1481_);
return v_res_1486_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0(lean_object* v_00_u03b1_1487_, lean_object* v_constName_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0___redArg(v_constName_1488_, v___y_1489_, v___y_1490_, v___y_1491_, v___y_1492_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1496_, lean_object* v_constName_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_){
_start:
{
lean_object* v_res_1503_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0(v_00_u03b1_1496_, v_constName_1497_, v___y_1498_, v___y_1499_, v___y_1500_, v___y_1501_);
v_res_1503_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1503_, 0, _res.v0);
}
lean_dec(v___y_1501_);
lean_dec_ref(v___y_1500_);
lean_dec(v___y_1499_);
lean_dec_ref(v___y_1498_);
return v_res_1503_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_1504_, lean_object* v_ref_1505_, lean_object* v_constName_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg(v_ref_1505_, v_constName_1506_, v___y_1507_, v___y_1508_, v___y_1509_, v___y_1510_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1514_, lean_object* v_ref_1515_, lean_object* v_constName_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_){
_start:
{
lean_object* v_res_1522_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1(v_00_u03b1_1514_, v_ref_1515_, v_constName_1516_, v___y_1517_, v___y_1518_, v___y_1519_, v___y_1520_);
v_res_1522_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1522_, 0, _res.v0);
}
lean_dec(v___y_1520_);
lean_dec_ref(v___y_1519_);
lean_dec(v___y_1518_);
lean_dec_ref(v___y_1517_);
lean_dec(v_ref_1515_);
return v_res_1522_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b1_1523_, lean_object* v_ref_1524_, lean_object* v_msg_1525_, lean_object* v_declHint_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_, lean_object* v___y_1529_, lean_object* v___y_1530_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3___redArg(v_ref_1524_, v_msg_1525_, v_declHint_1526_, v___y_1527_, v___y_1528_, v___y_1529_, v___y_1530_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b1_1534_, lean_object* v_ref_1535_, lean_object* v_msg_1536_, lean_object* v_declHint_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_, lean_object* v___y_1542_){
_start:
{
lean_object* v_res_1543_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3(v_00_u03b1_1534_, v_ref_1535_, v_msg_1536_, v_declHint_1537_, v___y_1538_, v___y_1539_, v___y_1540_, v___y_1541_);
v_res_1543_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1543_, 0, _res.v0);
}
lean_dec(v___y_1541_);
lean_dec_ref(v___y_1540_);
lean_dec(v___y_1539_);
lean_dec_ref(v___y_1538_);
lean_dec(v_ref_1535_);
return v_res_1543_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5(lean_object* v_msg_1544_, lean_object* v_declHint_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg(v_msg_1544_, v_declHint_1545_, v___y_1549_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___boxed(lean_object* v_msg_1553_, lean_object* v_declHint_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_){
_start:
{
lean_object* v_res_1560_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5(v_msg_1553_, v_declHint_1554_, v___y_1555_, v___y_1556_, v___y_1557_, v___y_1558_);
v_res_1560_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1560_, 0, _res.v0);
}
lean_dec(v___y_1558_);
lean_dec_ref(v___y_1557_);
lean_dec(v___y_1556_);
lean_dec_ref(v___y_1555_);
return v_res_1560_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__5(lean_object* v_00_u03b1_1561_, lean_object* v_ref_1562_, lean_object* v_msg_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(v_ref_1562_, v_msg_1563_, v___y_1564_, v___y_1565_, v___y_1566_, v___y_1567_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__5___boxed(lean_object* v_00_u03b1_1571_, lean_object* v_ref_1572_, lean_object* v_msg_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_, lean_object* v___y_1577_, lean_object* v___y_1578_){
_start:
{
lean_object* v_res_1579_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__5(v_00_u03b1_1571_, v_ref_1572_, v_msg_1573_, v___y_1574_, v___y_1575_, v___y_1576_, v___y_1577_);
v_res_1579_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1579_, 0, _res.v0);
}
lean_dec(v___y_1577_);
lean_dec_ref(v___y_1576_);
lean_dec(v___y_1575_);
lean_dec_ref(v___y_1574_);
lean_dec(v_ref_1572_);
return v_res_1579_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnViaProjs_x3f_spec__3___redArg(lean_object* v_name_1580_, lean_object* v_levelParams_1581_, lean_object* v_type_1582_, lean_object* v_value_1583_, lean_object* v_hints_1584_, lean_object* v___y_1585_){
_start:
{
lean_object* v___x_1587_; uint8_t v___y_1589_; lean_object* v_env_1597_; uint8_t v___x_1598_; 
v___x_1587_ = lean_st_ref_get(v___y_1585_);
v_env_1597_ = lean_ctor_get(v___x_1587_, 0);
lean_inc_ref_n(v_env_1597_, 2);
lean_dec(v___x_1587_);
v___x_1598_ = l_Lean_Environment_hasUnsafe(v_env_1597_, v_type_1582_);
if (v___x_1598_ == 0)
{
uint8_t v___x_1599_; 
v___x_1599_ = l_Lean_Environment_hasUnsafe(v_env_1597_, v_value_1583_);
if (v___x_1599_ == 0)
{
uint8_t v___x_1600_; 
v___x_1600_ = 1;
v___y_1589_ = v___x_1600_;
goto v___jp_1588_;
}
else
{
goto v___jp_1595_;
}
}
else
{
lean_dec_ref(v_env_1597_);
goto v___jp_1595_;
}
v___jp_1588_:
{
lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; uint8_t v_tag_1594_; 
lean_inc(v_name_1580_);
v___x_1590_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1590_, 0, v_name_1580_);
lean_ctor_set(v___x_1590_, 1, v_levelParams_1581_);
lean_ctor_set(v___x_1590_, 2, v_type_1582_);
v___x_1591_ = lean_box(0);
v___x_1592_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1592_, 0, v_name_1580_);
lean_ctor_set(v___x_1592_, 1, v___x_1591_);
v___x_1593_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1593_, 0, v___x_1590_);
lean_ctor_set(v___x_1593_, 1, v_value_1583_);
lean_ctor_set(v___x_1593_, 2, v_hints_1584_);
lean_ctor_set(v___x_1593_, 3, v___x_1592_);
lean_ctor_set_uint8(v___x_1593_, sizeof(void*)*4, v___y_1589_);
v_tag_1594_ = 0;
struct lean_results_1 _res = {v___x_1593_, v_tag_1594_};
return _res;
}
v___jp_1595_:
{
uint8_t v___x_1596_; 
v___x_1596_ = 0;
v___y_1589_ = v___x_1596_;
goto v___jp_1588_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnViaProjs_x3f_spec__3___redArg___boxed(lean_object* v_name_1601_, lean_object* v_levelParams_1602_, lean_object* v_type_1603_, lean_object* v_value_1604_, lean_object* v_hints_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_){
_start:
{
lean_object* v_res_1608_; 
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnViaProjs_x3f_spec__3___redArg(v_name_1601_, v_levelParams_1602_, v_type_1603_, v_value_1604_, v_hints_1605_, v___y_1606_);
v_res_1608_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1608_, 0, _res.v0);
}
lean_dec(v___y_1606_);
return v_res_1608_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnViaProjs_x3f_spec__3(lean_object* v_name_1609_, lean_object* v_levelParams_1610_, lean_object* v_type_1611_, lean_object* v_value_1612_, lean_object* v_hints_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_, lean_object* v___y_1617_){
_start:
{
return l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnViaProjs_x3f_spec__3___redArg(v_name_1609_, v_levelParams_1610_, v_type_1611_, v_value_1612_, v_hints_1613_, v___y_1617_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnViaProjs_x3f_spec__3___boxed(lean_object* v_name_1621_, lean_object* v_levelParams_1622_, lean_object* v_type_1623_, lean_object* v_value_1624_, lean_object* v_hints_1625_, lean_object* v___y_1626_, lean_object* v___y_1627_, lean_object* v___y_1628_, lean_object* v___y_1629_, lean_object* v___y_1630_){
_start:
{
lean_object* v_res_1631_; 
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnViaProjs_x3f_spec__3(v_name_1621_, v_levelParams_1622_, v_type_1623_, v_value_1624_, v_hints_1625_, v___y_1626_, v___y_1627_, v___y_1628_, v___y_1629_);
v_res_1631_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1631_, 0, _res.v0);
}
lean_dec(v___y_1629_);
lean_dec_ref(v___y_1628_);
lean_dec(v___y_1627_);
lean_dec_ref(v___y_1626_);
return v_res_1631_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnViaProjs_x3f_spec__4___redArg(lean_object* v_type_1632_, lean_object* v_maxFVars_x3f_1633_, lean_object* v_k_1634_, uint8_t v_cleanupAnnotations_1635_, uint8_t v_whnfType_1636_, lean_object* v___y_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_){
_start:
{
lean_object* v___f_1642_; lean_object* v___y_1643_; uint8_t v___y_1644_; 
v___f_1642_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1642_, 0, v_k_1634_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_1632_, v_maxFVars_x3f_1633_, v___f_1642_, v_cleanupAnnotations_1635_, v_whnfType_1636_, v___y_1637_, v___y_1638_, v___y_1639_, v___y_1640_);
v___y_1643_ = _res.v0;
v___y_1644_ = _res.v1;
}
if (v___y_1644_ == 0)
{
uint8_t v_tag_1645_; 
v_tag_1645_ = 0;
struct lean_results_1 _res = {v___y_1643_, v_tag_1645_};
return _res;
}
else
{
uint8_t v_tag_1646_; 
v_tag_1646_ = 1;
struct lean_results_1 _res = {v___y_1643_, v_tag_1646_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnViaProjs_x3f_spec__4___redArg___boxed(lean_object* v_type_1647_, lean_object* v_maxFVars_x3f_1648_, lean_object* v_k_1649_, lean_object* v_cleanupAnnotations_1650_, lean_object* v_whnfType_1651_, lean_object* v___y_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_, lean_object* v___y_1655_, lean_object* v___y_1656_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1657_; uint8_t v_whnfType_boxed_1658_; lean_object* v_res_1659_; 
v_cleanupAnnotations_boxed_1657_ = lean_unbox(v_cleanupAnnotations_1650_);
v_whnfType_boxed_1658_ = lean_unbox(v_whnfType_1651_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnViaProjs_x3f_spec__4___redArg(v_type_1647_, v_maxFVars_x3f_1648_, v_k_1649_, v_cleanupAnnotations_boxed_1657_, v_whnfType_boxed_1658_, v___y_1652_, v___y_1653_, v___y_1654_, v___y_1655_);
v_res_1659_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1659_, 0, _res.v0);
}
lean_dec(v___y_1655_);
lean_dec_ref(v___y_1654_);
lean_dec(v___y_1653_);
lean_dec_ref(v___y_1652_);
return v_res_1659_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnViaProjs_x3f_spec__4(lean_object* v_00_u03b1_1660_, lean_object* v_type_1661_, lean_object* v_maxFVars_x3f_1662_, lean_object* v_k_1663_, uint8_t v_cleanupAnnotations_1664_, uint8_t v_whnfType_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_){
_start:
{
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnViaProjs_x3f_spec__4___redArg(v_type_1661_, v_maxFVars_x3f_1662_, v_k_1663_, v_cleanupAnnotations_1664_, v_whnfType_1665_, v___y_1666_, v___y_1667_, v___y_1668_, v___y_1669_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnViaProjs_x3f_spec__4___boxed(lean_object* v_00_u03b1_1673_, lean_object* v_type_1674_, lean_object* v_maxFVars_x3f_1675_, lean_object* v_k_1676_, lean_object* v_cleanupAnnotations_1677_, lean_object* v_whnfType_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1684_; uint8_t v_whnfType_boxed_1685_; lean_object* v_res_1686_; 
v_cleanupAnnotations_boxed_1684_ = lean_unbox(v_cleanupAnnotations_1677_);
v_whnfType_boxed_1685_ = lean_unbox(v_whnfType_1678_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnViaProjs_x3f_spec__4(v_00_u03b1_1673_, v_type_1674_, v_maxFVars_x3f_1675_, v_k_1676_, v_cleanupAnnotations_boxed_1684_, v_whnfType_boxed_1685_, v___y_1679_, v___y_1680_, v___y_1681_, v___y_1682_);
v_res_1686_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1686_, 0, _res.v0);
}
lean_dec(v___y_1682_);
lean_dec_ref(v___y_1681_);
lean_dec(v___y_1680_);
lean_dec_ref(v___y_1679_);
return v_res_1686_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_mkCasesOnViaProjs_x3f_spec__5___redArg(lean_object* v_lctx_1687_, lean_object* v_localInsts_1688_, lean_object* v_x_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_){
_start:
{
lean_object* v___y_1695_; uint8_t v___y_1696_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_box(0), v_lctx_1687_, v_localInsts_1688_, v_x_1689_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_);
v___y_1695_ = _res.v0;
v___y_1696_ = _res.v1;
}
if (v___y_1696_ == 0)
{
uint8_t v_tag_1697_; 
v_tag_1697_ = 0;
struct lean_results_1 _res = {v___y_1695_, v_tag_1697_};
return _res;
}
else
{
uint8_t v_tag_1698_; 
v_tag_1698_ = 1;
struct lean_results_1 _res = {v___y_1695_, v_tag_1698_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_mkCasesOnViaProjs_x3f_spec__5___redArg___boxed(lean_object* v_lctx_1699_, lean_object* v_localInsts_1700_, lean_object* v_x_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_){
_start:
{
lean_object* v_res_1707_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00Lean_mkCasesOnViaProjs_x3f_spec__5___redArg(v_lctx_1699_, v_localInsts_1700_, v_x_1701_, v___y_1702_, v___y_1703_, v___y_1704_, v___y_1705_);
v_res_1707_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1707_, 0, _res.v0);
}
lean_dec(v___y_1705_);
lean_dec_ref(v___y_1704_);
lean_dec(v___y_1703_);
lean_dec_ref(v___y_1702_);
return v_res_1707_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_mkCasesOnViaProjs_x3f_spec__5(lean_object* v_00_u03b1_1708_, lean_object* v_lctx_1709_, lean_object* v_localInsts_1710_, lean_object* v_x_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_){
_start:
{
return l_Lean_Meta_withLCtx___at___00Lean_mkCasesOnViaProjs_x3f_spec__5___redArg(v_lctx_1709_, v_localInsts_1710_, v_x_1711_, v___y_1712_, v___y_1713_, v___y_1714_, v___y_1715_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_mkCasesOnViaProjs_x3f_spec__5___boxed(lean_object* v_00_u03b1_1719_, lean_object* v_lctx_1720_, lean_object* v_localInsts_1721_, lean_object* v_x_1722_, lean_object* v___y_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_){
_start:
{
lean_object* v_res_1728_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00Lean_mkCasesOnViaProjs_x3f_spec__5(v_00_u03b1_1719_, v_lctx_1720_, v_localInsts_1721_, v_x_1722_, v___y_1723_, v___y_1724_, v___y_1725_, v___y_1726_);
v_res_1728_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1728_, 0, _res.v0);
}
lean_dec(v___y_1726_);
lean_dec_ref(v___y_1725_);
lean_dec(v___y_1724_);
lean_dec_ref(v___y_1723_);
return v_res_1728_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_mkCasesOnViaProjs_x3f_spec__2(lean_object* v_declName_1729_, lean_object* v_major_1730_, size_t v_sz_1731_, size_t v_i_1732_, lean_object* v_bs_1733_){
_start:
{
uint8_t v___x_1734_; 
v___x_1734_ = lean_usize_dec_lt(v_i_1732_, v_sz_1731_);
if (v___x_1734_ == 0)
{
lean_dec_ref(v_major_1730_);
lean_dec(v_declName_1729_);
return v_bs_1733_;
}
else
{
lean_object* v_v_1735_; lean_object* v___x_1736_; lean_object* v_bs_x27_1737_; lean_object* v___x_1738_; size_t v___x_1739_; size_t v___x_1740_; lean_object* v___x_1741_; 
v_v_1735_ = lean_array_uget(v_bs_1733_, v_i_1732_);
v___x_1736_ = lean_unsigned_to_nat(0u);
v_bs_x27_1737_ = lean_array_uset(v_bs_1733_, v_i_1732_, v___x_1736_);
lean_inc_ref(v_major_1730_);
lean_inc(v_declName_1729_);
v___x_1738_ = l_Lean_Expr_proj___override(v_declName_1729_, v_v_1735_, v_major_1730_);
v___x_1739_ = ((size_t)1ULL);
v___x_1740_ = lean_usize_add(v_i_1732_, v___x_1739_);
v___x_1741_ = lean_array_uset(v_bs_x27_1737_, v_i_1732_, v___x_1738_);
v_i_1732_ = v___x_1740_;
v_bs_1733_ = v___x_1741_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_mkCasesOnViaProjs_x3f_spec__2___boxed(lean_object* v_declName_1743_, lean_object* v_major_1744_, lean_object* v_sz_1745_, lean_object* v_i_1746_, lean_object* v_bs_1747_){
_start:
{
size_t v_sz_boxed_1748_; size_t v_i_boxed_1749_; lean_object* v_res_1750_; 
v_sz_boxed_1748_ = lean_unbox_usize(v_sz_1745_);
lean_dec(v_sz_1745_);
v_i_boxed_1749_ = lean_unbox_usize(v_i_1746_);
lean_dec(v_i_1746_);
v_res_1750_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_mkCasesOnViaProjs_x3f_spec__2(v_declName_1743_, v_major_1744_, v_sz_boxed_1748_, v_i_boxed_1749_, v_bs_1747_);
return v_res_1750_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnViaProjs_x3f___lam__0(lean_object* v_a_1751_, lean_object* v_declName_1752_, lean_object* v___x_1753_, lean_object* v___x_1754_, lean_object* v___x_1755_, uint8_t v_a_1756_, lean_object* v_levelParams_1757_, lean_object* v_major_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_){
_start:
{
lean_object* v_numFields_1764_; lean_object* v___x_1765_; size_t v_sz_1766_; size_t v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; uint8_t v___x_1776_; uint8_t v___x_1777_; lean_object* v___y_1778_; uint8_t v___y_1779_; 
v_numFields_1764_ = lean_ctor_get(v_a_1751_, 4);
lean_inc(v_numFields_1764_);
lean_dec_ref(v_a_1751_);
v___x_1765_ = l_Array_range(v_numFields_1764_);
v_sz_1766_ = lean_array_size(v___x_1765_);
v___x_1767_ = ((size_t)0ULL);
lean_inc_ref_n(v_major_1758_, 2);
lean_inc(v_declName_1752_);
v___x_1768_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_mkCasesOnViaProjs_x3f_spec__2(v_declName_1752_, v_major_1758_, v_sz_1766_, v___x_1767_, v___x_1765_);
v___x_1769_ = lean_unsigned_to_nat(3u);
v___x_1770_ = lean_mk_empty_array_with_capacity(v___x_1769_);
lean_inc_ref(v___x_1753_);
v___x_1771_ = lean_array_push(v___x_1770_, v___x_1753_);
v___x_1772_ = lean_array_push(v___x_1771_, v_major_1758_);
lean_inc_ref(v___x_1754_);
v___x_1773_ = lean_array_push(v___x_1772_, v___x_1754_);
v___x_1774_ = l_Array_append___redArg(v___x_1755_, v___x_1773_);
lean_dec_ref(v___x_1773_);
v___x_1775_ = l_Lean_Expr_app___override(v___x_1753_, v_major_1758_);
v___x_1776_ = 0;
v___x_1777_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_1774_, v___x_1775_, v___x_1776_, v_a_1756_, v_a_1756_, v___x_1777_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_);
v___y_1778_ = _res.v0;
v___y_1779_ = _res.v1;
}
if (v___y_1779_ == 0)
{
lean_object* v___x_1780_; lean_object* v___y_1781_; uint8_t v___y_1782_; 
v___x_1780_ = l_Lean_mkAppN(v___x_1754_, v___x_1768_);
lean_dec_ref(v___x_1768_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_1774_, v___x_1780_, v___x_1776_, v_a_1756_, v___x_1776_, v_a_1756_, v___x_1777_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_);
v___y_1781_ = _res.v0;
v___y_1782_ = _res.v1;
}
lean_dec_ref(v___x_1774_);
if (v___y_1782_ == 0)
{
lean_object* v___x_1783_; lean_object* v___x_1784_; lean_object* v___y_1785_; uint8_t v___y_1786_; lean_object* v___x_1787_; uint8_t v_tag_1788_; 
v___x_1783_ = l_Lean_mkCasesOnName(v_declName_1752_);
v___x_1784_ = lean_box(1);
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnViaProjs_x3f_spec__3___redArg(v___x_1783_, v_levelParams_1757_, v___y_1778_, v___y_1781_, v___x_1784_, v___y_1762_);
v___y_1785_ = _res.v0;
v___y_1786_ = _res.v1;
}
v___x_1787_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1787_, 0, v___y_1785_);
v_tag_1788_ = 0;
struct lean_results_1 _res = {v___x_1787_, v_tag_1788_};
return _res;
}
else
{
uint8_t v_tag_1789_; 
lean_dec(v___y_1778_);
lean_dec(v_levelParams_1757_);
lean_dec(v_declName_1752_);
v_tag_1789_ = 1;
struct lean_results_1 _res = {v___y_1781_, v_tag_1789_};
return _res;
}
}
else
{
uint8_t v_tag_1790_; 
lean_dec_ref(v___x_1774_);
lean_dec_ref(v___x_1768_);
lean_dec(v_levelParams_1757_);
lean_dec_ref(v___x_1754_);
lean_dec(v_declName_1752_);
v_tag_1790_ = 1;
struct lean_results_1 _res = {v___y_1778_, v_tag_1790_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnViaProjs_x3f___lam__0___boxed(lean_object* v_a_1791_, lean_object* v_declName_1792_, lean_object* v___x_1793_, lean_object* v___x_1794_, lean_object* v___x_1795_, lean_object* v_a_1796_, lean_object* v_levelParams_1797_, lean_object* v_major_1798_, lean_object* v___y_1799_, lean_object* v___y_1800_, lean_object* v___y_1801_, lean_object* v___y_1802_, lean_object* v___y_1803_){
_start:
{
uint8_t v_a_2980__boxed_1804_; lean_object* v_res_1805_; 
v_a_2980__boxed_1804_ = lean_unbox(v_a_1796_);
{
struct lean_results_1 _res = l_Lean_mkCasesOnViaProjs_x3f___lam__0(v_a_1791_, v_declName_1792_, v___x_1793_, v___x_1794_, v___x_1795_, v_a_2980__boxed_1804_, v_levelParams_1797_, v_major_1798_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_);
v_res_1805_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1805_, 0, _res.v0);
}
lean_dec(v___y_1802_);
lean_dec_ref(v___y_1801_);
lean_dec(v___y_1800_);
lean_dec_ref(v___y_1799_);
return v_res_1805_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnViaProjs_x3f___lam__1(lean_object* v___x_1806_, lean_object* v_numParams_1807_, lean_object* v___x_1808_, lean_object* v_a_1809_, lean_object* v_declName_1810_, uint8_t v_a_1811_, lean_object* v_levelParams_1812_, lean_object* v_xs_1813_, lean_object* v_majorType_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_, lean_object* v___y_1817_, lean_object* v___y_1818_){
_start:
{
if (lean_ptr_tag(v_majorType_1814_) == 7)
{
lean_object* v_binderName_1820_; lean_object* v_binderType_1821_; uint8_t v_binderInfo_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___f_1829_; uint8_t v___x_1830_; 
v_binderName_1820_ = lean_ctor_get(v_majorType_1814_, 0);
lean_inc(v_binderName_1820_);
v_binderType_1821_ = lean_ctor_get(v_majorType_1814_, 1);
lean_inc_ref(v_binderType_1821_);
v_binderInfo_1822_ = lean_ctor_get_uint8(v_majorType_1814_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_majorType_1814_, 3);
lean_inc(v_numParams_1807_);
v___x_1823_ = l_Array_extract___redArg(v_xs_1813_, v___x_1806_, v_numParams_1807_);
v___x_1824_ = lean_array_get_borrowed(v___x_1808_, v_xs_1813_, v_numParams_1807_);
v___x_1825_ = lean_unsigned_to_nat(1u);
v___x_1826_ = lean_nat_add(v_numParams_1807_, v___x_1825_);
lean_dec(v_numParams_1807_);
v___x_1827_ = lean_array_get_borrowed(v___x_1808_, v_xs_1813_, v___x_1826_);
lean_dec(v___x_1826_);
v___x_1828_ = lean_box(v_a_1811_);
lean_inc(v___x_1827_);
lean_inc(v___x_1824_);
v___f_1829_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnViaProjs_x3f___lam__0___boxed), 13, 7);
lean_closure_set(v___f_1829_, 0, v_a_1809_);
lean_closure_set(v___f_1829_, 1, v_declName_1810_);
lean_closure_set(v___f_1829_, 2, v___x_1824_);
lean_closure_set(v___f_1829_, 3, v___x_1827_);
lean_closure_set(v___f_1829_, 4, v___x_1823_);
lean_closure_set(v___f_1829_, 5, v___x_1828_);
lean_closure_set(v___f_1829_, 6, v_levelParams_1812_);
v___x_1830_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg(v_binderName_1820_, v_binderInfo_1822_, v_binderType_1821_, v___f_1829_, v___x_1830_, v___y_1815_, v___y_1816_, v___y_1817_, v___y_1818_);
}
else
{
lean_object* v___x_1833_; uint8_t v_tag_1834_; 
lean_dec_ref(v_majorType_1814_);
lean_dec(v_levelParams_1812_);
lean_dec(v_declName_1810_);
lean_dec_ref(v_a_1809_);
lean_dec(v_numParams_1807_);
lean_dec(v___x_1806_);
v___x_1833_ = lean_box(0);
v_tag_1834_ = 0;
struct lean_results_1 _res = {v___x_1833_, v_tag_1834_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnViaProjs_x3f___lam__1___boxed(lean_object* v___x_1835_, lean_object* v_numParams_1836_, lean_object* v___x_1837_, lean_object* v_a_1838_, lean_object* v_declName_1839_, lean_object* v_a_1840_, lean_object* v_levelParams_1841_, lean_object* v_xs_1842_, lean_object* v_majorType_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_){
_start:
{
uint8_t v_a_3062__boxed_1849_; lean_object* v_res_1850_; 
v_a_3062__boxed_1849_ = lean_unbox(v_a_1840_);
{
struct lean_results_1 _res = l_Lean_mkCasesOnViaProjs_x3f___lam__1(v___x_1835_, v_numParams_1836_, v___x_1837_, v_a_1838_, v_declName_1839_, v_a_3062__boxed_1849_, v_levelParams_1841_, v_xs_1842_, v_majorType_1843_, v___y_1844_, v___y_1845_, v___y_1846_, v___y_1847_);
v_res_1850_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1850_, 0, _res.v0);
}
lean_dec(v___y_1847_);
lean_dec_ref(v___y_1846_);
lean_dec(v___y_1845_);
lean_dec_ref(v___y_1844_);
lean_dec_ref(v_xs_1842_);
lean_dec_ref(v___x_1837_);
return v_res_1850_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1_spec__1(lean_object* v_msg_1851_, lean_object* v___y_1852_, lean_object* v___y_1853_, lean_object* v___y_1854_, lean_object* v___y_1855_){
_start:
{
lean_object* v___x_1857_; lean_object* v_toApplicative_1858_; lean_object* v_toFunctor_1859_; lean_object* v_toSeq_1860_; lean_object* v_toSeqLeft_1861_; lean_object* v_toSeqRight_1862_; lean_object* v___f_1863_; lean_object* v___f_1864_; lean_object* v___f_1865_; lean_object* v___f_1866_; lean_object* v___x_1867_; lean_object* v___f_1868_; lean_object* v___f_1869_; lean_object* v___f_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; lean_object* v_toApplicative_1874_; lean_object* v___x_1876_; uint8_t v_isShared_1877_; uint8_t v_isSharedCheck_1905_; 
v___x_1857_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__1, &l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__1_once, _init_l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__1);
v_toApplicative_1858_ = lean_ctor_get(v___x_1857_, 0);
v_toFunctor_1859_ = lean_ctor_get(v_toApplicative_1858_, 0);
v_toSeq_1860_ = lean_ctor_get(v_toApplicative_1858_, 2);
v_toSeqLeft_1861_ = lean_ctor_get(v_toApplicative_1858_, 3);
v_toSeqRight_1862_ = lean_ctor_get(v_toApplicative_1858_, 4);
v___f_1863_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__2));
v___f_1864_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__3));
lean_inc_ref_n(v_toFunctor_1859_, 2);
v___f_1865_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1865_, 0, v_toFunctor_1859_);
v___f_1866_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1866_, 0, v_toFunctor_1859_);
v___x_1867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1867_, 0, v___f_1865_);
lean_ctor_set(v___x_1867_, 1, v___f_1866_);
lean_inc(v_toSeqRight_1862_);
v___f_1868_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1868_, 0, v_toSeqRight_1862_);
lean_inc(v_toSeqLeft_1861_);
v___f_1869_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1869_, 0, v_toSeqLeft_1861_);
lean_inc(v_toSeq_1860_);
v___f_1870_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1870_, 0, v_toSeq_1860_);
v___x_1871_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1871_, 0, v___x_1867_);
lean_ctor_set(v___x_1871_, 1, v___f_1863_);
lean_ctor_set(v___x_1871_, 2, v___f_1870_);
lean_ctor_set(v___x_1871_, 3, v___f_1869_);
lean_ctor_set(v___x_1871_, 4, v___f_1868_);
v___x_1872_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1872_, 0, v___x_1871_);
lean_ctor_set(v___x_1872_, 1, v___f_1864_);
v___x_1873_ = l_StateRefT_x27_instMonad___redArg(v___x_1872_);
v_toApplicative_1874_ = lean_ctor_get(v___x_1873_, 0);
v_isSharedCheck_1905_ = !lean_is_exclusive(v___x_1873_);
if (v_isSharedCheck_1905_ == 0)
{
lean_object* v_unused_1906_; 
v_unused_1906_ = lean_ctor_get(v___x_1873_, 1);
lean_dec(v_unused_1906_);
v___x_1876_ = v___x_1873_;
v_isShared_1877_ = v_isSharedCheck_1905_;
goto v_resetjp_1875_;
}
else
{
lean_inc(v_toApplicative_1874_);
lean_dec(v___x_1873_);
v___x_1876_ = lean_box(0);
v_isShared_1877_ = v_isSharedCheck_1905_;
goto v_resetjp_1875_;
}
v_resetjp_1875_:
{
lean_object* v_toFunctor_1878_; lean_object* v_toSeq_1879_; lean_object* v_toSeqLeft_1880_; lean_object* v_toSeqRight_1881_; lean_object* v___x_1883_; uint8_t v_isShared_1884_; uint8_t v_isSharedCheck_1903_; 
v_toFunctor_1878_ = lean_ctor_get(v_toApplicative_1874_, 0);
v_toSeq_1879_ = lean_ctor_get(v_toApplicative_1874_, 2);
v_toSeqLeft_1880_ = lean_ctor_get(v_toApplicative_1874_, 3);
v_toSeqRight_1881_ = lean_ctor_get(v_toApplicative_1874_, 4);
v_isSharedCheck_1903_ = !lean_is_exclusive(v_toApplicative_1874_);
if (v_isSharedCheck_1903_ == 0)
{
lean_object* v_unused_1904_; 
v_unused_1904_ = lean_ctor_get(v_toApplicative_1874_, 1);
lean_dec(v_unused_1904_);
v___x_1883_ = v_toApplicative_1874_;
v_isShared_1884_ = v_isSharedCheck_1903_;
goto v_resetjp_1882_;
}
else
{
lean_inc(v_toSeqRight_1881_);
lean_inc(v_toSeqLeft_1880_);
lean_inc(v_toSeq_1879_);
lean_inc(v_toFunctor_1878_);
lean_dec(v_toApplicative_1874_);
v___x_1883_ = lean_box(0);
v_isShared_1884_ = v_isSharedCheck_1903_;
goto v_resetjp_1882_;
}
v_resetjp_1882_:
{
lean_object* v___f_1885_; lean_object* v___f_1886_; lean_object* v___f_1887_; lean_object* v___f_1888_; lean_object* v___x_1889_; lean_object* v___f_1890_; lean_object* v___f_1891_; lean_object* v___f_1892_; lean_object* v___x_1894_; 
v___f_1885_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__4));
v___f_1886_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__5));
lean_inc_ref(v_toFunctor_1878_);
v___f_1887_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1887_, 0, v_toFunctor_1878_);
v___f_1888_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1888_, 0, v_toFunctor_1878_);
v___x_1889_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1889_, 0, v___f_1887_);
lean_ctor_set(v___x_1889_, 1, v___f_1888_);
v___f_1890_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1890_, 0, v_toSeqRight_1881_);
v___f_1891_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1891_, 0, v_toSeqLeft_1880_);
v___f_1892_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1892_, 0, v_toSeq_1879_);
if (v_isShared_1884_ == 0)
{
lean_ctor_set(v___x_1883_, 4, v___f_1890_);
lean_ctor_set(v___x_1883_, 3, v___f_1891_);
lean_ctor_set(v___x_1883_, 2, v___f_1892_);
lean_ctor_set(v___x_1883_, 1, v___f_1885_);
lean_ctor_set(v___x_1883_, 0, v___x_1889_);
v___x_1894_ = v___x_1883_;
goto v_reusejp_1893_;
}
else
{
lean_object* v_reuseFailAlloc_1902_; 
v_reuseFailAlloc_1902_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1902_, 0, v___x_1889_);
lean_ctor_set(v_reuseFailAlloc_1902_, 1, v___f_1885_);
lean_ctor_set(v_reuseFailAlloc_1902_, 2, v___f_1892_);
lean_ctor_set(v_reuseFailAlloc_1902_, 3, v___f_1891_);
lean_ctor_set(v_reuseFailAlloc_1902_, 4, v___f_1890_);
v___x_1894_ = v_reuseFailAlloc_1902_;
goto v_reusejp_1893_;
}
v_reusejp_1893_:
{
lean_object* v___x_1896_; 
if (v_isShared_1877_ == 0)
{
lean_ctor_set(v___x_1876_, 1, v___f_1886_);
lean_ctor_set(v___x_1876_, 0, v___x_1894_);
v___x_1896_ = v___x_1876_;
goto v_reusejp_1895_;
}
else
{
lean_object* v_reuseFailAlloc_1901_; 
v_reuseFailAlloc_1901_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1901_, 0, v___x_1894_);
lean_ctor_set(v_reuseFailAlloc_1901_, 1, v___f_1886_);
v___x_1896_ = v_reuseFailAlloc_1901_;
goto v_reusejp_1895_;
}
v_reusejp_1895_:
{
lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_2670__overap_1899_; lean_object* v___x_1900_; 
v___x_1897_ = lean_box(0);
v___x_1898_ = l_instInhabitedOfMonad___redArg(v___x_1896_, v___x_1897_);
v___x_2670__overap_1899_ = lean_panic_fn_borrowed(v___x_1898_, v_msg_1851_);
lean_dec(v___x_1898_);
lean_inc(v___y_1855_);
lean_inc_ref(v___y_1854_);
lean_inc(v___y_1853_);
lean_inc_ref(v___y_1852_);
v___x_1900_ = lean_apply_5(v___x_2670__overap_1899_, v___y_1852_, v___y_1853_, v___y_1854_, v___y_1855_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1900_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1900_);
lean_dec_ref(v___x_1900_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1_spec__1___boxed(lean_object* v_msg_1907_, lean_object* v___y_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_){
_start:
{
lean_object* v_res_1913_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1_spec__1(v_msg_1907_, v___y_1908_, v___y_1909_, v___y_1910_, v___y_1911_);
v_res_1913_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1913_, 0, _res.v0);
}
lean_dec(v___y_1911_);
lean_dec_ref(v___y_1910_);
lean_dec(v___y_1909_);
lean_dec_ref(v___y_1908_);
return v_res_1913_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__1(void){
_start:
{
lean_object* v___x_1915_; lean_object* v___x_1916_; 
v___x_1915_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__0));
v___x_1916_ = l_Lean_stringToMessageData(v___x_1915_);
return v___x_1916_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__3(void){
_start:
{
lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; 
v___x_1918_ = ((lean_object*)(l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__6));
v___x_1919_ = lean_unsigned_to_nat(11u);
v___x_1920_ = lean_unsigned_to_nat(122u);
v___x_1921_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__2));
v___x_1922_ = ((lean_object*)(l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__4));
v___x_1923_ = l_mkPanicMessageWithDecl(v___x_1922_, v___x_1921_, v___x_1920_, v___x_1919_, v___x_1918_);
return v___x_1923_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1(lean_object* v_constName_1924_, lean_object* v___y_1925_, lean_object* v___y_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_){
_start:
{
lean_object* v___x_1939_; lean_object* v_env_1940_; uint8_t v___x_1941_; lean_object* v___x_1942_; 
v___x_1939_ = lean_st_ref_get(v___y_1928_);
v_env_1940_ = lean_ctor_get(v___x_1939_, 0);
lean_inc_ref(v_env_1940_);
lean_dec(v___x_1939_);
v___x_1941_ = 0;
v___x_1942_ = l_Lean_Environment_findAsync_x3f(v_env_1940_, v_constName_1924_, v___x_1941_);
lean_dec_ref(v_env_1940_);
if (lean_obj_tag(v___x_1942_) == 1)
{
lean_object* v_val_1943_; uint8_t v_kind_1944_; 
v_val_1943_ = lean_ctor_get(v___x_1942_, 0);
lean_inc(v_val_1943_);
lean_dec_ref_known(v___x_1942_, 1);
v_kind_1944_ = lean_ctor_get_uint8(v_val_1943_, sizeof(void*)*3);
if (v_kind_1944_ == 6)
{
lean_object* v___x_1945_; 
v___x_1945_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_1943_);
if (lean_ptr_tag(v___x_1945_) == 6)
{
lean_object* v_val_1946_; uint8_t v_tag_1947_; 
lean_dec(v_constName_1924_);
v_val_1946_ = lean_ctor_get(v___x_1945_, 0);
lean_inc_ref(v_val_1946_);
lean_dec_ref_known(v___x_1945_, 1);
v_tag_1947_ = 0;
struct lean_results_1 _res = {v_val_1946_, v_tag_1947_};
return _res;
}
else
{
lean_object* v___x_1948_; lean_object* v___y_1949_; uint8_t v___y_1950_; 
lean_dec_ref(v___x_1945_);
v___x_1948_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__3, &l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__3_once, _init_l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__3);
{
struct lean_results_1 _res = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1_spec__1(v___x_1948_, v___y_1925_, v___y_1926_, v___y_1927_, v___y_1928_);
v___y_1949_ = _res.v0;
v___y_1950_ = _res.v1;
}
if (v___y_1950_ == 0)
{
if (!lean_is_scalar(v___y_1949_))
{
lean_object* v_val_1951_; uint8_t v_tag_1952_; 
lean_dec(v_constName_1924_);
v_val_1951_ = lean_ctor_get(v___y_1949_, 0);
lean_inc(v_val_1951_);
lean_dec_ref_known(v___y_1949_, 1);
v_tag_1952_ = 0;
struct lean_results_1 _res = {v_val_1951_, v_tag_1952_};
return _res;
}
else
{
goto v___jp_1930_;
}
}
else
{
uint8_t v_tag_1953_; 
lean_dec(v_constName_1924_);
v_tag_1953_ = 1;
struct lean_results_1 _res = {v___y_1949_, v_tag_1953_};
return _res;
}
}
}
else
{
lean_dec(v_val_1943_);
goto v___jp_1930_;
}
}
else
{
lean_dec(v___x_1942_);
goto v___jp_1930_;
}
v___jp_1930_:
{
lean_object* v___x_1931_; uint8_t v___x_1932_; lean_object* v___x_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; 
v___x_1931_ = lean_obj_once(&l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__1, &l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__1_once, _init_l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__1);
v___x_1932_ = 0;
v___x_1933_ = l_Lean_MessageData_ofConstName(v_constName_1924_, v___x_1932_);
v___x_1934_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1934_, 0, v___x_1931_);
lean_ctor_set(v___x_1934_, 1, v___x_1933_);
v___x_1935_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__1, &l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__1_once, _init_l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__1);
v___x_1936_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1936_, 0, v___x_1934_);
lean_ctor_set(v___x_1936_, 1, v___x_1935_);
return l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0___redArg(v___x_1936_, v___y_1925_, v___y_1926_, v___y_1927_, v___y_1928_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___boxed(lean_object* v_constName_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_, lean_object* v___y_1958_, lean_object* v___y_1959_){
_start:
{
lean_object* v_res_1960_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1(v_constName_1954_, v___y_1955_, v___y_1956_, v___y_1957_, v___y_1958_);
v_res_1960_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1960_, 0, _res.v0);
}
lean_dec(v___y_1958_);
lean_dec_ref(v___y_1957_);
lean_dec(v___y_1956_);
lean_dec_ref(v___y_1955_);
return v_res_1960_;
}
}
static lean_object* _init_l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1962_; lean_object* v___x_1963_; 
v___x_1962_ = ((lean_object*)(l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0___closed__0));
v___x_1963_ = l_Lean_stringToMessageData(v___x_1962_);
return v___x_1963_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0(lean_object* v_constName_1964_, lean_object* v___y_1965_, lean_object* v___y_1966_, lean_object* v___y_1967_, lean_object* v___y_1968_){
_start:
{
lean_object* v___x_1970_; lean_object* v_env_1971_; lean_object* v___x_1972_; 
v___x_1970_ = lean_st_ref_get(v___y_1968_);
v_env_1971_ = lean_ctor_get(v___x_1970_, 0);
lean_inc_ref(v_env_1971_);
lean_dec(v___x_1970_);
v___x_1972_ = l_Lean_isInductiveCore_x3f(v_env_1971_, v_constName_1964_);
lean_dec_ref(v_env_1971_);
if (!lean_is_scalar(v___x_1972_))
{
lean_object* v_val_1981_; uint8_t v_tag_1982_; 
lean_dec(v_constName_1964_);
v_val_1981_ = lean_ctor_get(v___x_1972_, 0);
lean_inc(v_val_1981_);
lean_dec_ref_known(v___x_1972_, 1);
v_tag_1982_ = 0;
struct lean_results_1 _res = {v_val_1981_, v_tag_1982_};
return _res;
}
else
{
lean_object* v___x_1973_; uint8_t v___x_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; 
v___x_1973_ = lean_obj_once(&l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__1, &l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__1_once, _init_l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__1);
v___x_1974_ = 0;
v___x_1975_ = l_Lean_MessageData_ofConstName(v_constName_1964_, v___x_1974_);
v___x_1976_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1976_, 0, v___x_1973_);
lean_ctor_set(v___x_1976_, 1, v___x_1975_);
v___x_1977_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0___closed__1, &l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0___closed__1_once, _init_l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0___closed__1);
v___x_1978_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1978_, 0, v___x_1976_);
lean_ctor_set(v___x_1978_, 1, v___x_1977_);
return l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0___redArg(v___x_1978_, v___y_1965_, v___y_1966_, v___y_1967_, v___y_1968_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0___boxed(lean_object* v_constName_1983_, lean_object* v___y_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_, lean_object* v___y_1988_){
_start:
{
lean_object* v_res_1989_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0(v_constName_1983_, v___y_1984_, v___y_1985_, v___y_1986_, v___y_1987_);
v_res_1989_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1989_, 0, _res.v0);
}
lean_dec(v___y_1987_);
lean_dec_ref(v___y_1986_);
lean_dec(v___y_1985_);
lean_dec_ref(v___y_1984_);
return v_res_1989_;
}
}
static lean_object* _init_l_Lean_mkCasesOnViaProjs_x3f___closed__0(void){
_start:
{
lean_object* v___x_1990_; lean_object* v___x_1991_; 
v___x_1990_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0);
v___x_1991_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1991_, 0, v___x_1990_);
return v___x_1991_;
}
}
static lean_object* _init_l_Lean_mkCasesOnViaProjs_x3f___closed__1(void){
_start:
{
lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; 
v___x_1992_ = lean_box(1);
v___x_1993_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__4);
v___x_1994_ = lean_obj_once(&l_Lean_mkCasesOnViaProjs_x3f___closed__0, &l_Lean_mkCasesOnViaProjs_x3f___closed__0_once, _init_l_Lean_mkCasesOnViaProjs_x3f___closed__0);
v___x_1995_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1995_, 0, v___x_1994_);
lean_ctor_set(v___x_1995_, 1, v___x_1993_);
lean_ctor_set(v___x_1995_, 2, v___x_1992_);
return v___x_1995_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnViaProjs_x3f(lean_object* v_declName_1998_, lean_object* v_a_1999_, lean_object* v_a_2000_, lean_object* v_a_2001_, lean_object* v_a_2002_){
_start:
{
lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v___y_2006_; uint8_t v___y_2007_; 
v___x_2004_ = lean_box(0);
v___x_2005_ = l_Lean_instInhabitedExpr;
lean_inc(v_declName_1998_);
{
struct lean_results_1 _res = l_Lean_isCasesOnViaProjs(v_declName_1998_, v_a_1999_, v_a_2000_, v_a_2001_, v_a_2002_);
v___y_2006_ = _res.v0;
v___y_2007_ = _res.v1;
}
if (v___y_2007_ == 0)
{
uint8_t v___x_2008_; 
v___x_2008_ = lean_unbox(v___y_2006_);
if (v___x_2008_ == 0)
{
lean_object* v___x_2009_; uint8_t v_tag_2010_; 
lean_dec(v___y_2006_);
lean_dec(v_declName_1998_);
v___x_2009_ = lean_box(0);
v_tag_2010_ = 0;
struct lean_results_1 _res = {v___x_2009_, v_tag_2010_};
return _res;
}
else
{
lean_object* v___y_2011_; uint8_t v___y_2012_; 
lean_inc(v_declName_1998_);
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0(v_declName_1998_, v_a_1999_, v_a_2000_, v_a_2001_, v_a_2002_);
v___y_2011_ = _res.v0;
v___y_2012_ = _res.v1;
}
if (v___y_2012_ == 0)
{
lean_object* v___x_2013_; lean_object* v___y_2014_; uint8_t v___y_2015_; 
lean_inc(v_declName_1998_);
v___x_2013_ = l_Lean_mkRecName(v_declName_1998_);
{
struct lean_results_1 _res = l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0(v___x_2013_, v_a_1999_, v_a_2000_, v_a_2001_, v_a_2002_);
v___y_2014_ = _res.v0;
v___y_2015_ = _res.v1;
}
if (v___y_2015_ == 0)
{
lean_object* v_numParams_2016_; lean_object* v_ctors_2017_; lean_object* v___x_2018_; lean_object* v___y_2019_; uint8_t v___y_2020_; 
v_numParams_2016_ = lean_ctor_get(v___y_2011_, 1);
lean_inc(v_numParams_2016_);
v_ctors_2017_ = lean_ctor_get(v___y_2011_, 4);
lean_inc(v_ctors_2017_);
lean_dec(v___y_2011_);
v___x_2018_ = l_List_head_x21___redArg(v___x_2004_, v_ctors_2017_);
lean_dec(v_ctors_2017_);
{
struct lean_results_1 _res = l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1(v___x_2018_, v_a_1999_, v_a_2000_, v_a_2001_, v_a_2002_);
v___y_2019_ = _res.v0;
v___y_2020_ = _res.v1;
}
if (v___y_2020_ == 0)
{
lean_object* v___x_2021_; lean_object* v_toConstantVal_2022_; lean_object* v_levelParams_2023_; lean_object* v_type_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; lean_object* v___f_2027_; lean_object* v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; uint8_t v___x_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; 
v___x_2021_ = lean_unsigned_to_nat(0u);
v_toConstantVal_2022_ = lean_ctor_get(v___y_2014_, 0);
lean_inc_ref(v_toConstantVal_2022_);
lean_dec(v___y_2014_);
v_levelParams_2023_ = lean_ctor_get(v_toConstantVal_2022_, 1);
lean_inc(v_levelParams_2023_);
v_type_2024_ = lean_ctor_get(v_toConstantVal_2022_, 2);
lean_inc_ref(v_type_2024_);
lean_dec_ref(v_toConstantVal_2022_);
v___x_2025_ = lean_obj_once(&l_Lean_mkCasesOnViaProjs_x3f___closed__1, &l_Lean_mkCasesOnViaProjs_x3f___closed__1_once, _init_l_Lean_mkCasesOnViaProjs_x3f___closed__1);
v___x_2026_ = ((lean_object*)(l_Lean_mkCasesOnViaProjs_x3f___closed__2));
lean_inc(v_numParams_2016_);
v___f_2027_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnViaProjs_x3f___lam__1___boxed), 14, 7);
lean_closure_set(v___f_2027_, 0, v___x_2021_);
lean_closure_set(v___f_2027_, 1, v_numParams_2016_);
lean_closure_set(v___f_2027_, 2, v___x_2005_);
lean_closure_set(v___f_2027_, 3, v___y_2019_);
lean_closure_set(v___f_2027_, 4, v_declName_1998_);
lean_closure_set(v___f_2027_, 5, v___y_2006_);
lean_closure_set(v___f_2027_, 6, v_levelParams_2023_);
v___x_2028_ = lean_unsigned_to_nat(2u);
v___x_2029_ = lean_nat_add(v_numParams_2016_, v___x_2028_);
lean_dec(v_numParams_2016_);
v___x_2030_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2030_, 0, v___x_2029_);
v___x_2031_ = 0;
v___x_2032_ = lean_box(v___x_2031_);
v___x_2033_ = lean_box(v___x_2031_);
v___x_2034_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnViaProjs_x3f_spec__4___boxed), 11, 6);
lean_closure_set(v___x_2034_, 0, lean_box(0));
lean_closure_set(v___x_2034_, 1, v_type_2024_);
lean_closure_set(v___x_2034_, 2, v___x_2030_);
lean_closure_set(v___x_2034_, 3, v___f_2027_);
lean_closure_set(v___x_2034_, 4, v___x_2032_);
lean_closure_set(v___x_2034_, 5, v___x_2033_);
return l_Lean_Meta_withLCtx___at___00Lean_mkCasesOnViaProjs_x3f_spec__5___redArg(v___x_2025_, v___x_2026_, v___x_2034_, v_a_1999_, v_a_2000_, v_a_2001_, v_a_2002_);
}
else
{
uint8_t v_tag_2037_; 
lean_dec(v_numParams_2016_);
lean_dec(v___y_2014_);
lean_dec(v___y_2006_);
lean_dec(v_declName_1998_);
v_tag_2037_ = 1;
struct lean_results_1 _res = {v___y_2019_, v_tag_2037_};
return _res;
}
}
else
{
uint8_t v_tag_2038_; 
lean_dec(v___y_2011_);
lean_dec(v___y_2006_);
lean_dec(v_declName_1998_);
v_tag_2038_ = 1;
struct lean_results_1 _res = {v___y_2014_, v_tag_2038_};
return _res;
}
}
else
{
uint8_t v_tag_2039_; 
lean_dec(v___y_2006_);
lean_dec(v_declName_1998_);
v_tag_2039_ = 1;
struct lean_results_1 _res = {v___y_2011_, v_tag_2039_};
return _res;
}
}
}
else
{
uint8_t v_tag_2040_; 
lean_dec(v_declName_1998_);
v_tag_2040_ = 1;
struct lean_results_1 _res = {v___y_2006_, v_tag_2040_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnViaProjs_x3f___boxed(lean_object* v_declName_2041_, lean_object* v_a_2042_, lean_object* v_a_2043_, lean_object* v_a_2044_, lean_object* v_a_2045_, lean_object* v_a_2046_){
_start:
{
lean_object* v_res_2047_; 
{
struct lean_results_1 _res = l_Lean_mkCasesOnViaProjs_x3f(v_declName_2041_, v_a_2042_, v_a_2043_, v_a_2044_, v_a_2045_);
v_res_2047_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2047_, 0, _res.v0);
}
lean_dec(v_a_2045_);
lean_dec_ref(v_a_2044_);
lean_dec(v_a_2043_);
lean_dec_ref(v_a_2042_);
return v_res_2047_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_2048_; lean_object* v___x_2049_; 
v___x_2048_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0);
v___x_2049_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2049_, 0, v___x_2048_);
return v___x_2049_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___redArg(){
_start:
{
lean_object* v___x_2051_; 
v___x_2051_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___redArg___closed__0);
return v___x_2051_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___redArg___boxed(lean_object* v___dummy_2052_){
_start:
{
lean_object* v_res_2053_; 
v_res_2053_ = l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___redArg();
return v_res_2053_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___closed__0(void){
_start:
{
lean_object* v___x_2054_; 
v___x_2054_ = l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___redArg();
return v___x_2054_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2(lean_object* v_00_u03b2_2055_){
_start:
{
lean_object* v___x_2056_; 
v___x_2056_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___closed__0);
return v___x_2056_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_2057_; lean_object* v___x_2058_; lean_object* v___x_2059_; 
v___x_2057_ = lean_unsigned_to_nat(32u);
v___x_2058_ = lean_mk_empty_array_with_capacity(v___x_2057_);
v___x_2059_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2059_, 0, v___x_2058_);
return v___x_2059_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg___closed__1(void){
_start:
{
size_t v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; 
v___x_2060_ = ((size_t)5ULL);
v___x_2061_ = lean_unsigned_to_nat(0u);
v___x_2062_ = lean_unsigned_to_nat(32u);
v___x_2063_ = lean_mk_empty_array_with_capacity(v___x_2062_);
v___x_2064_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg___closed__0);
v___x_2065_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2065_, 0, v___x_2064_);
lean_ctor_set(v___x_2065_, 1, v___x_2063_);
lean_ctor_set(v___x_2065_, 2, v___x_2061_);
lean_ctor_set(v___x_2065_, 3, v___x_2061_);
lean_ctor_set_usize(v___x_2065_, 4, v___x_2060_);
return v___x_2065_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg(lean_object* v___y_2066_){
_start:
{
lean_object* v___x_2068_; lean_object* v_traceState_2069_; lean_object* v_traces_2070_; lean_object* v___x_2071_; lean_object* v_traceState_2072_; lean_object* v_env_2073_; lean_object* v_nextMacroScope_2074_; lean_object* v_ngen_2075_; lean_object* v_auxDeclNGen_2076_; lean_object* v_cache_2077_; lean_object* v_recordedDeps_2078_; lean_object* v_messages_2079_; lean_object* v_infoState_2080_; lean_object* v_snapshotTasks_2081_; lean_object* v___x_2083_; uint8_t v_isShared_2084_; uint8_t v_isSharedCheck_2100_; 
v___x_2068_ = lean_st_ref_get(v___y_2066_);
v_traceState_2069_ = lean_ctor_get(v___x_2068_, 4);
lean_inc_ref(v_traceState_2069_);
lean_dec(v___x_2068_);
v_traces_2070_ = lean_ctor_get(v_traceState_2069_, 0);
lean_inc_ref(v_traces_2070_);
lean_dec_ref(v_traceState_2069_);
v___x_2071_ = lean_st_ref_take(v___y_2066_);
v_traceState_2072_ = lean_ctor_get(v___x_2071_, 4);
v_env_2073_ = lean_ctor_get(v___x_2071_, 0);
v_nextMacroScope_2074_ = lean_ctor_get(v___x_2071_, 1);
v_ngen_2075_ = lean_ctor_get(v___x_2071_, 2);
v_auxDeclNGen_2076_ = lean_ctor_get(v___x_2071_, 3);
v_cache_2077_ = lean_ctor_get(v___x_2071_, 5);
v_recordedDeps_2078_ = lean_ctor_get(v___x_2071_, 6);
v_messages_2079_ = lean_ctor_get(v___x_2071_, 7);
v_infoState_2080_ = lean_ctor_get(v___x_2071_, 8);
v_snapshotTasks_2081_ = lean_ctor_get(v___x_2071_, 9);
v_isSharedCheck_2100_ = !lean_is_exclusive(v___x_2071_);
if (v_isSharedCheck_2100_ == 0)
{
v___x_2083_ = v___x_2071_;
v_isShared_2084_ = v_isSharedCheck_2100_;
goto v_resetjp_2082_;
}
else
{
lean_inc(v_snapshotTasks_2081_);
lean_inc(v_infoState_2080_);
lean_inc(v_messages_2079_);
lean_inc(v_recordedDeps_2078_);
lean_inc(v_cache_2077_);
lean_inc(v_traceState_2072_);
lean_inc(v_auxDeclNGen_2076_);
lean_inc(v_ngen_2075_);
lean_inc(v_nextMacroScope_2074_);
lean_inc(v_env_2073_);
lean_dec(v___x_2071_);
v___x_2083_ = lean_box(0);
v_isShared_2084_ = v_isSharedCheck_2100_;
goto v_resetjp_2082_;
}
v_resetjp_2082_:
{
uint64_t v_tid_2085_; lean_object* v___x_2087_; uint8_t v_isShared_2088_; uint8_t v_isSharedCheck_2098_; 
v_tid_2085_ = lean_ctor_get_uint64(v_traceState_2072_, sizeof(void*)*1);
v_isSharedCheck_2098_ = !lean_is_exclusive(v_traceState_2072_);
if (v_isSharedCheck_2098_ == 0)
{
lean_object* v_unused_2099_; 
v_unused_2099_ = lean_ctor_get(v_traceState_2072_, 0);
lean_dec(v_unused_2099_);
v___x_2087_ = v_traceState_2072_;
v_isShared_2088_ = v_isSharedCheck_2098_;
goto v_resetjp_2086_;
}
else
{
lean_dec(v_traceState_2072_);
v___x_2087_ = lean_box(0);
v_isShared_2088_ = v_isSharedCheck_2098_;
goto v_resetjp_2086_;
}
v_resetjp_2086_:
{
lean_object* v___x_2089_; lean_object* v___x_2091_; 
v___x_2089_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg___closed__1);
if (v_isShared_2088_ == 0)
{
lean_ctor_set(v___x_2087_, 0, v___x_2089_);
v___x_2091_ = v___x_2087_;
goto v_reusejp_2090_;
}
else
{
lean_object* v_reuseFailAlloc_2097_; 
v_reuseFailAlloc_2097_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2097_, 0, v___x_2089_);
lean_ctor_set_uint64(v_reuseFailAlloc_2097_, sizeof(void*)*1, v_tid_2085_);
v___x_2091_ = v_reuseFailAlloc_2097_;
goto v_reusejp_2090_;
}
v_reusejp_2090_:
{
lean_object* v___x_2093_; 
if (v_isShared_2084_ == 0)
{
lean_ctor_set(v___x_2083_, 4, v___x_2091_);
v___x_2093_ = v___x_2083_;
goto v_reusejp_2092_;
}
else
{
lean_object* v_reuseFailAlloc_2096_; 
v_reuseFailAlloc_2096_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2096_, 0, v_env_2073_);
lean_ctor_set(v_reuseFailAlloc_2096_, 1, v_nextMacroScope_2074_);
lean_ctor_set(v_reuseFailAlloc_2096_, 2, v_ngen_2075_);
lean_ctor_set(v_reuseFailAlloc_2096_, 3, v_auxDeclNGen_2076_);
lean_ctor_set(v_reuseFailAlloc_2096_, 4, v___x_2091_);
lean_ctor_set(v_reuseFailAlloc_2096_, 5, v_cache_2077_);
lean_ctor_set(v_reuseFailAlloc_2096_, 6, v_recordedDeps_2078_);
lean_ctor_set(v_reuseFailAlloc_2096_, 7, v_messages_2079_);
lean_ctor_set(v_reuseFailAlloc_2096_, 8, v_infoState_2080_);
lean_ctor_set(v_reuseFailAlloc_2096_, 9, v_snapshotTasks_2081_);
v___x_2093_ = v_reuseFailAlloc_2096_;
goto v_reusejp_2092_;
}
v_reusejp_2092_:
{
lean_object* v___x_2094_; uint8_t v_tag_2095_; 
v___x_2094_ = lean_st_ref_put(v___y_2066_, v___x_2093_);
v_tag_2095_ = 0;
struct lean_results_1 _res = {v_traces_2070_, v_tag_2095_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg___boxed(lean_object* v___y_2101_, lean_object* v___y_2102_){
_start:
{
lean_object* v_res_2103_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg(v___y_2101_);
v_res_2103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2103_, 0, _res.v0);
}
lean_dec(v___y_2101_);
return v_res_2103_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3(lean_object* v___y_2104_, lean_object* v___y_2105_, lean_object* v___y_2106_, lean_object* v___y_2107_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg(v___y_2107_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___boxed(lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_, lean_object* v___y_2115_){
_start:
{
lean_object* v_res_2116_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3(v___y_2111_, v___y_2112_, v___y_2113_, v___y_2114_);
v_res_2116_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2116_, 0, _res.v0);
}
lean_dec(v___y_2114_);
lean_dec_ref(v___y_2113_);
lean_dec(v___y_2112_);
lean_dec_ref(v___y_2111_);
return v_res_2116_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_mkCasesOn_spec__4(lean_object* v_opts_2117_, lean_object* v_opt_2118_){
_start:
{
lean_object* v_name_2119_; lean_object* v_defValue_2120_; lean_object* v_map_2121_; lean_object* v___x_2122_; 
v_name_2119_ = lean_ctor_get(v_opt_2118_, 0);
v_defValue_2120_ = lean_ctor_get(v_opt_2118_, 1);
v_map_2121_ = lean_ctor_get(v_opts_2117_, 0);
v___x_2122_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2121_, v_name_2119_);
if (!lean_is_scalar(v___x_2122_))
{
lean_object* v_val_2124_; 
v_val_2124_ = lean_ctor_get(v___x_2122_, 0);
lean_inc(v_val_2124_);
lean_dec_ref_known(v___x_2122_, 1);
if (lean_obj_tag(v_val_2124_) == 1)
{
uint8_t v_v_2125_; 
v_v_2125_ = lean_ctor_get_uint8(v_val_2124_, 0);
lean_dec_ref_known(v_val_2124_, 0);
return v_v_2125_;
}
else
{
uint8_t v___x_2126_; 
lean_dec(v_val_2124_);
v___x_2126_ = lean_unbox(v_defValue_2120_);
return v___x_2126_;
}
}
else
{
uint8_t v___x_2123_; 
v___x_2123_ = lean_unbox(v_defValue_2120_);
return v___x_2123_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_mkCasesOn_spec__4___boxed(lean_object* v_opts_2127_, lean_object* v_opt_2128_){
_start:
{
uint8_t v_res_2129_; lean_object* v_r_2130_; 
v_res_2129_ = l_Lean_Option_get___at___00Lean_mkCasesOn_spec__4(v_opts_2127_, v_opt_2128_);
lean_dec_ref(v_opt_2128_);
lean_dec_ref(v_opts_2127_);
v_r_2130_ = lean_box(v_res_2129_);
return v_r_2130_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOn___lam__0(lean_object* v_declName_2131_, lean_object* v_x_2132_, lean_object* v___y_2133_, lean_object* v___y_2134_, lean_object* v___y_2135_, lean_object* v___y_2136_){
_start:
{
lean_object* v___x_2138_; uint8_t v_tag_2139_; 
v___x_2138_ = l_Lean_MessageData_ofName(v_declName_2131_);
v_tag_2139_ = 0;
struct lean_results_1 _res = {v___x_2138_, v_tag_2139_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOn___lam__0___boxed(lean_object* v_declName_2140_, lean_object* v_x_2141_, lean_object* v___y_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_){
_start:
{
lean_object* v_res_2147_; 
{
struct lean_results_1 _res = l_Lean_mkCasesOn___lam__0(v_declName_2140_, v_x_2141_, v___y_2142_, v___y_2143_, v___y_2144_, v___y_2145_);
v_res_2147_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2147_, 0, _res.v0);
}
lean_dec(v___y_2145_);
lean_dec_ref(v___y_2144_);
lean_dec(v___y_2143_);
lean_dec_ref(v___y_2142_);
lean_dec_ref(v_x_2141_);
return v_res_2147_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_2148_; lean_object* v___x_2149_; 
v___x_2148_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0);
v___x_2149_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2149_, 0, v___x_2148_);
return v___x_2149_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1_spec__2___redArg(){
_start:
{
lean_object* v___x_2151_; 
v___x_2151_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1_spec__2___redArg___closed__0);
return v___x_2151_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1_spec__2___redArg___boxed(lean_object* v___dummy_2152_){
_start:
{
lean_object* v_res_2153_; 
v_res_2153_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1_spec__2___redArg();
return v_res_2153_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_2154_; lean_object* v___x_2155_; 
v___x_2154_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0);
v___x_2155_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2155_, 0, v___x_2154_);
return v___x_2155_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_2156_; lean_object* v___x_2157_; 
v___x_2156_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__0);
v___x_2157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2157_, 0, v___x_2156_);
lean_ctor_set(v___x_2157_, 1, v___x_2156_);
return v___x_2157_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_2158_; 
v___x_2158_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1_spec__2___redArg();
return v___x_2158_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_2159_; lean_object* v___x_2160_; 
v___x_2159_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__0);
v___x_2160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2160_, 0, v___x_2159_);
lean_ctor_set(v___x_2160_, 1, v___x_2159_);
return v___x_2160_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_2161_; lean_object* v___x_2162_; lean_object* v___x_2163_; 
v___x_2161_ = lean_unsigned_to_nat(0u);
v___x_2162_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__0);
v___x_2163_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2163_, 0, v___x_2162_);
lean_ctor_set(v___x_2163_, 1, v___x_2162_);
lean_ctor_set(v___x_2163_, 2, v___x_2161_);
return v___x_2163_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__5(void){
_start:
{
lean_object* v___x_2164_; lean_object* v___x_2165_; 
v___x_2164_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___closed__0);
v___x_2165_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2165_, 0, v___x_2164_);
lean_ctor_set(v___x_2165_, 1, v___x_2164_);
return v___x_2165_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6(void){
_start:
{
lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; 
v___x_2166_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___closed__0);
v___x_2167_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__5, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__5_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__5);
v___x_2168_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__4, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__4_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__4);
v___x_2169_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__3, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__3_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__3);
v___x_2170_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__0);
v___x_2171_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__2);
v___x_2172_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_2172_, 0, v___x_2171_);
lean_ctor_set(v___x_2172_, 1, v___x_2170_);
lean_ctor_set(v___x_2172_, 2, v___x_2169_);
lean_ctor_set(v___x_2172_, 3, v___x_2170_);
lean_ctor_set(v___x_2172_, 4, v___x_2170_);
lean_ctor_set(v___x_2172_, 5, v___x_2170_);
lean_ctor_set(v___x_2172_, 6, v___x_2168_);
lean_ctor_set(v___x_2172_, 7, v___x_2167_);
lean_ctor_set(v___x_2172_, 8, v___x_2166_);
return v___x_2172_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg(lean_object* v_declName_2173_, uint8_t v_s_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_){
_start:
{
lean_object* v___x_2178_; lean_object* v_env_2179_; lean_object* v_nextMacroScope_2180_; lean_object* v_ngen_2181_; lean_object* v_auxDeclNGen_2182_; lean_object* v_traceState_2183_; lean_object* v_recordedDeps_2184_; lean_object* v_messages_2185_; lean_object* v_infoState_2186_; lean_object* v_snapshotTasks_2187_; lean_object* v___x_2189_; uint8_t v_isShared_2190_; uint8_t v_isSharedCheck_2216_; 
v___x_2178_ = lean_st_ref_take(v___y_2176_);
v_env_2179_ = lean_ctor_get(v___x_2178_, 0);
v_nextMacroScope_2180_ = lean_ctor_get(v___x_2178_, 1);
v_ngen_2181_ = lean_ctor_get(v___x_2178_, 2);
v_auxDeclNGen_2182_ = lean_ctor_get(v___x_2178_, 3);
v_traceState_2183_ = lean_ctor_get(v___x_2178_, 4);
v_recordedDeps_2184_ = lean_ctor_get(v___x_2178_, 6);
v_messages_2185_ = lean_ctor_get(v___x_2178_, 7);
v_infoState_2186_ = lean_ctor_get(v___x_2178_, 8);
v_snapshotTasks_2187_ = lean_ctor_get(v___x_2178_, 9);
v_isSharedCheck_2216_ = !lean_is_exclusive(v___x_2178_);
if (v_isSharedCheck_2216_ == 0)
{
lean_object* v_unused_2217_; 
v_unused_2217_ = lean_ctor_get(v___x_2178_, 5);
lean_dec(v_unused_2217_);
v___x_2189_ = v___x_2178_;
v_isShared_2190_ = v_isSharedCheck_2216_;
goto v_resetjp_2188_;
}
else
{
lean_inc(v_snapshotTasks_2187_);
lean_inc(v_infoState_2186_);
lean_inc(v_messages_2185_);
lean_inc(v_recordedDeps_2184_);
lean_inc(v_traceState_2183_);
lean_inc(v_auxDeclNGen_2182_);
lean_inc(v_ngen_2181_);
lean_inc(v_nextMacroScope_2180_);
lean_inc(v_env_2179_);
lean_dec(v___x_2178_);
v___x_2189_ = lean_box(0);
v_isShared_2190_ = v_isSharedCheck_2216_;
goto v_resetjp_2188_;
}
v_resetjp_2188_:
{
uint8_t v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___x_2194_; lean_object* v___x_2196_; 
v___x_2191_ = 0;
v___x_2192_ = lean_box(0);
v___x_2193_ = l___private_Lean_ReducibilityAttrs_0__Lean_setReducibilityStatusCore(v_env_2179_, v_declName_2173_, v_s_2174_, v___x_2191_, v___x_2192_);
v___x_2194_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1);
if (v_isShared_2190_ == 0)
{
lean_ctor_set(v___x_2189_, 5, v___x_2194_);
lean_ctor_set(v___x_2189_, 0, v___x_2193_);
v___x_2196_ = v___x_2189_;
goto v_reusejp_2195_;
}
else
{
lean_object* v_reuseFailAlloc_2215_; 
v_reuseFailAlloc_2215_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2215_, 0, v___x_2193_);
lean_ctor_set(v_reuseFailAlloc_2215_, 1, v_nextMacroScope_2180_);
lean_ctor_set(v_reuseFailAlloc_2215_, 2, v_ngen_2181_);
lean_ctor_set(v_reuseFailAlloc_2215_, 3, v_auxDeclNGen_2182_);
lean_ctor_set(v_reuseFailAlloc_2215_, 4, v_traceState_2183_);
lean_ctor_set(v_reuseFailAlloc_2215_, 5, v___x_2194_);
lean_ctor_set(v_reuseFailAlloc_2215_, 6, v_recordedDeps_2184_);
lean_ctor_set(v_reuseFailAlloc_2215_, 7, v_messages_2185_);
lean_ctor_set(v_reuseFailAlloc_2215_, 8, v_infoState_2186_);
lean_ctor_set(v_reuseFailAlloc_2215_, 9, v_snapshotTasks_2187_);
v___x_2196_ = v_reuseFailAlloc_2215_;
goto v_reusejp_2195_;
}
v_reusejp_2195_:
{
lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v_mctx_2199_; lean_object* v_zetaDeltaFVarIds_2200_; lean_object* v_postponed_2201_; lean_object* v_diag_2202_; lean_object* v___x_2204_; uint8_t v_isShared_2205_; uint8_t v_isSharedCheck_2213_; 
v___x_2197_ = lean_st_ref_put(v___y_2176_, v___x_2196_);
v___x_2198_ = lean_st_ref_take(v___y_2175_);
v_mctx_2199_ = lean_ctor_get(v___x_2198_, 0);
v_zetaDeltaFVarIds_2200_ = lean_ctor_get(v___x_2198_, 2);
v_postponed_2201_ = lean_ctor_get(v___x_2198_, 3);
v_diag_2202_ = lean_ctor_get(v___x_2198_, 4);
v_isSharedCheck_2213_ = !lean_is_exclusive(v___x_2198_);
if (v_isSharedCheck_2213_ == 0)
{
lean_object* v_unused_2214_; 
v_unused_2214_ = lean_ctor_get(v___x_2198_, 1);
lean_dec(v_unused_2214_);
v___x_2204_ = v___x_2198_;
v_isShared_2205_ = v_isSharedCheck_2213_;
goto v_resetjp_2203_;
}
else
{
lean_inc(v_diag_2202_);
lean_inc(v_postponed_2201_);
lean_inc(v_zetaDeltaFVarIds_2200_);
lean_inc(v_mctx_2199_);
lean_dec(v___x_2198_);
v___x_2204_ = lean_box(0);
v_isShared_2205_ = v_isSharedCheck_2213_;
goto v_resetjp_2203_;
}
v_resetjp_2203_:
{
lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2209_; 
v___x_2206_ = lean_box(0);
v___x_2207_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6);
if (v_isShared_2205_ == 0)
{
lean_ctor_set(v___x_2204_, 1, v___x_2207_);
v___x_2209_ = v___x_2204_;
goto v_reusejp_2208_;
}
else
{
lean_object* v_reuseFailAlloc_2212_; 
v_reuseFailAlloc_2212_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2212_, 0, v_mctx_2199_);
lean_ctor_set(v_reuseFailAlloc_2212_, 1, v___x_2207_);
lean_ctor_set(v_reuseFailAlloc_2212_, 2, v_zetaDeltaFVarIds_2200_);
lean_ctor_set(v_reuseFailAlloc_2212_, 3, v_postponed_2201_);
lean_ctor_set(v_reuseFailAlloc_2212_, 4, v_diag_2202_);
v___x_2209_ = v_reuseFailAlloc_2212_;
goto v_reusejp_2208_;
}
v_reusejp_2208_:
{
lean_object* v___x_2210_; uint8_t v_tag_2211_; 
v___x_2210_ = lean_st_ref_put(v___y_2175_, v___x_2209_);
v_tag_2211_ = 0;
struct lean_results_1 _res = {v___x_2206_, v_tag_2211_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___boxed(lean_object* v_declName_2218_, lean_object* v_s_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_, lean_object* v___y_2222_){
_start:
{
uint8_t v_s_boxed_2223_; lean_object* v_res_2224_; 
v_s_boxed_2223_ = lean_unbox(v_s_2219_);
{
struct lean_results_1 _res = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg(v_declName_2218_, v_s_boxed_2223_, v___y_2220_, v___y_2221_);
v_res_2224_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2224_, 0, _res.v0);
}
lean_dec(v___y_2221_);
lean_dec(v___y_2220_);
return v_res_2224_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0(lean_object* v_declName_2225_, lean_object* v___y_2226_, lean_object* v___y_2227_, lean_object* v___y_2228_, lean_object* v___y_2229_){
_start:
{
uint8_t v___x_2231_; 
v___x_2231_ = 0;
return l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg(v_declName_2225_, v___x_2231_, v___y_2227_, v___y_2229_);
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0___boxed(lean_object* v_declName_2234_, lean_object* v___y_2235_, lean_object* v___y_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_, lean_object* v___y_2239_){
_start:
{
lean_object* v_res_2240_; 
{
struct lean_results_1 _res = l_Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0(v_declName_2234_, v___y_2235_, v___y_2236_, v___y_2237_, v___y_2238_);
v_res_2240_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2240_, 0, _res.v0);
}
lean_dec(v___y_2238_);
lean_dec_ref(v___y_2237_);
lean_dec(v___y_2236_);
lean_dec_ref(v___y_2235_);
return v_res_2240_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOn___lam__1(lean_object* v_name_2241_, lean_object* v_decl_2242_, lean_object* v___y_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_){
_start:
{
lean_object* v___x_2248_; uint8_t v___x_2249_; lean_object* v___y_2250_; uint8_t v___y_2251_; 
v___x_2248_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2248_, 0, v_decl_2242_);
v___x_2249_ = 0;
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_2248_, v___x_2249_, v___y_2245_, v___y_2246_);
v___y_2250_ = _res.v0;
v___y_2251_ = _res.v1;
}
if (v___y_2251_ == 0)
{
lean_object* v___y_2252_; uint8_t v___y_2253_; lean_object* v___x_2254_; lean_object* v_env_2255_; lean_object* v_nextMacroScope_2256_; lean_object* v_ngen_2257_; lean_object* v_auxDeclNGen_2258_; lean_object* v_traceState_2259_; lean_object* v_recordedDeps_2260_; lean_object* v_messages_2261_; lean_object* v_infoState_2262_; lean_object* v_snapshotTasks_2263_; lean_object* v___x_2265_; uint8_t v_isShared_2266_; uint8_t v_isSharedCheck_2290_; 
lean_dec(v___y_2250_);
lean_inc(v_name_2241_);
{
struct lean_results_1 _res = l_Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0(v_name_2241_, v___y_2243_, v___y_2244_, v___y_2245_, v___y_2246_);
v___y_2252_ = _res.v0;
v___y_2253_ = _res.v1;
}
lean_dec(v___y_2252_);
v___x_2254_ = lean_st_ref_take(v___y_2246_);
v_env_2255_ = lean_ctor_get(v___x_2254_, 0);
v_nextMacroScope_2256_ = lean_ctor_get(v___x_2254_, 1);
v_ngen_2257_ = lean_ctor_get(v___x_2254_, 2);
v_auxDeclNGen_2258_ = lean_ctor_get(v___x_2254_, 3);
v_traceState_2259_ = lean_ctor_get(v___x_2254_, 4);
v_recordedDeps_2260_ = lean_ctor_get(v___x_2254_, 6);
v_messages_2261_ = lean_ctor_get(v___x_2254_, 7);
v_infoState_2262_ = lean_ctor_get(v___x_2254_, 8);
v_snapshotTasks_2263_ = lean_ctor_get(v___x_2254_, 9);
v_isSharedCheck_2290_ = !lean_is_exclusive(v___x_2254_);
if (v_isSharedCheck_2290_ == 0)
{
lean_object* v_unused_2291_; 
v_unused_2291_ = lean_ctor_get(v___x_2254_, 5);
lean_dec(v_unused_2291_);
v___x_2265_ = v___x_2254_;
v_isShared_2266_ = v_isSharedCheck_2290_;
goto v_resetjp_2264_;
}
else
{
lean_inc(v_snapshotTasks_2263_);
lean_inc(v_infoState_2262_);
lean_inc(v_messages_2261_);
lean_inc(v_recordedDeps_2260_);
lean_inc(v_traceState_2259_);
lean_inc(v_auxDeclNGen_2258_);
lean_inc(v_ngen_2257_);
lean_inc(v_nextMacroScope_2256_);
lean_inc(v_env_2255_);
lean_dec(v___x_2254_);
v___x_2265_ = lean_box(0);
v_isShared_2266_ = v_isSharedCheck_2290_;
goto v_resetjp_2264_;
}
v_resetjp_2264_:
{
lean_object* v___x_2267_; lean_object* v___x_2268_; lean_object* v___x_2270_; 
lean_inc(v_name_2241_);
v___x_2267_ = l_Lean_markAuxRecursor(v_env_2255_, v_name_2241_);
v___x_2268_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1);
if (v_isShared_2266_ == 0)
{
lean_ctor_set(v___x_2265_, 5, v___x_2268_);
lean_ctor_set(v___x_2265_, 0, v___x_2267_);
v___x_2270_ = v___x_2265_;
goto v_reusejp_2269_;
}
else
{
lean_object* v_reuseFailAlloc_2289_; 
v_reuseFailAlloc_2289_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2289_, 0, v___x_2267_);
lean_ctor_set(v_reuseFailAlloc_2289_, 1, v_nextMacroScope_2256_);
lean_ctor_set(v_reuseFailAlloc_2289_, 2, v_ngen_2257_);
lean_ctor_set(v_reuseFailAlloc_2289_, 3, v_auxDeclNGen_2258_);
lean_ctor_set(v_reuseFailAlloc_2289_, 4, v_traceState_2259_);
lean_ctor_set(v_reuseFailAlloc_2289_, 5, v___x_2268_);
lean_ctor_set(v_reuseFailAlloc_2289_, 6, v_recordedDeps_2260_);
lean_ctor_set(v_reuseFailAlloc_2289_, 7, v_messages_2261_);
lean_ctor_set(v_reuseFailAlloc_2289_, 8, v_infoState_2262_);
lean_ctor_set(v_reuseFailAlloc_2289_, 9, v_snapshotTasks_2263_);
v___x_2270_ = v_reuseFailAlloc_2289_;
goto v_reusejp_2269_;
}
v_reusejp_2269_:
{
lean_object* v___x_2271_; lean_object* v___x_2272_; lean_object* v_mctx_2273_; lean_object* v_zetaDeltaFVarIds_2274_; lean_object* v_postponed_2275_; lean_object* v_diag_2276_; lean_object* v___x_2278_; uint8_t v_isShared_2279_; uint8_t v_isSharedCheck_2287_; 
v___x_2271_ = lean_st_ref_put(v___y_2246_, v___x_2270_);
v___x_2272_ = lean_st_ref_take(v___y_2244_);
v_mctx_2273_ = lean_ctor_get(v___x_2272_, 0);
v_zetaDeltaFVarIds_2274_ = lean_ctor_get(v___x_2272_, 2);
v_postponed_2275_ = lean_ctor_get(v___x_2272_, 3);
v_diag_2276_ = lean_ctor_get(v___x_2272_, 4);
v_isSharedCheck_2287_ = !lean_is_exclusive(v___x_2272_);
if (v_isSharedCheck_2287_ == 0)
{
lean_object* v_unused_2288_; 
v_unused_2288_ = lean_ctor_get(v___x_2272_, 1);
lean_dec(v_unused_2288_);
v___x_2278_ = v___x_2272_;
v_isShared_2279_ = v_isSharedCheck_2287_;
goto v_resetjp_2277_;
}
else
{
lean_inc(v_diag_2276_);
lean_inc(v_postponed_2275_);
lean_inc(v_zetaDeltaFVarIds_2274_);
lean_inc(v_mctx_2273_);
lean_dec(v___x_2272_);
v___x_2278_ = lean_box(0);
v_isShared_2279_ = v_isSharedCheck_2287_;
goto v_resetjp_2277_;
}
v_resetjp_2277_:
{
lean_object* v___x_2280_; lean_object* v___x_2282_; 
v___x_2280_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6);
if (v_isShared_2279_ == 0)
{
lean_ctor_set(v___x_2278_, 1, v___x_2280_);
v___x_2282_ = v___x_2278_;
goto v_reusejp_2281_;
}
else
{
lean_object* v_reuseFailAlloc_2286_; 
v_reuseFailAlloc_2286_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2286_, 0, v_mctx_2273_);
lean_ctor_set(v_reuseFailAlloc_2286_, 1, v___x_2280_);
lean_ctor_set(v_reuseFailAlloc_2286_, 2, v_zetaDeltaFVarIds_2274_);
lean_ctor_set(v_reuseFailAlloc_2286_, 3, v_postponed_2275_);
lean_ctor_set(v_reuseFailAlloc_2286_, 4, v_diag_2276_);
v___x_2282_ = v_reuseFailAlloc_2286_;
goto v_reusejp_2281_;
}
v_reusejp_2281_:
{
lean_object* v___x_2283_; 
v___x_2283_ = lean_st_ref_put(v___y_2244_, v___x_2282_);
return l_Lean_enableRealizationsForConst(v_name_2241_, v___y_2245_, v___y_2246_);
}
}
}
}
}
else
{
lean_dec(v_name_2241_);
struct lean_results_1 _res = {v___y_2250_, v___y_2251_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOn___lam__1___boxed(lean_object* v_name_2292_, lean_object* v_decl_2293_, lean_object* v___y_2294_, lean_object* v___y_2295_, lean_object* v___y_2296_, lean_object* v___y_2297_, lean_object* v___y_2298_){
_start:
{
lean_object* v_res_2299_; 
{
struct lean_results_1 _res = l_Lean_mkCasesOn___lam__1(v_name_2292_, v_decl_2293_, v___y_2294_, v___y_2295_, v___y_2296_, v___y_2297_);
v_res_2299_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2299_, 0, _res.v0);
}
lean_dec(v___y_2297_);
lean_dec_ref(v___y_2296_);
lean_dec(v___y_2295_);
lean_dec_ref(v___y_2294_);
return v_res_2299_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOn___lam__2(uint8_t v___x_2300_, lean_object* v_name_2301_, lean_object* v_decl_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_, lean_object* v___y_2305_, lean_object* v___y_2306_){
_start:
{
lean_object* v___x_2308_; lean_object* v___y_2309_; uint8_t v___y_2310_; 
v___x_2308_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2308_, 0, v_decl_2302_);
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_2308_, v___x_2300_, v___y_2305_, v___y_2306_);
v___y_2309_ = _res.v0;
v___y_2310_ = _res.v1;
}
if (v___y_2310_ == 0)
{
lean_object* v___y_2311_; uint8_t v___y_2312_; lean_object* v___x_2313_; lean_object* v_env_2314_; lean_object* v_nextMacroScope_2315_; lean_object* v_ngen_2316_; lean_object* v_auxDeclNGen_2317_; lean_object* v_traceState_2318_; lean_object* v_recordedDeps_2319_; lean_object* v_messages_2320_; lean_object* v_infoState_2321_; lean_object* v_snapshotTasks_2322_; lean_object* v___x_2324_; uint8_t v_isShared_2325_; uint8_t v_isSharedCheck_2349_; 
lean_dec(v___y_2309_);
lean_inc(v_name_2301_);
{
struct lean_results_1 _res = l_Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0(v_name_2301_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_);
v___y_2311_ = _res.v0;
v___y_2312_ = _res.v1;
}
lean_dec(v___y_2311_);
v___x_2313_ = lean_st_ref_take(v___y_2306_);
v_env_2314_ = lean_ctor_get(v___x_2313_, 0);
v_nextMacroScope_2315_ = lean_ctor_get(v___x_2313_, 1);
v_ngen_2316_ = lean_ctor_get(v___x_2313_, 2);
v_auxDeclNGen_2317_ = lean_ctor_get(v___x_2313_, 3);
v_traceState_2318_ = lean_ctor_get(v___x_2313_, 4);
v_recordedDeps_2319_ = lean_ctor_get(v___x_2313_, 6);
v_messages_2320_ = lean_ctor_get(v___x_2313_, 7);
v_infoState_2321_ = lean_ctor_get(v___x_2313_, 8);
v_snapshotTasks_2322_ = lean_ctor_get(v___x_2313_, 9);
v_isSharedCheck_2349_ = !lean_is_exclusive(v___x_2313_);
if (v_isSharedCheck_2349_ == 0)
{
lean_object* v_unused_2350_; 
v_unused_2350_ = lean_ctor_get(v___x_2313_, 5);
lean_dec(v_unused_2350_);
v___x_2324_ = v___x_2313_;
v_isShared_2325_ = v_isSharedCheck_2349_;
goto v_resetjp_2323_;
}
else
{
lean_inc(v_snapshotTasks_2322_);
lean_inc(v_infoState_2321_);
lean_inc(v_messages_2320_);
lean_inc(v_recordedDeps_2319_);
lean_inc(v_traceState_2318_);
lean_inc(v_auxDeclNGen_2317_);
lean_inc(v_ngen_2316_);
lean_inc(v_nextMacroScope_2315_);
lean_inc(v_env_2314_);
lean_dec(v___x_2313_);
v___x_2324_ = lean_box(0);
v_isShared_2325_ = v_isSharedCheck_2349_;
goto v_resetjp_2323_;
}
v_resetjp_2323_:
{
lean_object* v___x_2326_; lean_object* v___x_2327_; lean_object* v___x_2329_; 
lean_inc(v_name_2301_);
v___x_2326_ = l_Lean_markAuxRecursor(v_env_2314_, v_name_2301_);
v___x_2327_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1);
if (v_isShared_2325_ == 0)
{
lean_ctor_set(v___x_2324_, 5, v___x_2327_);
lean_ctor_set(v___x_2324_, 0, v___x_2326_);
v___x_2329_ = v___x_2324_;
goto v_reusejp_2328_;
}
else
{
lean_object* v_reuseFailAlloc_2348_; 
v_reuseFailAlloc_2348_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2348_, 0, v___x_2326_);
lean_ctor_set(v_reuseFailAlloc_2348_, 1, v_nextMacroScope_2315_);
lean_ctor_set(v_reuseFailAlloc_2348_, 2, v_ngen_2316_);
lean_ctor_set(v_reuseFailAlloc_2348_, 3, v_auxDeclNGen_2317_);
lean_ctor_set(v_reuseFailAlloc_2348_, 4, v_traceState_2318_);
lean_ctor_set(v_reuseFailAlloc_2348_, 5, v___x_2327_);
lean_ctor_set(v_reuseFailAlloc_2348_, 6, v_recordedDeps_2319_);
lean_ctor_set(v_reuseFailAlloc_2348_, 7, v_messages_2320_);
lean_ctor_set(v_reuseFailAlloc_2348_, 8, v_infoState_2321_);
lean_ctor_set(v_reuseFailAlloc_2348_, 9, v_snapshotTasks_2322_);
v___x_2329_ = v_reuseFailAlloc_2348_;
goto v_reusejp_2328_;
}
v_reusejp_2328_:
{
lean_object* v___x_2330_; lean_object* v___x_2331_; lean_object* v_mctx_2332_; lean_object* v_zetaDeltaFVarIds_2333_; lean_object* v_postponed_2334_; lean_object* v_diag_2335_; lean_object* v___x_2337_; uint8_t v_isShared_2338_; uint8_t v_isSharedCheck_2346_; 
v___x_2330_ = lean_st_ref_put(v___y_2306_, v___x_2329_);
v___x_2331_ = lean_st_ref_take(v___y_2304_);
v_mctx_2332_ = lean_ctor_get(v___x_2331_, 0);
v_zetaDeltaFVarIds_2333_ = lean_ctor_get(v___x_2331_, 2);
v_postponed_2334_ = lean_ctor_get(v___x_2331_, 3);
v_diag_2335_ = lean_ctor_get(v___x_2331_, 4);
v_isSharedCheck_2346_ = !lean_is_exclusive(v___x_2331_);
if (v_isSharedCheck_2346_ == 0)
{
lean_object* v_unused_2347_; 
v_unused_2347_ = lean_ctor_get(v___x_2331_, 1);
lean_dec(v_unused_2347_);
v___x_2337_ = v___x_2331_;
v_isShared_2338_ = v_isSharedCheck_2346_;
goto v_resetjp_2336_;
}
else
{
lean_inc(v_diag_2335_);
lean_inc(v_postponed_2334_);
lean_inc(v_zetaDeltaFVarIds_2333_);
lean_inc(v_mctx_2332_);
lean_dec(v___x_2331_);
v___x_2337_ = lean_box(0);
v_isShared_2338_ = v_isSharedCheck_2346_;
goto v_resetjp_2336_;
}
v_resetjp_2336_:
{
lean_object* v___x_2339_; lean_object* v___x_2341_; 
v___x_2339_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6);
if (v_isShared_2338_ == 0)
{
lean_ctor_set(v___x_2337_, 1, v___x_2339_);
v___x_2341_ = v___x_2337_;
goto v_reusejp_2340_;
}
else
{
lean_object* v_reuseFailAlloc_2345_; 
v_reuseFailAlloc_2345_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2345_, 0, v_mctx_2332_);
lean_ctor_set(v_reuseFailAlloc_2345_, 1, v___x_2339_);
lean_ctor_set(v_reuseFailAlloc_2345_, 2, v_zetaDeltaFVarIds_2333_);
lean_ctor_set(v_reuseFailAlloc_2345_, 3, v_postponed_2334_);
lean_ctor_set(v_reuseFailAlloc_2345_, 4, v_diag_2335_);
v___x_2341_ = v_reuseFailAlloc_2345_;
goto v_reusejp_2340_;
}
v_reusejp_2340_:
{
lean_object* v___x_2342_; 
v___x_2342_ = lean_st_ref_put(v___y_2304_, v___x_2341_);
return l_Lean_enableRealizationsForConst(v_name_2301_, v___y_2305_, v___y_2306_);
}
}
}
}
}
else
{
lean_dec(v_name_2301_);
struct lean_results_1 _res = {v___y_2309_, v___y_2310_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOn___lam__2___boxed(lean_object* v___x_2351_, lean_object* v_name_2352_, lean_object* v_decl_2353_, lean_object* v___y_2354_, lean_object* v___y_2355_, lean_object* v___y_2356_, lean_object* v___y_2357_, lean_object* v___y_2358_){
_start:
{
uint8_t v___x_12442__boxed_2359_; lean_object* v_res_2360_; 
v___x_12442__boxed_2359_ = lean_unbox(v___x_2351_);
{
struct lean_results_1 _res = l_Lean_mkCasesOn___lam__2(v___x_12442__boxed_2359_, v_name_2352_, v_decl_2353_, v___y_2354_, v___y_2355_, v___y_2356_, v___y_2357_);
v_res_2360_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2360_, 0, _res.v0);
}
lean_dec(v___y_2357_);
lean_dec_ref(v___y_2356_);
lean_dec(v___y_2355_);
lean_dec_ref(v___y_2354_);
return v_res_2360_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__7_spec__8(size_t v_sz_2361_, size_t v_i_2362_, lean_object* v_bs_2363_){
_start:
{
uint8_t v___x_2364_; 
v___x_2364_ = lean_usize_dec_lt(v_i_2362_, v_sz_2361_);
if (v___x_2364_ == 0)
{
return v_bs_2363_;
}
else
{
lean_object* v_v_2365_; lean_object* v_msg_2366_; lean_object* v___x_2367_; lean_object* v_bs_x27_2368_; size_t v___x_2369_; size_t v___x_2370_; lean_object* v___x_2371_; 
v_v_2365_ = lean_array_uget_borrowed(v_bs_2363_, v_i_2362_);
v_msg_2366_ = lean_ctor_get(v_v_2365_, 1);
lean_inc_ref(v_msg_2366_);
v___x_2367_ = lean_unsigned_to_nat(0u);
v_bs_x27_2368_ = lean_array_uset(v_bs_2363_, v_i_2362_, v___x_2367_);
v___x_2369_ = ((size_t)1ULL);
v___x_2370_ = lean_usize_add(v_i_2362_, v___x_2369_);
v___x_2371_ = lean_array_uset(v_bs_x27_2368_, v_i_2362_, v_msg_2366_);
v_i_2362_ = v___x_2370_;
v_bs_2363_ = v___x_2371_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__7_spec__8___boxed(lean_object* v_sz_2373_, lean_object* v_i_2374_, lean_object* v_bs_2375_){
_start:
{
size_t v_sz_boxed_2376_; size_t v_i_boxed_2377_; lean_object* v_res_2378_; 
v_sz_boxed_2376_ = lean_unbox_usize(v_sz_2373_);
lean_dec(v_sz_2373_);
v_i_boxed_2377_ = lean_unbox_usize(v_i_2374_);
lean_dec(v_i_2374_);
v_res_2378_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__7_spec__8(v_sz_boxed_2376_, v_i_boxed_2377_, v_bs_2375_);
return v_res_2378_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__7(lean_object* v_oldTraces_2379_, lean_object* v_data_2380_, lean_object* v_ref_2381_, lean_object* v_msg_2382_, lean_object* v___y_2383_, lean_object* v___y_2384_, lean_object* v___y_2385_, lean_object* v___y_2386_){
_start:
{
lean_object* v_toCold_2388_; lean_object* v_currRecDepth_2389_; lean_object* v_ref_2390_; uint16_t v_optionFlags_2391_; uint8_t v_suppressElabErrors_2392_; uint8_t v_checkDeprecated_2393_; uint8_t v_isRecordingDeps_2394_; lean_object* v_ref_2395_; lean_object* v___x_2396_; lean_object* v___x_2397_; lean_object* v_traceState_2398_; lean_object* v_traces_2399_; lean_object* v___x_2400_; size_t v_sz_2401_; size_t v___x_2402_; lean_object* v___x_2403_; lean_object* v_msg_2404_; lean_object* v___y_2405_; uint8_t v___y_2406_; lean_object* v___x_2407_; lean_object* v_traceState_2408_; lean_object* v_env_2409_; lean_object* v_nextMacroScope_2410_; lean_object* v_ngen_2411_; lean_object* v_auxDeclNGen_2412_; lean_object* v_cache_2413_; lean_object* v_recordedDeps_2414_; lean_object* v_messages_2415_; lean_object* v_infoState_2416_; lean_object* v_snapshotTasks_2417_; lean_object* v___x_2419_; uint8_t v_isShared_2420_; uint8_t v_isSharedCheck_2438_; 
v_toCold_2388_ = lean_ctor_get(v___y_2385_, 0);
v_currRecDepth_2389_ = lean_ctor_get(v___y_2385_, 1);
v_ref_2390_ = lean_ctor_get(v___y_2385_, 2);
v_optionFlags_2391_ = lean_ctor_get_uint16(v___y_2385_, sizeof(void*)*3);
v_suppressElabErrors_2392_ = lean_ctor_get_uint8(v___y_2385_, sizeof(void*)*3 + 2);
v_checkDeprecated_2393_ = lean_ctor_get_uint8(v___y_2385_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2394_ = lean_ctor_get_uint8(v___y_2385_, sizeof(void*)*3 + 4);
v_ref_2395_ = l_Lean_replaceRef(v_ref_2381_, v_ref_2390_);
lean_inc(v_currRecDepth_2389_);
lean_inc_ref(v_toCold_2388_);
v___x_2396_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2396_, 0, v_toCold_2388_);
lean_ctor_set(v___x_2396_, 1, v_currRecDepth_2389_);
lean_ctor_set(v___x_2396_, 2, v_ref_2395_);
lean_ctor_set_uint16(v___x_2396_, sizeof(void*)*3, v_optionFlags_2391_);
lean_ctor_set_uint8(v___x_2396_, sizeof(void*)*3 + 2, v_suppressElabErrors_2392_);
lean_ctor_set_uint8(v___x_2396_, sizeof(void*)*3 + 3, v_checkDeprecated_2393_);
lean_ctor_set_uint8(v___x_2396_, sizeof(void*)*3 + 4, v_isRecordingDeps_2394_);
v___x_2397_ = lean_st_ref_get(v___y_2386_);
v_traceState_2398_ = lean_ctor_get(v___x_2397_, 4);
lean_inc_ref(v_traceState_2398_);
lean_dec(v___x_2397_);
v_traces_2399_ = lean_ctor_get(v_traceState_2398_, 0);
lean_inc_ref(v_traces_2399_);
lean_dec_ref(v_traceState_2398_);
v___x_2400_ = l_Lean_PersistentArray_toArray___redArg(v_traces_2399_);
lean_dec_ref(v_traces_2399_);
v_sz_2401_ = lean_array_size(v___x_2400_);
v___x_2402_ = ((size_t)0ULL);
v___x_2403_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__7_spec__8(v_sz_2401_, v___x_2402_, v___x_2400_);
v_msg_2404_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_2404_, 0, v_data_2380_);
lean_ctor_set(v_msg_2404_, 1, v_msg_2382_);
lean_ctor_set(v_msg_2404_, 2, v___x_2403_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0_spec__1(v_msg_2404_, v___y_2383_, v___y_2384_, v___x_2396_, v___y_2386_);
v___y_2405_ = _res.v0;
v___y_2406_ = _res.v1;
}
lean_dec_ref_known(v___x_2396_, 3);
v___x_2407_ = lean_st_ref_take(v___y_2386_);
v_traceState_2408_ = lean_ctor_get(v___x_2407_, 4);
v_env_2409_ = lean_ctor_get(v___x_2407_, 0);
v_nextMacroScope_2410_ = lean_ctor_get(v___x_2407_, 1);
v_ngen_2411_ = lean_ctor_get(v___x_2407_, 2);
v_auxDeclNGen_2412_ = lean_ctor_get(v___x_2407_, 3);
v_cache_2413_ = lean_ctor_get(v___x_2407_, 5);
v_recordedDeps_2414_ = lean_ctor_get(v___x_2407_, 6);
v_messages_2415_ = lean_ctor_get(v___x_2407_, 7);
v_infoState_2416_ = lean_ctor_get(v___x_2407_, 8);
v_snapshotTasks_2417_ = lean_ctor_get(v___x_2407_, 9);
v_isSharedCheck_2438_ = !lean_is_exclusive(v___x_2407_);
if (v_isSharedCheck_2438_ == 0)
{
v___x_2419_ = v___x_2407_;
v_isShared_2420_ = v_isSharedCheck_2438_;
goto v_resetjp_2418_;
}
else
{
lean_inc(v_snapshotTasks_2417_);
lean_inc(v_infoState_2416_);
lean_inc(v_messages_2415_);
lean_inc(v_recordedDeps_2414_);
lean_inc(v_cache_2413_);
lean_inc(v_traceState_2408_);
lean_inc(v_auxDeclNGen_2412_);
lean_inc(v_ngen_2411_);
lean_inc(v_nextMacroScope_2410_);
lean_inc(v_env_2409_);
lean_dec(v___x_2407_);
v___x_2419_ = lean_box(0);
v_isShared_2420_ = v_isSharedCheck_2438_;
goto v_resetjp_2418_;
}
v_resetjp_2418_:
{
uint64_t v_tid_2421_; lean_object* v___x_2423_; uint8_t v_isShared_2424_; uint8_t v_isSharedCheck_2436_; 
v_tid_2421_ = lean_ctor_get_uint64(v_traceState_2408_, sizeof(void*)*1);
v_isSharedCheck_2436_ = !lean_is_exclusive(v_traceState_2408_);
if (v_isSharedCheck_2436_ == 0)
{
lean_object* v_unused_2437_; 
v_unused_2437_ = lean_ctor_get(v_traceState_2408_, 0);
lean_dec(v_unused_2437_);
v___x_2423_ = v_traceState_2408_;
v_isShared_2424_ = v_isSharedCheck_2436_;
goto v_resetjp_2422_;
}
else
{
lean_dec(v_traceState_2408_);
v___x_2423_ = lean_box(0);
v_isShared_2424_ = v_isSharedCheck_2436_;
goto v_resetjp_2422_;
}
v_resetjp_2422_:
{
lean_object* v___x_2425_; lean_object* v___x_2426_; lean_object* v___x_2427_; lean_object* v___x_2429_; 
v___x_2425_ = lean_box(0);
v___x_2426_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2426_, 0, v_ref_2381_);
lean_ctor_set(v___x_2426_, 1, v___y_2405_);
v___x_2427_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_2379_, v___x_2426_);
if (v_isShared_2424_ == 0)
{
lean_ctor_set(v___x_2423_, 0, v___x_2427_);
v___x_2429_ = v___x_2423_;
goto v_reusejp_2428_;
}
else
{
lean_object* v_reuseFailAlloc_2435_; 
v_reuseFailAlloc_2435_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2435_, 0, v___x_2427_);
lean_ctor_set_uint64(v_reuseFailAlloc_2435_, sizeof(void*)*1, v_tid_2421_);
v___x_2429_ = v_reuseFailAlloc_2435_;
goto v_reusejp_2428_;
}
v_reusejp_2428_:
{
lean_object* v___x_2431_; 
if (v_isShared_2420_ == 0)
{
lean_ctor_set(v___x_2419_, 4, v___x_2429_);
v___x_2431_ = v___x_2419_;
goto v_reusejp_2430_;
}
else
{
lean_object* v_reuseFailAlloc_2434_; 
v_reuseFailAlloc_2434_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2434_, 0, v_env_2409_);
lean_ctor_set(v_reuseFailAlloc_2434_, 1, v_nextMacroScope_2410_);
lean_ctor_set(v_reuseFailAlloc_2434_, 2, v_ngen_2411_);
lean_ctor_set(v_reuseFailAlloc_2434_, 3, v_auxDeclNGen_2412_);
lean_ctor_set(v_reuseFailAlloc_2434_, 4, v___x_2429_);
lean_ctor_set(v_reuseFailAlloc_2434_, 5, v_cache_2413_);
lean_ctor_set(v_reuseFailAlloc_2434_, 6, v_recordedDeps_2414_);
lean_ctor_set(v_reuseFailAlloc_2434_, 7, v_messages_2415_);
lean_ctor_set(v_reuseFailAlloc_2434_, 8, v_infoState_2416_);
lean_ctor_set(v_reuseFailAlloc_2434_, 9, v_snapshotTasks_2417_);
v___x_2431_ = v_reuseFailAlloc_2434_;
goto v_reusejp_2430_;
}
v_reusejp_2430_:
{
lean_object* v___x_2432_; uint8_t v_tag_2433_; 
v___x_2432_ = lean_st_ref_put(v___y_2386_, v___x_2431_);
v_tag_2433_ = 0;
struct lean_results_1 _res = {v___x_2425_, v_tag_2433_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__7___boxed(lean_object* v_oldTraces_2439_, lean_object* v_data_2440_, lean_object* v_ref_2441_, lean_object* v_msg_2442_, lean_object* v___y_2443_, lean_object* v___y_2444_, lean_object* v___y_2445_, lean_object* v___y_2446_, lean_object* v___y_2447_){
_start:
{
lean_object* v_res_2448_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__7(v_oldTraces_2439_, v_data_2440_, v_ref_2441_, v_msg_2442_, v___y_2443_, v___y_2444_, v___y_2445_, v___y_2446_);
v_res_2448_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2448_, 0, _res.v0);
}
lean_dec(v___y_2446_);
lean_dec_ref(v___y_2445_);
lean_dec(v___y_2444_);
lean_dec_ref(v___y_2443_);
return v_res_2448_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__10(lean_object* v_opts_2449_, lean_object* v_opt_2450_){
_start:
{
lean_object* v_name_2451_; lean_object* v_defValue_2452_; lean_object* v_map_2453_; lean_object* v___x_2454_; 
v_name_2451_ = lean_ctor_get(v_opt_2450_, 0);
v_defValue_2452_ = lean_ctor_get(v_opt_2450_, 1);
v_map_2453_ = lean_ctor_get(v_opts_2449_, 0);
v___x_2454_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2453_, v_name_2451_);
if (!lean_is_scalar(v___x_2454_))
{
lean_object* v_val_2455_; 
v_val_2455_ = lean_ctor_get(v___x_2454_, 0);
lean_inc(v_val_2455_);
lean_dec_ref_known(v___x_2454_, 1);
if (lean_obj_tag(v_val_2455_) == 3)
{
lean_object* v_v_2456_; 
v_v_2456_ = lean_ctor_get(v_val_2455_, 0);
lean_inc(v_v_2456_);
lean_dec_ref_known(v_val_2455_, 1);
return v_v_2456_;
}
else
{
lean_dec(v_val_2455_);
lean_inc(v_defValue_2452_);
return v_defValue_2452_;
}
}
else
{
lean_inc(v_defValue_2452_);
return v_defValue_2452_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__10___boxed(lean_object* v_opts_2457_, lean_object* v_opt_2458_){
_start:
{
lean_object* v_res_2459_; 
v_res_2459_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__10(v_opts_2457_, v_opt_2458_);
lean_dec_ref(v_opt_2458_);
lean_dec_ref(v_opts_2457_);
return v_res_2459_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__9(lean_object* v_e_2460_){
_start:
{
if (lean_ptr_tag(v_e_2460_) == 0)
{
uint8_t v___x_2461_; 
v___x_2461_ = 2;
return v___x_2461_;
}
else
{
uint8_t v___x_2462_; 
v___x_2462_ = 0;
return v___x_2462_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__9___boxed(lean_object* v_e_2463_){
_start:
{
uint8_t v_res_2464_; lean_object* v_r_2465_; 
v_res_2464_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__9(v_e_2463_);
lean_dec_ref(v_e_2463_);
v_r_2465_ = lean_box(v_res_2464_);
return v_r_2465_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__8___redArg(lean_object* v_x_2466_){
_start:
{
if (lean_ptr_tag(v_x_2466_) == 0)
{
lean_object* v_a_2468_; uint8_t v_tag_2469_; 
v_a_2468_ = lean_ctor_get(v_x_2466_, 0);
v_tag_2469_ = 1;
lean_inc(v_a_2468_);
struct lean_results_1 _res = {v_a_2468_, v_tag_2469_};
return _res;
}
else
{
lean_object* v_a_2470_; uint8_t v_tag_2471_; 
v_a_2470_ = lean_ctor_get(v_x_2466_, 0);
v_tag_2471_ = 0;
lean_inc(v_a_2470_);
struct lean_results_1 _res = {v_a_2470_, v_tag_2471_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__8___redArg___boxed(lean_object* v_x_2472_, lean_object* v___y_2473_){
_start:
{
lean_object* v_res_2474_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__8___redArg(v_x_2472_);
v_res_2474_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2474_, 0, _res.v0);
}
lean_dec_ref(v_x_2472_);
return v_res_2474_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__1(void){
_start:
{
lean_object* v___x_2476_; lean_object* v___x_2477_; 
v___x_2476_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__0));
v___x_2477_ = l_Lean_stringToMessageData(v___x_2476_);
return v___x_2477_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5(lean_object* v_cls_2478_, uint8_t v_collapsed_2479_, lean_object* v_tag_2480_, lean_object* v_opts_2481_, uint8_t v_clsEnabled_2482_, lean_object* v_oldTraces_2483_, lean_object* v_msg_2484_, lean_object* v_resStartStop_2485_, lean_object* v___y_2486_, lean_object* v___y_2487_, lean_object* v___y_2488_, lean_object* v___y_2489_){
_start:
{
lean_object* v_fst_2491_; lean_object* v_snd_2492_; lean_object* v___y_2494_; lean_object* v___y_2495_; lean_object* v_data_2496_; lean_object* v_fst_2501_; lean_object* v_snd_2502_; lean_object* v___x_2503_; uint8_t v___x_2504_; lean_object* v___y_2506_; lean_object* v_a_2507_; uint8_t v___y_2522_; double v___y_2555_; 
v_fst_2491_ = lean_ctor_get(v_resStartStop_2485_, 0);
lean_inc(v_fst_2491_);
v_snd_2492_ = lean_ctor_get(v_resStartStop_2485_, 1);
lean_inc(v_snd_2492_);
lean_dec_ref(v_resStartStop_2485_);
v_fst_2501_ = lean_ctor_get(v_snd_2492_, 0);
lean_inc(v_fst_2501_);
v_snd_2502_ = lean_ctor_get(v_snd_2492_, 1);
lean_inc(v_snd_2502_);
lean_dec(v_snd_2492_);
v___x_2503_ = l_Lean_trace_profiler;
v___x_2504_ = l_Lean_Option_get___at___00Lean_mkCasesOn_spec__4(v_opts_2481_, v___x_2503_);
if (v___x_2504_ == 0)
{
v___y_2522_ = v___x_2504_;
goto v___jp_2521_;
}
else
{
lean_object* v___x_2560_; uint8_t v___x_2561_; 
v___x_2560_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2561_ = l_Lean_Option_get___at___00Lean_mkCasesOn_spec__4(v_opts_2481_, v___x_2560_);
if (v___x_2561_ == 0)
{
lean_object* v___x_2562_; lean_object* v___x_2563_; double v___x_2564_; double v___x_2565_; double v___x_2566_; 
v___x_2562_ = l_Lean_trace_profiler_threshold;
v___x_2563_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__10(v_opts_2481_, v___x_2562_);
v___x_2564_ = lean_float_of_nat(v___x_2563_);
lean_dec(v___x_2563_);
v___x_2565_ = lean_float_of_bits(4652007308841189376ULL);
v___x_2566_ = lean_float_div(v___x_2564_, v___x_2565_);
v___y_2555_ = v___x_2566_;
goto v___jp_2554_;
}
else
{
lean_object* v___x_2567_; lean_object* v___x_2568_; double v___x_2569_; 
v___x_2567_ = l_Lean_trace_profiler_threshold;
v___x_2568_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__10(v_opts_2481_, v___x_2567_);
v___x_2569_ = lean_float_of_nat(v___x_2568_);
lean_dec(v___x_2568_);
v___y_2555_ = v___x_2569_;
goto v___jp_2554_;
}
}
v___jp_2493_:
{
lean_object* v___y_2497_; uint8_t v___y_2498_; 
lean_inc(v___y_2494_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__7(v_oldTraces_2483_, v_data_2496_, v___y_2494_, v___y_2495_, v___y_2486_, v___y_2487_, v___y_2488_, v___y_2489_);
v___y_2497_ = _res.v0;
v___y_2498_ = _res.v1;
}
if (v___y_2498_ == 0)
{
lean_object* v___y_2499_; uint8_t v___y_2500_; 
lean_dec(v___y_2497_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__8___redArg(v_fst_2491_);
v___y_2499_ = _res.v0;
v___y_2500_ = _res.v1;
}
lean_dec(v_fst_2491_);
struct lean_results_1 _res = {v___y_2499_, v___y_2500_};
return _res;
}
else
{
lean_dec(v_fst_2491_);
struct lean_results_1 _res = {v___y_2497_, v___y_2498_};
return _res;
}
}
v___jp_2505_:
{
uint8_t v_result_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; double v___x_2511_; lean_object* v_data_2512_; 
v_result_2508_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__9(v_fst_2491_);
v___x_2509_ = lean_box(v_result_2508_);
v___x_2510_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2510_, 0, v___x_2509_);
v___x_2511_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_2480_);
lean_inc_ref(v___x_2510_);
lean_inc(v_cls_2478_);
v_data_2512_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2512_, 0, v_cls_2478_);
lean_ctor_set(v_data_2512_, 1, v___x_2510_);
lean_ctor_set(v_data_2512_, 2, v_tag_2480_);
lean_ctor_set_float(v_data_2512_, sizeof(void*)*3, v___x_2511_);
lean_ctor_set_float(v_data_2512_, sizeof(void*)*3 + 8, v___x_2511_);
lean_ctor_set_uint8(v_data_2512_, sizeof(void*)*3 + 16, v_collapsed_2479_);
if (v___x_2504_ == 0)
{
lean_dec_ref_known(v___x_2510_, 1);
lean_dec(v_snd_2502_);
lean_dec(v_fst_2501_);
lean_dec_ref(v_tag_2480_);
lean_dec(v_cls_2478_);
v___y_2494_ = v___y_2506_;
v___y_2495_ = v_a_2507_;
v_data_2496_ = v_data_2512_;
goto v___jp_2493_;
}
else
{
lean_object* v_data_2513_; double v___x_2514_; double v___x_2515_; 
lean_dec_ref_known(v_data_2512_, 3);
v_data_2513_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2513_, 0, v_cls_2478_);
lean_ctor_set(v_data_2513_, 1, v___x_2510_);
lean_ctor_set(v_data_2513_, 2, v_tag_2480_);
v___x_2514_ = lean_unbox_float(v_fst_2501_);
lean_dec(v_fst_2501_);
lean_ctor_set_float(v_data_2513_, sizeof(void*)*3, v___x_2514_);
v___x_2515_ = lean_unbox_float(v_snd_2502_);
lean_dec(v_snd_2502_);
lean_ctor_set_float(v_data_2513_, sizeof(void*)*3 + 8, v___x_2515_);
lean_ctor_set_uint8(v_data_2513_, sizeof(void*)*3 + 16, v_collapsed_2479_);
v___y_2494_ = v___y_2506_;
v___y_2495_ = v_a_2507_;
v_data_2496_ = v_data_2513_;
goto v___jp_2493_;
}
}
v___jp_2516_:
{
lean_object* v_ref_2517_; lean_object* v___x_2518_; 
v_ref_2517_ = lean_ctor_get(v___y_2488_, 2);
lean_inc(v___y_2489_);
lean_inc_ref(v___y_2488_);
lean_inc(v___y_2487_);
lean_inc_ref(v___y_2486_);
lean_inc(v_fst_2491_);
v___x_2518_ = lean_apply_6(v_msg_2484_, v_fst_2491_, v___y_2486_, v___y_2487_, v___y_2488_, v___y_2489_, lean_box(0));
if (lean_ptr_tag(v___x_2518_) == 0)
{
lean_object* v_a_2519_; 
v_a_2519_ = lean_ctor_get(v___x_2518_, 0);
lean_inc(v_a_2519_);
lean_dec_ref_known(v___x_2518_, 1);
v___y_2506_ = v_ref_2517_;
v_a_2507_ = v_a_2519_;
goto v___jp_2505_;
}
else
{
lean_object* v___x_2520_; 
lean_dec_ref_known(v___x_2518_, 1);
v___x_2520_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__1);
v___y_2506_ = v_ref_2517_;
v_a_2507_ = v___x_2520_;
goto v___jp_2505_;
}
}
v___jp_2521_:
{
if (v_clsEnabled_2482_ == 0)
{
if (v___y_2522_ == 0)
{
lean_object* v___x_2523_; lean_object* v_traceState_2524_; lean_object* v_env_2525_; lean_object* v_nextMacroScope_2526_; lean_object* v_ngen_2527_; lean_object* v_auxDeclNGen_2528_; lean_object* v_cache_2529_; lean_object* v_recordedDeps_2530_; lean_object* v_messages_2531_; lean_object* v_infoState_2532_; lean_object* v_snapshotTasks_2533_; lean_object* v___x_2535_; uint8_t v_isShared_2536_; uint8_t v_isSharedCheck_2553_; 
lean_dec(v_snd_2502_);
lean_dec(v_fst_2501_);
lean_dec_ref(v_msg_2484_);
lean_dec_ref(v_tag_2480_);
lean_dec(v_cls_2478_);
v___x_2523_ = lean_st_ref_take(v___y_2489_);
v_traceState_2524_ = lean_ctor_get(v___x_2523_, 4);
v_env_2525_ = lean_ctor_get(v___x_2523_, 0);
v_nextMacroScope_2526_ = lean_ctor_get(v___x_2523_, 1);
v_ngen_2527_ = lean_ctor_get(v___x_2523_, 2);
v_auxDeclNGen_2528_ = lean_ctor_get(v___x_2523_, 3);
v_cache_2529_ = lean_ctor_get(v___x_2523_, 5);
v_recordedDeps_2530_ = lean_ctor_get(v___x_2523_, 6);
v_messages_2531_ = lean_ctor_get(v___x_2523_, 7);
v_infoState_2532_ = lean_ctor_get(v___x_2523_, 8);
v_snapshotTasks_2533_ = lean_ctor_get(v___x_2523_, 9);
v_isSharedCheck_2553_ = !lean_is_exclusive(v___x_2523_);
if (v_isSharedCheck_2553_ == 0)
{
v___x_2535_ = v___x_2523_;
v_isShared_2536_ = v_isSharedCheck_2553_;
goto v_resetjp_2534_;
}
else
{
lean_inc(v_snapshotTasks_2533_);
lean_inc(v_infoState_2532_);
lean_inc(v_messages_2531_);
lean_inc(v_recordedDeps_2530_);
lean_inc(v_cache_2529_);
lean_inc(v_traceState_2524_);
lean_inc(v_auxDeclNGen_2528_);
lean_inc(v_ngen_2527_);
lean_inc(v_nextMacroScope_2526_);
lean_inc(v_env_2525_);
lean_dec(v___x_2523_);
v___x_2535_ = lean_box(0);
v_isShared_2536_ = v_isSharedCheck_2553_;
goto v_resetjp_2534_;
}
v_resetjp_2534_:
{
uint64_t v_tid_2537_; lean_object* v_traces_2538_; lean_object* v___x_2540_; uint8_t v_isShared_2541_; uint8_t v_isSharedCheck_2552_; 
v_tid_2537_ = lean_ctor_get_uint64(v_traceState_2524_, sizeof(void*)*1);
v_traces_2538_ = lean_ctor_get(v_traceState_2524_, 0);
v_isSharedCheck_2552_ = !lean_is_exclusive(v_traceState_2524_);
if (v_isSharedCheck_2552_ == 0)
{
v___x_2540_ = v_traceState_2524_;
v_isShared_2541_ = v_isSharedCheck_2552_;
goto v_resetjp_2539_;
}
else
{
lean_inc(v_traces_2538_);
lean_dec(v_traceState_2524_);
v___x_2540_ = lean_box(0);
v_isShared_2541_ = v_isSharedCheck_2552_;
goto v_resetjp_2539_;
}
v_resetjp_2539_:
{
lean_object* v___x_2542_; lean_object* v___x_2544_; 
v___x_2542_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_2483_, v_traces_2538_);
lean_dec_ref(v_traces_2538_);
if (v_isShared_2541_ == 0)
{
lean_ctor_set(v___x_2540_, 0, v___x_2542_);
v___x_2544_ = v___x_2540_;
goto v_reusejp_2543_;
}
else
{
lean_object* v_reuseFailAlloc_2551_; 
v_reuseFailAlloc_2551_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2551_, 0, v___x_2542_);
lean_ctor_set_uint64(v_reuseFailAlloc_2551_, sizeof(void*)*1, v_tid_2537_);
v___x_2544_ = v_reuseFailAlloc_2551_;
goto v_reusejp_2543_;
}
v_reusejp_2543_:
{
lean_object* v___x_2546_; 
if (v_isShared_2536_ == 0)
{
lean_ctor_set(v___x_2535_, 4, v___x_2544_);
v___x_2546_ = v___x_2535_;
goto v_reusejp_2545_;
}
else
{
lean_object* v_reuseFailAlloc_2550_; 
v_reuseFailAlloc_2550_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2550_, 0, v_env_2525_);
lean_ctor_set(v_reuseFailAlloc_2550_, 1, v_nextMacroScope_2526_);
lean_ctor_set(v_reuseFailAlloc_2550_, 2, v_ngen_2527_);
lean_ctor_set(v_reuseFailAlloc_2550_, 3, v_auxDeclNGen_2528_);
lean_ctor_set(v_reuseFailAlloc_2550_, 4, v___x_2544_);
lean_ctor_set(v_reuseFailAlloc_2550_, 5, v_cache_2529_);
lean_ctor_set(v_reuseFailAlloc_2550_, 6, v_recordedDeps_2530_);
lean_ctor_set(v_reuseFailAlloc_2550_, 7, v_messages_2531_);
lean_ctor_set(v_reuseFailAlloc_2550_, 8, v_infoState_2532_);
lean_ctor_set(v_reuseFailAlloc_2550_, 9, v_snapshotTasks_2533_);
v___x_2546_ = v_reuseFailAlloc_2550_;
goto v_reusejp_2545_;
}
v_reusejp_2545_:
{
lean_object* v___x_2547_; lean_object* v___y_2548_; uint8_t v___y_2549_; 
v___x_2547_ = lean_st_ref_put(v___y_2489_, v___x_2546_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__8___redArg(v_fst_2491_);
v___y_2548_ = _res.v0;
v___y_2549_ = _res.v1;
}
lean_dec(v_fst_2491_);
struct lean_results_1 _res = {v___y_2548_, v___y_2549_};
return _res;
}
}
}
}
}
else
{
goto v___jp_2516_;
}
}
else
{
goto v___jp_2516_;
}
}
v___jp_2554_:
{
double v___x_2556_; double v___x_2557_; double v___x_2558_; uint8_t v___x_2559_; 
v___x_2556_ = lean_unbox_float(v_snd_2502_);
v___x_2557_ = lean_unbox_float(v_fst_2501_);
v___x_2558_ = lean_float_sub(v___x_2556_, v___x_2557_);
v___x_2559_ = lean_float_decLt(v___y_2555_, v___x_2558_);
v___y_2522_ = v___x_2559_;
goto v___jp_2521_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___boxed(lean_object* v_cls_2570_, lean_object* v_collapsed_2571_, lean_object* v_tag_2572_, lean_object* v_opts_2573_, lean_object* v_clsEnabled_2574_, lean_object* v_oldTraces_2575_, lean_object* v_msg_2576_, lean_object* v_resStartStop_2577_, lean_object* v___y_2578_, lean_object* v___y_2579_, lean_object* v___y_2580_, lean_object* v___y_2581_, lean_object* v___y_2582_){
_start:
{
uint8_t v_collapsed_boxed_2583_; uint8_t v_clsEnabled_boxed_2584_; lean_object* v_res_2585_; 
v_collapsed_boxed_2583_ = lean_unbox(v_collapsed_2571_);
v_clsEnabled_boxed_2584_ = lean_unbox(v_clsEnabled_2574_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5(v_cls_2570_, v_collapsed_boxed_2583_, v_tag_2572_, v_opts_2573_, v_clsEnabled_boxed_2584_, v_oldTraces_2575_, v_msg_2576_, v_resStartStop_2577_, v___y_2578_, v___y_2579_, v___y_2580_, v___y_2581_);
v_res_2585_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2585_, 0, _res.v0);
}
lean_dec(v___y_2581_);
lean_dec_ref(v___y_2580_);
lean_dec(v___y_2579_);
lean_dec_ref(v___y_2578_);
lean_dec_ref(v_opts_2573_);
return v_res_2585_;
}
}
static lean_object* _init_l_Lean_mkCasesOn___closed__6(void){
_start:
{
lean_object* v___x_2595_; lean_object* v___x_2596_; lean_object* v___x_2597_; 
v___x_2595_ = ((lean_object*)(l_Lean_mkCasesOn___closed__2));
v___x_2596_ = ((lean_object*)(l_Lean_mkCasesOn___closed__5));
v___x_2597_ = l_Lean_Name_append(v___x_2596_, v___x_2595_);
return v___x_2597_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOn(lean_object* v_declName_2598_, lean_object* v_a_2599_, lean_object* v_a_2600_, lean_object* v_a_2601_, lean_object* v_a_2602_){
_start:
{
lean_object* v_toCold_2604_; lean_object* v_options_2605_; lean_object* v_inheritedTraceOptions_2606_; uint8_t v_hasTrace_2607_; lean_object* v_name_2608_; lean_object* v_decl_2610_; lean_object* v___y_2611_; lean_object* v___y_2612_; lean_object* v___y_2613_; lean_object* v___y_2614_; 
v_toCold_2604_ = lean_ctor_get(v_a_2601_, 0);
v_options_2605_ = lean_ctor_get(v_toCold_2604_, 2);
v_inheritedTraceOptions_2606_ = lean_ctor_get(v_toCold_2604_, 11);
v_hasTrace_2607_ = lean_ctor_get_uint8(v_options_2605_, sizeof(void*)*1);
lean_inc(v_declName_2598_);
v_name_2608_ = l_Lean_mkCasesOnName(v_declName_2598_);
if (v_hasTrace_2607_ == 0)
{
lean_object* v___y_2658_; uint8_t v___y_2659_; 
lean_inc(v_declName_2598_);
{
struct lean_results_1 _res = l_Lean_mkCasesOnViaProjs_x3f(v_declName_2598_, v_a_2599_, v_a_2600_, v_a_2601_, v_a_2602_);
v___y_2658_ = _res.v0;
v___y_2659_ = _res.v1;
}
if (v___y_2659_ == 0)
{
if (!lean_is_scalar(v___y_2658_))
{
lean_object* v_val_2663_; 
lean_dec(v_declName_2598_);
v_val_2663_ = lean_ctor_get(v___y_2658_, 0);
lean_inc(v_val_2663_);
lean_dec_ref_known(v___y_2658_, 1);
v_decl_2610_ = v_val_2663_;
v___y_2611_ = v_a_2599_;
v___y_2612_ = v_a_2600_;
v___y_2613_ = v_a_2601_;
v___y_2614_ = v_a_2602_;
goto v___jp_2609_;
}
else
{
lean_object* v___y_2660_; uint8_t v___y_2661_; 
{
struct lean_results_1 _res = l_Lean_mkCasesOnFromRec(v_declName_2598_, v_a_2599_, v_a_2600_, v_a_2601_, v_a_2602_);
v___y_2660_ = _res.v0;
v___y_2661_ = _res.v1;
}
if (v___y_2661_ == 0)
{
v_decl_2610_ = v___y_2660_;
v___y_2611_ = v_a_2599_;
v___y_2612_ = v_a_2600_;
v___y_2613_ = v_a_2601_;
v___y_2614_ = v_a_2602_;
goto v___jp_2609_;
}
else
{
uint8_t v_tag_2662_; 
lean_dec(v_name_2608_);
v_tag_2662_ = 1;
struct lean_results_1 _res = {v___y_2660_, v_tag_2662_};
return _res;
}
}
}
else
{
uint8_t v_tag_2664_; 
lean_dec(v_name_2608_);
lean_dec(v_declName_2598_);
v_tag_2664_ = 1;
struct lean_results_1 _res = {v___y_2658_, v_tag_2664_};
return _res;
}
}
else
{
lean_object* v___f_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; uint8_t v___x_2669_; lean_object* v___y_2671_; lean_object* v___y_2672_; lean_object* v_a_2673_; lean_object* v___y_2684_; lean_object* v___y_2685_; lean_object* v_a_2686_; lean_object* v___y_2689_; lean_object* v___y_2690_; lean_object* v___y_2691_; lean_object* v___y_2702_; lean_object* v___y_2703_; lean_object* v_a_2704_; lean_object* v___y_2718_; lean_object* v___y_2719_; lean_object* v_a_2720_; lean_object* v___y_2723_; lean_object* v___y_2724_; lean_object* v___y_2725_; 
lean_inc(v_declName_2598_);
v___f_2665_ = lean_alloc_closure((void*)(l_Lean_mkCasesOn___lam__0___boxed), 7, 1);
lean_closure_set(v___f_2665_, 0, v_declName_2598_);
v___x_2666_ = ((lean_object*)(l_Lean_mkCasesOn___closed__2));
v___x_2667_ = ((lean_object*)(l_Lean_mkCasesOn___closed__3));
v___x_2668_ = lean_obj_once(&l_Lean_mkCasesOn___closed__6, &l_Lean_mkCasesOn___closed__6_once, _init_l_Lean_mkCasesOn___closed__6);
v___x_2669_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2606_, v_options_2605_, v___x_2668_);
if (v___x_2669_ == 0)
{
lean_object* v___x_2756_; uint8_t v___x_2757_; lean_object* v_decl_2759_; lean_object* v___y_2760_; lean_object* v___y_2761_; lean_object* v___y_2762_; lean_object* v___y_2763_; 
v___x_2756_ = l_Lean_trace_profiler;
v___x_2757_ = l_Lean_Option_get___at___00Lean_mkCasesOn_spec__4(v_options_2605_, v___x_2756_);
if (v___x_2757_ == 0)
{
lean_object* v___y_2807_; uint8_t v___y_2808_; 
lean_dec_ref(v___f_2665_);
lean_inc(v_declName_2598_);
{
struct lean_results_1 _res = l_Lean_mkCasesOnViaProjs_x3f(v_declName_2598_, v_a_2599_, v_a_2600_, v_a_2601_, v_a_2602_);
v___y_2807_ = _res.v0;
v___y_2808_ = _res.v1;
}
if (v___y_2808_ == 0)
{
if (!lean_is_scalar(v___y_2807_))
{
lean_object* v_val_2812_; 
lean_dec(v_declName_2598_);
v_val_2812_ = lean_ctor_get(v___y_2807_, 0);
lean_inc(v_val_2812_);
lean_dec_ref_known(v___y_2807_, 1);
v_decl_2759_ = v_val_2812_;
v___y_2760_ = v_a_2599_;
v___y_2761_ = v_a_2600_;
v___y_2762_ = v_a_2601_;
v___y_2763_ = v_a_2602_;
goto v___jp_2758_;
}
else
{
lean_object* v___y_2809_; uint8_t v___y_2810_; 
{
struct lean_results_1 _res = l_Lean_mkCasesOnFromRec(v_declName_2598_, v_a_2599_, v_a_2600_, v_a_2601_, v_a_2602_);
v___y_2809_ = _res.v0;
v___y_2810_ = _res.v1;
}
if (v___y_2810_ == 0)
{
v_decl_2759_ = v___y_2809_;
v___y_2760_ = v_a_2599_;
v___y_2761_ = v_a_2600_;
v___y_2762_ = v_a_2601_;
v___y_2763_ = v_a_2602_;
goto v___jp_2758_;
}
else
{
uint8_t v_tag_2811_; 
lean_dec(v_name_2608_);
v_tag_2811_ = 1;
struct lean_results_1 _res = {v___y_2809_, v_tag_2811_};
return _res;
}
}
}
else
{
uint8_t v_tag_2813_; 
lean_dec(v_name_2608_);
lean_dec(v_declName_2598_);
v_tag_2813_ = 1;
struct lean_results_1 _res = {v___y_2807_, v_tag_2813_};
return _res;
}
}
else
{
goto v___jp_2735_;
}
v___jp_2758_:
{
lean_object* v___x_2764_; lean_object* v___y_2765_; uint8_t v___y_2766_; 
v___x_2764_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2764_, 0, v_decl_2759_);
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_2764_, v___x_2757_, v___y_2762_, v___y_2763_);
v___y_2765_ = _res.v0;
v___y_2766_ = _res.v1;
}
if (v___y_2766_ == 0)
{
lean_object* v___y_2767_; uint8_t v___y_2768_; lean_object* v___x_2769_; lean_object* v_env_2770_; lean_object* v_nextMacroScope_2771_; lean_object* v_ngen_2772_; lean_object* v_auxDeclNGen_2773_; lean_object* v_traceState_2774_; lean_object* v_recordedDeps_2775_; lean_object* v_messages_2776_; lean_object* v_infoState_2777_; lean_object* v_snapshotTasks_2778_; lean_object* v___x_2780_; uint8_t v_isShared_2781_; uint8_t v_isSharedCheck_2805_; 
lean_dec(v___y_2765_);
lean_inc(v_name_2608_);
{
struct lean_results_1 _res = l_Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0(v_name_2608_, v___y_2760_, v___y_2761_, v___y_2762_, v___y_2763_);
v___y_2767_ = _res.v0;
v___y_2768_ = _res.v1;
}
lean_dec(v___y_2767_);
v___x_2769_ = lean_st_ref_take(v___y_2763_);
v_env_2770_ = lean_ctor_get(v___x_2769_, 0);
v_nextMacroScope_2771_ = lean_ctor_get(v___x_2769_, 1);
v_ngen_2772_ = lean_ctor_get(v___x_2769_, 2);
v_auxDeclNGen_2773_ = lean_ctor_get(v___x_2769_, 3);
v_traceState_2774_ = lean_ctor_get(v___x_2769_, 4);
v_recordedDeps_2775_ = lean_ctor_get(v___x_2769_, 6);
v_messages_2776_ = lean_ctor_get(v___x_2769_, 7);
v_infoState_2777_ = lean_ctor_get(v___x_2769_, 8);
v_snapshotTasks_2778_ = lean_ctor_get(v___x_2769_, 9);
v_isSharedCheck_2805_ = !lean_is_exclusive(v___x_2769_);
if (v_isSharedCheck_2805_ == 0)
{
lean_object* v_unused_2806_; 
v_unused_2806_ = lean_ctor_get(v___x_2769_, 5);
lean_dec(v_unused_2806_);
v___x_2780_ = v___x_2769_;
v_isShared_2781_ = v_isSharedCheck_2805_;
goto v_resetjp_2779_;
}
else
{
lean_inc(v_snapshotTasks_2778_);
lean_inc(v_infoState_2777_);
lean_inc(v_messages_2776_);
lean_inc(v_recordedDeps_2775_);
lean_inc(v_traceState_2774_);
lean_inc(v_auxDeclNGen_2773_);
lean_inc(v_ngen_2772_);
lean_inc(v_nextMacroScope_2771_);
lean_inc(v_env_2770_);
lean_dec(v___x_2769_);
v___x_2780_ = lean_box(0);
v_isShared_2781_ = v_isSharedCheck_2805_;
goto v_resetjp_2779_;
}
v_resetjp_2779_:
{
lean_object* v___x_2782_; lean_object* v___x_2783_; lean_object* v___x_2785_; 
lean_inc(v_name_2608_);
v___x_2782_ = l_Lean_markAuxRecursor(v_env_2770_, v_name_2608_);
v___x_2783_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1);
if (v_isShared_2781_ == 0)
{
lean_ctor_set(v___x_2780_, 5, v___x_2783_);
lean_ctor_set(v___x_2780_, 0, v___x_2782_);
v___x_2785_ = v___x_2780_;
goto v_reusejp_2784_;
}
else
{
lean_object* v_reuseFailAlloc_2804_; 
v_reuseFailAlloc_2804_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2804_, 0, v___x_2782_);
lean_ctor_set(v_reuseFailAlloc_2804_, 1, v_nextMacroScope_2771_);
lean_ctor_set(v_reuseFailAlloc_2804_, 2, v_ngen_2772_);
lean_ctor_set(v_reuseFailAlloc_2804_, 3, v_auxDeclNGen_2773_);
lean_ctor_set(v_reuseFailAlloc_2804_, 4, v_traceState_2774_);
lean_ctor_set(v_reuseFailAlloc_2804_, 5, v___x_2783_);
lean_ctor_set(v_reuseFailAlloc_2804_, 6, v_recordedDeps_2775_);
lean_ctor_set(v_reuseFailAlloc_2804_, 7, v_messages_2776_);
lean_ctor_set(v_reuseFailAlloc_2804_, 8, v_infoState_2777_);
lean_ctor_set(v_reuseFailAlloc_2804_, 9, v_snapshotTasks_2778_);
v___x_2785_ = v_reuseFailAlloc_2804_;
goto v_reusejp_2784_;
}
v_reusejp_2784_:
{
lean_object* v___x_2786_; lean_object* v___x_2787_; lean_object* v_mctx_2788_; lean_object* v_zetaDeltaFVarIds_2789_; lean_object* v_postponed_2790_; lean_object* v_diag_2791_; lean_object* v___x_2793_; uint8_t v_isShared_2794_; uint8_t v_isSharedCheck_2802_; 
v___x_2786_ = lean_st_ref_put(v___y_2763_, v___x_2785_);
v___x_2787_ = lean_st_ref_take(v___y_2761_);
v_mctx_2788_ = lean_ctor_get(v___x_2787_, 0);
v_zetaDeltaFVarIds_2789_ = lean_ctor_get(v___x_2787_, 2);
v_postponed_2790_ = lean_ctor_get(v___x_2787_, 3);
v_diag_2791_ = lean_ctor_get(v___x_2787_, 4);
v_isSharedCheck_2802_ = !lean_is_exclusive(v___x_2787_);
if (v_isSharedCheck_2802_ == 0)
{
lean_object* v_unused_2803_; 
v_unused_2803_ = lean_ctor_get(v___x_2787_, 1);
lean_dec(v_unused_2803_);
v___x_2793_ = v___x_2787_;
v_isShared_2794_ = v_isSharedCheck_2802_;
goto v_resetjp_2792_;
}
else
{
lean_inc(v_diag_2791_);
lean_inc(v_postponed_2790_);
lean_inc(v_zetaDeltaFVarIds_2789_);
lean_inc(v_mctx_2788_);
lean_dec(v___x_2787_);
v___x_2793_ = lean_box(0);
v_isShared_2794_ = v_isSharedCheck_2802_;
goto v_resetjp_2792_;
}
v_resetjp_2792_:
{
lean_object* v___x_2795_; lean_object* v___x_2797_; 
v___x_2795_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6);
if (v_isShared_2794_ == 0)
{
lean_ctor_set(v___x_2793_, 1, v___x_2795_);
v___x_2797_ = v___x_2793_;
goto v_reusejp_2796_;
}
else
{
lean_object* v_reuseFailAlloc_2801_; 
v_reuseFailAlloc_2801_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2801_, 0, v_mctx_2788_);
lean_ctor_set(v_reuseFailAlloc_2801_, 1, v___x_2795_);
lean_ctor_set(v_reuseFailAlloc_2801_, 2, v_zetaDeltaFVarIds_2789_);
lean_ctor_set(v_reuseFailAlloc_2801_, 3, v_postponed_2790_);
lean_ctor_set(v_reuseFailAlloc_2801_, 4, v_diag_2791_);
v___x_2797_ = v_reuseFailAlloc_2801_;
goto v_reusejp_2796_;
}
v_reusejp_2796_:
{
lean_object* v___x_2798_; 
v___x_2798_ = lean_st_ref_put(v___y_2761_, v___x_2797_);
return l_Lean_enableRealizationsForConst(v_name_2608_, v___y_2762_, v___y_2763_);
}
}
}
}
}
else
{
lean_dec(v_name_2608_);
struct lean_results_1 _res = {v___y_2765_, v___y_2766_};
return _res;
}
}
}
else
{
goto v___jp_2735_;
}
v___jp_2670_:
{
lean_object* v___x_2674_; double v___x_2675_; double v___x_2676_; lean_object* v___x_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; 
v___x_2674_ = lean_io_get_num_heartbeats();
v___x_2675_ = lean_float_of_nat(v___y_2672_);
lean_dec(v___y_2672_);
v___x_2676_ = lean_float_of_nat(v___x_2674_);
lean_dec(v___x_2674_);
v___x_2677_ = lean_box_float(v___x_2675_);
v___x_2678_ = lean_box_float(v___x_2676_);
v___x_2679_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2679_, 0, v___x_2677_);
lean_ctor_set(v___x_2679_, 1, v___x_2678_);
v___x_2680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2680_, 0, v_a_2673_);
lean_ctor_set(v___x_2680_, 1, v___x_2679_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5(v___x_2666_, v_hasTrace_2607_, v___x_2667_, v_options_2605_, v___x_2669_, v___y_2671_, v___f_2665_, v___x_2680_, v_a_2599_, v_a_2600_, v_a_2601_, v_a_2602_);
}
v___jp_2683_:
{
lean_object* v___x_2687_; 
v___x_2687_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2687_, 0, v_a_2686_);
v___y_2671_ = v___y_2685_;
v___y_2672_ = v___y_2684_;
v_a_2673_ = v___x_2687_;
goto v___jp_2670_;
}
v___jp_2688_:
{
if (lean_ptr_tag(v___y_2691_) == 0)
{
lean_object* v_a_2692_; lean_object* v___x_2694_; uint8_t v_isShared_2695_; uint8_t v_isSharedCheck_2699_; 
v_a_2692_ = lean_ctor_get(v___y_2691_, 0);
v_isSharedCheck_2699_ = !lean_is_exclusive(v___y_2691_);
if (v_isSharedCheck_2699_ == 0)
{
v___x_2694_ = v___y_2691_;
v_isShared_2695_ = v_isSharedCheck_2699_;
goto v_resetjp_2693_;
}
else
{
lean_inc(v_a_2692_);
lean_dec(v___y_2691_);
v___x_2694_ = lean_box(0);
v_isShared_2695_ = v_isSharedCheck_2699_;
goto v_resetjp_2693_;
}
v_resetjp_2693_:
{
lean_object* v___x_2697_; 
if (v_isShared_2695_ == 0)
{
lean_ctor_set_tag(v___x_2694_, 1);
v___x_2697_ = v___x_2694_;
goto v_reusejp_2696_;
}
else
{
lean_object* v_reuseFailAlloc_2698_; 
v_reuseFailAlloc_2698_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2698_, 0, v_a_2692_);
v___x_2697_ = v_reuseFailAlloc_2698_;
goto v_reusejp_2696_;
}
v_reusejp_2696_:
{
v___y_2671_ = v___y_2690_;
v___y_2672_ = v___y_2689_;
v_a_2673_ = v___x_2697_;
goto v___jp_2670_;
}
}
}
else
{
lean_object* v_a_2700_; 
v_a_2700_ = lean_ctor_get(v___y_2691_, 0);
lean_inc(v_a_2700_);
lean_dec_ref_known(v___y_2691_, 1);
v___y_2684_ = v___y_2689_;
v___y_2685_ = v___y_2690_;
v_a_2686_ = v_a_2700_;
goto v___jp_2683_;
}
}
v___jp_2701_:
{
lean_object* v___x_2705_; double v___x_2706_; double v___x_2707_; double v___x_2708_; double v___x_2709_; double v___x_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; lean_object* v___x_2713_; lean_object* v___x_2714_; 
v___x_2705_ = lean_io_mono_nanos_now();
v___x_2706_ = lean_float_of_nat(v___y_2703_);
lean_dec(v___y_2703_);
v___x_2707_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2708_ = lean_float_div(v___x_2706_, v___x_2707_);
v___x_2709_ = lean_float_of_nat(v___x_2705_);
lean_dec(v___x_2705_);
v___x_2710_ = lean_float_div(v___x_2709_, v___x_2707_);
v___x_2711_ = lean_box_float(v___x_2708_);
v___x_2712_ = lean_box_float(v___x_2710_);
v___x_2713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2713_, 0, v___x_2711_);
lean_ctor_set(v___x_2713_, 1, v___x_2712_);
v___x_2714_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2714_, 0, v_a_2704_);
lean_ctor_set(v___x_2714_, 1, v___x_2713_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5(v___x_2666_, v_hasTrace_2607_, v___x_2667_, v_options_2605_, v___x_2669_, v___y_2702_, v___f_2665_, v___x_2714_, v_a_2599_, v_a_2600_, v_a_2601_, v_a_2602_);
}
v___jp_2717_:
{
lean_object* v___x_2721_; 
v___x_2721_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2721_, 0, v_a_2720_);
v___y_2702_ = v___y_2718_;
v___y_2703_ = v___y_2719_;
v_a_2704_ = v___x_2721_;
goto v___jp_2701_;
}
v___jp_2722_:
{
if (lean_ptr_tag(v___y_2725_) == 0)
{
lean_object* v_a_2726_; lean_object* v___x_2728_; uint8_t v_isShared_2729_; uint8_t v_isSharedCheck_2733_; 
v_a_2726_ = lean_ctor_get(v___y_2725_, 0);
v_isSharedCheck_2733_ = !lean_is_exclusive(v___y_2725_);
if (v_isSharedCheck_2733_ == 0)
{
v___x_2728_ = v___y_2725_;
v_isShared_2729_ = v_isSharedCheck_2733_;
goto v_resetjp_2727_;
}
else
{
lean_inc(v_a_2726_);
lean_dec(v___y_2725_);
v___x_2728_ = lean_box(0);
v_isShared_2729_ = v_isSharedCheck_2733_;
goto v_resetjp_2727_;
}
v_resetjp_2727_:
{
lean_object* v___x_2731_; 
if (v_isShared_2729_ == 0)
{
lean_ctor_set_tag(v___x_2728_, 1);
v___x_2731_ = v___x_2728_;
goto v_reusejp_2730_;
}
else
{
lean_object* v_reuseFailAlloc_2732_; 
v_reuseFailAlloc_2732_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2732_, 0, v_a_2726_);
v___x_2731_ = v_reuseFailAlloc_2732_;
goto v_reusejp_2730_;
}
v_reusejp_2730_:
{
v___y_2702_ = v___y_2723_;
v___y_2703_ = v___y_2724_;
v_a_2704_ = v___x_2731_;
goto v___jp_2701_;
}
}
}
else
{
lean_object* v_a_2734_; 
v_a_2734_ = lean_ctor_get(v___y_2725_, 0);
lean_inc(v_a_2734_);
lean_dec_ref_known(v___y_2725_, 1);
v___y_2718_ = v___y_2723_;
v___y_2719_ = v___y_2724_;
v_a_2720_ = v_a_2734_;
goto v___jp_2717_;
}
}
v___jp_2735_:
{
lean_object* v___y_2736_; uint8_t v___y_2737_; lean_object* v___x_2738_; uint8_t v___x_2739_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg(v_a_2602_);
v___y_2736_ = _res.v0;
v___y_2737_ = _res.v1;
}
v___x_2738_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2739_ = l_Lean_Option_get___at___00Lean_mkCasesOn_spec__4(v_options_2605_, v___x_2738_);
if (v___x_2739_ == 0)
{
lean_object* v___x_2740_; lean_object* v___y_2741_; uint8_t v___y_2742_; 
v___x_2740_ = lean_io_mono_nanos_now();
lean_inc(v_declName_2598_);
{
struct lean_results_1 _res = l_Lean_mkCasesOnViaProjs_x3f(v_declName_2598_, v_a_2599_, v_a_2600_, v_a_2601_, v_a_2602_);
v___y_2741_ = _res.v0;
v___y_2742_ = _res.v1;
}
if (v___y_2742_ == 0)
{
if (!lean_is_scalar(v___y_2741_))
{
lean_object* v_val_2746_; lean_object* v___x_2747_; 
lean_dec(v_declName_2598_);
v_val_2746_ = lean_ctor_get(v___y_2741_, 0);
lean_inc(v_val_2746_);
lean_dec_ref_known(v___y_2741_, 1);
{
struct lean_results_1 _res = l_Lean_mkCasesOn___lam__2(v___x_2739_, v_name_2608_, v_val_2746_, v_a_2599_, v_a_2600_, v_a_2601_, v_a_2602_);
v___x_2747_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2747_, 0, _res.v0);
}
v___y_2723_ = v___y_2736_;
v___y_2724_ = v___x_2740_;
v___y_2725_ = v___x_2747_;
goto v___jp_2722_;
}
else
{
lean_object* v___y_2743_; uint8_t v___y_2744_; 
{
struct lean_results_1 _res = l_Lean_mkCasesOnFromRec(v_declName_2598_, v_a_2599_, v_a_2600_, v_a_2601_, v_a_2602_);
v___y_2743_ = _res.v0;
v___y_2744_ = _res.v1;
}
if (v___y_2744_ == 0)
{
lean_object* v___x_2745_; 
{
struct lean_results_1 _res = l_Lean_mkCasesOn___lam__2(v___x_2739_, v_name_2608_, v___y_2743_, v_a_2599_, v_a_2600_, v_a_2601_, v_a_2602_);
v___x_2745_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2745_, 0, _res.v0);
}
v___y_2723_ = v___y_2736_;
v___y_2724_ = v___x_2740_;
v___y_2725_ = v___x_2745_;
goto v___jp_2722_;
}
else
{
lean_dec(v_name_2608_);
v___y_2718_ = v___y_2736_;
v___y_2719_ = v___x_2740_;
v_a_2720_ = v___y_2743_;
goto v___jp_2717_;
}
}
}
else
{
lean_dec(v_name_2608_);
lean_dec(v_declName_2598_);
v___y_2718_ = v___y_2736_;
v___y_2719_ = v___x_2740_;
v_a_2720_ = v___y_2741_;
goto v___jp_2717_;
}
}
else
{
lean_object* v___x_2748_; lean_object* v___y_2749_; uint8_t v___y_2750_; 
v___x_2748_ = lean_io_get_num_heartbeats();
lean_inc(v_declName_2598_);
{
struct lean_results_1 _res = l_Lean_mkCasesOnViaProjs_x3f(v_declName_2598_, v_a_2599_, v_a_2600_, v_a_2601_, v_a_2602_);
v___y_2749_ = _res.v0;
v___y_2750_ = _res.v1;
}
if (v___y_2750_ == 0)
{
if (!lean_is_scalar(v___y_2749_))
{
lean_object* v_val_2754_; lean_object* v___x_2755_; 
lean_dec(v_declName_2598_);
v_val_2754_ = lean_ctor_get(v___y_2749_, 0);
lean_inc(v_val_2754_);
lean_dec_ref_known(v___y_2749_, 1);
{
struct lean_results_1 _res = l_Lean_mkCasesOn___lam__1(v_name_2608_, v_val_2754_, v_a_2599_, v_a_2600_, v_a_2601_, v_a_2602_);
v___x_2755_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2755_, 0, _res.v0);
}
v___y_2689_ = v___x_2748_;
v___y_2690_ = v___y_2736_;
v___y_2691_ = v___x_2755_;
goto v___jp_2688_;
}
else
{
lean_object* v___y_2751_; uint8_t v___y_2752_; 
{
struct lean_results_1 _res = l_Lean_mkCasesOnFromRec(v_declName_2598_, v_a_2599_, v_a_2600_, v_a_2601_, v_a_2602_);
v___y_2751_ = _res.v0;
v___y_2752_ = _res.v1;
}
if (v___y_2752_ == 0)
{
lean_object* v___x_2753_; 
{
struct lean_results_1 _res = l_Lean_mkCasesOn___lam__1(v_name_2608_, v___y_2751_, v_a_2599_, v_a_2600_, v_a_2601_, v_a_2602_);
v___x_2753_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2753_, 0, _res.v0);
}
v___y_2689_ = v___x_2748_;
v___y_2690_ = v___y_2736_;
v___y_2691_ = v___x_2753_;
goto v___jp_2688_;
}
else
{
lean_dec(v_name_2608_);
v___y_2684_ = v___x_2748_;
v___y_2685_ = v___y_2736_;
v_a_2686_ = v___y_2751_;
goto v___jp_2683_;
}
}
}
else
{
lean_dec(v_name_2608_);
lean_dec(v_declName_2598_);
v___y_2684_ = v___x_2748_;
v___y_2685_ = v___y_2736_;
v_a_2686_ = v___y_2749_;
goto v___jp_2683_;
}
}
}
}
v___jp_2609_:
{
lean_object* v___x_2615_; lean_object* v___y_2616_; uint8_t v___y_2617_; 
v___x_2615_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2615_, 0, v_decl_2610_);
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_2615_, v_hasTrace_2607_, v___y_2613_, v___y_2614_);
v___y_2616_ = _res.v0;
v___y_2617_ = _res.v1;
}
if (v___y_2617_ == 0)
{
lean_object* v___y_2618_; uint8_t v___y_2619_; lean_object* v___x_2620_; lean_object* v_env_2621_; lean_object* v_nextMacroScope_2622_; lean_object* v_ngen_2623_; lean_object* v_auxDeclNGen_2624_; lean_object* v_traceState_2625_; lean_object* v_recordedDeps_2626_; lean_object* v_messages_2627_; lean_object* v_infoState_2628_; lean_object* v_snapshotTasks_2629_; lean_object* v___x_2631_; uint8_t v_isShared_2632_; uint8_t v_isSharedCheck_2656_; 
lean_dec(v___y_2616_);
lean_inc(v_name_2608_);
{
struct lean_results_1 _res = l_Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0(v_name_2608_, v___y_2611_, v___y_2612_, v___y_2613_, v___y_2614_);
v___y_2618_ = _res.v0;
v___y_2619_ = _res.v1;
}
lean_dec(v___y_2618_);
v___x_2620_ = lean_st_ref_take(v___y_2614_);
v_env_2621_ = lean_ctor_get(v___x_2620_, 0);
v_nextMacroScope_2622_ = lean_ctor_get(v___x_2620_, 1);
v_ngen_2623_ = lean_ctor_get(v___x_2620_, 2);
v_auxDeclNGen_2624_ = lean_ctor_get(v___x_2620_, 3);
v_traceState_2625_ = lean_ctor_get(v___x_2620_, 4);
v_recordedDeps_2626_ = lean_ctor_get(v___x_2620_, 6);
v_messages_2627_ = lean_ctor_get(v___x_2620_, 7);
v_infoState_2628_ = lean_ctor_get(v___x_2620_, 8);
v_snapshotTasks_2629_ = lean_ctor_get(v___x_2620_, 9);
v_isSharedCheck_2656_ = !lean_is_exclusive(v___x_2620_);
if (v_isSharedCheck_2656_ == 0)
{
lean_object* v_unused_2657_; 
v_unused_2657_ = lean_ctor_get(v___x_2620_, 5);
lean_dec(v_unused_2657_);
v___x_2631_ = v___x_2620_;
v_isShared_2632_ = v_isSharedCheck_2656_;
goto v_resetjp_2630_;
}
else
{
lean_inc(v_snapshotTasks_2629_);
lean_inc(v_infoState_2628_);
lean_inc(v_messages_2627_);
lean_inc(v_recordedDeps_2626_);
lean_inc(v_traceState_2625_);
lean_inc(v_auxDeclNGen_2624_);
lean_inc(v_ngen_2623_);
lean_inc(v_nextMacroScope_2622_);
lean_inc(v_env_2621_);
lean_dec(v___x_2620_);
v___x_2631_ = lean_box(0);
v_isShared_2632_ = v_isSharedCheck_2656_;
goto v_resetjp_2630_;
}
v_resetjp_2630_:
{
lean_object* v___x_2633_; lean_object* v___x_2634_; lean_object* v___x_2636_; 
lean_inc(v_name_2608_);
v___x_2633_ = l_Lean_markAuxRecursor(v_env_2621_, v_name_2608_);
v___x_2634_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1);
if (v_isShared_2632_ == 0)
{
lean_ctor_set(v___x_2631_, 5, v___x_2634_);
lean_ctor_set(v___x_2631_, 0, v___x_2633_);
v___x_2636_ = v___x_2631_;
goto v_reusejp_2635_;
}
else
{
lean_object* v_reuseFailAlloc_2655_; 
v_reuseFailAlloc_2655_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2655_, 0, v___x_2633_);
lean_ctor_set(v_reuseFailAlloc_2655_, 1, v_nextMacroScope_2622_);
lean_ctor_set(v_reuseFailAlloc_2655_, 2, v_ngen_2623_);
lean_ctor_set(v_reuseFailAlloc_2655_, 3, v_auxDeclNGen_2624_);
lean_ctor_set(v_reuseFailAlloc_2655_, 4, v_traceState_2625_);
lean_ctor_set(v_reuseFailAlloc_2655_, 5, v___x_2634_);
lean_ctor_set(v_reuseFailAlloc_2655_, 6, v_recordedDeps_2626_);
lean_ctor_set(v_reuseFailAlloc_2655_, 7, v_messages_2627_);
lean_ctor_set(v_reuseFailAlloc_2655_, 8, v_infoState_2628_);
lean_ctor_set(v_reuseFailAlloc_2655_, 9, v_snapshotTasks_2629_);
v___x_2636_ = v_reuseFailAlloc_2655_;
goto v_reusejp_2635_;
}
v_reusejp_2635_:
{
lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v_mctx_2639_; lean_object* v_zetaDeltaFVarIds_2640_; lean_object* v_postponed_2641_; lean_object* v_diag_2642_; lean_object* v___x_2644_; uint8_t v_isShared_2645_; uint8_t v_isSharedCheck_2653_; 
v___x_2637_ = lean_st_ref_put(v___y_2614_, v___x_2636_);
v___x_2638_ = lean_st_ref_take(v___y_2612_);
v_mctx_2639_ = lean_ctor_get(v___x_2638_, 0);
v_zetaDeltaFVarIds_2640_ = lean_ctor_get(v___x_2638_, 2);
v_postponed_2641_ = lean_ctor_get(v___x_2638_, 3);
v_diag_2642_ = lean_ctor_get(v___x_2638_, 4);
v_isSharedCheck_2653_ = !lean_is_exclusive(v___x_2638_);
if (v_isSharedCheck_2653_ == 0)
{
lean_object* v_unused_2654_; 
v_unused_2654_ = lean_ctor_get(v___x_2638_, 1);
lean_dec(v_unused_2654_);
v___x_2644_ = v___x_2638_;
v_isShared_2645_ = v_isSharedCheck_2653_;
goto v_resetjp_2643_;
}
else
{
lean_inc(v_diag_2642_);
lean_inc(v_postponed_2641_);
lean_inc(v_zetaDeltaFVarIds_2640_);
lean_inc(v_mctx_2639_);
lean_dec(v___x_2638_);
v___x_2644_ = lean_box(0);
v_isShared_2645_ = v_isSharedCheck_2653_;
goto v_resetjp_2643_;
}
v_resetjp_2643_:
{
lean_object* v___x_2646_; lean_object* v___x_2648_; 
v___x_2646_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6);
if (v_isShared_2645_ == 0)
{
lean_ctor_set(v___x_2644_, 1, v___x_2646_);
v___x_2648_ = v___x_2644_;
goto v_reusejp_2647_;
}
else
{
lean_object* v_reuseFailAlloc_2652_; 
v_reuseFailAlloc_2652_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2652_, 0, v_mctx_2639_);
lean_ctor_set(v_reuseFailAlloc_2652_, 1, v___x_2646_);
lean_ctor_set(v_reuseFailAlloc_2652_, 2, v_zetaDeltaFVarIds_2640_);
lean_ctor_set(v_reuseFailAlloc_2652_, 3, v_postponed_2641_);
lean_ctor_set(v_reuseFailAlloc_2652_, 4, v_diag_2642_);
v___x_2648_ = v_reuseFailAlloc_2652_;
goto v_reusejp_2647_;
}
v_reusejp_2647_:
{
lean_object* v___x_2649_; 
v___x_2649_ = lean_st_ref_put(v___y_2612_, v___x_2648_);
return l_Lean_enableRealizationsForConst(v_name_2608_, v___y_2613_, v___y_2614_);
}
}
}
}
}
else
{
lean_dec(v_name_2608_);
struct lean_results_1 _res = {v___y_2616_, v___y_2617_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOn___boxed(lean_object* v_declName_2814_, lean_object* v_a_2815_, lean_object* v_a_2816_, lean_object* v_a_2817_, lean_object* v_a_2818_, lean_object* v_a_2819_){
_start:
{
lean_object* v_res_2820_; 
{
struct lean_results_1 _res = l_Lean_mkCasesOn(v_declName_2814_, v_a_2815_, v_a_2816_, v_a_2817_, v_a_2818_);
v_res_2820_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2820_, 0, _res.v0);
}
lean_dec(v_a_2818_);
lean_dec_ref(v_a_2817_);
lean_dec(v_a_2816_);
lean_dec_ref(v_a_2815_);
return v_res_2820_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1_spec__2(lean_object* v_00_u03b2_2821_){
_start:
{
lean_object* v___x_2822_; 
v___x_2822_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__2);
return v___x_2822_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1___redArg(){
_start:
{
lean_object* v___x_2824_; 
v___x_2824_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__2);
return v___x_2824_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1___redArg___boxed(lean_object* v___dummy_2825_){
_start:
{
lean_object* v_res_2826_; 
v_res_2826_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1___redArg();
return v_res_2826_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1(lean_object* v_00_u03b2_2827_){
_start:
{
lean_object* v___x_2828_; 
v___x_2828_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__2);
return v___x_2828_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__8(lean_object* v_00_u03b1_2829_, lean_object* v_x_2830_, lean_object* v___y_2831_, lean_object* v___y_2832_, lean_object* v___y_2833_, lean_object* v___y_2834_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__8___redArg(v_x_2830_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__8___boxed(lean_object* v_00_u03b1_2838_, lean_object* v_x_2839_, lean_object* v___y_2840_, lean_object* v___y_2841_, lean_object* v___y_2842_, lean_object* v___y_2843_, lean_object* v___y_2844_){
_start:
{
lean_object* v_res_2845_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__8(v_00_u03b1_2838_, v_x_2839_, v___y_2840_, v___y_2841_, v___y_2842_, v___y_2843_);
v_res_2845_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2845_, 0, _res.v0);
}
lean_dec(v___y_2843_);
lean_dec_ref(v___y_2842_);
lean_dec(v___y_2841_);
lean_dec_ref(v___y_2840_);
lean_dec_ref(v_x_2839_);
return v_res_2845_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0(lean_object* v_declName_2846_, uint8_t v_s_2847_, lean_object* v___y_2848_, lean_object* v___y_2849_, lean_object* v___y_2850_, lean_object* v___y_2851_){
_start:
{
return l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg(v_declName_2846_, v_s_2847_, v___y_2849_, v___y_2851_);
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___boxed(lean_object* v_declName_2855_, lean_object* v_s_2856_, lean_object* v___y_2857_, lean_object* v___y_2858_, lean_object* v___y_2859_, lean_object* v___y_2860_, lean_object* v___y_2861_){
_start:
{
uint8_t v_s_boxed_2862_; lean_object* v_res_2863_; 
v_s_boxed_2862_ = lean_unbox(v_s_2856_);
{
struct lean_results_1 _res = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0(v_declName_2855_, v_s_boxed_2862_, v___y_2857_, v___y_2858_, v___y_2859_, v___y_2860_);
v_res_2863_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2863_, 0, _res.v0);
}
lean_dec(v___y_2860_);
lean_dec_ref(v___y_2859_);
lean_dec(v___y_2858_);
lean_dec_ref(v___y_2857_);
return v_res_2863_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2924_; uint8_t v___x_2925_; lean_object* v___x_2926_; 
v___x_2924_ = ((lean_object*)(l_Lean_mkCasesOn___closed__2));
v___x_2925_ = 0;
v___x_2926_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__24_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_2924_, v___x_2925_, v___x_2926_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2____boxed(lean_object* v_a_2929_){
_start:
{
lean_object* v_res_2930_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_();
v_res_2930_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2930_, 0, _res.v0);
}
return v_res_2930_;
}
}
lean_object* runtime_initialize_Lean_AddDecl(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_InferType(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Constructions_CasesOn(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_AddDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Constructions_CasesOn(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_AddDecl(uint8_t builtin);
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_InferType(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Constructions_CasesOn(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_AddDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Constructions_CasesOn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Constructions_CasesOn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Constructions_CasesOn(builtin);
}
#ifdef __cplusplus
}
#endif
