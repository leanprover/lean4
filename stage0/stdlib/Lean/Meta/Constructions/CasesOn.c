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
lean_object* l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l___private_Lean_ReducibilityAttrs_0__Lean_setReducibilityStatusCore(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_markAuxRecursor(lean_object*, lean_object*);
lean_object* l_Lean_enableRealizationsForConst(lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_isPropFormerType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Environment_hasUnsafe(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_sortLevel_x21(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_RecursorVal_getFirstMinorIdx(lean_object*);
lean_object* l_Lean_RecursorVal_getFirstIndexIdx(lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__2(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__1___boxed(lean_object**);
static const lean_array_object l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__4(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__4___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnFromRec___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnFromRec___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkCasesOnFromRec_spec__3___lam__0(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkCasesOnFromRec_spec__3___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkCasesOnFromRec_spec__3(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_mkCasesOnFromRec___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnFromRec___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_mkCasesOnFromRec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_mkCasesOnFromRec___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_mkCasesOnFromRec___closed__0 = (const lean_object*)&l_Lean_mkCasesOnFromRec___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_mkCasesOnFromRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnFromRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_mkCasesOnFromRec_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_isCasesOnViaProjs_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_isCasesOnViaProjs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isCasesOnViaProjs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isCasesOnViaProjs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnViaProjs_x3f_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnViaProjs_x3f_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnViaProjs_x3f_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnViaProjs_x3f_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnViaProjs_x3f_spec__4___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnViaProjs_x3f_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnViaProjs_x3f_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnViaProjs_x3f_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_mkCasesOnViaProjs_x3f_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_mkCasesOnViaProjs_x3f_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_mkCasesOnViaProjs_x3f_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_mkCasesOnViaProjs_x3f_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_mkCasesOnViaProjs_x3f_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_mkCasesOnViaProjs_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnViaProjs_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnViaProjs_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnViaProjs_x3f___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnViaProjs_x3f___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "` is not a constructor"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__0 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__1;
static const lean_string_object l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Lean.isCtor\?"};
static const lean_object* l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__2 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__2_value;
static lean_once_cell_t l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__3;
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "` is not an inductive type"};
static const lean_object* l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0___closed__0 = (const lean_object*)&l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkCasesOnViaProjs_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkCasesOnViaProjs_x3f___closed__0;
static lean_once_cell_t l_Lean_mkCasesOnViaProjs_x3f___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkCasesOnViaProjs_x3f___closed__1;
static const lean_array_object l_Lean_mkCasesOnViaProjs_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_mkCasesOnViaProjs_x3f___closed__2 = (const lean_object*)&l_Lean_mkCasesOnViaProjs_x3f___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_mkCasesOnViaProjs_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_mkCasesOn_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_mkCasesOn_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOn___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOn___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOn___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOn___lam__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOn___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__7_spec__8(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__7_spec__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__10___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__9(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__9___boxed(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__8___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__8___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__0;
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__1 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__1_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__2;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static double l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static lean_once_cell_t l_Lean_mkCasesOn___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_mkCasesOn___closed__7;
LEAN_EXPORT lean_object* l_Lean_mkCasesOn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__2(lean_object* v_unit_1_, uint8_t v___x_2_, uint8_t v___x_3_, lean_object* v_vars_4_, lean_object* v_x_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_, lean_object* v___y_9_){
_start:
{
uint8_t v___x_11_; lean_object* v___x_12_; 
v___x_11_ = 1;
v___x_12_ = l_Lean_Meta_mkForallFVars(v_vars_4_, v_unit_1_, v___x_2_, v___x_3_, v___x_3_, v___x_11_, v___y_6_, v___y_7_, v___y_8_, v___y_9_);
return v___x_12_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__2___boxed(lean_object* v_unit_13_, lean_object* v___x_14_, lean_object* v___x_15_, lean_object* v_vars_16_, lean_object* v_x_17_, lean_object* v___y_18_, lean_object* v___y_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_){
_start:
{
uint8_t v___x_481__boxed_23_; uint8_t v___x_482__boxed_24_; lean_object* v_res_25_; 
v___x_481__boxed_23_ = lean_unbox(v___x_14_);
v___x_482__boxed_24_ = lean_unbox(v___x_15_);
v_res_25_ = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__2(v_unit_13_, v___x_481__boxed_23_, v___x_482__boxed_24_, v_vars_16_, v_x_17_, v___y_18_, v___y_19_, v___y_20_, v___y_21_);
lean_dec(v___y_21_);
lean_dec_ref(v___y_20_);
lean_dec(v___y_19_);
lean_dec_ref(v___y_18_);
lean_dec_ref(v_x_17_);
lean_dec_ref(v_vars_16_);
return v_res_25_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__0(void){
_start:
{
lean_object* v___x_26_; 
v___x_26_ = l_instMonadEIO___redArg();
return v___x_26_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__1(void){
_start:
{
lean_object* v___x_27_; lean_object* v___x_28_; 
v___x_27_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__0, &l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__0_once, _init_l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__0);
v___x_28_ = l_StateRefT_x27_instMonad___redArg(v___x_27_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__0(lean_object* v_minorVars_34_, lean_object* v_fields_35_, lean_object* v_motives_36_, lean_object* v_ourMotive_37_, lean_object* v_unit_38_, lean_object* v_body_39_, lean_object* v_k_40_, lean_object* v_var_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_){
_start:
{
lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; 
lean_inc_ref(v_var_41_);
v___x_47_ = lean_array_push(v_minorVars_34_, v_var_41_);
v___x_48_ = lean_array_push(v_fields_35_, v_var_41_);
v___x_49_ = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor(v_motives_36_, v_ourMotive_37_, v_unit_38_, v_body_39_, v___x_47_, v___x_48_, v_k_40_, v___y_42_, v___y_43_, v___y_44_, v___y_45_);
return v___x_49_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__0___boxed(lean_object* v_minorVars_50_, lean_object* v_fields_51_, lean_object* v_motives_52_, lean_object* v_ourMotive_53_, lean_object* v_unit_54_, lean_object* v_body_55_, lean_object* v_k_56_, lean_object* v_var_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_){
_start:
{
lean_object* v_res_63_; 
v_res_63_ = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__0(v_minorVars_50_, v_fields_51_, v_motives_52_, v_ourMotive_53_, v_unit_54_, v_body_55_, v_k_56_, v_var_57_, v___y_58_, v___y_59_, v___y_60_, v___y_61_);
lean_dec(v___y_61_);
lean_dec_ref(v___y_60_);
lean_dec(v___y_59_);
lean_dec_ref(v___y_58_);
return v_res_63_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__1___boxed(lean_object* v_minorVars_64_, lean_object* v_motives_65_, lean_object* v_ourMotive_66_, lean_object* v_unit_67_, lean_object* v_body_68_, lean_object* v_fields_69_, lean_object* v_k_70_, lean_object* v_var_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_){
_start:
{
lean_object* v_res_77_; 
v_res_77_ = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__1(v_minorVars_64_, v_motives_65_, v_ourMotive_66_, v_unit_67_, v_body_68_, v_fields_69_, v_k_70_, v_var_71_, v___y_72_, v___y_73_, v___y_74_, v___y_75_);
lean_dec(v___y_75_);
lean_dec_ref(v___y_74_);
lean_dec(v___y_73_);
lean_dec_ref(v___y_72_);
return v_res_77_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor(lean_object* v_motives_78_, lean_object* v_ourMotive_79_, lean_object* v_unit_80_, lean_object* v_type_81_, lean_object* v_minorVars_82_, lean_object* v_fields_83_, lean_object* v_k_84_, lean_object* v_a_85_, lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_){
_start:
{
lean_object* v___x_90_; lean_object* v_toApplicative_91_; lean_object* v_toFunctor_92_; lean_object* v_toSeq_93_; lean_object* v_toSeqLeft_94_; lean_object* v_toSeqRight_95_; lean_object* v___f_96_; lean_object* v___f_97_; lean_object* v___f_98_; lean_object* v___f_99_; lean_object* v___x_100_; lean_object* v___f_101_; lean_object* v___f_102_; lean_object* v___f_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v_toApplicative_107_; lean_object* v___x_109_; uint8_t v_isShared_110_; uint8_t v_isSharedCheck_188_; 
v___x_90_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__1, &l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__1_once, _init_l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__1);
v_toApplicative_91_ = lean_ctor_get(v___x_90_, 0);
v_toFunctor_92_ = lean_ctor_get(v_toApplicative_91_, 0);
v_toSeq_93_ = lean_ctor_get(v_toApplicative_91_, 2);
v_toSeqLeft_94_ = lean_ctor_get(v_toApplicative_91_, 3);
v_toSeqRight_95_ = lean_ctor_get(v_toApplicative_91_, 4);
v___f_96_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__2));
v___f_97_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__3));
lean_inc_ref_n(v_toFunctor_92_, 2);
v___f_98_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_98_, 0, v_toFunctor_92_);
v___f_99_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_99_, 0, v_toFunctor_92_);
v___x_100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_100_, 0, v___f_98_);
lean_ctor_set(v___x_100_, 1, v___f_99_);
lean_inc(v_toSeqRight_95_);
v___f_101_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_101_, 0, v_toSeqRight_95_);
lean_inc(v_toSeqLeft_94_);
v___f_102_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_102_, 0, v_toSeqLeft_94_);
lean_inc(v_toSeq_93_);
v___f_103_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_103_, 0, v_toSeq_93_);
v___x_104_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_104_, 0, v___x_100_);
lean_ctor_set(v___x_104_, 1, v___f_96_);
lean_ctor_set(v___x_104_, 2, v___f_103_);
lean_ctor_set(v___x_104_, 3, v___f_102_);
lean_ctor_set(v___x_104_, 4, v___f_101_);
v___x_105_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_105_, 0, v___x_104_);
lean_ctor_set(v___x_105_, 1, v___f_97_);
v___x_106_ = l_StateRefT_x27_instMonad___redArg(v___x_105_);
v_toApplicative_107_ = lean_ctor_get(v___x_106_, 0);
v_isSharedCheck_188_ = !lean_is_exclusive(v___x_106_);
if (v_isSharedCheck_188_ == 0)
{
lean_object* v_unused_189_; 
v_unused_189_ = lean_ctor_get(v___x_106_, 1);
lean_dec(v_unused_189_);
v___x_109_ = v___x_106_;
v_isShared_110_ = v_isSharedCheck_188_;
goto v_resetjp_108_;
}
else
{
lean_inc(v_toApplicative_107_);
lean_dec(v___x_106_);
v___x_109_ = lean_box(0);
v_isShared_110_ = v_isSharedCheck_188_;
goto v_resetjp_108_;
}
v_resetjp_108_:
{
lean_object* v_toFunctor_111_; lean_object* v_toSeq_112_; lean_object* v_toSeqLeft_113_; lean_object* v_toSeqRight_114_; lean_object* v___x_116_; uint8_t v_isShared_117_; uint8_t v_isSharedCheck_186_; 
v_toFunctor_111_ = lean_ctor_get(v_toApplicative_107_, 0);
v_toSeq_112_ = lean_ctor_get(v_toApplicative_107_, 2);
v_toSeqLeft_113_ = lean_ctor_get(v_toApplicative_107_, 3);
v_toSeqRight_114_ = lean_ctor_get(v_toApplicative_107_, 4);
v_isSharedCheck_186_ = !lean_is_exclusive(v_toApplicative_107_);
if (v_isSharedCheck_186_ == 0)
{
lean_object* v_unused_187_; 
v_unused_187_ = lean_ctor_get(v_toApplicative_107_, 1);
lean_dec(v_unused_187_);
v___x_116_ = v_toApplicative_107_;
v_isShared_117_ = v_isSharedCheck_186_;
goto v_resetjp_115_;
}
else
{
lean_inc(v_toSeqRight_114_);
lean_inc(v_toSeqLeft_113_);
lean_inc(v_toSeq_112_);
lean_inc(v_toFunctor_111_);
lean_dec(v_toApplicative_107_);
v___x_116_ = lean_box(0);
v_isShared_117_ = v_isSharedCheck_186_;
goto v_resetjp_115_;
}
v_resetjp_115_:
{
lean_object* v___f_118_; lean_object* v___f_119_; lean_object* v___f_120_; lean_object* v___f_121_; lean_object* v___x_122_; lean_object* v___f_123_; lean_object* v___f_124_; lean_object* v___f_125_; lean_object* v___x_127_; 
v___f_118_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__4));
v___f_119_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__5));
lean_inc_ref(v_toFunctor_111_);
v___f_120_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_120_, 0, v_toFunctor_111_);
v___f_121_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_121_, 0, v_toFunctor_111_);
v___x_122_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_122_, 0, v___f_120_);
lean_ctor_set(v___x_122_, 1, v___f_121_);
v___f_123_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_123_, 0, v_toSeqRight_114_);
v___f_124_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_124_, 0, v_toSeqLeft_113_);
v___f_125_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_125_, 0, v_toSeq_112_);
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 4, v___f_123_);
lean_ctor_set(v___x_116_, 3, v___f_124_);
lean_ctor_set(v___x_116_, 2, v___f_125_);
lean_ctor_set(v___x_116_, 1, v___f_118_);
lean_ctor_set(v___x_116_, 0, v___x_122_);
v___x_127_ = v___x_116_;
goto v_reusejp_126_;
}
else
{
lean_object* v_reuseFailAlloc_185_; 
v_reuseFailAlloc_185_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_185_, 0, v___x_122_);
lean_ctor_set(v_reuseFailAlloc_185_, 1, v___f_118_);
lean_ctor_set(v_reuseFailAlloc_185_, 2, v___f_125_);
lean_ctor_set(v_reuseFailAlloc_185_, 3, v___f_124_);
lean_ctor_set(v_reuseFailAlloc_185_, 4, v___f_123_);
v___x_127_ = v_reuseFailAlloc_185_;
goto v_reusejp_126_;
}
v_reusejp_126_:
{
lean_object* v___x_129_; 
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 1, v___f_119_);
lean_ctor_set(v___x_109_, 0, v___x_127_);
v___x_129_ = v___x_109_;
goto v_reusejp_128_;
}
else
{
lean_object* v_reuseFailAlloc_184_; 
v_reuseFailAlloc_184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_184_, 0, v___x_127_);
lean_ctor_set(v_reuseFailAlloc_184_, 1, v___f_119_);
v___x_129_ = v_reuseFailAlloc_184_;
goto v_reusejp_128_;
}
v_reusejp_128_:
{
lean_object* v_toApplicative_130_; lean_object* v_toFunctor_131_; lean_object* v_toSeq_132_; lean_object* v_toSeqLeft_133_; lean_object* v_toSeqRight_134_; lean_object* v___f_135_; lean_object* v___f_136_; lean_object* v___x_137_; lean_object* v___f_138_; lean_object* v___f_139_; lean_object* v___f_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; 
v_toApplicative_130_ = lean_ctor_get(v___x_90_, 0);
v_toFunctor_131_ = lean_ctor_get(v_toApplicative_130_, 0);
v_toSeq_132_ = lean_ctor_get(v_toApplicative_130_, 2);
v_toSeqLeft_133_ = lean_ctor_get(v_toApplicative_130_, 3);
v_toSeqRight_134_ = lean_ctor_get(v_toApplicative_130_, 4);
lean_inc_ref_n(v_toFunctor_131_, 2);
v___f_135_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_135_, 0, v_toFunctor_131_);
v___f_136_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_136_, 0, v_toFunctor_131_);
v___x_137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_137_, 0, v___f_135_);
lean_ctor_set(v___x_137_, 1, v___f_136_);
lean_inc(v_toSeqRight_134_);
v___f_138_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_138_, 0, v_toSeqRight_134_);
lean_inc(v_toSeqLeft_133_);
v___f_139_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_139_, 0, v_toSeqLeft_133_);
lean_inc(v_toSeq_132_);
v___f_140_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_140_, 0, v_toSeq_132_);
v___x_141_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_141_, 0, v___x_137_);
lean_ctor_set(v___x_141_, 1, v___f_96_);
lean_ctor_set(v___x_141_, 2, v___f_140_);
lean_ctor_set(v___x_141_, 3, v___f_139_);
lean_ctor_set(v___x_141_, 4, v___f_138_);
v___x_142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_142_, 0, v___x_141_);
lean_ctor_set(v___x_142_, 1, v___f_97_);
v___x_143_ = l_StateRefT_x27_instMonad___redArg(v___x_142_);
v___x_144_ = lean_alloc_closure((void*)(l_ReaderT_pure___boxed), 6, 3);
lean_closure_set(v___x_144_, 0, lean_box(0));
lean_closure_set(v___x_144_, 1, lean_box(0));
lean_closure_set(v___x_144_, 2, v___x_143_);
v___x_145_ = l_instMonadControlTOfPure___redArg(v___x_144_);
if (lean_obj_tag(v_type_81_) == 7)
{
lean_object* v_binderName_146_; lean_object* v_binderType_147_; lean_object* v_body_148_; uint8_t v_binderInfo_149_; lean_object* v___x_150_; lean_object* v_t_151_; lean_object* v___x_152_; lean_object* v_head_153_; uint8_t v___x_154_; 
v_binderName_146_ = lean_ctor_get(v_type_81_, 0);
lean_inc(v_binderName_146_);
v_binderType_147_ = lean_ctor_get(v_type_81_, 1);
lean_inc_ref(v_binderType_147_);
v_body_148_ = lean_ctor_get(v_type_81_, 2);
lean_inc_ref(v_body_148_);
v_binderInfo_149_ = lean_ctor_get_uint8(v_type_81_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_type_81_, 3);
v___x_150_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__6));
v_t_151_ = lean_expr_instantiate_rev(v_binderType_147_, v_minorVars_82_);
lean_dec_ref(v_binderType_147_);
v___x_152_ = l_Lean_Expr_getForallBody(v_t_151_);
v_head_153_ = l_Lean_Expr_getAppFn(v___x_152_);
lean_dec_ref(v___x_152_);
lean_inc_ref(v_head_153_);
lean_inc_ref(v_motives_78_);
v___x_154_ = l_Array_contains___redArg(v___x_150_, v_motives_78_, v_head_153_);
if (v___x_154_ == 0)
{
lean_object* v___f_155_; uint8_t v___x_156_; lean_object* v___x_439__overap_157_; lean_object* v___x_158_; 
lean_dec_ref(v_head_153_);
v___f_155_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__0___boxed), 13, 7);
lean_closure_set(v___f_155_, 0, v_minorVars_82_);
lean_closure_set(v___f_155_, 1, v_fields_83_);
lean_closure_set(v___f_155_, 2, v_motives_78_);
lean_closure_set(v___f_155_, 3, v_ourMotive_79_);
lean_closure_set(v___f_155_, 4, v_unit_80_);
lean_closure_set(v___f_155_, 5, v_body_148_);
lean_closure_set(v___f_155_, 6, v_k_84_);
v___x_156_ = 0;
v___x_439__overap_157_ = l_Lean_Meta_withLocalDecl___redArg(v___x_145_, v___x_129_, v_binderName_146_, v_binderInfo_149_, v_t_151_, v___f_155_, v___x_156_);
lean_inc(v_a_88_);
lean_inc_ref(v_a_87_);
lean_inc(v_a_86_);
lean_inc_ref(v_a_85_);
v___x_158_ = lean_apply_5(v___x_439__overap_157_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, lean_box(0));
return v___x_158_;
}
else
{
uint8_t v___x_159_; 
v___x_159_ = lean_expr_eqv(v_ourMotive_79_, v_head_153_);
lean_dec_ref(v_head_153_);
if (v___x_159_ == 0)
{
lean_object* v___f_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___f_163_; lean_object* v___x_441__overap_164_; lean_object* v___x_165_; 
lean_inc_ref(v_unit_80_);
v___f_160_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__1___boxed), 13, 7);
lean_closure_set(v___f_160_, 0, v_minorVars_82_);
lean_closure_set(v___f_160_, 1, v_motives_78_);
lean_closure_set(v___f_160_, 2, v_ourMotive_79_);
lean_closure_set(v___f_160_, 3, v_unit_80_);
lean_closure_set(v___f_160_, 4, v_body_148_);
lean_closure_set(v___f_160_, 5, v_fields_83_);
lean_closure_set(v___f_160_, 6, v_k_84_);
v___x_161_ = lean_box(v___x_159_);
v___x_162_ = lean_box(v___x_154_);
v___f_163_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__2___boxed), 10, 3);
lean_closure_set(v___f_163_, 0, v_unit_80_);
lean_closure_set(v___f_163_, 1, v___x_161_);
lean_closure_set(v___f_163_, 2, v___x_162_);
lean_inc_ref(v___x_129_);
lean_inc_ref(v___x_145_);
v___x_441__overap_164_ = l_Lean_Meta_forallTelescope___redArg(v___x_145_, v___x_129_, v_t_151_, v___f_163_, v___x_159_);
lean_inc(v_a_88_);
lean_inc_ref(v_a_87_);
lean_inc(v_a_86_);
lean_inc_ref(v_a_85_);
v___x_165_ = lean_apply_5(v___x_441__overap_164_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, lean_box(0));
if (lean_obj_tag(v___x_165_) == 0)
{
lean_object* v_a_166_; uint8_t v___x_167_; lean_object* v___x_443__overap_168_; lean_object* v___x_169_; 
v_a_166_ = lean_ctor_get(v___x_165_, 0);
lean_inc(v_a_166_);
lean_dec_ref_known(v___x_165_, 1);
v___x_167_ = 0;
v___x_443__overap_168_ = l_Lean_Meta_withLocalDecl___redArg(v___x_145_, v___x_129_, v_binderName_146_, v_binderInfo_149_, v_a_166_, v___f_160_, v___x_167_);
lean_inc(v_a_88_);
lean_inc_ref(v_a_87_);
lean_inc(v_a_86_);
lean_inc_ref(v_a_85_);
v___x_169_ = lean_apply_5(v___x_443__overap_168_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, lean_box(0));
return v___x_169_;
}
else
{
lean_object* v_a_170_; lean_object* v___x_172_; uint8_t v_isShared_173_; uint8_t v_isSharedCheck_177_; 
lean_dec_ref(v___f_160_);
lean_dec(v_binderName_146_);
lean_dec_ref(v___x_145_);
lean_dec_ref(v___x_129_);
v_a_170_ = lean_ctor_get(v___x_165_, 0);
v_isSharedCheck_177_ = !lean_is_exclusive(v___x_165_);
if (v_isSharedCheck_177_ == 0)
{
v___x_172_ = v___x_165_;
v_isShared_173_ = v_isSharedCheck_177_;
goto v_resetjp_171_;
}
else
{
lean_inc(v_a_170_);
lean_dec(v___x_165_);
v___x_172_ = lean_box(0);
v_isShared_173_ = v_isSharedCheck_177_;
goto v_resetjp_171_;
}
v_resetjp_171_:
{
lean_object* v___x_175_; 
if (v_isShared_173_ == 0)
{
v___x_175_ = v___x_172_;
goto v_reusejp_174_;
}
else
{
lean_object* v_reuseFailAlloc_176_; 
v_reuseFailAlloc_176_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_176_, 0, v_a_170_);
v___x_175_ = v_reuseFailAlloc_176_;
goto v_reusejp_174_;
}
v_reusejp_174_:
{
return v___x_175_;
}
}
}
}
else
{
lean_object* v___f_178_; uint8_t v___x_179_; lean_object* v___x_445__overap_180_; lean_object* v___x_181_; 
v___f_178_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__1___boxed), 13, 7);
lean_closure_set(v___f_178_, 0, v_minorVars_82_);
lean_closure_set(v___f_178_, 1, v_motives_78_);
lean_closure_set(v___f_178_, 2, v_ourMotive_79_);
lean_closure_set(v___f_178_, 3, v_unit_80_);
lean_closure_set(v___f_178_, 4, v_body_148_);
lean_closure_set(v___f_178_, 5, v_fields_83_);
lean_closure_set(v___f_178_, 6, v_k_84_);
v___x_179_ = 0;
v___x_445__overap_180_ = l_Lean_Meta_withLocalDecl___redArg(v___x_145_, v___x_129_, v_binderName_146_, v_binderInfo_149_, v_t_151_, v___f_178_, v___x_179_);
lean_inc(v_a_88_);
lean_inc_ref(v_a_87_);
lean_inc(v_a_86_);
lean_inc_ref(v_a_85_);
v___x_181_ = lean_apply_5(v___x_445__overap_180_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, lean_box(0));
return v___x_181_;
}
}
}
else
{
lean_object* v___x_182_; lean_object* v___x_183_; 
lean_dec_ref(v___x_145_);
lean_dec_ref(v___x_129_);
lean_dec_ref(v_unit_80_);
lean_dec_ref(v_ourMotive_79_);
lean_dec_ref(v_motives_78_);
v___x_182_ = lean_expr_instantiate_rev(v_type_81_, v_minorVars_82_);
lean_dec_ref(v_type_81_);
lean_inc(v_a_88_);
lean_inc_ref(v_a_87_);
lean_inc(v_a_86_);
lean_inc_ref(v_a_85_);
v___x_183_ = lean_apply_8(v_k_84_, v_minorVars_82_, v_fields_83_, v___x_182_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, lean_box(0));
return v___x_183_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__1(lean_object* v_minorVars_190_, lean_object* v_motives_191_, lean_object* v_ourMotive_192_, lean_object* v_unit_193_, lean_object* v_body_194_, lean_object* v_fields_195_, lean_object* v_k_196_, lean_object* v_var_197_, lean_object* v___y_198_, lean_object* v___y_199_, lean_object* v___y_200_, lean_object* v___y_201_){
_start:
{
lean_object* v___x_203_; lean_object* v___x_204_; 
v___x_203_ = lean_array_push(v_minorVars_190_, v_var_197_);
v___x_204_ = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor(v_motives_191_, v_ourMotive_192_, v_unit_193_, v_body_194_, v___x_203_, v_fields_195_, v_k_196_, v___y_198_, v___y_199_, v___y_200_, v___y_201_);
return v___x_204_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___boxed(lean_object* v_motives_205_, lean_object* v_ourMotive_206_, lean_object* v_unit_207_, lean_object* v_type_208_, lean_object* v_minorVars_209_, lean_object* v_fields_210_, lean_object* v_k_211_, lean_object* v_a_212_, lean_object* v_a_213_, lean_object* v_a_214_, lean_object* v_a_215_, lean_object* v_a_216_){
_start:
{
lean_object* v_res_217_; 
v_res_217_ = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor(v_motives_205_, v_ourMotive_206_, v_unit_207_, v_type_208_, v_minorVars_209_, v_fields_210_, v_k_211_, v_a_212_, v_a_213_, v_a_214_, v_a_215_);
lean_dec(v_a_215_);
lean_dec_ref(v_a_214_);
lean_dec(v_a_213_);
lean_dec_ref(v_a_212_);
return v_res_217_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg___lam__0(lean_object* v_k_218_, lean_object* v_b_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_){
_start:
{
lean_object* v___x_225_; 
lean_inc(v___y_223_);
lean_inc_ref(v___y_222_);
lean_inc(v___y_221_);
lean_inc_ref(v___y_220_);
v___x_225_ = lean_apply_6(v_k_218_, v_b_219_, v___y_220_, v___y_221_, v___y_222_, v___y_223_, lean_box(0));
return v___x_225_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg___lam__0___boxed(lean_object* v_k_226_, lean_object* v_b_227_, lean_object* v___y_228_, lean_object* v___y_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_){
_start:
{
lean_object* v_res_233_; 
v_res_233_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg___lam__0(v_k_226_, v_b_227_, v___y_228_, v___y_229_, v___y_230_, v___y_231_);
lean_dec(v___y_231_);
lean_dec_ref(v___y_230_);
lean_dec(v___y_229_);
lean_dec_ref(v___y_228_);
return v_res_233_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg(lean_object* v_name_234_, uint8_t v_bi_235_, lean_object* v_type_236_, lean_object* v_k_237_, uint8_t v_kind_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_){
_start:
{
lean_object* v___f_244_; lean_object* v___x_245_; 
v___f_244_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_244_, 0, v_k_237_);
v___x_245_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_234_, v_bi_235_, v_type_236_, v___f_244_, v_kind_238_, v___y_239_, v___y_240_, v___y_241_, v___y_242_);
if (lean_obj_tag(v___x_245_) == 0)
{
lean_object* v_a_246_; lean_object* v___x_248_; uint8_t v_isShared_249_; uint8_t v_isSharedCheck_253_; 
v_a_246_ = lean_ctor_get(v___x_245_, 0);
v_isSharedCheck_253_ = !lean_is_exclusive(v___x_245_);
if (v_isSharedCheck_253_ == 0)
{
v___x_248_ = v___x_245_;
v_isShared_249_ = v_isSharedCheck_253_;
goto v_resetjp_247_;
}
else
{
lean_inc(v_a_246_);
lean_dec(v___x_245_);
v___x_248_ = lean_box(0);
v_isShared_249_ = v_isSharedCheck_253_;
goto v_resetjp_247_;
}
v_resetjp_247_:
{
lean_object* v___x_251_; 
if (v_isShared_249_ == 0)
{
v___x_251_ = v___x_248_;
goto v_reusejp_250_;
}
else
{
lean_object* v_reuseFailAlloc_252_; 
v_reuseFailAlloc_252_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_252_, 0, v_a_246_);
v___x_251_ = v_reuseFailAlloc_252_;
goto v_reusejp_250_;
}
v_reusejp_250_:
{
return v___x_251_;
}
}
}
else
{
lean_object* v_a_254_; lean_object* v___x_256_; uint8_t v_isShared_257_; uint8_t v_isSharedCheck_261_; 
v_a_254_ = lean_ctor_get(v___x_245_, 0);
v_isSharedCheck_261_ = !lean_is_exclusive(v___x_245_);
if (v_isSharedCheck_261_ == 0)
{
v___x_256_ = v___x_245_;
v_isShared_257_ = v_isSharedCheck_261_;
goto v_resetjp_255_;
}
else
{
lean_inc(v_a_254_);
lean_dec(v___x_245_);
v___x_256_ = lean_box(0);
v_isShared_257_ = v_isSharedCheck_261_;
goto v_resetjp_255_;
}
v_resetjp_255_:
{
lean_object* v___x_259_; 
if (v_isShared_257_ == 0)
{
v___x_259_ = v___x_256_;
goto v_reusejp_258_;
}
else
{
lean_object* v_reuseFailAlloc_260_; 
v_reuseFailAlloc_260_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_260_, 0, v_a_254_);
v___x_259_ = v_reuseFailAlloc_260_;
goto v_reusejp_258_;
}
v_reusejp_258_:
{
return v___x_259_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg___boxed(lean_object* v_name_262_, lean_object* v_bi_263_, lean_object* v_type_264_, lean_object* v_k_265_, lean_object* v_kind_266_, lean_object* v___y_267_, lean_object* v___y_268_, lean_object* v___y_269_, lean_object* v___y_270_, lean_object* v___y_271_){
_start:
{
uint8_t v_bi_boxed_272_; uint8_t v_kind_boxed_273_; lean_object* v_res_274_; 
v_bi_boxed_272_ = lean_unbox(v_bi_263_);
v_kind_boxed_273_ = lean_unbox(v_kind_266_);
v_res_274_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg(v_name_262_, v_bi_boxed_272_, v_type_264_, v_k_265_, v_kind_boxed_273_, v___y_267_, v___y_268_, v___y_269_, v___y_270_);
lean_dec(v___y_270_);
lean_dec_ref(v___y_269_);
lean_dec(v___y_268_);
lean_dec_ref(v___y_267_);
return v_res_274_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0(lean_object* v_00_u03b1_275_, lean_object* v_name_276_, uint8_t v_bi_277_, lean_object* v_type_278_, lean_object* v_k_279_, uint8_t v_kind_280_, lean_object* v___y_281_, lean_object* v___y_282_, lean_object* v___y_283_, lean_object* v___y_284_){
_start:
{
lean_object* v___x_286_; 
v___x_286_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg(v_name_276_, v_bi_277_, v_type_278_, v_k_279_, v_kind_280_, v___y_281_, v___y_282_, v___y_283_, v___y_284_);
return v___x_286_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___boxed(lean_object* v_00_u03b1_287_, lean_object* v_name_288_, lean_object* v_bi_289_, lean_object* v_type_290_, lean_object* v_k_291_, lean_object* v_kind_292_, lean_object* v___y_293_, lean_object* v___y_294_, lean_object* v___y_295_, lean_object* v___y_296_, lean_object* v___y_297_){
_start:
{
uint8_t v_bi_boxed_298_; uint8_t v_kind_boxed_299_; lean_object* v_res_300_; 
v_bi_boxed_298_ = lean_unbox(v_bi_289_);
v_kind_boxed_299_ = lean_unbox(v_kind_292_);
v_res_300_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0(v_00_u03b1_287_, v_name_288_, v_bi_boxed_298_, v_type_290_, v_k_291_, v_kind_boxed_299_, v___y_293_, v___y_294_, v___y_295_, v___y_296_);
lean_dec(v___y_296_);
lean_dec_ref(v___y_295_);
lean_dec(v___y_294_);
lean_dec_ref(v___y_293_);
return v_res_300_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg___lam__0(lean_object* v_k_301_, lean_object* v_b_302_, lean_object* v_c_303_, lean_object* v___y_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_){
_start:
{
lean_object* v___x_309_; 
lean_inc(v___y_307_);
lean_inc_ref(v___y_306_);
lean_inc(v___y_305_);
lean_inc_ref(v___y_304_);
v___x_309_ = lean_apply_7(v_k_301_, v_b_302_, v_c_303_, v___y_304_, v___y_305_, v___y_306_, v___y_307_, lean_box(0));
return v___x_309_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg___lam__0___boxed(lean_object* v_k_310_, lean_object* v_b_311_, lean_object* v_c_312_, lean_object* v___y_313_, lean_object* v___y_314_, lean_object* v___y_315_, lean_object* v___y_316_, lean_object* v___y_317_){
_start:
{
lean_object* v_res_318_; 
v_res_318_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg___lam__0(v_k_310_, v_b_311_, v_c_312_, v___y_313_, v___y_314_, v___y_315_, v___y_316_);
lean_dec(v___y_316_);
lean_dec_ref(v___y_315_);
lean_dec(v___y_314_);
lean_dec_ref(v___y_313_);
return v_res_318_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg(lean_object* v_type_319_, lean_object* v_k_320_, uint8_t v_cleanupAnnotations_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_){
_start:
{
lean_object* v___f_327_; uint8_t v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; 
v___f_327_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_327_, 0, v_k_320_);
v___x_328_ = 0;
v___x_329_ = lean_box(0);
v___x_330_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_328_, v___x_329_, v_type_319_, v___f_327_, v_cleanupAnnotations_321_, v___x_328_, v___y_322_, v___y_323_, v___y_324_, v___y_325_);
if (lean_obj_tag(v___x_330_) == 0)
{
lean_object* v_a_331_; lean_object* v___x_333_; uint8_t v_isShared_334_; uint8_t v_isSharedCheck_338_; 
v_a_331_ = lean_ctor_get(v___x_330_, 0);
v_isSharedCheck_338_ = !lean_is_exclusive(v___x_330_);
if (v_isSharedCheck_338_ == 0)
{
v___x_333_ = v___x_330_;
v_isShared_334_ = v_isSharedCheck_338_;
goto v_resetjp_332_;
}
else
{
lean_inc(v_a_331_);
lean_dec(v___x_330_);
v___x_333_ = lean_box(0);
v_isShared_334_ = v_isSharedCheck_338_;
goto v_resetjp_332_;
}
v_resetjp_332_:
{
lean_object* v___x_336_; 
if (v_isShared_334_ == 0)
{
v___x_336_ = v___x_333_;
goto v_reusejp_335_;
}
else
{
lean_object* v_reuseFailAlloc_337_; 
v_reuseFailAlloc_337_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_337_, 0, v_a_331_);
v___x_336_ = v_reuseFailAlloc_337_;
goto v_reusejp_335_;
}
v_reusejp_335_:
{
return v___x_336_;
}
}
}
else
{
lean_object* v_a_339_; lean_object* v___x_341_; uint8_t v_isShared_342_; uint8_t v_isSharedCheck_346_; 
v_a_339_ = lean_ctor_get(v___x_330_, 0);
v_isSharedCheck_346_ = !lean_is_exclusive(v___x_330_);
if (v_isSharedCheck_346_ == 0)
{
v___x_341_ = v___x_330_;
v_isShared_342_ = v_isSharedCheck_346_;
goto v_resetjp_340_;
}
else
{
lean_inc(v_a_339_);
lean_dec(v___x_330_);
v___x_341_ = lean_box(0);
v_isShared_342_ = v_isSharedCheck_346_;
goto v_resetjp_340_;
}
v_resetjp_340_:
{
lean_object* v___x_344_; 
if (v_isShared_342_ == 0)
{
v___x_344_ = v___x_341_;
goto v_reusejp_343_;
}
else
{
lean_object* v_reuseFailAlloc_345_; 
v_reuseFailAlloc_345_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_345_, 0, v_a_339_);
v___x_344_ = v_reuseFailAlloc_345_;
goto v_reusejp_343_;
}
v_reusejp_343_:
{
return v___x_344_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg___boxed(lean_object* v_type_347_, lean_object* v_k_348_, lean_object* v_cleanupAnnotations_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_355_; lean_object* v_res_356_; 
v_cleanupAnnotations_boxed_355_ = lean_unbox(v_cleanupAnnotations_349_);
v_res_356_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg(v_type_347_, v_k_348_, v_cleanupAnnotations_boxed_355_, v___y_350_, v___y_351_, v___y_352_, v___y_353_);
lean_dec(v___y_353_);
lean_dec_ref(v___y_352_);
lean_dec(v___y_351_);
lean_dec_ref(v___y_350_);
return v_res_356_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__1_spec__2(lean_object* v_a_357_, lean_object* v_as_358_, size_t v_i_359_, size_t v_stop_360_){
_start:
{
uint8_t v___x_361_; 
v___x_361_ = lean_usize_dec_eq(v_i_359_, v_stop_360_);
if (v___x_361_ == 0)
{
lean_object* v___x_362_; uint8_t v___x_363_; 
v___x_362_ = lean_array_uget_borrowed(v_as_358_, v_i_359_);
v___x_363_ = lean_expr_eqv(v_a_357_, v___x_362_);
if (v___x_363_ == 0)
{
size_t v___x_364_; size_t v___x_365_; 
v___x_364_ = ((size_t)1ULL);
v___x_365_ = lean_usize_add(v_i_359_, v___x_364_);
v_i_359_ = v___x_365_;
goto _start;
}
else
{
return v___x_363_;
}
}
else
{
uint8_t v___x_367_; 
v___x_367_ = 0;
return v___x_367_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__1_spec__2___boxed(lean_object* v_a_368_, lean_object* v_as_369_, lean_object* v_i_370_, lean_object* v_stop_371_){
_start:
{
size_t v_i_boxed_372_; size_t v_stop_boxed_373_; uint8_t v_res_374_; lean_object* v_r_375_; 
v_i_boxed_372_ = lean_unbox_usize(v_i_370_);
lean_dec(v_i_370_);
v_stop_boxed_373_ = lean_unbox_usize(v_stop_371_);
lean_dec(v_stop_371_);
v_res_374_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__1_spec__2(v_a_368_, v_as_369_, v_i_boxed_372_, v_stop_boxed_373_);
lean_dec_ref(v_as_369_);
lean_dec_ref(v_a_368_);
v_r_375_ = lean_box(v_res_374_);
return v_r_375_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__1(lean_object* v_as_376_, lean_object* v_a_377_){
_start:
{
lean_object* v___x_378_; lean_object* v___x_379_; uint8_t v___x_380_; 
v___x_378_ = lean_unsigned_to_nat(0u);
v___x_379_ = lean_array_get_size(v_as_376_);
v___x_380_ = lean_nat_dec_lt(v___x_378_, v___x_379_);
if (v___x_380_ == 0)
{
return v___x_380_;
}
else
{
size_t v___x_381_; size_t v___x_382_; uint8_t v___x_383_; 
v___x_381_ = ((size_t)0ULL);
v___x_382_ = lean_usize_of_nat(v___x_379_);
v___x_383_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__1_spec__2(v_a_377_, v_as_376_, v___x_381_, v___x_382_);
return v___x_383_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__1___boxed(lean_object* v_as_384_, lean_object* v_a_385_){
_start:
{
uint8_t v_res_386_; lean_object* v_r_387_; 
v_res_386_ = l_Array_contains___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__1(v_as_384_, v_a_385_);
lean_dec_ref(v_a_385_);
lean_dec_ref(v_as_384_);
v_r_387_ = lean_box(v_res_386_);
return v_r_387_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__0(lean_object* v_minorVars_388_, lean_object* v_fields_389_, lean_object* v_ourMotive_390_, lean_object* v_star_391_, lean_object* v_i_392_, lean_object* v___x_393_, lean_object* v_recApp_394_, lean_object* v_declName_395_, lean_object* v_recInfo_396_, lean_object* v_body_397_, lean_object* v_params_398_, lean_object* v_motives_399_, lean_object* v_minors_400_, lean_object* v_indicesMajor_401_, lean_object* v_unit_402_, lean_object* v_altVars_403_, lean_object* v_a_404_, lean_object* v_motives_405_, lean_object* v_ourMotive_406_, lean_object* v_unit_407_, lean_object* v_body_408_, lean_object* v_var_409_, lean_object* v___y_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_){
_start:
{
lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; 
lean_inc_ref(v_var_409_);
v___x_415_ = lean_array_push(v_minorVars_388_, v_var_409_);
v___x_416_ = lean_array_push(v_fields_389_, v_var_409_);
v___x_417_ = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1(v_ourMotive_390_, v_star_391_, v_i_392_, v___x_393_, v_recApp_394_, v_declName_395_, v_recInfo_396_, v_body_397_, v_params_398_, v_motives_399_, v_minors_400_, v_indicesMajor_401_, v_unit_402_, v_altVars_403_, v_a_404_, v_motives_405_, v_ourMotive_406_, v_unit_407_, v_body_408_, v___x_415_, v___x_416_, v___y_410_, v___y_411_, v___y_412_, v___y_413_);
return v___x_417_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__0___boxed(lean_object** _args){
lean_object* v_minorVars_418_ = _args[0];
lean_object* v_fields_419_ = _args[1];
lean_object* v_ourMotive_420_ = _args[2];
lean_object* v_star_421_ = _args[3];
lean_object* v_i_422_ = _args[4];
lean_object* v___x_423_ = _args[5];
lean_object* v_recApp_424_ = _args[6];
lean_object* v_declName_425_ = _args[7];
lean_object* v_recInfo_426_ = _args[8];
lean_object* v_body_427_ = _args[9];
lean_object* v_params_428_ = _args[10];
lean_object* v_motives_429_ = _args[11];
lean_object* v_minors_430_ = _args[12];
lean_object* v_indicesMajor_431_ = _args[13];
lean_object* v_unit_432_ = _args[14];
lean_object* v_altVars_433_ = _args[15];
lean_object* v_a_434_ = _args[16];
lean_object* v_motives_435_ = _args[17];
lean_object* v_ourMotive_436_ = _args[18];
lean_object* v_unit_437_ = _args[19];
lean_object* v_body_438_ = _args[20];
lean_object* v_var_439_ = _args[21];
lean_object* v___y_440_ = _args[22];
lean_object* v___y_441_ = _args[23];
lean_object* v___y_442_ = _args[24];
lean_object* v___y_443_ = _args[25];
lean_object* v___y_444_ = _args[26];
_start:
{
lean_object* v_res_445_; 
v_res_445_ = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__0(v_minorVars_418_, v_fields_419_, v_ourMotive_420_, v_star_421_, v_i_422_, v___x_423_, v_recApp_424_, v_declName_425_, v_recInfo_426_, v_body_427_, v_params_428_, v_motives_429_, v_minors_430_, v_indicesMajor_431_, v_unit_432_, v_altVars_433_, v_a_434_, v_motives_435_, v_ourMotive_436_, v_unit_437_, v_body_438_, v_var_439_, v___y_440_, v___y_441_, v___y_442_, v___y_443_);
lean_dec(v___y_443_);
lean_dec_ref(v___y_442_);
lean_dec(v___y_441_);
lean_dec_ref(v___y_440_);
return v_res_445_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__1___boxed(lean_object** _args){
lean_object* v_minorVars_446_ = _args[0];
lean_object* v_ourMotive_447_ = _args[1];
lean_object* v_star_448_ = _args[2];
lean_object* v_i_449_ = _args[3];
lean_object* v___x_450_ = _args[4];
lean_object* v_recApp_451_ = _args[5];
lean_object* v_declName_452_ = _args[6];
lean_object* v_recInfo_453_ = _args[7];
lean_object* v_body_454_ = _args[8];
lean_object* v_params_455_ = _args[9];
lean_object* v_motives_456_ = _args[10];
lean_object* v_minors_457_ = _args[11];
lean_object* v_indicesMajor_458_ = _args[12];
lean_object* v_unit_459_ = _args[13];
lean_object* v_altVars_460_ = _args[14];
lean_object* v_a_461_ = _args[15];
lean_object* v_motives_462_ = _args[16];
lean_object* v_ourMotive_463_ = _args[17];
lean_object* v_unit_464_ = _args[18];
lean_object* v_body_465_ = _args[19];
lean_object* v_fields_466_ = _args[20];
lean_object* v_var_467_ = _args[21];
lean_object* v___y_468_ = _args[22];
lean_object* v___y_469_ = _args[23];
lean_object* v___y_470_ = _args[24];
lean_object* v___y_471_ = _args[25];
lean_object* v___y_472_ = _args[26];
_start:
{
lean_object* v_res_473_; 
v_res_473_ = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__1(v_minorVars_446_, v_ourMotive_447_, v_star_448_, v_i_449_, v___x_450_, v_recApp_451_, v_declName_452_, v_recInfo_453_, v_body_454_, v_params_455_, v_motives_456_, v_minors_457_, v_indicesMajor_458_, v_unit_459_, v_altVars_460_, v_a_461_, v_motives_462_, v_ourMotive_463_, v_unit_464_, v_body_465_, v_fields_466_, v_var_467_, v___y_468_, v___y_469_, v___y_470_, v___y_471_);
lean_dec(v___y_471_);
lean_dec_ref(v___y_470_);
lean_dec(v___y_469_);
lean_dec_ref(v___y_468_);
return v_res_473_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors(lean_object* v_declName_476_, lean_object* v_recInfo_477_, lean_object* v_body_478_, lean_object* v_params_479_, lean_object* v_motives_480_, lean_object* v_minors_481_, lean_object* v_indicesMajor_482_, lean_object* v_ourMotive_483_, lean_object* v_unit_484_, lean_object* v_star_485_, lean_object* v_i_486_, lean_object* v_altVars_487_, lean_object* v_recApp_488_, lean_object* v_a_489_, lean_object* v_a_490_, lean_object* v_a_491_, lean_object* v_a_492_){
_start:
{
lean_object* v_start_494_; lean_object* v_stop_495_; lean_object* v___x_496_; uint8_t v___x_497_; 
v_start_494_ = lean_ctor_get(v_minors_481_, 1);
v_stop_495_ = lean_ctor_get(v_minors_481_, 2);
v___x_496_ = lean_nat_sub(v_stop_495_, v_start_494_);
v___x_497_ = lean_nat_dec_lt(v_i_486_, v___x_496_);
if (v___x_497_ == 0)
{
lean_object* v___x_498_; lean_object* v_value_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v_casesOnParams_506_; uint8_t v___x_507_; uint8_t v___x_508_; lean_object* v___x_509_; 
lean_dec(v___x_496_);
lean_dec(v_i_486_);
lean_dec_ref(v_star_485_);
lean_dec_ref(v_unit_484_);
lean_dec_ref(v_minors_481_);
lean_dec_ref(v_motives_480_);
v___x_498_ = l_Subarray_copy___redArg(v_indicesMajor_482_);
v_value_499_ = l_Lean_mkAppN(v_recApp_488_, v___x_498_);
v___x_500_ = l_Subarray_copy___redArg(v_params_479_);
v___x_501_ = lean_unsigned_to_nat(1u);
v___x_502_ = lean_mk_empty_array_with_capacity(v___x_501_);
v___x_503_ = lean_array_push(v___x_502_, v_ourMotive_483_);
v___x_504_ = l_Array_append___redArg(v___x_500_, v___x_503_);
lean_dec_ref(v___x_503_);
v___x_505_ = l_Array_append___redArg(v___x_504_, v___x_498_);
lean_dec_ref(v___x_498_);
v_casesOnParams_506_ = l_Array_append___redArg(v___x_505_, v_altVars_487_);
lean_dec_ref(v_altVars_487_);
v___x_507_ = 1;
v___x_508_ = 1;
v___x_509_ = l_Lean_Meta_mkForallFVars(v_casesOnParams_506_, v_body_478_, v___x_497_, v___x_507_, v___x_507_, v___x_508_, v_a_489_, v_a_490_, v_a_491_, v_a_492_);
if (lean_obj_tag(v___x_509_) == 0)
{
lean_object* v_a_510_; lean_object* v___x_511_; 
v_a_510_ = lean_ctor_get(v___x_509_, 0);
lean_inc(v_a_510_);
lean_dec_ref_known(v___x_509_, 1);
v___x_511_ = l_Lean_Meta_mkLambdaFVars(v_casesOnParams_506_, v_value_499_, v___x_497_, v___x_507_, v___x_497_, v___x_507_, v___x_508_, v_a_489_, v_a_490_, v_a_491_, v_a_492_);
lean_dec_ref(v_casesOnParams_506_);
if (lean_obj_tag(v___x_511_) == 0)
{
lean_object* v_toConstantVal_512_; lean_object* v_a_513_; lean_object* v___x_515_; uint8_t v_isShared_516_; uint8_t v_isSharedCheck_540_; 
v_toConstantVal_512_ = lean_ctor_get(v_recInfo_477_, 0);
lean_inc_ref(v_toConstantVal_512_);
v_a_513_ = lean_ctor_get(v___x_511_, 0);
v_isSharedCheck_540_ = !lean_is_exclusive(v___x_511_);
if (v_isSharedCheck_540_ == 0)
{
v___x_515_ = v___x_511_;
v_isShared_516_ = v_isSharedCheck_540_;
goto v_resetjp_514_;
}
else
{
lean_inc(v_a_513_);
lean_dec(v___x_511_);
v___x_515_ = lean_box(0);
v_isShared_516_ = v_isSharedCheck_540_;
goto v_resetjp_514_;
}
v_resetjp_514_:
{
uint8_t v_isUnsafe_517_; lean_object* v_levelParams_518_; lean_object* v___x_520_; uint8_t v_isShared_521_; uint8_t v_isSharedCheck_537_; 
v_isUnsafe_517_ = lean_ctor_get_uint8(v_recInfo_477_, sizeof(void*)*7 + 1);
lean_dec_ref(v_recInfo_477_);
v_levelParams_518_ = lean_ctor_get(v_toConstantVal_512_, 1);
v_isSharedCheck_537_ = !lean_is_exclusive(v_toConstantVal_512_);
if (v_isSharedCheck_537_ == 0)
{
lean_object* v_unused_538_; lean_object* v_unused_539_; 
v_unused_538_ = lean_ctor_get(v_toConstantVal_512_, 2);
lean_dec(v_unused_538_);
v_unused_539_ = lean_ctor_get(v_toConstantVal_512_, 0);
lean_dec(v_unused_539_);
v___x_520_ = v_toConstantVal_512_;
v_isShared_521_ = v_isSharedCheck_537_;
goto v_resetjp_519_;
}
else
{
lean_inc(v_levelParams_518_);
lean_dec(v_toConstantVal_512_);
v___x_520_ = lean_box(0);
v_isShared_521_ = v_isSharedCheck_537_;
goto v_resetjp_519_;
}
v_resetjp_519_:
{
lean_object* v___x_522_; lean_object* v___x_524_; 
v___x_522_ = l_Lean_mkCasesOnName(v_declName_476_);
lean_inc(v___x_522_);
if (v_isShared_521_ == 0)
{
lean_ctor_set(v___x_520_, 2, v_a_510_);
lean_ctor_set(v___x_520_, 0, v___x_522_);
v___x_524_ = v___x_520_;
goto v_reusejp_523_;
}
else
{
lean_object* v_reuseFailAlloc_536_; 
v_reuseFailAlloc_536_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_536_, 0, v___x_522_);
lean_ctor_set(v_reuseFailAlloc_536_, 1, v_levelParams_518_);
lean_ctor_set(v_reuseFailAlloc_536_, 2, v_a_510_);
v___x_524_ = v_reuseFailAlloc_536_;
goto v_reusejp_523_;
}
v_reusejp_523_:
{
lean_object* v___x_525_; uint8_t v___y_527_; 
v___x_525_ = lean_box(1);
if (v_isUnsafe_517_ == 0)
{
uint8_t v___x_534_; 
v___x_534_ = 1;
v___y_527_ = v___x_534_;
goto v___jp_526_;
}
else
{
uint8_t v___x_535_; 
v___x_535_ = 0;
v___y_527_ = v___x_535_;
goto v___jp_526_;
}
v___jp_526_:
{
lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_532_; 
v___x_528_ = lean_box(0);
v___x_529_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_529_, 0, v___x_522_);
lean_ctor_set(v___x_529_, 1, v___x_528_);
v___x_530_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_530_, 0, v___x_524_);
lean_ctor_set(v___x_530_, 1, v_a_513_);
lean_ctor_set(v___x_530_, 2, v___x_525_);
lean_ctor_set(v___x_530_, 3, v___x_529_);
lean_ctor_set_uint8(v___x_530_, sizeof(void*)*4, v___y_527_);
if (v_isShared_516_ == 0)
{
lean_ctor_set(v___x_515_, 0, v___x_530_);
v___x_532_ = v___x_515_;
goto v_reusejp_531_;
}
else
{
lean_object* v_reuseFailAlloc_533_; 
v_reuseFailAlloc_533_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_533_, 0, v___x_530_);
v___x_532_ = v_reuseFailAlloc_533_;
goto v_reusejp_531_;
}
v_reusejp_531_:
{
return v___x_532_;
}
}
}
}
}
}
else
{
lean_object* v_a_541_; lean_object* v___x_543_; uint8_t v_isShared_544_; uint8_t v_isSharedCheck_548_; 
lean_dec(v_a_510_);
lean_dec_ref(v_recInfo_477_);
lean_dec(v_declName_476_);
v_a_541_ = lean_ctor_get(v___x_511_, 0);
v_isSharedCheck_548_ = !lean_is_exclusive(v___x_511_);
if (v_isSharedCheck_548_ == 0)
{
v___x_543_ = v___x_511_;
v_isShared_544_ = v_isSharedCheck_548_;
goto v_resetjp_542_;
}
else
{
lean_inc(v_a_541_);
lean_dec(v___x_511_);
v___x_543_ = lean_box(0);
v_isShared_544_ = v_isSharedCheck_548_;
goto v_resetjp_542_;
}
v_resetjp_542_:
{
lean_object* v___x_546_; 
if (v_isShared_544_ == 0)
{
v___x_546_ = v___x_543_;
goto v_reusejp_545_;
}
else
{
lean_object* v_reuseFailAlloc_547_; 
v_reuseFailAlloc_547_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_547_, 0, v_a_541_);
v___x_546_ = v_reuseFailAlloc_547_;
goto v_reusejp_545_;
}
v_reusejp_545_:
{
return v___x_546_;
}
}
}
}
else
{
lean_object* v_a_549_; lean_object* v___x_551_; uint8_t v_isShared_552_; uint8_t v_isSharedCheck_556_; 
lean_dec_ref(v_casesOnParams_506_);
lean_dec_ref(v_value_499_);
lean_dec_ref(v_recInfo_477_);
lean_dec(v_declName_476_);
v_a_549_ = lean_ctor_get(v___x_509_, 0);
v_isSharedCheck_556_ = !lean_is_exclusive(v___x_509_);
if (v_isSharedCheck_556_ == 0)
{
v___x_551_ = v___x_509_;
v_isShared_552_ = v_isSharedCheck_556_;
goto v_resetjp_550_;
}
else
{
lean_inc(v_a_549_);
lean_dec(v___x_509_);
v___x_551_ = lean_box(0);
v_isShared_552_ = v_isSharedCheck_556_;
goto v_resetjp_550_;
}
v_resetjp_550_:
{
lean_object* v___x_554_; 
if (v_isShared_552_ == 0)
{
v___x_554_ = v___x_551_;
goto v_reusejp_553_;
}
else
{
lean_object* v_reuseFailAlloc_555_; 
v_reuseFailAlloc_555_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_555_, 0, v_a_549_);
v___x_554_ = v_reuseFailAlloc_555_;
goto v_reusejp_553_;
}
v_reusejp_553_:
{
return v___x_554_;
}
}
}
}
else
{
lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; 
v___x_557_ = l_Subarray_get___redArg(v_minors_481_, v_i_486_);
v___x_558_ = l_Lean_Expr_fvarId_x21(v___x_557_);
lean_dec(v___x_557_);
v___x_559_ = l_Lean_FVarId_getDecl___redArg(v___x_558_, v_a_489_, v_a_491_, v_a_492_);
if (lean_obj_tag(v___x_559_) == 0)
{
lean_object* v_a_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; 
v_a_560_ = lean_ctor_get(v___x_559_, 0);
lean_inc(v_a_560_);
lean_dec_ref_known(v___x_559_, 1);
v___x_561_ = l_Lean_LocalDecl_type(v_a_560_);
v___x_562_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors___closed__0));
lean_inc_ref(v_unit_484_);
lean_inc_ref(v_motives_480_);
lean_inc_ref(v_ourMotive_483_);
v___x_563_ = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1(v_ourMotive_483_, v_star_485_, v_i_486_, v___x_496_, v_recApp_488_, v_declName_476_, v_recInfo_477_, v_body_478_, v_params_479_, v_motives_480_, v_minors_481_, v_indicesMajor_482_, v_unit_484_, v_altVars_487_, v_a_560_, v_motives_480_, v_ourMotive_483_, v_unit_484_, v___x_561_, v___x_562_, v___x_562_, v_a_489_, v_a_490_, v_a_491_, v_a_492_);
return v___x_563_;
}
else
{
lean_object* v_a_564_; lean_object* v___x_566_; uint8_t v_isShared_567_; uint8_t v_isSharedCheck_571_; 
lean_dec(v___x_496_);
lean_dec_ref(v_recApp_488_);
lean_dec_ref(v_altVars_487_);
lean_dec(v_i_486_);
lean_dec_ref(v_star_485_);
lean_dec_ref(v_unit_484_);
lean_dec_ref(v_ourMotive_483_);
lean_dec_ref(v_indicesMajor_482_);
lean_dec_ref(v_minors_481_);
lean_dec_ref(v_motives_480_);
lean_dec_ref(v_params_479_);
lean_dec_ref(v_body_478_);
lean_dec_ref(v_recInfo_477_);
lean_dec(v_declName_476_);
v_a_564_ = lean_ctor_get(v___x_559_, 0);
v_isSharedCheck_571_ = !lean_is_exclusive(v___x_559_);
if (v_isSharedCheck_571_ == 0)
{
v___x_566_ = v___x_559_;
v_isShared_567_ = v_isSharedCheck_571_;
goto v_resetjp_565_;
}
else
{
lean_inc(v_a_564_);
lean_dec(v___x_559_);
v___x_566_ = lean_box(0);
v_isShared_567_ = v_isSharedCheck_571_;
goto v_resetjp_565_;
}
v_resetjp_565_:
{
lean_object* v___x_569_; 
if (v_isShared_567_ == 0)
{
v___x_569_ = v___x_566_;
goto v_reusejp_568_;
}
else
{
lean_object* v_reuseFailAlloc_570_; 
v_reuseFailAlloc_570_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_570_, 0, v_a_564_);
v___x_569_ = v_reuseFailAlloc_570_;
goto v_reusejp_568_;
}
v_reusejp_568_:
{
return v___x_569_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__4(lean_object* v_fields_572_, lean_object* v_minorVars_573_, uint8_t v___x_574_, uint8_t v___x_575_, uint8_t v___x_576_, lean_object* v_i_577_, lean_object* v_altVars_578_, lean_object* v_recApp_579_, lean_object* v_declName_580_, lean_object* v_recInfo_581_, lean_object* v_body_582_, lean_object* v_params_583_, lean_object* v_motives_584_, lean_object* v_minors_585_, lean_object* v_indicesMajor_586_, lean_object* v_ourMotive_587_, lean_object* v_unit_588_, lean_object* v_star_589_, lean_object* v_var_590_, lean_object* v___y_591_, lean_object* v___y_592_, lean_object* v___y_593_, lean_object* v___y_594_){
_start:
{
lean_object* v___x_596_; lean_object* v___x_597_; 
lean_inc_ref(v_var_590_);
v___x_596_ = l_Lean_mkAppN(v_var_590_, v_fields_572_);
v___x_597_ = l_Lean_Meta_mkLambdaFVars(v_minorVars_573_, v___x_596_, v___x_574_, v___x_575_, v___x_574_, v___x_575_, v___x_576_, v___y_591_, v___y_592_, v___y_593_, v___y_594_);
if (lean_obj_tag(v___x_597_) == 0)
{
lean_object* v_a_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; 
v_a_598_ = lean_ctor_get(v___x_597_, 0);
lean_inc(v_a_598_);
lean_dec_ref_known(v___x_597_, 1);
v___x_599_ = lean_unsigned_to_nat(1u);
v___x_600_ = lean_nat_add(v_i_577_, v___x_599_);
v___x_601_ = lean_array_push(v_altVars_578_, v_var_590_);
v___x_602_ = l_Lean_Expr_app___override(v_recApp_579_, v_a_598_);
v___x_603_ = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors(v_declName_580_, v_recInfo_581_, v_body_582_, v_params_583_, v_motives_584_, v_minors_585_, v_indicesMajor_586_, v_ourMotive_587_, v_unit_588_, v_star_589_, v___x_600_, v___x_601_, v___x_602_, v___y_591_, v___y_592_, v___y_593_, v___y_594_);
return v___x_603_;
}
else
{
lean_object* v_a_604_; lean_object* v___x_606_; uint8_t v_isShared_607_; uint8_t v_isSharedCheck_611_; 
lean_dec_ref(v_var_590_);
lean_dec_ref(v_star_589_);
lean_dec_ref(v_unit_588_);
lean_dec_ref(v_ourMotive_587_);
lean_dec_ref(v_indicesMajor_586_);
lean_dec_ref(v_minors_585_);
lean_dec_ref(v_motives_584_);
lean_dec_ref(v_params_583_);
lean_dec_ref(v_body_582_);
lean_dec_ref(v_recInfo_581_);
lean_dec(v_declName_580_);
lean_dec_ref(v_recApp_579_);
lean_dec_ref(v_altVars_578_);
v_a_604_ = lean_ctor_get(v___x_597_, 0);
v_isSharedCheck_611_ = !lean_is_exclusive(v___x_597_);
if (v_isSharedCheck_611_ == 0)
{
v___x_606_ = v___x_597_;
v_isShared_607_ = v_isSharedCheck_611_;
goto v_resetjp_605_;
}
else
{
lean_inc(v_a_604_);
lean_dec(v___x_597_);
v___x_606_ = lean_box(0);
v_isShared_607_ = v_isSharedCheck_611_;
goto v_resetjp_605_;
}
v_resetjp_605_:
{
lean_object* v___x_609_; 
if (v_isShared_607_ == 0)
{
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
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__4___boxed(lean_object** _args){
lean_object* v_fields_612_ = _args[0];
lean_object* v_minorVars_613_ = _args[1];
lean_object* v___x_614_ = _args[2];
lean_object* v___x_615_ = _args[3];
lean_object* v___x_616_ = _args[4];
lean_object* v_i_617_ = _args[5];
lean_object* v_altVars_618_ = _args[6];
lean_object* v_recApp_619_ = _args[7];
lean_object* v_declName_620_ = _args[8];
lean_object* v_recInfo_621_ = _args[9];
lean_object* v_body_622_ = _args[10];
lean_object* v_params_623_ = _args[11];
lean_object* v_motives_624_ = _args[12];
lean_object* v_minors_625_ = _args[13];
lean_object* v_indicesMajor_626_ = _args[14];
lean_object* v_ourMotive_627_ = _args[15];
lean_object* v_unit_628_ = _args[16];
lean_object* v_star_629_ = _args[17];
lean_object* v_var_630_ = _args[18];
lean_object* v___y_631_ = _args[19];
lean_object* v___y_632_ = _args[20];
lean_object* v___y_633_ = _args[21];
lean_object* v___y_634_ = _args[22];
lean_object* v___y_635_ = _args[23];
_start:
{
uint8_t v___x_2236__boxed_636_; uint8_t v___x_2237__boxed_637_; uint8_t v___x_2238__boxed_638_; lean_object* v_res_639_; 
v___x_2236__boxed_636_ = lean_unbox(v___x_614_);
v___x_2237__boxed_637_ = lean_unbox(v___x_615_);
v___x_2238__boxed_638_ = lean_unbox(v___x_616_);
v_res_639_ = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__4(v_fields_612_, v_minorVars_613_, v___x_2236__boxed_636_, v___x_2237__boxed_637_, v___x_2238__boxed_638_, v_i_617_, v_altVars_618_, v_recApp_619_, v_declName_620_, v_recInfo_621_, v_body_622_, v_params_623_, v_motives_624_, v_minors_625_, v_indicesMajor_626_, v_ourMotive_627_, v_unit_628_, v_star_629_, v_var_630_, v___y_631_, v___y_632_, v___y_633_, v___y_634_);
lean_dec(v___y_634_);
lean_dec_ref(v___y_633_);
lean_dec(v___y_632_);
lean_dec_ref(v___y_631_);
lean_dec(v_i_617_);
lean_dec_ref(v_minorVars_613_);
lean_dec_ref(v_fields_612_);
return v_res_639_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1(lean_object* v_ourMotive_640_, lean_object* v_star_641_, lean_object* v_i_642_, lean_object* v___x_643_, lean_object* v_recApp_644_, lean_object* v_declName_645_, lean_object* v_recInfo_646_, lean_object* v_body_647_, lean_object* v_params_648_, lean_object* v_motives_649_, lean_object* v_minors_650_, lean_object* v_indicesMajor_651_, lean_object* v_unit_652_, lean_object* v_altVars_653_, lean_object* v_a_654_, lean_object* v_motives_655_, lean_object* v_ourMotive_656_, lean_object* v_unit_657_, lean_object* v_type_658_, lean_object* v_minorVars_659_, lean_object* v_fields_660_, lean_object* v_a_661_, lean_object* v_a_662_, lean_object* v_a_663_, lean_object* v_a_664_){
_start:
{
if (lean_obj_tag(v_type_658_) == 7)
{
lean_object* v_binderName_666_; lean_object* v_binderType_667_; lean_object* v_body_668_; uint8_t v_binderInfo_669_; lean_object* v_t_670_; lean_object* v___x_671_; lean_object* v_head_672_; uint8_t v___x_673_; 
v_binderName_666_ = lean_ctor_get(v_type_658_, 0);
lean_inc(v_binderName_666_);
v_binderType_667_ = lean_ctor_get(v_type_658_, 1);
lean_inc_ref(v_binderType_667_);
v_body_668_ = lean_ctor_get(v_type_658_, 2);
lean_inc_ref(v_body_668_);
v_binderInfo_669_ = lean_ctor_get_uint8(v_type_658_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_type_658_, 3);
v_t_670_ = lean_expr_instantiate_rev(v_binderType_667_, v_minorVars_659_);
lean_dec_ref(v_binderType_667_);
v___x_671_ = l_Lean_Expr_getForallBody(v_t_670_);
v_head_672_ = l_Lean_Expr_getAppFn(v___x_671_);
lean_dec_ref(v___x_671_);
v___x_673_ = l_Array_contains___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__1(v_motives_655_, v_head_672_);
if (v___x_673_ == 0)
{
lean_object* v___f_674_; uint8_t v___x_675_; lean_object* v___x_676_; 
lean_dec_ref(v_head_672_);
v___f_674_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__0___boxed), 27, 21);
lean_closure_set(v___f_674_, 0, v_minorVars_659_);
lean_closure_set(v___f_674_, 1, v_fields_660_);
lean_closure_set(v___f_674_, 2, v_ourMotive_640_);
lean_closure_set(v___f_674_, 3, v_star_641_);
lean_closure_set(v___f_674_, 4, v_i_642_);
lean_closure_set(v___f_674_, 5, v___x_643_);
lean_closure_set(v___f_674_, 6, v_recApp_644_);
lean_closure_set(v___f_674_, 7, v_declName_645_);
lean_closure_set(v___f_674_, 8, v_recInfo_646_);
lean_closure_set(v___f_674_, 9, v_body_647_);
lean_closure_set(v___f_674_, 10, v_params_648_);
lean_closure_set(v___f_674_, 11, v_motives_649_);
lean_closure_set(v___f_674_, 12, v_minors_650_);
lean_closure_set(v___f_674_, 13, v_indicesMajor_651_);
lean_closure_set(v___f_674_, 14, v_unit_652_);
lean_closure_set(v___f_674_, 15, v_altVars_653_);
lean_closure_set(v___f_674_, 16, v_a_654_);
lean_closure_set(v___f_674_, 17, v_motives_655_);
lean_closure_set(v___f_674_, 18, v_ourMotive_656_);
lean_closure_set(v___f_674_, 19, v_unit_657_);
lean_closure_set(v___f_674_, 20, v_body_668_);
v___x_675_ = 0;
v___x_676_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg(v_binderName_666_, v_binderInfo_669_, v_t_670_, v___f_674_, v___x_675_, v_a_661_, v_a_662_, v_a_663_, v_a_664_);
return v___x_676_;
}
else
{
uint8_t v___x_677_; 
v___x_677_ = lean_expr_eqv(v_ourMotive_656_, v_head_672_);
lean_dec_ref(v_head_672_);
if (v___x_677_ == 0)
{
lean_object* v___f_678_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___f_681_; lean_object* v___x_682_; 
lean_inc_ref(v_unit_657_);
v___f_678_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__1___boxed), 27, 21);
lean_closure_set(v___f_678_, 0, v_minorVars_659_);
lean_closure_set(v___f_678_, 1, v_ourMotive_640_);
lean_closure_set(v___f_678_, 2, v_star_641_);
lean_closure_set(v___f_678_, 3, v_i_642_);
lean_closure_set(v___f_678_, 4, v___x_643_);
lean_closure_set(v___f_678_, 5, v_recApp_644_);
lean_closure_set(v___f_678_, 6, v_declName_645_);
lean_closure_set(v___f_678_, 7, v_recInfo_646_);
lean_closure_set(v___f_678_, 8, v_body_647_);
lean_closure_set(v___f_678_, 9, v_params_648_);
lean_closure_set(v___f_678_, 10, v_motives_649_);
lean_closure_set(v___f_678_, 11, v_minors_650_);
lean_closure_set(v___f_678_, 12, v_indicesMajor_651_);
lean_closure_set(v___f_678_, 13, v_unit_652_);
lean_closure_set(v___f_678_, 14, v_altVars_653_);
lean_closure_set(v___f_678_, 15, v_a_654_);
lean_closure_set(v___f_678_, 16, v_motives_655_);
lean_closure_set(v___f_678_, 17, v_ourMotive_656_);
lean_closure_set(v___f_678_, 18, v_unit_657_);
lean_closure_set(v___f_678_, 19, v_body_668_);
lean_closure_set(v___f_678_, 20, v_fields_660_);
v___x_679_ = lean_box(v___x_677_);
v___x_680_ = lean_box(v___x_673_);
v___f_681_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___lam__2___boxed), 10, 3);
lean_closure_set(v___f_681_, 0, v_unit_657_);
lean_closure_set(v___f_681_, 1, v___x_679_);
lean_closure_set(v___f_681_, 2, v___x_680_);
v___x_682_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg(v_t_670_, v___f_681_, v___x_677_, v_a_661_, v_a_662_, v_a_663_, v_a_664_);
if (lean_obj_tag(v___x_682_) == 0)
{
lean_object* v_a_683_; uint8_t v___x_684_; lean_object* v___x_685_; 
v_a_683_ = lean_ctor_get(v___x_682_, 0);
lean_inc(v_a_683_);
lean_dec_ref_known(v___x_682_, 1);
v___x_684_ = 0;
v___x_685_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg(v_binderName_666_, v_binderInfo_669_, v_a_683_, v___f_678_, v___x_684_, v_a_661_, v_a_662_, v_a_663_, v_a_664_);
return v___x_685_;
}
else
{
lean_object* v_a_686_; lean_object* v___x_688_; uint8_t v_isShared_689_; uint8_t v_isSharedCheck_693_; 
lean_dec_ref(v___f_678_);
lean_dec(v_binderName_666_);
v_a_686_ = lean_ctor_get(v___x_682_, 0);
v_isSharedCheck_693_ = !lean_is_exclusive(v___x_682_);
if (v_isSharedCheck_693_ == 0)
{
v___x_688_ = v___x_682_;
v_isShared_689_ = v_isSharedCheck_693_;
goto v_resetjp_687_;
}
else
{
lean_inc(v_a_686_);
lean_dec(v___x_682_);
v___x_688_ = lean_box(0);
v_isShared_689_ = v_isSharedCheck_693_;
goto v_resetjp_687_;
}
v_resetjp_687_:
{
lean_object* v___x_691_; 
if (v_isShared_689_ == 0)
{
v___x_691_ = v___x_688_;
goto v_reusejp_690_;
}
else
{
lean_object* v_reuseFailAlloc_692_; 
v_reuseFailAlloc_692_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_692_, 0, v_a_686_);
v___x_691_ = v_reuseFailAlloc_692_;
goto v_reusejp_690_;
}
v_reusejp_690_:
{
return v___x_691_;
}
}
}
}
else
{
lean_object* v___f_694_; uint8_t v___x_695_; lean_object* v___x_696_; 
v___f_694_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__1___boxed), 27, 21);
lean_closure_set(v___f_694_, 0, v_minorVars_659_);
lean_closure_set(v___f_694_, 1, v_ourMotive_640_);
lean_closure_set(v___f_694_, 2, v_star_641_);
lean_closure_set(v___f_694_, 3, v_i_642_);
lean_closure_set(v___f_694_, 4, v___x_643_);
lean_closure_set(v___f_694_, 5, v_recApp_644_);
lean_closure_set(v___f_694_, 6, v_declName_645_);
lean_closure_set(v___f_694_, 7, v_recInfo_646_);
lean_closure_set(v___f_694_, 8, v_body_647_);
lean_closure_set(v___f_694_, 9, v_params_648_);
lean_closure_set(v___f_694_, 10, v_motives_649_);
lean_closure_set(v___f_694_, 11, v_minors_650_);
lean_closure_set(v___f_694_, 12, v_indicesMajor_651_);
lean_closure_set(v___f_694_, 13, v_unit_652_);
lean_closure_set(v___f_694_, 14, v_altVars_653_);
lean_closure_set(v___f_694_, 15, v_a_654_);
lean_closure_set(v___f_694_, 16, v_motives_655_);
lean_closure_set(v___f_694_, 17, v_ourMotive_656_);
lean_closure_set(v___f_694_, 18, v_unit_657_);
lean_closure_set(v___f_694_, 19, v_body_668_);
lean_closure_set(v___f_694_, 20, v_fields_660_);
v___x_695_ = 0;
v___x_696_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg(v_binderName_666_, v_binderInfo_669_, v_t_670_, v___f_694_, v___x_695_, v_a_661_, v_a_662_, v_a_663_, v_a_664_);
return v___x_696_;
}
}
}
else
{
uint8_t v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; uint8_t v___x_700_; 
lean_dec_ref(v_unit_657_);
lean_dec_ref(v_ourMotive_656_);
lean_dec_ref(v_motives_655_);
v___x_697_ = lean_nat_dec_lt(v_i_642_, v___x_643_);
lean_dec(v___x_643_);
v___x_698_ = lean_expr_instantiate_rev(v_type_658_, v_minorVars_659_);
lean_dec_ref(v_type_658_);
v___x_699_ = l_Lean_Expr_getAppFn(v___x_698_);
v___x_700_ = lean_expr_eqv(v___x_699_, v_ourMotive_640_);
lean_dec_ref(v___x_699_);
if (v___x_700_ == 0)
{
uint8_t v___x_701_; lean_object* v___x_702_; 
lean_dec_ref(v___x_698_);
lean_dec_ref(v_fields_660_);
lean_dec_ref(v_a_654_);
v___x_701_ = 1;
lean_inc_ref(v_star_641_);
v___x_702_ = l_Lean_Meta_mkLambdaFVars(v_minorVars_659_, v_star_641_, v___x_700_, v___x_697_, v___x_700_, v___x_697_, v___x_701_, v_a_661_, v_a_662_, v_a_663_, v_a_664_);
lean_dec_ref(v_minorVars_659_);
if (lean_obj_tag(v___x_702_) == 0)
{
lean_object* v_a_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; 
v_a_703_ = lean_ctor_get(v___x_702_, 0);
lean_inc(v_a_703_);
lean_dec_ref_known(v___x_702_, 1);
v___x_704_ = lean_unsigned_to_nat(1u);
v___x_705_ = lean_nat_add(v_i_642_, v___x_704_);
lean_dec(v_i_642_);
v___x_706_ = l_Lean_Expr_app___override(v_recApp_644_, v_a_703_);
v___x_707_ = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors(v_declName_645_, v_recInfo_646_, v_body_647_, v_params_648_, v_motives_649_, v_minors_650_, v_indicesMajor_651_, v_ourMotive_640_, v_unit_652_, v_star_641_, v___x_705_, v_altVars_653_, v___x_706_, v_a_661_, v_a_662_, v_a_663_, v_a_664_);
return v___x_707_;
}
else
{
lean_object* v_a_708_; lean_object* v___x_710_; uint8_t v_isShared_711_; uint8_t v_isSharedCheck_715_; 
lean_dec_ref(v_altVars_653_);
lean_dec_ref(v_unit_652_);
lean_dec_ref(v_indicesMajor_651_);
lean_dec_ref(v_minors_650_);
lean_dec_ref(v_motives_649_);
lean_dec_ref(v_params_648_);
lean_dec_ref(v_body_647_);
lean_dec_ref(v_recInfo_646_);
lean_dec(v_declName_645_);
lean_dec_ref(v_recApp_644_);
lean_dec(v_i_642_);
lean_dec_ref(v_star_641_);
lean_dec_ref(v_ourMotive_640_);
v_a_708_ = lean_ctor_get(v___x_702_, 0);
v_isSharedCheck_715_ = !lean_is_exclusive(v___x_702_);
if (v_isSharedCheck_715_ == 0)
{
v___x_710_ = v___x_702_;
v_isShared_711_ = v_isSharedCheck_715_;
goto v_resetjp_709_;
}
else
{
lean_inc(v_a_708_);
lean_dec(v___x_702_);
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
else
{
uint8_t v___x_716_; uint8_t v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___f_721_; lean_object* v___x_722_; 
v___x_716_ = 0;
v___x_717_ = 1;
v___x_718_ = lean_box(v___x_716_);
v___x_719_ = lean_box(v___x_697_);
v___x_720_ = lean_box(v___x_717_);
lean_inc_ref(v_fields_660_);
v___f_721_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__4___boxed), 24, 18);
lean_closure_set(v___f_721_, 0, v_fields_660_);
lean_closure_set(v___f_721_, 1, v_minorVars_659_);
lean_closure_set(v___f_721_, 2, v___x_718_);
lean_closure_set(v___f_721_, 3, v___x_719_);
lean_closure_set(v___f_721_, 4, v___x_720_);
lean_closure_set(v___f_721_, 5, v_i_642_);
lean_closure_set(v___f_721_, 6, v_altVars_653_);
lean_closure_set(v___f_721_, 7, v_recApp_644_);
lean_closure_set(v___f_721_, 8, v_declName_645_);
lean_closure_set(v___f_721_, 9, v_recInfo_646_);
lean_closure_set(v___f_721_, 10, v_body_647_);
lean_closure_set(v___f_721_, 11, v_params_648_);
lean_closure_set(v___f_721_, 12, v_motives_649_);
lean_closure_set(v___f_721_, 13, v_minors_650_);
lean_closure_set(v___f_721_, 14, v_indicesMajor_651_);
lean_closure_set(v___f_721_, 15, v_ourMotive_640_);
lean_closure_set(v___f_721_, 16, v_unit_652_);
lean_closure_set(v___f_721_, 17, v_star_641_);
v___x_722_ = l_Lean_Meta_mkForallFVars(v_fields_660_, v___x_698_, v___x_716_, v___x_697_, v___x_697_, v___x_717_, v_a_661_, v_a_662_, v_a_663_, v_a_664_);
lean_dec_ref(v_fields_660_);
if (lean_obj_tag(v___x_722_) == 0)
{
lean_object* v_a_723_; lean_object* v___x_724_; uint8_t v___x_725_; uint8_t v___x_726_; lean_object* v___x_727_; 
v_a_723_ = lean_ctor_get(v___x_722_, 0);
lean_inc(v_a_723_);
lean_dec_ref_known(v___x_722_, 1);
v___x_724_ = l_Lean_LocalDecl_userName(v_a_654_);
v___x_725_ = l_Lean_LocalDecl_binderInfo(v_a_654_);
lean_dec_ref(v_a_654_);
v___x_726_ = 0;
v___x_727_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg(v___x_724_, v___x_725_, v_a_723_, v___f_721_, v___x_726_, v_a_661_, v_a_662_, v_a_663_, v_a_664_);
return v___x_727_;
}
else
{
lean_object* v_a_728_; lean_object* v___x_730_; uint8_t v_isShared_731_; uint8_t v_isSharedCheck_735_; 
lean_dec_ref(v___f_721_);
lean_dec_ref(v_a_654_);
v_a_728_ = lean_ctor_get(v___x_722_, 0);
v_isSharedCheck_735_ = !lean_is_exclusive(v___x_722_);
if (v_isSharedCheck_735_ == 0)
{
v___x_730_ = v___x_722_;
v_isShared_731_ = v_isSharedCheck_735_;
goto v_resetjp_729_;
}
else
{
lean_inc(v_a_728_);
lean_dec(v___x_722_);
v___x_730_ = lean_box(0);
v_isShared_731_ = v_isSharedCheck_735_;
goto v_resetjp_729_;
}
v_resetjp_729_:
{
lean_object* v___x_733_; 
if (v_isShared_731_ == 0)
{
v___x_733_ = v___x_730_;
goto v_reusejp_732_;
}
else
{
lean_object* v_reuseFailAlloc_734_; 
v_reuseFailAlloc_734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_734_, 0, v_a_728_);
v___x_733_ = v_reuseFailAlloc_734_;
goto v_reusejp_732_;
}
v_reusejp_732_:
{
return v___x_733_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___lam__1(lean_object* v_minorVars_736_, lean_object* v_ourMotive_737_, lean_object* v_star_738_, lean_object* v_i_739_, lean_object* v___x_740_, lean_object* v_recApp_741_, lean_object* v_declName_742_, lean_object* v_recInfo_743_, lean_object* v_body_744_, lean_object* v_params_745_, lean_object* v_motives_746_, lean_object* v_minors_747_, lean_object* v_indicesMajor_748_, lean_object* v_unit_749_, lean_object* v_altVars_750_, lean_object* v_a_751_, lean_object* v_motives_752_, lean_object* v_ourMotive_753_, lean_object* v_unit_754_, lean_object* v_body_755_, lean_object* v_fields_756_, lean_object* v_var_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_){
_start:
{
lean_object* v___x_763_; lean_object* v___x_764_; 
v___x_763_ = lean_array_push(v_minorVars_736_, v_var_757_);
v___x_764_ = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1(v_ourMotive_737_, v_star_738_, v_i_739_, v___x_740_, v_recApp_741_, v_declName_742_, v_recInfo_743_, v_body_744_, v_params_745_, v_motives_746_, v_minors_747_, v_indicesMajor_748_, v_unit_749_, v_altVars_750_, v_a_751_, v_motives_752_, v_ourMotive_753_, v_unit_754_, v_body_755_, v___x_763_, v_fields_756_, v___y_758_, v___y_759_, v___y_760_, v___y_761_);
return v___x_764_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors___boxed(lean_object** _args){
lean_object* v_declName_765_ = _args[0];
lean_object* v_recInfo_766_ = _args[1];
lean_object* v_body_767_ = _args[2];
lean_object* v_params_768_ = _args[3];
lean_object* v_motives_769_ = _args[4];
lean_object* v_minors_770_ = _args[5];
lean_object* v_indicesMajor_771_ = _args[6];
lean_object* v_ourMotive_772_ = _args[7];
lean_object* v_unit_773_ = _args[8];
lean_object* v_star_774_ = _args[9];
lean_object* v_i_775_ = _args[10];
lean_object* v_altVars_776_ = _args[11];
lean_object* v_recApp_777_ = _args[12];
lean_object* v_a_778_ = _args[13];
lean_object* v_a_779_ = _args[14];
lean_object* v_a_780_ = _args[15];
lean_object* v_a_781_ = _args[16];
lean_object* v_a_782_ = _args[17];
_start:
{
lean_object* v_res_783_; 
v_res_783_ = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors(v_declName_765_, v_recInfo_766_, v_body_767_, v_params_768_, v_motives_769_, v_minors_770_, v_indicesMajor_771_, v_ourMotive_772_, v_unit_773_, v_star_774_, v_i_775_, v_altVars_776_, v_recApp_777_, v_a_778_, v_a_779_, v_a_780_, v_a_781_);
lean_dec(v_a_781_);
lean_dec_ref(v_a_780_);
lean_dec(v_a_779_);
lean_dec_ref(v_a_778_);
return v_res_783_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1___boxed(lean_object** _args){
lean_object* v_ourMotive_784_ = _args[0];
lean_object* v_star_785_ = _args[1];
lean_object* v_i_786_ = _args[2];
lean_object* v___x_787_ = _args[3];
lean_object* v_recApp_788_ = _args[4];
lean_object* v_declName_789_ = _args[5];
lean_object* v_recInfo_790_ = _args[6];
lean_object* v_body_791_ = _args[7];
lean_object* v_params_792_ = _args[8];
lean_object* v_motives_793_ = _args[9];
lean_object* v_minors_794_ = _args[10];
lean_object* v_indicesMajor_795_ = _args[11];
lean_object* v_unit_796_ = _args[12];
lean_object* v_altVars_797_ = _args[13];
lean_object* v_a_798_ = _args[14];
lean_object* v_motives_799_ = _args[15];
lean_object* v_ourMotive_800_ = _args[16];
lean_object* v_unit_801_ = _args[17];
lean_object* v_type_802_ = _args[18];
lean_object* v_minorVars_803_ = _args[19];
lean_object* v_fields_804_ = _args[20];
lean_object* v_a_805_ = _args[21];
lean_object* v_a_806_ = _args[22];
lean_object* v_a_807_ = _args[23];
lean_object* v_a_808_ = _args[24];
lean_object* v_a_809_ = _args[25];
_start:
{
lean_object* v_res_810_; 
v_res_810_ = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1(v_ourMotive_784_, v_star_785_, v_i_786_, v___x_787_, v_recApp_788_, v_declName_789_, v_recInfo_790_, v_body_791_, v_params_792_, v_motives_793_, v_minors_794_, v_indicesMajor_795_, v_unit_796_, v_altVars_797_, v_a_798_, v_motives_799_, v_ourMotive_800_, v_unit_801_, v_type_802_, v_minorVars_803_, v_fields_804_, v_a_805_, v_a_806_, v_a_807_, v_a_808_);
lean_dec(v_a_808_);
lean_dec_ref(v_a_807_);
lean_dec(v_a_806_);
lean_dec_ref(v_a_805_);
return v_res_810_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2(lean_object* v_00_u03b1_811_, lean_object* v_type_812_, lean_object* v_k_813_, uint8_t v_cleanupAnnotations_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_){
_start:
{
lean_object* v___x_820_; 
v___x_820_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg(v_type_812_, v_k_813_, v_cleanupAnnotations_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_);
return v___x_820_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___boxed(lean_object* v_00_u03b1_821_, lean_object* v_type_822_, lean_object* v_k_823_, lean_object* v_cleanupAnnotations_824_, lean_object* v___y_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_830_; lean_object* v_res_831_; 
v_cleanupAnnotations_boxed_830_ = lean_unbox(v_cleanupAnnotations_824_);
v_res_831_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2(v_00_u03b1_821_, v_type_822_, v_k_823_, v_cleanupAnnotations_boxed_830_, v___y_825_, v___y_826_, v___y_827_, v___y_828_);
lean_dec(v___y_828_);
lean_dec_ref(v___y_827_);
lean_dec(v___y_826_);
lean_dec_ref(v___y_825_);
return v_res_831_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnFromRec___lam__0(lean_object* v_x_832_, lean_object* v_s_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_){
_start:
{
lean_object* v___x_839_; lean_object* v___x_840_; 
v___x_839_ = l_Lean_Expr_sortLevel_x21(v_s_833_);
v___x_840_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_840_, 0, v___x_839_);
return v___x_840_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnFromRec___lam__0___boxed(lean_object* v_x_841_, lean_object* v_s_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_, lean_object* v___y_846_, lean_object* v___y_847_){
_start:
{
lean_object* v_res_848_; 
v_res_848_ = l_Lean_mkCasesOnFromRec___lam__0(v_x_841_, v_s_842_, v___y_843_, v___y_844_, v___y_845_, v___y_846_);
lean_dec(v___y_846_);
lean_dec_ref(v___y_845_);
lean_dec(v___y_844_);
lean_dec_ref(v___y_843_);
lean_dec_ref(v_s_842_);
lean_dec_ref(v_x_841_);
return v_res_848_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkCasesOnFromRec_spec__3___lam__0(lean_object* v___x_849_, uint8_t v___x_850_, uint8_t v___x_851_, lean_object* v_ys_852_, lean_object* v_x_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_){
_start:
{
uint8_t v___x_859_; lean_object* v___x_860_; 
v___x_859_ = 1;
v___x_860_ = l_Lean_Meta_mkLambdaFVars(v_ys_852_, v___x_849_, v___x_850_, v___x_851_, v___x_850_, v___x_851_, v___x_859_, v___y_854_, v___y_855_, v___y_856_, v___y_857_);
return v___x_860_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkCasesOnFromRec_spec__3___lam__0___boxed(lean_object* v___x_861_, lean_object* v___x_862_, lean_object* v___x_863_, lean_object* v_ys_864_, lean_object* v_x_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_){
_start:
{
uint8_t v___x_3787__boxed_871_; uint8_t v___x_3788__boxed_872_; lean_object* v_res_873_; 
v___x_3787__boxed_871_ = lean_unbox(v___x_862_);
v___x_3788__boxed_872_ = lean_unbox(v___x_863_);
v_res_873_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkCasesOnFromRec_spec__3___lam__0(v___x_861_, v___x_3787__boxed_871_, v___x_3788__boxed_872_, v_ys_864_, v_x_865_, v___y_866_, v___y_867_, v___y_868_, v___y_869_);
lean_dec(v___y_869_);
lean_dec_ref(v___y_868_);
lean_dec(v___y_867_);
lean_dec_ref(v___y_866_);
lean_dec_ref(v_x_865_);
lean_dec_ref(v_ys_864_);
return v_res_873_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkCasesOnFromRec_spec__3(lean_object* v___x_874_, lean_object* v___x_875_, lean_object* v_as_876_, size_t v_sz_877_, size_t v_i_878_, lean_object* v_b_879_, lean_object* v___y_880_, lean_object* v___y_881_, lean_object* v___y_882_, lean_object* v___y_883_){
_start:
{
lean_object* v_a_886_; uint8_t v___x_890_; 
v___x_890_ = lean_usize_dec_lt(v_i_878_, v_sz_877_);
if (v___x_890_ == 0)
{
lean_object* v___x_891_; 
lean_dec_ref(v___x_875_);
v___x_891_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_891_, 0, v_b_879_);
return v___x_891_;
}
else
{
lean_object* v_a_892_; uint8_t v___x_893_; 
v_a_892_ = lean_array_uget_borrowed(v_as_876_, v_i_878_);
v___x_893_ = lean_expr_eqv(v_a_892_, v___x_874_);
if (v___x_893_ == 0)
{
lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___f_896_; lean_object* v___x_897_; 
v___x_894_ = lean_box(v___x_893_);
v___x_895_ = lean_box(v___x_890_);
lean_inc_ref(v___x_875_);
v___f_896_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkCasesOnFromRec_spec__3___lam__0___boxed), 10, 3);
lean_closure_set(v___f_896_, 0, v___x_875_);
lean_closure_set(v___f_896_, 1, v___x_894_);
lean_closure_set(v___f_896_, 2, v___x_895_);
lean_inc(v_a_892_);
v___x_897_ = lean_infer_type(v_a_892_, v___y_880_, v___y_881_, v___y_882_, v___y_883_);
if (lean_obj_tag(v___x_897_) == 0)
{
lean_object* v_a_898_; lean_object* v___x_899_; 
v_a_898_ = lean_ctor_get(v___x_897_, 0);
lean_inc(v_a_898_);
lean_dec_ref_known(v___x_897_, 1);
v___x_899_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg(v_a_898_, v___f_896_, v___x_893_, v___y_880_, v___y_881_, v___y_882_, v___y_883_);
if (lean_obj_tag(v___x_899_) == 0)
{
lean_object* v_a_900_; lean_object* v___x_901_; 
v_a_900_ = lean_ctor_get(v___x_899_, 0);
lean_inc(v_a_900_);
lean_dec_ref_known(v___x_899_, 1);
v___x_901_ = l_Lean_Expr_app___override(v_b_879_, v_a_900_);
v_a_886_ = v___x_901_;
goto v___jp_885_;
}
else
{
lean_dec_ref(v_b_879_);
lean_dec_ref(v___x_875_);
return v___x_899_;
}
}
else
{
lean_dec_ref(v___f_896_);
lean_dec_ref(v_b_879_);
lean_dec_ref(v___x_875_);
return v___x_897_;
}
}
else
{
lean_object* v___x_902_; 
lean_inc(v_a_892_);
v___x_902_ = l_Lean_Expr_app___override(v_b_879_, v_a_892_);
v_a_886_ = v___x_902_;
goto v___jp_885_;
}
}
v___jp_885_:
{
size_t v___x_887_; size_t v___x_888_; 
v___x_887_ = ((size_t)1ULL);
v___x_888_ = lean_usize_add(v_i_878_, v___x_887_);
v_i_878_ = v___x_888_;
v_b_879_ = v_a_886_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkCasesOnFromRec_spec__3___boxed(lean_object* v___x_903_, lean_object* v___x_904_, lean_object* v_as_905_, lean_object* v_sz_906_, lean_object* v_i_907_, lean_object* v_b_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_){
_start:
{
size_t v_sz_boxed_914_; size_t v_i_boxed_915_; lean_object* v_res_916_; 
v_sz_boxed_914_ = lean_unbox_usize(v_sz_906_);
lean_dec(v_sz_906_);
v_i_boxed_915_ = lean_unbox_usize(v_i_907_);
lean_dec(v_i_907_);
v_res_916_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkCasesOnFromRec_spec__3(v___x_903_, v___x_904_, v_as_905_, v_sz_boxed_914_, v_i_boxed_915_, v_b_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_);
lean_dec(v___y_912_);
lean_dec_ref(v___y_911_);
lean_dec(v___y_910_);
lean_dec_ref(v___y_909_);
lean_dec_ref(v_as_905_);
lean_dec_ref(v___x_903_);
return v_res_916_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_mkCasesOnFromRec_spec__1___redArg(lean_object* v_a_917_, lean_object* v_b_918_){
_start:
{
lean_object* v_array_919_; lean_object* v_start_920_; lean_object* v_stop_921_; lean_object* v___x_923_; uint8_t v_isShared_924_; uint8_t v_isSharedCheck_934_; 
v_array_919_ = lean_ctor_get(v_a_917_, 0);
v_start_920_ = lean_ctor_get(v_a_917_, 1);
v_stop_921_ = lean_ctor_get(v_a_917_, 2);
v_isSharedCheck_934_ = !lean_is_exclusive(v_a_917_);
if (v_isSharedCheck_934_ == 0)
{
v___x_923_ = v_a_917_;
v_isShared_924_ = v_isSharedCheck_934_;
goto v_resetjp_922_;
}
else
{
lean_inc(v_stop_921_);
lean_inc(v_start_920_);
lean_inc(v_array_919_);
lean_dec(v_a_917_);
v___x_923_ = lean_box(0);
v_isShared_924_ = v_isSharedCheck_934_;
goto v_resetjp_922_;
}
v_resetjp_922_:
{
uint8_t v___x_925_; 
v___x_925_ = lean_nat_dec_lt(v_start_920_, v_stop_921_);
if (v___x_925_ == 0)
{
lean_del_object(v___x_923_);
lean_dec(v_stop_921_);
lean_dec(v_start_920_);
lean_dec_ref(v_array_919_);
return v_b_918_;
}
else
{
lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_929_; 
v___x_926_ = lean_unsigned_to_nat(1u);
v___x_927_ = lean_nat_add(v_start_920_, v___x_926_);
lean_inc_ref(v_array_919_);
if (v_isShared_924_ == 0)
{
lean_ctor_set(v___x_923_, 1, v___x_927_);
v___x_929_ = v___x_923_;
goto v_reusejp_928_;
}
else
{
lean_object* v_reuseFailAlloc_933_; 
v_reuseFailAlloc_933_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_933_, 0, v_array_919_);
lean_ctor_set(v_reuseFailAlloc_933_, 1, v___x_927_);
lean_ctor_set(v_reuseFailAlloc_933_, 2, v_stop_921_);
v___x_929_ = v_reuseFailAlloc_933_;
goto v_reusejp_928_;
}
v_reusejp_928_:
{
lean_object* v___x_930_; lean_object* v___x_931_; 
v___x_930_ = lean_array_fget(v_array_919_, v_start_920_);
lean_dec(v_start_920_);
lean_dec_ref(v_array_919_);
v___x_931_ = lean_array_push(v_b_918_, v___x_930_);
v_a_917_ = v___x_929_;
v_b_918_ = v___x_931_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_mkCasesOnFromRec_spec__2(lean_object* v_a_935_, lean_object* v_a_936_){
_start:
{
if (lean_obj_tag(v_a_935_) == 0)
{
lean_object* v___x_937_; 
v___x_937_ = l_List_reverse___redArg(v_a_936_);
return v___x_937_;
}
else
{
lean_object* v_head_938_; lean_object* v_tail_939_; lean_object* v___x_941_; uint8_t v_isShared_942_; uint8_t v_isSharedCheck_948_; 
v_head_938_ = lean_ctor_get(v_a_935_, 0);
v_tail_939_ = lean_ctor_get(v_a_935_, 1);
v_isSharedCheck_948_ = !lean_is_exclusive(v_a_935_);
if (v_isSharedCheck_948_ == 0)
{
v___x_941_ = v_a_935_;
v_isShared_942_ = v_isSharedCheck_948_;
goto v_resetjp_940_;
}
else
{
lean_inc(v_tail_939_);
lean_inc(v_head_938_);
lean_dec(v_a_935_);
v___x_941_ = lean_box(0);
v_isShared_942_ = v_isSharedCheck_948_;
goto v_resetjp_940_;
}
v_resetjp_940_:
{
lean_object* v___x_943_; lean_object* v___x_945_; 
v___x_943_ = l_Lean_Level_param___override(v_head_938_);
if (v_isShared_942_ == 0)
{
lean_ctor_set(v___x_941_, 1, v_a_936_);
lean_ctor_set(v___x_941_, 0, v___x_943_);
v___x_945_ = v___x_941_;
goto v_reusejp_944_;
}
else
{
lean_object* v_reuseFailAlloc_947_; 
v_reuseFailAlloc_947_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_947_, 0, v___x_943_);
lean_ctor_set(v_reuseFailAlloc_947_, 1, v_a_936_);
v___x_945_ = v_reuseFailAlloc_947_;
goto v_reusejp_944_;
}
v_reusejp_944_:
{
v_a_935_ = v_tail_939_;
v_a_936_ = v___x_945_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnFromRec___lam__1(lean_object* v_numParams_956_, lean_object* v_a_957_, lean_object* v___f_958_, lean_object* v_levelParams_959_, lean_object* v_name_960_, lean_object* v_declName_961_, lean_object* v_xs_962_, lean_object* v_body_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_){
_start:
{
lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v_lower_978_; lean_object* v_upper_979_; lean_object* v___x_1026_; uint8_t v___x_1027_; 
v___x_969_ = lean_unsigned_to_nat(0u);
lean_inc(v_numParams_956_);
lean_inc_ref_n(v_xs_962_, 3);
v___x_970_ = l_Array_toSubarray___redArg(v_xs_962_, v___x_969_, v_numParams_956_);
v___x_971_ = l_Lean_RecursorVal_getFirstMinorIdx(v_a_957_);
lean_inc(v___x_971_);
v___x_972_ = l_Array_toSubarray___redArg(v_xs_962_, v_numParams_956_, v___x_971_);
v___x_973_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors___closed__0));
v___x_974_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_mkCasesOnFromRec_spec__1___redArg(v___x_972_, v___x_973_);
v___x_975_ = l_Lean_RecursorVal_getFirstIndexIdx(v_a_957_);
lean_inc(v___x_975_);
v___x_976_ = l_Array_toSubarray___redArg(v_xs_962_, v___x_971_, v___x_975_);
v___x_1026_ = lean_array_get_size(v_xs_962_);
v___x_1027_ = lean_nat_dec_le(v___x_975_, v___x_969_);
if (v___x_1027_ == 0)
{
v_lower_978_ = v___x_975_;
v_upper_979_ = v___x_1026_;
goto v___jp_977_;
}
else
{
lean_dec(v___x_975_);
v_lower_978_ = v___x_969_;
v_upper_979_ = v___x_1026_;
goto v___jp_977_;
}
v___jp_977_:
{
lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; 
v___x_980_ = l_Array_toSubarray___redArg(v_xs_962_, v_lower_978_, v_upper_979_);
v___x_981_ = l_Lean_Expr_getAppFn(v_body_963_);
lean_inc_ref(v___x_981_);
v___x_982_ = lean_infer_type(v___x_981_, v___y_964_, v___y_965_, v___y_966_, v___y_967_);
if (lean_obj_tag(v___x_982_) == 0)
{
lean_object* v_a_983_; uint8_t v___x_984_; lean_object* v___x_985_; 
v_a_983_ = lean_ctor_get(v___x_982_, 0);
lean_inc(v_a_983_);
lean_dec_ref_known(v___x_982_, 1);
v___x_984_ = 0;
v___x_985_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg(v_a_983_, v___f_958_, v___x_984_, v___y_964_, v___y_965_, v___y_966_, v___y_967_);
if (lean_obj_tag(v___x_985_) == 0)
{
lean_object* v_a_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; size_t v_sz_997_; size_t v___x_998_; lean_object* v___x_999_; 
v_a_986_ = lean_ctor_get(v___x_985_, 0);
lean_inc(v_a_986_);
lean_dec_ref_known(v___x_985_, 1);
v___x_987_ = ((lean_object*)(l_Lean_mkCasesOnFromRec___lam__1___closed__1));
v___x_988_ = lean_box(0);
v___x_989_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_989_, 0, v_a_986_);
lean_ctor_set(v___x_989_, 1, v___x_988_);
lean_inc_ref(v___x_989_);
v___x_990_ = l_Lean_Expr_const___override(v___x_987_, v___x_989_);
v___x_991_ = ((lean_object*)(l_Lean_mkCasesOnFromRec___lam__1___closed__3));
v___x_992_ = l_Lean_Expr_const___override(v___x_991_, v___x_989_);
v___x_993_ = l_List_mapTR_loop___at___00Lean_mkCasesOnFromRec_spec__2(v_levelParams_959_, v___x_988_);
v___x_994_ = l_Lean_Expr_const___override(v_name_960_, v___x_993_);
lean_inc_ref(v___x_970_);
v___x_995_ = l_Subarray_copy___redArg(v___x_970_);
v___x_996_ = l_Lean_mkAppN(v___x_994_, v___x_995_);
lean_dec_ref(v___x_995_);
v_sz_997_ = lean_array_size(v___x_974_);
v___x_998_ = ((size_t)0ULL);
lean_inc_ref(v___x_990_);
v___x_999_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_mkCasesOnFromRec_spec__3(v___x_981_, v___x_990_, v___x_974_, v_sz_997_, v___x_998_, v___x_996_, v___y_964_, v___y_965_, v___y_966_, v___y_967_);
if (lean_obj_tag(v___x_999_) == 0)
{
lean_object* v_a_1000_; lean_object* v___x_1001_; 
v_a_1000_ = lean_ctor_get(v___x_999_, 0);
lean_inc(v_a_1000_);
lean_dec_ref_known(v___x_999_, 1);
v___x_1001_ = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors(v_declName_961_, v_a_957_, v_body_963_, v___x_970_, v___x_974_, v___x_976_, v___x_980_, v___x_981_, v___x_990_, v___x_992_, v___x_969_, v___x_973_, v_a_1000_, v___y_964_, v___y_965_, v___y_966_, v___y_967_);
return v___x_1001_;
}
else
{
lean_object* v_a_1002_; lean_object* v___x_1004_; uint8_t v_isShared_1005_; uint8_t v_isSharedCheck_1009_; 
lean_dec_ref(v___x_992_);
lean_dec_ref(v___x_990_);
lean_dec_ref(v___x_981_);
lean_dec_ref(v___x_980_);
lean_dec_ref(v___x_976_);
lean_dec_ref(v___x_974_);
lean_dec_ref(v___x_970_);
lean_dec_ref(v_body_963_);
lean_dec(v_declName_961_);
lean_dec_ref(v_a_957_);
v_a_1002_ = lean_ctor_get(v___x_999_, 0);
v_isSharedCheck_1009_ = !lean_is_exclusive(v___x_999_);
if (v_isSharedCheck_1009_ == 0)
{
v___x_1004_ = v___x_999_;
v_isShared_1005_ = v_isSharedCheck_1009_;
goto v_resetjp_1003_;
}
else
{
lean_inc(v_a_1002_);
lean_dec(v___x_999_);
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
lean_object* v_a_1010_; lean_object* v___x_1012_; uint8_t v_isShared_1013_; uint8_t v_isSharedCheck_1017_; 
lean_dec_ref(v___x_981_);
lean_dec_ref(v___x_980_);
lean_dec_ref(v___x_976_);
lean_dec_ref(v___x_974_);
lean_dec_ref(v___x_970_);
lean_dec_ref(v_body_963_);
lean_dec(v_declName_961_);
lean_dec(v_name_960_);
lean_dec(v_levelParams_959_);
lean_dec_ref(v_a_957_);
v_a_1010_ = lean_ctor_get(v___x_985_, 0);
v_isSharedCheck_1017_ = !lean_is_exclusive(v___x_985_);
if (v_isSharedCheck_1017_ == 0)
{
v___x_1012_ = v___x_985_;
v_isShared_1013_ = v_isSharedCheck_1017_;
goto v_resetjp_1011_;
}
else
{
lean_inc(v_a_1010_);
lean_dec(v___x_985_);
v___x_1012_ = lean_box(0);
v_isShared_1013_ = v_isSharedCheck_1017_;
goto v_resetjp_1011_;
}
v_resetjp_1011_:
{
lean_object* v___x_1015_; 
if (v_isShared_1013_ == 0)
{
v___x_1015_ = v___x_1012_;
goto v_reusejp_1014_;
}
else
{
lean_object* v_reuseFailAlloc_1016_; 
v_reuseFailAlloc_1016_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1016_, 0, v_a_1010_);
v___x_1015_ = v_reuseFailAlloc_1016_;
goto v_reusejp_1014_;
}
v_reusejp_1014_:
{
return v___x_1015_;
}
}
}
}
else
{
lean_object* v_a_1018_; lean_object* v___x_1020_; uint8_t v_isShared_1021_; uint8_t v_isSharedCheck_1025_; 
lean_dec_ref(v___x_981_);
lean_dec_ref(v___x_980_);
lean_dec_ref(v___x_976_);
lean_dec_ref(v___x_974_);
lean_dec_ref(v___x_970_);
lean_dec_ref(v_body_963_);
lean_dec(v_declName_961_);
lean_dec(v_name_960_);
lean_dec(v_levelParams_959_);
lean_dec_ref(v___f_958_);
lean_dec_ref(v_a_957_);
v_a_1018_ = lean_ctor_get(v___x_982_, 0);
v_isSharedCheck_1025_ = !lean_is_exclusive(v___x_982_);
if (v_isSharedCheck_1025_ == 0)
{
v___x_1020_ = v___x_982_;
v_isShared_1021_ = v_isSharedCheck_1025_;
goto v_resetjp_1019_;
}
else
{
lean_inc(v_a_1018_);
lean_dec(v___x_982_);
v___x_1020_ = lean_box(0);
v_isShared_1021_ = v_isSharedCheck_1025_;
goto v_resetjp_1019_;
}
v_resetjp_1019_:
{
lean_object* v___x_1023_; 
if (v_isShared_1021_ == 0)
{
v___x_1023_ = v___x_1020_;
goto v_reusejp_1022_;
}
else
{
lean_object* v_reuseFailAlloc_1024_; 
v_reuseFailAlloc_1024_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1024_, 0, v_a_1018_);
v___x_1023_ = v_reuseFailAlloc_1024_;
goto v_reusejp_1022_;
}
v_reusejp_1022_:
{
return v___x_1023_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnFromRec___lam__1___boxed(lean_object* v_numParams_1028_, lean_object* v_a_1029_, lean_object* v___f_1030_, lean_object* v_levelParams_1031_, lean_object* v_name_1032_, lean_object* v_declName_1033_, lean_object* v_xs_1034_, lean_object* v_body_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_){
_start:
{
lean_object* v_res_1041_; 
v_res_1041_ = l_Lean_mkCasesOnFromRec___lam__1(v_numParams_1028_, v_a_1029_, v___f_1030_, v_levelParams_1031_, v_name_1032_, v_declName_1033_, v_xs_1034_, v_body_1035_, v___y_1036_, v___y_1037_, v___y_1038_, v___y_1039_);
lean_dec(v___y_1039_);
lean_dec_ref(v___y_1038_);
lean_dec(v___y_1037_);
lean_dec_ref(v___y_1036_);
return v_res_1041_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0_spec__1(lean_object* v_msgData_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_){
_start:
{
lean_object* v___x_1048_; lean_object* v_env_1049_; uint8_t v___x_1050_; lean_object* v_env_1051_; lean_object* v___x_1052_; lean_object* v_toCold_1053_; lean_object* v_mctx_1054_; lean_object* v_lctx_1055_; lean_object* v_options_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; 
v___x_1048_ = lean_st_ref_get(v___y_1046_);
v_env_1049_ = lean_ctor_get(v___x_1048_, 0);
lean_inc_ref(v_env_1049_);
lean_dec(v___x_1048_);
v___x_1050_ = 0;
v_env_1051_ = l_Lean_Environment_setRecordingDeps(v_env_1049_, v___x_1050_);
v___x_1052_ = lean_st_ref_get(v___y_1044_);
v_toCold_1053_ = lean_ctor_get(v___y_1045_, 0);
v_mctx_1054_ = lean_ctor_get(v___x_1052_, 0);
lean_inc_ref(v_mctx_1054_);
lean_dec(v___x_1052_);
v_lctx_1055_ = lean_ctor_get(v___y_1043_, 2);
v_options_1056_ = lean_ctor_get(v_toCold_1053_, 2);
lean_inc_ref(v_options_1056_);
lean_inc_ref(v_lctx_1055_);
v___x_1057_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1057_, 0, v_env_1051_);
lean_ctor_set(v___x_1057_, 1, v_mctx_1054_);
lean_ctor_set(v___x_1057_, 2, v_lctx_1055_);
lean_ctor_set(v___x_1057_, 3, v_options_1056_);
v___x_1058_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1058_, 0, v___x_1057_);
lean_ctor_set(v___x_1058_, 1, v_msgData_1042_);
v___x_1059_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1059_, 0, v___x_1058_);
return v___x_1059_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0_spec__1___boxed(lean_object* v_msgData_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_){
_start:
{
lean_object* v_res_1066_; 
v_res_1066_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0_spec__1(v_msgData_1060_, v___y_1061_, v___y_1062_, v___y_1063_, v___y_1064_);
lean_dec(v___y_1064_);
lean_dec_ref(v___y_1063_);
lean_dec(v___y_1062_);
lean_dec_ref(v___y_1061_);
return v_res_1066_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0___redArg(lean_object* v_msg_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_){
_start:
{
lean_object* v_ref_1073_; lean_object* v___x_1074_; lean_object* v_a_1075_; lean_object* v___x_1077_; uint8_t v_isShared_1078_; uint8_t v_isSharedCheck_1083_; 
v_ref_1073_ = lean_ctor_get(v___y_1070_, 2);
v___x_1074_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0_spec__1(v_msg_1067_, v___y_1068_, v___y_1069_, v___y_1070_, v___y_1071_);
v_a_1075_ = lean_ctor_get(v___x_1074_, 0);
v_isSharedCheck_1083_ = !lean_is_exclusive(v___x_1074_);
if (v_isSharedCheck_1083_ == 0)
{
v___x_1077_ = v___x_1074_;
v_isShared_1078_ = v_isSharedCheck_1083_;
goto v_resetjp_1076_;
}
else
{
lean_inc(v_a_1075_);
lean_dec(v___x_1074_);
v___x_1077_ = lean_box(0);
v_isShared_1078_ = v_isSharedCheck_1083_;
goto v_resetjp_1076_;
}
v_resetjp_1076_:
{
lean_object* v___x_1079_; lean_object* v___x_1081_; 
lean_inc(v_ref_1073_);
v___x_1079_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1079_, 0, v_ref_1073_);
lean_ctor_set(v___x_1079_, 1, v_a_1075_);
if (v_isShared_1078_ == 0)
{
lean_ctor_set_tag(v___x_1077_, 1);
lean_ctor_set(v___x_1077_, 0, v___x_1079_);
v___x_1081_ = v___x_1077_;
goto v_reusejp_1080_;
}
else
{
lean_object* v_reuseFailAlloc_1082_; 
v_reuseFailAlloc_1082_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1082_, 0, v___x_1079_);
v___x_1081_ = v_reuseFailAlloc_1082_;
goto v_reusejp_1080_;
}
v_reusejp_1080_:
{
return v___x_1081_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0___redArg___boxed(lean_object* v_msg_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_){
_start:
{
lean_object* v_res_1090_; 
v_res_1090_ = l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0___redArg(v_msg_1084_, v___y_1085_, v___y_1086_, v___y_1087_, v___y_1088_);
lean_dec(v___y_1088_);
lean_dec_ref(v___y_1087_);
lean_dec(v___y_1086_);
lean_dec_ref(v___y_1085_);
return v_res_1090_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__1(lean_object* v_msg_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_){
_start:
{
lean_object* v___x_1097_; lean_object* v_toApplicative_1098_; lean_object* v_toFunctor_1099_; lean_object* v_toSeq_1100_; lean_object* v_toSeqLeft_1101_; lean_object* v_toSeqRight_1102_; lean_object* v___f_1103_; lean_object* v___f_1104_; lean_object* v___f_1105_; lean_object* v___f_1106_; lean_object* v___x_1107_; lean_object* v___f_1108_; lean_object* v___f_1109_; lean_object* v___f_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v_toApplicative_1114_; lean_object* v___x_1116_; uint8_t v_isShared_1117_; uint8_t v_isSharedCheck_1145_; 
v___x_1097_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__1, &l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__1_once, _init_l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__1);
v_toApplicative_1098_ = lean_ctor_get(v___x_1097_, 0);
v_toFunctor_1099_ = lean_ctor_get(v_toApplicative_1098_, 0);
v_toSeq_1100_ = lean_ctor_get(v_toApplicative_1098_, 2);
v_toSeqLeft_1101_ = lean_ctor_get(v_toApplicative_1098_, 3);
v_toSeqRight_1102_ = lean_ctor_get(v_toApplicative_1098_, 4);
v___f_1103_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__2));
v___f_1104_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__3));
lean_inc_ref_n(v_toFunctor_1099_, 2);
v___f_1105_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1105_, 0, v_toFunctor_1099_);
v___f_1106_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1106_, 0, v_toFunctor_1099_);
v___x_1107_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1107_, 0, v___f_1105_);
lean_ctor_set(v___x_1107_, 1, v___f_1106_);
lean_inc(v_toSeqRight_1102_);
v___f_1108_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1108_, 0, v_toSeqRight_1102_);
lean_inc(v_toSeqLeft_1101_);
v___f_1109_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1109_, 0, v_toSeqLeft_1101_);
lean_inc(v_toSeq_1100_);
v___f_1110_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1110_, 0, v_toSeq_1100_);
v___x_1111_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1111_, 0, v___x_1107_);
lean_ctor_set(v___x_1111_, 1, v___f_1103_);
lean_ctor_set(v___x_1111_, 2, v___f_1110_);
lean_ctor_set(v___x_1111_, 3, v___f_1109_);
lean_ctor_set(v___x_1111_, 4, v___f_1108_);
v___x_1112_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1112_, 0, v___x_1111_);
lean_ctor_set(v___x_1112_, 1, v___f_1104_);
v___x_1113_ = l_StateRefT_x27_instMonad___redArg(v___x_1112_);
v_toApplicative_1114_ = lean_ctor_get(v___x_1113_, 0);
v_isSharedCheck_1145_ = !lean_is_exclusive(v___x_1113_);
if (v_isSharedCheck_1145_ == 0)
{
lean_object* v_unused_1146_; 
v_unused_1146_ = lean_ctor_get(v___x_1113_, 1);
lean_dec(v_unused_1146_);
v___x_1116_ = v___x_1113_;
v_isShared_1117_ = v_isSharedCheck_1145_;
goto v_resetjp_1115_;
}
else
{
lean_inc(v_toApplicative_1114_);
lean_dec(v___x_1113_);
v___x_1116_ = lean_box(0);
v_isShared_1117_ = v_isSharedCheck_1145_;
goto v_resetjp_1115_;
}
v_resetjp_1115_:
{
lean_object* v_toFunctor_1118_; lean_object* v_toSeq_1119_; lean_object* v_toSeqLeft_1120_; lean_object* v_toSeqRight_1121_; lean_object* v___x_1123_; uint8_t v_isShared_1124_; uint8_t v_isSharedCheck_1143_; 
v_toFunctor_1118_ = lean_ctor_get(v_toApplicative_1114_, 0);
v_toSeq_1119_ = lean_ctor_get(v_toApplicative_1114_, 2);
v_toSeqLeft_1120_ = lean_ctor_get(v_toApplicative_1114_, 3);
v_toSeqRight_1121_ = lean_ctor_get(v_toApplicative_1114_, 4);
v_isSharedCheck_1143_ = !lean_is_exclusive(v_toApplicative_1114_);
if (v_isSharedCheck_1143_ == 0)
{
lean_object* v_unused_1144_; 
v_unused_1144_ = lean_ctor_get(v_toApplicative_1114_, 1);
lean_dec(v_unused_1144_);
v___x_1123_ = v_toApplicative_1114_;
v_isShared_1124_ = v_isSharedCheck_1143_;
goto v_resetjp_1122_;
}
else
{
lean_inc(v_toSeqRight_1121_);
lean_inc(v_toSeqLeft_1120_);
lean_inc(v_toSeq_1119_);
lean_inc(v_toFunctor_1118_);
lean_dec(v_toApplicative_1114_);
v___x_1123_ = lean_box(0);
v_isShared_1124_ = v_isSharedCheck_1143_;
goto v_resetjp_1122_;
}
v_resetjp_1122_:
{
lean_object* v___f_1125_; lean_object* v___f_1126_; lean_object* v___f_1127_; lean_object* v___f_1128_; lean_object* v___x_1129_; lean_object* v___f_1130_; lean_object* v___f_1131_; lean_object* v___f_1132_; lean_object* v___x_1134_; 
v___f_1125_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__4));
v___f_1126_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__5));
lean_inc_ref(v_toFunctor_1118_);
v___f_1127_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1127_, 0, v_toFunctor_1118_);
v___f_1128_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1128_, 0, v_toFunctor_1118_);
v___x_1129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1129_, 0, v___f_1127_);
lean_ctor_set(v___x_1129_, 1, v___f_1128_);
v___f_1130_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1130_, 0, v_toSeqRight_1121_);
v___f_1131_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1131_, 0, v_toSeqLeft_1120_);
v___f_1132_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1132_, 0, v_toSeq_1119_);
if (v_isShared_1124_ == 0)
{
lean_ctor_set(v___x_1123_, 4, v___f_1130_);
lean_ctor_set(v___x_1123_, 3, v___f_1131_);
lean_ctor_set(v___x_1123_, 2, v___f_1132_);
lean_ctor_set(v___x_1123_, 1, v___f_1125_);
lean_ctor_set(v___x_1123_, 0, v___x_1129_);
v___x_1134_ = v___x_1123_;
goto v_reusejp_1133_;
}
else
{
lean_object* v_reuseFailAlloc_1142_; 
v_reuseFailAlloc_1142_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1142_, 0, v___x_1129_);
lean_ctor_set(v_reuseFailAlloc_1142_, 1, v___f_1125_);
lean_ctor_set(v_reuseFailAlloc_1142_, 2, v___f_1132_);
lean_ctor_set(v_reuseFailAlloc_1142_, 3, v___f_1131_);
lean_ctor_set(v_reuseFailAlloc_1142_, 4, v___f_1130_);
v___x_1134_ = v_reuseFailAlloc_1142_;
goto v_reusejp_1133_;
}
v_reusejp_1133_:
{
lean_object* v___x_1136_; 
if (v_isShared_1117_ == 0)
{
lean_ctor_set(v___x_1116_, 1, v___f_1126_);
lean_ctor_set(v___x_1116_, 0, v___x_1134_);
v___x_1136_ = v___x_1116_;
goto v_reusejp_1135_;
}
else
{
lean_object* v_reuseFailAlloc_1141_; 
v_reuseFailAlloc_1141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1141_, 0, v___x_1134_);
lean_ctor_set(v_reuseFailAlloc_1141_, 1, v___f_1126_);
v___x_1136_ = v_reuseFailAlloc_1141_;
goto v_reusejp_1135_;
}
v_reusejp_1135_:
{
lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_3010__overap_1139_; lean_object* v___x_1140_; 
v___x_1137_ = lean_box(0);
v___x_1138_ = l_instInhabitedOfMonad___redArg(v___x_1136_, v___x_1137_);
v___x_3010__overap_1139_ = lean_panic_fn_borrowed(v___x_1138_, v_msg_1091_);
lean_dec(v___x_1138_);
lean_inc(v___y_1095_);
lean_inc_ref(v___y_1094_);
lean_inc(v___y_1093_);
lean_inc_ref(v___y_1092_);
v___x_1140_ = lean_apply_5(v___x_3010__overap_1139_, v___y_1092_, v___y_1093_, v___y_1094_, v___y_1095_, lean_box(0));
return v___x_1140_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__1___boxed(lean_object* v_msg_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_){
_start:
{
lean_object* v_res_1153_; 
v_res_1153_ = l_panic___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__1(v_msg_1147_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_);
lean_dec(v___y_1151_);
lean_dec_ref(v___y_1150_);
lean_dec(v___y_1149_);
lean_dec_ref(v___y_1148_);
return v_res_1153_;
}
}
static lean_object* _init_l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1155_; lean_object* v___x_1156_; 
v___x_1155_ = ((lean_object*)(l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__0));
v___x_1156_ = l_Lean_stringToMessageData(v___x_1155_);
return v___x_1156_;
}
}
static lean_object* _init_l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__3(void){
_start:
{
lean_object* v___x_1158_; lean_object* v___x_1159_; 
v___x_1158_ = ((lean_object*)(l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__2));
v___x_1159_ = l_Lean_stringToMessageData(v___x_1158_);
return v___x_1159_;
}
}
static lean_object* _init_l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__7(void){
_start:
{
lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; 
v___x_1163_ = ((lean_object*)(l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__6));
v___x_1164_ = lean_unsigned_to_nat(11u);
v___x_1165_ = lean_unsigned_to_nat(129u);
v___x_1166_ = ((lean_object*)(l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__5));
v___x_1167_ = ((lean_object*)(l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__4));
v___x_1168_ = l_mkPanicMessageWithDecl(v___x_1167_, v___x_1166_, v___x_1165_, v___x_1164_, v___x_1163_);
return v___x_1168_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0(lean_object* v_constName_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_){
_start:
{
lean_object* v___x_1183_; lean_object* v_env_1184_; uint8_t v___x_1185_; lean_object* v___x_1186_; 
v___x_1183_ = lean_st_ref_get(v___y_1173_);
v_env_1184_ = lean_ctor_get(v___x_1183_, 0);
lean_inc_ref(v_env_1184_);
lean_dec(v___x_1183_);
v___x_1185_ = 0;
lean_inc(v_constName_1169_);
v___x_1186_ = l_Lean_Environment_findAsync_x3f(v_env_1184_, v_constName_1169_, v___x_1185_);
if (lean_obj_tag(v___x_1186_) == 1)
{
lean_object* v_val_1187_; uint8_t v_kind_1188_; 
v_val_1187_ = lean_ctor_get(v___x_1186_, 0);
lean_inc(v_val_1187_);
lean_dec_ref_known(v___x_1186_, 1);
v_kind_1188_ = lean_ctor_get_uint8(v_val_1187_, sizeof(void*)*3);
if (v_kind_1188_ == 7)
{
lean_object* v___x_1189_; 
v___x_1189_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_1187_);
if (lean_obj_tag(v___x_1189_) == 7)
{
lean_object* v_val_1190_; lean_object* v___x_1192_; uint8_t v_isShared_1193_; uint8_t v_isSharedCheck_1197_; 
lean_dec(v_constName_1169_);
v_val_1190_ = lean_ctor_get(v___x_1189_, 0);
v_isSharedCheck_1197_ = !lean_is_exclusive(v___x_1189_);
if (v_isSharedCheck_1197_ == 0)
{
v___x_1192_ = v___x_1189_;
v_isShared_1193_ = v_isSharedCheck_1197_;
goto v_resetjp_1191_;
}
else
{
lean_inc(v_val_1190_);
lean_dec(v___x_1189_);
v___x_1192_ = lean_box(0);
v_isShared_1193_ = v_isSharedCheck_1197_;
goto v_resetjp_1191_;
}
v_resetjp_1191_:
{
lean_object* v___x_1195_; 
if (v_isShared_1193_ == 0)
{
lean_ctor_set_tag(v___x_1192_, 0);
v___x_1195_ = v___x_1192_;
goto v_reusejp_1194_;
}
else
{
lean_object* v_reuseFailAlloc_1196_; 
v_reuseFailAlloc_1196_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1196_, 0, v_val_1190_);
v___x_1195_ = v_reuseFailAlloc_1196_;
goto v_reusejp_1194_;
}
v_reusejp_1194_:
{
return v___x_1195_;
}
}
}
else
{
lean_object* v___x_1198_; lean_object* v___x_1199_; 
lean_dec_ref(v___x_1189_);
v___x_1198_ = lean_obj_once(&l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__7, &l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__7_once, _init_l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__7);
v___x_1199_ = l_panic___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__1(v___x_1198_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_);
if (lean_obj_tag(v___x_1199_) == 0)
{
lean_object* v_a_1200_; lean_object* v___x_1202_; uint8_t v_isShared_1203_; uint8_t v_isSharedCheck_1208_; 
v_a_1200_ = lean_ctor_get(v___x_1199_, 0);
v_isSharedCheck_1208_ = !lean_is_exclusive(v___x_1199_);
if (v_isSharedCheck_1208_ == 0)
{
v___x_1202_ = v___x_1199_;
v_isShared_1203_ = v_isSharedCheck_1208_;
goto v_resetjp_1201_;
}
else
{
lean_inc(v_a_1200_);
lean_dec(v___x_1199_);
v___x_1202_ = lean_box(0);
v_isShared_1203_ = v_isSharedCheck_1208_;
goto v_resetjp_1201_;
}
v_resetjp_1201_:
{
if (lean_obj_tag(v_a_1200_) == 0)
{
lean_del_object(v___x_1202_);
goto v___jp_1175_;
}
else
{
lean_object* v_val_1204_; lean_object* v___x_1206_; 
lean_dec(v_constName_1169_);
v_val_1204_ = lean_ctor_get(v_a_1200_, 0);
lean_inc(v_val_1204_);
lean_dec_ref_known(v_a_1200_, 1);
if (v_isShared_1203_ == 0)
{
lean_ctor_set(v___x_1202_, 0, v_val_1204_);
v___x_1206_ = v___x_1202_;
goto v_reusejp_1205_;
}
else
{
lean_object* v_reuseFailAlloc_1207_; 
v_reuseFailAlloc_1207_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1207_, 0, v_val_1204_);
v___x_1206_ = v_reuseFailAlloc_1207_;
goto v_reusejp_1205_;
}
v_reusejp_1205_:
{
return v___x_1206_;
}
}
}
}
else
{
lean_object* v_a_1209_; lean_object* v___x_1211_; uint8_t v_isShared_1212_; uint8_t v_isSharedCheck_1216_; 
lean_dec(v_constName_1169_);
v_a_1209_ = lean_ctor_get(v___x_1199_, 0);
v_isSharedCheck_1216_ = !lean_is_exclusive(v___x_1199_);
if (v_isSharedCheck_1216_ == 0)
{
v___x_1211_ = v___x_1199_;
v_isShared_1212_ = v_isSharedCheck_1216_;
goto v_resetjp_1210_;
}
else
{
lean_inc(v_a_1209_);
lean_dec(v___x_1199_);
v___x_1211_ = lean_box(0);
v_isShared_1212_ = v_isSharedCheck_1216_;
goto v_resetjp_1210_;
}
v_resetjp_1210_:
{
lean_object* v___x_1214_; 
if (v_isShared_1212_ == 0)
{
v___x_1214_ = v___x_1211_;
goto v_reusejp_1213_;
}
else
{
lean_object* v_reuseFailAlloc_1215_; 
v_reuseFailAlloc_1215_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1215_, 0, v_a_1209_);
v___x_1214_ = v_reuseFailAlloc_1215_;
goto v_reusejp_1213_;
}
v_reusejp_1213_:
{
return v___x_1214_;
}
}
}
}
}
else
{
lean_dec(v_val_1187_);
goto v___jp_1175_;
}
}
else
{
lean_dec(v___x_1186_);
goto v___jp_1175_;
}
v___jp_1175_:
{
lean_object* v___x_1176_; uint8_t v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; 
v___x_1176_ = lean_obj_once(&l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__1, &l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__1_once, _init_l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__1);
v___x_1177_ = 0;
v___x_1178_ = l_Lean_MessageData_ofConstName(v_constName_1169_, v___x_1177_);
v___x_1179_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1179_, 0, v___x_1176_);
lean_ctor_set(v___x_1179_, 1, v___x_1178_);
v___x_1180_ = lean_obj_once(&l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__3, &l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__3_once, _init_l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__3);
v___x_1181_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1181_, 0, v___x_1179_);
lean_ctor_set(v___x_1181_, 1, v___x_1180_);
v___x_1182_ = l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0___redArg(v___x_1181_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_);
return v___x_1182_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___boxed(lean_object* v_constName_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_){
_start:
{
lean_object* v_res_1223_; 
v_res_1223_ = l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0(v_constName_1217_, v___y_1218_, v___y_1219_, v___y_1220_, v___y_1221_);
lean_dec(v___y_1221_);
lean_dec_ref(v___y_1220_);
lean_dec(v___y_1219_);
lean_dec_ref(v___y_1218_);
return v_res_1223_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnFromRec(lean_object* v_declName_1225_, lean_object* v_a_1226_, lean_object* v_a_1227_, lean_object* v_a_1228_, lean_object* v_a_1229_){
_start:
{
lean_object* v___f_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; 
v___f_1231_ = ((lean_object*)(l_Lean_mkCasesOnFromRec___closed__0));
lean_inc(v_declName_1225_);
v___x_1232_ = l_Lean_mkRecName(v_declName_1225_);
v___x_1233_ = l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0(v___x_1232_, v_a_1226_, v_a_1227_, v_a_1228_, v_a_1229_);
if (lean_obj_tag(v___x_1233_) == 0)
{
lean_object* v_a_1234_; lean_object* v_toConstantVal_1235_; lean_object* v_numParams_1236_; lean_object* v_name_1237_; lean_object* v_levelParams_1238_; lean_object* v_type_1239_; lean_object* v___f_1240_; uint8_t v___x_1241_; lean_object* v___x_1242_; 
v_a_1234_ = lean_ctor_get(v___x_1233_, 0);
lean_inc(v_a_1234_);
lean_dec_ref_known(v___x_1233_, 1);
v_toConstantVal_1235_ = lean_ctor_get(v_a_1234_, 0);
v_numParams_1236_ = lean_ctor_get(v_a_1234_, 2);
lean_inc(v_numParams_1236_);
v_name_1237_ = lean_ctor_get(v_toConstantVal_1235_, 0);
lean_inc(v_name_1237_);
v_levelParams_1238_ = lean_ctor_get(v_toConstantVal_1235_, 1);
lean_inc(v_levelParams_1238_);
v_type_1239_ = lean_ctor_get(v_toConstantVal_1235_, 2);
lean_inc_ref(v_type_1239_);
v___f_1240_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnFromRec___lam__1___boxed), 13, 6);
lean_closure_set(v___f_1240_, 0, v_numParams_1236_);
lean_closure_set(v___f_1240_, 1, v_a_1234_);
lean_closure_set(v___f_1240_, 2, v___f_1231_);
lean_closure_set(v___f_1240_, 3, v_levelParams_1238_);
lean_closure_set(v___f_1240_, 4, v_name_1237_);
lean_closure_set(v___f_1240_, 5, v_declName_1225_);
v___x_1241_ = 0;
v___x_1242_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg(v_type_1239_, v___f_1240_, v___x_1241_, v_a_1226_, v_a_1227_, v_a_1228_, v_a_1229_);
return v___x_1242_;
}
else
{
lean_object* v_a_1243_; lean_object* v___x_1245_; uint8_t v_isShared_1246_; uint8_t v_isSharedCheck_1250_; 
lean_dec(v_declName_1225_);
v_a_1243_ = lean_ctor_get(v___x_1233_, 0);
v_isSharedCheck_1250_ = !lean_is_exclusive(v___x_1233_);
if (v_isSharedCheck_1250_ == 0)
{
v___x_1245_ = v___x_1233_;
v_isShared_1246_ = v_isSharedCheck_1250_;
goto v_resetjp_1244_;
}
else
{
lean_inc(v_a_1243_);
lean_dec(v___x_1233_);
v___x_1245_ = lean_box(0);
v_isShared_1246_ = v_isSharedCheck_1250_;
goto v_resetjp_1244_;
}
v_resetjp_1244_:
{
lean_object* v___x_1248_; 
if (v_isShared_1246_ == 0)
{
v___x_1248_ = v___x_1245_;
goto v_reusejp_1247_;
}
else
{
lean_object* v_reuseFailAlloc_1249_; 
v_reuseFailAlloc_1249_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1249_, 0, v_a_1243_);
v___x_1248_ = v_reuseFailAlloc_1249_;
goto v_reusejp_1247_;
}
v_reusejp_1247_:
{
return v___x_1248_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnFromRec___boxed(lean_object* v_declName_1251_, lean_object* v_a_1252_, lean_object* v_a_1253_, lean_object* v_a_1254_, lean_object* v_a_1255_, lean_object* v_a_1256_){
_start:
{
lean_object* v_res_1257_; 
v_res_1257_ = l_Lean_mkCasesOnFromRec(v_declName_1251_, v_a_1252_, v_a_1253_, v_a_1254_, v_a_1255_);
lean_dec(v_a_1255_);
lean_dec_ref(v_a_1254_);
lean_dec(v_a_1253_);
lean_dec_ref(v_a_1252_);
return v_res_1257_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_mkCasesOnFromRec_spec__1(lean_object* v_inst_1258_, lean_object* v_R_1259_, lean_object* v_a_1260_, lean_object* v_b_1261_){
_start:
{
lean_object* v___x_1262_; 
v___x_1262_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_mkCasesOnFromRec_spec__1___redArg(v_a_1260_, v_b_1261_);
return v___x_1262_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0(lean_object* v_00_u03b1_1263_, lean_object* v_msg_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_){
_start:
{
lean_object* v___x_1270_; 
v___x_1270_ = l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0___redArg(v_msg_1264_, v___y_1265_, v___y_1266_, v___y_1267_, v___y_1268_);
return v___x_1270_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1271_, lean_object* v_msg_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_){
_start:
{
lean_object* v_res_1278_; 
v_res_1278_ = l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0(v_00_u03b1_1271_, v_msg_1272_, v___y_1273_, v___y_1274_, v___y_1275_, v___y_1276_);
lean_dec(v___y_1276_);
lean_dec_ref(v___y_1275_);
lean_dec(v___y_1274_);
lean_dec_ref(v___y_1273_);
return v_res_1278_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(lean_object* v_ref_1279_, lean_object* v_msg_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_){
_start:
{
lean_object* v_toCold_1286_; lean_object* v_currRecDepth_1287_; lean_object* v_ref_1288_; uint16_t v_optionFlags_1289_; uint8_t v_suppressElabErrors_1290_; uint8_t v_checkDeprecated_1291_; uint8_t v_isRecordingDeps_1292_; lean_object* v_ref_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; 
v_toCold_1286_ = lean_ctor_get(v___y_1283_, 0);
v_currRecDepth_1287_ = lean_ctor_get(v___y_1283_, 1);
v_ref_1288_ = lean_ctor_get(v___y_1283_, 2);
v_optionFlags_1289_ = lean_ctor_get_uint16(v___y_1283_, sizeof(void*)*3);
v_suppressElabErrors_1290_ = lean_ctor_get_uint8(v___y_1283_, sizeof(void*)*3 + 2);
v_checkDeprecated_1291_ = lean_ctor_get_uint8(v___y_1283_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1292_ = lean_ctor_get_uint8(v___y_1283_, sizeof(void*)*3 + 4);
v_ref_1293_ = l_Lean_replaceRef(v_ref_1279_, v_ref_1288_);
lean_inc(v_currRecDepth_1287_);
lean_inc_ref(v_toCold_1286_);
v___x_1294_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1294_, 0, v_toCold_1286_);
lean_ctor_set(v___x_1294_, 1, v_currRecDepth_1287_);
lean_ctor_set(v___x_1294_, 2, v_ref_1293_);
lean_ctor_set_uint16(v___x_1294_, sizeof(void*)*3, v_optionFlags_1289_);
lean_ctor_set_uint8(v___x_1294_, sizeof(void*)*3 + 2, v_suppressElabErrors_1290_);
lean_ctor_set_uint8(v___x_1294_, sizeof(void*)*3 + 3, v_checkDeprecated_1291_);
lean_ctor_set_uint8(v___x_1294_, sizeof(void*)*3 + 4, v_isRecordingDeps_1292_);
v___x_1295_ = l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0___redArg(v_msg_1280_, v___y_1281_, v___y_1282_, v___x_1294_, v___y_1284_);
lean_dec_ref_known(v___x_1294_, 3);
return v___x_1295_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__5___redArg___boxed(lean_object* v_ref_1296_, lean_object* v_msg_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_){
_start:
{
lean_object* v_res_1303_; 
v_res_1303_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(v_ref_1296_, v_msg_1297_, v___y_1298_, v___y_1299_, v___y_1300_, v___y_1301_);
lean_dec(v___y_1301_);
lean_dec_ref(v___y_1300_);
lean_dec(v___y_1299_);
lean_dec_ref(v___y_1298_);
lean_dec(v_ref_1296_);
return v_res_1303_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_1304_; 
v___x_1304_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1304_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_1305_; lean_object* v___x_1306_; 
v___x_1305_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0);
v___x_1306_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1306_, 0, v___x_1305_);
return v___x_1306_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__2(void){
_start:
{
lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; 
v___x_1307_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1);
v___x_1308_ = lean_unsigned_to_nat(0u);
v___x_1309_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1309_, 0, v___x_1308_);
lean_ctor_set(v___x_1309_, 1, v___x_1308_);
lean_ctor_set(v___x_1309_, 2, v___x_1308_);
lean_ctor_set(v___x_1309_, 3, v___x_1308_);
lean_ctor_set(v___x_1309_, 4, v___x_1307_);
lean_ctor_set(v___x_1309_, 5, v___x_1307_);
lean_ctor_set(v___x_1309_, 6, v___x_1307_);
lean_ctor_set(v___x_1309_, 7, v___x_1307_);
lean_ctor_set(v___x_1309_, 8, v___x_1307_);
lean_ctor_set(v___x_1309_, 9, v___x_1307_);
lean_ctor_set(v___x_1309_, 10, v___x_1307_);
return v___x_1309_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__3(void){
_start:
{
lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; 
v___x_1310_ = lean_unsigned_to_nat(32u);
v___x_1311_ = lean_mk_empty_array_with_capacity(v___x_1310_);
v___x_1312_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1312_, 0, v___x_1311_);
return v___x_1312_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__4(void){
_start:
{
size_t v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; 
v___x_1313_ = ((size_t)5ULL);
v___x_1314_ = lean_unsigned_to_nat(0u);
v___x_1315_ = lean_unsigned_to_nat(32u);
v___x_1316_ = lean_mk_empty_array_with_capacity(v___x_1315_);
v___x_1317_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__3);
v___x_1318_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1318_, 0, v___x_1317_);
lean_ctor_set(v___x_1318_, 1, v___x_1316_);
lean_ctor_set(v___x_1318_, 2, v___x_1314_);
lean_ctor_set(v___x_1318_, 3, v___x_1314_);
lean_ctor_set_usize(v___x_1318_, 4, v___x_1313_);
return v___x_1318_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__5(void){
_start:
{
lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; 
v___x_1319_ = lean_box(1);
v___x_1320_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__4);
v___x_1321_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__1);
v___x_1322_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1322_, 0, v___x_1321_);
lean_ctor_set(v___x_1322_, 1, v___x_1320_);
lean_ctor_set(v___x_1322_, 2, v___x_1319_);
return v___x_1322_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7(void){
_start:
{
lean_object* v___x_1324_; lean_object* v___x_1325_; 
v___x_1324_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__6));
v___x_1325_ = l_Lean_stringToMessageData(v___x_1324_);
return v___x_1325_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__9(void){
_start:
{
lean_object* v___x_1327_; lean_object* v___x_1328_; 
v___x_1327_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__8));
v___x_1328_ = l_Lean_stringToMessageData(v___x_1327_);
return v___x_1328_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__11(void){
_start:
{
lean_object* v___x_1330_; lean_object* v___x_1331_; 
v___x_1330_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__10));
v___x_1331_ = l_Lean_stringToMessageData(v___x_1330_);
return v___x_1331_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__13(void){
_start:
{
lean_object* v___x_1333_; lean_object* v___x_1334_; 
v___x_1333_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__12));
v___x_1334_ = l_Lean_stringToMessageData(v___x_1333_);
return v___x_1334_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__15(void){
_start:
{
lean_object* v___x_1336_; lean_object* v___x_1337_; 
v___x_1336_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__14));
v___x_1337_ = l_Lean_stringToMessageData(v___x_1336_);
return v___x_1337_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__17(void){
_start:
{
lean_object* v___x_1339_; lean_object* v___x_1340_; 
v___x_1339_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__16));
v___x_1340_ = l_Lean_stringToMessageData(v___x_1339_);
return v___x_1340_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__19(void){
_start:
{
lean_object* v___x_1342_; lean_object* v___x_1343_; 
v___x_1342_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__18));
v___x_1343_ = l_Lean_stringToMessageData(v___x_1342_);
return v___x_1343_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__21(void){
_start:
{
lean_object* v___x_1345_; lean_object* v___x_1346_; 
v___x_1345_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__20));
v___x_1346_ = l_Lean_stringToMessageData(v___x_1345_);
return v___x_1346_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__23(void){
_start:
{
lean_object* v___x_1348_; lean_object* v___x_1349_; 
v___x_1348_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__22));
v___x_1349_ = l_Lean_stringToMessageData(v___x_1348_);
return v___x_1349_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__25(void){
_start:
{
lean_object* v___x_1351_; lean_object* v___x_1352_; 
v___x_1351_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__24));
v___x_1352_ = l_Lean_stringToMessageData(v___x_1351_);
return v___x_1352_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__27(void){
_start:
{
lean_object* v___x_1354_; lean_object* v___x_1355_; 
v___x_1354_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__26));
v___x_1355_ = l_Lean_stringToMessageData(v___x_1354_);
return v___x_1355_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg(lean_object* v_msg_1356_, lean_object* v_declHint_1357_, lean_object* v___y_1358_){
_start:
{
lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v_env_1362_; uint8_t v___x_1363_; 
v___x_1360_ = lean_box(0);
v___x_1361_ = lean_st_ref_get(v___y_1358_);
v_env_1362_ = lean_ctor_get(v___x_1361_, 0);
lean_inc_ref(v_env_1362_);
lean_dec(v___x_1361_);
v___x_1363_ = l_Lean_Name_isAnonymous(v_declHint_1357_);
if (v___x_1363_ == 0)
{
uint8_t v_isExporting_1364_; 
v_isExporting_1364_ = lean_ctor_get_uint8(v_env_1362_, sizeof(void*)*13);
if (v_isExporting_1364_ == 0)
{
lean_object* v___x_1365_; 
lean_dec_ref(v_env_1362_);
lean_dec(v_declHint_1357_);
v___x_1365_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1365_, 0, v_msg_1356_);
return v___x_1365_;
}
else
{
lean_object* v___x_1366_; uint8_t v___x_1367_; 
lean_inc_ref(v_env_1362_);
v___x_1366_ = l_Lean_Environment_setExporting(v_env_1362_, v___x_1363_);
lean_inc(v_declHint_1357_);
lean_inc_ref(v___x_1366_);
v___x_1367_ = l_Lean_Environment_contains(v___x_1366_, v_declHint_1357_, v_isExporting_1364_);
if (v___x_1367_ == 0)
{
lean_object* v___x_1368_; 
lean_dec_ref(v___x_1366_);
lean_dec_ref(v_env_1362_);
lean_dec(v_declHint_1357_);
v___x_1368_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1368_, 0, v_msg_1356_);
return v___x_1368_;
}
else
{
lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; lean_object* v_c_1374_; lean_object* v___x_1375_; 
v___x_1369_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__2);
v___x_1370_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__5);
v___x_1371_ = l_Lean_Options_empty;
lean_inc_ref(v___x_1366_);
v___x_1372_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1372_, 0, v___x_1366_);
lean_ctor_set(v___x_1372_, 1, v___x_1369_);
lean_ctor_set(v___x_1372_, 2, v___x_1370_);
lean_ctor_set(v___x_1372_, 3, v___x_1371_);
lean_inc(v_declHint_1357_);
v___x_1373_ = l_Lean_MessageData_ofConstName(v_declHint_1357_, v___x_1363_);
v_c_1374_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_c_1374_, 0, v___x_1372_);
lean_ctor_set(v_c_1374_, 1, v___x_1373_);
v___x_1375_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_1366_, v_declHint_1357_);
lean_dec_ref(v___x_1366_);
if (lean_obj_tag(v___x_1375_) == 0)
{
lean_object* v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; 
lean_dec_ref(v_env_1362_);
lean_dec(v_declHint_1357_);
v___x_1376_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7);
v___x_1377_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1377_, 0, v___x_1376_);
lean_ctor_set(v___x_1377_, 1, v_c_1374_);
v___x_1378_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__9);
v___x_1379_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1379_, 0, v___x_1377_);
lean_ctor_set(v___x_1379_, 1, v___x_1378_);
v___x_1380_ = l_Lean_MessageData_note(v___x_1379_);
v___x_1381_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1381_, 0, v_msg_1356_);
lean_ctor_set(v___x_1381_, 1, v___x_1380_);
v___x_1382_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1382_, 0, v___x_1381_);
return v___x_1382_;
}
else
{
lean_object* v_val_1383_; lean_object* v___x_1385_; uint8_t v_isShared_1386_; uint8_t v_isSharedCheck_1436_; 
v_val_1383_ = lean_ctor_get(v___x_1375_, 0);
v_isSharedCheck_1436_ = !lean_is_exclusive(v___x_1375_);
if (v_isSharedCheck_1436_ == 0)
{
v___x_1385_ = v___x_1375_;
v_isShared_1386_ = v_isSharedCheck_1436_;
goto v_resetjp_1384_;
}
else
{
lean_inc(v_val_1383_);
lean_dec(v___x_1375_);
v___x_1385_ = lean_box(0);
v_isShared_1386_ = v_isSharedCheck_1436_;
goto v_resetjp_1384_;
}
v_resetjp_1384_:
{
lean_object* v___x_1387_; lean_object* v_modules_1388_; lean_object* v_moduleNames_1389_; lean_object* v_mod_1390_; uint8_t v___x_1405_; 
v___x_1387_ = l_Lean_Environment_header(v_env_1362_);
lean_dec_ref(v_env_1362_);
v_modules_1388_ = lean_ctor_get(v___x_1387_, 3);
lean_inc_ref(v_modules_1388_);
v_moduleNames_1389_ = lean_ctor_get(v___x_1387_, 4);
lean_inc_ref(v_moduleNames_1389_);
lean_dec_ref(v___x_1387_);
v_mod_1390_ = lean_array_get(v___x_1360_, v_moduleNames_1389_, v_val_1383_);
lean_dec_ref(v_moduleNames_1389_);
v___x_1405_ = l_Lean_isPrivateName(v_declHint_1357_);
lean_dec(v_declHint_1357_);
if (v___x_1405_ == 0)
{
lean_object* v___x_1406_; uint8_t v___x_1407_; 
v___x_1406_ = lean_array_get_size(v_modules_1388_);
v___x_1407_ = lean_nat_dec_lt(v_val_1383_, v___x_1406_);
if (v___x_1407_ == 0)
{
lean_dec_ref(v_modules_1388_);
lean_dec(v_val_1383_);
goto v___jp_1391_;
}
else
{
lean_object* v___x_1408_; lean_object* v_toImport_1409_; uint8_t v_isExported_1410_; 
v___x_1408_ = lean_array_fget(v_modules_1388_, v_val_1383_);
lean_dec(v_val_1383_);
lean_dec_ref(v_modules_1388_);
v_toImport_1409_ = lean_ctor_get(v___x_1408_, 0);
lean_inc_ref(v_toImport_1409_);
lean_dec(v___x_1408_);
v_isExported_1410_ = lean_ctor_get_uint8(v_toImport_1409_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1409_);
if (v_isExported_1410_ == 0)
{
goto v___jp_1391_;
}
else
{
lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; 
lean_del_object(v___x_1385_);
v___x_1411_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__17);
v___x_1412_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1412_, 0, v___x_1411_);
lean_ctor_set(v___x_1412_, 1, v_c_1374_);
v___x_1413_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__19);
v___x_1414_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1414_, 0, v___x_1412_);
lean_ctor_set(v___x_1414_, 1, v___x_1413_);
v___x_1415_ = l_Lean_MessageData_ofName(v_mod_1390_);
lean_inc_ref(v___x_1415_);
v___x_1416_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1416_, 0, v___x_1414_);
lean_ctor_set(v___x_1416_, 1, v___x_1415_);
v___x_1417_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__21);
v___x_1418_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1418_, 0, v___x_1416_);
lean_ctor_set(v___x_1418_, 1, v___x_1417_);
v___x_1419_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1419_, 0, v___x_1418_);
lean_ctor_set(v___x_1419_, 1, v___x_1415_);
v___x_1420_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__23);
v___x_1421_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1421_, 0, v___x_1419_);
lean_ctor_set(v___x_1421_, 1, v___x_1420_);
v___x_1422_ = l_Lean_MessageData_note(v___x_1421_);
v___x_1423_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1423_, 0, v_msg_1356_);
lean_ctor_set(v___x_1423_, 1, v___x_1422_);
v___x_1424_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1424_, 0, v___x_1423_);
return v___x_1424_;
}
}
}
else
{
lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; 
lean_dec_ref(v_modules_1388_);
lean_del_object(v___x_1385_);
lean_dec(v_val_1383_);
v___x_1425_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__7);
v___x_1426_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1426_, 0, v___x_1425_);
lean_ctor_set(v___x_1426_, 1, v_c_1374_);
v___x_1427_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__25);
v___x_1428_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1428_, 0, v___x_1426_);
lean_ctor_set(v___x_1428_, 1, v___x_1427_);
v___x_1429_ = l_Lean_MessageData_ofName(v_mod_1390_);
v___x_1430_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1430_, 0, v___x_1428_);
lean_ctor_set(v___x_1430_, 1, v___x_1429_);
v___x_1431_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__27);
v___x_1432_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1432_, 0, v___x_1430_);
lean_ctor_set(v___x_1432_, 1, v___x_1431_);
v___x_1433_ = l_Lean_MessageData_note(v___x_1432_);
v___x_1434_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1434_, 0, v_msg_1356_);
lean_ctor_set(v___x_1434_, 1, v___x_1433_);
v___x_1435_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1435_, 0, v___x_1434_);
return v___x_1435_;
}
v___jp_1391_:
{
lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1403_; 
v___x_1392_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__11);
v___x_1393_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1393_, 0, v___x_1392_);
lean_ctor_set(v___x_1393_, 1, v_c_1374_);
v___x_1394_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__13);
v___x_1395_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1395_, 0, v___x_1393_);
lean_ctor_set(v___x_1395_, 1, v___x_1394_);
v___x_1396_ = l_Lean_MessageData_ofName(v_mod_1390_);
v___x_1397_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1397_, 0, v___x_1395_);
lean_ctor_set(v___x_1397_, 1, v___x_1396_);
v___x_1398_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__15);
v___x_1399_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1399_, 0, v___x_1397_);
lean_ctor_set(v___x_1399_, 1, v___x_1398_);
v___x_1400_ = l_Lean_MessageData_note(v___x_1399_);
v___x_1401_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1401_, 0, v_msg_1356_);
lean_ctor_set(v___x_1401_, 1, v___x_1400_);
if (v_isShared_1386_ == 0)
{
lean_ctor_set_tag(v___x_1385_, 0);
lean_ctor_set(v___x_1385_, 0, v___x_1401_);
v___x_1403_ = v___x_1385_;
goto v_reusejp_1402_;
}
else
{
lean_object* v_reuseFailAlloc_1404_; 
v_reuseFailAlloc_1404_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1404_, 0, v___x_1401_);
v___x_1403_ = v_reuseFailAlloc_1404_;
goto v_reusejp_1402_;
}
v_reusejp_1402_:
{
return v___x_1403_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1437_; 
lean_dec_ref(v_env_1362_);
lean_dec(v_declHint_1357_);
v___x_1437_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1437_, 0, v_msg_1356_);
return v___x_1437_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___boxed(lean_object* v_msg_1438_, lean_object* v_declHint_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_){
_start:
{
lean_object* v_res_1442_; 
v_res_1442_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg(v_msg_1438_, v_declHint_1439_, v___y_1440_);
lean_dec(v___y_1440_);
return v_res_1442_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4(lean_object* v_msg_1443_, lean_object* v_declHint_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_){
_start:
{
lean_object* v___x_1450_; lean_object* v_a_1451_; lean_object* v___x_1453_; uint8_t v_isShared_1454_; uint8_t v_isSharedCheck_1460_; 
v___x_1450_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg(v_msg_1443_, v_declHint_1444_, v___y_1448_);
v_a_1451_ = lean_ctor_get(v___x_1450_, 0);
v_isSharedCheck_1460_ = !lean_is_exclusive(v___x_1450_);
if (v_isSharedCheck_1460_ == 0)
{
v___x_1453_ = v___x_1450_;
v_isShared_1454_ = v_isSharedCheck_1460_;
goto v_resetjp_1452_;
}
else
{
lean_inc(v_a_1451_);
lean_dec(v___x_1450_);
v___x_1453_ = lean_box(0);
v_isShared_1454_ = v_isSharedCheck_1460_;
goto v_resetjp_1452_;
}
v_resetjp_1452_:
{
lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1458_; 
v___x_1455_ = l_Lean_unknownIdentifierMessageTag;
v___x_1456_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1456_, 0, v___x_1455_);
lean_ctor_set(v___x_1456_, 1, v_a_1451_);
if (v_isShared_1454_ == 0)
{
lean_ctor_set(v___x_1453_, 0, v___x_1456_);
v___x_1458_ = v___x_1453_;
goto v_reusejp_1457_;
}
else
{
lean_object* v_reuseFailAlloc_1459_; 
v_reuseFailAlloc_1459_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1459_, 0, v___x_1456_);
v___x_1458_ = v_reuseFailAlloc_1459_;
goto v_reusejp_1457_;
}
v_reusejp_1457_:
{
return v___x_1458_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4___boxed(lean_object* v_msg_1461_, lean_object* v_declHint_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_){
_start:
{
lean_object* v_res_1468_; 
v_res_1468_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4(v_msg_1461_, v_declHint_1462_, v___y_1463_, v___y_1464_, v___y_1465_, v___y_1466_);
lean_dec(v___y_1466_);
lean_dec_ref(v___y_1465_);
lean_dec(v___y_1464_);
lean_dec_ref(v___y_1463_);
return v_res_1468_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_ref_1469_, lean_object* v_msg_1470_, lean_object* v_declHint_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_){
_start:
{
lean_object* v___x_1477_; lean_object* v_a_1478_; lean_object* v___x_1479_; 
v___x_1477_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4(v_msg_1470_, v_declHint_1471_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_);
v_a_1478_ = lean_ctor_get(v___x_1477_, 0);
lean_inc(v_a_1478_);
lean_dec_ref(v___x_1477_);
v___x_1479_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(v_ref_1469_, v_a_1478_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_);
return v___x_1479_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_ref_1480_, lean_object* v_msg_1481_, lean_object* v_declHint_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_){
_start:
{
lean_object* v_res_1488_; 
v_res_1488_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3___redArg(v_ref_1480_, v_msg_1481_, v_declHint_1482_, v___y_1483_, v___y_1484_, v___y_1485_, v___y_1486_);
lean_dec(v___y_1486_);
lean_dec_ref(v___y_1485_);
lean_dec(v___y_1484_);
lean_dec_ref(v___y_1483_);
lean_dec(v_ref_1480_);
return v_res_1488_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_1490_; lean_object* v___x_1491_; 
v___x_1490_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg___closed__0));
v___x_1491_ = l_Lean_stringToMessageData(v___x_1490_);
return v___x_1491_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg(lean_object* v_ref_1492_, lean_object* v_constName_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_){
_start:
{
lean_object* v___x_1499_; uint8_t v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; 
v___x_1499_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg___closed__1);
v___x_1500_ = 0;
lean_inc(v_constName_1493_);
v___x_1501_ = l_Lean_MessageData_ofConstName(v_constName_1493_, v___x_1500_);
v___x_1502_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1502_, 0, v___x_1499_);
lean_ctor_set(v___x_1502_, 1, v___x_1501_);
v___x_1503_ = lean_obj_once(&l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__1, &l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__1_once, _init_l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__1);
v___x_1504_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1504_, 0, v___x_1502_);
lean_ctor_set(v___x_1504_, 1, v___x_1503_);
v___x_1505_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3___redArg(v_ref_1492_, v___x_1504_, v_constName_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_);
return v___x_1505_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_ref_1506_, lean_object* v_constName_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_){
_start:
{
lean_object* v_res_1513_; 
v_res_1513_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg(v_ref_1506_, v_constName_1507_, v___y_1508_, v___y_1509_, v___y_1510_, v___y_1511_);
lean_dec(v___y_1511_);
lean_dec_ref(v___y_1510_);
lean_dec(v___y_1509_);
lean_dec_ref(v___y_1508_);
lean_dec(v_ref_1506_);
return v_res_1513_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0___redArg(lean_object* v_constName_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_){
_start:
{
lean_object* v_ref_1520_; lean_object* v___x_1521_; 
v_ref_1520_ = lean_ctor_get(v___y_1517_, 2);
v___x_1521_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg(v_ref_1520_, v_constName_1514_, v___y_1515_, v___y_1516_, v___y_1517_, v___y_1518_);
return v___x_1521_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0___redArg___boxed(lean_object* v_constName_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_){
_start:
{
lean_object* v_res_1528_; 
v_res_1528_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0___redArg(v_constName_1522_, v___y_1523_, v___y_1524_, v___y_1525_, v___y_1526_);
lean_dec(v___y_1526_);
lean_dec_ref(v___y_1525_);
lean_dec(v___y_1524_);
lean_dec_ref(v___y_1523_);
return v_res_1528_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0(lean_object* v_constName_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_){
_start:
{
lean_object* v___x_1535_; lean_object* v_env_1536_; uint8_t v___x_1537_; lean_object* v___x_1538_; 
v___x_1535_ = lean_st_ref_get(v___y_1533_);
v_env_1536_ = lean_ctor_get(v___x_1535_, 0);
lean_inc_ref(v_env_1536_);
lean_dec(v___x_1535_);
v___x_1537_ = 0;
lean_inc(v_constName_1529_);
v___x_1538_ = l_Lean_Environment_find_x3f(v_env_1536_, v_constName_1529_, v___x_1537_);
if (lean_obj_tag(v___x_1538_) == 0)
{
lean_object* v___x_1539_; 
v___x_1539_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0___redArg(v_constName_1529_, v___y_1530_, v___y_1531_, v___y_1532_, v___y_1533_);
return v___x_1539_;
}
else
{
lean_object* v_val_1540_; lean_object* v___x_1542_; uint8_t v_isShared_1543_; uint8_t v_isSharedCheck_1547_; 
lean_dec(v_constName_1529_);
v_val_1540_ = lean_ctor_get(v___x_1538_, 0);
v_isSharedCheck_1547_ = !lean_is_exclusive(v___x_1538_);
if (v_isSharedCheck_1547_ == 0)
{
v___x_1542_ = v___x_1538_;
v_isShared_1543_ = v_isSharedCheck_1547_;
goto v_resetjp_1541_;
}
else
{
lean_inc(v_val_1540_);
lean_dec(v___x_1538_);
v___x_1542_ = lean_box(0);
v_isShared_1543_ = v_isSharedCheck_1547_;
goto v_resetjp_1541_;
}
v_resetjp_1541_:
{
lean_object* v___x_1545_; 
if (v_isShared_1543_ == 0)
{
lean_ctor_set_tag(v___x_1542_, 0);
v___x_1545_ = v___x_1542_;
goto v_reusejp_1544_;
}
else
{
lean_object* v_reuseFailAlloc_1546_; 
v_reuseFailAlloc_1546_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1546_, 0, v_val_1540_);
v___x_1545_ = v_reuseFailAlloc_1546_;
goto v_reusejp_1544_;
}
v_reusejp_1544_:
{
return v___x_1545_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0___boxed(lean_object* v_constName_1548_, lean_object* v___y_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_){
_start:
{
lean_object* v_res_1554_; 
v_res_1554_ = l_Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0(v_constName_1548_, v___y_1549_, v___y_1550_, v___y_1551_, v___y_1552_);
lean_dec(v___y_1552_);
lean_dec_ref(v___y_1551_);
lean_dec(v___y_1550_);
lean_dec_ref(v___y_1549_);
return v_res_1554_;
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_isCasesOnViaProjs_spec__1(lean_object* v_declName_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_){
_start:
{
lean_object* v___x_1561_; 
v___x_1561_ = l_Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0(v_declName_1555_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_);
if (lean_obj_tag(v___x_1561_) == 0)
{
lean_object* v_a_1562_; lean_object* v___x_1564_; uint8_t v_isShared_1565_; uint8_t v_isSharedCheck_1577_; 
v_a_1562_ = lean_ctor_get(v___x_1561_, 0);
v_isSharedCheck_1577_ = !lean_is_exclusive(v___x_1561_);
if (v_isSharedCheck_1577_ == 0)
{
v___x_1564_ = v___x_1561_;
v_isShared_1565_ = v_isSharedCheck_1577_;
goto v_resetjp_1563_;
}
else
{
lean_inc(v_a_1562_);
lean_dec(v___x_1561_);
v___x_1564_ = lean_box(0);
v_isShared_1565_ = v_isSharedCheck_1577_;
goto v_resetjp_1563_;
}
v_resetjp_1563_:
{
if (lean_obj_tag(v_a_1562_) == 5)
{
lean_object* v_val_1566_; uint8_t v_hasLargeElim_1567_; lean_object* v___x_1568_; lean_object* v___x_1570_; 
v_val_1566_ = lean_ctor_get(v_a_1562_, 0);
lean_inc_ref(v_val_1566_);
lean_dec_ref_known(v_a_1562_, 1);
v_hasLargeElim_1567_ = lean_ctor_get_uint8(v_val_1566_, sizeof(void*)*6 + 6);
lean_dec_ref(v_val_1566_);
v___x_1568_ = lean_box(v_hasLargeElim_1567_);
if (v_isShared_1565_ == 0)
{
lean_ctor_set(v___x_1564_, 0, v___x_1568_);
v___x_1570_ = v___x_1564_;
goto v_reusejp_1569_;
}
else
{
lean_object* v_reuseFailAlloc_1571_; 
v_reuseFailAlloc_1571_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1571_, 0, v___x_1568_);
v___x_1570_ = v_reuseFailAlloc_1571_;
goto v_reusejp_1569_;
}
v_reusejp_1569_:
{
return v___x_1570_;
}
}
else
{
uint8_t v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1575_; 
lean_dec(v_a_1562_);
v___x_1572_ = 0;
v___x_1573_ = lean_box(v___x_1572_);
if (v_isShared_1565_ == 0)
{
lean_ctor_set(v___x_1564_, 0, v___x_1573_);
v___x_1575_ = v___x_1564_;
goto v_reusejp_1574_;
}
else
{
lean_object* v_reuseFailAlloc_1576_; 
v_reuseFailAlloc_1576_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1576_, 0, v___x_1573_);
v___x_1575_ = v_reuseFailAlloc_1576_;
goto v_reusejp_1574_;
}
v_reusejp_1574_:
{
return v___x_1575_;
}
}
}
}
else
{
lean_object* v_a_1578_; lean_object* v___x_1580_; uint8_t v_isShared_1581_; uint8_t v_isSharedCheck_1585_; 
v_a_1578_ = lean_ctor_get(v___x_1561_, 0);
v_isSharedCheck_1585_ = !lean_is_exclusive(v___x_1561_);
if (v_isSharedCheck_1585_ == 0)
{
v___x_1580_ = v___x_1561_;
v_isShared_1581_ = v_isSharedCheck_1585_;
goto v_resetjp_1579_;
}
else
{
lean_inc(v_a_1578_);
lean_dec(v___x_1561_);
v___x_1580_ = lean_box(0);
v_isShared_1581_ = v_isSharedCheck_1585_;
goto v_resetjp_1579_;
}
v_resetjp_1579_:
{
lean_object* v___x_1583_; 
if (v_isShared_1581_ == 0)
{
v___x_1583_ = v___x_1580_;
goto v_reusejp_1582_;
}
else
{
lean_object* v_reuseFailAlloc_1584_; 
v_reuseFailAlloc_1584_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1584_, 0, v_a_1578_);
v___x_1583_ = v_reuseFailAlloc_1584_;
goto v_reusejp_1582_;
}
v_reusejp_1582_:
{
return v___x_1583_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_isCasesOnViaProjs_spec__1___boxed(lean_object* v_declName_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_){
_start:
{
lean_object* v_res_1592_; 
v_res_1592_ = l_Lean_isLargeEliminating___at___00Lean_isCasesOnViaProjs_spec__1(v_declName_1586_, v___y_1587_, v___y_1588_, v___y_1589_, v___y_1590_);
lean_dec(v___y_1590_);
lean_dec_ref(v___y_1589_);
lean_dec(v___y_1588_);
lean_dec_ref(v___y_1587_);
return v_res_1592_;
}
}
LEAN_EXPORT lean_object* l_Lean_isCasesOnViaProjs(lean_object* v_declName_1593_, lean_object* v_a_1594_, lean_object* v_a_1595_, lean_object* v_a_1596_, lean_object* v_a_1597_){
_start:
{
lean_object* v___x_1599_; 
lean_inc(v_declName_1593_);
v___x_1599_ = l_Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0(v_declName_1593_, v_a_1594_, v_a_1595_, v_a_1596_, v_a_1597_);
if (lean_obj_tag(v___x_1599_) == 0)
{
lean_object* v_a_1600_; lean_object* v___x_1602_; uint8_t v_isShared_1603_; uint8_t v_isSharedCheck_1636_; 
v_a_1600_ = lean_ctor_get(v___x_1599_, 0);
v_isSharedCheck_1636_ = !lean_is_exclusive(v___x_1599_);
if (v_isSharedCheck_1636_ == 0)
{
v___x_1602_ = v___x_1599_;
v_isShared_1603_ = v_isSharedCheck_1636_;
goto v_resetjp_1601_;
}
else
{
lean_inc(v_a_1600_);
lean_dec(v___x_1599_);
v___x_1602_ = lean_box(0);
v_isShared_1603_ = v_isSharedCheck_1636_;
goto v_resetjp_1601_;
}
v_resetjp_1601_:
{
if (lean_obj_tag(v_a_1600_) == 5)
{
lean_object* v_val_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; uint8_t v___x_1607_; 
v_val_1604_ = lean_ctor_get(v_a_1600_, 0);
lean_inc_ref(v_val_1604_);
lean_dec_ref_known(v_a_1600_, 1);
v___x_1605_ = l_Lean_InductiveVal_numCtors(v_val_1604_);
v___x_1606_ = lean_unsigned_to_nat(1u);
v___x_1607_ = lean_nat_dec_eq(v___x_1605_, v___x_1606_);
lean_dec(v___x_1605_);
if (v___x_1607_ == 0)
{
lean_object* v___x_1608_; lean_object* v___x_1610_; 
lean_dec_ref(v_val_1604_);
lean_dec(v_declName_1593_);
v___x_1608_ = lean_box(v___x_1607_);
if (v_isShared_1603_ == 0)
{
lean_ctor_set(v___x_1602_, 0, v___x_1608_);
v___x_1610_ = v___x_1602_;
goto v_reusejp_1609_;
}
else
{
lean_object* v_reuseFailAlloc_1611_; 
v_reuseFailAlloc_1611_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1611_, 0, v___x_1608_);
v___x_1610_ = v_reuseFailAlloc_1611_;
goto v_reusejp_1609_;
}
v_reusejp_1609_:
{
return v___x_1610_;
}
}
else
{
lean_object* v_toConstantVal_1612_; lean_object* v_numIndices_1613_; uint8_t v_isRec_1614_; lean_object* v___x_1615_; uint8_t v___x_1616_; 
v_toConstantVal_1612_ = lean_ctor_get(v_val_1604_, 0);
lean_inc_ref(v_toConstantVal_1612_);
v_numIndices_1613_ = lean_ctor_get(v_val_1604_, 2);
lean_inc(v_numIndices_1613_);
v_isRec_1614_ = lean_ctor_get_uint8(v_val_1604_, sizeof(void*)*6);
lean_dec_ref(v_val_1604_);
v___x_1615_ = lean_unsigned_to_nat(0u);
v___x_1616_ = lean_nat_dec_eq(v_numIndices_1613_, v___x_1615_);
lean_dec(v_numIndices_1613_);
if (v___x_1616_ == 0)
{
lean_object* v___x_1617_; lean_object* v___x_1619_; 
lean_dec_ref(v_toConstantVal_1612_);
lean_dec(v_declName_1593_);
v___x_1617_ = lean_box(v___x_1616_);
if (v_isShared_1603_ == 0)
{
lean_ctor_set(v___x_1602_, 0, v___x_1617_);
v___x_1619_ = v___x_1602_;
goto v_reusejp_1618_;
}
else
{
lean_object* v_reuseFailAlloc_1620_; 
v_reuseFailAlloc_1620_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1620_, 0, v___x_1617_);
v___x_1619_ = v_reuseFailAlloc_1620_;
goto v_reusejp_1618_;
}
v_reusejp_1618_:
{
return v___x_1619_;
}
}
else
{
if (v_isRec_1614_ == 0)
{
lean_object* v_type_1621_; lean_object* v___x_1622_; 
lean_del_object(v___x_1602_);
v_type_1621_ = lean_ctor_get(v_toConstantVal_1612_, 2);
lean_inc_ref(v_type_1621_);
lean_dec_ref(v_toConstantVal_1612_);
v___x_1622_ = l_Lean_Meta_isPropFormerType(v_type_1621_, v_a_1594_, v_a_1595_, v_a_1596_, v_a_1597_);
if (lean_obj_tag(v___x_1622_) == 0)
{
lean_object* v_a_1623_; uint8_t v___x_1624_; 
v_a_1623_ = lean_ctor_get(v___x_1622_, 0);
v___x_1624_ = lean_unbox(v_a_1623_);
if (v___x_1624_ == 0)
{
lean_dec(v_declName_1593_);
return v___x_1622_;
}
else
{
lean_object* v___x_1625_; 
lean_dec_ref_known(v___x_1622_, 1);
v___x_1625_ = l_Lean_isLargeEliminating___at___00Lean_isCasesOnViaProjs_spec__1(v_declName_1593_, v_a_1594_, v_a_1595_, v_a_1596_, v_a_1597_);
return v___x_1625_;
}
}
else
{
lean_dec(v_declName_1593_);
return v___x_1622_;
}
}
else
{
uint8_t v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1629_; 
lean_dec_ref(v_toConstantVal_1612_);
lean_dec(v_declName_1593_);
v___x_1626_ = 0;
v___x_1627_ = lean_box(v___x_1626_);
if (v_isShared_1603_ == 0)
{
lean_ctor_set(v___x_1602_, 0, v___x_1627_);
v___x_1629_ = v___x_1602_;
goto v_reusejp_1628_;
}
else
{
lean_object* v_reuseFailAlloc_1630_; 
v_reuseFailAlloc_1630_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1630_, 0, v___x_1627_);
v___x_1629_ = v_reuseFailAlloc_1630_;
goto v_reusejp_1628_;
}
v_reusejp_1628_:
{
return v___x_1629_;
}
}
}
}
}
else
{
uint8_t v___x_1631_; lean_object* v___x_1632_; lean_object* v___x_1634_; 
lean_dec(v_a_1600_);
lean_dec(v_declName_1593_);
v___x_1631_ = 0;
v___x_1632_ = lean_box(v___x_1631_);
if (v_isShared_1603_ == 0)
{
lean_ctor_set(v___x_1602_, 0, v___x_1632_);
v___x_1634_ = v___x_1602_;
goto v_reusejp_1633_;
}
else
{
lean_object* v_reuseFailAlloc_1635_; 
v_reuseFailAlloc_1635_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1635_, 0, v___x_1632_);
v___x_1634_ = v_reuseFailAlloc_1635_;
goto v_reusejp_1633_;
}
v_reusejp_1633_:
{
return v___x_1634_;
}
}
}
}
else
{
lean_object* v_a_1637_; lean_object* v___x_1639_; uint8_t v_isShared_1640_; uint8_t v_isSharedCheck_1644_; 
lean_dec(v_declName_1593_);
v_a_1637_ = lean_ctor_get(v___x_1599_, 0);
v_isSharedCheck_1644_ = !lean_is_exclusive(v___x_1599_);
if (v_isSharedCheck_1644_ == 0)
{
v___x_1639_ = v___x_1599_;
v_isShared_1640_ = v_isSharedCheck_1644_;
goto v_resetjp_1638_;
}
else
{
lean_inc(v_a_1637_);
lean_dec(v___x_1599_);
v___x_1639_ = lean_box(0);
v_isShared_1640_ = v_isSharedCheck_1644_;
goto v_resetjp_1638_;
}
v_resetjp_1638_:
{
lean_object* v___x_1642_; 
if (v_isShared_1640_ == 0)
{
v___x_1642_ = v___x_1639_;
goto v_reusejp_1641_;
}
else
{
lean_object* v_reuseFailAlloc_1643_; 
v_reuseFailAlloc_1643_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1643_, 0, v_a_1637_);
v___x_1642_ = v_reuseFailAlloc_1643_;
goto v_reusejp_1641_;
}
v_reusejp_1641_:
{
return v___x_1642_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isCasesOnViaProjs___boxed(lean_object* v_declName_1645_, lean_object* v_a_1646_, lean_object* v_a_1647_, lean_object* v_a_1648_, lean_object* v_a_1649_, lean_object* v_a_1650_){
_start:
{
lean_object* v_res_1651_; 
v_res_1651_ = l_Lean_isCasesOnViaProjs(v_declName_1645_, v_a_1646_, v_a_1647_, v_a_1648_, v_a_1649_);
lean_dec(v_a_1649_);
lean_dec_ref(v_a_1648_);
lean_dec(v_a_1647_);
lean_dec_ref(v_a_1646_);
return v_res_1651_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0(lean_object* v_00_u03b1_1652_, lean_object* v_constName_1653_, lean_object* v___y_1654_, lean_object* v___y_1655_, lean_object* v___y_1656_, lean_object* v___y_1657_){
_start:
{
lean_object* v___x_1659_; 
v___x_1659_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0___redArg(v_constName_1653_, v___y_1654_, v___y_1655_, v___y_1656_, v___y_1657_);
return v___x_1659_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1660_, lean_object* v_constName_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_){
_start:
{
lean_object* v_res_1667_; 
v_res_1667_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0(v_00_u03b1_1660_, v_constName_1661_, v___y_1662_, v___y_1663_, v___y_1664_, v___y_1665_);
lean_dec(v___y_1665_);
lean_dec_ref(v___y_1664_);
lean_dec(v___y_1663_);
lean_dec_ref(v___y_1662_);
return v_res_1667_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_1668_, lean_object* v_ref_1669_, lean_object* v_constName_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_){
_start:
{
lean_object* v___x_1676_; 
v___x_1676_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___redArg(v_ref_1669_, v_constName_1670_, v___y_1671_, v___y_1672_, v___y_1673_, v___y_1674_);
return v___x_1676_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1677_, lean_object* v_ref_1678_, lean_object* v_constName_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_){
_start:
{
lean_object* v_res_1685_; 
v_res_1685_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1(v_00_u03b1_1677_, v_ref_1678_, v_constName_1679_, v___y_1680_, v___y_1681_, v___y_1682_, v___y_1683_);
lean_dec(v___y_1683_);
lean_dec_ref(v___y_1682_);
lean_dec(v___y_1681_);
lean_dec_ref(v___y_1680_);
lean_dec(v_ref_1678_);
return v_res_1685_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b1_1686_, lean_object* v_ref_1687_, lean_object* v_msg_1688_, lean_object* v_declHint_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_){
_start:
{
lean_object* v___x_1695_; 
v___x_1695_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3___redArg(v_ref_1687_, v_msg_1688_, v_declHint_1689_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_);
return v___x_1695_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b1_1696_, lean_object* v_ref_1697_, lean_object* v_msg_1698_, lean_object* v_declHint_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_){
_start:
{
lean_object* v_res_1705_; 
v_res_1705_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3(v_00_u03b1_1696_, v_ref_1697_, v_msg_1698_, v_declHint_1699_, v___y_1700_, v___y_1701_, v___y_1702_, v___y_1703_);
lean_dec(v___y_1703_);
lean_dec_ref(v___y_1702_);
lean_dec(v___y_1701_);
lean_dec_ref(v___y_1700_);
lean_dec(v_ref_1697_);
return v_res_1705_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5(lean_object* v_msg_1706_, lean_object* v_declHint_1707_, lean_object* v___y_1708_, lean_object* v___y_1709_, lean_object* v___y_1710_, lean_object* v___y_1711_){
_start:
{
lean_object* v___x_1713_; 
v___x_1713_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg(v_msg_1706_, v_declHint_1707_, v___y_1711_);
return v___x_1713_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___boxed(lean_object* v_msg_1714_, lean_object* v_declHint_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_){
_start:
{
lean_object* v_res_1721_; 
v_res_1721_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5(v_msg_1714_, v_declHint_1715_, v___y_1716_, v___y_1717_, v___y_1718_, v___y_1719_);
lean_dec(v___y_1719_);
lean_dec_ref(v___y_1718_);
lean_dec(v___y_1717_);
lean_dec_ref(v___y_1716_);
return v_res_1721_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__5(lean_object* v_00_u03b1_1722_, lean_object* v_ref_1723_, lean_object* v_msg_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_){
_start:
{
lean_object* v___x_1730_; 
v___x_1730_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(v_ref_1723_, v_msg_1724_, v___y_1725_, v___y_1726_, v___y_1727_, v___y_1728_);
return v___x_1730_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__5___boxed(lean_object* v_00_u03b1_1731_, lean_object* v_ref_1732_, lean_object* v_msg_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_){
_start:
{
lean_object* v_res_1739_; 
v_res_1739_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__5(v_00_u03b1_1731_, v_ref_1732_, v_msg_1733_, v___y_1734_, v___y_1735_, v___y_1736_, v___y_1737_);
lean_dec(v___y_1737_);
lean_dec_ref(v___y_1736_);
lean_dec(v___y_1735_);
lean_dec_ref(v___y_1734_);
lean_dec(v_ref_1732_);
return v_res_1739_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnViaProjs_x3f_spec__3___redArg(lean_object* v_name_1740_, lean_object* v_levelParams_1741_, lean_object* v_type_1742_, lean_object* v_value_1743_, lean_object* v_hints_1744_, lean_object* v___y_1745_){
_start:
{
lean_object* v___x_1747_; uint8_t v___y_1749_; lean_object* v_env_1757_; uint8_t v___x_1758_; 
v___x_1747_ = lean_st_ref_get(v___y_1745_);
v_env_1757_ = lean_ctor_get(v___x_1747_, 0);
lean_inc_ref_n(v_env_1757_, 2);
lean_dec(v___x_1747_);
v___x_1758_ = l_Lean_Environment_hasUnsafe(v_env_1757_, v_type_1742_);
if (v___x_1758_ == 0)
{
uint8_t v___x_1759_; 
v___x_1759_ = l_Lean_Environment_hasUnsafe(v_env_1757_, v_value_1743_);
if (v___x_1759_ == 0)
{
uint8_t v___x_1760_; 
v___x_1760_ = 1;
v___y_1749_ = v___x_1760_;
goto v___jp_1748_;
}
else
{
goto v___jp_1755_;
}
}
else
{
lean_dec_ref(v_env_1757_);
goto v___jp_1755_;
}
v___jp_1748_:
{
lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; 
lean_inc(v_name_1740_);
v___x_1750_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1750_, 0, v_name_1740_);
lean_ctor_set(v___x_1750_, 1, v_levelParams_1741_);
lean_ctor_set(v___x_1750_, 2, v_type_1742_);
v___x_1751_ = lean_box(0);
v___x_1752_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1752_, 0, v_name_1740_);
lean_ctor_set(v___x_1752_, 1, v___x_1751_);
v___x_1753_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1753_, 0, v___x_1750_);
lean_ctor_set(v___x_1753_, 1, v_value_1743_);
lean_ctor_set(v___x_1753_, 2, v_hints_1744_);
lean_ctor_set(v___x_1753_, 3, v___x_1752_);
lean_ctor_set_uint8(v___x_1753_, sizeof(void*)*4, v___y_1749_);
v___x_1754_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1754_, 0, v___x_1753_);
return v___x_1754_;
}
v___jp_1755_:
{
uint8_t v___x_1756_; 
v___x_1756_ = 0;
v___y_1749_ = v___x_1756_;
goto v___jp_1748_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnViaProjs_x3f_spec__3___redArg___boxed(lean_object* v_name_1761_, lean_object* v_levelParams_1762_, lean_object* v_type_1763_, lean_object* v_value_1764_, lean_object* v_hints_1765_, lean_object* v___y_1766_, lean_object* v___y_1767_){
_start:
{
lean_object* v_res_1768_; 
v_res_1768_ = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnViaProjs_x3f_spec__3___redArg(v_name_1761_, v_levelParams_1762_, v_type_1763_, v_value_1764_, v_hints_1765_, v___y_1766_);
lean_dec(v___y_1766_);
return v_res_1768_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnViaProjs_x3f_spec__3(lean_object* v_name_1769_, lean_object* v_levelParams_1770_, lean_object* v_type_1771_, lean_object* v_value_1772_, lean_object* v_hints_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_){
_start:
{
lean_object* v___x_1779_; 
v___x_1779_ = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnViaProjs_x3f_spec__3___redArg(v_name_1769_, v_levelParams_1770_, v_type_1771_, v_value_1772_, v_hints_1773_, v___y_1777_);
return v___x_1779_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnViaProjs_x3f_spec__3___boxed(lean_object* v_name_1780_, lean_object* v_levelParams_1781_, lean_object* v_type_1782_, lean_object* v_value_1783_, lean_object* v_hints_1784_, lean_object* v___y_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_){
_start:
{
lean_object* v_res_1790_; 
v_res_1790_ = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnViaProjs_x3f_spec__3(v_name_1780_, v_levelParams_1781_, v_type_1782_, v_value_1783_, v_hints_1784_, v___y_1785_, v___y_1786_, v___y_1787_, v___y_1788_);
lean_dec(v___y_1788_);
lean_dec_ref(v___y_1787_);
lean_dec(v___y_1786_);
lean_dec_ref(v___y_1785_);
return v_res_1790_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnViaProjs_x3f_spec__4___redArg(lean_object* v_type_1791_, lean_object* v_maxFVars_x3f_1792_, lean_object* v_k_1793_, uint8_t v_cleanupAnnotations_1794_, uint8_t v_whnfType_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_, lean_object* v___y_1799_){
_start:
{
lean_object* v___f_1801_; lean_object* v___x_1802_; 
v___f_1801_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__1_spec__2___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1801_, 0, v_k_1793_);
v___x_1802_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_1791_, v_maxFVars_x3f_1792_, v___f_1801_, v_cleanupAnnotations_1794_, v_whnfType_1795_, v___y_1796_, v___y_1797_, v___y_1798_, v___y_1799_);
if (lean_obj_tag(v___x_1802_) == 0)
{
lean_object* v_a_1803_; lean_object* v___x_1805_; uint8_t v_isShared_1806_; uint8_t v_isSharedCheck_1810_; 
v_a_1803_ = lean_ctor_get(v___x_1802_, 0);
v_isSharedCheck_1810_ = !lean_is_exclusive(v___x_1802_);
if (v_isSharedCheck_1810_ == 0)
{
v___x_1805_ = v___x_1802_;
v_isShared_1806_ = v_isSharedCheck_1810_;
goto v_resetjp_1804_;
}
else
{
lean_inc(v_a_1803_);
lean_dec(v___x_1802_);
v___x_1805_ = lean_box(0);
v_isShared_1806_ = v_isSharedCheck_1810_;
goto v_resetjp_1804_;
}
v_resetjp_1804_:
{
lean_object* v___x_1808_; 
if (v_isShared_1806_ == 0)
{
v___x_1808_ = v___x_1805_;
goto v_reusejp_1807_;
}
else
{
lean_object* v_reuseFailAlloc_1809_; 
v_reuseFailAlloc_1809_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1809_, 0, v_a_1803_);
v___x_1808_ = v_reuseFailAlloc_1809_;
goto v_reusejp_1807_;
}
v_reusejp_1807_:
{
return v___x_1808_;
}
}
}
else
{
lean_object* v_a_1811_; lean_object* v___x_1813_; uint8_t v_isShared_1814_; uint8_t v_isSharedCheck_1818_; 
v_a_1811_ = lean_ctor_get(v___x_1802_, 0);
v_isSharedCheck_1818_ = !lean_is_exclusive(v___x_1802_);
if (v_isSharedCheck_1818_ == 0)
{
v___x_1813_ = v___x_1802_;
v_isShared_1814_ = v_isSharedCheck_1818_;
goto v_resetjp_1812_;
}
else
{
lean_inc(v_a_1811_);
lean_dec(v___x_1802_);
v___x_1813_ = lean_box(0);
v_isShared_1814_ = v_isSharedCheck_1818_;
goto v_resetjp_1812_;
}
v_resetjp_1812_:
{
lean_object* v___x_1816_; 
if (v_isShared_1814_ == 0)
{
v___x_1816_ = v___x_1813_;
goto v_reusejp_1815_;
}
else
{
lean_object* v_reuseFailAlloc_1817_; 
v_reuseFailAlloc_1817_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1817_, 0, v_a_1811_);
v___x_1816_ = v_reuseFailAlloc_1817_;
goto v_reusejp_1815_;
}
v_reusejp_1815_:
{
return v___x_1816_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnViaProjs_x3f_spec__4___redArg___boxed(lean_object* v_type_1819_, lean_object* v_maxFVars_x3f_1820_, lean_object* v_k_1821_, lean_object* v_cleanupAnnotations_1822_, lean_object* v_whnfType_1823_, lean_object* v___y_1824_, lean_object* v___y_1825_, lean_object* v___y_1826_, lean_object* v___y_1827_, lean_object* v___y_1828_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1829_; uint8_t v_whnfType_boxed_1830_; lean_object* v_res_1831_; 
v_cleanupAnnotations_boxed_1829_ = lean_unbox(v_cleanupAnnotations_1822_);
v_whnfType_boxed_1830_ = lean_unbox(v_whnfType_1823_);
v_res_1831_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnViaProjs_x3f_spec__4___redArg(v_type_1819_, v_maxFVars_x3f_1820_, v_k_1821_, v_cleanupAnnotations_boxed_1829_, v_whnfType_boxed_1830_, v___y_1824_, v___y_1825_, v___y_1826_, v___y_1827_);
lean_dec(v___y_1827_);
lean_dec_ref(v___y_1826_);
lean_dec(v___y_1825_);
lean_dec_ref(v___y_1824_);
return v_res_1831_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnViaProjs_x3f_spec__4(lean_object* v_00_u03b1_1832_, lean_object* v_type_1833_, lean_object* v_maxFVars_x3f_1834_, lean_object* v_k_1835_, uint8_t v_cleanupAnnotations_1836_, uint8_t v_whnfType_1837_, lean_object* v___y_1838_, lean_object* v___y_1839_, lean_object* v___y_1840_, lean_object* v___y_1841_){
_start:
{
lean_object* v___x_1843_; 
v___x_1843_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnViaProjs_x3f_spec__4___redArg(v_type_1833_, v_maxFVars_x3f_1834_, v_k_1835_, v_cleanupAnnotations_1836_, v_whnfType_1837_, v___y_1838_, v___y_1839_, v___y_1840_, v___y_1841_);
return v___x_1843_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnViaProjs_x3f_spec__4___boxed(lean_object* v_00_u03b1_1844_, lean_object* v_type_1845_, lean_object* v_maxFVars_x3f_1846_, lean_object* v_k_1847_, lean_object* v_cleanupAnnotations_1848_, lean_object* v_whnfType_1849_, lean_object* v___y_1850_, lean_object* v___y_1851_, lean_object* v___y_1852_, lean_object* v___y_1853_, lean_object* v___y_1854_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1855_; uint8_t v_whnfType_boxed_1856_; lean_object* v_res_1857_; 
v_cleanupAnnotations_boxed_1855_ = lean_unbox(v_cleanupAnnotations_1848_);
v_whnfType_boxed_1856_ = lean_unbox(v_whnfType_1849_);
v_res_1857_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnViaProjs_x3f_spec__4(v_00_u03b1_1844_, v_type_1845_, v_maxFVars_x3f_1846_, v_k_1847_, v_cleanupAnnotations_boxed_1855_, v_whnfType_boxed_1856_, v___y_1850_, v___y_1851_, v___y_1852_, v___y_1853_);
lean_dec(v___y_1853_);
lean_dec_ref(v___y_1852_);
lean_dec(v___y_1851_);
lean_dec_ref(v___y_1850_);
return v_res_1857_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_mkCasesOnViaProjs_x3f_spec__5___redArg(lean_object* v_lctx_1858_, lean_object* v_localInsts_1859_, lean_object* v_x_1860_, lean_object* v___y_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_, lean_object* v___y_1864_){
_start:
{
lean_object* v___x_1866_; 
v___x_1866_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_box(0), v_lctx_1858_, v_localInsts_1859_, v_x_1860_, v___y_1861_, v___y_1862_, v___y_1863_, v___y_1864_);
if (lean_obj_tag(v___x_1866_) == 0)
{
lean_object* v_a_1867_; lean_object* v___x_1869_; uint8_t v_isShared_1870_; uint8_t v_isSharedCheck_1874_; 
v_a_1867_ = lean_ctor_get(v___x_1866_, 0);
v_isSharedCheck_1874_ = !lean_is_exclusive(v___x_1866_);
if (v_isSharedCheck_1874_ == 0)
{
v___x_1869_ = v___x_1866_;
v_isShared_1870_ = v_isSharedCheck_1874_;
goto v_resetjp_1868_;
}
else
{
lean_inc(v_a_1867_);
lean_dec(v___x_1866_);
v___x_1869_ = lean_box(0);
v_isShared_1870_ = v_isSharedCheck_1874_;
goto v_resetjp_1868_;
}
v_resetjp_1868_:
{
lean_object* v___x_1872_; 
if (v_isShared_1870_ == 0)
{
v___x_1872_ = v___x_1869_;
goto v_reusejp_1871_;
}
else
{
lean_object* v_reuseFailAlloc_1873_; 
v_reuseFailAlloc_1873_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1873_, 0, v_a_1867_);
v___x_1872_ = v_reuseFailAlloc_1873_;
goto v_reusejp_1871_;
}
v_reusejp_1871_:
{
return v___x_1872_;
}
}
}
else
{
lean_object* v_a_1875_; lean_object* v___x_1877_; uint8_t v_isShared_1878_; uint8_t v_isSharedCheck_1882_; 
v_a_1875_ = lean_ctor_get(v___x_1866_, 0);
v_isSharedCheck_1882_ = !lean_is_exclusive(v___x_1866_);
if (v_isSharedCheck_1882_ == 0)
{
v___x_1877_ = v___x_1866_;
v_isShared_1878_ = v_isSharedCheck_1882_;
goto v_resetjp_1876_;
}
else
{
lean_inc(v_a_1875_);
lean_dec(v___x_1866_);
v___x_1877_ = lean_box(0);
v_isShared_1878_ = v_isSharedCheck_1882_;
goto v_resetjp_1876_;
}
v_resetjp_1876_:
{
lean_object* v___x_1880_; 
if (v_isShared_1878_ == 0)
{
v___x_1880_ = v___x_1877_;
goto v_reusejp_1879_;
}
else
{
lean_object* v_reuseFailAlloc_1881_; 
v_reuseFailAlloc_1881_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1881_, 0, v_a_1875_);
v___x_1880_ = v_reuseFailAlloc_1881_;
goto v_reusejp_1879_;
}
v_reusejp_1879_:
{
return v___x_1880_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_mkCasesOnViaProjs_x3f_spec__5___redArg___boxed(lean_object* v_lctx_1883_, lean_object* v_localInsts_1884_, lean_object* v_x_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_, lean_object* v___y_1889_, lean_object* v___y_1890_){
_start:
{
lean_object* v_res_1891_; 
v_res_1891_ = l_Lean_Meta_withLCtx___at___00Lean_mkCasesOnViaProjs_x3f_spec__5___redArg(v_lctx_1883_, v_localInsts_1884_, v_x_1885_, v___y_1886_, v___y_1887_, v___y_1888_, v___y_1889_);
lean_dec(v___y_1889_);
lean_dec_ref(v___y_1888_);
lean_dec(v___y_1887_);
lean_dec_ref(v___y_1886_);
return v_res_1891_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_mkCasesOnViaProjs_x3f_spec__5(lean_object* v_00_u03b1_1892_, lean_object* v_lctx_1893_, lean_object* v_localInsts_1894_, lean_object* v_x_1895_, lean_object* v___y_1896_, lean_object* v___y_1897_, lean_object* v___y_1898_, lean_object* v___y_1899_){
_start:
{
lean_object* v___x_1901_; 
v___x_1901_ = l_Lean_Meta_withLCtx___at___00Lean_mkCasesOnViaProjs_x3f_spec__5___redArg(v_lctx_1893_, v_localInsts_1894_, v_x_1895_, v___y_1896_, v___y_1897_, v___y_1898_, v___y_1899_);
return v___x_1901_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_mkCasesOnViaProjs_x3f_spec__5___boxed(lean_object* v_00_u03b1_1902_, lean_object* v_lctx_1903_, lean_object* v_localInsts_1904_, lean_object* v_x_1905_, lean_object* v___y_1906_, lean_object* v___y_1907_, lean_object* v___y_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_){
_start:
{
lean_object* v_res_1911_; 
v_res_1911_ = l_Lean_Meta_withLCtx___at___00Lean_mkCasesOnViaProjs_x3f_spec__5(v_00_u03b1_1902_, v_lctx_1903_, v_localInsts_1904_, v_x_1905_, v___y_1906_, v___y_1907_, v___y_1908_, v___y_1909_);
lean_dec(v___y_1909_);
lean_dec_ref(v___y_1908_);
lean_dec(v___y_1907_);
lean_dec_ref(v___y_1906_);
return v_res_1911_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_mkCasesOnViaProjs_x3f_spec__2(lean_object* v_declName_1912_, lean_object* v_major_1913_, size_t v_sz_1914_, size_t v_i_1915_, lean_object* v_bs_1916_){
_start:
{
uint8_t v___x_1917_; 
v___x_1917_ = lean_usize_dec_lt(v_i_1915_, v_sz_1914_);
if (v___x_1917_ == 0)
{
lean_dec_ref(v_major_1913_);
lean_dec(v_declName_1912_);
return v_bs_1916_;
}
else
{
lean_object* v_v_1918_; lean_object* v___x_1919_; lean_object* v_bs_x27_1920_; lean_object* v___x_1921_; size_t v___x_1922_; size_t v___x_1923_; lean_object* v___x_1924_; 
v_v_1918_ = lean_array_uget(v_bs_1916_, v_i_1915_);
v___x_1919_ = lean_unsigned_to_nat(0u);
v_bs_x27_1920_ = lean_array_uset(v_bs_1916_, v_i_1915_, v___x_1919_);
lean_inc_ref(v_major_1913_);
lean_inc(v_declName_1912_);
v___x_1921_ = l_Lean_Expr_proj___override(v_declName_1912_, v_v_1918_, v_major_1913_);
v___x_1922_ = ((size_t)1ULL);
v___x_1923_ = lean_usize_add(v_i_1915_, v___x_1922_);
v___x_1924_ = lean_array_uset(v_bs_x27_1920_, v_i_1915_, v___x_1921_);
v_i_1915_ = v___x_1923_;
v_bs_1916_ = v___x_1924_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_mkCasesOnViaProjs_x3f_spec__2___boxed(lean_object* v_declName_1926_, lean_object* v_major_1927_, lean_object* v_sz_1928_, lean_object* v_i_1929_, lean_object* v_bs_1930_){
_start:
{
size_t v_sz_boxed_1931_; size_t v_i_boxed_1932_; lean_object* v_res_1933_; 
v_sz_boxed_1931_ = lean_unbox_usize(v_sz_1928_);
lean_dec(v_sz_1928_);
v_i_boxed_1932_ = lean_unbox_usize(v_i_1929_);
lean_dec(v_i_1929_);
v_res_1933_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_mkCasesOnViaProjs_x3f_spec__2(v_declName_1926_, v_major_1927_, v_sz_boxed_1931_, v_i_boxed_1932_, v_bs_1930_);
return v_res_1933_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnViaProjs_x3f___lam__0(lean_object* v_a_1934_, lean_object* v_declName_1935_, lean_object* v___x_1936_, lean_object* v___x_1937_, lean_object* v___x_1938_, uint8_t v_a_1939_, lean_object* v_levelParams_1940_, lean_object* v_major_1941_, lean_object* v___y_1942_, lean_object* v___y_1943_, lean_object* v___y_1944_, lean_object* v___y_1945_){
_start:
{
lean_object* v_numFields_1947_; lean_object* v___x_1948_; size_t v_sz_1949_; size_t v___x_1950_; lean_object* v___x_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v___x_1958_; uint8_t v___x_1959_; uint8_t v___x_1960_; lean_object* v___x_1961_; 
v_numFields_1947_ = lean_ctor_get(v_a_1934_, 4);
lean_inc(v_numFields_1947_);
lean_dec_ref(v_a_1934_);
v___x_1948_ = l_Array_range(v_numFields_1947_);
v_sz_1949_ = lean_array_size(v___x_1948_);
v___x_1950_ = ((size_t)0ULL);
lean_inc_ref_n(v_major_1941_, 2);
lean_inc(v_declName_1935_);
v___x_1951_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_mkCasesOnViaProjs_x3f_spec__2(v_declName_1935_, v_major_1941_, v_sz_1949_, v___x_1950_, v___x_1948_);
v___x_1952_ = lean_unsigned_to_nat(3u);
v___x_1953_ = lean_mk_empty_array_with_capacity(v___x_1952_);
lean_inc_ref(v___x_1936_);
v___x_1954_ = lean_array_push(v___x_1953_, v___x_1936_);
v___x_1955_ = lean_array_push(v___x_1954_, v_major_1941_);
lean_inc_ref(v___x_1937_);
v___x_1956_ = lean_array_push(v___x_1955_, v___x_1937_);
v___x_1957_ = l_Array_append___redArg(v___x_1938_, v___x_1956_);
lean_dec_ref(v___x_1956_);
v___x_1958_ = l_Lean_Expr_app___override(v___x_1936_, v_major_1941_);
v___x_1959_ = 0;
v___x_1960_ = 1;
v___x_1961_ = l_Lean_Meta_mkForallFVars(v___x_1957_, v___x_1958_, v___x_1959_, v_a_1939_, v_a_1939_, v___x_1960_, v___y_1942_, v___y_1943_, v___y_1944_, v___y_1945_);
if (lean_obj_tag(v___x_1961_) == 0)
{
lean_object* v_a_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; 
v_a_1962_ = lean_ctor_get(v___x_1961_, 0);
lean_inc(v_a_1962_);
lean_dec_ref_known(v___x_1961_, 1);
v___x_1963_ = l_Lean_mkAppN(v___x_1937_, v___x_1951_);
lean_dec_ref(v___x_1951_);
v___x_1964_ = l_Lean_Meta_mkLambdaFVars(v___x_1957_, v___x_1963_, v___x_1959_, v_a_1939_, v___x_1959_, v_a_1939_, v___x_1960_, v___y_1942_, v___y_1943_, v___y_1944_, v___y_1945_);
lean_dec_ref(v___x_1957_);
if (lean_obj_tag(v___x_1964_) == 0)
{
lean_object* v_a_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; lean_object* v_a_1969_; lean_object* v___x_1971_; uint8_t v_isShared_1972_; uint8_t v_isSharedCheck_1977_; 
v_a_1965_ = lean_ctor_get(v___x_1964_, 0);
lean_inc(v_a_1965_);
lean_dec_ref_known(v___x_1964_, 1);
v___x_1966_ = l_Lean_mkCasesOnName(v_declName_1935_);
v___x_1967_ = lean_box(1);
v___x_1968_ = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnViaProjs_x3f_spec__3___redArg(v___x_1966_, v_levelParams_1940_, v_a_1962_, v_a_1965_, v___x_1967_, v___y_1945_);
v_a_1969_ = lean_ctor_get(v___x_1968_, 0);
v_isSharedCheck_1977_ = !lean_is_exclusive(v___x_1968_);
if (v_isSharedCheck_1977_ == 0)
{
v___x_1971_ = v___x_1968_;
v_isShared_1972_ = v_isSharedCheck_1977_;
goto v_resetjp_1970_;
}
else
{
lean_inc(v_a_1969_);
lean_dec(v___x_1968_);
v___x_1971_ = lean_box(0);
v_isShared_1972_ = v_isSharedCheck_1977_;
goto v_resetjp_1970_;
}
v_resetjp_1970_:
{
lean_object* v___x_1973_; lean_object* v___x_1975_; 
v___x_1973_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1973_, 0, v_a_1969_);
if (v_isShared_1972_ == 0)
{
lean_ctor_set(v___x_1971_, 0, v___x_1973_);
v___x_1975_ = v___x_1971_;
goto v_reusejp_1974_;
}
else
{
lean_object* v_reuseFailAlloc_1976_; 
v_reuseFailAlloc_1976_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1976_, 0, v___x_1973_);
v___x_1975_ = v_reuseFailAlloc_1976_;
goto v_reusejp_1974_;
}
v_reusejp_1974_:
{
return v___x_1975_;
}
}
}
else
{
lean_object* v_a_1978_; lean_object* v___x_1980_; uint8_t v_isShared_1981_; uint8_t v_isSharedCheck_1985_; 
lean_dec(v_a_1962_);
lean_dec(v_levelParams_1940_);
lean_dec(v_declName_1935_);
v_a_1978_ = lean_ctor_get(v___x_1964_, 0);
v_isSharedCheck_1985_ = !lean_is_exclusive(v___x_1964_);
if (v_isSharedCheck_1985_ == 0)
{
v___x_1980_ = v___x_1964_;
v_isShared_1981_ = v_isSharedCheck_1985_;
goto v_resetjp_1979_;
}
else
{
lean_inc(v_a_1978_);
lean_dec(v___x_1964_);
v___x_1980_ = lean_box(0);
v_isShared_1981_ = v_isSharedCheck_1985_;
goto v_resetjp_1979_;
}
v_resetjp_1979_:
{
lean_object* v___x_1983_; 
if (v_isShared_1981_ == 0)
{
v___x_1983_ = v___x_1980_;
goto v_reusejp_1982_;
}
else
{
lean_object* v_reuseFailAlloc_1984_; 
v_reuseFailAlloc_1984_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1984_, 0, v_a_1978_);
v___x_1983_ = v_reuseFailAlloc_1984_;
goto v_reusejp_1982_;
}
v_reusejp_1982_:
{
return v___x_1983_;
}
}
}
}
else
{
lean_object* v_a_1986_; lean_object* v___x_1988_; uint8_t v_isShared_1989_; uint8_t v_isSharedCheck_1993_; 
lean_dec_ref(v___x_1957_);
lean_dec_ref(v___x_1951_);
lean_dec(v_levelParams_1940_);
lean_dec_ref(v___x_1937_);
lean_dec(v_declName_1935_);
v_a_1986_ = lean_ctor_get(v___x_1961_, 0);
v_isSharedCheck_1993_ = !lean_is_exclusive(v___x_1961_);
if (v_isSharedCheck_1993_ == 0)
{
v___x_1988_ = v___x_1961_;
v_isShared_1989_ = v_isSharedCheck_1993_;
goto v_resetjp_1987_;
}
else
{
lean_inc(v_a_1986_);
lean_dec(v___x_1961_);
v___x_1988_ = lean_box(0);
v_isShared_1989_ = v_isSharedCheck_1993_;
goto v_resetjp_1987_;
}
v_resetjp_1987_:
{
lean_object* v___x_1991_; 
if (v_isShared_1989_ == 0)
{
v___x_1991_ = v___x_1988_;
goto v_reusejp_1990_;
}
else
{
lean_object* v_reuseFailAlloc_1992_; 
v_reuseFailAlloc_1992_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1992_, 0, v_a_1986_);
v___x_1991_ = v_reuseFailAlloc_1992_;
goto v_reusejp_1990_;
}
v_reusejp_1990_:
{
return v___x_1991_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnViaProjs_x3f___lam__0___boxed(lean_object* v_a_1994_, lean_object* v_declName_1995_, lean_object* v___x_1996_, lean_object* v___x_1997_, lean_object* v___x_1998_, lean_object* v_a_1999_, lean_object* v_levelParams_2000_, lean_object* v_major_2001_, lean_object* v___y_2002_, lean_object* v___y_2003_, lean_object* v___y_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_){
_start:
{
uint8_t v_a_3943__boxed_2007_; lean_object* v_res_2008_; 
v_a_3943__boxed_2007_ = lean_unbox(v_a_1999_);
v_res_2008_ = l_Lean_mkCasesOnViaProjs_x3f___lam__0(v_a_1994_, v_declName_1995_, v___x_1996_, v___x_1997_, v___x_1998_, v_a_3943__boxed_2007_, v_levelParams_2000_, v_major_2001_, v___y_2002_, v___y_2003_, v___y_2004_, v___y_2005_);
lean_dec(v___y_2005_);
lean_dec_ref(v___y_2004_);
lean_dec(v___y_2003_);
lean_dec_ref(v___y_2002_);
return v_res_2008_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnViaProjs_x3f___lam__1(lean_object* v___x_2009_, lean_object* v_numParams_2010_, lean_object* v___x_2011_, lean_object* v_a_2012_, lean_object* v_declName_2013_, uint8_t v_a_2014_, lean_object* v_levelParams_2015_, lean_object* v_xs_2016_, lean_object* v_majorType_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_, lean_object* v___y_2020_, lean_object* v___y_2021_){
_start:
{
if (lean_obj_tag(v_majorType_2017_) == 7)
{
lean_object* v_binderName_2023_; lean_object* v_binderType_2024_; uint8_t v_binderInfo_2025_; lean_object* v___x_2026_; lean_object* v___x_2027_; lean_object* v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___f_2032_; uint8_t v___x_2033_; lean_object* v___x_2034_; 
v_binderName_2023_ = lean_ctor_get(v_majorType_2017_, 0);
lean_inc(v_binderName_2023_);
v_binderType_2024_ = lean_ctor_get(v_majorType_2017_, 1);
lean_inc_ref(v_binderType_2024_);
v_binderInfo_2025_ = lean_ctor_get_uint8(v_majorType_2017_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_majorType_2017_, 3);
lean_inc(v_numParams_2010_);
v___x_2026_ = l_Array_extract___redArg(v_xs_2016_, v___x_2009_, v_numParams_2010_);
v___x_2027_ = lean_array_get_borrowed(v___x_2011_, v_xs_2016_, v_numParams_2010_);
v___x_2028_ = lean_unsigned_to_nat(1u);
v___x_2029_ = lean_nat_add(v_numParams_2010_, v___x_2028_);
lean_dec(v_numParams_2010_);
v___x_2030_ = lean_array_get_borrowed(v___x_2011_, v_xs_2016_, v___x_2029_);
lean_dec(v___x_2029_);
v___x_2031_ = lean_box(v_a_2014_);
lean_inc(v___x_2030_);
lean_inc(v___x_2027_);
v___f_2032_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnViaProjs_x3f___lam__0___boxed), 13, 7);
lean_closure_set(v___f_2032_, 0, v_a_2012_);
lean_closure_set(v___f_2032_, 1, v_declName_2013_);
lean_closure_set(v___f_2032_, 2, v___x_2027_);
lean_closure_set(v___f_2032_, 3, v___x_2030_);
lean_closure_set(v___f_2032_, 4, v___x_2026_);
lean_closure_set(v___f_2032_, 5, v___x_2031_);
lean_closure_set(v___f_2032_, 6, v_levelParams_2015_);
v___x_2033_ = 0;
v___x_2034_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_visitMinors_spec__0___redArg(v_binderName_2023_, v_binderInfo_2025_, v_binderType_2024_, v___f_2032_, v___x_2033_, v___y_2018_, v___y_2019_, v___y_2020_, v___y_2021_);
return v___x_2034_;
}
else
{
lean_object* v___x_2035_; lean_object* v___x_2036_; 
lean_dec_ref(v_majorType_2017_);
lean_dec(v_levelParams_2015_);
lean_dec(v_declName_2013_);
lean_dec_ref(v_a_2012_);
lean_dec(v_numParams_2010_);
lean_dec(v___x_2009_);
v___x_2035_ = lean_box(0);
v___x_2036_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2036_, 0, v___x_2035_);
return v___x_2036_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnViaProjs_x3f___lam__1___boxed(lean_object* v___x_2037_, lean_object* v_numParams_2038_, lean_object* v___x_2039_, lean_object* v_a_2040_, lean_object* v_declName_2041_, lean_object* v_a_2042_, lean_object* v_levelParams_2043_, lean_object* v_xs_2044_, lean_object* v_majorType_2045_, lean_object* v___y_2046_, lean_object* v___y_2047_, lean_object* v___y_2048_, lean_object* v___y_2049_, lean_object* v___y_2050_){
_start:
{
uint8_t v_a_4063__boxed_2051_; lean_object* v_res_2052_; 
v_a_4063__boxed_2051_ = lean_unbox(v_a_2042_);
v_res_2052_ = l_Lean_mkCasesOnViaProjs_x3f___lam__1(v___x_2037_, v_numParams_2038_, v___x_2039_, v_a_2040_, v_declName_2041_, v_a_4063__boxed_2051_, v_levelParams_2043_, v_xs_2044_, v_majorType_2045_, v___y_2046_, v___y_2047_, v___y_2048_, v___y_2049_);
lean_dec(v___y_2049_);
lean_dec_ref(v___y_2048_);
lean_dec(v___y_2047_);
lean_dec_ref(v___y_2046_);
lean_dec_ref(v_xs_2044_);
lean_dec_ref(v___x_2039_);
return v_res_2052_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1_spec__1(lean_object* v_msg_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_, lean_object* v___y_2056_, lean_object* v___y_2057_){
_start:
{
lean_object* v___x_2059_; lean_object* v_toApplicative_2060_; lean_object* v_toFunctor_2061_; lean_object* v_toSeq_2062_; lean_object* v_toSeqLeft_2063_; lean_object* v_toSeqRight_2064_; lean_object* v___f_2065_; lean_object* v___f_2066_; lean_object* v___f_2067_; lean_object* v___f_2068_; lean_object* v___x_2069_; lean_object* v___f_2070_; lean_object* v___f_2071_; lean_object* v___f_2072_; lean_object* v___x_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; lean_object* v_toApplicative_2076_; lean_object* v___x_2078_; uint8_t v_isShared_2079_; uint8_t v_isSharedCheck_2107_; 
v___x_2059_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__1, &l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__1_once, _init_l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__1);
v_toApplicative_2060_ = lean_ctor_get(v___x_2059_, 0);
v_toFunctor_2061_ = lean_ctor_get(v_toApplicative_2060_, 0);
v_toSeq_2062_ = lean_ctor_get(v_toApplicative_2060_, 2);
v_toSeqLeft_2063_ = lean_ctor_get(v_toApplicative_2060_, 3);
v_toSeqRight_2064_ = lean_ctor_get(v_toApplicative_2060_, 4);
v___f_2065_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__2));
v___f_2066_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__3));
lean_inc_ref_n(v_toFunctor_2061_, 2);
v___f_2067_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2067_, 0, v_toFunctor_2061_);
v___f_2068_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2068_, 0, v_toFunctor_2061_);
v___x_2069_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2069_, 0, v___f_2067_);
lean_ctor_set(v___x_2069_, 1, v___f_2068_);
lean_inc(v_toSeqRight_2064_);
v___f_2070_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2070_, 0, v_toSeqRight_2064_);
lean_inc(v_toSeqLeft_2063_);
v___f_2071_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2071_, 0, v_toSeqLeft_2063_);
lean_inc(v_toSeq_2062_);
v___f_2072_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2072_, 0, v_toSeq_2062_);
v___x_2073_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2073_, 0, v___x_2069_);
lean_ctor_set(v___x_2073_, 1, v___f_2065_);
lean_ctor_set(v___x_2073_, 2, v___f_2072_);
lean_ctor_set(v___x_2073_, 3, v___f_2071_);
lean_ctor_set(v___x_2073_, 4, v___f_2070_);
v___x_2074_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2074_, 0, v___x_2073_);
lean_ctor_set(v___x_2074_, 1, v___f_2066_);
v___x_2075_ = l_StateRefT_x27_instMonad___redArg(v___x_2074_);
v_toApplicative_2076_ = lean_ctor_get(v___x_2075_, 0);
v_isSharedCheck_2107_ = !lean_is_exclusive(v___x_2075_);
if (v_isSharedCheck_2107_ == 0)
{
lean_object* v_unused_2108_; 
v_unused_2108_ = lean_ctor_get(v___x_2075_, 1);
lean_dec(v_unused_2108_);
v___x_2078_ = v___x_2075_;
v_isShared_2079_ = v_isSharedCheck_2107_;
goto v_resetjp_2077_;
}
else
{
lean_inc(v_toApplicative_2076_);
lean_dec(v___x_2075_);
v___x_2078_ = lean_box(0);
v_isShared_2079_ = v_isSharedCheck_2107_;
goto v_resetjp_2077_;
}
v_resetjp_2077_:
{
lean_object* v_toFunctor_2080_; lean_object* v_toSeq_2081_; lean_object* v_toSeqLeft_2082_; lean_object* v_toSeqRight_2083_; lean_object* v___x_2085_; uint8_t v_isShared_2086_; uint8_t v_isSharedCheck_2105_; 
v_toFunctor_2080_ = lean_ctor_get(v_toApplicative_2076_, 0);
v_toSeq_2081_ = lean_ctor_get(v_toApplicative_2076_, 2);
v_toSeqLeft_2082_ = lean_ctor_get(v_toApplicative_2076_, 3);
v_toSeqRight_2083_ = lean_ctor_get(v_toApplicative_2076_, 4);
v_isSharedCheck_2105_ = !lean_is_exclusive(v_toApplicative_2076_);
if (v_isSharedCheck_2105_ == 0)
{
lean_object* v_unused_2106_; 
v_unused_2106_ = lean_ctor_get(v_toApplicative_2076_, 1);
lean_dec(v_unused_2106_);
v___x_2085_ = v_toApplicative_2076_;
v_isShared_2086_ = v_isSharedCheck_2105_;
goto v_resetjp_2084_;
}
else
{
lean_inc(v_toSeqRight_2083_);
lean_inc(v_toSeqLeft_2082_);
lean_inc(v_toSeq_2081_);
lean_inc(v_toFunctor_2080_);
lean_dec(v_toApplicative_2076_);
v___x_2085_ = lean_box(0);
v_isShared_2086_ = v_isSharedCheck_2105_;
goto v_resetjp_2084_;
}
v_resetjp_2084_:
{
lean_object* v___f_2087_; lean_object* v___f_2088_; lean_object* v___f_2089_; lean_object* v___f_2090_; lean_object* v___x_2091_; lean_object* v___f_2092_; lean_object* v___f_2093_; lean_object* v___f_2094_; lean_object* v___x_2096_; 
v___f_2087_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__4));
v___f_2088_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_mkCasesOnFromRec_enterMinor___closed__5));
lean_inc_ref(v_toFunctor_2080_);
v___f_2089_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2089_, 0, v_toFunctor_2080_);
v___f_2090_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2090_, 0, v_toFunctor_2080_);
v___x_2091_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2091_, 0, v___f_2089_);
lean_ctor_set(v___x_2091_, 1, v___f_2090_);
v___f_2092_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2092_, 0, v_toSeqRight_2083_);
v___f_2093_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2093_, 0, v_toSeqLeft_2082_);
v___f_2094_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2094_, 0, v_toSeq_2081_);
if (v_isShared_2086_ == 0)
{
lean_ctor_set(v___x_2085_, 4, v___f_2092_);
lean_ctor_set(v___x_2085_, 3, v___f_2093_);
lean_ctor_set(v___x_2085_, 2, v___f_2094_);
lean_ctor_set(v___x_2085_, 1, v___f_2087_);
lean_ctor_set(v___x_2085_, 0, v___x_2091_);
v___x_2096_ = v___x_2085_;
goto v_reusejp_2095_;
}
else
{
lean_object* v_reuseFailAlloc_2104_; 
v_reuseFailAlloc_2104_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2104_, 0, v___x_2091_);
lean_ctor_set(v_reuseFailAlloc_2104_, 1, v___f_2087_);
lean_ctor_set(v_reuseFailAlloc_2104_, 2, v___f_2094_);
lean_ctor_set(v_reuseFailAlloc_2104_, 3, v___f_2093_);
lean_ctor_set(v_reuseFailAlloc_2104_, 4, v___f_2092_);
v___x_2096_ = v_reuseFailAlloc_2104_;
goto v_reusejp_2095_;
}
v_reusejp_2095_:
{
lean_object* v___x_2098_; 
if (v_isShared_2079_ == 0)
{
lean_ctor_set(v___x_2078_, 1, v___f_2088_);
lean_ctor_set(v___x_2078_, 0, v___x_2096_);
v___x_2098_ = v___x_2078_;
goto v_reusejp_2097_;
}
else
{
lean_object* v_reuseFailAlloc_2103_; 
v_reuseFailAlloc_2103_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2103_, 0, v___x_2096_);
lean_ctor_set(v_reuseFailAlloc_2103_, 1, v___f_2088_);
v___x_2098_ = v_reuseFailAlloc_2103_;
goto v_reusejp_2097_;
}
v_reusejp_2097_:
{
lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_3611__overap_2101_; lean_object* v___x_2102_; 
v___x_2099_ = lean_box(0);
v___x_2100_ = l_instInhabitedOfMonad___redArg(v___x_2098_, v___x_2099_);
v___x_3611__overap_2101_ = lean_panic_fn_borrowed(v___x_2100_, v_msg_2053_);
lean_dec(v___x_2100_);
lean_inc(v___y_2057_);
lean_inc_ref(v___y_2056_);
lean_inc(v___y_2055_);
lean_inc_ref(v___y_2054_);
v___x_2102_ = lean_apply_5(v___x_3611__overap_2101_, v___y_2054_, v___y_2055_, v___y_2056_, v___y_2057_, lean_box(0));
return v___x_2102_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1_spec__1___boxed(lean_object* v_msg_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_){
_start:
{
lean_object* v_res_2115_; 
v_res_2115_ = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1_spec__1(v_msg_2109_, v___y_2110_, v___y_2111_, v___y_2112_, v___y_2113_);
lean_dec(v___y_2113_);
lean_dec_ref(v___y_2112_);
lean_dec(v___y_2111_);
lean_dec_ref(v___y_2110_);
return v_res_2115_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__1(void){
_start:
{
lean_object* v___x_2117_; lean_object* v___x_2118_; 
v___x_2117_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__0));
v___x_2118_ = l_Lean_stringToMessageData(v___x_2117_);
return v___x_2118_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__3(void){
_start:
{
lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; 
v___x_2120_ = ((lean_object*)(l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__6));
v___x_2121_ = lean_unsigned_to_nat(11u);
v___x_2122_ = lean_unsigned_to_nat(122u);
v___x_2123_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__2));
v___x_2124_ = ((lean_object*)(l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__4));
v___x_2125_ = l_mkPanicMessageWithDecl(v___x_2124_, v___x_2123_, v___x_2122_, v___x_2121_, v___x_2120_);
return v___x_2125_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1(lean_object* v_constName_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_, lean_object* v___y_2129_, lean_object* v___y_2130_){
_start:
{
lean_object* v___x_2140_; lean_object* v_env_2141_; uint8_t v___x_2142_; lean_object* v___x_2143_; 
v___x_2140_ = lean_st_ref_get(v___y_2130_);
v_env_2141_ = lean_ctor_get(v___x_2140_, 0);
lean_inc_ref(v_env_2141_);
lean_dec(v___x_2140_);
v___x_2142_ = 0;
lean_inc(v_constName_2126_);
v___x_2143_ = l_Lean_Environment_findAsync_x3f(v_env_2141_, v_constName_2126_, v___x_2142_);
if (lean_obj_tag(v___x_2143_) == 1)
{
lean_object* v_val_2144_; uint8_t v_kind_2145_; 
v_val_2144_ = lean_ctor_get(v___x_2143_, 0);
lean_inc(v_val_2144_);
lean_dec_ref_known(v___x_2143_, 1);
v_kind_2145_ = lean_ctor_get_uint8(v_val_2144_, sizeof(void*)*3);
if (v_kind_2145_ == 6)
{
lean_object* v___x_2146_; 
v___x_2146_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_2144_);
if (lean_obj_tag(v___x_2146_) == 6)
{
lean_object* v_val_2147_; lean_object* v___x_2149_; uint8_t v_isShared_2150_; uint8_t v_isSharedCheck_2154_; 
lean_dec(v_constName_2126_);
v_val_2147_ = lean_ctor_get(v___x_2146_, 0);
v_isSharedCheck_2154_ = !lean_is_exclusive(v___x_2146_);
if (v_isSharedCheck_2154_ == 0)
{
v___x_2149_ = v___x_2146_;
v_isShared_2150_ = v_isSharedCheck_2154_;
goto v_resetjp_2148_;
}
else
{
lean_inc(v_val_2147_);
lean_dec(v___x_2146_);
v___x_2149_ = lean_box(0);
v_isShared_2150_ = v_isSharedCheck_2154_;
goto v_resetjp_2148_;
}
v_resetjp_2148_:
{
lean_object* v___x_2152_; 
if (v_isShared_2150_ == 0)
{
lean_ctor_set_tag(v___x_2149_, 0);
v___x_2152_ = v___x_2149_;
goto v_reusejp_2151_;
}
else
{
lean_object* v_reuseFailAlloc_2153_; 
v_reuseFailAlloc_2153_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2153_, 0, v_val_2147_);
v___x_2152_ = v_reuseFailAlloc_2153_;
goto v_reusejp_2151_;
}
v_reusejp_2151_:
{
return v___x_2152_;
}
}
}
else
{
lean_object* v___x_2155_; lean_object* v___x_2156_; 
lean_dec_ref(v___x_2146_);
v___x_2155_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__3, &l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__3_once, _init_l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__3);
v___x_2156_ = l_panic___at___00Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1_spec__1(v___x_2155_, v___y_2127_, v___y_2128_, v___y_2129_, v___y_2130_);
if (lean_obj_tag(v___x_2156_) == 0)
{
lean_object* v_a_2157_; lean_object* v___x_2159_; uint8_t v_isShared_2160_; uint8_t v_isSharedCheck_2165_; 
v_a_2157_ = lean_ctor_get(v___x_2156_, 0);
v_isSharedCheck_2165_ = !lean_is_exclusive(v___x_2156_);
if (v_isSharedCheck_2165_ == 0)
{
v___x_2159_ = v___x_2156_;
v_isShared_2160_ = v_isSharedCheck_2165_;
goto v_resetjp_2158_;
}
else
{
lean_inc(v_a_2157_);
lean_dec(v___x_2156_);
v___x_2159_ = lean_box(0);
v_isShared_2160_ = v_isSharedCheck_2165_;
goto v_resetjp_2158_;
}
v_resetjp_2158_:
{
if (lean_obj_tag(v_a_2157_) == 0)
{
lean_del_object(v___x_2159_);
goto v___jp_2132_;
}
else
{
lean_object* v_val_2161_; lean_object* v___x_2163_; 
lean_dec(v_constName_2126_);
v_val_2161_ = lean_ctor_get(v_a_2157_, 0);
lean_inc(v_val_2161_);
lean_dec_ref_known(v_a_2157_, 1);
if (v_isShared_2160_ == 0)
{
lean_ctor_set(v___x_2159_, 0, v_val_2161_);
v___x_2163_ = v___x_2159_;
goto v_reusejp_2162_;
}
else
{
lean_object* v_reuseFailAlloc_2164_; 
v_reuseFailAlloc_2164_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2164_, 0, v_val_2161_);
v___x_2163_ = v_reuseFailAlloc_2164_;
goto v_reusejp_2162_;
}
v_reusejp_2162_:
{
return v___x_2163_;
}
}
}
}
else
{
lean_object* v_a_2166_; lean_object* v___x_2168_; uint8_t v_isShared_2169_; uint8_t v_isSharedCheck_2173_; 
lean_dec(v_constName_2126_);
v_a_2166_ = lean_ctor_get(v___x_2156_, 0);
v_isSharedCheck_2173_ = !lean_is_exclusive(v___x_2156_);
if (v_isSharedCheck_2173_ == 0)
{
v___x_2168_ = v___x_2156_;
v_isShared_2169_ = v_isSharedCheck_2173_;
goto v_resetjp_2167_;
}
else
{
lean_inc(v_a_2166_);
lean_dec(v___x_2156_);
v___x_2168_ = lean_box(0);
v_isShared_2169_ = v_isSharedCheck_2173_;
goto v_resetjp_2167_;
}
v_resetjp_2167_:
{
lean_object* v___x_2171_; 
if (v_isShared_2169_ == 0)
{
v___x_2171_ = v___x_2168_;
goto v_reusejp_2170_;
}
else
{
lean_object* v_reuseFailAlloc_2172_; 
v_reuseFailAlloc_2172_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2172_, 0, v_a_2166_);
v___x_2171_ = v_reuseFailAlloc_2172_;
goto v_reusejp_2170_;
}
v_reusejp_2170_:
{
return v___x_2171_;
}
}
}
}
}
else
{
lean_dec(v_val_2144_);
goto v___jp_2132_;
}
}
else
{
lean_dec(v___x_2143_);
goto v___jp_2132_;
}
v___jp_2132_:
{
lean_object* v___x_2133_; uint8_t v___x_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2138_; lean_object* v___x_2139_; 
v___x_2133_ = lean_obj_once(&l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__1, &l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__1_once, _init_l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__1);
v___x_2134_ = 0;
v___x_2135_ = l_Lean_MessageData_ofConstName(v_constName_2126_, v___x_2134_);
v___x_2136_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2136_, 0, v___x_2133_);
lean_ctor_set(v___x_2136_, 1, v___x_2135_);
v___x_2137_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__1, &l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__1_once, _init_l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___closed__1);
v___x_2138_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2138_, 0, v___x_2136_);
lean_ctor_set(v___x_2138_, 1, v___x_2137_);
v___x_2139_ = l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0___redArg(v___x_2138_, v___y_2127_, v___y_2128_, v___y_2129_, v___y_2130_);
return v___x_2139_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1___boxed(lean_object* v_constName_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_, lean_object* v___y_2177_, lean_object* v___y_2178_, lean_object* v___y_2179_){
_start:
{
lean_object* v_res_2180_; 
v_res_2180_ = l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1(v_constName_2174_, v___y_2175_, v___y_2176_, v___y_2177_, v___y_2178_);
lean_dec(v___y_2178_);
lean_dec_ref(v___y_2177_);
lean_dec(v___y_2176_);
lean_dec_ref(v___y_2175_);
return v_res_2180_;
}
}
static lean_object* _init_l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0___closed__1(void){
_start:
{
lean_object* v___x_2182_; lean_object* v___x_2183_; 
v___x_2182_ = ((lean_object*)(l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0___closed__0));
v___x_2183_ = l_Lean_stringToMessageData(v___x_2182_);
return v___x_2183_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0(lean_object* v_constName_2184_, lean_object* v___y_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_){
_start:
{
lean_object* v___x_2190_; lean_object* v_env_2191_; lean_object* v___x_2192_; 
v___x_2190_ = lean_st_ref_get(v___y_2188_);
v_env_2191_ = lean_ctor_get(v___x_2190_, 0);
lean_inc_ref(v_env_2191_);
lean_dec(v___x_2190_);
lean_inc(v_constName_2184_);
v___x_2192_ = l_Lean_isInductiveCore_x3f(v_env_2191_, v_constName_2184_);
if (lean_obj_tag(v___x_2192_) == 0)
{
lean_object* v___x_2193_; uint8_t v___x_2194_; lean_object* v___x_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; 
v___x_2193_ = lean_obj_once(&l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__1, &l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__1_once, _init_l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0___closed__1);
v___x_2194_ = 0;
v___x_2195_ = l_Lean_MessageData_ofConstName(v_constName_2184_, v___x_2194_);
v___x_2196_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2196_, 0, v___x_2193_);
lean_ctor_set(v___x_2196_, 1, v___x_2195_);
v___x_2197_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0___closed__1, &l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0___closed__1_once, _init_l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0___closed__1);
v___x_2198_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2198_, 0, v___x_2196_);
lean_ctor_set(v___x_2198_, 1, v___x_2197_);
v___x_2199_ = l_Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0___redArg(v___x_2198_, v___y_2185_, v___y_2186_, v___y_2187_, v___y_2188_);
return v___x_2199_;
}
else
{
lean_object* v_val_2200_; lean_object* v___x_2202_; uint8_t v_isShared_2203_; uint8_t v_isSharedCheck_2207_; 
lean_dec(v_constName_2184_);
v_val_2200_ = lean_ctor_get(v___x_2192_, 0);
v_isSharedCheck_2207_ = !lean_is_exclusive(v___x_2192_);
if (v_isSharedCheck_2207_ == 0)
{
v___x_2202_ = v___x_2192_;
v_isShared_2203_ = v_isSharedCheck_2207_;
goto v_resetjp_2201_;
}
else
{
lean_inc(v_val_2200_);
lean_dec(v___x_2192_);
v___x_2202_ = lean_box(0);
v_isShared_2203_ = v_isSharedCheck_2207_;
goto v_resetjp_2201_;
}
v_resetjp_2201_:
{
lean_object* v___x_2205_; 
if (v_isShared_2203_ == 0)
{
lean_ctor_set_tag(v___x_2202_, 0);
v___x_2205_ = v___x_2202_;
goto v_reusejp_2204_;
}
else
{
lean_object* v_reuseFailAlloc_2206_; 
v_reuseFailAlloc_2206_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2206_, 0, v_val_2200_);
v___x_2205_ = v_reuseFailAlloc_2206_;
goto v_reusejp_2204_;
}
v_reusejp_2204_:
{
return v___x_2205_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0___boxed(lean_object* v_constName_2208_, lean_object* v___y_2209_, lean_object* v___y_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_, lean_object* v___y_2213_){
_start:
{
lean_object* v_res_2214_; 
v_res_2214_ = l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0(v_constName_2208_, v___y_2209_, v___y_2210_, v___y_2211_, v___y_2212_);
lean_dec(v___y_2212_);
lean_dec_ref(v___y_2211_);
lean_dec(v___y_2210_);
lean_dec_ref(v___y_2209_);
return v_res_2214_;
}
}
static lean_object* _init_l_Lean_mkCasesOnViaProjs_x3f___closed__0(void){
_start:
{
lean_object* v___x_2215_; lean_object* v___x_2216_; 
v___x_2215_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0);
v___x_2216_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2216_, 0, v___x_2215_);
return v___x_2216_;
}
}
static lean_object* _init_l_Lean_mkCasesOnViaProjs_x3f___closed__1(void){
_start:
{
lean_object* v___x_2217_; lean_object* v___x_2218_; lean_object* v___x_2219_; lean_object* v___x_2220_; 
v___x_2217_ = lean_box(1);
v___x_2218_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__4);
v___x_2219_ = lean_obj_once(&l_Lean_mkCasesOnViaProjs_x3f___closed__0, &l_Lean_mkCasesOnViaProjs_x3f___closed__0_once, _init_l_Lean_mkCasesOnViaProjs_x3f___closed__0);
v___x_2220_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2220_, 0, v___x_2219_);
lean_ctor_set(v___x_2220_, 1, v___x_2218_);
lean_ctor_set(v___x_2220_, 2, v___x_2217_);
return v___x_2220_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnViaProjs_x3f(lean_object* v_declName_2223_, lean_object* v_a_2224_, lean_object* v_a_2225_, lean_object* v_a_2226_, lean_object* v_a_2227_){
_start:
{
lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; 
v___x_2229_ = lean_box(0);
v___x_2230_ = l_Lean_instInhabitedExpr;
lean_inc(v_declName_2223_);
v___x_2231_ = l_Lean_isCasesOnViaProjs(v_declName_2223_, v_a_2224_, v_a_2225_, v_a_2226_, v_a_2227_);
if (lean_obj_tag(v___x_2231_) == 0)
{
lean_object* v_a_2232_; lean_object* v___x_2234_; uint8_t v_isShared_2235_; uint8_t v_isSharedCheck_2290_; 
v_a_2232_ = lean_ctor_get(v___x_2231_, 0);
v_isSharedCheck_2290_ = !lean_is_exclusive(v___x_2231_);
if (v_isSharedCheck_2290_ == 0)
{
v___x_2234_ = v___x_2231_;
v_isShared_2235_ = v_isSharedCheck_2290_;
goto v_resetjp_2233_;
}
else
{
lean_inc(v_a_2232_);
lean_dec(v___x_2231_);
v___x_2234_ = lean_box(0);
v_isShared_2235_ = v_isSharedCheck_2290_;
goto v_resetjp_2233_;
}
v_resetjp_2233_:
{
uint8_t v___x_2236_; 
v___x_2236_ = lean_unbox(v_a_2232_);
if (v___x_2236_ == 0)
{
lean_object* v___x_2237_; lean_object* v___x_2239_; 
lean_dec(v_a_2232_);
lean_dec(v_declName_2223_);
v___x_2237_ = lean_box(0);
if (v_isShared_2235_ == 0)
{
lean_ctor_set(v___x_2234_, 0, v___x_2237_);
v___x_2239_ = v___x_2234_;
goto v_reusejp_2238_;
}
else
{
lean_object* v_reuseFailAlloc_2240_; 
v_reuseFailAlloc_2240_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2240_, 0, v___x_2237_);
v___x_2239_ = v_reuseFailAlloc_2240_;
goto v_reusejp_2238_;
}
v_reusejp_2238_:
{
return v___x_2239_;
}
}
else
{
lean_object* v___x_2241_; 
lean_del_object(v___x_2234_);
lean_inc(v_declName_2223_);
v___x_2241_ = l_Lean_getConstInfoInduct___at___00Lean_mkCasesOnViaProjs_x3f_spec__0(v_declName_2223_, v_a_2224_, v_a_2225_, v_a_2226_, v_a_2227_);
if (lean_obj_tag(v___x_2241_) == 0)
{
lean_object* v_a_2242_; lean_object* v___x_2243_; lean_object* v___x_2244_; 
v_a_2242_ = lean_ctor_get(v___x_2241_, 0);
lean_inc(v_a_2242_);
lean_dec_ref_known(v___x_2241_, 1);
lean_inc(v_declName_2223_);
v___x_2243_ = l_Lean_mkRecName(v_declName_2223_);
v___x_2244_ = l_Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0(v___x_2243_, v_a_2224_, v_a_2225_, v_a_2226_, v_a_2227_);
if (lean_obj_tag(v___x_2244_) == 0)
{
lean_object* v_a_2245_; lean_object* v_numParams_2246_; lean_object* v_ctors_2247_; lean_object* v___x_2248_; lean_object* v___x_2249_; 
v_a_2245_ = lean_ctor_get(v___x_2244_, 0);
lean_inc(v_a_2245_);
lean_dec_ref_known(v___x_2244_, 1);
v_numParams_2246_ = lean_ctor_get(v_a_2242_, 1);
lean_inc(v_numParams_2246_);
v_ctors_2247_ = lean_ctor_get(v_a_2242_, 4);
lean_inc(v_ctors_2247_);
lean_dec(v_a_2242_);
v___x_2248_ = l_List_head_x21___redArg(v___x_2229_, v_ctors_2247_);
lean_dec(v_ctors_2247_);
v___x_2249_ = l_Lean_getConstInfoCtor___at___00Lean_mkCasesOnViaProjs_x3f_spec__1(v___x_2248_, v_a_2224_, v_a_2225_, v_a_2226_, v_a_2227_);
if (lean_obj_tag(v___x_2249_) == 0)
{
lean_object* v_a_2250_; lean_object* v___x_2251_; lean_object* v_toConstantVal_2252_; lean_object* v_levelParams_2253_; lean_object* v_type_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___f_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; lean_object* v___x_2260_; uint8_t v___x_2261_; lean_object* v___x_2262_; lean_object* v___x_2263_; lean_object* v___x_2264_; lean_object* v___x_2265_; 
v_a_2250_ = lean_ctor_get(v___x_2249_, 0);
lean_inc(v_a_2250_);
lean_dec_ref_known(v___x_2249_, 1);
v___x_2251_ = lean_unsigned_to_nat(0u);
v_toConstantVal_2252_ = lean_ctor_get(v_a_2245_, 0);
lean_inc_ref(v_toConstantVal_2252_);
lean_dec(v_a_2245_);
v_levelParams_2253_ = lean_ctor_get(v_toConstantVal_2252_, 1);
lean_inc(v_levelParams_2253_);
v_type_2254_ = lean_ctor_get(v_toConstantVal_2252_, 2);
lean_inc_ref(v_type_2254_);
lean_dec_ref(v_toConstantVal_2252_);
v___x_2255_ = lean_obj_once(&l_Lean_mkCasesOnViaProjs_x3f___closed__1, &l_Lean_mkCasesOnViaProjs_x3f___closed__1_once, _init_l_Lean_mkCasesOnViaProjs_x3f___closed__1);
v___x_2256_ = ((lean_object*)(l_Lean_mkCasesOnViaProjs_x3f___closed__2));
lean_inc(v_numParams_2246_);
v___f_2257_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnViaProjs_x3f___lam__1___boxed), 14, 7);
lean_closure_set(v___f_2257_, 0, v___x_2251_);
lean_closure_set(v___f_2257_, 1, v_numParams_2246_);
lean_closure_set(v___f_2257_, 2, v___x_2230_);
lean_closure_set(v___f_2257_, 3, v_a_2250_);
lean_closure_set(v___f_2257_, 4, v_declName_2223_);
lean_closure_set(v___f_2257_, 5, v_a_2232_);
lean_closure_set(v___f_2257_, 6, v_levelParams_2253_);
v___x_2258_ = lean_unsigned_to_nat(2u);
v___x_2259_ = lean_nat_add(v_numParams_2246_, v___x_2258_);
lean_dec(v_numParams_2246_);
v___x_2260_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2260_, 0, v___x_2259_);
v___x_2261_ = 0;
v___x_2262_ = lean_box(v___x_2261_);
v___x_2263_ = lean_box(v___x_2261_);
v___x_2264_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnViaProjs_x3f_spec__4___boxed), 11, 6);
lean_closure_set(v___x_2264_, 0, lean_box(0));
lean_closure_set(v___x_2264_, 1, v_type_2254_);
lean_closure_set(v___x_2264_, 2, v___x_2260_);
lean_closure_set(v___x_2264_, 3, v___f_2257_);
lean_closure_set(v___x_2264_, 4, v___x_2262_);
lean_closure_set(v___x_2264_, 5, v___x_2263_);
v___x_2265_ = l_Lean_Meta_withLCtx___at___00Lean_mkCasesOnViaProjs_x3f_spec__5___redArg(v___x_2255_, v___x_2256_, v___x_2264_, v_a_2224_, v_a_2225_, v_a_2226_, v_a_2227_);
return v___x_2265_;
}
else
{
lean_object* v_a_2266_; lean_object* v___x_2268_; uint8_t v_isShared_2269_; uint8_t v_isSharedCheck_2273_; 
lean_dec(v_numParams_2246_);
lean_dec(v_a_2245_);
lean_dec(v_a_2232_);
lean_dec(v_declName_2223_);
v_a_2266_ = lean_ctor_get(v___x_2249_, 0);
v_isSharedCheck_2273_ = !lean_is_exclusive(v___x_2249_);
if (v_isSharedCheck_2273_ == 0)
{
v___x_2268_ = v___x_2249_;
v_isShared_2269_ = v_isSharedCheck_2273_;
goto v_resetjp_2267_;
}
else
{
lean_inc(v_a_2266_);
lean_dec(v___x_2249_);
v___x_2268_ = lean_box(0);
v_isShared_2269_ = v_isSharedCheck_2273_;
goto v_resetjp_2267_;
}
v_resetjp_2267_:
{
lean_object* v___x_2271_; 
if (v_isShared_2269_ == 0)
{
v___x_2271_ = v___x_2268_;
goto v_reusejp_2270_;
}
else
{
lean_object* v_reuseFailAlloc_2272_; 
v_reuseFailAlloc_2272_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2272_, 0, v_a_2266_);
v___x_2271_ = v_reuseFailAlloc_2272_;
goto v_reusejp_2270_;
}
v_reusejp_2270_:
{
return v___x_2271_;
}
}
}
}
else
{
lean_object* v_a_2274_; lean_object* v___x_2276_; uint8_t v_isShared_2277_; uint8_t v_isSharedCheck_2281_; 
lean_dec(v_a_2242_);
lean_dec(v_a_2232_);
lean_dec(v_declName_2223_);
v_a_2274_ = lean_ctor_get(v___x_2244_, 0);
v_isSharedCheck_2281_ = !lean_is_exclusive(v___x_2244_);
if (v_isSharedCheck_2281_ == 0)
{
v___x_2276_ = v___x_2244_;
v_isShared_2277_ = v_isSharedCheck_2281_;
goto v_resetjp_2275_;
}
else
{
lean_inc(v_a_2274_);
lean_dec(v___x_2244_);
v___x_2276_ = lean_box(0);
v_isShared_2277_ = v_isSharedCheck_2281_;
goto v_resetjp_2275_;
}
v_resetjp_2275_:
{
lean_object* v___x_2279_; 
if (v_isShared_2277_ == 0)
{
v___x_2279_ = v___x_2276_;
goto v_reusejp_2278_;
}
else
{
lean_object* v_reuseFailAlloc_2280_; 
v_reuseFailAlloc_2280_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2280_, 0, v_a_2274_);
v___x_2279_ = v_reuseFailAlloc_2280_;
goto v_reusejp_2278_;
}
v_reusejp_2278_:
{
return v___x_2279_;
}
}
}
}
else
{
lean_object* v_a_2282_; lean_object* v___x_2284_; uint8_t v_isShared_2285_; uint8_t v_isSharedCheck_2289_; 
lean_dec(v_a_2232_);
lean_dec(v_declName_2223_);
v_a_2282_ = lean_ctor_get(v___x_2241_, 0);
v_isSharedCheck_2289_ = !lean_is_exclusive(v___x_2241_);
if (v_isSharedCheck_2289_ == 0)
{
v___x_2284_ = v___x_2241_;
v_isShared_2285_ = v_isSharedCheck_2289_;
goto v_resetjp_2283_;
}
else
{
lean_inc(v_a_2282_);
lean_dec(v___x_2241_);
v___x_2284_ = lean_box(0);
v_isShared_2285_ = v_isSharedCheck_2289_;
goto v_resetjp_2283_;
}
v_resetjp_2283_:
{
lean_object* v___x_2287_; 
if (v_isShared_2285_ == 0)
{
v___x_2287_ = v___x_2284_;
goto v_reusejp_2286_;
}
else
{
lean_object* v_reuseFailAlloc_2288_; 
v_reuseFailAlloc_2288_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2288_, 0, v_a_2282_);
v___x_2287_ = v_reuseFailAlloc_2288_;
goto v_reusejp_2286_;
}
v_reusejp_2286_:
{
return v___x_2287_;
}
}
}
}
}
}
else
{
lean_object* v_a_2291_; lean_object* v___x_2293_; uint8_t v_isShared_2294_; uint8_t v_isSharedCheck_2298_; 
lean_dec(v_declName_2223_);
v_a_2291_ = lean_ctor_get(v___x_2231_, 0);
v_isSharedCheck_2298_ = !lean_is_exclusive(v___x_2231_);
if (v_isSharedCheck_2298_ == 0)
{
v___x_2293_ = v___x_2231_;
v_isShared_2294_ = v_isSharedCheck_2298_;
goto v_resetjp_2292_;
}
else
{
lean_inc(v_a_2291_);
lean_dec(v___x_2231_);
v___x_2293_ = lean_box(0);
v_isShared_2294_ = v_isSharedCheck_2298_;
goto v_resetjp_2292_;
}
v_resetjp_2292_:
{
lean_object* v___x_2296_; 
if (v_isShared_2294_ == 0)
{
v___x_2296_ = v___x_2293_;
goto v_reusejp_2295_;
}
else
{
lean_object* v_reuseFailAlloc_2297_; 
v_reuseFailAlloc_2297_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2297_, 0, v_a_2291_);
v___x_2296_ = v_reuseFailAlloc_2297_;
goto v_reusejp_2295_;
}
v_reusejp_2295_:
{
return v___x_2296_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnViaProjs_x3f___boxed(lean_object* v_declName_2299_, lean_object* v_a_2300_, lean_object* v_a_2301_, lean_object* v_a_2302_, lean_object* v_a_2303_, lean_object* v_a_2304_){
_start:
{
lean_object* v_res_2305_; 
v_res_2305_ = l_Lean_mkCasesOnViaProjs_x3f(v_declName_2299_, v_a_2300_, v_a_2301_, v_a_2302_, v_a_2303_);
lean_dec(v_a_2303_);
lean_dec_ref(v_a_2302_);
lean_dec(v_a_2301_);
lean_dec_ref(v_a_2300_);
return v_res_2305_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_2306_; lean_object* v___x_2307_; 
v___x_2306_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0);
v___x_2307_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2307_, 0, v___x_2306_);
return v___x_2307_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___redArg(){
_start:
{
lean_object* v___x_2309_; 
v___x_2309_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___redArg___closed__0);
return v___x_2309_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___redArg___boxed(lean_object* v___dummy_2310_){
_start:
{
lean_object* v_res_2311_; 
v_res_2311_ = l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___redArg();
return v_res_2311_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___closed__0(void){
_start:
{
lean_object* v___x_2312_; 
v___x_2312_ = l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___redArg();
return v___x_2312_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2(lean_object* v_00_u03b2_2313_){
_start:
{
lean_object* v___x_2314_; 
v___x_2314_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___closed__0);
return v___x_2314_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; 
v___x_2315_ = lean_unsigned_to_nat(32u);
v___x_2316_ = lean_mk_empty_array_with_capacity(v___x_2315_);
v___x_2317_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2317_, 0, v___x_2316_);
return v___x_2317_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg___closed__1(void){
_start:
{
size_t v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; 
v___x_2318_ = ((size_t)5ULL);
v___x_2319_ = lean_unsigned_to_nat(0u);
v___x_2320_ = lean_unsigned_to_nat(32u);
v___x_2321_ = lean_mk_empty_array_with_capacity(v___x_2320_);
v___x_2322_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg___closed__0);
v___x_2323_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2323_, 0, v___x_2322_);
lean_ctor_set(v___x_2323_, 1, v___x_2321_);
lean_ctor_set(v___x_2323_, 2, v___x_2319_);
lean_ctor_set(v___x_2323_, 3, v___x_2319_);
lean_ctor_set_usize(v___x_2323_, 4, v___x_2318_);
return v___x_2323_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg(lean_object* v___y_2324_){
_start:
{
lean_object* v___x_2326_; lean_object* v_traceState_2327_; lean_object* v_traces_2328_; lean_object* v___x_2329_; lean_object* v_traceState_2330_; lean_object* v_env_2331_; lean_object* v_nextMacroScope_2332_; lean_object* v_ngen_2333_; lean_object* v_auxDeclNGen_2334_; lean_object* v_cache_2335_; lean_object* v_recordedDeps_2336_; lean_object* v_messages_2337_; lean_object* v_infoState_2338_; lean_object* v_snapshotTasks_2339_; lean_object* v___x_2341_; uint8_t v_isShared_2342_; uint8_t v_isSharedCheck_2358_; 
v___x_2326_ = lean_st_ref_get(v___y_2324_);
v_traceState_2327_ = lean_ctor_get(v___x_2326_, 4);
lean_inc_ref(v_traceState_2327_);
lean_dec(v___x_2326_);
v_traces_2328_ = lean_ctor_get(v_traceState_2327_, 0);
lean_inc_ref(v_traces_2328_);
lean_dec_ref(v_traceState_2327_);
v___x_2329_ = lean_st_ref_take(v___y_2324_);
v_traceState_2330_ = lean_ctor_get(v___x_2329_, 4);
v_env_2331_ = lean_ctor_get(v___x_2329_, 0);
v_nextMacroScope_2332_ = lean_ctor_get(v___x_2329_, 1);
v_ngen_2333_ = lean_ctor_get(v___x_2329_, 2);
v_auxDeclNGen_2334_ = lean_ctor_get(v___x_2329_, 3);
v_cache_2335_ = lean_ctor_get(v___x_2329_, 5);
v_recordedDeps_2336_ = lean_ctor_get(v___x_2329_, 6);
v_messages_2337_ = lean_ctor_get(v___x_2329_, 7);
v_infoState_2338_ = lean_ctor_get(v___x_2329_, 8);
v_snapshotTasks_2339_ = lean_ctor_get(v___x_2329_, 9);
v_isSharedCheck_2358_ = !lean_is_exclusive(v___x_2329_);
if (v_isSharedCheck_2358_ == 0)
{
v___x_2341_ = v___x_2329_;
v_isShared_2342_ = v_isSharedCheck_2358_;
goto v_resetjp_2340_;
}
else
{
lean_inc(v_snapshotTasks_2339_);
lean_inc(v_infoState_2338_);
lean_inc(v_messages_2337_);
lean_inc(v_recordedDeps_2336_);
lean_inc(v_cache_2335_);
lean_inc(v_traceState_2330_);
lean_inc(v_auxDeclNGen_2334_);
lean_inc(v_ngen_2333_);
lean_inc(v_nextMacroScope_2332_);
lean_inc(v_env_2331_);
lean_dec(v___x_2329_);
v___x_2341_ = lean_box(0);
v_isShared_2342_ = v_isSharedCheck_2358_;
goto v_resetjp_2340_;
}
v_resetjp_2340_:
{
uint64_t v_tid_2343_; lean_object* v___x_2345_; uint8_t v_isShared_2346_; uint8_t v_isSharedCheck_2356_; 
v_tid_2343_ = lean_ctor_get_uint64(v_traceState_2330_, sizeof(void*)*1);
v_isSharedCheck_2356_ = !lean_is_exclusive(v_traceState_2330_);
if (v_isSharedCheck_2356_ == 0)
{
lean_object* v_unused_2357_; 
v_unused_2357_ = lean_ctor_get(v_traceState_2330_, 0);
lean_dec(v_unused_2357_);
v___x_2345_ = v_traceState_2330_;
v_isShared_2346_ = v_isSharedCheck_2356_;
goto v_resetjp_2344_;
}
else
{
lean_dec(v_traceState_2330_);
v___x_2345_ = lean_box(0);
v_isShared_2346_ = v_isSharedCheck_2356_;
goto v_resetjp_2344_;
}
v_resetjp_2344_:
{
lean_object* v___x_2347_; lean_object* v___x_2349_; 
v___x_2347_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg___closed__1);
if (v_isShared_2346_ == 0)
{
lean_ctor_set(v___x_2345_, 0, v___x_2347_);
v___x_2349_ = v___x_2345_;
goto v_reusejp_2348_;
}
else
{
lean_object* v_reuseFailAlloc_2355_; 
v_reuseFailAlloc_2355_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2355_, 0, v___x_2347_);
lean_ctor_set_uint64(v_reuseFailAlloc_2355_, sizeof(void*)*1, v_tid_2343_);
v___x_2349_ = v_reuseFailAlloc_2355_;
goto v_reusejp_2348_;
}
v_reusejp_2348_:
{
lean_object* v___x_2351_; 
if (v_isShared_2342_ == 0)
{
lean_ctor_set(v___x_2341_, 4, v___x_2349_);
v___x_2351_ = v___x_2341_;
goto v_reusejp_2350_;
}
else
{
lean_object* v_reuseFailAlloc_2354_; 
v_reuseFailAlloc_2354_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2354_, 0, v_env_2331_);
lean_ctor_set(v_reuseFailAlloc_2354_, 1, v_nextMacroScope_2332_);
lean_ctor_set(v_reuseFailAlloc_2354_, 2, v_ngen_2333_);
lean_ctor_set(v_reuseFailAlloc_2354_, 3, v_auxDeclNGen_2334_);
lean_ctor_set(v_reuseFailAlloc_2354_, 4, v___x_2349_);
lean_ctor_set(v_reuseFailAlloc_2354_, 5, v_cache_2335_);
lean_ctor_set(v_reuseFailAlloc_2354_, 6, v_recordedDeps_2336_);
lean_ctor_set(v_reuseFailAlloc_2354_, 7, v_messages_2337_);
lean_ctor_set(v_reuseFailAlloc_2354_, 8, v_infoState_2338_);
lean_ctor_set(v_reuseFailAlloc_2354_, 9, v_snapshotTasks_2339_);
v___x_2351_ = v_reuseFailAlloc_2354_;
goto v_reusejp_2350_;
}
v_reusejp_2350_:
{
lean_object* v___x_2352_; lean_object* v___x_2353_; 
v___x_2352_ = lean_st_ref_put(v___y_2324_, v___x_2351_);
v___x_2353_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2353_, 0, v_traces_2328_);
return v___x_2353_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg___boxed(lean_object* v___y_2359_, lean_object* v___y_2360_){
_start:
{
lean_object* v_res_2361_; 
v_res_2361_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg(v___y_2359_);
lean_dec(v___y_2359_);
return v_res_2361_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3(lean_object* v___y_2362_, lean_object* v___y_2363_, lean_object* v___y_2364_, lean_object* v___y_2365_){
_start:
{
lean_object* v___x_2367_; 
v___x_2367_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg(v___y_2365_);
return v___x_2367_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___boxed(lean_object* v___y_2368_, lean_object* v___y_2369_, lean_object* v___y_2370_, lean_object* v___y_2371_, lean_object* v___y_2372_){
_start:
{
lean_object* v_res_2373_; 
v_res_2373_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3(v___y_2368_, v___y_2369_, v___y_2370_, v___y_2371_);
lean_dec(v___y_2371_);
lean_dec_ref(v___y_2370_);
lean_dec(v___y_2369_);
lean_dec_ref(v___y_2368_);
return v_res_2373_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_mkCasesOn_spec__4(lean_object* v_opts_2374_, lean_object* v_opt_2375_){
_start:
{
lean_object* v_name_2376_; lean_object* v_defValue_2377_; lean_object* v_map_2378_; lean_object* v___x_2379_; 
v_name_2376_ = lean_ctor_get(v_opt_2375_, 0);
v_defValue_2377_ = lean_ctor_get(v_opt_2375_, 1);
v_map_2378_ = lean_ctor_get(v_opts_2374_, 0);
v___x_2379_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2378_, v_name_2376_);
if (lean_obj_tag(v___x_2379_) == 0)
{
uint8_t v___x_2380_; 
v___x_2380_ = lean_unbox(v_defValue_2377_);
return v___x_2380_;
}
else
{
lean_object* v_val_2381_; 
v_val_2381_ = lean_ctor_get(v___x_2379_, 0);
lean_inc(v_val_2381_);
lean_dec_ref_known(v___x_2379_, 1);
if (lean_obj_tag(v_val_2381_) == 1)
{
uint8_t v_v_2382_; 
v_v_2382_ = lean_ctor_get_uint8(v_val_2381_, 0);
lean_dec_ref_known(v_val_2381_, 0);
return v_v_2382_;
}
else
{
uint8_t v___x_2383_; 
lean_dec(v_val_2381_);
v___x_2383_ = lean_unbox(v_defValue_2377_);
return v___x_2383_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_mkCasesOn_spec__4___boxed(lean_object* v_opts_2384_, lean_object* v_opt_2385_){
_start:
{
uint8_t v_res_2386_; lean_object* v_r_2387_; 
v_res_2386_ = l_Lean_Option_get___at___00Lean_mkCasesOn_spec__4(v_opts_2384_, v_opt_2385_);
lean_dec_ref(v_opt_2385_);
lean_dec_ref(v_opts_2384_);
v_r_2387_ = lean_box(v_res_2386_);
return v_r_2387_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOn___lam__0(lean_object* v_declName_2388_, lean_object* v_x_2389_, lean_object* v___y_2390_, lean_object* v___y_2391_, lean_object* v___y_2392_, lean_object* v___y_2393_){
_start:
{
lean_object* v___x_2395_; lean_object* v___x_2396_; 
v___x_2395_ = l_Lean_MessageData_ofName(v_declName_2388_);
v___x_2396_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2396_, 0, v___x_2395_);
return v___x_2396_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOn___lam__0___boxed(lean_object* v_declName_2397_, lean_object* v_x_2398_, lean_object* v___y_2399_, lean_object* v___y_2400_, lean_object* v___y_2401_, lean_object* v___y_2402_, lean_object* v___y_2403_){
_start:
{
lean_object* v_res_2404_; 
v_res_2404_ = l_Lean_mkCasesOn___lam__0(v_declName_2397_, v_x_2398_, v___y_2399_, v___y_2400_, v___y_2401_, v___y_2402_);
lean_dec(v___y_2402_);
lean_dec_ref(v___y_2401_);
lean_dec(v___y_2400_);
lean_dec_ref(v___y_2399_);
lean_dec_ref(v_x_2398_);
return v_res_2404_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_2405_; lean_object* v___x_2406_; 
v___x_2405_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0);
v___x_2406_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2406_, 0, v___x_2405_);
return v___x_2406_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1_spec__2___redArg(){
_start:
{
lean_object* v___x_2408_; 
v___x_2408_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1_spec__2___redArg___closed__0);
return v___x_2408_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1_spec__2___redArg___boxed(lean_object* v___dummy_2409_){
_start:
{
lean_object* v_res_2410_; 
v_res_2410_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1_spec__2___redArg();
return v_res_2410_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_2411_; lean_object* v___x_2412_; 
v___x_2411_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isCasesOnViaProjs_spec__0_spec__0_spec__1_spec__3_spec__4_spec__5___redArg___closed__0);
v___x_2412_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2412_, 0, v___x_2411_);
return v___x_2412_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_2413_; lean_object* v___x_2414_; 
v___x_2413_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__0);
v___x_2414_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2414_, 0, v___x_2413_);
lean_ctor_set(v___x_2414_, 1, v___x_2413_);
return v___x_2414_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_2415_; 
v___x_2415_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1_spec__2___redArg();
return v___x_2415_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_2416_; lean_object* v___x_2417_; 
v___x_2416_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__0);
v___x_2417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2417_, 0, v___x_2416_);
lean_ctor_set(v___x_2417_, 1, v___x_2416_);
return v___x_2417_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_2418_; lean_object* v___x_2419_; lean_object* v___x_2420_; 
v___x_2418_ = lean_unsigned_to_nat(0u);
v___x_2419_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__0);
v___x_2420_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2420_, 0, v___x_2419_);
lean_ctor_set(v___x_2420_, 1, v___x_2419_);
lean_ctor_set(v___x_2420_, 2, v___x_2418_);
return v___x_2420_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__5(void){
_start:
{
lean_object* v___x_2421_; lean_object* v___x_2422_; 
v___x_2421_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___closed__0);
v___x_2422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2422_, 0, v___x_2421_);
lean_ctor_set(v___x_2422_, 1, v___x_2421_);
return v___x_2422_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6(void){
_start:
{
lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; lean_object* v___x_2426_; lean_object* v___x_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; 
v___x_2423_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOn_spec__2___closed__0);
v___x_2424_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__5, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__5_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__5);
v___x_2425_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__4, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__4_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__4);
v___x_2426_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__3, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__3_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__3);
v___x_2427_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__0);
v___x_2428_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__2);
v___x_2429_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_2429_, 0, v___x_2428_);
lean_ctor_set(v___x_2429_, 1, v___x_2427_);
lean_ctor_set(v___x_2429_, 2, v___x_2426_);
lean_ctor_set(v___x_2429_, 3, v___x_2427_);
lean_ctor_set(v___x_2429_, 4, v___x_2427_);
lean_ctor_set(v___x_2429_, 5, v___x_2427_);
lean_ctor_set(v___x_2429_, 6, v___x_2425_);
lean_ctor_set(v___x_2429_, 7, v___x_2424_);
lean_ctor_set(v___x_2429_, 8, v___x_2423_);
return v___x_2429_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg(lean_object* v_declName_2430_, uint8_t v_s_2431_, lean_object* v___y_2432_, lean_object* v___y_2433_){
_start:
{
lean_object* v___x_2435_; lean_object* v_env_2436_; lean_object* v_nextMacroScope_2437_; lean_object* v_ngen_2438_; lean_object* v_auxDeclNGen_2439_; lean_object* v_traceState_2440_; lean_object* v_recordedDeps_2441_; lean_object* v_messages_2442_; lean_object* v_infoState_2443_; lean_object* v_snapshotTasks_2444_; lean_object* v___x_2446_; uint8_t v_isShared_2447_; uint8_t v_isSharedCheck_2473_; 
v___x_2435_ = lean_st_ref_take(v___y_2433_);
v_env_2436_ = lean_ctor_get(v___x_2435_, 0);
v_nextMacroScope_2437_ = lean_ctor_get(v___x_2435_, 1);
v_ngen_2438_ = lean_ctor_get(v___x_2435_, 2);
v_auxDeclNGen_2439_ = lean_ctor_get(v___x_2435_, 3);
v_traceState_2440_ = lean_ctor_get(v___x_2435_, 4);
v_recordedDeps_2441_ = lean_ctor_get(v___x_2435_, 6);
v_messages_2442_ = lean_ctor_get(v___x_2435_, 7);
v_infoState_2443_ = lean_ctor_get(v___x_2435_, 8);
v_snapshotTasks_2444_ = lean_ctor_get(v___x_2435_, 9);
v_isSharedCheck_2473_ = !lean_is_exclusive(v___x_2435_);
if (v_isSharedCheck_2473_ == 0)
{
lean_object* v_unused_2474_; 
v_unused_2474_ = lean_ctor_get(v___x_2435_, 5);
lean_dec(v_unused_2474_);
v___x_2446_ = v___x_2435_;
v_isShared_2447_ = v_isSharedCheck_2473_;
goto v_resetjp_2445_;
}
else
{
lean_inc(v_snapshotTasks_2444_);
lean_inc(v_infoState_2443_);
lean_inc(v_messages_2442_);
lean_inc(v_recordedDeps_2441_);
lean_inc(v_traceState_2440_);
lean_inc(v_auxDeclNGen_2439_);
lean_inc(v_ngen_2438_);
lean_inc(v_nextMacroScope_2437_);
lean_inc(v_env_2436_);
lean_dec(v___x_2435_);
v___x_2446_ = lean_box(0);
v_isShared_2447_ = v_isSharedCheck_2473_;
goto v_resetjp_2445_;
}
v_resetjp_2445_:
{
uint8_t v___x_2448_; lean_object* v___x_2449_; lean_object* v___x_2450_; lean_object* v___x_2451_; lean_object* v___x_2453_; 
v___x_2448_ = 0;
v___x_2449_ = lean_box(0);
v___x_2450_ = l___private_Lean_ReducibilityAttrs_0__Lean_setReducibilityStatusCore(v_env_2436_, v_declName_2430_, v_s_2431_, v___x_2448_, v___x_2449_);
v___x_2451_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1);
if (v_isShared_2447_ == 0)
{
lean_ctor_set(v___x_2446_, 5, v___x_2451_);
lean_ctor_set(v___x_2446_, 0, v___x_2450_);
v___x_2453_ = v___x_2446_;
goto v_reusejp_2452_;
}
else
{
lean_object* v_reuseFailAlloc_2472_; 
v_reuseFailAlloc_2472_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2472_, 0, v___x_2450_);
lean_ctor_set(v_reuseFailAlloc_2472_, 1, v_nextMacroScope_2437_);
lean_ctor_set(v_reuseFailAlloc_2472_, 2, v_ngen_2438_);
lean_ctor_set(v_reuseFailAlloc_2472_, 3, v_auxDeclNGen_2439_);
lean_ctor_set(v_reuseFailAlloc_2472_, 4, v_traceState_2440_);
lean_ctor_set(v_reuseFailAlloc_2472_, 5, v___x_2451_);
lean_ctor_set(v_reuseFailAlloc_2472_, 6, v_recordedDeps_2441_);
lean_ctor_set(v_reuseFailAlloc_2472_, 7, v_messages_2442_);
lean_ctor_set(v_reuseFailAlloc_2472_, 8, v_infoState_2443_);
lean_ctor_set(v_reuseFailAlloc_2472_, 9, v_snapshotTasks_2444_);
v___x_2453_ = v_reuseFailAlloc_2472_;
goto v_reusejp_2452_;
}
v_reusejp_2452_:
{
lean_object* v___x_2454_; lean_object* v___x_2455_; lean_object* v_mctx_2456_; lean_object* v_zetaDeltaFVarIds_2457_; lean_object* v_postponed_2458_; lean_object* v_diag_2459_; lean_object* v___x_2461_; uint8_t v_isShared_2462_; uint8_t v_isSharedCheck_2470_; 
v___x_2454_ = lean_st_ref_put(v___y_2433_, v___x_2453_);
v___x_2455_ = lean_st_ref_take(v___y_2432_);
v_mctx_2456_ = lean_ctor_get(v___x_2455_, 0);
v_zetaDeltaFVarIds_2457_ = lean_ctor_get(v___x_2455_, 2);
v_postponed_2458_ = lean_ctor_get(v___x_2455_, 3);
v_diag_2459_ = lean_ctor_get(v___x_2455_, 4);
v_isSharedCheck_2470_ = !lean_is_exclusive(v___x_2455_);
if (v_isSharedCheck_2470_ == 0)
{
lean_object* v_unused_2471_; 
v_unused_2471_ = lean_ctor_get(v___x_2455_, 1);
lean_dec(v_unused_2471_);
v___x_2461_ = v___x_2455_;
v_isShared_2462_ = v_isSharedCheck_2470_;
goto v_resetjp_2460_;
}
else
{
lean_inc(v_diag_2459_);
lean_inc(v_postponed_2458_);
lean_inc(v_zetaDeltaFVarIds_2457_);
lean_inc(v_mctx_2456_);
lean_dec(v___x_2455_);
v___x_2461_ = lean_box(0);
v_isShared_2462_ = v_isSharedCheck_2470_;
goto v_resetjp_2460_;
}
v_resetjp_2460_:
{
lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2466_; 
v___x_2463_ = lean_box(0);
v___x_2464_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6);
if (v_isShared_2462_ == 0)
{
lean_ctor_set(v___x_2461_, 1, v___x_2464_);
v___x_2466_ = v___x_2461_;
goto v_reusejp_2465_;
}
else
{
lean_object* v_reuseFailAlloc_2469_; 
v_reuseFailAlloc_2469_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2469_, 0, v_mctx_2456_);
lean_ctor_set(v_reuseFailAlloc_2469_, 1, v___x_2464_);
lean_ctor_set(v_reuseFailAlloc_2469_, 2, v_zetaDeltaFVarIds_2457_);
lean_ctor_set(v_reuseFailAlloc_2469_, 3, v_postponed_2458_);
lean_ctor_set(v_reuseFailAlloc_2469_, 4, v_diag_2459_);
v___x_2466_ = v_reuseFailAlloc_2469_;
goto v_reusejp_2465_;
}
v_reusejp_2465_:
{
lean_object* v___x_2467_; lean_object* v___x_2468_; 
v___x_2467_ = lean_st_ref_put(v___y_2432_, v___x_2466_);
v___x_2468_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2468_, 0, v___x_2463_);
return v___x_2468_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___boxed(lean_object* v_declName_2475_, lean_object* v_s_2476_, lean_object* v___y_2477_, lean_object* v___y_2478_, lean_object* v___y_2479_){
_start:
{
uint8_t v_s_boxed_2480_; lean_object* v_res_2481_; 
v_s_boxed_2480_ = lean_unbox(v_s_2476_);
v_res_2481_ = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg(v_declName_2475_, v_s_boxed_2480_, v___y_2477_, v___y_2478_);
lean_dec(v___y_2478_);
lean_dec(v___y_2477_);
return v_res_2481_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0(lean_object* v_declName_2482_, lean_object* v___y_2483_, lean_object* v___y_2484_, lean_object* v___y_2485_, lean_object* v___y_2486_){
_start:
{
uint8_t v___x_2488_; lean_object* v___x_2489_; 
v___x_2488_ = 0;
v___x_2489_ = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg(v_declName_2482_, v___x_2488_, v___y_2484_, v___y_2486_);
return v___x_2489_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0___boxed(lean_object* v_declName_2490_, lean_object* v___y_2491_, lean_object* v___y_2492_, lean_object* v___y_2493_, lean_object* v___y_2494_, lean_object* v___y_2495_){
_start:
{
lean_object* v_res_2496_; 
v_res_2496_ = l_Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0(v_declName_2490_, v___y_2491_, v___y_2492_, v___y_2493_, v___y_2494_);
lean_dec(v___y_2494_);
lean_dec_ref(v___y_2493_);
lean_dec(v___y_2492_);
lean_dec_ref(v___y_2491_);
return v_res_2496_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOn___lam__1(lean_object* v_name_2497_, lean_object* v_decl_2498_, lean_object* v___y_2499_, lean_object* v___y_2500_, lean_object* v___y_2501_, lean_object* v___y_2502_){
_start:
{
lean_object* v___x_2504_; uint8_t v___x_2505_; lean_object* v___x_2506_; 
v___x_2504_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2504_, 0, v_decl_2498_);
v___x_2505_ = 0;
v___x_2506_ = l_Lean_addDecl(v___x_2504_, v___x_2505_, v___y_2501_, v___y_2502_);
if (lean_obj_tag(v___x_2506_) == 0)
{
lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v_env_2509_; lean_object* v_nextMacroScope_2510_; lean_object* v_ngen_2511_; lean_object* v_auxDeclNGen_2512_; lean_object* v_traceState_2513_; lean_object* v_recordedDeps_2514_; lean_object* v_messages_2515_; lean_object* v_infoState_2516_; lean_object* v_snapshotTasks_2517_; lean_object* v___x_2519_; uint8_t v_isShared_2520_; uint8_t v_isSharedCheck_2543_; 
lean_dec_ref_known(v___x_2506_, 1);
lean_inc(v_name_2497_);
v___x_2507_ = l_Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0(v_name_2497_, v___y_2499_, v___y_2500_, v___y_2501_, v___y_2502_);
lean_dec_ref(v___x_2507_);
v___x_2508_ = lean_st_ref_take(v___y_2502_);
v_env_2509_ = lean_ctor_get(v___x_2508_, 0);
v_nextMacroScope_2510_ = lean_ctor_get(v___x_2508_, 1);
v_ngen_2511_ = lean_ctor_get(v___x_2508_, 2);
v_auxDeclNGen_2512_ = lean_ctor_get(v___x_2508_, 3);
v_traceState_2513_ = lean_ctor_get(v___x_2508_, 4);
v_recordedDeps_2514_ = lean_ctor_get(v___x_2508_, 6);
v_messages_2515_ = lean_ctor_get(v___x_2508_, 7);
v_infoState_2516_ = lean_ctor_get(v___x_2508_, 8);
v_snapshotTasks_2517_ = lean_ctor_get(v___x_2508_, 9);
v_isSharedCheck_2543_ = !lean_is_exclusive(v___x_2508_);
if (v_isSharedCheck_2543_ == 0)
{
lean_object* v_unused_2544_; 
v_unused_2544_ = lean_ctor_get(v___x_2508_, 5);
lean_dec(v_unused_2544_);
v___x_2519_ = v___x_2508_;
v_isShared_2520_ = v_isSharedCheck_2543_;
goto v_resetjp_2518_;
}
else
{
lean_inc(v_snapshotTasks_2517_);
lean_inc(v_infoState_2516_);
lean_inc(v_messages_2515_);
lean_inc(v_recordedDeps_2514_);
lean_inc(v_traceState_2513_);
lean_inc(v_auxDeclNGen_2512_);
lean_inc(v_ngen_2511_);
lean_inc(v_nextMacroScope_2510_);
lean_inc(v_env_2509_);
lean_dec(v___x_2508_);
v___x_2519_ = lean_box(0);
v_isShared_2520_ = v_isSharedCheck_2543_;
goto v_resetjp_2518_;
}
v_resetjp_2518_:
{
lean_object* v___x_2521_; lean_object* v___x_2522_; lean_object* v___x_2524_; 
lean_inc(v_name_2497_);
v___x_2521_ = l_Lean_markAuxRecursor(v_env_2509_, v_name_2497_);
v___x_2522_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1);
if (v_isShared_2520_ == 0)
{
lean_ctor_set(v___x_2519_, 5, v___x_2522_);
lean_ctor_set(v___x_2519_, 0, v___x_2521_);
v___x_2524_ = v___x_2519_;
goto v_reusejp_2523_;
}
else
{
lean_object* v_reuseFailAlloc_2542_; 
v_reuseFailAlloc_2542_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2542_, 0, v___x_2521_);
lean_ctor_set(v_reuseFailAlloc_2542_, 1, v_nextMacroScope_2510_);
lean_ctor_set(v_reuseFailAlloc_2542_, 2, v_ngen_2511_);
lean_ctor_set(v_reuseFailAlloc_2542_, 3, v_auxDeclNGen_2512_);
lean_ctor_set(v_reuseFailAlloc_2542_, 4, v_traceState_2513_);
lean_ctor_set(v_reuseFailAlloc_2542_, 5, v___x_2522_);
lean_ctor_set(v_reuseFailAlloc_2542_, 6, v_recordedDeps_2514_);
lean_ctor_set(v_reuseFailAlloc_2542_, 7, v_messages_2515_);
lean_ctor_set(v_reuseFailAlloc_2542_, 8, v_infoState_2516_);
lean_ctor_set(v_reuseFailAlloc_2542_, 9, v_snapshotTasks_2517_);
v___x_2524_ = v_reuseFailAlloc_2542_;
goto v_reusejp_2523_;
}
v_reusejp_2523_:
{
lean_object* v___x_2525_; lean_object* v___x_2526_; lean_object* v_mctx_2527_; lean_object* v_zetaDeltaFVarIds_2528_; lean_object* v_postponed_2529_; lean_object* v_diag_2530_; lean_object* v___x_2532_; uint8_t v_isShared_2533_; uint8_t v_isSharedCheck_2540_; 
v___x_2525_ = lean_st_ref_put(v___y_2502_, v___x_2524_);
v___x_2526_ = lean_st_ref_take(v___y_2500_);
v_mctx_2527_ = lean_ctor_get(v___x_2526_, 0);
v_zetaDeltaFVarIds_2528_ = lean_ctor_get(v___x_2526_, 2);
v_postponed_2529_ = lean_ctor_get(v___x_2526_, 3);
v_diag_2530_ = lean_ctor_get(v___x_2526_, 4);
v_isSharedCheck_2540_ = !lean_is_exclusive(v___x_2526_);
if (v_isSharedCheck_2540_ == 0)
{
lean_object* v_unused_2541_; 
v_unused_2541_ = lean_ctor_get(v___x_2526_, 1);
lean_dec(v_unused_2541_);
v___x_2532_ = v___x_2526_;
v_isShared_2533_ = v_isSharedCheck_2540_;
goto v_resetjp_2531_;
}
else
{
lean_inc(v_diag_2530_);
lean_inc(v_postponed_2529_);
lean_inc(v_zetaDeltaFVarIds_2528_);
lean_inc(v_mctx_2527_);
lean_dec(v___x_2526_);
v___x_2532_ = lean_box(0);
v_isShared_2533_ = v_isSharedCheck_2540_;
goto v_resetjp_2531_;
}
v_resetjp_2531_:
{
lean_object* v___x_2534_; lean_object* v___x_2536_; 
v___x_2534_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6);
if (v_isShared_2533_ == 0)
{
lean_ctor_set(v___x_2532_, 1, v___x_2534_);
v___x_2536_ = v___x_2532_;
goto v_reusejp_2535_;
}
else
{
lean_object* v_reuseFailAlloc_2539_; 
v_reuseFailAlloc_2539_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2539_, 0, v_mctx_2527_);
lean_ctor_set(v_reuseFailAlloc_2539_, 1, v___x_2534_);
lean_ctor_set(v_reuseFailAlloc_2539_, 2, v_zetaDeltaFVarIds_2528_);
lean_ctor_set(v_reuseFailAlloc_2539_, 3, v_postponed_2529_);
lean_ctor_set(v_reuseFailAlloc_2539_, 4, v_diag_2530_);
v___x_2536_ = v_reuseFailAlloc_2539_;
goto v_reusejp_2535_;
}
v_reusejp_2535_:
{
lean_object* v___x_2537_; lean_object* v___x_2538_; 
v___x_2537_ = lean_st_ref_put(v___y_2500_, v___x_2536_);
v___x_2538_ = l_Lean_enableRealizationsForConst(v_name_2497_, v___y_2501_, v___y_2502_);
return v___x_2538_;
}
}
}
}
}
else
{
lean_dec(v_name_2497_);
return v___x_2506_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOn___lam__1___boxed(lean_object* v_name_2545_, lean_object* v_decl_2546_, lean_object* v___y_2547_, lean_object* v___y_2548_, lean_object* v___y_2549_, lean_object* v___y_2550_, lean_object* v___y_2551_){
_start:
{
lean_object* v_res_2552_; 
v_res_2552_ = l_Lean_mkCasesOn___lam__1(v_name_2545_, v_decl_2546_, v___y_2547_, v___y_2548_, v___y_2549_, v___y_2550_);
lean_dec(v___y_2550_);
lean_dec_ref(v___y_2549_);
lean_dec(v___y_2548_);
lean_dec_ref(v___y_2547_);
return v_res_2552_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOn___lam__2(uint8_t v___x_2553_, lean_object* v_name_2554_, lean_object* v_decl_2555_, lean_object* v___y_2556_, lean_object* v___y_2557_, lean_object* v___y_2558_, lean_object* v___y_2559_){
_start:
{
lean_object* v___x_2561_; lean_object* v___x_2562_; 
v___x_2561_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2561_, 0, v_decl_2555_);
v___x_2562_ = l_Lean_addDecl(v___x_2561_, v___x_2553_, v___y_2558_, v___y_2559_);
if (lean_obj_tag(v___x_2562_) == 0)
{
lean_object* v___x_2563_; lean_object* v___x_2564_; lean_object* v_env_2565_; lean_object* v_nextMacroScope_2566_; lean_object* v_ngen_2567_; lean_object* v_auxDeclNGen_2568_; lean_object* v_traceState_2569_; lean_object* v_recordedDeps_2570_; lean_object* v_messages_2571_; lean_object* v_infoState_2572_; lean_object* v_snapshotTasks_2573_; lean_object* v___x_2575_; uint8_t v_isShared_2576_; uint8_t v_isSharedCheck_2599_; 
lean_dec_ref_known(v___x_2562_, 1);
lean_inc(v_name_2554_);
v___x_2563_ = l_Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0(v_name_2554_, v___y_2556_, v___y_2557_, v___y_2558_, v___y_2559_);
lean_dec_ref(v___x_2563_);
v___x_2564_ = lean_st_ref_take(v___y_2559_);
v_env_2565_ = lean_ctor_get(v___x_2564_, 0);
v_nextMacroScope_2566_ = lean_ctor_get(v___x_2564_, 1);
v_ngen_2567_ = lean_ctor_get(v___x_2564_, 2);
v_auxDeclNGen_2568_ = lean_ctor_get(v___x_2564_, 3);
v_traceState_2569_ = lean_ctor_get(v___x_2564_, 4);
v_recordedDeps_2570_ = lean_ctor_get(v___x_2564_, 6);
v_messages_2571_ = lean_ctor_get(v___x_2564_, 7);
v_infoState_2572_ = lean_ctor_get(v___x_2564_, 8);
v_snapshotTasks_2573_ = lean_ctor_get(v___x_2564_, 9);
v_isSharedCheck_2599_ = !lean_is_exclusive(v___x_2564_);
if (v_isSharedCheck_2599_ == 0)
{
lean_object* v_unused_2600_; 
v_unused_2600_ = lean_ctor_get(v___x_2564_, 5);
lean_dec(v_unused_2600_);
v___x_2575_ = v___x_2564_;
v_isShared_2576_ = v_isSharedCheck_2599_;
goto v_resetjp_2574_;
}
else
{
lean_inc(v_snapshotTasks_2573_);
lean_inc(v_infoState_2572_);
lean_inc(v_messages_2571_);
lean_inc(v_recordedDeps_2570_);
lean_inc(v_traceState_2569_);
lean_inc(v_auxDeclNGen_2568_);
lean_inc(v_ngen_2567_);
lean_inc(v_nextMacroScope_2566_);
lean_inc(v_env_2565_);
lean_dec(v___x_2564_);
v___x_2575_ = lean_box(0);
v_isShared_2576_ = v_isSharedCheck_2599_;
goto v_resetjp_2574_;
}
v_resetjp_2574_:
{
lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v___x_2580_; 
lean_inc(v_name_2554_);
v___x_2577_ = l_Lean_markAuxRecursor(v_env_2565_, v_name_2554_);
v___x_2578_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1);
if (v_isShared_2576_ == 0)
{
lean_ctor_set(v___x_2575_, 5, v___x_2578_);
lean_ctor_set(v___x_2575_, 0, v___x_2577_);
v___x_2580_ = v___x_2575_;
goto v_reusejp_2579_;
}
else
{
lean_object* v_reuseFailAlloc_2598_; 
v_reuseFailAlloc_2598_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2598_, 0, v___x_2577_);
lean_ctor_set(v_reuseFailAlloc_2598_, 1, v_nextMacroScope_2566_);
lean_ctor_set(v_reuseFailAlloc_2598_, 2, v_ngen_2567_);
lean_ctor_set(v_reuseFailAlloc_2598_, 3, v_auxDeclNGen_2568_);
lean_ctor_set(v_reuseFailAlloc_2598_, 4, v_traceState_2569_);
lean_ctor_set(v_reuseFailAlloc_2598_, 5, v___x_2578_);
lean_ctor_set(v_reuseFailAlloc_2598_, 6, v_recordedDeps_2570_);
lean_ctor_set(v_reuseFailAlloc_2598_, 7, v_messages_2571_);
lean_ctor_set(v_reuseFailAlloc_2598_, 8, v_infoState_2572_);
lean_ctor_set(v_reuseFailAlloc_2598_, 9, v_snapshotTasks_2573_);
v___x_2580_ = v_reuseFailAlloc_2598_;
goto v_reusejp_2579_;
}
v_reusejp_2579_:
{
lean_object* v___x_2581_; lean_object* v___x_2582_; lean_object* v_mctx_2583_; lean_object* v_zetaDeltaFVarIds_2584_; lean_object* v_postponed_2585_; lean_object* v_diag_2586_; lean_object* v___x_2588_; uint8_t v_isShared_2589_; uint8_t v_isSharedCheck_2596_; 
v___x_2581_ = lean_st_ref_put(v___y_2559_, v___x_2580_);
v___x_2582_ = lean_st_ref_take(v___y_2557_);
v_mctx_2583_ = lean_ctor_get(v___x_2582_, 0);
v_zetaDeltaFVarIds_2584_ = lean_ctor_get(v___x_2582_, 2);
v_postponed_2585_ = lean_ctor_get(v___x_2582_, 3);
v_diag_2586_ = lean_ctor_get(v___x_2582_, 4);
v_isSharedCheck_2596_ = !lean_is_exclusive(v___x_2582_);
if (v_isSharedCheck_2596_ == 0)
{
lean_object* v_unused_2597_; 
v_unused_2597_ = lean_ctor_get(v___x_2582_, 1);
lean_dec(v_unused_2597_);
v___x_2588_ = v___x_2582_;
v_isShared_2589_ = v_isSharedCheck_2596_;
goto v_resetjp_2587_;
}
else
{
lean_inc(v_diag_2586_);
lean_inc(v_postponed_2585_);
lean_inc(v_zetaDeltaFVarIds_2584_);
lean_inc(v_mctx_2583_);
lean_dec(v___x_2582_);
v___x_2588_ = lean_box(0);
v_isShared_2589_ = v_isSharedCheck_2596_;
goto v_resetjp_2587_;
}
v_resetjp_2587_:
{
lean_object* v___x_2590_; lean_object* v___x_2592_; 
v___x_2590_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6);
if (v_isShared_2589_ == 0)
{
lean_ctor_set(v___x_2588_, 1, v___x_2590_);
v___x_2592_ = v___x_2588_;
goto v_reusejp_2591_;
}
else
{
lean_object* v_reuseFailAlloc_2595_; 
v_reuseFailAlloc_2595_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2595_, 0, v_mctx_2583_);
lean_ctor_set(v_reuseFailAlloc_2595_, 1, v___x_2590_);
lean_ctor_set(v_reuseFailAlloc_2595_, 2, v_zetaDeltaFVarIds_2584_);
lean_ctor_set(v_reuseFailAlloc_2595_, 3, v_postponed_2585_);
lean_ctor_set(v_reuseFailAlloc_2595_, 4, v_diag_2586_);
v___x_2592_ = v_reuseFailAlloc_2595_;
goto v_reusejp_2591_;
}
v_reusejp_2591_:
{
lean_object* v___x_2593_; lean_object* v___x_2594_; 
v___x_2593_ = lean_st_ref_put(v___y_2557_, v___x_2592_);
v___x_2594_ = l_Lean_enableRealizationsForConst(v_name_2554_, v___y_2558_, v___y_2559_);
return v___x_2594_;
}
}
}
}
}
else
{
lean_dec(v_name_2554_);
return v___x_2562_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOn___lam__2___boxed(lean_object* v___x_2601_, lean_object* v_name_2602_, lean_object* v_decl_2603_, lean_object* v___y_2604_, lean_object* v___y_2605_, lean_object* v___y_2606_, lean_object* v___y_2607_, lean_object* v___y_2608_){
_start:
{
uint8_t v___x_13544__boxed_2609_; lean_object* v_res_2610_; 
v___x_13544__boxed_2609_ = lean_unbox(v___x_2601_);
v_res_2610_ = l_Lean_mkCasesOn___lam__2(v___x_13544__boxed_2609_, v_name_2602_, v_decl_2603_, v___y_2604_, v___y_2605_, v___y_2606_, v___y_2607_);
lean_dec(v___y_2607_);
lean_dec_ref(v___y_2606_);
lean_dec(v___y_2605_);
lean_dec_ref(v___y_2604_);
return v_res_2610_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__7_spec__8(size_t v_sz_2611_, size_t v_i_2612_, lean_object* v_bs_2613_){
_start:
{
uint8_t v___x_2614_; 
v___x_2614_ = lean_usize_dec_lt(v_i_2612_, v_sz_2611_);
if (v___x_2614_ == 0)
{
return v_bs_2613_;
}
else
{
lean_object* v_v_2615_; lean_object* v_msg_2616_; lean_object* v___x_2617_; lean_object* v_bs_x27_2618_; size_t v___x_2619_; size_t v___x_2620_; lean_object* v___x_2621_; 
v_v_2615_ = lean_array_uget_borrowed(v_bs_2613_, v_i_2612_);
v_msg_2616_ = lean_ctor_get(v_v_2615_, 1);
lean_inc_ref(v_msg_2616_);
v___x_2617_ = lean_unsigned_to_nat(0u);
v_bs_x27_2618_ = lean_array_uset(v_bs_2613_, v_i_2612_, v___x_2617_);
v___x_2619_ = ((size_t)1ULL);
v___x_2620_ = lean_usize_add(v_i_2612_, v___x_2619_);
v___x_2621_ = lean_array_uset(v_bs_x27_2618_, v_i_2612_, v_msg_2616_);
v_i_2612_ = v___x_2620_;
v_bs_2613_ = v___x_2621_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__7_spec__8___boxed(lean_object* v_sz_2623_, lean_object* v_i_2624_, lean_object* v_bs_2625_){
_start:
{
size_t v_sz_boxed_2626_; size_t v_i_boxed_2627_; lean_object* v_res_2628_; 
v_sz_boxed_2626_ = lean_unbox_usize(v_sz_2623_);
lean_dec(v_sz_2623_);
v_i_boxed_2627_ = lean_unbox_usize(v_i_2624_);
lean_dec(v_i_2624_);
v_res_2628_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__7_spec__8(v_sz_boxed_2626_, v_i_boxed_2627_, v_bs_2625_);
return v_res_2628_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__7(lean_object* v_oldTraces_2629_, lean_object* v_data_2630_, lean_object* v_ref_2631_, lean_object* v_msg_2632_, lean_object* v___y_2633_, lean_object* v___y_2634_, lean_object* v___y_2635_, lean_object* v___y_2636_){
_start:
{
lean_object* v_toCold_2638_; lean_object* v_currRecDepth_2639_; lean_object* v_ref_2640_; uint16_t v_optionFlags_2641_; uint8_t v_suppressElabErrors_2642_; uint8_t v_checkDeprecated_2643_; uint8_t v_isRecordingDeps_2644_; lean_object* v_ref_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; lean_object* v_traceState_2648_; lean_object* v_traces_2649_; lean_object* v___x_2650_; size_t v_sz_2651_; size_t v___x_2652_; lean_object* v___x_2653_; lean_object* v_msg_2654_; lean_object* v___x_2655_; lean_object* v_a_2656_; lean_object* v___x_2658_; uint8_t v_isShared_2659_; uint8_t v_isSharedCheck_2694_; 
v_toCold_2638_ = lean_ctor_get(v___y_2635_, 0);
v_currRecDepth_2639_ = lean_ctor_get(v___y_2635_, 1);
v_ref_2640_ = lean_ctor_get(v___y_2635_, 2);
v_optionFlags_2641_ = lean_ctor_get_uint16(v___y_2635_, sizeof(void*)*3);
v_suppressElabErrors_2642_ = lean_ctor_get_uint8(v___y_2635_, sizeof(void*)*3 + 2);
v_checkDeprecated_2643_ = lean_ctor_get_uint8(v___y_2635_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2644_ = lean_ctor_get_uint8(v___y_2635_, sizeof(void*)*3 + 4);
v_ref_2645_ = l_Lean_replaceRef(v_ref_2631_, v_ref_2640_);
lean_inc(v_currRecDepth_2639_);
lean_inc_ref(v_toCold_2638_);
v___x_2646_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2646_, 0, v_toCold_2638_);
lean_ctor_set(v___x_2646_, 1, v_currRecDepth_2639_);
lean_ctor_set(v___x_2646_, 2, v_ref_2645_);
lean_ctor_set_uint16(v___x_2646_, sizeof(void*)*3, v_optionFlags_2641_);
lean_ctor_set_uint8(v___x_2646_, sizeof(void*)*3 + 2, v_suppressElabErrors_2642_);
lean_ctor_set_uint8(v___x_2646_, sizeof(void*)*3 + 3, v_checkDeprecated_2643_);
lean_ctor_set_uint8(v___x_2646_, sizeof(void*)*3 + 4, v_isRecordingDeps_2644_);
v___x_2647_ = lean_st_ref_get(v___y_2636_);
v_traceState_2648_ = lean_ctor_get(v___x_2647_, 4);
lean_inc_ref(v_traceState_2648_);
lean_dec(v___x_2647_);
v_traces_2649_ = lean_ctor_get(v_traceState_2648_, 0);
lean_inc_ref(v_traces_2649_);
lean_dec_ref(v_traceState_2648_);
v___x_2650_ = l_Lean_PersistentArray_toArray___redArg(v_traces_2649_);
lean_dec_ref(v_traces_2649_);
v_sz_2651_ = lean_array_size(v___x_2650_);
v___x_2652_ = ((size_t)0ULL);
v___x_2653_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__7_spec__8(v_sz_2651_, v___x_2652_, v___x_2650_);
v_msg_2654_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v_msg_2654_, 0, v_data_2630_);
lean_ctor_set(v_msg_2654_, 1, v_msg_2632_);
lean_ctor_set(v_msg_2654_, 2, v___x_2653_);
v___x_2655_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoRec___at___00Lean_mkCasesOnFromRec_spec__0_spec__0_spec__1(v_msg_2654_, v___y_2633_, v___y_2634_, v___x_2646_, v___y_2636_);
lean_dec_ref_known(v___x_2646_, 3);
v_a_2656_ = lean_ctor_get(v___x_2655_, 0);
v_isSharedCheck_2694_ = !lean_is_exclusive(v___x_2655_);
if (v_isSharedCheck_2694_ == 0)
{
v___x_2658_ = v___x_2655_;
v_isShared_2659_ = v_isSharedCheck_2694_;
goto v_resetjp_2657_;
}
else
{
lean_inc(v_a_2656_);
lean_dec(v___x_2655_);
v___x_2658_ = lean_box(0);
v_isShared_2659_ = v_isSharedCheck_2694_;
goto v_resetjp_2657_;
}
v_resetjp_2657_:
{
lean_object* v___x_2660_; lean_object* v_traceState_2661_; lean_object* v_env_2662_; lean_object* v_nextMacroScope_2663_; lean_object* v_ngen_2664_; lean_object* v_auxDeclNGen_2665_; lean_object* v_cache_2666_; lean_object* v_recordedDeps_2667_; lean_object* v_messages_2668_; lean_object* v_infoState_2669_; lean_object* v_snapshotTasks_2670_; lean_object* v___x_2672_; uint8_t v_isShared_2673_; uint8_t v_isSharedCheck_2693_; 
v___x_2660_ = lean_st_ref_take(v___y_2636_);
v_traceState_2661_ = lean_ctor_get(v___x_2660_, 4);
v_env_2662_ = lean_ctor_get(v___x_2660_, 0);
v_nextMacroScope_2663_ = lean_ctor_get(v___x_2660_, 1);
v_ngen_2664_ = lean_ctor_get(v___x_2660_, 2);
v_auxDeclNGen_2665_ = lean_ctor_get(v___x_2660_, 3);
v_cache_2666_ = lean_ctor_get(v___x_2660_, 5);
v_recordedDeps_2667_ = lean_ctor_get(v___x_2660_, 6);
v_messages_2668_ = lean_ctor_get(v___x_2660_, 7);
v_infoState_2669_ = lean_ctor_get(v___x_2660_, 8);
v_snapshotTasks_2670_ = lean_ctor_get(v___x_2660_, 9);
v_isSharedCheck_2693_ = !lean_is_exclusive(v___x_2660_);
if (v_isSharedCheck_2693_ == 0)
{
v___x_2672_ = v___x_2660_;
v_isShared_2673_ = v_isSharedCheck_2693_;
goto v_resetjp_2671_;
}
else
{
lean_inc(v_snapshotTasks_2670_);
lean_inc(v_infoState_2669_);
lean_inc(v_messages_2668_);
lean_inc(v_recordedDeps_2667_);
lean_inc(v_cache_2666_);
lean_inc(v_traceState_2661_);
lean_inc(v_auxDeclNGen_2665_);
lean_inc(v_ngen_2664_);
lean_inc(v_nextMacroScope_2663_);
lean_inc(v_env_2662_);
lean_dec(v___x_2660_);
v___x_2672_ = lean_box(0);
v_isShared_2673_ = v_isSharedCheck_2693_;
goto v_resetjp_2671_;
}
v_resetjp_2671_:
{
uint64_t v_tid_2674_; lean_object* v___x_2676_; uint8_t v_isShared_2677_; uint8_t v_isSharedCheck_2691_; 
v_tid_2674_ = lean_ctor_get_uint64(v_traceState_2661_, sizeof(void*)*1);
v_isSharedCheck_2691_ = !lean_is_exclusive(v_traceState_2661_);
if (v_isSharedCheck_2691_ == 0)
{
lean_object* v_unused_2692_; 
v_unused_2692_ = lean_ctor_get(v_traceState_2661_, 0);
lean_dec(v_unused_2692_);
v___x_2676_ = v_traceState_2661_;
v_isShared_2677_ = v_isSharedCheck_2691_;
goto v_resetjp_2675_;
}
else
{
lean_dec(v_traceState_2661_);
v___x_2676_ = lean_box(0);
v_isShared_2677_ = v_isSharedCheck_2691_;
goto v_resetjp_2675_;
}
v_resetjp_2675_:
{
lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2682_; 
v___x_2678_ = lean_box(0);
v___x_2679_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2679_, 0, v_ref_2631_);
lean_ctor_set(v___x_2679_, 1, v_a_2656_);
v___x_2680_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_2629_, v___x_2679_);
if (v_isShared_2677_ == 0)
{
lean_ctor_set(v___x_2676_, 0, v___x_2680_);
v___x_2682_ = v___x_2676_;
goto v_reusejp_2681_;
}
else
{
lean_object* v_reuseFailAlloc_2690_; 
v_reuseFailAlloc_2690_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2690_, 0, v___x_2680_);
lean_ctor_set_uint64(v_reuseFailAlloc_2690_, sizeof(void*)*1, v_tid_2674_);
v___x_2682_ = v_reuseFailAlloc_2690_;
goto v_reusejp_2681_;
}
v_reusejp_2681_:
{
lean_object* v___x_2684_; 
if (v_isShared_2673_ == 0)
{
lean_ctor_set(v___x_2672_, 4, v___x_2682_);
v___x_2684_ = v___x_2672_;
goto v_reusejp_2683_;
}
else
{
lean_object* v_reuseFailAlloc_2689_; 
v_reuseFailAlloc_2689_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2689_, 0, v_env_2662_);
lean_ctor_set(v_reuseFailAlloc_2689_, 1, v_nextMacroScope_2663_);
lean_ctor_set(v_reuseFailAlloc_2689_, 2, v_ngen_2664_);
lean_ctor_set(v_reuseFailAlloc_2689_, 3, v_auxDeclNGen_2665_);
lean_ctor_set(v_reuseFailAlloc_2689_, 4, v___x_2682_);
lean_ctor_set(v_reuseFailAlloc_2689_, 5, v_cache_2666_);
lean_ctor_set(v_reuseFailAlloc_2689_, 6, v_recordedDeps_2667_);
lean_ctor_set(v_reuseFailAlloc_2689_, 7, v_messages_2668_);
lean_ctor_set(v_reuseFailAlloc_2689_, 8, v_infoState_2669_);
lean_ctor_set(v_reuseFailAlloc_2689_, 9, v_snapshotTasks_2670_);
v___x_2684_ = v_reuseFailAlloc_2689_;
goto v_reusejp_2683_;
}
v_reusejp_2683_:
{
lean_object* v___x_2685_; lean_object* v___x_2687_; 
v___x_2685_ = lean_st_ref_put(v___y_2636_, v___x_2684_);
if (v_isShared_2659_ == 0)
{
lean_ctor_set(v___x_2658_, 0, v___x_2678_);
v___x_2687_ = v___x_2658_;
goto v_reusejp_2686_;
}
else
{
lean_object* v_reuseFailAlloc_2688_; 
v_reuseFailAlloc_2688_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2688_, 0, v___x_2678_);
v___x_2687_ = v_reuseFailAlloc_2688_;
goto v_reusejp_2686_;
}
v_reusejp_2686_:
{
return v___x_2687_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__7___boxed(lean_object* v_oldTraces_2695_, lean_object* v_data_2696_, lean_object* v_ref_2697_, lean_object* v_msg_2698_, lean_object* v___y_2699_, lean_object* v___y_2700_, lean_object* v___y_2701_, lean_object* v___y_2702_, lean_object* v___y_2703_){
_start:
{
lean_object* v_res_2704_; 
v_res_2704_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__7(v_oldTraces_2695_, v_data_2696_, v_ref_2697_, v_msg_2698_, v___y_2699_, v___y_2700_, v___y_2701_, v___y_2702_);
lean_dec(v___y_2702_);
lean_dec_ref(v___y_2701_);
lean_dec(v___y_2700_);
lean_dec_ref(v___y_2699_);
return v_res_2704_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__10(lean_object* v_opts_2705_, lean_object* v_opt_2706_){
_start:
{
lean_object* v_name_2707_; lean_object* v_defValue_2708_; lean_object* v_map_2709_; lean_object* v___x_2710_; 
v_name_2707_ = lean_ctor_get(v_opt_2706_, 0);
v_defValue_2708_ = lean_ctor_get(v_opt_2706_, 1);
v_map_2709_ = lean_ctor_get(v_opts_2705_, 0);
v___x_2710_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2709_, v_name_2707_);
if (lean_obj_tag(v___x_2710_) == 0)
{
lean_inc(v_defValue_2708_);
return v_defValue_2708_;
}
else
{
lean_object* v_val_2711_; 
v_val_2711_ = lean_ctor_get(v___x_2710_, 0);
lean_inc(v_val_2711_);
lean_dec_ref_known(v___x_2710_, 1);
if (lean_obj_tag(v_val_2711_) == 3)
{
lean_object* v_v_2712_; 
v_v_2712_ = lean_ctor_get(v_val_2711_, 0);
lean_inc(v_v_2712_);
lean_dec_ref_known(v_val_2711_, 1);
return v_v_2712_;
}
else
{
lean_dec(v_val_2711_);
lean_inc(v_defValue_2708_);
return v_defValue_2708_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__10___boxed(lean_object* v_opts_2713_, lean_object* v_opt_2714_){
_start:
{
lean_object* v_res_2715_; 
v_res_2715_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__10(v_opts_2713_, v_opt_2714_);
lean_dec_ref(v_opt_2714_);
lean_dec_ref(v_opts_2713_);
return v_res_2715_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__9(lean_object* v_e_2716_){
_start:
{
if (lean_obj_tag(v_e_2716_) == 0)
{
uint8_t v___x_2717_; 
v___x_2717_ = 2;
return v___x_2717_;
}
else
{
uint8_t v___x_2718_; 
v___x_2718_ = 0;
return v___x_2718_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__9___boxed(lean_object* v_e_2719_){
_start:
{
uint8_t v_res_2720_; lean_object* v_r_2721_; 
v_res_2720_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__9(v_e_2719_);
lean_dec_ref(v_e_2719_);
v_r_2721_ = lean_box(v_res_2720_);
return v_r_2721_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__8___redArg(lean_object* v_x_2722_){
_start:
{
if (lean_obj_tag(v_x_2722_) == 0)
{
lean_object* v_a_2724_; lean_object* v___x_2726_; uint8_t v_isShared_2727_; uint8_t v_isSharedCheck_2731_; 
v_a_2724_ = lean_ctor_get(v_x_2722_, 0);
v_isSharedCheck_2731_ = !lean_is_exclusive(v_x_2722_);
if (v_isSharedCheck_2731_ == 0)
{
v___x_2726_ = v_x_2722_;
v_isShared_2727_ = v_isSharedCheck_2731_;
goto v_resetjp_2725_;
}
else
{
lean_inc(v_a_2724_);
lean_dec(v_x_2722_);
v___x_2726_ = lean_box(0);
v_isShared_2727_ = v_isSharedCheck_2731_;
goto v_resetjp_2725_;
}
v_resetjp_2725_:
{
lean_object* v___x_2729_; 
if (v_isShared_2727_ == 0)
{
lean_ctor_set_tag(v___x_2726_, 1);
v___x_2729_ = v___x_2726_;
goto v_reusejp_2728_;
}
else
{
lean_object* v_reuseFailAlloc_2730_; 
v_reuseFailAlloc_2730_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2730_, 0, v_a_2724_);
v___x_2729_ = v_reuseFailAlloc_2730_;
goto v_reusejp_2728_;
}
v_reusejp_2728_:
{
return v___x_2729_;
}
}
}
else
{
lean_object* v_a_2732_; lean_object* v___x_2734_; uint8_t v_isShared_2735_; uint8_t v_isSharedCheck_2739_; 
v_a_2732_ = lean_ctor_get(v_x_2722_, 0);
v_isSharedCheck_2739_ = !lean_is_exclusive(v_x_2722_);
if (v_isSharedCheck_2739_ == 0)
{
v___x_2734_ = v_x_2722_;
v_isShared_2735_ = v_isSharedCheck_2739_;
goto v_resetjp_2733_;
}
else
{
lean_inc(v_a_2732_);
lean_dec(v_x_2722_);
v___x_2734_ = lean_box(0);
v_isShared_2735_ = v_isSharedCheck_2739_;
goto v_resetjp_2733_;
}
v_resetjp_2733_:
{
lean_object* v___x_2737_; 
if (v_isShared_2735_ == 0)
{
lean_ctor_set_tag(v___x_2734_, 0);
v___x_2737_ = v___x_2734_;
goto v_reusejp_2736_;
}
else
{
lean_object* v_reuseFailAlloc_2738_; 
v_reuseFailAlloc_2738_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2738_, 0, v_a_2732_);
v___x_2737_ = v_reuseFailAlloc_2738_;
goto v_reusejp_2736_;
}
v_reusejp_2736_:
{
return v___x_2737_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__8___redArg___boxed(lean_object* v_x_2740_, lean_object* v___y_2741_){
_start:
{
lean_object* v_res_2742_; 
v_res_2742_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__8___redArg(v_x_2740_);
return v_res_2742_;
}
}
static double _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__0(void){
_start:
{
lean_object* v___x_2743_; double v___x_2744_; 
v___x_2743_ = lean_unsigned_to_nat(0u);
v___x_2744_ = lean_float_of_nat(v___x_2743_);
return v___x_2744_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__2(void){
_start:
{
lean_object* v___x_2746_; lean_object* v___x_2747_; 
v___x_2746_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__1));
v___x_2747_ = l_Lean_stringToMessageData(v___x_2746_);
return v___x_2747_;
}
}
static double _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__3(void){
_start:
{
lean_object* v___x_2748_; double v___x_2749_; 
v___x_2748_ = lean_unsigned_to_nat(1000u);
v___x_2749_ = lean_float_of_nat(v___x_2748_);
return v___x_2749_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5(lean_object* v_cls_2750_, uint8_t v_collapsed_2751_, lean_object* v_tag_2752_, lean_object* v_opts_2753_, uint8_t v_clsEnabled_2754_, lean_object* v_oldTraces_2755_, lean_object* v_msg_2756_, lean_object* v_resStartStop_2757_, lean_object* v___y_2758_, lean_object* v___y_2759_, lean_object* v___y_2760_, lean_object* v___y_2761_){
_start:
{
lean_object* v_fst_2763_; lean_object* v_snd_2764_; lean_object* v___y_2766_; lean_object* v___y_2767_; lean_object* v_data_2768_; lean_object* v_fst_2771_; lean_object* v_snd_2772_; lean_object* v___x_2773_; uint8_t v___x_2774_; lean_object* v___y_2776_; lean_object* v_a_2777_; uint8_t v___y_2792_; double v___y_2824_; 
v_fst_2763_ = lean_ctor_get(v_resStartStop_2757_, 0);
lean_inc(v_fst_2763_);
v_snd_2764_ = lean_ctor_get(v_resStartStop_2757_, 1);
lean_inc(v_snd_2764_);
lean_dec_ref(v_resStartStop_2757_);
v_fst_2771_ = lean_ctor_get(v_snd_2764_, 0);
lean_inc(v_fst_2771_);
v_snd_2772_ = lean_ctor_get(v_snd_2764_, 1);
lean_inc(v_snd_2772_);
lean_dec(v_snd_2764_);
v___x_2773_ = l_Lean_trace_profiler;
v___x_2774_ = l_Lean_Option_get___at___00Lean_mkCasesOn_spec__4(v_opts_2753_, v___x_2773_);
if (v___x_2774_ == 0)
{
v___y_2792_ = v___x_2774_;
goto v___jp_2791_;
}
else
{
lean_object* v___x_2829_; uint8_t v___x_2830_; 
v___x_2829_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2830_ = l_Lean_Option_get___at___00Lean_mkCasesOn_spec__4(v_opts_2753_, v___x_2829_);
if (v___x_2830_ == 0)
{
lean_object* v___x_2831_; lean_object* v___x_2832_; double v___x_2833_; double v___x_2834_; double v___x_2835_; 
v___x_2831_ = l_Lean_trace_profiler_threshold;
v___x_2832_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__10(v_opts_2753_, v___x_2831_);
v___x_2833_ = lean_float_of_nat(v___x_2832_);
lean_dec(v___x_2832_);
v___x_2834_ = lean_float_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__3, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__3_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__3);
v___x_2835_ = lean_float_div(v___x_2833_, v___x_2834_);
v___y_2824_ = v___x_2835_;
goto v___jp_2823_;
}
else
{
lean_object* v___x_2836_; lean_object* v___x_2837_; double v___x_2838_; 
v___x_2836_ = l_Lean_trace_profiler_threshold;
v___x_2837_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__10(v_opts_2753_, v___x_2836_);
v___x_2838_ = lean_float_of_nat(v___x_2837_);
lean_dec(v___x_2837_);
v___y_2824_ = v___x_2838_;
goto v___jp_2823_;
}
}
v___jp_2765_:
{
lean_object* v___x_2769_; 
lean_inc(v___y_2766_);
v___x_2769_ = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__7(v_oldTraces_2755_, v_data_2768_, v___y_2766_, v___y_2767_, v___y_2758_, v___y_2759_, v___y_2760_, v___y_2761_);
if (lean_obj_tag(v___x_2769_) == 0)
{
lean_object* v___x_2770_; 
lean_dec_ref_known(v___x_2769_, 1);
v___x_2770_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__8___redArg(v_fst_2763_);
return v___x_2770_;
}
else
{
lean_dec(v_fst_2763_);
return v___x_2769_;
}
}
v___jp_2775_:
{
uint8_t v_result_2778_; lean_object* v___x_2779_; lean_object* v___x_2780_; double v___x_2781_; lean_object* v_data_2782_; 
v_result_2778_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__9(v_fst_2763_);
v___x_2779_ = lean_box(v_result_2778_);
v___x_2780_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2780_, 0, v___x_2779_);
v___x_2781_ = lean_float_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__0, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__0);
lean_inc_ref(v_tag_2752_);
lean_inc_ref(v___x_2780_);
lean_inc(v_cls_2750_);
v_data_2782_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2782_, 0, v_cls_2750_);
lean_ctor_set(v_data_2782_, 1, v___x_2780_);
lean_ctor_set(v_data_2782_, 2, v_tag_2752_);
lean_ctor_set_float(v_data_2782_, sizeof(void*)*3, v___x_2781_);
lean_ctor_set_float(v_data_2782_, sizeof(void*)*3 + 8, v___x_2781_);
lean_ctor_set_uint8(v_data_2782_, sizeof(void*)*3 + 16, v_collapsed_2751_);
if (v___x_2774_ == 0)
{
lean_dec_ref_known(v___x_2780_, 1);
lean_dec(v_snd_2772_);
lean_dec(v_fst_2771_);
lean_dec_ref(v_tag_2752_);
lean_dec(v_cls_2750_);
v___y_2766_ = v___y_2776_;
v___y_2767_ = v_a_2777_;
v_data_2768_ = v_data_2782_;
goto v___jp_2765_;
}
else
{
lean_object* v_data_2783_; double v___x_2784_; double v___x_2785_; 
lean_dec_ref_known(v_data_2782_, 3);
v_data_2783_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_2783_, 0, v_cls_2750_);
lean_ctor_set(v_data_2783_, 1, v___x_2780_);
lean_ctor_set(v_data_2783_, 2, v_tag_2752_);
v___x_2784_ = lean_unbox_float(v_fst_2771_);
lean_dec(v_fst_2771_);
lean_ctor_set_float(v_data_2783_, sizeof(void*)*3, v___x_2784_);
v___x_2785_ = lean_unbox_float(v_snd_2772_);
lean_dec(v_snd_2772_);
lean_ctor_set_float(v_data_2783_, sizeof(void*)*3 + 8, v___x_2785_);
lean_ctor_set_uint8(v_data_2783_, sizeof(void*)*3 + 16, v_collapsed_2751_);
v___y_2766_ = v___y_2776_;
v___y_2767_ = v_a_2777_;
v_data_2768_ = v_data_2783_;
goto v___jp_2765_;
}
}
v___jp_2786_:
{
lean_object* v_ref_2787_; lean_object* v___x_2788_; 
v_ref_2787_ = lean_ctor_get(v___y_2760_, 2);
lean_inc(v___y_2761_);
lean_inc_ref(v___y_2760_);
lean_inc(v___y_2759_);
lean_inc_ref(v___y_2758_);
lean_inc(v_fst_2763_);
v___x_2788_ = lean_apply_6(v_msg_2756_, v_fst_2763_, v___y_2758_, v___y_2759_, v___y_2760_, v___y_2761_, lean_box(0));
if (lean_obj_tag(v___x_2788_) == 0)
{
lean_object* v_a_2789_; 
v_a_2789_ = lean_ctor_get(v___x_2788_, 0);
lean_inc(v_a_2789_);
lean_dec_ref_known(v___x_2788_, 1);
v___y_2776_ = v_ref_2787_;
v_a_2777_ = v_a_2789_;
goto v___jp_2775_;
}
else
{
lean_object* v___x_2790_; 
lean_dec_ref_known(v___x_2788_, 1);
v___x_2790_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__2, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__2_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___closed__2);
v___y_2776_ = v_ref_2787_;
v_a_2777_ = v___x_2790_;
goto v___jp_2775_;
}
}
v___jp_2791_:
{
if (v_clsEnabled_2754_ == 0)
{
if (v___y_2792_ == 0)
{
lean_object* v___x_2793_; lean_object* v_traceState_2794_; lean_object* v_env_2795_; lean_object* v_nextMacroScope_2796_; lean_object* v_ngen_2797_; lean_object* v_auxDeclNGen_2798_; lean_object* v_cache_2799_; lean_object* v_recordedDeps_2800_; lean_object* v_messages_2801_; lean_object* v_infoState_2802_; lean_object* v_snapshotTasks_2803_; lean_object* v___x_2805_; uint8_t v_isShared_2806_; uint8_t v_isSharedCheck_2822_; 
lean_dec(v_snd_2772_);
lean_dec(v_fst_2771_);
lean_dec_ref(v_msg_2756_);
lean_dec_ref(v_tag_2752_);
lean_dec(v_cls_2750_);
v___x_2793_ = lean_st_ref_take(v___y_2761_);
v_traceState_2794_ = lean_ctor_get(v___x_2793_, 4);
v_env_2795_ = lean_ctor_get(v___x_2793_, 0);
v_nextMacroScope_2796_ = lean_ctor_get(v___x_2793_, 1);
v_ngen_2797_ = lean_ctor_get(v___x_2793_, 2);
v_auxDeclNGen_2798_ = lean_ctor_get(v___x_2793_, 3);
v_cache_2799_ = lean_ctor_get(v___x_2793_, 5);
v_recordedDeps_2800_ = lean_ctor_get(v___x_2793_, 6);
v_messages_2801_ = lean_ctor_get(v___x_2793_, 7);
v_infoState_2802_ = lean_ctor_get(v___x_2793_, 8);
v_snapshotTasks_2803_ = lean_ctor_get(v___x_2793_, 9);
v_isSharedCheck_2822_ = !lean_is_exclusive(v___x_2793_);
if (v_isSharedCheck_2822_ == 0)
{
v___x_2805_ = v___x_2793_;
v_isShared_2806_ = v_isSharedCheck_2822_;
goto v_resetjp_2804_;
}
else
{
lean_inc(v_snapshotTasks_2803_);
lean_inc(v_infoState_2802_);
lean_inc(v_messages_2801_);
lean_inc(v_recordedDeps_2800_);
lean_inc(v_cache_2799_);
lean_inc(v_traceState_2794_);
lean_inc(v_auxDeclNGen_2798_);
lean_inc(v_ngen_2797_);
lean_inc(v_nextMacroScope_2796_);
lean_inc(v_env_2795_);
lean_dec(v___x_2793_);
v___x_2805_ = lean_box(0);
v_isShared_2806_ = v_isSharedCheck_2822_;
goto v_resetjp_2804_;
}
v_resetjp_2804_:
{
uint64_t v_tid_2807_; lean_object* v_traces_2808_; lean_object* v___x_2810_; uint8_t v_isShared_2811_; uint8_t v_isSharedCheck_2821_; 
v_tid_2807_ = lean_ctor_get_uint64(v_traceState_2794_, sizeof(void*)*1);
v_traces_2808_ = lean_ctor_get(v_traceState_2794_, 0);
v_isSharedCheck_2821_ = !lean_is_exclusive(v_traceState_2794_);
if (v_isSharedCheck_2821_ == 0)
{
v___x_2810_ = v_traceState_2794_;
v_isShared_2811_ = v_isSharedCheck_2821_;
goto v_resetjp_2809_;
}
else
{
lean_inc(v_traces_2808_);
lean_dec(v_traceState_2794_);
v___x_2810_ = lean_box(0);
v_isShared_2811_ = v_isSharedCheck_2821_;
goto v_resetjp_2809_;
}
v_resetjp_2809_:
{
lean_object* v___x_2812_; lean_object* v___x_2814_; 
v___x_2812_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_2755_, v_traces_2808_);
lean_dec_ref(v_traces_2808_);
if (v_isShared_2811_ == 0)
{
lean_ctor_set(v___x_2810_, 0, v___x_2812_);
v___x_2814_ = v___x_2810_;
goto v_reusejp_2813_;
}
else
{
lean_object* v_reuseFailAlloc_2820_; 
v_reuseFailAlloc_2820_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2820_, 0, v___x_2812_);
lean_ctor_set_uint64(v_reuseFailAlloc_2820_, sizeof(void*)*1, v_tid_2807_);
v___x_2814_ = v_reuseFailAlloc_2820_;
goto v_reusejp_2813_;
}
v_reusejp_2813_:
{
lean_object* v___x_2816_; 
if (v_isShared_2806_ == 0)
{
lean_ctor_set(v___x_2805_, 4, v___x_2814_);
v___x_2816_ = v___x_2805_;
goto v_reusejp_2815_;
}
else
{
lean_object* v_reuseFailAlloc_2819_; 
v_reuseFailAlloc_2819_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2819_, 0, v_env_2795_);
lean_ctor_set(v_reuseFailAlloc_2819_, 1, v_nextMacroScope_2796_);
lean_ctor_set(v_reuseFailAlloc_2819_, 2, v_ngen_2797_);
lean_ctor_set(v_reuseFailAlloc_2819_, 3, v_auxDeclNGen_2798_);
lean_ctor_set(v_reuseFailAlloc_2819_, 4, v___x_2814_);
lean_ctor_set(v_reuseFailAlloc_2819_, 5, v_cache_2799_);
lean_ctor_set(v_reuseFailAlloc_2819_, 6, v_recordedDeps_2800_);
lean_ctor_set(v_reuseFailAlloc_2819_, 7, v_messages_2801_);
lean_ctor_set(v_reuseFailAlloc_2819_, 8, v_infoState_2802_);
lean_ctor_set(v_reuseFailAlloc_2819_, 9, v_snapshotTasks_2803_);
v___x_2816_ = v_reuseFailAlloc_2819_;
goto v_reusejp_2815_;
}
v_reusejp_2815_:
{
lean_object* v___x_2817_; lean_object* v___x_2818_; 
v___x_2817_ = lean_st_ref_put(v___y_2761_, v___x_2816_);
v___x_2818_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__8___redArg(v_fst_2763_);
return v___x_2818_;
}
}
}
}
}
else
{
goto v___jp_2786_;
}
}
else
{
goto v___jp_2786_;
}
}
v___jp_2823_:
{
double v___x_2825_; double v___x_2826_; double v___x_2827_; uint8_t v___x_2828_; 
v___x_2825_ = lean_unbox_float(v_snd_2772_);
v___x_2826_ = lean_unbox_float(v_fst_2771_);
v___x_2827_ = lean_float_sub(v___x_2825_, v___x_2826_);
v___x_2828_ = lean_float_decLt(v___y_2824_, v___x_2827_);
v___y_2792_ = v___x_2828_;
goto v___jp_2791_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5___boxed(lean_object* v_cls_2839_, lean_object* v_collapsed_2840_, lean_object* v_tag_2841_, lean_object* v_opts_2842_, lean_object* v_clsEnabled_2843_, lean_object* v_oldTraces_2844_, lean_object* v_msg_2845_, lean_object* v_resStartStop_2846_, lean_object* v___y_2847_, lean_object* v___y_2848_, lean_object* v___y_2849_, lean_object* v___y_2850_, lean_object* v___y_2851_){
_start:
{
uint8_t v_collapsed_boxed_2852_; uint8_t v_clsEnabled_boxed_2853_; lean_object* v_res_2854_; 
v_collapsed_boxed_2852_ = lean_unbox(v_collapsed_2840_);
v_clsEnabled_boxed_2853_ = lean_unbox(v_clsEnabled_2843_);
v_res_2854_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5(v_cls_2839_, v_collapsed_boxed_2852_, v_tag_2841_, v_opts_2842_, v_clsEnabled_boxed_2853_, v_oldTraces_2844_, v_msg_2845_, v_resStartStop_2846_, v___y_2847_, v___y_2848_, v___y_2849_, v___y_2850_);
lean_dec(v___y_2850_);
lean_dec_ref(v___y_2849_);
lean_dec(v___y_2848_);
lean_dec_ref(v___y_2847_);
lean_dec_ref(v_opts_2842_);
return v_res_2854_;
}
}
static lean_object* _init_l_Lean_mkCasesOn___closed__6(void){
_start:
{
lean_object* v___x_2864_; lean_object* v___x_2865_; lean_object* v___x_2866_; 
v___x_2864_ = ((lean_object*)(l_Lean_mkCasesOn___closed__2));
v___x_2865_ = ((lean_object*)(l_Lean_mkCasesOn___closed__5));
v___x_2866_ = l_Lean_Name_append(v___x_2865_, v___x_2864_);
return v___x_2866_;
}
}
static double _init_l_Lean_mkCasesOn___closed__7(void){
_start:
{
lean_object* v___x_2867_; double v___x_2868_; 
v___x_2867_ = lean_unsigned_to_nat(1000000000u);
v___x_2868_ = lean_float_of_nat(v___x_2867_);
return v___x_2868_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOn(lean_object* v_declName_2869_, lean_object* v_a_2870_, lean_object* v_a_2871_, lean_object* v_a_2872_, lean_object* v_a_2873_){
_start:
{
lean_object* v_toCold_2875_; lean_object* v_options_2876_; lean_object* v_inheritedTraceOptions_2877_; uint8_t v_hasTrace_2878_; lean_object* v_name_2879_; lean_object* v_decl_2881_; lean_object* v___y_2882_; lean_object* v___y_2883_; lean_object* v___y_2884_; lean_object* v___y_2885_; 
v_toCold_2875_ = lean_ctor_get(v_a_2872_, 0);
v_options_2876_ = lean_ctor_get(v_toCold_2875_, 2);
v_inheritedTraceOptions_2877_ = lean_ctor_get(v_toCold_2875_, 11);
v_hasTrace_2878_ = lean_ctor_get_uint8(v_options_2876_, sizeof(void*)*1);
lean_inc(v_declName_2869_);
v_name_2879_ = l_Lean_mkCasesOnName(v_declName_2869_);
if (v_hasTrace_2878_ == 0)
{
lean_object* v___x_2926_; 
lean_inc(v_declName_2869_);
v___x_2926_ = l_Lean_mkCasesOnViaProjs_x3f(v_declName_2869_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
if (lean_obj_tag(v___x_2926_) == 0)
{
lean_object* v_a_2927_; 
v_a_2927_ = lean_ctor_get(v___x_2926_, 0);
lean_inc(v_a_2927_);
lean_dec_ref_known(v___x_2926_, 1);
if (lean_obj_tag(v_a_2927_) == 0)
{
lean_object* v___x_2928_; 
v___x_2928_ = l_Lean_mkCasesOnFromRec(v_declName_2869_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
if (lean_obj_tag(v___x_2928_) == 0)
{
lean_object* v_a_2929_; 
v_a_2929_ = lean_ctor_get(v___x_2928_, 0);
lean_inc(v_a_2929_);
lean_dec_ref_known(v___x_2928_, 1);
v_decl_2881_ = v_a_2929_;
v___y_2882_ = v_a_2870_;
v___y_2883_ = v_a_2871_;
v___y_2884_ = v_a_2872_;
v___y_2885_ = v_a_2873_;
goto v___jp_2880_;
}
else
{
lean_object* v_a_2930_; lean_object* v___x_2932_; uint8_t v_isShared_2933_; uint8_t v_isSharedCheck_2937_; 
lean_dec(v_name_2879_);
v_a_2930_ = lean_ctor_get(v___x_2928_, 0);
v_isSharedCheck_2937_ = !lean_is_exclusive(v___x_2928_);
if (v_isSharedCheck_2937_ == 0)
{
v___x_2932_ = v___x_2928_;
v_isShared_2933_ = v_isSharedCheck_2937_;
goto v_resetjp_2931_;
}
else
{
lean_inc(v_a_2930_);
lean_dec(v___x_2928_);
v___x_2932_ = lean_box(0);
v_isShared_2933_ = v_isSharedCheck_2937_;
goto v_resetjp_2931_;
}
v_resetjp_2931_:
{
lean_object* v___x_2935_; 
if (v_isShared_2933_ == 0)
{
v___x_2935_ = v___x_2932_;
goto v_reusejp_2934_;
}
else
{
lean_object* v_reuseFailAlloc_2936_; 
v_reuseFailAlloc_2936_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2936_, 0, v_a_2930_);
v___x_2935_ = v_reuseFailAlloc_2936_;
goto v_reusejp_2934_;
}
v_reusejp_2934_:
{
return v___x_2935_;
}
}
}
}
else
{
lean_object* v_val_2938_; 
lean_dec(v_declName_2869_);
v_val_2938_ = lean_ctor_get(v_a_2927_, 0);
lean_inc(v_val_2938_);
lean_dec_ref_known(v_a_2927_, 1);
v_decl_2881_ = v_val_2938_;
v___y_2882_ = v_a_2870_;
v___y_2883_ = v_a_2871_;
v___y_2884_ = v_a_2872_;
v___y_2885_ = v_a_2873_;
goto v___jp_2880_;
}
}
else
{
lean_object* v_a_2939_; lean_object* v___x_2941_; uint8_t v_isShared_2942_; uint8_t v_isSharedCheck_2946_; 
lean_dec(v_name_2879_);
lean_dec(v_declName_2869_);
v_a_2939_ = lean_ctor_get(v___x_2926_, 0);
v_isSharedCheck_2946_ = !lean_is_exclusive(v___x_2926_);
if (v_isSharedCheck_2946_ == 0)
{
v___x_2941_ = v___x_2926_;
v_isShared_2942_ = v_isSharedCheck_2946_;
goto v_resetjp_2940_;
}
else
{
lean_inc(v_a_2939_);
lean_dec(v___x_2926_);
v___x_2941_ = lean_box(0);
v_isShared_2942_ = v_isSharedCheck_2946_;
goto v_resetjp_2940_;
}
v_resetjp_2940_:
{
lean_object* v___x_2944_; 
if (v_isShared_2942_ == 0)
{
v___x_2944_ = v___x_2941_;
goto v_reusejp_2943_;
}
else
{
lean_object* v_reuseFailAlloc_2945_; 
v_reuseFailAlloc_2945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2945_, 0, v_a_2939_);
v___x_2944_ = v_reuseFailAlloc_2945_;
goto v_reusejp_2943_;
}
v_reusejp_2943_:
{
return v___x_2944_;
}
}
}
}
else
{
lean_object* v___f_2947_; lean_object* v___x_2948_; lean_object* v___x_2949_; lean_object* v___x_2950_; uint8_t v___x_2951_; lean_object* v___y_2953_; lean_object* v___y_2954_; lean_object* v_a_2955_; lean_object* v___y_2965_; lean_object* v___y_2966_; lean_object* v_a_2967_; lean_object* v___y_2970_; lean_object* v___y_2971_; lean_object* v___y_2972_; lean_object* v___y_2983_; lean_object* v___y_2984_; lean_object* v_a_2985_; lean_object* v___y_2998_; lean_object* v___y_2999_; lean_object* v_a_3000_; lean_object* v___y_3003_; lean_object* v___y_3004_; lean_object* v___y_3005_; 
lean_inc(v_declName_2869_);
v___f_2947_ = lean_alloc_closure((void*)(l_Lean_mkCasesOn___lam__0___boxed), 7, 1);
lean_closure_set(v___f_2947_, 0, v_declName_2869_);
v___x_2948_ = ((lean_object*)(l_Lean_mkCasesOn___closed__2));
v___x_2949_ = ((lean_object*)(l_Lean_mkCasesOn___closed__3));
v___x_2950_ = lean_obj_once(&l_Lean_mkCasesOn___closed__6, &l_Lean_mkCasesOn___closed__6_once, _init_l_Lean_mkCasesOn___closed__6);
v___x_2951_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2877_, v_options_2876_, v___x_2950_);
if (v___x_2951_ == 0)
{
lean_object* v___x_3040_; uint8_t v___x_3041_; lean_object* v_decl_3043_; lean_object* v___y_3044_; lean_object* v___y_3045_; lean_object* v___y_3046_; lean_object* v___y_3047_; 
v___x_3040_ = l_Lean_trace_profiler;
v___x_3041_ = l_Lean_Option_get___at___00Lean_mkCasesOn_spec__4(v_options_2876_, v___x_3040_);
if (v___x_3041_ == 0)
{
lean_object* v___x_3088_; 
lean_dec_ref(v___f_2947_);
lean_inc(v_declName_2869_);
v___x_3088_ = l_Lean_mkCasesOnViaProjs_x3f(v_declName_2869_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
if (lean_obj_tag(v___x_3088_) == 0)
{
lean_object* v_a_3089_; 
v_a_3089_ = lean_ctor_get(v___x_3088_, 0);
lean_inc(v_a_3089_);
lean_dec_ref_known(v___x_3088_, 1);
if (lean_obj_tag(v_a_3089_) == 0)
{
lean_object* v___x_3090_; 
v___x_3090_ = l_Lean_mkCasesOnFromRec(v_declName_2869_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
if (lean_obj_tag(v___x_3090_) == 0)
{
lean_object* v_a_3091_; 
v_a_3091_ = lean_ctor_get(v___x_3090_, 0);
lean_inc(v_a_3091_);
lean_dec_ref_known(v___x_3090_, 1);
v_decl_3043_ = v_a_3091_;
v___y_3044_ = v_a_2870_;
v___y_3045_ = v_a_2871_;
v___y_3046_ = v_a_2872_;
v___y_3047_ = v_a_2873_;
goto v___jp_3042_;
}
else
{
lean_object* v_a_3092_; lean_object* v___x_3094_; uint8_t v_isShared_3095_; uint8_t v_isSharedCheck_3099_; 
lean_dec(v_name_2879_);
v_a_3092_ = lean_ctor_get(v___x_3090_, 0);
v_isSharedCheck_3099_ = !lean_is_exclusive(v___x_3090_);
if (v_isSharedCheck_3099_ == 0)
{
v___x_3094_ = v___x_3090_;
v_isShared_3095_ = v_isSharedCheck_3099_;
goto v_resetjp_3093_;
}
else
{
lean_inc(v_a_3092_);
lean_dec(v___x_3090_);
v___x_3094_ = lean_box(0);
v_isShared_3095_ = v_isSharedCheck_3099_;
goto v_resetjp_3093_;
}
v_resetjp_3093_:
{
lean_object* v___x_3097_; 
if (v_isShared_3095_ == 0)
{
v___x_3097_ = v___x_3094_;
goto v_reusejp_3096_;
}
else
{
lean_object* v_reuseFailAlloc_3098_; 
v_reuseFailAlloc_3098_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3098_, 0, v_a_3092_);
v___x_3097_ = v_reuseFailAlloc_3098_;
goto v_reusejp_3096_;
}
v_reusejp_3096_:
{
return v___x_3097_;
}
}
}
}
else
{
lean_object* v_val_3100_; 
lean_dec(v_declName_2869_);
v_val_3100_ = lean_ctor_get(v_a_3089_, 0);
lean_inc(v_val_3100_);
lean_dec_ref_known(v_a_3089_, 1);
v_decl_3043_ = v_val_3100_;
v___y_3044_ = v_a_2870_;
v___y_3045_ = v_a_2871_;
v___y_3046_ = v_a_2872_;
v___y_3047_ = v_a_2873_;
goto v___jp_3042_;
}
}
else
{
lean_object* v_a_3101_; lean_object* v___x_3103_; uint8_t v_isShared_3104_; uint8_t v_isSharedCheck_3108_; 
lean_dec(v_name_2879_);
lean_dec(v_declName_2869_);
v_a_3101_ = lean_ctor_get(v___x_3088_, 0);
v_isSharedCheck_3108_ = !lean_is_exclusive(v___x_3088_);
if (v_isSharedCheck_3108_ == 0)
{
v___x_3103_ = v___x_3088_;
v_isShared_3104_ = v_isSharedCheck_3108_;
goto v_resetjp_3102_;
}
else
{
lean_inc(v_a_3101_);
lean_dec(v___x_3088_);
v___x_3103_ = lean_box(0);
v_isShared_3104_ = v_isSharedCheck_3108_;
goto v_resetjp_3102_;
}
v_resetjp_3102_:
{
lean_object* v___x_3106_; 
if (v_isShared_3104_ == 0)
{
v___x_3106_ = v___x_3103_;
goto v_reusejp_3105_;
}
else
{
lean_object* v_reuseFailAlloc_3107_; 
v_reuseFailAlloc_3107_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3107_, 0, v_a_3101_);
v___x_3106_ = v_reuseFailAlloc_3107_;
goto v_reusejp_3105_;
}
v_reusejp_3105_:
{
return v___x_3106_;
}
}
}
}
else
{
goto v___jp_3015_;
}
v___jp_3042_:
{
lean_object* v___x_3048_; lean_object* v___x_3049_; 
v___x_3048_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3048_, 0, v_decl_3043_);
v___x_3049_ = l_Lean_addDecl(v___x_3048_, v___x_3041_, v___y_3046_, v___y_3047_);
if (lean_obj_tag(v___x_3049_) == 0)
{
lean_object* v___x_3050_; lean_object* v___x_3051_; lean_object* v_env_3052_; lean_object* v_nextMacroScope_3053_; lean_object* v_ngen_3054_; lean_object* v_auxDeclNGen_3055_; lean_object* v_traceState_3056_; lean_object* v_recordedDeps_3057_; lean_object* v_messages_3058_; lean_object* v_infoState_3059_; lean_object* v_snapshotTasks_3060_; lean_object* v___x_3062_; uint8_t v_isShared_3063_; uint8_t v_isSharedCheck_3086_; 
lean_dec_ref_known(v___x_3049_, 1);
lean_inc(v_name_2879_);
v___x_3050_ = l_Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0(v_name_2879_, v___y_3044_, v___y_3045_, v___y_3046_, v___y_3047_);
lean_dec_ref(v___x_3050_);
v___x_3051_ = lean_st_ref_take(v___y_3047_);
v_env_3052_ = lean_ctor_get(v___x_3051_, 0);
v_nextMacroScope_3053_ = lean_ctor_get(v___x_3051_, 1);
v_ngen_3054_ = lean_ctor_get(v___x_3051_, 2);
v_auxDeclNGen_3055_ = lean_ctor_get(v___x_3051_, 3);
v_traceState_3056_ = lean_ctor_get(v___x_3051_, 4);
v_recordedDeps_3057_ = lean_ctor_get(v___x_3051_, 6);
v_messages_3058_ = lean_ctor_get(v___x_3051_, 7);
v_infoState_3059_ = lean_ctor_get(v___x_3051_, 8);
v_snapshotTasks_3060_ = lean_ctor_get(v___x_3051_, 9);
v_isSharedCheck_3086_ = !lean_is_exclusive(v___x_3051_);
if (v_isSharedCheck_3086_ == 0)
{
lean_object* v_unused_3087_; 
v_unused_3087_ = lean_ctor_get(v___x_3051_, 5);
lean_dec(v_unused_3087_);
v___x_3062_ = v___x_3051_;
v_isShared_3063_ = v_isSharedCheck_3086_;
goto v_resetjp_3061_;
}
else
{
lean_inc(v_snapshotTasks_3060_);
lean_inc(v_infoState_3059_);
lean_inc(v_messages_3058_);
lean_inc(v_recordedDeps_3057_);
lean_inc(v_traceState_3056_);
lean_inc(v_auxDeclNGen_3055_);
lean_inc(v_ngen_3054_);
lean_inc(v_nextMacroScope_3053_);
lean_inc(v_env_3052_);
lean_dec(v___x_3051_);
v___x_3062_ = lean_box(0);
v_isShared_3063_ = v_isSharedCheck_3086_;
goto v_resetjp_3061_;
}
v_resetjp_3061_:
{
lean_object* v___x_3064_; lean_object* v___x_3065_; lean_object* v___x_3067_; 
lean_inc(v_name_2879_);
v___x_3064_ = l_Lean_markAuxRecursor(v_env_3052_, v_name_2879_);
v___x_3065_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1);
if (v_isShared_3063_ == 0)
{
lean_ctor_set(v___x_3062_, 5, v___x_3065_);
lean_ctor_set(v___x_3062_, 0, v___x_3064_);
v___x_3067_ = v___x_3062_;
goto v_reusejp_3066_;
}
else
{
lean_object* v_reuseFailAlloc_3085_; 
v_reuseFailAlloc_3085_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3085_, 0, v___x_3064_);
lean_ctor_set(v_reuseFailAlloc_3085_, 1, v_nextMacroScope_3053_);
lean_ctor_set(v_reuseFailAlloc_3085_, 2, v_ngen_3054_);
lean_ctor_set(v_reuseFailAlloc_3085_, 3, v_auxDeclNGen_3055_);
lean_ctor_set(v_reuseFailAlloc_3085_, 4, v_traceState_3056_);
lean_ctor_set(v_reuseFailAlloc_3085_, 5, v___x_3065_);
lean_ctor_set(v_reuseFailAlloc_3085_, 6, v_recordedDeps_3057_);
lean_ctor_set(v_reuseFailAlloc_3085_, 7, v_messages_3058_);
lean_ctor_set(v_reuseFailAlloc_3085_, 8, v_infoState_3059_);
lean_ctor_set(v_reuseFailAlloc_3085_, 9, v_snapshotTasks_3060_);
v___x_3067_ = v_reuseFailAlloc_3085_;
goto v_reusejp_3066_;
}
v_reusejp_3066_:
{
lean_object* v___x_3068_; lean_object* v___x_3069_; lean_object* v_mctx_3070_; lean_object* v_zetaDeltaFVarIds_3071_; lean_object* v_postponed_3072_; lean_object* v_diag_3073_; lean_object* v___x_3075_; uint8_t v_isShared_3076_; uint8_t v_isSharedCheck_3083_; 
v___x_3068_ = lean_st_ref_put(v___y_3047_, v___x_3067_);
v___x_3069_ = lean_st_ref_take(v___y_3045_);
v_mctx_3070_ = lean_ctor_get(v___x_3069_, 0);
v_zetaDeltaFVarIds_3071_ = lean_ctor_get(v___x_3069_, 2);
v_postponed_3072_ = lean_ctor_get(v___x_3069_, 3);
v_diag_3073_ = lean_ctor_get(v___x_3069_, 4);
v_isSharedCheck_3083_ = !lean_is_exclusive(v___x_3069_);
if (v_isSharedCheck_3083_ == 0)
{
lean_object* v_unused_3084_; 
v_unused_3084_ = lean_ctor_get(v___x_3069_, 1);
lean_dec(v_unused_3084_);
v___x_3075_ = v___x_3069_;
v_isShared_3076_ = v_isSharedCheck_3083_;
goto v_resetjp_3074_;
}
else
{
lean_inc(v_diag_3073_);
lean_inc(v_postponed_3072_);
lean_inc(v_zetaDeltaFVarIds_3071_);
lean_inc(v_mctx_3070_);
lean_dec(v___x_3069_);
v___x_3075_ = lean_box(0);
v_isShared_3076_ = v_isSharedCheck_3083_;
goto v_resetjp_3074_;
}
v_resetjp_3074_:
{
lean_object* v___x_3077_; lean_object* v___x_3079_; 
v___x_3077_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6);
if (v_isShared_3076_ == 0)
{
lean_ctor_set(v___x_3075_, 1, v___x_3077_);
v___x_3079_ = v___x_3075_;
goto v_reusejp_3078_;
}
else
{
lean_object* v_reuseFailAlloc_3082_; 
v_reuseFailAlloc_3082_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3082_, 0, v_mctx_3070_);
lean_ctor_set(v_reuseFailAlloc_3082_, 1, v___x_3077_);
lean_ctor_set(v_reuseFailAlloc_3082_, 2, v_zetaDeltaFVarIds_3071_);
lean_ctor_set(v_reuseFailAlloc_3082_, 3, v_postponed_3072_);
lean_ctor_set(v_reuseFailAlloc_3082_, 4, v_diag_3073_);
v___x_3079_ = v_reuseFailAlloc_3082_;
goto v_reusejp_3078_;
}
v_reusejp_3078_:
{
lean_object* v___x_3080_; lean_object* v___x_3081_; 
v___x_3080_ = lean_st_ref_put(v___y_3045_, v___x_3079_);
v___x_3081_ = l_Lean_enableRealizationsForConst(v_name_2879_, v___y_3046_, v___y_3047_);
return v___x_3081_;
}
}
}
}
}
else
{
lean_dec(v_name_2879_);
return v___x_3049_;
}
}
}
else
{
goto v___jp_3015_;
}
v___jp_2952_:
{
lean_object* v___x_2956_; double v___x_2957_; double v___x_2958_; lean_object* v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2961_; lean_object* v___x_2962_; lean_object* v___x_2963_; 
v___x_2956_ = lean_io_get_num_heartbeats();
v___x_2957_ = lean_float_of_nat(v___y_2953_);
lean_dec(v___y_2953_);
v___x_2958_ = lean_float_of_nat(v___x_2956_);
lean_dec(v___x_2956_);
v___x_2959_ = lean_box_float(v___x_2957_);
v___x_2960_ = lean_box_float(v___x_2958_);
v___x_2961_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2961_, 0, v___x_2959_);
lean_ctor_set(v___x_2961_, 1, v___x_2960_);
v___x_2962_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2962_, 0, v_a_2955_);
lean_ctor_set(v___x_2962_, 1, v___x_2961_);
v___x_2963_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5(v___x_2948_, v_hasTrace_2878_, v___x_2949_, v_options_2876_, v___x_2951_, v___y_2954_, v___f_2947_, v___x_2962_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
return v___x_2963_;
}
v___jp_2964_:
{
lean_object* v___x_2968_; 
v___x_2968_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2968_, 0, v_a_2967_);
v___y_2953_ = v___y_2965_;
v___y_2954_ = v___y_2966_;
v_a_2955_ = v___x_2968_;
goto v___jp_2952_;
}
v___jp_2969_:
{
if (lean_obj_tag(v___y_2972_) == 0)
{
lean_object* v_a_2973_; lean_object* v___x_2975_; uint8_t v_isShared_2976_; uint8_t v_isSharedCheck_2980_; 
v_a_2973_ = lean_ctor_get(v___y_2972_, 0);
v_isSharedCheck_2980_ = !lean_is_exclusive(v___y_2972_);
if (v_isSharedCheck_2980_ == 0)
{
v___x_2975_ = v___y_2972_;
v_isShared_2976_ = v_isSharedCheck_2980_;
goto v_resetjp_2974_;
}
else
{
lean_inc(v_a_2973_);
lean_dec(v___y_2972_);
v___x_2975_ = lean_box(0);
v_isShared_2976_ = v_isSharedCheck_2980_;
goto v_resetjp_2974_;
}
v_resetjp_2974_:
{
lean_object* v___x_2978_; 
if (v_isShared_2976_ == 0)
{
lean_ctor_set_tag(v___x_2975_, 1);
v___x_2978_ = v___x_2975_;
goto v_reusejp_2977_;
}
else
{
lean_object* v_reuseFailAlloc_2979_; 
v_reuseFailAlloc_2979_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2979_, 0, v_a_2973_);
v___x_2978_ = v_reuseFailAlloc_2979_;
goto v_reusejp_2977_;
}
v_reusejp_2977_:
{
v___y_2953_ = v___y_2970_;
v___y_2954_ = v___y_2971_;
v_a_2955_ = v___x_2978_;
goto v___jp_2952_;
}
}
}
else
{
lean_object* v_a_2981_; 
v_a_2981_ = lean_ctor_get(v___y_2972_, 0);
lean_inc(v_a_2981_);
lean_dec_ref_known(v___y_2972_, 1);
v___y_2965_ = v___y_2970_;
v___y_2966_ = v___y_2971_;
v_a_2967_ = v_a_2981_;
goto v___jp_2964_;
}
}
v___jp_2982_:
{
lean_object* v___x_2986_; double v___x_2987_; double v___x_2988_; double v___x_2989_; double v___x_2990_; double v___x_2991_; lean_object* v___x_2992_; lean_object* v___x_2993_; lean_object* v___x_2994_; lean_object* v___x_2995_; lean_object* v___x_2996_; 
v___x_2986_ = lean_io_mono_nanos_now();
v___x_2987_ = lean_float_of_nat(v___y_2983_);
lean_dec(v___y_2983_);
v___x_2988_ = lean_float_once(&l_Lean_mkCasesOn___closed__7, &l_Lean_mkCasesOn___closed__7_once, _init_l_Lean_mkCasesOn___closed__7);
v___x_2989_ = lean_float_div(v___x_2987_, v___x_2988_);
v___x_2990_ = lean_float_of_nat(v___x_2986_);
lean_dec(v___x_2986_);
v___x_2991_ = lean_float_div(v___x_2990_, v___x_2988_);
v___x_2992_ = lean_box_float(v___x_2989_);
v___x_2993_ = lean_box_float(v___x_2991_);
v___x_2994_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2994_, 0, v___x_2992_);
lean_ctor_set(v___x_2994_, 1, v___x_2993_);
v___x_2995_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2995_, 0, v_a_2985_);
lean_ctor_set(v___x_2995_, 1, v___x_2994_);
v___x_2996_ = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5(v___x_2948_, v_hasTrace_2878_, v___x_2949_, v_options_2876_, v___x_2951_, v___y_2984_, v___f_2947_, v___x_2995_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
return v___x_2996_;
}
v___jp_2997_:
{
lean_object* v___x_3001_; 
v___x_3001_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3001_, 0, v_a_3000_);
v___y_2983_ = v___y_2998_;
v___y_2984_ = v___y_2999_;
v_a_2985_ = v___x_3001_;
goto v___jp_2982_;
}
v___jp_3002_:
{
if (lean_obj_tag(v___y_3005_) == 0)
{
lean_object* v_a_3006_; lean_object* v___x_3008_; uint8_t v_isShared_3009_; uint8_t v_isSharedCheck_3013_; 
v_a_3006_ = lean_ctor_get(v___y_3005_, 0);
v_isSharedCheck_3013_ = !lean_is_exclusive(v___y_3005_);
if (v_isSharedCheck_3013_ == 0)
{
v___x_3008_ = v___y_3005_;
v_isShared_3009_ = v_isSharedCheck_3013_;
goto v_resetjp_3007_;
}
else
{
lean_inc(v_a_3006_);
lean_dec(v___y_3005_);
v___x_3008_ = lean_box(0);
v_isShared_3009_ = v_isSharedCheck_3013_;
goto v_resetjp_3007_;
}
v_resetjp_3007_:
{
lean_object* v___x_3011_; 
if (v_isShared_3009_ == 0)
{
lean_ctor_set_tag(v___x_3008_, 1);
v___x_3011_ = v___x_3008_;
goto v_reusejp_3010_;
}
else
{
lean_object* v_reuseFailAlloc_3012_; 
v_reuseFailAlloc_3012_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3012_, 0, v_a_3006_);
v___x_3011_ = v_reuseFailAlloc_3012_;
goto v_reusejp_3010_;
}
v_reusejp_3010_:
{
v___y_2983_ = v___y_3003_;
v___y_2984_ = v___y_3004_;
v_a_2985_ = v___x_3011_;
goto v___jp_2982_;
}
}
}
else
{
lean_object* v_a_3014_; 
v_a_3014_ = lean_ctor_get(v___y_3005_, 0);
lean_inc(v_a_3014_);
lean_dec_ref_known(v___y_3005_, 1);
v___y_2998_ = v___y_3003_;
v___y_2999_ = v___y_3004_;
v_a_3000_ = v_a_3014_;
goto v___jp_2997_;
}
}
v___jp_3015_:
{
lean_object* v___x_3016_; lean_object* v_a_3017_; lean_object* v___x_3018_; uint8_t v___x_3019_; 
v___x_3016_ = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_mkCasesOn_spec__3___redArg(v_a_2873_);
v_a_3017_ = lean_ctor_get(v___x_3016_, 0);
lean_inc(v_a_3017_);
lean_dec_ref(v___x_3016_);
v___x_3018_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3019_ = l_Lean_Option_get___at___00Lean_mkCasesOn_spec__4(v_options_2876_, v___x_3018_);
if (v___x_3019_ == 0)
{
lean_object* v___x_3020_; lean_object* v___x_3021_; 
v___x_3020_ = lean_io_mono_nanos_now();
lean_inc(v_declName_2869_);
v___x_3021_ = l_Lean_mkCasesOnViaProjs_x3f(v_declName_2869_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
if (lean_obj_tag(v___x_3021_) == 0)
{
lean_object* v_a_3022_; 
v_a_3022_ = lean_ctor_get(v___x_3021_, 0);
lean_inc(v_a_3022_);
lean_dec_ref_known(v___x_3021_, 1);
if (lean_obj_tag(v_a_3022_) == 0)
{
lean_object* v___x_3023_; 
v___x_3023_ = l_Lean_mkCasesOnFromRec(v_declName_2869_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
if (lean_obj_tag(v___x_3023_) == 0)
{
lean_object* v_a_3024_; lean_object* v___x_3025_; 
v_a_3024_ = lean_ctor_get(v___x_3023_, 0);
lean_inc(v_a_3024_);
lean_dec_ref_known(v___x_3023_, 1);
v___x_3025_ = l_Lean_mkCasesOn___lam__2(v___x_3019_, v_name_2879_, v_a_3024_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
v___y_3003_ = v___x_3020_;
v___y_3004_ = v_a_3017_;
v___y_3005_ = v___x_3025_;
goto v___jp_3002_;
}
else
{
lean_object* v_a_3026_; 
lean_dec(v_name_2879_);
v_a_3026_ = lean_ctor_get(v___x_3023_, 0);
lean_inc(v_a_3026_);
lean_dec_ref_known(v___x_3023_, 1);
v___y_2998_ = v___x_3020_;
v___y_2999_ = v_a_3017_;
v_a_3000_ = v_a_3026_;
goto v___jp_2997_;
}
}
else
{
lean_object* v_val_3027_; lean_object* v___x_3028_; 
lean_dec(v_declName_2869_);
v_val_3027_ = lean_ctor_get(v_a_3022_, 0);
lean_inc(v_val_3027_);
lean_dec_ref_known(v_a_3022_, 1);
v___x_3028_ = l_Lean_mkCasesOn___lam__2(v___x_3019_, v_name_2879_, v_val_3027_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
v___y_3003_ = v___x_3020_;
v___y_3004_ = v_a_3017_;
v___y_3005_ = v___x_3028_;
goto v___jp_3002_;
}
}
else
{
lean_object* v_a_3029_; 
lean_dec(v_name_2879_);
lean_dec(v_declName_2869_);
v_a_3029_ = lean_ctor_get(v___x_3021_, 0);
lean_inc(v_a_3029_);
lean_dec_ref_known(v___x_3021_, 1);
v___y_2998_ = v___x_3020_;
v___y_2999_ = v_a_3017_;
v_a_3000_ = v_a_3029_;
goto v___jp_2997_;
}
}
else
{
lean_object* v___x_3030_; lean_object* v___x_3031_; 
v___x_3030_ = lean_io_get_num_heartbeats();
lean_inc(v_declName_2869_);
v___x_3031_ = l_Lean_mkCasesOnViaProjs_x3f(v_declName_2869_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
if (lean_obj_tag(v___x_3031_) == 0)
{
lean_object* v_a_3032_; 
v_a_3032_ = lean_ctor_get(v___x_3031_, 0);
lean_inc(v_a_3032_);
lean_dec_ref_known(v___x_3031_, 1);
if (lean_obj_tag(v_a_3032_) == 0)
{
lean_object* v___x_3033_; 
v___x_3033_ = l_Lean_mkCasesOnFromRec(v_declName_2869_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
if (lean_obj_tag(v___x_3033_) == 0)
{
lean_object* v_a_3034_; lean_object* v___x_3035_; 
v_a_3034_ = lean_ctor_get(v___x_3033_, 0);
lean_inc(v_a_3034_);
lean_dec_ref_known(v___x_3033_, 1);
v___x_3035_ = l_Lean_mkCasesOn___lam__1(v_name_2879_, v_a_3034_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
v___y_2970_ = v___x_3030_;
v___y_2971_ = v_a_3017_;
v___y_2972_ = v___x_3035_;
goto v___jp_2969_;
}
else
{
lean_object* v_a_3036_; 
lean_dec(v_name_2879_);
v_a_3036_ = lean_ctor_get(v___x_3033_, 0);
lean_inc(v_a_3036_);
lean_dec_ref_known(v___x_3033_, 1);
v___y_2965_ = v___x_3030_;
v___y_2966_ = v_a_3017_;
v_a_2967_ = v_a_3036_;
goto v___jp_2964_;
}
}
else
{
lean_object* v_val_3037_; lean_object* v___x_3038_; 
lean_dec(v_declName_2869_);
v_val_3037_ = lean_ctor_get(v_a_3032_, 0);
lean_inc(v_val_3037_);
lean_dec_ref_known(v_a_3032_, 1);
v___x_3038_ = l_Lean_mkCasesOn___lam__1(v_name_2879_, v_val_3037_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
v___y_2970_ = v___x_3030_;
v___y_2971_ = v_a_3017_;
v___y_2972_ = v___x_3038_;
goto v___jp_2969_;
}
}
else
{
lean_object* v_a_3039_; 
lean_dec(v_name_2879_);
lean_dec(v_declName_2869_);
v_a_3039_ = lean_ctor_get(v___x_3031_, 0);
lean_inc(v_a_3039_);
lean_dec_ref_known(v___x_3031_, 1);
v___y_2965_ = v___x_3030_;
v___y_2966_ = v_a_3017_;
v_a_2967_ = v_a_3039_;
goto v___jp_2964_;
}
}
}
}
v___jp_2880_:
{
lean_object* v___x_2886_; lean_object* v___x_2887_; 
v___x_2886_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2886_, 0, v_decl_2881_);
v___x_2887_ = l_Lean_addDecl(v___x_2886_, v_hasTrace_2878_, v___y_2884_, v___y_2885_);
if (lean_obj_tag(v___x_2887_) == 0)
{
lean_object* v___x_2888_; lean_object* v___x_2889_; lean_object* v_env_2890_; lean_object* v_nextMacroScope_2891_; lean_object* v_ngen_2892_; lean_object* v_auxDeclNGen_2893_; lean_object* v_traceState_2894_; lean_object* v_recordedDeps_2895_; lean_object* v_messages_2896_; lean_object* v_infoState_2897_; lean_object* v_snapshotTasks_2898_; lean_object* v___x_2900_; uint8_t v_isShared_2901_; uint8_t v_isSharedCheck_2924_; 
lean_dec_ref_known(v___x_2887_, 1);
lean_inc(v_name_2879_);
v___x_2888_ = l_Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0(v_name_2879_, v___y_2882_, v___y_2883_, v___y_2884_, v___y_2885_);
lean_dec_ref(v___x_2888_);
v___x_2889_ = lean_st_ref_take(v___y_2885_);
v_env_2890_ = lean_ctor_get(v___x_2889_, 0);
v_nextMacroScope_2891_ = lean_ctor_get(v___x_2889_, 1);
v_ngen_2892_ = lean_ctor_get(v___x_2889_, 2);
v_auxDeclNGen_2893_ = lean_ctor_get(v___x_2889_, 3);
v_traceState_2894_ = lean_ctor_get(v___x_2889_, 4);
v_recordedDeps_2895_ = lean_ctor_get(v___x_2889_, 6);
v_messages_2896_ = lean_ctor_get(v___x_2889_, 7);
v_infoState_2897_ = lean_ctor_get(v___x_2889_, 8);
v_snapshotTasks_2898_ = lean_ctor_get(v___x_2889_, 9);
v_isSharedCheck_2924_ = !lean_is_exclusive(v___x_2889_);
if (v_isSharedCheck_2924_ == 0)
{
lean_object* v_unused_2925_; 
v_unused_2925_ = lean_ctor_get(v___x_2889_, 5);
lean_dec(v_unused_2925_);
v___x_2900_ = v___x_2889_;
v_isShared_2901_ = v_isSharedCheck_2924_;
goto v_resetjp_2899_;
}
else
{
lean_inc(v_snapshotTasks_2898_);
lean_inc(v_infoState_2897_);
lean_inc(v_messages_2896_);
lean_inc(v_recordedDeps_2895_);
lean_inc(v_traceState_2894_);
lean_inc(v_auxDeclNGen_2893_);
lean_inc(v_ngen_2892_);
lean_inc(v_nextMacroScope_2891_);
lean_inc(v_env_2890_);
lean_dec(v___x_2889_);
v___x_2900_ = lean_box(0);
v_isShared_2901_ = v_isSharedCheck_2924_;
goto v_resetjp_2899_;
}
v_resetjp_2899_:
{
lean_object* v___x_2902_; lean_object* v___x_2903_; lean_object* v___x_2905_; 
lean_inc(v_name_2879_);
v___x_2902_ = l_Lean_markAuxRecursor(v_env_2890_, v_name_2879_);
v___x_2903_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__1);
if (v_isShared_2901_ == 0)
{
lean_ctor_set(v___x_2900_, 5, v___x_2903_);
lean_ctor_set(v___x_2900_, 0, v___x_2902_);
v___x_2905_ = v___x_2900_;
goto v_reusejp_2904_;
}
else
{
lean_object* v_reuseFailAlloc_2923_; 
v_reuseFailAlloc_2923_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2923_, 0, v___x_2902_);
lean_ctor_set(v_reuseFailAlloc_2923_, 1, v_nextMacroScope_2891_);
lean_ctor_set(v_reuseFailAlloc_2923_, 2, v_ngen_2892_);
lean_ctor_set(v_reuseFailAlloc_2923_, 3, v_auxDeclNGen_2893_);
lean_ctor_set(v_reuseFailAlloc_2923_, 4, v_traceState_2894_);
lean_ctor_set(v_reuseFailAlloc_2923_, 5, v___x_2903_);
lean_ctor_set(v_reuseFailAlloc_2923_, 6, v_recordedDeps_2895_);
lean_ctor_set(v_reuseFailAlloc_2923_, 7, v_messages_2896_);
lean_ctor_set(v_reuseFailAlloc_2923_, 8, v_infoState_2897_);
lean_ctor_set(v_reuseFailAlloc_2923_, 9, v_snapshotTasks_2898_);
v___x_2905_ = v_reuseFailAlloc_2923_;
goto v_reusejp_2904_;
}
v_reusejp_2904_:
{
lean_object* v___x_2906_; lean_object* v___x_2907_; lean_object* v_mctx_2908_; lean_object* v_zetaDeltaFVarIds_2909_; lean_object* v_postponed_2910_; lean_object* v_diag_2911_; lean_object* v___x_2913_; uint8_t v_isShared_2914_; uint8_t v_isSharedCheck_2921_; 
v___x_2906_ = lean_st_ref_put(v___y_2885_, v___x_2905_);
v___x_2907_ = lean_st_ref_take(v___y_2883_);
v_mctx_2908_ = lean_ctor_get(v___x_2907_, 0);
v_zetaDeltaFVarIds_2909_ = lean_ctor_get(v___x_2907_, 2);
v_postponed_2910_ = lean_ctor_get(v___x_2907_, 3);
v_diag_2911_ = lean_ctor_get(v___x_2907_, 4);
v_isSharedCheck_2921_ = !lean_is_exclusive(v___x_2907_);
if (v_isSharedCheck_2921_ == 0)
{
lean_object* v_unused_2922_; 
v_unused_2922_ = lean_ctor_get(v___x_2907_, 1);
lean_dec(v_unused_2922_);
v___x_2913_ = v___x_2907_;
v_isShared_2914_ = v_isSharedCheck_2921_;
goto v_resetjp_2912_;
}
else
{
lean_inc(v_diag_2911_);
lean_inc(v_postponed_2910_);
lean_inc(v_zetaDeltaFVarIds_2909_);
lean_inc(v_mctx_2908_);
lean_dec(v___x_2907_);
v___x_2913_ = lean_box(0);
v_isShared_2914_ = v_isSharedCheck_2921_;
goto v_resetjp_2912_;
}
v_resetjp_2912_:
{
lean_object* v___x_2915_; lean_object* v___x_2917_; 
v___x_2915_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__6);
if (v_isShared_2914_ == 0)
{
lean_ctor_set(v___x_2913_, 1, v___x_2915_);
v___x_2917_ = v___x_2913_;
goto v_reusejp_2916_;
}
else
{
lean_object* v_reuseFailAlloc_2920_; 
v_reuseFailAlloc_2920_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2920_, 0, v_mctx_2908_);
lean_ctor_set(v_reuseFailAlloc_2920_, 1, v___x_2915_);
lean_ctor_set(v_reuseFailAlloc_2920_, 2, v_zetaDeltaFVarIds_2909_);
lean_ctor_set(v_reuseFailAlloc_2920_, 3, v_postponed_2910_);
lean_ctor_set(v_reuseFailAlloc_2920_, 4, v_diag_2911_);
v___x_2917_ = v_reuseFailAlloc_2920_;
goto v_reusejp_2916_;
}
v_reusejp_2916_:
{
lean_object* v___x_2918_; lean_object* v___x_2919_; 
v___x_2918_ = lean_st_ref_put(v___y_2883_, v___x_2917_);
v___x_2919_ = l_Lean_enableRealizationsForConst(v_name_2879_, v___y_2884_, v___y_2885_);
return v___x_2919_;
}
}
}
}
}
else
{
lean_dec(v_name_2879_);
return v___x_2887_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOn___boxed(lean_object* v_declName_3109_, lean_object* v_a_3110_, lean_object* v_a_3111_, lean_object* v_a_3112_, lean_object* v_a_3113_, lean_object* v_a_3114_){
_start:
{
lean_object* v_res_3115_; 
v_res_3115_ = l_Lean_mkCasesOn(v_declName_3109_, v_a_3110_, v_a_3111_, v_a_3112_, v_a_3113_);
lean_dec(v_a_3113_);
lean_dec_ref(v_a_3112_);
lean_dec(v_a_3111_);
lean_dec_ref(v_a_3110_);
return v_res_3115_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1_spec__2(lean_object* v_00_u03b2_3116_){
_start:
{
lean_object* v___x_3117_; 
v___x_3117_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__2);
return v___x_3117_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1___redArg(){
_start:
{
lean_object* v___x_3119_; 
v___x_3119_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__2);
return v___x_3119_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1___redArg___boxed(lean_object* v___dummy_3120_){
_start:
{
lean_object* v_res_3121_; 
v_res_3121_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1___redArg();
return v_res_3121_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOn_spec__1(lean_object* v_00_u03b2_3122_){
_start:
{
lean_object* v___x_3123_; 
v___x_3123_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg___closed__2);
return v___x_3123_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__8(lean_object* v_00_u03b1_3124_, lean_object* v_x_3125_, lean_object* v___y_3126_, lean_object* v___y_3127_, lean_object* v___y_3128_, lean_object* v___y_3129_){
_start:
{
lean_object* v___x_3131_; 
v___x_3131_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__8___redArg(v_x_3125_);
return v___x_3131_;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__8___boxed(lean_object* v_00_u03b1_3132_, lean_object* v_x_3133_, lean_object* v___y_3134_, lean_object* v___y_3135_, lean_object* v___y_3136_, lean_object* v___y_3137_, lean_object* v___y_3138_){
_start:
{
lean_object* v_res_3139_; 
v_res_3139_ = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_mkCasesOn_spec__5_spec__8(v_00_u03b1_3132_, v_x_3133_, v___y_3134_, v___y_3135_, v___y_3136_, v___y_3137_);
lean_dec(v___y_3137_);
lean_dec_ref(v___y_3136_);
lean_dec(v___y_3135_);
lean_dec_ref(v___y_3134_);
return v_res_3139_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0(lean_object* v_declName_3140_, uint8_t v_s_3141_, lean_object* v___y_3142_, lean_object* v___y_3143_, lean_object* v___y_3144_, lean_object* v___y_3145_){
_start:
{
lean_object* v___x_3147_; 
v___x_3147_ = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___redArg(v_declName_3140_, v_s_3141_, v___y_3143_, v___y_3145_);
return v___x_3147_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0___boxed(lean_object* v_declName_3148_, lean_object* v_s_3149_, lean_object* v___y_3150_, lean_object* v___y_3151_, lean_object* v___y_3152_, lean_object* v___y_3153_, lean_object* v___y_3154_){
_start:
{
uint8_t v_s_boxed_3155_; lean_object* v_res_3156_; 
v_s_boxed_3155_ = lean_unbox(v_s_3149_);
v_res_3156_ = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOn_spec__0_spec__0(v_declName_3148_, v_s_boxed_3155_, v___y_3150_, v___y_3151_, v___y_3152_, v___y_3153_);
lean_dec(v___y_3153_);
lean_dec_ref(v___y_3152_);
lean_dec(v___y_3151_);
lean_dec_ref(v___y_3150_);
return v_res_3156_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3217_; uint8_t v___x_3218_; lean_object* v___x_3219_; lean_object* v___x_3220_; 
v___x_3217_ = ((lean_object*)(l_Lean_mkCasesOn___closed__2));
v___x_3218_ = 0;
v___x_3219_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn___closed__24_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_));
v___x_3220_ = l_Lean_registerTraceClass(v___x_3217_, v___x_3218_, v___x_3219_);
return v___x_3220_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2____boxed(lean_object* v_a_3221_){
_start:
{
lean_object* v_res_3222_; 
v_res_3222_ = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_();
return v_res_3222_;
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
res = l___private_Lean_Meta_Constructions_CasesOn_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CasesOn_989523109____hygCtx___hyg_2_();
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
