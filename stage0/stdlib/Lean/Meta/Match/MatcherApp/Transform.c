// Lean compiler output
// Module: Lean.Meta.Match.MatcherApp.Transform
// Imports: public import Lean.Meta.Match.MatcherApp.Basic public import Lean.Meta.Match.MatchEqsExt public import Lean.Meta.Match.AltTelescopes public import Lean.Meta.AppBuilder import Lean.Meta.Tactic.Split import Lean.Meta.Tactic.Refl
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
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Meta_Match_Extension_getMatcherInfo_x3f(lean_object*, lean_object*);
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
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_whnfForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_withLocalDeclNoLocalInstanceUpdate___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Meta_MatcherApp_altNumParams(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getRevArg_x21(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isTypeCorrect(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_kabstract(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_empty___redArg();
lean_object* l_Array_zip___redArg(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l_Lean_LocalContext_setUserName(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_warningAsError;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
lean_object* l_Lean_Meta_getLevel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLambdaFVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
struct lean_results_1 l_Lean_FVarId_getUserName___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateLambda(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
uint32_t l_Lean_Expr_approxDepth(lean_object*);
uint8_t lean_uint32_dec_lt(uint32_t, uint32_t);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_find_ext_expr(lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateLambda___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_lambdaTelescope___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Meta_forallBoundedTelescope___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Array_instInhabited___redArg();
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_FVarId_getUserName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkHEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_isCasesOnRecursor(lean_object*, lean_object*);
struct lean_results_1 l_Lean_mkArrow(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isHEq(lean_object*);
lean_object* l_Lean_Meta_mkEqHEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
lean_object* l_Lean_Meta_isProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_WellFounded_opaqueFix_u2083___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_inferArgumentTypesN___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_Meta_check___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mapErrorImp___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkAppM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Match_forallAltVarsTelescope___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Lean_Meta_Match_getSplitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_Meta_Match_MatcherInfo_getNumDiscrEqs(lean_object*);
lean_object* l_Lean_Meta_getMatcherInfo_x3f___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_replaceFVar(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_Split_simpMatchTarget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_refl(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqMPR(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_admit(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_arrowDomainsN(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_Meta_MatcherApp_toExpr(lean_object*);
struct lean_results_1 l_Lean_mkArrowN(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_succ___override(lean_object*);
struct lean_results_1 l_Lean_Meta_inferArgumentTypesN(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Match_getSplitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqHEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__0(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "unexpected type at MatcherApp.addArg"};
static const lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__1;
static const lean_string_object l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 81, .m_capacity = 81, .m_length = 80, .m_data = "unexpected matcher application, insufficient number of parameters in alternative"};
static const lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__2 = (const lean_object*)&l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__3;
static const lean_string_object l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 55, .m_capacity = 55, .m_length = 54, .m_data = "unexpected matcher application, alternative must have "};
static const lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__4 = (const lean_object*)&l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__5;
static const lean_string_object l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = " parameters"};
static const lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__6 = (const lean_object*)&l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 90, .m_capacity = 90, .m_length = 89, .m_data = "failed to add argument to matcher application, argument type was not refined by `casesOn`"};
static const lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___closed__0 = (const lean_object*)&l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_MatcherApp_addArg_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_MatcherApp_addArg_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_Meta_MatcherApp_addArg_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_Meta_MatcherApp_addArg_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_MatcherApp_addArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 91, .m_capacity = 91, .m_length = 90, .m_data = "failed to add argument to matcher application, type error when constructing the new motive"};
static const lean_object* l_Lean_Meta_MatcherApp_addArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_MatcherApp_addArg___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_MatcherApp_addArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_addArg___lam__0___closed__1;
static const lean_string_object l_Lean_Meta_MatcherApp_addArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 72, .m_capacity = 72, .m_length = 71, .m_data = "unexpected matcher application, motive must be lambda expression with #"};
static const lean_object* l_Lean_Meta_MatcherApp_addArg___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_MatcherApp_addArg___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_Meta_MatcherApp_addArg___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_addArg___lam__0___closed__3;
static const lean_string_object l_Lean_Meta_MatcherApp_addArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = " arguments"};
static const lean_object* l_Lean_Meta_MatcherApp_addArg___lam__0___closed__4 = (const lean_object*)&l_Lean_Meta_MatcherApp_addArg___lam__0___closed__4_value;
static lean_once_cell_t l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_addArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_addArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_addArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_addArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_addArg_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_addArg_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__4___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__4(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_refineThrough_spec__2(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_refineThrough_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 91, .m_capacity = 91, .m_length = 90, .m_data = "failed to transfer argument through matcher application, alt type must be telescope with #"};
static const lean_object* l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0___closed__0 = (const lean_object*)&l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0___closed__0_value;
static lean_once_cell_t l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0(uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_MatcherApp_refineThrough___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_MatcherApp_refineThrough___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_MatcherApp_refineThrough___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_refineThrough___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_refineThrough___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_MatcherApp_refineThrough_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_MatcherApp_refineThrough_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 101, .m_capacity = 101, .m_length = 100, .m_data = "failed to transfer argument through matcher application, type error when constructing the new motive"};
static const lean_object* l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__0_value;
static lean_once_cell_t l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__1;
static const lean_string_object l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 97, .m_capacity = 97, .m_length = 96, .m_data = "failed to transfer argument through matcher application, motive must be lambda expression with #"};
static const lean_object* l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__2 = (const lean_object*)&l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__2_value;
static lean_once_cell_t l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_refineThrough___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_refineThrough___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_refineThrough(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_refineThrough___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_MatcherApp_refineThrough_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_MatcherApp_refineThrough_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_refineThrough_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_refineThrough_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_withUserNames___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_TransformAltFVars_altParams(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_TransformAltFVars_all(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_transform___redArg___lam__4(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__7(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_transform___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_MatcherApp_transform___redArg___lam__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__9___closed__0 = (const lean_object*)&l_Lean_Meta_MatcherApp_transform___redArg___lam__9___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__12(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_MatcherApp_transform___redArg___lam__16___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__16___closed__0 = (const lean_object*)&l_Lean_Meta_MatcherApp_transform___redArg___lam__16___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__17(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__18(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__19(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__20(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__21___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__22(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__22___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__23(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__24(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__25(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__26(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__26___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__27(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__28(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__29(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__29___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__30(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__31(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__31___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__32(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_transform___redArg___lam__33(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__33___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__35(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__35___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Function"};
static const lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__0 = (const lean_object*)&l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__0_value;
static const lean_string_object l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "const"};
static const lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__1 = (const lean_object*)&l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__1_value;
static const lean_ctor_object l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__0_value),LEAN_SCALAR_PTR_LITERAL(225, 8, 186, 189, 152, 89, 197, 12)}};
static const lean_ctor_object l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__1_value),LEAN_SCALAR_PTR_LITERAL(231, 33, 22, 82, 100, 121, 126, 178)}};
static const lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__2 = (const lean_object*)&l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__2_value;
static const lean_string_object l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Unit"};
static const lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__3 = (const lean_object*)&l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__3_value;
static const lean_ctor_object l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__3_value),LEAN_SCALAR_PTR_LITERAL(230, 84, 106, 234, 91, 210, 120, 136)}};
static const lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__4 = (const lean_object*)&l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__4_value;
static lean_once_cell_t l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__5;
static lean_once_cell_t l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__6;
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__34(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__34___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__36(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__36___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__37(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__38(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__38___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__39(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__39___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__40(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__40___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__41(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__41___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__42(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "unit"};
static const lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__0 = (const lean_object*)&l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__0_value;
static const lean_ctor_object l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__3_value),LEAN_SCALAR_PTR_LITERAL(230, 84, 106, 234, 91, 210, 120, 136)}};
static const lean_ctor_object l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__0_value),LEAN_SCALAR_PTR_LITERAL(87, 186, 243, 194, 96, 12, 218, 7)}};
static const lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__1 = (const lean_object*)&l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__1_value;
static lean_once_cell_t l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__44(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__44___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Lean.Meta.Match.MatcherApp.Transform"};
static const lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__0 = (const lean_object*)&l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__0_value;
static const lean_string_object l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Lean.Meta.MatcherApp.transform"};
static const lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__1 = (const lean_object*)&l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__1_value;
static const lean_string_object l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 67, .m_capacity = 67, .m_length = 66, .m_data = "assertion violation: ys.size == splitterAltInfo.numFields\n        "};
static const lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__2 = (const lean_object*)&l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__2_value;
static lean_once_cell_t l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__43(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__43___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__45(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_MatcherApp_transform___redArg___lam__46___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = "assertion violation: altInfo.numOverlaps = 0\n      "};
static const lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__46___closed__0 = (const lean_object*)&l_Lean_Meta_MatcherApp_transform___redArg___lam__46___closed__0_value;
static lean_once_cell_t l_Lean_Meta_MatcherApp_transform___redArg___lam__46___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__46___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__46(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__46___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__47(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__47___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__48(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__48___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__49(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__49___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__50(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_MatcherApp_transform___redArg___lam__53___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 75, .m_capacity = 75, .m_length = 74, .m_data = "failed to transform matcher, type error when constructing splitter motive:"};
static const lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__53___closed__0 = (const lean_object*)&l_Lean_Meta_MatcherApp_transform___redArg___lam__53___closed__0_value;
static lean_once_cell_t l_Lean_Meta_MatcherApp_transform___redArg___lam__53___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__53___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__53(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__53___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__51(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__51___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__52(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__52___boxed(lean_object**);
static const lean_string_object l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 70, .m_capacity = 70, .m_length = 69, .m_data = "failed to transform matcher, type error when constructing new motive:"};
static const lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__0 = (const lean_object*)&l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__0_value;
static lean_once_cell_t l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__1;
static const lean_string_object l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 83, .m_capacity = 83, .m_length = 82, .m_data = "failed to transform matcher, type error when constructing new pre-splitter motive:"};
static const lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__2 = (const lean_object*)&l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__2_value;
static lean_once_cell_t l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__3;
static const lean_string_object l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "\nfailed with"};
static const lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__4 = (const lean_object*)&l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__4_value;
static lean_once_cell_t l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__5;
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__55(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__55___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__54(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__54___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__56(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__58(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__58___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__57(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__57___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__59(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__59___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__60(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__60___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__61(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "matcher "};
static const lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__0 = (const lean_object*)&l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__0_value;
static lean_once_cell_t l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__1;
static const lean_string_object l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = " has no MatchInfo found"};
static const lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__2 = (const lean_object*)&l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__2_value;
static lean_once_cell_t l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__63(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__63___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__64(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__64___boxed(lean_object**);
static lean_once_cell_t l_Lean_Meta_MatcherApp_transform___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_transform___redArg___closed__0;
static lean_once_cell_t l_Lean_Meta_MatcherApp_transform___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_transform___redArg___closed__1;
static lean_once_cell_t l_Lean_Meta_MatcherApp_transform___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_transform___redArg___closed__2;
static lean_once_cell_t l_Lean_Meta_MatcherApp_transform___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_transform___redArg___closed__3;
static lean_once_cell_t l_Lean_Meta_MatcherApp_transform___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_transform___redArg___closed__4;
static lean_once_cell_t l_Lean_Meta_MatcherApp_transform___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_transform___redArg___closed__5;
static lean_once_cell_t l_Lean_Meta_MatcherApp_transform___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_transform___redArg___closed__6;
static lean_once_cell_t l_Lean_Meta_MatcherApp_transform___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_transform___redArg___closed__7;
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_inferMatchType___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_inferMatchType___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1_spec__11(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1_spec__11___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__6_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__7 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__7_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_MatcherApp_inferMatchType___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Cannot close goal after splitting: "};
static const lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_MatcherApp_inferMatchType___lam__2___closed__0_value;
static lean_once_cell_t l_Lean_Meta_MatcherApp_inferMatchType___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__2___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_inferMatchType___lam__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Type "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__0_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__1;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = " of alternative "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__2_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__3;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = " still depends on "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__4 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__4_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg___lam__0(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__0;
static lean_once_cell_t l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_inferMatchType___lam__3(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__7(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__0;
static const lean_closure_object l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__1 = (const lean_object*)&l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__2 = (const lean_object*)&l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__3 = (const lean_object*)&l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__4 = (const lean_object*)&l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__3(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__3___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__8(uint8_t, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___lam__3(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__9(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__5(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6___redArg(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__3___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__16___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__16___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___boxed__const__1 = (const lean_object*)&l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___boxed__const__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_MatcherApp_inferMatchType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_MatcherApp_inferMatchType___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_MatcherApp_inferMatchType___closed__0 = (const lean_object*)&l_Lean_Meta_MatcherApp_inferMatchType___closed__0_value;
static const lean_closure_object l_Lean_Meta_MatcherApp_inferMatchType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_MatcherApp_inferMatchType___lam__1___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_MatcherApp_inferMatchType___closed__1 = (const lean_object*)&l_Lean_Meta_MatcherApp_inferMatchType___closed__1_value;
static const lean_closure_object l_Lean_Meta_MatcherApp_inferMatchType___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_MatcherApp_inferMatchType___lam__2___boxed, .m_arity = 10, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l_Lean_Meta_MatcherApp_inferMatchType___closed__2 = (const lean_object*)&l_Lean_Meta_MatcherApp_inferMatchType___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_inferMatchType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg___lam__0(lean_object* v_k_1_, lean_object* v_b_2_, lean_object* v_c_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_){
_start:
{
lean_object* v___x_9_; 
lean_inc(v___y_7_);
lean_inc_ref(v___y_6_);
lean_inc(v___y_5_);
lean_inc_ref(v___y_4_);
v___x_9_ = lean_apply_7(v_k_1_, v_b_2_, v_c_3_, v___y_4_, v___y_5_, v___y_6_, v___y_7_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_9_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_9_);
lean_dec_ref(v___x_9_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg___lam__0___boxed(lean_object* v_k_10_, lean_object* v_b_11_, lean_object* v_c_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_){
_start:
{
lean_object* v_res_18_; 
{
struct lean_results_1 _res = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg___lam__0(v_k_10_, v_b_11_, v_c_12_, v___y_13_, v___y_14_, v___y_15_, v___y_16_);
v_res_18_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_18_, 0, _res.v0);
}
lean_dec(v___y_16_);
lean_dec_ref(v___y_15_);
lean_dec(v___y_14_);
lean_dec_ref(v___y_13_);
return v_res_18_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg(lean_object* v_e_19_, lean_object* v_maxFVars_20_, lean_object* v_k_21_, uint8_t v_cleanupAnnotations_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_){
_start:
{
lean_object* v___f_28_; uint8_t v___x_29_; uint8_t v___x_30_; lean_object* v___x_31_; lean_object* v___y_32_; uint8_t v___y_33_; 
v___f_28_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_28_, 0, v_k_21_);
v___x_29_ = 1;
v___x_30_ = 0;
v___x_31_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_31_, 0, v_maxFVars_20_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_19_, v___x_29_, v___x_30_, v___x_29_, v___x_30_, v___x_31_, v___f_28_, v_cleanupAnnotations_22_, v___y_23_, v___y_24_, v___y_25_, v___y_26_);
v___y_32_ = _res.v0;
v___y_33_ = _res.v1;
}
lean_dec_ref_known(v___x_31_, 1);
if (v___y_33_ == 0)
{
uint8_t v_tag_34_; 
v_tag_34_ = 0;
struct lean_results_1 _res = {v___y_32_, v_tag_34_};
return _res;
}
else
{
uint8_t v_tag_35_; 
v_tag_35_ = 1;
struct lean_results_1 _res = {v___y_32_, v_tag_35_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg___boxed(lean_object* v_e_36_, lean_object* v_maxFVars_37_, lean_object* v_k_38_, lean_object* v_cleanupAnnotations_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_45_; lean_object* v_res_46_; 
v_cleanupAnnotations_boxed_45_ = lean_unbox(v_cleanupAnnotations_39_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg(v_e_36_, v_maxFVars_37_, v_k_38_, v_cleanupAnnotations_boxed_45_, v___y_40_, v___y_41_, v___y_42_, v___y_43_);
v_res_46_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_46_, 0, _res.v0);
}
lean_dec(v___y_43_);
lean_dec_ref(v___y_42_);
lean_dec(v___y_41_);
lean_dec_ref(v___y_40_);
return v_res_46_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1(lean_object* v_00_u03b1_47_, lean_object* v_e_48_, lean_object* v_maxFVars_49_, lean_object* v_k_50_, uint8_t v_cleanupAnnotations_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_){
_start:
{
return l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg(v_e_48_, v_maxFVars_49_, v_k_50_, v_cleanupAnnotations_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___boxed(lean_object* v_00_u03b1_59_, lean_object* v_e_60_, lean_object* v_maxFVars_61_, lean_object* v_k_62_, lean_object* v_cleanupAnnotations_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_69_; lean_object* v_res_70_; 
v_cleanupAnnotations_boxed_69_ = lean_unbox(v_cleanupAnnotations_63_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1(v_00_u03b1_59_, v_e_60_, v_maxFVars_61_, v_k_62_, v_cleanupAnnotations_boxed_69_, v___y_64_, v___y_65_, v___y_66_, v___y_67_);
v_res_70_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_70_, 0, _res.v0);
}
lean_dec(v___y_67_);
lean_dec_ref(v___y_66_);
lean_dec(v___y_65_);
lean_dec_ref(v___y_64_);
return v_res_70_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__0(lean_object* v_xs_71_, lean_object* v_alt_72_, uint8_t v___x_73_, uint8_t v_refined_74_, lean_object* v_unrefinedArgType_75_, lean_object* v_binderType_76_, lean_object* v_x_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_){
_start:
{
uint8_t v_refined_84_; 
if (v_refined_74_ == 0)
{
lean_object* v___y_94_; uint8_t v___y_95_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_unrefinedArgType_75_, v_binderType_76_, v___y_78_, v___y_79_, v___y_80_, v___y_81_);
v___y_94_ = _res.v0;
v___y_95_ = _res.v1;
}
if (v___y_95_ == 0)
{
uint8_t v___x_96_; 
v___x_96_ = lean_unbox(v___y_94_);
lean_dec(v___y_94_);
if (v___x_96_ == 0)
{
v_refined_84_ = v___x_73_;
goto v___jp_83_;
}
else
{
v_refined_84_ = v_refined_74_;
goto v___jp_83_;
}
}
else
{
uint8_t v_tag_97_; 
lean_dec_ref(v_x_77_);
lean_dec_ref(v_alt_72_);
lean_dec_ref(v_xs_71_);
v_tag_97_ = 1;
struct lean_results_1 _res = {v___y_94_, v_tag_97_};
return _res;
}
}
else
{
lean_dec_ref(v_binderType_76_);
lean_dec_ref(v_unrefinedArgType_75_);
v_refined_84_ = v_refined_74_;
goto v___jp_83_;
}
v___jp_83_:
{
lean_object* v___x_85_; uint8_t v___x_86_; uint8_t v___x_87_; lean_object* v___y_88_; uint8_t v___y_89_; 
v___x_85_ = lean_array_push(v_xs_71_, v_x_77_);
v___x_86_ = 0;
v___x_87_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_85_, v_alt_72_, v___x_86_, v___x_73_, v___x_86_, v___x_73_, v___x_87_, v___y_78_, v___y_79_, v___y_80_, v___y_81_);
v___y_88_ = _res.v0;
v___y_89_ = _res.v1;
}
lean_dec_ref(v___x_85_);
if (v___y_89_ == 0)
{
lean_object* v___x_90_; lean_object* v___x_91_; uint8_t v_tag_92_; 
v___x_90_ = lean_box(v_refined_84_);
v___x_91_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_91_, 0, v___y_88_);
lean_ctor_set(v___x_91_, 1, v___x_90_);
v_tag_92_ = 0;
struct lean_results_1 _res = {v___x_91_, v_tag_92_};
return _res;
}
else
{
uint8_t v_tag_93_; 
v_tag_93_ = 1;
struct lean_results_1 _res = {v___y_88_, v_tag_93_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__0___boxed(lean_object* v_xs_98_, lean_object* v_alt_99_, lean_object* v___x_100_, lean_object* v_refined_101_, lean_object* v_unrefinedArgType_102_, lean_object* v_binderType_103_, lean_object* v_x_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_){
_start:
{
uint8_t v___x_3183__boxed_110_; uint8_t v_refined_boxed_111_; lean_object* v_res_112_; 
v___x_3183__boxed_110_ = lean_unbox(v___x_100_);
v_refined_boxed_111_ = lean_unbox(v_refined_101_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__0(v_xs_98_, v_alt_99_, v___x_3183__boxed_110_, v_refined_boxed_111_, v_unrefinedArgType_102_, v_binderType_103_, v_x_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_);
v_res_112_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_112_, 0, _res.v0);
}
lean_dec(v___y_108_);
lean_dec_ref(v___y_107_);
lean_dec(v___y_106_);
lean_dec_ref(v___y_105_);
return v_res_112_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0_spec__0(lean_object* v_msgData_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_){
_start:
{
lean_object* v___x_119_; lean_object* v_env_120_; uint8_t v___x_121_; lean_object* v_env_122_; lean_object* v___x_123_; lean_object* v_toCold_124_; lean_object* v_mctx_125_; lean_object* v_lctx_126_; lean_object* v_options_127_; lean_object* v___x_128_; lean_object* v___x_129_; uint8_t v_tag_130_; 
v___x_119_ = lean_st_ref_get(v___y_117_);
v_env_120_ = lean_ctor_get(v___x_119_, 0);
lean_inc_ref(v_env_120_);
lean_dec(v___x_119_);
v___x_121_ = 0;
v_env_122_ = l_Lean_Environment_setRecordingDeps(v_env_120_, v___x_121_);
v___x_123_ = lean_st_ref_get(v___y_115_);
v_toCold_124_ = lean_ctor_get(v___y_116_, 0);
v_mctx_125_ = lean_ctor_get(v___x_123_, 0);
lean_inc_ref(v_mctx_125_);
lean_dec(v___x_123_);
v_lctx_126_ = lean_ctor_get(v___y_114_, 2);
v_options_127_ = lean_ctor_get(v_toCold_124_, 2);
lean_inc_ref(v_options_127_);
lean_inc_ref(v_lctx_126_);
v___x_128_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_128_, 0, v_env_122_);
lean_ctor_set(v___x_128_, 1, v_mctx_125_);
lean_ctor_set(v___x_128_, 2, v_lctx_126_);
lean_ctor_set(v___x_128_, 3, v_options_127_);
v___x_129_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_129_, 0, v___x_128_);
lean_ctor_set(v___x_129_, 1, v_msgData_113_);
v_tag_130_ = 0;
struct lean_results_1 _res = {v___x_129_, v_tag_130_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0_spec__0___boxed(lean_object* v_msgData_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_){
_start:
{
lean_object* v_res_137_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0_spec__0(v_msgData_131_, v___y_132_, v___y_133_, v___y_134_, v___y_135_);
v_res_137_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_137_, 0, _res.v0);
}
lean_dec(v___y_135_);
lean_dec_ref(v___y_134_);
lean_dec(v___y_133_);
lean_dec_ref(v___y_132_);
return v_res_137_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(lean_object* v_msg_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_){
_start:
{
lean_object* v_ref_144_; lean_object* v___y_145_; uint8_t v___y_146_; lean_object* v___x_147_; uint8_t v_tag_148_; 
v_ref_144_ = lean_ctor_get(v___y_141_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0_spec__0(v_msg_138_, v___y_139_, v___y_140_, v___y_141_, v___y_142_);
v___y_145_ = _res.v0;
v___y_146_ = _res.v1;
}
lean_inc(v_ref_144_);
v___x_147_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_147_, 0, v_ref_144_);
lean_ctor_set(v___x_147_, 1, v___y_145_);
v_tag_148_ = 1;
struct lean_results_1 _res = {v___x_147_, v_tag_148_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg___boxed(lean_object* v_msg_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_){
_start:
{
lean_object* v_res_155_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v_msg_149_, v___y_150_, v___y_151_, v___y_152_, v___y_153_);
v_res_155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_155_, 0, _res.v0);
}
lean_dec(v___y_153_);
lean_dec_ref(v___y_152_);
lean_dec(v___y_151_);
lean_dec_ref(v___y_150_);
return v_res_155_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__1(void){
_start:
{
lean_object* v___x_157_; lean_object* v___x_158_; 
v___x_157_ = ((lean_object*)(l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__0));
v___x_158_ = l_Lean_stringToMessageData(v___x_157_);
return v___x_158_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__3(void){
_start:
{
lean_object* v___x_160_; lean_object* v___x_161_; 
v___x_160_ = ((lean_object*)(l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__2));
v___x_161_ = l_Lean_stringToMessageData(v___x_160_);
return v___x_161_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__5(void){
_start:
{
lean_object* v___x_163_; lean_object* v___x_164_; 
v___x_163_ = ((lean_object*)(l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__4));
v___x_164_ = l_Lean_stringToMessageData(v___x_163_);
return v___x_164_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__7(void){
_start:
{
lean_object* v___x_166_; lean_object* v___x_167_; 
v___x_166_ = ((lean_object*)(l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__6));
v___x_167_ = l_Lean_stringToMessageData(v___x_166_);
return v___x_167_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1(uint8_t v___x_168_, uint8_t v_refined_169_, lean_object* v_unrefinedArgType_170_, lean_object* v_binderType_171_, lean_object* v_numParams_172_, lean_object* v_xs_173_, lean_object* v_alt_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_){
_start:
{
lean_object* v___y_181_; lean_object* v___y_182_; lean_object* v___y_183_; lean_object* v___y_184_; lean_object* v_a_185_; lean_object* v___x_211_; uint8_t v___x_212_; 
v___x_211_ = lean_array_get_size(v_xs_173_);
v___x_212_ = lean_nat_dec_eq(v___x_211_, v_numParams_172_);
if (v___x_212_ == 0)
{
lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___y_220_; uint8_t v___y_221_; 
v___x_213_ = lean_obj_once(&l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__5, &l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__5_once, _init_l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__5);
v___x_214_ = l_Nat_reprFast(v_numParams_172_);
v___x_215_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_215_, 0, v___x_214_);
v___x_216_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_216_, 0, v___x_215_);
v___x_217_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_217_, 0, v___x_213_);
lean_ctor_set(v___x_217_, 1, v___x_216_);
v___x_218_ = lean_obj_once(&l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__7, &l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__7_once, _init_l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__7);
v___x_219_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_219_, 0, v___x_217_);
lean_ctor_set(v___x_219_, 1, v___x_218_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_219_, v___y_175_, v___y_176_, v___y_177_, v___y_178_);
v___y_220_ = _res.v0;
v___y_221_ = _res.v1;
}
if (v___y_221_ == 0)
{
lean_dec(v___y_220_);
goto v___jp_200_;
}
else
{
uint8_t v_tag_222_; 
lean_dec_ref(v_alt_174_);
lean_dec_ref(v_xs_173_);
lean_dec_ref(v_binderType_171_);
lean_dec_ref(v_unrefinedArgType_170_);
v_tag_222_ = 1;
struct lean_results_1 _res = {v___y_220_, v_tag_222_};
return _res;
}
}
else
{
goto v___jp_200_;
}
v___jp_180_:
{
lean_object* v___y_186_; uint8_t v___y_187_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfForall(v_a_185_, v___y_183_, v___y_181_, v___y_182_, v___y_184_);
v___y_186_ = _res.v0;
v___y_187_ = _res.v1;
}
if (v___y_187_ == 0)
{
if (lean_obj_tag(v___y_186_) == 7)
{
lean_object* v_binderName_188_; lean_object* v_binderType_189_; uint8_t v_binderInfo_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___f_193_; 
v_binderName_188_ = lean_ctor_get(v___y_186_, 0);
lean_inc(v_binderName_188_);
v_binderType_189_ = lean_ctor_get(v___y_186_, 1);
lean_inc_ref_n(v_binderType_189_, 2);
v_binderInfo_190_ = lean_ctor_get_uint8(v___y_186_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v___y_186_, 3);
v___x_191_ = lean_box(v___x_168_);
v___x_192_ = lean_box(v_refined_169_);
v___f_193_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__0___boxed), 12, 6);
lean_closure_set(v___f_193_, 0, v_xs_173_);
lean_closure_set(v___f_193_, 1, v_alt_174_);
lean_closure_set(v___f_193_, 2, v___x_191_);
lean_closure_set(v___f_193_, 3, v___x_192_);
lean_closure_set(v___f_193_, 4, v_unrefinedArgType_170_);
lean_closure_set(v___f_193_, 5, v_binderType_189_);
return l_Lean_Meta_withLocalDeclNoLocalInstanceUpdate___redArg(v_binderName_188_, v_binderInfo_190_, v_binderType_189_, v___f_193_, v___y_183_, v___y_181_, v___y_182_, v___y_184_);
}
else
{
lean_object* v___x_196_; 
lean_dec(v___y_186_);
lean_dec_ref(v_alt_174_);
lean_dec_ref(v_xs_173_);
lean_dec_ref(v_unrefinedArgType_170_);
v___x_196_ = lean_obj_once(&l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__1, &l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__1_once, _init_l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__1);
return l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_196_, v___y_183_, v___y_181_, v___y_182_, v___y_184_);
}
}
else
{
uint8_t v_tag_199_; 
lean_dec_ref(v_alt_174_);
lean_dec_ref(v_xs_173_);
lean_dec_ref(v_unrefinedArgType_170_);
v_tag_199_ = 1;
struct lean_results_1 _res = {v___y_186_, v_tag_199_};
return _res;
}
}
v___jp_200_:
{
lean_object* v___y_201_; uint8_t v___y_202_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateForall(v_binderType_171_, v_xs_173_, v___y_175_, v___y_176_, v___y_177_, v___y_178_);
v___y_201_ = _res.v0;
v___y_202_ = _res.v1;
}
if (v___y_202_ == 0)
{
v___y_181_ = v___y_176_;
v___y_182_ = v___y_177_;
v___y_183_ = v___y_175_;
v___y_184_ = v___y_178_;
v_a_185_ = v___y_201_;
goto v___jp_180_;
}
else
{
uint8_t v___x_203_; 
v___x_203_ = l_Lean_Exception_isInterrupt(v___y_201_);
if (v___x_203_ == 0)
{
uint8_t v___x_204_; 
lean_inc(v___y_201_);
v___x_204_ = l_Lean_Exception_isRuntime(v___y_201_);
if (v___x_204_ == 0)
{
lean_object* v___x_205_; lean_object* v___y_206_; uint8_t v___y_207_; 
lean_dec(v___y_201_);
v___x_205_ = lean_obj_once(&l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__3, &l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__3_once, _init_l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__3);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_205_, v___y_175_, v___y_176_, v___y_177_, v___y_178_);
v___y_206_ = _res.v0;
v___y_207_ = _res.v1;
}
if (v___y_207_ == 0)
{
v___y_181_ = v___y_176_;
v___y_182_ = v___y_177_;
v___y_183_ = v___y_175_;
v___y_184_ = v___y_178_;
v_a_185_ = v___y_206_;
goto v___jp_180_;
}
else
{
uint8_t v_tag_208_; 
lean_dec_ref(v_alt_174_);
lean_dec_ref(v_xs_173_);
lean_dec_ref(v_unrefinedArgType_170_);
v_tag_208_ = 1;
struct lean_results_1 _res = {v___y_206_, v_tag_208_};
return _res;
}
}
else
{
uint8_t v_tag_209_; 
lean_dec_ref(v_alt_174_);
lean_dec_ref(v_xs_173_);
lean_dec_ref(v_unrefinedArgType_170_);
v_tag_209_ = 1;
struct lean_results_1 _res = {v___y_201_, v_tag_209_};
return _res;
}
}
else
{
uint8_t v_tag_210_; 
lean_dec_ref(v_alt_174_);
lean_dec_ref(v_xs_173_);
lean_dec_ref(v_unrefinedArgType_170_);
v_tag_210_ = 1;
struct lean_results_1 _res = {v___y_201_, v_tag_210_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___boxed(lean_object* v___x_223_, lean_object* v_refined_224_, lean_object* v_unrefinedArgType_225_, lean_object* v_binderType_226_, lean_object* v_numParams_227_, lean_object* v_xs_228_, lean_object* v_alt_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_, lean_object* v___y_234_){
_start:
{
uint8_t v___x_3327__boxed_235_; uint8_t v_refined_boxed_236_; lean_object* v_res_237_; 
v___x_3327__boxed_235_ = lean_unbox(v___x_223_);
v_refined_boxed_236_ = lean_unbox(v_refined_224_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1(v___x_3327__boxed_235_, v_refined_boxed_236_, v_unrefinedArgType_225_, v_binderType_226_, v_numParams_227_, v_xs_228_, v_alt_229_, v___y_230_, v___y_231_, v___y_232_, v___y_233_);
v_res_237_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_237_, 0, _res.v0);
}
lean_dec(v___y_233_);
lean_dec_ref(v___y_232_);
lean_dec(v___y_231_);
lean_dec_ref(v___y_230_);
lean_dec(v_numParams_227_);
return v_res_237_;
}
}
static lean_object* _init_l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___closed__1(void){
_start:
{
lean_object* v___x_239_; lean_object* v___x_240_; 
v___x_239_ = ((lean_object*)(l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___closed__0));
v___x_240_ = l_Lean_stringToMessageData(v___x_239_);
return v___x_240_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts(lean_object* v_unrefinedArgType_241_, lean_object* v_typeNew_242_, lean_object* v_altNumParams_243_, lean_object* v_alts_244_, uint8_t v_refined_245_, lean_object* v_i_246_, lean_object* v_a_247_, lean_object* v_a_248_, lean_object* v_a_249_, lean_object* v_a_250_){
_start:
{
lean_object* v___x_252_; uint8_t v___x_253_; 
v___x_252_ = lean_array_get_size(v_alts_244_);
v___x_253_ = lean_nat_dec_lt(v_i_246_, v___x_252_);
if (v___x_253_ == 0)
{
lean_dec(v_i_246_);
lean_dec_ref(v_typeNew_242_);
lean_dec_ref(v_unrefinedArgType_241_);
if (v_refined_245_ == 0)
{
lean_object* v___x_254_; 
lean_dec_ref(v_alts_244_);
v___x_254_ = lean_obj_once(&l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___closed__1, &l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___closed__1_once, _init_l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___closed__1);
return l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_254_, v_a_247_, v_a_248_, v_a_249_, v_a_250_);
}
else
{
uint8_t v_tag_257_; 
v_tag_257_ = 0;
struct lean_results_1 _res = {v_alts_244_, v_tag_257_};
return _res;
}
}
else
{
lean_object* v___x_258_; lean_object* v_alt_259_; lean_object* v_numParams_260_; lean_object* v___y_261_; uint8_t v___y_262_; 
v___x_258_ = lean_unsigned_to_nat(0u);
v_alt_259_ = lean_array_fget_borrowed(v_alts_244_, v_i_246_);
v_numParams_260_ = lean_array_get_borrowed(v___x_258_, v_altNumParams_243_, v_i_246_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_typeNew_242_, v_a_247_, v_a_248_, v_a_249_, v_a_250_);
v___y_261_ = _res.v0;
v___y_262_ = _res.v1;
}
if (v___y_262_ == 0)
{
if (lean_obj_tag(v___y_261_) == 7)
{
lean_object* v_binderType_263_; lean_object* v_body_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___f_267_; uint8_t v___x_268_; lean_object* v___y_269_; uint8_t v___y_270_; 
v_binderType_263_ = lean_ctor_get(v___y_261_, 1);
lean_inc_ref(v_binderType_263_);
v_body_264_ = lean_ctor_get(v___y_261_, 2);
lean_inc_ref(v_body_264_);
lean_dec_ref_known(v___y_261_, 3);
v___x_265_ = lean_box(v___x_253_);
v___x_266_ = lean_box(v_refined_245_);
lean_inc_n(v_numParams_260_, 2);
lean_inc_ref(v_unrefinedArgType_241_);
v___f_267_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___boxed), 12, 5);
lean_closure_set(v___f_267_, 0, v___x_265_);
lean_closure_set(v___f_267_, 1, v___x_266_);
lean_closure_set(v___f_267_, 2, v_unrefinedArgType_241_);
lean_closure_set(v___f_267_, 3, v_binderType_263_);
lean_closure_set(v___f_267_, 4, v_numParams_260_);
v___x_268_ = 0;
lean_inc(v_alt_259_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg(v_alt_259_, v_numParams_260_, v___f_267_, v___x_268_, v_a_247_, v_a_248_, v_a_249_, v_a_250_);
v___y_269_ = _res.v0;
v___y_270_ = _res.v1;
}
if (v___y_270_ == 0)
{
lean_object* v_fst_271_; lean_object* v_snd_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; uint8_t v___x_277_; 
v_fst_271_ = lean_ctor_get(v___y_269_, 0);
lean_inc(v_fst_271_);
v_snd_272_ = lean_ctor_get(v___y_269_, 1);
lean_inc(v_snd_272_);
lean_dec(v___y_269_);
v___x_273_ = lean_expr_instantiate1(v_body_264_, v_fst_271_);
lean_dec_ref(v_body_264_);
v___x_274_ = lean_array_fset(v_alts_244_, v_i_246_, v_fst_271_);
v___x_275_ = lean_unsigned_to_nat(1u);
v___x_276_ = lean_nat_add(v_i_246_, v___x_275_);
lean_dec(v_i_246_);
v___x_277_ = lean_unbox(v_snd_272_);
lean_dec(v_snd_272_);
v_typeNew_242_ = v___x_273_;
v_alts_244_ = v___x_274_;
v_refined_245_ = v___x_277_;
v_i_246_ = v___x_276_;
goto _start;
}
else
{
uint8_t v_tag_280_; 
lean_dec_ref(v_body_264_);
lean_dec(v_i_246_);
lean_dec_ref(v_alts_244_);
lean_dec_ref(v_unrefinedArgType_241_);
v_tag_280_ = 1;
struct lean_results_1 _res = {v___y_269_, v_tag_280_};
return _res;
}
}
else
{
lean_object* v___x_281_; 
lean_dec(v___y_261_);
lean_dec(v_i_246_);
lean_dec_ref(v_alts_244_);
lean_dec_ref(v_unrefinedArgType_241_);
v___x_281_ = lean_obj_once(&l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__1, &l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__1_once, _init_l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__1);
return l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_281_, v_a_247_, v_a_248_, v_a_249_, v_a_250_);
}
}
else
{
uint8_t v_tag_284_; 
lean_dec(v_i_246_);
lean_dec_ref(v_alts_244_);
lean_dec_ref(v_unrefinedArgType_241_);
v_tag_284_ = 1;
struct lean_results_1 _res = {v___y_261_, v_tag_284_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___boxed(lean_object* v_unrefinedArgType_285_, lean_object* v_typeNew_286_, lean_object* v_altNumParams_287_, lean_object* v_alts_288_, lean_object* v_refined_289_, lean_object* v_i_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_){
_start:
{
uint8_t v_refined_boxed_296_; lean_object* v_res_297_; 
v_refined_boxed_296_ = lean_unbox(v_refined_289_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts(v_unrefinedArgType_285_, v_typeNew_286_, v_altNumParams_287_, v_alts_288_, v_refined_boxed_296_, v_i_290_, v_a_291_, v_a_292_, v_a_293_, v_a_294_);
v_res_297_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_297_, 0, _res.v0);
}
lean_dec(v_a_294_);
lean_dec_ref(v_a_293_);
lean_dec(v_a_292_);
lean_dec_ref(v_a_291_);
lean_dec_ref(v_altNumParams_287_);
return v_res_297_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0(lean_object* v_00_u03b1_298_, lean_object* v_msg_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_, lean_object* v___y_303_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v_msg_299_, v___y_300_, v___y_301_, v___y_302_, v___y_303_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___boxed(lean_object* v_00_u03b1_307_, lean_object* v_msg_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_, lean_object* v___y_313_){
_start:
{
lean_object* v_res_314_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0(v_00_u03b1_307_, v_msg_308_, v___y_309_, v___y_310_, v___y_311_, v___y_312_);
v_res_314_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_314_, 0, _res.v0);
}
lean_dec(v___y_312_);
lean_dec_ref(v___y_311_);
lean_dec(v___y_310_);
lean_dec_ref(v___y_309_);
return v_res_314_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1___redArg(lean_object* v_e_315_, lean_object* v_k_316_, uint8_t v_cleanupAnnotations_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_){
_start:
{
lean_object* v___f_323_; uint8_t v___x_324_; uint8_t v___x_325_; lean_object* v___x_326_; lean_object* v___y_327_; uint8_t v___y_328_; 
v___f_323_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_323_, 0, v_k_316_);
v___x_324_ = 1;
v___x_325_ = 0;
v___x_326_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_315_, v___x_324_, v___x_325_, v___x_324_, v___x_325_, v___x_326_, v___f_323_, v_cleanupAnnotations_317_, v___y_318_, v___y_319_, v___y_320_, v___y_321_);
v___y_327_ = _res.v0;
v___y_328_ = _res.v1;
}
if (v___y_328_ == 0)
{
uint8_t v_tag_329_; 
v_tag_329_ = 0;
struct lean_results_1 _res = {v___y_327_, v_tag_329_};
return _res;
}
else
{
uint8_t v_tag_330_; 
v_tag_330_ = 1;
struct lean_results_1 _res = {v___y_327_, v_tag_330_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1___redArg___boxed(lean_object* v_e_331_, lean_object* v_k_332_, lean_object* v_cleanupAnnotations_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_339_; lean_object* v_res_340_; 
v_cleanupAnnotations_boxed_339_ = lean_unbox(v_cleanupAnnotations_333_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1___redArg(v_e_331_, v_k_332_, v_cleanupAnnotations_boxed_339_, v___y_334_, v___y_335_, v___y_336_, v___y_337_);
v_res_340_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_340_, 0, _res.v0);
}
lean_dec(v___y_337_);
lean_dec_ref(v___y_336_);
lean_dec(v___y_335_);
lean_dec_ref(v___y_334_);
return v_res_340_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1(lean_object* v_00_u03b1_341_, lean_object* v_e_342_, lean_object* v_k_343_, uint8_t v_cleanupAnnotations_344_, lean_object* v___y_345_, lean_object* v___y_346_, lean_object* v___y_347_, lean_object* v___y_348_){
_start:
{
return l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1___redArg(v_e_342_, v_k_343_, v_cleanupAnnotations_344_, v___y_345_, v___y_346_, v___y_347_, v___y_348_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1___boxed(lean_object* v_00_u03b1_352_, lean_object* v_e_353_, lean_object* v_k_354_, lean_object* v_cleanupAnnotations_355_, lean_object* v___y_356_, lean_object* v___y_357_, lean_object* v___y_358_, lean_object* v___y_359_, lean_object* v___y_360_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_361_; lean_object* v_res_362_; 
v_cleanupAnnotations_boxed_361_ = lean_unbox(v_cleanupAnnotations_355_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1(v_00_u03b1_352_, v_e_353_, v_k_354_, v_cleanupAnnotations_boxed_361_, v___y_356_, v___y_357_, v___y_358_, v___y_359_);
v_res_362_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_362_, 0, _res.v0);
}
lean_dec(v___y_359_);
lean_dec_ref(v___y_358_);
lean_dec(v___y_357_);
lean_dec_ref(v___y_356_);
return v_res_362_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_MatcherApp_addArg_spec__0_spec__0(lean_object* v___x_363_, lean_object* v_motiveArgs_364_, lean_object* v_x_365_, lean_object* v_x_366_){
_start:
{
lean_object* v_zero_367_; uint8_t v_isZero_368_; 
v_zero_367_ = lean_unsigned_to_nat(0u);
v_isZero_368_ = lean_nat_dec_eq(v_x_365_, v_zero_367_);
if (v_isZero_368_ == 1)
{
lean_dec(v_x_365_);
return v_x_366_;
}
else
{
lean_object* v_one_369_; lean_object* v_n_370_; lean_object* v___x_371_; uint8_t v___x_372_; 
v_one_369_ = lean_unsigned_to_nat(1u);
v_n_370_ = lean_nat_sub(v_x_365_, v_one_369_);
lean_dec(v_x_365_);
v___x_371_ = lean_array_fget_borrowed(v___x_363_, v_n_370_);
v___x_372_ = l_Lean_Expr_isFVar(v___x_371_);
if (v___x_372_ == 0)
{
v_x_365_ = v_n_370_;
goto _start;
}
else
{
lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; 
v___x_374_ = l_Lean_instInhabitedExpr;
v___x_375_ = lean_array_get_borrowed(v___x_374_, v_motiveArgs_364_, v_n_370_);
lean_inc(v___x_371_);
v___x_376_ = l_Lean_Expr_replaceFVar(v_x_366_, v___x_371_, v___x_375_);
lean_dec_ref(v_x_366_);
v_x_365_ = v_n_370_;
v_x_366_ = v___x_376_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_MatcherApp_addArg_spec__0_spec__0___boxed(lean_object* v___x_378_, lean_object* v_motiveArgs_379_, lean_object* v_x_380_, lean_object* v_x_381_){
_start:
{
lean_object* v_res_382_; 
v_res_382_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_MatcherApp_addArg_spec__0_spec__0(v___x_378_, v_motiveArgs_379_, v_x_380_, v_x_381_);
lean_dec_ref(v_motiveArgs_379_);
lean_dec_ref(v___x_378_);
return v_res_382_;
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_Meta_MatcherApp_addArg_spec__0(lean_object* v___x_383_, lean_object* v_motiveArgs_384_, lean_object* v_x_385_, lean_object* v_x_386_){
_start:
{
lean_object* v_zero_387_; uint8_t v_isZero_388_; 
v_zero_387_ = lean_unsigned_to_nat(0u);
v_isZero_388_ = lean_nat_dec_eq(v_x_385_, v_zero_387_);
if (v_isZero_388_ == 1)
{
return v_x_386_;
}
else
{
lean_object* v_one_389_; lean_object* v_n_390_; lean_object* v___x_391_; uint8_t v___x_392_; 
v_one_389_ = lean_unsigned_to_nat(1u);
v_n_390_ = lean_nat_sub(v_x_385_, v_one_389_);
v___x_391_ = lean_array_fget_borrowed(v___x_383_, v_n_390_);
v___x_392_ = l_Lean_Expr_isFVar(v___x_391_);
if (v___x_392_ == 0)
{
lean_object* v___x_393_; 
v___x_393_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_MatcherApp_addArg_spec__0_spec__0(v___x_383_, v_motiveArgs_384_, v_n_390_, v_x_386_);
return v___x_393_;
}
else
{
lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; 
v___x_394_ = l_Lean_instInhabitedExpr;
v___x_395_ = lean_array_get_borrowed(v___x_394_, v_motiveArgs_384_, v_n_390_);
lean_inc(v___x_391_);
v___x_396_ = l_Lean_Expr_replaceFVar(v_x_386_, v___x_391_, v___x_395_);
lean_dec_ref(v_x_386_);
v___x_397_ = l_Nat_foldRev___at___00Nat_foldRev___at___00Lean_Meta_MatcherApp_addArg_spec__0_spec__0(v___x_383_, v_motiveArgs_384_, v_n_390_, v___x_396_);
return v___x_397_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_foldRev___at___00Lean_Meta_MatcherApp_addArg_spec__0___boxed(lean_object* v___x_398_, lean_object* v_motiveArgs_399_, lean_object* v_x_400_, lean_object* v_x_401_){
_start:
{
lean_object* v_res_402_; 
v_res_402_ = l_Nat_foldRev___at___00Lean_Meta_MatcherApp_addArg_spec__0(v___x_398_, v_motiveArgs_399_, v_x_400_, v_x_401_);
lean_dec(v_x_400_);
lean_dec_ref(v_motiveArgs_399_);
lean_dec_ref(v___x_398_);
return v_res_402_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_404_; lean_object* v___x_405_; 
v___x_404_ = ((lean_object*)(l_Lean_Meta_MatcherApp_addArg___lam__0___closed__0));
v___x_405_ = l_Lean_stringToMessageData(v___x_404_);
return v___x_405_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_407_; lean_object* v___x_408_; 
v___x_407_ = ((lean_object*)(l_Lean_Meta_MatcherApp_addArg___lam__0___closed__2));
v___x_408_ = l_Lean_stringToMessageData(v___x_407_);
return v___x_408_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5(void){
_start:
{
lean_object* v___x_410_; lean_object* v___x_411_; 
v___x_410_ = ((lean_object*)(l_Lean_Meta_MatcherApp_addArg___lam__0___closed__4));
v___x_411_ = l_Lean_stringToMessageData(v___x_410_);
return v___x_411_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_addArg___lam__0(lean_object* v_matcherApp_412_, lean_object* v_e_413_, lean_object* v_discrs_414_, lean_object* v_toMatcherInfo_415_, lean_object* v_matcherName_416_, lean_object* v_alts_417_, lean_object* v_params_418_, lean_object* v_remaining_419_, lean_object* v_matcherLevels_420_, lean_object* v_motiveArgs_421_, lean_object* v_motiveBody_422_, lean_object* v___y_423_, lean_object* v___y_424_, lean_object* v___y_425_, lean_object* v___y_426_){
_start:
{
lean_object* v___y_429_; lean_object* v___y_430_; lean_object* v___y_431_; uint8_t v___y_432_; lean_object* v___y_433_; lean_object* v___y_434_; lean_object* v___y_435_; lean_object* v___y_436_; lean_object* v___y_437_; lean_object* v___y_438_; lean_object* v___y_439_; lean_object* v___y_440_; lean_object* v___y_441_; lean_object* v___y_442_; lean_object* v___y_443_; lean_object* v___y_460_; lean_object* v___y_461_; lean_object* v___y_462_; lean_object* v___y_463_; lean_object* v___y_464_; lean_object* v___y_465_; lean_object* v___y_466_; lean_object* v___y_467_; lean_object* v_matcherLevels_468_; lean_object* v___y_469_; lean_object* v___y_470_; lean_object* v___y_471_; lean_object* v___y_472_; lean_object* v___y_493_; lean_object* v___y_494_; lean_object* v___y_495_; lean_object* v___y_496_; lean_object* v___x_512_; lean_object* v___x_513_; uint8_t v___x_514_; 
v___x_512_ = lean_array_get_size(v_motiveArgs_421_);
v___x_513_ = lean_array_get_size(v_discrs_414_);
v___x_514_ = lean_nat_dec_eq(v___x_512_, v___x_513_);
if (v___x_514_ == 0)
{
lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___y_522_; uint8_t v___y_523_; uint8_t v_tag_524_; 
lean_dec_ref(v_motiveBody_422_);
lean_dec_ref(v_matcherLevels_420_);
lean_dec_ref(v_params_418_);
lean_dec_ref(v_alts_417_);
lean_dec(v_matcherName_416_);
lean_dec_ref(v_toMatcherInfo_415_);
lean_dec_ref(v_discrs_414_);
lean_dec_ref(v_e_413_);
lean_dec_ref(v_matcherApp_412_);
v___x_515_ = lean_obj_once(&l_Lean_Meta_MatcherApp_addArg___lam__0___closed__3, &l_Lean_Meta_MatcherApp_addArg___lam__0___closed__3_once, _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__3);
v___x_516_ = l_Nat_reprFast(v___x_513_);
v___x_517_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_517_, 0, v___x_516_);
v___x_518_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_518_, 0, v___x_517_);
v___x_519_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_519_, 0, v___x_515_);
lean_ctor_set(v___x_519_, 1, v___x_518_);
v___x_520_ = lean_obj_once(&l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5, &l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5_once, _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5);
v___x_521_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_521_, 0, v___x_519_);
lean_ctor_set(v___x_521_, 1, v___x_520_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_521_, v___y_423_, v___y_424_, v___y_425_, v___y_426_);
v___y_522_ = _res.v0;
v___y_523_ = _res.v1;
}
v_tag_524_ = 1;
struct lean_results_1 _res = {v___y_522_, v_tag_524_};
return _res;
}
else
{
v___y_493_ = v___y_423_;
v___y_494_ = v___y_424_;
v___y_495_ = v___y_425_;
v___y_496_ = v___y_426_;
goto v___jp_492_;
}
v___jp_428_:
{
lean_object* v___x_444_; 
v___x_444_ = lean_infer_type(v___y_438_, v___y_440_, v___y_441_, v___y_442_, v___y_443_);
if (lean_ptr_tag(v___x_444_) == 0)
{
lean_object* v_a_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___y_448_; uint8_t v___y_449_; 
v_a_445_ = lean_ctor_get(v___x_444_, 0);
lean_inc(v_a_445_);
lean_dec_ref_known(v___x_444_, 1);
v___x_446_ = l_Lean_Meta_MatcherApp_altNumParams(v_matcherApp_412_);
v___x_447_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts(v___y_431_, v_a_445_, v___x_446_, v___y_430_, v___y_432_, v___x_447_, v___y_440_, v___y_441_, v___y_442_, v___y_443_);
v___y_448_ = _res.v0;
v___y_449_ = _res.v1;
}
lean_dec_ref(v___x_446_);
if (v___y_449_ == 0)
{
lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; uint8_t v_tag_455_; 
v___x_450_ = lean_unsigned_to_nat(1u);
v___x_451_ = lean_mk_empty_array_with_capacity(v___x_450_);
v___x_452_ = lean_array_push(v___x_451_, v_e_413_);
v___x_453_ = l_Array_append___redArg(v___x_452_, v___y_435_);
v___x_454_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_454_, 0, v___y_439_);
lean_ctor_set(v___x_454_, 1, v___y_429_);
lean_ctor_set(v___x_454_, 2, v___y_434_);
lean_ctor_set(v___x_454_, 3, v___y_433_);
lean_ctor_set(v___x_454_, 4, v___y_437_);
lean_ctor_set(v___x_454_, 5, v___y_436_);
lean_ctor_set(v___x_454_, 6, v___y_448_);
lean_ctor_set(v___x_454_, 7, v___x_453_);
v_tag_455_ = 0;
struct lean_results_1 _res = {v___x_454_, v_tag_455_};
return _res;
}
else
{
uint8_t v_tag_456_; 
lean_dec_ref(v___y_439_);
lean_dec_ref(v___y_437_);
lean_dec_ref(v___y_436_);
lean_dec_ref(v___y_434_);
lean_dec_ref(v___y_433_);
lean_dec(v___y_429_);
lean_dec_ref(v_e_413_);
v_tag_456_ = 1;
struct lean_results_1 _res = {v___y_448_, v_tag_456_};
return _res;
}
}
else
{
lean_object* v_a_457_; uint8_t v_tag_458_; 
lean_dec_ref(v___y_439_);
lean_dec_ref(v___y_437_);
lean_dec_ref(v___y_436_);
lean_dec_ref(v___y_434_);
lean_dec_ref(v___y_433_);
lean_dec_ref(v___y_431_);
lean_dec_ref(v___y_430_);
lean_dec(v___y_429_);
lean_dec_ref(v_e_413_);
lean_dec_ref(v_matcherApp_412_);
v_a_457_ = lean_ctor_get(v___x_444_, 0);
lean_inc(v_a_457_);
lean_dec_ref_known(v___x_444_, 1);
v_tag_458_ = 1;
struct lean_results_1 _res = {v_a_457_, v_tag_458_};
return _res;
}
}
v___jp_459_:
{
uint8_t v___x_473_; uint8_t v___x_474_; uint8_t v___x_475_; lean_object* v___y_476_; uint8_t v___y_477_; 
v___x_473_ = 0;
v___x_474_ = 1;
v___x_475_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_motiveArgs_421_, v___y_464_, v___x_473_, v___x_474_, v___x_473_, v___x_474_, v___x_475_, v___y_469_, v___y_470_, v___y_471_, v___y_472_);
v___y_476_ = _res.v0;
v___y_477_ = _res.v1;
}
if (v___y_477_ == 0)
{
lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___y_483_; uint8_t v___y_484_; 
lean_inc_ref(v_matcherLevels_468_);
v___x_478_ = lean_array_to_list(v_matcherLevels_468_);
lean_inc(v___y_460_);
v___x_479_ = l_Lean_mkConst(v___y_460_, v___x_478_);
v___x_480_ = l_Lean_mkAppN(v___x_479_, v___y_463_);
lean_inc(v___y_476_);
v___x_481_ = l_Lean_Expr_app___override(v___x_480_, v___y_476_);
v___x_482_ = l_Lean_mkAppN(v___x_481_, v___y_466_);
lean_inc_ref(v___x_482_);
{
struct lean_results_1 _res = l_Lean_Meta_isTypeCorrect(v___x_482_, v___y_469_, v___y_470_, v___y_471_, v___y_472_);
v___y_483_ = _res.v0;
v___y_484_ = _res.v1;
}
if (v___y_484_ == 0)
{
uint8_t v___x_485_; 
v___x_485_ = lean_unbox(v___y_483_);
lean_dec(v___y_483_);
if (v___x_485_ == 0)
{
lean_object* v___x_486_; lean_object* v___y_487_; uint8_t v___y_488_; uint8_t v_tag_489_; 
lean_dec_ref(v___x_482_);
lean_dec(v___y_476_);
lean_dec_ref(v_matcherLevels_468_);
lean_dec_ref(v___y_467_);
lean_dec_ref(v___y_466_);
lean_dec_ref(v___y_463_);
lean_dec_ref(v___y_462_);
lean_dec_ref(v___y_461_);
lean_dec(v___y_460_);
lean_dec_ref(v_e_413_);
lean_dec_ref(v_matcherApp_412_);
v___x_486_ = lean_obj_once(&l_Lean_Meta_MatcherApp_addArg___lam__0___closed__1, &l_Lean_Meta_MatcherApp_addArg___lam__0___closed__1_once, _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_486_, v___y_469_, v___y_470_, v___y_471_, v___y_472_);
v___y_487_ = _res.v0;
v___y_488_ = _res.v1;
}
v_tag_489_ = 1;
struct lean_results_1 _res = {v___y_487_, v_tag_489_};
return _res;
}
else
{
v___y_429_ = v___y_460_;
v___y_430_ = v___y_462_;
v___y_431_ = v___y_461_;
v___y_432_ = v___x_473_;
v___y_433_ = v___y_463_;
v___y_434_ = v_matcherLevels_468_;
v___y_435_ = v___y_465_;
v___y_436_ = v___y_466_;
v___y_437_ = v___y_476_;
v___y_438_ = v___x_482_;
v___y_439_ = v___y_467_;
v___y_440_ = v___y_469_;
v___y_441_ = v___y_470_;
v___y_442_ = v___y_471_;
v___y_443_ = v___y_472_;
goto v___jp_428_;
}
}
else
{
uint8_t v_tag_490_; 
lean_dec_ref(v___x_482_);
lean_dec(v___y_476_);
lean_dec_ref(v_matcherLevels_468_);
lean_dec_ref(v___y_467_);
lean_dec_ref(v___y_466_);
lean_dec_ref(v___y_463_);
lean_dec_ref(v___y_462_);
lean_dec_ref(v___y_461_);
lean_dec(v___y_460_);
lean_dec_ref(v_e_413_);
lean_dec_ref(v_matcherApp_412_);
v_tag_490_ = 1;
struct lean_results_1 _res = {v___y_483_, v_tag_490_};
return _res;
}
}
else
{
uint8_t v_tag_491_; 
lean_dec_ref(v_matcherLevels_468_);
lean_dec_ref(v___y_467_);
lean_dec_ref(v___y_466_);
lean_dec_ref(v___y_463_);
lean_dec_ref(v___y_462_);
lean_dec_ref(v___y_461_);
lean_dec(v___y_460_);
lean_dec_ref(v_e_413_);
lean_dec_ref(v_matcherApp_412_);
v_tag_491_ = 1;
struct lean_results_1 _res = {v___y_476_, v_tag_491_};
return _res;
}
}
v___jp_492_:
{
lean_object* v___x_497_; 
lean_inc_ref(v_e_413_);
v___x_497_ = lean_infer_type(v_e_413_, v___y_493_, v___y_494_, v___y_495_, v___y_496_);
if (lean_ptr_tag(v___x_497_) == 0)
{
lean_object* v_a_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___y_501_; uint8_t v___y_502_; 
v_a_498_ = lean_ctor_get(v___x_497_, 0);
lean_inc_n(v_a_498_, 2);
lean_dec_ref_known(v___x_497_, 1);
v___x_499_ = lean_array_get_size(v_discrs_414_);
v___x_500_ = l_Nat_foldRev___at___00Lean_Meta_MatcherApp_addArg_spec__0(v_discrs_414_, v_motiveArgs_421_, v___x_499_, v_a_498_);
{
struct lean_results_1 _res = l_Lean_mkArrow(v___x_500_, v_motiveBody_422_, v___y_495_, v___y_496_);
v___y_501_ = _res.v0;
v___y_502_ = _res.v1;
}
if (v___y_502_ == 0)
{
lean_object* v_uElimPos_x3f_503_; 
v_uElimPos_x3f_503_ = lean_ctor_get(v_toMatcherInfo_415_, 3);
if (!lean_is_scalar(v_uElimPos_x3f_503_))
{
lean_object* v_val_504_; lean_object* v___y_505_; uint8_t v___y_506_; 
v_val_504_ = lean_ctor_get(v_uElimPos_x3f_503_, 0);
lean_inc(v___y_501_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___y_501_, v___y_493_, v___y_494_, v___y_495_, v___y_496_);
v___y_505_ = _res.v0;
v___y_506_ = _res.v1;
}
if (v___y_506_ == 0)
{
lean_object* v___x_507_; 
v___x_507_ = lean_array_set(v_matcherLevels_420_, v_val_504_, v___y_505_);
v___y_460_ = v_matcherName_416_;
v___y_461_ = v_a_498_;
v___y_462_ = v_alts_417_;
v___y_463_ = v_params_418_;
v___y_464_ = v___y_501_;
v___y_465_ = v_remaining_419_;
v___y_466_ = v_discrs_414_;
v___y_467_ = v_toMatcherInfo_415_;
v_matcherLevels_468_ = v___x_507_;
v___y_469_ = v___y_493_;
v___y_470_ = v___y_494_;
v___y_471_ = v___y_495_;
v___y_472_ = v___y_496_;
goto v___jp_459_;
}
else
{
uint8_t v_tag_508_; 
lean_dec(v___y_501_);
lean_dec(v_a_498_);
lean_dec_ref(v_matcherLevels_420_);
lean_dec_ref(v_params_418_);
lean_dec_ref(v_alts_417_);
lean_dec(v_matcherName_416_);
lean_dec_ref(v_toMatcherInfo_415_);
lean_dec_ref(v_discrs_414_);
lean_dec_ref(v_e_413_);
lean_dec_ref(v_matcherApp_412_);
v_tag_508_ = 1;
struct lean_results_1 _res = {v___y_505_, v_tag_508_};
return _res;
}
}
else
{
v___y_460_ = v_matcherName_416_;
v___y_461_ = v_a_498_;
v___y_462_ = v_alts_417_;
v___y_463_ = v_params_418_;
v___y_464_ = v___y_501_;
v___y_465_ = v_remaining_419_;
v___y_466_ = v_discrs_414_;
v___y_467_ = v_toMatcherInfo_415_;
v_matcherLevels_468_ = v_matcherLevels_420_;
v___y_469_ = v___y_493_;
v___y_470_ = v___y_494_;
v___y_471_ = v___y_495_;
v___y_472_ = v___y_496_;
goto v___jp_459_;
}
}
else
{
uint8_t v_tag_509_; 
lean_dec(v_a_498_);
lean_dec_ref(v_matcherLevels_420_);
lean_dec_ref(v_params_418_);
lean_dec_ref(v_alts_417_);
lean_dec(v_matcherName_416_);
lean_dec_ref(v_toMatcherInfo_415_);
lean_dec_ref(v_discrs_414_);
lean_dec_ref(v_e_413_);
lean_dec_ref(v_matcherApp_412_);
v_tag_509_ = 1;
struct lean_results_1 _res = {v___y_501_, v_tag_509_};
return _res;
}
}
else
{
lean_object* v_a_510_; uint8_t v_tag_511_; 
lean_dec_ref(v_motiveBody_422_);
lean_dec_ref(v_matcherLevels_420_);
lean_dec_ref(v_params_418_);
lean_dec_ref(v_alts_417_);
lean_dec(v_matcherName_416_);
lean_dec_ref(v_toMatcherInfo_415_);
lean_dec_ref(v_discrs_414_);
lean_dec_ref(v_e_413_);
lean_dec_ref(v_matcherApp_412_);
v_a_510_ = lean_ctor_get(v___x_497_, 0);
lean_inc(v_a_510_);
lean_dec_ref_known(v___x_497_, 1);
v_tag_511_ = 1;
struct lean_results_1 _res = {v_a_510_, v_tag_511_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_addArg___lam__0___boxed(lean_object* v_matcherApp_525_, lean_object* v_e_526_, lean_object* v_discrs_527_, lean_object* v_toMatcherInfo_528_, lean_object* v_matcherName_529_, lean_object* v_alts_530_, lean_object* v_params_531_, lean_object* v_remaining_532_, lean_object* v_matcherLevels_533_, lean_object* v_motiveArgs_534_, lean_object* v_motiveBody_535_, lean_object* v___y_536_, lean_object* v___y_537_, lean_object* v___y_538_, lean_object* v___y_539_, lean_object* v___y_540_){
_start:
{
lean_object* v_res_541_; 
{
struct lean_results_1 _res = l_Lean_Meta_MatcherApp_addArg___lam__0(v_matcherApp_525_, v_e_526_, v_discrs_527_, v_toMatcherInfo_528_, v_matcherName_529_, v_alts_530_, v_params_531_, v_remaining_532_, v_matcherLevels_533_, v_motiveArgs_534_, v_motiveBody_535_, v___y_536_, v___y_537_, v___y_538_, v___y_539_);
v_res_541_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_541_, 0, _res.v0);
}
lean_dec(v___y_539_);
lean_dec_ref(v___y_538_);
lean_dec(v___y_537_);
lean_dec_ref(v___y_536_);
lean_dec_ref(v_motiveArgs_534_);
lean_dec_ref(v_remaining_532_);
return v_res_541_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_addArg(lean_object* v_matcherApp_542_, lean_object* v_e_543_, lean_object* v_a_544_, lean_object* v_a_545_, lean_object* v_a_546_, lean_object* v_a_547_){
_start:
{
lean_object* v_toMatcherInfo_549_; lean_object* v_matcherName_550_; lean_object* v_matcherLevels_551_; lean_object* v_params_552_; lean_object* v_motive_553_; lean_object* v_discrs_554_; lean_object* v_alts_555_; lean_object* v_remaining_556_; lean_object* v___f_557_; uint8_t v___x_558_; 
v_toMatcherInfo_549_ = lean_ctor_get(v_matcherApp_542_, 0);
lean_inc_ref(v_toMatcherInfo_549_);
v_matcherName_550_ = lean_ctor_get(v_matcherApp_542_, 1);
lean_inc(v_matcherName_550_);
v_matcherLevels_551_ = lean_ctor_get(v_matcherApp_542_, 2);
lean_inc_ref(v_matcherLevels_551_);
v_params_552_ = lean_ctor_get(v_matcherApp_542_, 3);
lean_inc_ref(v_params_552_);
v_motive_553_ = lean_ctor_get(v_matcherApp_542_, 4);
lean_inc_ref(v_motive_553_);
v_discrs_554_ = lean_ctor_get(v_matcherApp_542_, 5);
lean_inc_ref(v_discrs_554_);
v_alts_555_ = lean_ctor_get(v_matcherApp_542_, 6);
lean_inc_ref(v_alts_555_);
v_remaining_556_ = lean_ctor_get(v_matcherApp_542_, 7);
lean_inc_ref(v_remaining_556_);
v___f_557_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_addArg___lam__0___boxed), 16, 9);
lean_closure_set(v___f_557_, 0, v_matcherApp_542_);
lean_closure_set(v___f_557_, 1, v_e_543_);
lean_closure_set(v___f_557_, 2, v_discrs_554_);
lean_closure_set(v___f_557_, 3, v_toMatcherInfo_549_);
lean_closure_set(v___f_557_, 4, v_matcherName_550_);
lean_closure_set(v___f_557_, 5, v_alts_555_);
lean_closure_set(v___f_557_, 6, v_params_552_);
lean_closure_set(v___f_557_, 7, v_remaining_556_);
lean_closure_set(v___f_557_, 8, v_matcherLevels_551_);
v___x_558_ = 0;
return l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1___redArg(v_motive_553_, v___f_557_, v___x_558_, v_a_544_, v_a_545_, v_a_546_, v_a_547_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_addArg___boxed(lean_object* v_matcherApp_561_, lean_object* v_e_562_, lean_object* v_a_563_, lean_object* v_a_564_, lean_object* v_a_565_, lean_object* v_a_566_, lean_object* v_a_567_){
_start:
{
lean_object* v_res_568_; 
{
struct lean_results_1 _res = l_Lean_Meta_MatcherApp_addArg(v_matcherApp_561_, v_e_562_, v_a_563_, v_a_564_, v_a_565_, v_a_566_);
v_res_568_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_568_, 0, _res.v0);
}
lean_dec(v_a_566_);
lean_dec_ref(v_a_565_);
lean_dec(v_a_564_);
lean_dec_ref(v_a_563_);
return v_res_568_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_addArg_x3f(lean_object* v_matcherApp_569_, lean_object* v_e_570_, lean_object* v_a_571_, lean_object* v_a_572_, lean_object* v_a_573_, lean_object* v_a_574_){
_start:
{
lean_object* v___y_576_; uint8_t v___y_577_; 
{
struct lean_results_1 _res = l_Lean_Meta_MatcherApp_addArg(v_matcherApp_569_, v_e_570_, v_a_571_, v_a_572_, v_a_573_, v_a_574_);
v___y_576_ = _res.v0;
v___y_577_ = _res.v1;
}
if (v___y_577_ == 0)
{
lean_object* v___x_578_; uint8_t v_tag_579_; 
v___x_578_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_578_, 0, v___y_576_);
v_tag_579_ = 0;
struct lean_results_1 _res = {v___x_578_, v_tag_579_};
return _res;
}
else
{
uint8_t v___x_580_; 
v___x_580_ = l_Lean_Exception_isInterrupt(v___y_576_);
if (v___x_580_ == 0)
{
uint8_t v___x_581_; 
lean_inc(v___y_576_);
v___x_581_ = l_Lean_Exception_isRuntime(v___y_576_);
if (v___x_581_ == 0)
{
lean_object* v___x_582_; uint8_t v_tag_583_; 
lean_dec(v___y_576_);
v___x_582_ = lean_box(0);
v_tag_583_ = 0;
struct lean_results_1 _res = {v___x_582_, v_tag_583_};
return _res;
}
else
{
uint8_t v_tag_584_; 
v_tag_584_ = 1;
struct lean_results_1 _res = {v___y_576_, v_tag_584_};
return _res;
}
}
else
{
uint8_t v_tag_585_; 
v_tag_585_ = 1;
struct lean_results_1 _res = {v___y_576_, v_tag_585_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_addArg_x3f___boxed(lean_object* v_matcherApp_586_, lean_object* v_e_587_, lean_object* v_a_588_, lean_object* v_a_589_, lean_object* v_a_590_, lean_object* v_a_591_, lean_object* v_a_592_){
_start:
{
lean_object* v_res_593_; 
{
struct lean_results_1 _res = l_Lean_Meta_MatcherApp_addArg_x3f(v_matcherApp_586_, v_e_587_, v_a_588_, v_a_589_, v_a_590_, v_a_591_);
v_res_593_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_593_, 0, _res.v0);
}
lean_dec(v_a_591_);
lean_dec_ref(v_a_590_);
lean_dec(v_a_589_);
lean_dec_ref(v_a_588_);
return v_res_593_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___redArg(lean_object* v_type_594_, lean_object* v_maxFVars_x3f_595_, lean_object* v_k_596_, uint8_t v_cleanupAnnotations_597_, uint8_t v_whnfType_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_){
_start:
{
lean_object* v___f_604_; lean_object* v___y_605_; uint8_t v___y_606_; 
v___f_604_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_604_, 0, v_k_596_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_594_, v_maxFVars_x3f_595_, v___f_604_, v_cleanupAnnotations_597_, v_whnfType_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_);
v___y_605_ = _res.v0;
v___y_606_ = _res.v1;
}
if (v___y_606_ == 0)
{
uint8_t v_tag_607_; 
v_tag_607_ = 0;
struct lean_results_1 _res = {v___y_605_, v_tag_607_};
return _res;
}
else
{
uint8_t v_tag_608_; 
v_tag_608_ = 1;
struct lean_results_1 _res = {v___y_605_, v_tag_608_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___redArg___boxed(lean_object* v_type_609_, lean_object* v_maxFVars_x3f_610_, lean_object* v_k_611_, lean_object* v_cleanupAnnotations_612_, lean_object* v_whnfType_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_, lean_object* v___y_618_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_619_; uint8_t v_whnfType_boxed_620_; lean_object* v_res_621_; 
v_cleanupAnnotations_boxed_619_ = lean_unbox(v_cleanupAnnotations_612_);
v_whnfType_boxed_620_ = lean_unbox(v_whnfType_613_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___redArg(v_type_609_, v_maxFVars_x3f_610_, v_k_611_, v_cleanupAnnotations_boxed_619_, v_whnfType_boxed_620_, v___y_614_, v___y_615_, v___y_616_, v___y_617_);
v_res_621_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_621_, 0, _res.v0);
}
lean_dec(v___y_617_);
lean_dec_ref(v___y_616_);
lean_dec(v___y_615_);
lean_dec_ref(v___y_614_);
return v_res_621_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1(lean_object* v_00_u03b1_622_, lean_object* v_type_623_, lean_object* v_maxFVars_x3f_624_, lean_object* v_k_625_, uint8_t v_cleanupAnnotations_626_, uint8_t v_whnfType_627_, lean_object* v___y_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_){
_start:
{
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___redArg(v_type_623_, v_maxFVars_x3f_624_, v_k_625_, v_cleanupAnnotations_626_, v_whnfType_627_, v___y_628_, v___y_629_, v___y_630_, v___y_631_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___boxed(lean_object* v_00_u03b1_635_, lean_object* v_type_636_, lean_object* v_maxFVars_x3f_637_, lean_object* v_k_638_, lean_object* v_cleanupAnnotations_639_, lean_object* v_whnfType_640_, lean_object* v___y_641_, lean_object* v___y_642_, lean_object* v___y_643_, lean_object* v___y_644_, lean_object* v___y_645_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_646_; uint8_t v_whnfType_boxed_647_; lean_object* v_res_648_; 
v_cleanupAnnotations_boxed_646_ = lean_unbox(v_cleanupAnnotations_639_);
v_whnfType_boxed_647_ = lean_unbox(v_whnfType_640_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1(v_00_u03b1_635_, v_type_636_, v_maxFVars_x3f_637_, v_k_638_, v_cleanupAnnotations_boxed_646_, v_whnfType_boxed_647_, v___y_641_, v___y_642_, v___y_643_, v___y_644_);
v_res_648_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_648_, 0, _res.v0);
}
lean_dec(v___y_644_);
lean_dec_ref(v___y_643_);
lean_dec(v___y_642_);
lean_dec_ref(v___y_641_);
return v_res_648_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__4___redArg(lean_object* v_type_649_, lean_object* v_k_650_, uint8_t v_cleanupAnnotations_651_, lean_object* v___y_652_, lean_object* v___y_653_, lean_object* v___y_654_, lean_object* v___y_655_){
_start:
{
lean_object* v___f_657_; uint8_t v___x_658_; lean_object* v___x_659_; lean_object* v___y_660_; uint8_t v___y_661_; 
v___f_657_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_657_, 0, v_k_650_);
v___x_658_ = 0;
v___x_659_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_658_, v___x_659_, v_type_649_, v___f_657_, v_cleanupAnnotations_651_, v___x_658_, v___y_652_, v___y_653_, v___y_654_, v___y_655_);
v___y_660_ = _res.v0;
v___y_661_ = _res.v1;
}
if (v___y_661_ == 0)
{
uint8_t v_tag_662_; 
v_tag_662_ = 0;
struct lean_results_1 _res = {v___y_660_, v_tag_662_};
return _res;
}
else
{
uint8_t v_tag_663_; 
v_tag_663_ = 1;
struct lean_results_1 _res = {v___y_660_, v_tag_663_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__4___redArg___boxed(lean_object* v_type_664_, lean_object* v_k_665_, lean_object* v_cleanupAnnotations_666_, lean_object* v___y_667_, lean_object* v___y_668_, lean_object* v___y_669_, lean_object* v___y_670_, lean_object* v___y_671_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_672_; lean_object* v_res_673_; 
v_cleanupAnnotations_boxed_672_ = lean_unbox(v_cleanupAnnotations_666_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__4___redArg(v_type_664_, v_k_665_, v_cleanupAnnotations_boxed_672_, v___y_667_, v___y_668_, v___y_669_, v___y_670_);
v_res_673_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_673_, 0, _res.v0);
}
lean_dec(v___y_670_);
lean_dec_ref(v___y_669_);
lean_dec(v___y_668_);
lean_dec_ref(v___y_667_);
return v_res_673_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__4(lean_object* v_00_u03b1_674_, lean_object* v_type_675_, lean_object* v_k_676_, uint8_t v_cleanupAnnotations_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_){
_start:
{
return l_Lean_Meta_forallTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__4___redArg(v_type_675_, v_k_676_, v_cleanupAnnotations_677_, v___y_678_, v___y_679_, v___y_680_, v___y_681_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__4___boxed(lean_object* v_00_u03b1_685_, lean_object* v_type_686_, lean_object* v_k_687_, lean_object* v_cleanupAnnotations_688_, lean_object* v___y_689_, lean_object* v___y_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_694_; lean_object* v_res_695_; 
v_cleanupAnnotations_boxed_694_ = lean_unbox(v_cleanupAnnotations_688_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__4(v_00_u03b1_685_, v_type_686_, v_k_687_, v_cleanupAnnotations_boxed_694_, v___y_689_, v___y_690_, v___y_691_, v___y_692_);
v_res_695_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_695_, 0, _res.v0);
}
lean_dec(v___y_692_);
lean_dec_ref(v___y_691_);
lean_dec(v___y_690_);
lean_dec_ref(v___y_689_);
return v_res_695_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_refineThrough_spec__2(size_t v_sz_696_, size_t v_i_697_, lean_object* v_bs_698_, lean_object* v___y_699_, lean_object* v___y_700_, lean_object* v___y_701_, lean_object* v___y_702_){
_start:
{
uint8_t v___x_704_; 
v___x_704_ = lean_usize_dec_lt(v_i_697_, v_sz_696_);
if (v___x_704_ == 0)
{
uint8_t v_tag_705_; 
v_tag_705_ = 0;
struct lean_results_1 _res = {v_bs_698_, v_tag_705_};
return _res;
}
else
{
lean_object* v_v_706_; lean_object* v___x_707_; lean_object* v_bs_x27_708_; lean_object* v___x_709_; 
v_v_706_ = lean_array_uget(v_bs_698_, v_i_697_);
v___x_707_ = lean_unsigned_to_nat(0u);
v_bs_x27_708_ = lean_array_uset(v_bs_698_, v_i_697_, v___x_707_);
v___x_709_ = lean_infer_type(v_v_706_, v___y_699_, v___y_700_, v___y_701_, v___y_702_);
if (lean_ptr_tag(v___x_709_) == 0)
{
lean_object* v_a_710_; size_t v___x_711_; size_t v___x_712_; lean_object* v___x_713_; 
v_a_710_ = lean_ctor_get(v___x_709_, 0);
lean_inc(v_a_710_);
lean_dec_ref_known(v___x_709_, 1);
v___x_711_ = ((size_t)1ULL);
v___x_712_ = lean_usize_add(v_i_697_, v___x_711_);
v___x_713_ = lean_array_uset(v_bs_x27_708_, v_i_697_, v_a_710_);
v_i_697_ = v___x_712_;
v_bs_698_ = v___x_713_;
goto _start;
}
else
{
lean_object* v_a_716_; uint8_t v_tag_717_; 
lean_dec_ref(v_bs_x27_708_);
v_a_716_ = lean_ctor_get(v___x_709_, 0);
lean_inc(v_a_716_);
lean_dec_ref_known(v___x_709_, 1);
v_tag_717_ = 1;
struct lean_results_1 _res = {v_a_716_, v_tag_717_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_refineThrough_spec__2___boxed(lean_object* v_sz_718_, lean_object* v_i_719_, lean_object* v_bs_720_, lean_object* v___y_721_, lean_object* v___y_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_){
_start:
{
size_t v_sz_boxed_726_; size_t v_i_boxed_727_; lean_object* v_res_728_; 
v_sz_boxed_726_ = lean_unbox_usize(v_sz_718_);
lean_dec(v_sz_718_);
v_i_boxed_727_ = lean_unbox_usize(v_i_719_);
lean_dec(v_i_719_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_refineThrough_spec__2(v_sz_boxed_726_, v_i_boxed_727_, v_bs_720_, v___y_721_, v___y_722_, v___y_723_, v___y_724_);
v_res_728_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_728_, 0, _res.v0);
}
lean_dec(v___y_724_);
lean_dec_ref(v___y_723_);
lean_dec(v___y_722_);
lean_dec_ref(v___y_721_);
return v_res_728_;
}
}
static lean_object* _init_l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0___closed__1(void){
_start:
{
lean_object* v___x_730_; lean_object* v___x_731_; 
v___x_730_ = ((lean_object*)(l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0___closed__0));
v___x_731_ = l_Lean_stringToMessageData(v___x_730_);
return v___x_731_;
}
}
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0(uint8_t v___x_732_, uint8_t v___x_733_, uint8_t v___x_734_, lean_object* v_a_735_, lean_object* v_fvs_736_, lean_object* v_body_737_, lean_object* v___y_738_, lean_object* v___y_739_, lean_object* v___y_740_, lean_object* v___y_741_){
_start:
{
lean_object* v___x_752_; uint8_t v___x_753_; 
v___x_752_ = lean_array_get_size(v_fvs_736_);
v___x_753_ = lean_nat_dec_eq(v___x_752_, v_a_735_);
if (v___x_753_ == 0)
{
lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___y_761_; uint8_t v___y_762_; uint8_t v_tag_763_; 
v___x_754_ = lean_obj_once(&l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0___closed__1, &l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0___closed__1_once, _init_l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0___closed__1);
v___x_755_ = l_Nat_reprFast(v_a_735_);
v___x_756_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_756_, 0, v___x_755_);
v___x_757_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_757_, 0, v___x_756_);
v___x_758_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_758_, 0, v___x_754_);
lean_ctor_set(v___x_758_, 1, v___x_757_);
v___x_759_ = lean_obj_once(&l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5, &l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5_once, _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5);
v___x_760_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_760_, 0, v___x_758_);
lean_ctor_set(v___x_760_, 1, v___x_759_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_760_, v___y_738_, v___y_739_, v___y_740_, v___y_741_);
v___y_761_ = _res.v0;
v___y_762_ = _res.v1;
}
v_tag_763_ = 1;
struct lean_results_1 _res = {v___y_761_, v_tag_763_};
return _res;
}
else
{
goto v___jp_743_;
}
v___jp_743_:
{
lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; 
v___x_744_ = lean_unsigned_to_nat(2u);
v___x_745_ = l_Lean_Expr_getAppNumArgs(v_body_737_);
v___x_746_ = lean_nat_sub(v___x_745_, v___x_744_);
lean_dec(v___x_745_);
v___x_747_ = lean_unsigned_to_nat(1u);
v___x_748_ = lean_nat_sub(v___x_746_, v___x_747_);
lean_dec(v___x_746_);
v___x_749_ = l_Lean_Expr_getRevArg_x21(v_body_737_, v___x_748_);
return l_Lean_Meta_mkLambdaFVars(v_fvs_736_, v___x_749_, v___x_732_, v___x_733_, v___x_732_, v___x_733_, v___x_734_, v___y_738_, v___y_739_, v___y_740_, v___y_741_);
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0___boxed(lean_object* v___x_764_, lean_object* v___x_765_, lean_object* v___x_766_, lean_object* v_a_767_, lean_object* v_fvs_768_, lean_object* v_body_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_, lean_object* v___y_773_, lean_object* v___y_774_){
_start:
{
uint8_t v___x_3532__boxed_775_; uint8_t v___x_3533__boxed_776_; uint8_t v___x_3534__boxed_777_; lean_object* v_res_778_; 
v___x_3532__boxed_775_ = lean_unbox(v___x_764_);
v___x_3533__boxed_776_ = lean_unbox(v___x_765_);
v___x_3534__boxed_777_ = lean_unbox(v___x_766_);
{
struct lean_results_1 _res = l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0(v___x_3532__boxed_775_, v___x_3533__boxed_776_, v___x_3534__boxed_777_, v_a_767_, v_fvs_768_, v_body_769_, v___y_770_, v___y_771_, v___y_772_, v___y_773_);
v_res_778_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_778_, 0, _res.v0);
}
lean_dec(v___y_773_);
lean_dec_ref(v___y_772_);
lean_dec(v___y_771_);
lean_dec_ref(v___y_770_);
lean_dec_ref(v_body_769_);
lean_dec_ref(v_fvs_768_);
lean_dec(v_a_767_);
return v_res_778_;
}
}
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3(lean_object* v_as_779_, lean_object* v_bs_780_, lean_object* v_i_781_, lean_object* v_cs_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_){
_start:
{
lean_object* v___x_788_; uint8_t v___x_789_; 
v___x_788_ = lean_array_get_size(v_as_779_);
v___x_789_ = lean_nat_dec_lt(v_i_781_, v___x_788_);
if (v___x_789_ == 0)
{
uint8_t v_tag_790_; 
lean_dec(v_i_781_);
v_tag_790_ = 0;
struct lean_results_1 _res = {v_cs_782_, v_tag_790_};
return _res;
}
else
{
lean_object* v___x_791_; uint8_t v___x_792_; 
v___x_791_ = lean_array_get_size(v_bs_780_);
v___x_792_ = lean_nat_dec_lt(v_i_781_, v___x_791_);
if (v___x_792_ == 0)
{
uint8_t v_tag_793_; 
lean_dec(v_i_781_);
v_tag_793_ = 0;
struct lean_results_1 _res = {v_cs_782_, v_tag_793_};
return _res;
}
else
{
uint8_t v___x_794_; uint8_t v___x_795_; lean_object* v_a_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___f_800_; lean_object* v_b_801_; lean_object* v___x_802_; lean_object* v___y_803_; uint8_t v___y_804_; 
v___x_794_ = 0;
v___x_795_ = 1;
v_a_796_ = lean_array_fget_borrowed(v_as_779_, v_i_781_);
v___x_797_ = lean_box(v___x_794_);
v___x_798_ = lean_box(v___x_792_);
v___x_799_ = lean_box(v___x_795_);
lean_inc_n(v_a_796_, 2);
v___f_800_ = lean_alloc_closure((void*)(l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___lam__0___boxed), 11, 4);
lean_closure_set(v___f_800_, 0, v___x_797_);
lean_closure_set(v___f_800_, 1, v___x_798_);
lean_closure_set(v___f_800_, 2, v___x_799_);
lean_closure_set(v___f_800_, 3, v_a_796_);
v_b_801_ = lean_array_fget_borrowed(v_bs_780_, v_i_781_);
v___x_802_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_802_, 0, v_a_796_);
lean_inc(v_b_801_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___redArg(v_b_801_, v___x_802_, v___f_800_, v___x_794_, v___x_794_, v___y_783_, v___y_784_, v___y_785_, v___y_786_);
v___y_803_ = _res.v0;
v___y_804_ = _res.v1;
}
if (v___y_804_ == 0)
{
lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; 
v___x_805_ = lean_unsigned_to_nat(1u);
v___x_806_ = lean_nat_add(v_i_781_, v___x_805_);
lean_dec(v_i_781_);
v___x_807_ = lean_array_push(v_cs_782_, v___y_803_);
v_i_781_ = v___x_806_;
v_cs_782_ = v___x_807_;
goto _start;
}
else
{
uint8_t v_tag_810_; 
lean_dec_ref(v_cs_782_);
lean_dec(v_i_781_);
v_tag_810_ = 1;
struct lean_results_1 _res = {v___y_803_, v_tag_810_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3___boxed(lean_object* v_as_811_, lean_object* v_bs_812_, lean_object* v_i_813_, lean_object* v_cs_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_){
_start:
{
lean_object* v_res_820_; 
{
struct lean_results_1 _res = l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3(v_as_811_, v_bs_812_, v_i_813_, v_cs_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_);
v_res_820_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_820_, 0, _res.v0);
}
lean_dec(v___y_818_);
lean_dec_ref(v___y_817_);
lean_dec(v___y_816_);
lean_dec_ref(v___y_815_);
lean_dec_ref(v_bs_812_);
lean_dec_ref(v_as_811_);
return v_res_820_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_refineThrough___lam__0(lean_object* v_matcherApp_823_, lean_object* v_altAuxs_824_, lean_object* v_x_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_){
_start:
{
size_t v_sz_831_; size_t v___x_832_; lean_object* v___y_833_; uint8_t v___y_834_; 
v_sz_831_ = lean_array_size(v_altAuxs_824_);
v___x_832_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_refineThrough_spec__2(v_sz_831_, v___x_832_, v_altAuxs_824_, v___y_826_, v___y_827_, v___y_828_, v___y_829_);
v___y_833_ = _res.v0;
v___y_834_ = _res.v1;
}
if (v___y_834_ == 0)
{
lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___y_838_; uint8_t v___y_839_; 
v___x_835_ = l_Lean_Meta_MatcherApp_altNumParams(v_matcherApp_823_);
v___x_836_ = lean_unsigned_to_nat(0u);
v___x_837_ = ((lean_object*)(l_Lean_Meta_MatcherApp_refineThrough___lam__0___closed__0));
{
struct lean_results_1 _res = l_Array_zipWithMAux___at___00Lean_Meta_MatcherApp_refineThrough_spec__3(v___x_835_, v___y_833_, v___x_836_, v___x_837_, v___y_826_, v___y_827_, v___y_828_, v___y_829_);
v___y_838_ = _res.v0;
v___y_839_ = _res.v1;
}
lean_dec(v___y_833_);
lean_dec_ref(v___x_835_);
struct lean_results_1 _res = {v___y_838_, v___y_839_};
return _res;
}
else
{
lean_dec_ref(v_matcherApp_823_);
struct lean_results_1 _res = {v___y_833_, v___y_834_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_refineThrough___lam__0___boxed(lean_object* v_matcherApp_840_, lean_object* v_altAuxs_841_, lean_object* v_x_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_, lean_object* v___y_846_, lean_object* v___y_847_){
_start:
{
lean_object* v_res_848_; 
{
struct lean_results_1 _res = l_Lean_Meta_MatcherApp_refineThrough___lam__0(v_matcherApp_840_, v_altAuxs_841_, v_x_842_, v___y_843_, v___y_844_, v___y_845_, v___y_846_);
v_res_848_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_848_, 0, _res.v0);
}
lean_dec(v___y_846_);
lean_dec_ref(v___y_845_);
lean_dec(v___y_844_);
lean_dec_ref(v___y_843_);
lean_dec_ref(v_x_842_);
return v_res_848_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_MatcherApp_refineThrough_spec__0___redArg(lean_object* v_motiveArgs_849_, lean_object* v___x_850_, lean_object* v_i_851_, lean_object* v_a_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_){
_start:
{
lean_object* v_zero_858_; uint8_t v_isZero_859_; 
v_zero_858_ = lean_unsigned_to_nat(0u);
v_isZero_859_ = lean_nat_dec_eq(v_i_851_, v_zero_858_);
if (v_isZero_859_ == 1)
{
uint8_t v_tag_860_; 
lean_dec(v_i_851_);
v_tag_860_ = 0;
struct lean_results_1 _res = {v_a_852_, v_tag_860_};
return _res;
}
else
{
lean_object* v___x_861_; lean_object* v_one_862_; lean_object* v_n_863_; lean_object* v_motiveArg_864_; lean_object* v_discr_865_; lean_object* v___x_866_; lean_object* v___y_867_; uint8_t v___y_868_; 
v___x_861_ = l_Lean_instInhabitedExpr;
v_one_862_ = lean_unsigned_to_nat(1u);
v_n_863_ = lean_nat_sub(v_i_851_, v_one_862_);
lean_dec(v_i_851_);
v_motiveArg_864_ = lean_array_get_borrowed(v___x_861_, v_motiveArgs_849_, v_n_863_);
v_discr_865_ = lean_array_fget_borrowed(v___x_850_, v_n_863_);
v___x_866_ = lean_box(0);
lean_inc(v_discr_865_);
{
struct lean_results_1 _res = l_Lean_Meta_kabstract(v_a_852_, v_discr_865_, v___x_866_, v___y_853_, v___y_854_, v___y_855_, v___y_856_);
v___y_867_ = _res.v0;
v___y_868_ = _res.v1;
}
if (v___y_868_ == 0)
{
lean_object* v___x_869_; 
v___x_869_ = lean_expr_instantiate1(v___y_867_, v_motiveArg_864_);
lean_dec(v___y_867_);
v_i_851_ = v_n_863_;
v_a_852_ = v___x_869_;
goto _start;
}
else
{
lean_dec(v_n_863_);
struct lean_results_1 _res = {v___y_867_, v___y_868_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_MatcherApp_refineThrough_spec__0___redArg___boxed(lean_object* v_motiveArgs_872_, lean_object* v___x_873_, lean_object* v_i_874_, lean_object* v_a_875_, lean_object* v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_){
_start:
{
lean_object* v_res_881_; 
{
struct lean_results_1 _res = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_MatcherApp_refineThrough_spec__0___redArg(v_motiveArgs_872_, v___x_873_, v_i_874_, v_a_875_, v___y_876_, v___y_877_, v___y_878_, v___y_879_);
v_res_881_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_881_, 0, _res.v0);
}
lean_dec(v___y_879_);
lean_dec_ref(v___y_878_);
lean_dec(v___y_877_);
lean_dec_ref(v___y_876_);
lean_dec_ref(v___x_873_);
lean_dec_ref(v_motiveArgs_872_);
return v_res_881_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__1(void){
_start:
{
lean_object* v___x_883_; lean_object* v___x_884_; 
v___x_883_ = ((lean_object*)(l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__0));
v___x_884_ = l_Lean_stringToMessageData(v___x_883_);
return v___x_884_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__3(void){
_start:
{
lean_object* v___x_886_; lean_object* v___x_887_; 
v___x_886_ = ((lean_object*)(l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__2));
v___x_887_ = l_Lean_stringToMessageData(v___x_886_);
return v___x_887_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_refineThrough___lam__1(lean_object* v___f_888_, lean_object* v_discrs_889_, lean_object* v_e_890_, lean_object* v_toMatcherInfo_891_, lean_object* v_matcherName_892_, lean_object* v_params_893_, lean_object* v_matcherLevels_894_, lean_object* v_motiveArgs_895_, lean_object* v___motiveBody_896_, lean_object* v___y_897_, lean_object* v___y_898_, lean_object* v___y_899_, lean_object* v___y_900_){
_start:
{
lean_object* v___y_903_; uint8_t v___y_904_; lean_object* v___y_905_; lean_object* v___y_906_; lean_object* v___y_907_; lean_object* v___y_908_; lean_object* v___y_909_; lean_object* v___y_917_; lean_object* v___y_918_; lean_object* v___y_919_; lean_object* v___y_920_; lean_object* v_matcherLevels_921_; lean_object* v___y_922_; lean_object* v___y_923_; lean_object* v___y_924_; lean_object* v___y_925_; lean_object* v___y_946_; lean_object* v___y_947_; lean_object* v___y_948_; lean_object* v___y_949_; lean_object* v___x_961_; lean_object* v___x_962_; uint8_t v___x_963_; 
v___x_961_ = lean_array_get_size(v_motiveArgs_895_);
v___x_962_ = lean_array_get_size(v_discrs_889_);
v___x_963_ = lean_nat_dec_eq(v___x_961_, v___x_962_);
if (v___x_963_ == 0)
{
lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___y_971_; uint8_t v___y_972_; uint8_t v_tag_973_; 
lean_dec_ref(v_matcherLevels_894_);
lean_dec(v_matcherName_892_);
lean_dec_ref(v_e_890_);
lean_dec_ref(v___f_888_);
v___x_964_ = lean_obj_once(&l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__3, &l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__3_once, _init_l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__3);
v___x_965_ = l_Nat_reprFast(v___x_962_);
v___x_966_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_966_, 0, v___x_965_);
v___x_967_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_967_, 0, v___x_966_);
v___x_968_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_968_, 0, v___x_964_);
lean_ctor_set(v___x_968_, 1, v___x_967_);
v___x_969_ = lean_obj_once(&l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5, &l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5_once, _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5);
v___x_970_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_970_, 0, v___x_968_);
lean_ctor_set(v___x_970_, 1, v___x_969_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_970_, v___y_897_, v___y_898_, v___y_899_, v___y_900_);
v___y_971_ = _res.v0;
v___y_972_ = _res.v1;
}
v_tag_973_ = 1;
struct lean_results_1 _res = {v___y_971_, v_tag_973_};
return _res;
}
else
{
v___y_946_ = v___y_897_;
v___y_947_ = v___y_898_;
v___y_948_ = v___y_899_;
v___y_949_ = v___y_900_;
goto v___jp_945_;
}
v___jp_902_:
{
lean_object* v___x_910_; 
v___x_910_ = lean_infer_type(v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_);
if (lean_ptr_tag(v___x_910_) == 0)
{
lean_object* v_a_911_; 
v_a_911_ = lean_ctor_get(v___x_910_, 0);
lean_inc(v_a_911_);
lean_dec_ref_known(v___x_910_, 1);
return l_Lean_Meta_forallTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__4___redArg(v_a_911_, v___y_903_, v___y_904_, v___y_906_, v___y_907_, v___y_908_, v___y_909_);
}
else
{
lean_object* v_a_914_; uint8_t v_tag_915_; 
lean_dec_ref(v___y_903_);
v_a_914_ = lean_ctor_get(v___x_910_, 0);
lean_inc(v_a_914_);
lean_dec_ref_known(v___x_910_, 1);
v_tag_915_ = 1;
struct lean_results_1 _res = {v_a_914_, v_tag_915_};
return _res;
}
}
v___jp_916_:
{
uint8_t v___x_926_; uint8_t v___x_927_; uint8_t v___x_928_; lean_object* v___y_929_; uint8_t v___y_930_; 
v___x_926_ = 0;
v___x_927_ = 1;
v___x_928_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_motiveArgs_895_, v___y_917_, v___x_926_, v___x_927_, v___x_926_, v___x_927_, v___x_928_, v___y_922_, v___y_923_, v___y_924_, v___y_925_);
v___y_929_ = _res.v0;
v___y_930_ = _res.v1;
}
if (v___y_930_ == 0)
{
lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___y_936_; uint8_t v___y_937_; 
v___x_931_ = lean_array_to_list(v_matcherLevels_921_);
v___x_932_ = l_Lean_mkConst(v___y_918_, v___x_931_);
v___x_933_ = l_Lean_mkAppN(v___x_932_, v___y_920_);
v___x_934_ = l_Lean_Expr_app___override(v___x_933_, v___y_929_);
v___x_935_ = l_Lean_mkAppN(v___x_934_, v___y_919_);
lean_inc_ref(v___x_935_);
{
struct lean_results_1 _res = l_Lean_Meta_isTypeCorrect(v___x_935_, v___y_922_, v___y_923_, v___y_924_, v___y_925_);
v___y_936_ = _res.v0;
v___y_937_ = _res.v1;
}
if (v___y_937_ == 0)
{
uint8_t v___x_938_; 
v___x_938_ = lean_unbox(v___y_936_);
lean_dec(v___y_936_);
if (v___x_938_ == 0)
{
lean_object* v___x_939_; lean_object* v___y_940_; uint8_t v___y_941_; uint8_t v_tag_942_; 
lean_dec_ref(v___x_935_);
lean_dec_ref(v___f_888_);
v___x_939_ = lean_obj_once(&l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__1, &l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__1_once, _init_l_Lean_Meta_MatcherApp_refineThrough___lam__1___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_939_, v___y_922_, v___y_923_, v___y_924_, v___y_925_);
v___y_940_ = _res.v0;
v___y_941_ = _res.v1;
}
v_tag_942_ = 1;
struct lean_results_1 _res = {v___y_940_, v_tag_942_};
return _res;
}
else
{
v___y_903_ = v___f_888_;
v___y_904_ = v___x_926_;
v___y_905_ = v___x_935_;
v___y_906_ = v___y_922_;
v___y_907_ = v___y_923_;
v___y_908_ = v___y_924_;
v___y_909_ = v___y_925_;
goto v___jp_902_;
}
}
else
{
uint8_t v_tag_943_; 
lean_dec_ref(v___x_935_);
lean_dec_ref(v___f_888_);
v_tag_943_ = 1;
struct lean_results_1 _res = {v___y_936_, v_tag_943_};
return _res;
}
}
else
{
uint8_t v_tag_944_; 
lean_dec_ref(v_matcherLevels_921_);
lean_dec(v___y_918_);
lean_dec_ref(v___f_888_);
v_tag_944_ = 1;
struct lean_results_1 _res = {v___y_929_, v_tag_944_};
return _res;
}
}
v___jp_945_:
{
lean_object* v___x_950_; lean_object* v___y_951_; uint8_t v___y_952_; 
v___x_950_ = lean_array_get_size(v_discrs_889_);
{
struct lean_results_1 _res = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_MatcherApp_refineThrough_spec__0___redArg(v_motiveArgs_895_, v_discrs_889_, v___x_950_, v_e_890_, v___y_946_, v___y_947_, v___y_948_, v___y_949_);
v___y_951_ = _res.v0;
v___y_952_ = _res.v1;
}
if (v___y_952_ == 0)
{
lean_object* v___y_953_; uint8_t v___y_954_; 
lean_inc(v___y_951_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___y_951_, v___y_951_, v___y_946_, v___y_947_, v___y_948_, v___y_949_);
v___y_953_ = _res.v0;
v___y_954_ = _res.v1;
}
if (v___y_954_ == 0)
{
lean_object* v_uElimPos_x3f_955_; 
v_uElimPos_x3f_955_ = lean_ctor_get(v_toMatcherInfo_891_, 3);
if (!lean_is_scalar(v_uElimPos_x3f_955_))
{
lean_object* v_val_956_; lean_object* v___x_957_; lean_object* v___x_958_; 
v_val_956_ = lean_ctor_get(v_uElimPos_x3f_955_, 0);
v___x_957_ = lean_box(0);
v___x_958_ = lean_array_set(v_matcherLevels_894_, v_val_956_, v___x_957_);
v___y_917_ = v___y_953_;
v___y_918_ = v_matcherName_892_;
v___y_919_ = v_discrs_889_;
v___y_920_ = v_params_893_;
v_matcherLevels_921_ = v___x_958_;
v___y_922_ = v___y_946_;
v___y_923_ = v___y_947_;
v___y_924_ = v___y_948_;
v___y_925_ = v___y_949_;
goto v___jp_916_;
}
else
{
v___y_917_ = v___y_953_;
v___y_918_ = v_matcherName_892_;
v___y_919_ = v_discrs_889_;
v___y_920_ = v_params_893_;
v_matcherLevels_921_ = v_matcherLevels_894_;
v___y_922_ = v___y_946_;
v___y_923_ = v___y_947_;
v___y_924_ = v___y_948_;
v___y_925_ = v___y_949_;
goto v___jp_916_;
}
}
else
{
uint8_t v_tag_959_; 
lean_dec_ref(v_matcherLevels_894_);
lean_dec(v_matcherName_892_);
lean_dec_ref(v___f_888_);
v_tag_959_ = 1;
struct lean_results_1 _res = {v___y_953_, v_tag_959_};
return _res;
}
}
else
{
uint8_t v_tag_960_; 
lean_dec_ref(v_matcherLevels_894_);
lean_dec(v_matcherName_892_);
lean_dec_ref(v___f_888_);
v_tag_960_ = 1;
struct lean_results_1 _res = {v___y_951_, v_tag_960_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_refineThrough___lam__1___boxed(lean_object* v___f_974_, lean_object* v_discrs_975_, lean_object* v_e_976_, lean_object* v_toMatcherInfo_977_, lean_object* v_matcherName_978_, lean_object* v_params_979_, lean_object* v_matcherLevels_980_, lean_object* v_motiveArgs_981_, lean_object* v___motiveBody_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_){
_start:
{
lean_object* v_res_988_; 
{
struct lean_results_1 _res = l_Lean_Meta_MatcherApp_refineThrough___lam__1(v___f_974_, v_discrs_975_, v_e_976_, v_toMatcherInfo_977_, v_matcherName_978_, v_params_979_, v_matcherLevels_980_, v_motiveArgs_981_, v___motiveBody_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_);
v_res_988_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_988_, 0, _res.v0);
}
lean_dec(v___y_986_);
lean_dec_ref(v___y_985_);
lean_dec(v___y_984_);
lean_dec_ref(v___y_983_);
lean_dec_ref(v___motiveBody_982_);
lean_dec_ref(v_motiveArgs_981_);
lean_dec_ref(v_params_979_);
lean_dec_ref(v_toMatcherInfo_977_);
lean_dec_ref(v_discrs_975_);
return v_res_988_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_refineThrough(lean_object* v_matcherApp_989_, lean_object* v_e_990_, lean_object* v_a_991_, lean_object* v_a_992_, lean_object* v_a_993_, lean_object* v_a_994_){
_start:
{
lean_object* v_toMatcherInfo_996_; lean_object* v_matcherName_997_; lean_object* v_matcherLevels_998_; lean_object* v_params_999_; lean_object* v_motive_1000_; lean_object* v_discrs_1001_; lean_object* v___f_1002_; lean_object* v___f_1003_; uint8_t v___x_1004_; 
v_toMatcherInfo_996_ = lean_ctor_get(v_matcherApp_989_, 0);
lean_inc_ref(v_toMatcherInfo_996_);
v_matcherName_997_ = lean_ctor_get(v_matcherApp_989_, 1);
lean_inc(v_matcherName_997_);
v_matcherLevels_998_ = lean_ctor_get(v_matcherApp_989_, 2);
lean_inc_ref(v_matcherLevels_998_);
v_params_999_ = lean_ctor_get(v_matcherApp_989_, 3);
lean_inc_ref(v_params_999_);
v_motive_1000_ = lean_ctor_get(v_matcherApp_989_, 4);
lean_inc_ref(v_motive_1000_);
v_discrs_1001_ = lean_ctor_get(v_matcherApp_989_, 5);
lean_inc_ref(v_discrs_1001_);
v___f_1002_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_refineThrough___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1002_, 0, v_matcherApp_989_);
v___f_1003_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_refineThrough___lam__1___boxed), 14, 7);
lean_closure_set(v___f_1003_, 0, v___f_1002_);
lean_closure_set(v___f_1003_, 1, v_discrs_1001_);
lean_closure_set(v___f_1003_, 2, v_e_990_);
lean_closure_set(v___f_1003_, 3, v_toMatcherInfo_996_);
lean_closure_set(v___f_1003_, 4, v_matcherName_997_);
lean_closure_set(v___f_1003_, 5, v_params_999_);
lean_closure_set(v___f_1003_, 6, v_matcherLevels_998_);
v___x_1004_ = 0;
return l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1___redArg(v_motive_1000_, v___f_1003_, v___x_1004_, v_a_991_, v_a_992_, v_a_993_, v_a_994_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_refineThrough___boxed(lean_object* v_matcherApp_1007_, lean_object* v_e_1008_, lean_object* v_a_1009_, lean_object* v_a_1010_, lean_object* v_a_1011_, lean_object* v_a_1012_, lean_object* v_a_1013_){
_start:
{
lean_object* v_res_1014_; 
{
struct lean_results_1 _res = l_Lean_Meta_MatcherApp_refineThrough(v_matcherApp_1007_, v_e_1008_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_);
v_res_1014_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1014_, 0, _res.v0);
}
lean_dec(v_a_1012_);
lean_dec_ref(v_a_1011_);
lean_dec(v_a_1010_);
lean_dec_ref(v_a_1009_);
return v_res_1014_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_MatcherApp_refineThrough_spec__0(lean_object* v_motiveArgs_1015_, lean_object* v___x_1016_, lean_object* v_n_1017_, lean_object* v_i_1018_, lean_object* v_a_1019_, lean_object* v_a_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_){
_start:
{
return l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_MatcherApp_refineThrough_spec__0___redArg(v_motiveArgs_1015_, v___x_1016_, v_i_1018_, v_a_1020_, v___y_1021_, v___y_1022_, v___y_1023_, v___y_1024_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_MatcherApp_refineThrough_spec__0___boxed(lean_object* v_motiveArgs_1028_, lean_object* v___x_1029_, lean_object* v_n_1030_, lean_object* v_i_1031_, lean_object* v_a_1032_, lean_object* v_a_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_){
_start:
{
lean_object* v_res_1039_; 
{
struct lean_results_1 _res = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Meta_MatcherApp_refineThrough_spec__0(v_motiveArgs_1028_, v___x_1029_, v_n_1030_, v_i_1031_, v_a_1032_, v_a_1033_, v___y_1034_, v___y_1035_, v___y_1036_, v___y_1037_);
v_res_1039_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1039_, 0, _res.v0);
}
lean_dec(v___y_1037_);
lean_dec_ref(v___y_1036_);
lean_dec(v___y_1035_);
lean_dec_ref(v___y_1034_);
lean_dec(v_n_1030_);
lean_dec_ref(v___x_1029_);
lean_dec_ref(v_motiveArgs_1028_);
return v_res_1039_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_refineThrough_x3f(lean_object* v_matcherApp_1040_, lean_object* v_e_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_, lean_object* v_a_1044_, lean_object* v_a_1045_){
_start:
{
lean_object* v___y_1047_; uint8_t v___y_1048_; 
{
struct lean_results_1 _res = l_Lean_Meta_MatcherApp_refineThrough(v_matcherApp_1040_, v_e_1041_, v_a_1042_, v_a_1043_, v_a_1044_, v_a_1045_);
v___y_1047_ = _res.v0;
v___y_1048_ = _res.v1;
}
if (v___y_1048_ == 0)
{
lean_object* v___x_1049_; uint8_t v_tag_1050_; 
v___x_1049_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1049_, 0, v___y_1047_);
v_tag_1050_ = 0;
struct lean_results_1 _res = {v___x_1049_, v_tag_1050_};
return _res;
}
else
{
uint8_t v___x_1051_; 
v___x_1051_ = l_Lean_Exception_isInterrupt(v___y_1047_);
if (v___x_1051_ == 0)
{
uint8_t v___x_1052_; 
lean_inc(v___y_1047_);
v___x_1052_ = l_Lean_Exception_isRuntime(v___y_1047_);
if (v___x_1052_ == 0)
{
lean_object* v___x_1053_; uint8_t v_tag_1054_; 
lean_dec(v___y_1047_);
v___x_1053_ = lean_box(0);
v_tag_1054_ = 0;
struct lean_results_1 _res = {v___x_1053_, v_tag_1054_};
return _res;
}
else
{
uint8_t v_tag_1055_; 
v_tag_1055_ = 1;
struct lean_results_1 _res = {v___y_1047_, v_tag_1055_};
return _res;
}
}
else
{
uint8_t v_tag_1056_; 
v_tag_1056_ = 1;
struct lean_results_1 _res = {v___y_1047_, v_tag_1056_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_refineThrough_x3f___boxed(lean_object* v_matcherApp_1057_, lean_object* v_e_1058_, lean_object* v_a_1059_, lean_object* v_a_1060_, lean_object* v_a_1061_, lean_object* v_a_1062_, lean_object* v_a_1063_){
_start:
{
lean_object* v_res_1064_; 
{
struct lean_results_1 _res = l_Lean_Meta_MatcherApp_refineThrough_x3f(v_matcherApp_1057_, v_e_1058_, v_a_1059_, v_a_1060_, v_a_1061_, v_a_1062_);
v_res_1064_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1064_, 0, _res.v0);
}
lean_dec(v_a_1062_);
lean_dec_ref(v_a_1061_);
lean_dec(v_a_1060_);
lean_dec_ref(v_a_1059_);
return v_res_1064_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__0___redArg(lean_object* v_lctx_1065_, lean_object* v_x_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_){
_start:
{
lean_object* v_keyedConfig_1072_; uint8_t v_trackZetaDelta_1073_; lean_object* v_zetaDeltaSet_1074_; lean_object* v_localInstances_1075_; lean_object* v_defEqCtx_x3f_1076_; lean_object* v_synthPendingDepth_1077_; lean_object* v_customCanUnfoldPredicate_x3f_1078_; uint8_t v_univApprox_1079_; uint8_t v_inTypeClassResolution_1080_; uint8_t v_cacheInferType_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; 
v_keyedConfig_1072_ = lean_ctor_get(v___y_1067_, 0);
v_trackZetaDelta_1073_ = lean_ctor_get_uint8(v___y_1067_, sizeof(void*)*7);
v_zetaDeltaSet_1074_ = lean_ctor_get(v___y_1067_, 1);
v_localInstances_1075_ = lean_ctor_get(v___y_1067_, 3);
v_defEqCtx_x3f_1076_ = lean_ctor_get(v___y_1067_, 4);
v_synthPendingDepth_1077_ = lean_ctor_get(v___y_1067_, 5);
v_customCanUnfoldPredicate_x3f_1078_ = lean_ctor_get(v___y_1067_, 6);
v_univApprox_1079_ = lean_ctor_get_uint8(v___y_1067_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1080_ = lean_ctor_get_uint8(v___y_1067_, sizeof(void*)*7 + 2);
v_cacheInferType_1081_ = lean_ctor_get_uint8(v___y_1067_, sizeof(void*)*7 + 3);
lean_inc(v_customCanUnfoldPredicate_x3f_1078_);
lean_inc(v_synthPendingDepth_1077_);
lean_inc(v_defEqCtx_x3f_1076_);
lean_inc_ref(v_localInstances_1075_);
lean_inc(v_zetaDeltaSet_1074_);
lean_inc_ref(v_keyedConfig_1072_);
v___x_1082_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1082_, 0, v_keyedConfig_1072_);
lean_ctor_set(v___x_1082_, 1, v_zetaDeltaSet_1074_);
lean_ctor_set(v___x_1082_, 2, v_lctx_1065_);
lean_ctor_set(v___x_1082_, 3, v_localInstances_1075_);
lean_ctor_set(v___x_1082_, 4, v_defEqCtx_x3f_1076_);
lean_ctor_set(v___x_1082_, 5, v_synthPendingDepth_1077_);
lean_ctor_set(v___x_1082_, 6, v_customCanUnfoldPredicate_x3f_1078_);
lean_ctor_set_uint8(v___x_1082_, sizeof(void*)*7, v_trackZetaDelta_1073_);
lean_ctor_set_uint8(v___x_1082_, sizeof(void*)*7 + 1, v_univApprox_1079_);
lean_ctor_set_uint8(v___x_1082_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1080_);
lean_ctor_set_uint8(v___x_1082_, sizeof(void*)*7 + 3, v_cacheInferType_1081_);
lean_inc(v___y_1070_);
lean_inc_ref(v___y_1069_);
lean_inc(v___y_1068_);
v___x_1083_ = lean_apply_5(v_x_1066_, v___x_1082_, v___y_1068_, v___y_1069_, v___y_1070_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1083_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1083_);
lean_dec_ref(v___x_1083_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__0___redArg___boxed(lean_object* v_lctx_1084_, lean_object* v_x_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_){
_start:
{
lean_object* v_res_1091_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__0___redArg(v_lctx_1084_, v_x_1085_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_);
v_res_1091_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1091_, 0, _res.v0);
}
lean_dec(v___y_1089_);
lean_dec_ref(v___y_1088_);
lean_dec(v___y_1087_);
lean_dec_ref(v___y_1086_);
return v_res_1091_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__0(lean_object* v_00_u03b1_1092_, lean_object* v_lctx_1093_, lean_object* v_x_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_){
_start:
{
return l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__0___redArg(v_lctx_1093_, v_x_1094_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__0___boxed(lean_object* v_00_u03b1_1102_, lean_object* v_lctx_1103_, lean_object* v_x_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_){
_start:
{
lean_object* v_res_1110_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__0(v_00_u03b1_1102_, v_lctx_1103_, v_x_1104_, v___y_1105_, v___y_1106_, v___y_1107_, v___y_1108_);
v_res_1110_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1110_, 0, _res.v0);
}
lean_dec(v___y_1108_);
lean_dec_ref(v___y_1107_);
lean_dec(v___y_1106_);
lean_dec_ref(v___y_1105_);
return v_res_1110_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__1(lean_object* v_as_1111_, size_t v_i_1112_, size_t v_stop_1113_, lean_object* v_b_1114_){
_start:
{
uint8_t v___x_1115_; 
v___x_1115_ = lean_usize_dec_eq(v_i_1112_, v_stop_1113_);
if (v___x_1115_ == 0)
{
lean_object* v___x_1116_; lean_object* v_fst_1117_; lean_object* v_snd_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; size_t v___x_1121_; size_t v___x_1122_; 
v___x_1116_ = lean_array_uget_borrowed(v_as_1111_, v_i_1112_);
v_fst_1117_ = lean_ctor_get(v___x_1116_, 0);
v_snd_1118_ = lean_ctor_get(v___x_1116_, 1);
v___x_1119_ = l_Lean_Expr_fvarId_x21(v_fst_1117_);
lean_inc(v_snd_1118_);
v___x_1120_ = l_Lean_LocalContext_setUserName(v_b_1114_, v___x_1119_, v_snd_1118_);
lean_dec(v___x_1119_);
v___x_1121_ = ((size_t)1ULL);
v___x_1122_ = lean_usize_add(v_i_1112_, v___x_1121_);
v_i_1112_ = v___x_1122_;
v_b_1114_ = v___x_1120_;
goto _start;
}
else
{
return v_b_1114_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__1___boxed(lean_object* v_as_1124_, lean_object* v_i_1125_, lean_object* v_stop_1126_, lean_object* v_b_1127_){
_start:
{
size_t v_i_boxed_1128_; size_t v_stop_boxed_1129_; lean_object* v_res_1130_; 
v_i_boxed_1128_ = lean_unbox_usize(v_i_1125_);
lean_dec(v_i_1125_);
v_stop_boxed_1129_ = lean_unbox_usize(v_stop_1126_);
lean_dec(v_stop_1126_);
v_res_1130_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__1(v_as_1124_, v_i_boxed_1128_, v_stop_boxed_1129_, v_b_1127_);
lean_dec_ref(v_as_1124_);
return v_res_1130_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl___redArg(lean_object* v_fvars_1131_, lean_object* v_names_1132_, lean_object* v_k_1133_, lean_object* v_a_1134_, lean_object* v_a_1135_, lean_object* v_a_1136_, lean_object* v_a_1137_){
_start:
{
lean_object* v_lctx_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; uint8_t v___x_1143_; 
v_lctx_1139_ = lean_ctor_get(v_a_1134_, 2);
v___x_1140_ = l_Array_zip___redArg(v_fvars_1131_, v_names_1132_);
v___x_1141_ = lean_unsigned_to_nat(0u);
v___x_1142_ = lean_array_get_size(v___x_1140_);
v___x_1143_ = lean_nat_dec_lt(v___x_1141_, v___x_1142_);
if (v___x_1143_ == 0)
{
lean_dec_ref(v___x_1140_);
lean_inc_ref(v_lctx_1139_);
return l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__0___redArg(v_lctx_1139_, v_k_1133_, v_a_1134_, v_a_1135_, v_a_1136_, v_a_1137_);
}
else
{
size_t v___x_1146_; size_t v___x_1147_; lean_object* v___x_1148_; 
v___x_1146_ = ((size_t)0ULL);
v___x_1147_ = lean_usize_of_nat(v___x_1142_);
lean_inc_ref(v_lctx_1139_);
v___x_1148_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__1(v___x_1140_, v___x_1146_, v___x_1147_, v_lctx_1139_);
lean_dec_ref(v___x_1140_);
return l_Lean_Meta_withLCtx_x27___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl_spec__0___redArg(v___x_1148_, v_k_1133_, v_a_1134_, v_a_1135_, v_a_1136_, v_a_1137_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl___redArg___boxed(lean_object* v_fvars_1151_, lean_object* v_names_1152_, lean_object* v_k_1153_, lean_object* v_a_1154_, lean_object* v_a_1155_, lean_object* v_a_1156_, lean_object* v_a_1157_, lean_object* v_a_1158_){
_start:
{
lean_object* v_res_1159_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl___redArg(v_fvars_1151_, v_names_1152_, v_k_1153_, v_a_1154_, v_a_1155_, v_a_1156_, v_a_1157_);
v_res_1159_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1159_, 0, _res.v0);
}
lean_dec(v_a_1157_);
lean_dec_ref(v_a_1156_);
lean_dec(v_a_1155_);
lean_dec_ref(v_a_1154_);
lean_dec_ref(v_names_1152_);
lean_dec_ref(v_fvars_1151_);
return v_res_1159_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl(lean_object* v_00_u03b1_1160_, lean_object* v_fvars_1161_, lean_object* v_names_1162_, lean_object* v_k_1163_, lean_object* v_a_1164_, lean_object* v_a_1165_, lean_object* v_a_1166_, lean_object* v_a_1167_){
_start:
{
return l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl___redArg(v_fvars_1161_, v_names_1162_, v_k_1163_, v_a_1164_, v_a_1165_, v_a_1166_, v_a_1167_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl___boxed(lean_object* v_00_u03b1_1171_, lean_object* v_fvars_1172_, lean_object* v_names_1173_, lean_object* v_k_1174_, lean_object* v_a_1175_, lean_object* v_a_1176_, lean_object* v_a_1177_, lean_object* v_a_1178_, lean_object* v_a_1179_){
_start:
{
lean_object* v_res_1180_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl(v_00_u03b1_1171_, v_fvars_1172_, v_names_1173_, v_k_1174_, v_a_1175_, v_a_1176_, v_a_1177_, v_a_1178_);
v_res_1180_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1180_, 0, _res.v0);
}
lean_dec(v_a_1178_);
lean_dec_ref(v_a_1177_);
lean_dec(v_a_1176_);
lean_dec_ref(v_a_1175_);
lean_dec_ref(v_names_1173_);
lean_dec_ref(v_fvars_1172_);
return v_res_1180_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_withUserNames___redArg___lam__0(lean_object* v_k_1181_, lean_object* v_fvars_1182_, lean_object* v_names_1183_, lean_object* v_runInBase_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_){
_start:
{
lean_object* v___x_1190_; 
v___x_1190_ = lean_apply_2(v_runInBase_1184_, lean_box(0), v_k_1181_);
return l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl___redArg(v_fvars_1182_, v_names_1183_, v___x_1190_, v___y_1185_, v___y_1186_, v___y_1187_, v___y_1188_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___redArg___lam__0___boxed(lean_object* v_k_1193_, lean_object* v_fvars_1194_, lean_object* v_names_1195_, lean_object* v_runInBase_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_){
_start:
{
lean_object* v_res_1202_; 
{
struct lean_results_1 _res = l_Lean_Meta_MatcherApp_withUserNames___redArg___lam__0(v_k_1193_, v_fvars_1194_, v_names_1195_, v_runInBase_1196_, v___y_1197_, v___y_1198_, v___y_1199_, v___y_1200_);
v_res_1202_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1202_, 0, _res.v0);
}
lean_dec(v___y_1200_);
lean_dec_ref(v___y_1199_);
lean_dec(v___y_1198_);
lean_dec_ref(v___y_1197_);
lean_dec_ref(v_names_1195_);
lean_dec_ref(v_fvars_1194_);
return v_res_1202_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___redArg(lean_object* v_inst_1203_, lean_object* v_inst_1204_, lean_object* v_fvars_1205_, lean_object* v_names_1206_, lean_object* v_k_1207_){
_start:
{
lean_object* v_toBind_1208_; lean_object* v_liftWith_1209_; lean_object* v_restoreM_1210_; lean_object* v___f_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; 
v_toBind_1208_ = lean_ctor_get(v_inst_1204_, 1);
lean_inc(v_toBind_1208_);
lean_dec_ref(v_inst_1204_);
v_liftWith_1209_ = lean_ctor_get(v_inst_1203_, 0);
lean_inc(v_liftWith_1209_);
v_restoreM_1210_ = lean_ctor_get(v_inst_1203_, 1);
lean_inc(v_restoreM_1210_);
lean_dec_ref(v_inst_1203_);
v___f_1211_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_withUserNames___redArg___lam__0___boxed), 9, 3);
lean_closure_set(v___f_1211_, 0, v_k_1207_);
lean_closure_set(v___f_1211_, 1, v_fvars_1205_);
lean_closure_set(v___f_1211_, 2, v_names_1206_);
v___x_1212_ = lean_apply_2(v_liftWith_1209_, lean_box(0), v___f_1211_);
v___x_1213_ = lean_apply_1(v_restoreM_1210_, lean_box(0));
v___x_1214_ = lean_apply_4(v_toBind_1208_, lean_box(0), lean_box(0), v___x_1212_, v___x_1213_);
return v___x_1214_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames(lean_object* v_n_1215_, lean_object* v_inst_1216_, lean_object* v_inst_1217_, lean_object* v_00_u03b1_1218_, lean_object* v_fvars_1219_, lean_object* v_names_1220_, lean_object* v_k_1221_){
_start:
{
lean_object* v___x_1222_; 
v___x_1222_ = l_Lean_Meta_MatcherApp_withUserNames___redArg(v_inst_1216_, v_inst_1217_, v_fvars_1219_, v_names_1220_, v_k_1221_);
return v___x_1222_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg___lam__0(lean_object* v_k_1223_, lean_object* v_runInBase_1224_, lean_object* v_ys_1225_, lean_object* v_args_1226_, lean_object* v___mask_1227_, lean_object* v___bodyType_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_){
_start:
{
lean_object* v___x_1234_; lean_object* v___x_1235_; 
v___x_1234_ = lean_apply_2(v_k_1223_, v_ys_1225_, v_args_1226_);
lean_inc(v___y_1232_);
lean_inc_ref(v___y_1231_);
lean_inc(v___y_1230_);
lean_inc_ref(v___y_1229_);
v___x_1235_ = lean_apply_7(v_runInBase_1224_, lean_box(0), v___x_1234_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1235_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1235_);
lean_dec_ref(v___x_1235_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg___lam__0___boxed(lean_object* v_k_1236_, lean_object* v_runInBase_1237_, lean_object* v_ys_1238_, lean_object* v_args_1239_, lean_object* v___mask_1240_, lean_object* v___bodyType_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_){
_start:
{
lean_object* v_res_1247_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg___lam__0(v_k_1236_, v_runInBase_1237_, v_ys_1238_, v_args_1239_, v___mask_1240_, v___bodyType_1241_, v___y_1242_, v___y_1243_, v___y_1244_, v___y_1245_);
v_res_1247_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1247_, 0, _res.v0);
}
lean_dec(v___y_1245_);
lean_dec_ref(v___y_1244_);
lean_dec(v___y_1243_);
lean_dec_ref(v___y_1242_);
lean_dec_ref(v___bodyType_1241_);
lean_dec_ref(v___mask_1240_);
return v_res_1247_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg___lam__1(lean_object* v_k_1248_, lean_object* v_origAltType_1249_, lean_object* v_altInfo_1250_, lean_object* v_runInBase_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_){
_start:
{
lean_object* v___f_1257_; 
v___f_1257_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg___lam__0___boxed), 11, 2);
lean_closure_set(v___f_1257_, 0, v_k_1248_);
lean_closure_set(v___f_1257_, 1, v_runInBase_1251_);
return l_Lean_Meta_Match_forallAltVarsTelescope___redArg(v_origAltType_1249_, v_altInfo_1250_, v___f_1257_, v___y_1252_, v___y_1253_, v___y_1254_, v___y_1255_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg___lam__1___boxed(lean_object* v_k_1260_, lean_object* v_origAltType_1261_, lean_object* v_altInfo_1262_, lean_object* v_runInBase_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_){
_start:
{
lean_object* v_res_1269_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg___lam__1(v_k_1260_, v_origAltType_1261_, v_altInfo_1262_, v_runInBase_1263_, v___y_1264_, v___y_1265_, v___y_1266_, v___y_1267_);
v_res_1269_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1269_, 0, _res.v0);
}
lean_dec(v___y_1267_);
lean_dec_ref(v___y_1266_);
lean_dec(v___y_1265_);
lean_dec_ref(v___y_1264_);
return v_res_1269_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg(lean_object* v_inst_1270_, lean_object* v_inst_1271_, lean_object* v_origAltType_1272_, lean_object* v_altInfo_1273_, lean_object* v_k_1274_){
_start:
{
lean_object* v_toBind_1275_; lean_object* v_liftWith_1276_; lean_object* v_restoreM_1277_; lean_object* v___f_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; 
v_toBind_1275_ = lean_ctor_get(v_inst_1270_, 1);
lean_inc(v_toBind_1275_);
lean_dec_ref(v_inst_1270_);
v_liftWith_1276_ = lean_ctor_get(v_inst_1271_, 0);
lean_inc(v_liftWith_1276_);
v_restoreM_1277_ = lean_ctor_get(v_inst_1271_, 1);
lean_inc(v_restoreM_1277_);
lean_dec_ref(v_inst_1271_);
v___f_1278_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg___lam__1___boxed), 9, 3);
lean_closure_set(v___f_1278_, 0, v_k_1274_);
lean_closure_set(v___f_1278_, 1, v_origAltType_1272_);
lean_closure_set(v___f_1278_, 2, v_altInfo_1273_);
v___x_1279_ = lean_apply_2(v_liftWith_1276_, lean_box(0), v___f_1278_);
v___x_1280_ = lean_apply_1(v_restoreM_1277_, lean_box(0));
v___x_1281_ = lean_apply_4(v_toBind_1275_, lean_box(0), lean_box(0), v___x_1279_, v___x_1280_);
return v___x_1281_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27(lean_object* v_n_1282_, lean_object* v_inst_1283_, lean_object* v_inst_1284_, lean_object* v_00_u03b1_1285_, lean_object* v_origAltType_1286_, lean_object* v_altInfo_1287_, lean_object* v_k_1288_){
_start:
{
lean_object* v___x_1289_; 
v___x_1289_ = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg(v_inst_1283_, v_inst_1284_, v_origAltType_1286_, v_altInfo_1287_, v_k_1288_);
return v___x_1289_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_TransformAltFVars_altParams(lean_object* v_fvars_1290_){
_start:
{
lean_object* v_args_1291_; lean_object* v_discrEqs_1292_; lean_object* v___x_1293_; 
v_args_1291_ = lean_ctor_get(v_fvars_1290_, 0);
lean_inc_ref(v_args_1291_);
v_discrEqs_1292_ = lean_ctor_get(v_fvars_1290_, 3);
lean_inc_ref(v_discrEqs_1292_);
lean_dec_ref(v_fvars_1290_);
v___x_1293_ = l_Array_append___redArg(v_args_1291_, v_discrEqs_1292_);
lean_dec_ref(v_discrEqs_1292_);
return v___x_1293_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_TransformAltFVars_all(lean_object* v_fvars_1294_){
_start:
{
lean_object* v_fields_1295_; lean_object* v_overlaps_1296_; lean_object* v_discrEqs_1297_; lean_object* v_extraEqs_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; 
v_fields_1295_ = lean_ctor_get(v_fvars_1294_, 1);
lean_inc_ref(v_fields_1295_);
v_overlaps_1296_ = lean_ctor_get(v_fvars_1294_, 2);
lean_inc_ref(v_overlaps_1296_);
v_discrEqs_1297_ = lean_ctor_get(v_fvars_1294_, 3);
lean_inc_ref(v_discrEqs_1297_);
v_extraEqs_1298_ = lean_ctor_get(v_fvars_1294_, 4);
lean_inc_ref(v_extraEqs_1298_);
lean_dec_ref(v_fvars_1294_);
v___x_1299_ = l_Array_append___redArg(v_fields_1295_, v_overlaps_1296_);
lean_dec_ref(v_overlaps_1296_);
v___x_1300_ = l_Array_append___redArg(v___x_1299_, v_discrEqs_1297_);
lean_dec_ref(v_discrEqs_1297_);
v___x_1301_ = l_Array_append___redArg(v___x_1300_, v_extraEqs_1298_);
lean_dec_ref(v_extraEqs_1298_);
return v___x_1301_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__0(lean_object* v_inst_1302_, lean_object* v_inst_1303_, lean_object* v_x_1304_){
_start:
{
lean_object* v___x_1305_; lean_object* v___x_1306_; 
v___x_1305_ = lean_obj_once(&l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__3, &l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__3_once, _init_l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__3);
v___x_1306_ = l_Lean_throwError___redArg(v_inst_1302_, v_inst_1303_, v___x_1305_);
return v___x_1306_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__0___boxed(lean_object* v_inst_1307_, lean_object* v_inst_1308_, lean_object* v_x_1309_){
_start:
{
lean_object* v_res_1310_; 
v_res_1310_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__0(v_inst_1307_, v_inst_1308_, v_x_1309_);
lean_dec_ref(v_x_1309_);
return v_res_1310_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__1(lean_object* v_inst_1311_, lean_object* v_x_1312_){
_start:
{
lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; 
v___x_1313_ = l_Lean_Expr_fvarId_x21(v_x_1312_);
v___x_1314_ = lean_alloc_closure((void*)(l_Lean_FVarId_getUserName___boxed), 6, 1);
lean_closure_set(v___x_1314_, 0, v___x_1313_);
v___x_1315_ = lean_apply_2(v_inst_1311_, lean_box(0), v___x_1314_);
return v___x_1315_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__1___boxed(lean_object* v_inst_1316_, lean_object* v_x_1317_){
_start:
{
lean_object* v_res_1318_; 
v_res_1318_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__1(v_inst_1316_, v_x_1317_);
lean_dec_ref(v_x_1317_);
return v_res_1318_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__2(lean_object* v_inst_1319_, lean_object* v___f_1320_, lean_object* v_xs_1321_, lean_object* v_x_1322_){
_start:
{
size_t v_sz_1323_; size_t v___x_1324_; lean_object* v___x_1325_; 
v_sz_1323_ = lean_array_size(v_xs_1321_);
v___x_1324_ = ((size_t)0ULL);
v___x_1325_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_1319_, v___f_1320_, v_sz_1323_, v___x_1324_, v_xs_1321_);
return v___x_1325_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__2___boxed(lean_object* v_inst_1326_, lean_object* v___f_1327_, lean_object* v_xs_1328_, lean_object* v_x_1329_){
_start:
{
lean_object* v_res_1330_; 
v_res_1330_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__2(v_inst_1326_, v___f_1327_, v_xs_1328_, v_x_1329_);
lean_dec_ref(v_x_1329_);
return v_res_1330_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__3(lean_object* v_fst_1331_, lean_object* v_fst_1332_, lean_object* v___x_1333_, lean_object* v___x_1334_, lean_object* v_toPure_1335_, lean_object* v_____do__lift_1336_){
_start:
{
lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; 
v___x_1337_ = lean_array_push(v_fst_1331_, v_____do__lift_1336_);
v___x_1338_ = lean_nat_add(v_fst_1332_, v___x_1333_);
v___x_1339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1339_, 0, v___x_1338_);
lean_ctor_set(v___x_1339_, 1, v___x_1334_);
v___x_1340_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1340_, 0, v___x_1337_);
lean_ctor_set(v___x_1340_, 1, v___x_1339_);
v___x_1341_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1341_, 0, v___x_1340_);
v___x_1342_ = lean_apply_2(v_toPure_1335_, lean_box(0), v___x_1341_);
return v___x_1342_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__3___boxed(lean_object* v_fst_1343_, lean_object* v_fst_1344_, lean_object* v___x_1345_, lean_object* v___x_1346_, lean_object* v_toPure_1347_, lean_object* v_____do__lift_1348_){
_start:
{
lean_object* v_res_1349_; 
v_res_1349_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__3(v_fst_1343_, v_fst_1344_, v___x_1345_, v___x_1346_, v_toPure_1347_, v_____do__lift_1348_);
lean_dec(v___x_1345_);
lean_dec(v_fst_1344_);
return v_res_1349_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_transform___redArg___lam__4(uint8_t v_val_1350_, lean_object* v_a_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_){
_start:
{
if (v_val_1350_ == 0)
{
return l_Lean_Meta_mkEqRefl(v_a_1351_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_);
}
else
{
return l_Lean_Meta_mkHEqRefl(v_a_1351_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__4___boxed(lean_object* v_val_1361_, lean_object* v_a_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_){
_start:
{
uint8_t v_val_12415__boxed_1368_; lean_object* v_res_1369_; 
v_val_12415__boxed_1368_ = lean_unbox(v_val_1361_);
{
struct lean_results_1 _res = l_Lean_Meta_MatcherApp_transform___redArg___lam__4(v_val_12415__boxed_1368_, v_a_1362_, v___y_1363_, v___y_1364_, v___y_1365_, v___y_1366_);
v_res_1369_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1369_, 0, _res.v0);
}
lean_dec(v___y_1366_);
lean_dec_ref(v___y_1365_);
lean_dec(v___y_1364_);
lean_dec_ref(v___y_1363_);
return v_res_1369_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__5(lean_object* v_toPure_1370_, lean_object* v_inst_1371_, lean_object* v_toBind_1372_, lean_object* v_a_1373_, lean_object* v_x_1374_, lean_object* v___y_1375_){
_start:
{
lean_object* v_snd_1376_; lean_object* v_snd_1377_; lean_object* v_fst_1378_; lean_object* v___x_1380_; uint8_t v_isShared_1381_; uint8_t v_isSharedCheck_1426_; 
v_snd_1376_ = lean_ctor_get(v___y_1375_, 1);
lean_inc(v_snd_1376_);
v_snd_1377_ = lean_ctor_get(v_snd_1376_, 1);
lean_inc(v_snd_1377_);
v_fst_1378_ = lean_ctor_get(v___y_1375_, 0);
v_isSharedCheck_1426_ = !lean_is_exclusive(v___y_1375_);
if (v_isSharedCheck_1426_ == 0)
{
lean_object* v_unused_1427_; 
v_unused_1427_ = lean_ctor_get(v___y_1375_, 1);
lean_dec(v_unused_1427_);
v___x_1380_ = v___y_1375_;
v_isShared_1381_ = v_isSharedCheck_1426_;
goto v_resetjp_1379_;
}
else
{
lean_inc(v_fst_1378_);
lean_dec(v___y_1375_);
v___x_1380_ = lean_box(0);
v_isShared_1381_ = v_isSharedCheck_1426_;
goto v_resetjp_1379_;
}
v_resetjp_1379_:
{
lean_object* v_fst_1382_; lean_object* v___x_1384_; uint8_t v_isShared_1385_; uint8_t v_isSharedCheck_1424_; 
v_fst_1382_ = lean_ctor_get(v_snd_1376_, 0);
v_isSharedCheck_1424_ = !lean_is_exclusive(v_snd_1376_);
if (v_isSharedCheck_1424_ == 0)
{
lean_object* v_unused_1425_; 
v_unused_1425_ = lean_ctor_get(v_snd_1376_, 1);
lean_dec(v_unused_1425_);
v___x_1384_ = v_snd_1376_;
v_isShared_1385_ = v_isSharedCheck_1424_;
goto v_resetjp_1383_;
}
else
{
lean_inc(v_fst_1382_);
lean_dec(v_snd_1376_);
v___x_1384_ = lean_box(0);
v_isShared_1385_ = v_isSharedCheck_1424_;
goto v_resetjp_1383_;
}
v_resetjp_1383_:
{
lean_object* v_array_1386_; lean_object* v_start_1387_; lean_object* v_stop_1388_; uint8_t v___x_1389_; 
v_array_1386_ = lean_ctor_get(v_snd_1377_, 0);
v_start_1387_ = lean_ctor_get(v_snd_1377_, 1);
v_stop_1388_ = lean_ctor_get(v_snd_1377_, 2);
v___x_1389_ = lean_nat_dec_lt(v_start_1387_, v_stop_1388_);
if (v___x_1389_ == 0)
{
lean_object* v___x_1391_; 
lean_dec_ref(v_a_1373_);
lean_dec(v_toBind_1372_);
lean_dec(v_inst_1371_);
if (v_isShared_1385_ == 0)
{
v___x_1391_ = v___x_1384_;
goto v_reusejp_1390_;
}
else
{
lean_object* v_reuseFailAlloc_1397_; 
v_reuseFailAlloc_1397_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1397_, 0, v_fst_1382_);
lean_ctor_set(v_reuseFailAlloc_1397_, 1, v_snd_1377_);
v___x_1391_ = v_reuseFailAlloc_1397_;
goto v_reusejp_1390_;
}
v_reusejp_1390_:
{
lean_object* v___x_1393_; 
if (v_isShared_1381_ == 0)
{
lean_ctor_set(v___x_1380_, 1, v___x_1391_);
v___x_1393_ = v___x_1380_;
goto v_reusejp_1392_;
}
else
{
lean_object* v_reuseFailAlloc_1396_; 
v_reuseFailAlloc_1396_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1396_, 0, v_fst_1378_);
lean_ctor_set(v_reuseFailAlloc_1396_, 1, v___x_1391_);
v___x_1393_ = v_reuseFailAlloc_1396_;
goto v_reusejp_1392_;
}
v_reusejp_1392_:
{
lean_object* v___x_1394_; lean_object* v___x_1395_; 
v___x_1394_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1394_, 0, v___x_1393_);
v___x_1395_ = lean_apply_2(v_toPure_1370_, lean_box(0), v___x_1394_);
return v___x_1395_;
}
}
}
else
{
lean_object* v___x_1399_; uint8_t v_isShared_1400_; uint8_t v_isSharedCheck_1420_; 
lean_inc(v_stop_1388_);
lean_inc(v_start_1387_);
lean_inc_ref(v_array_1386_);
v_isSharedCheck_1420_ = !lean_is_exclusive(v_snd_1377_);
if (v_isSharedCheck_1420_ == 0)
{
lean_object* v_unused_1421_; lean_object* v_unused_1422_; lean_object* v_unused_1423_; 
v_unused_1421_ = lean_ctor_get(v_snd_1377_, 2);
lean_dec(v_unused_1421_);
v_unused_1422_ = lean_ctor_get(v_snd_1377_, 1);
lean_dec(v_unused_1422_);
v_unused_1423_ = lean_ctor_get(v_snd_1377_, 0);
lean_dec(v_unused_1423_);
v___x_1399_ = v_snd_1377_;
v_isShared_1400_ = v_isSharedCheck_1420_;
goto v_resetjp_1398_;
}
else
{
lean_dec(v_snd_1377_);
v___x_1399_ = lean_box(0);
v_isShared_1400_ = v_isSharedCheck_1420_;
goto v_resetjp_1398_;
}
v_resetjp_1398_:
{
lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1405_; 
v___x_1401_ = lean_array_fget(v_array_1386_, v_start_1387_);
v___x_1402_ = lean_unsigned_to_nat(1u);
v___x_1403_ = lean_nat_add(v_start_1387_, v___x_1402_);
lean_dec(v_start_1387_);
if (v_isShared_1400_ == 0)
{
lean_ctor_set(v___x_1399_, 1, v___x_1403_);
v___x_1405_ = v___x_1399_;
goto v_reusejp_1404_;
}
else
{
lean_object* v_reuseFailAlloc_1419_; 
v_reuseFailAlloc_1419_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1419_, 0, v_array_1386_);
lean_ctor_set(v_reuseFailAlloc_1419_, 1, v___x_1403_);
lean_ctor_set(v_reuseFailAlloc_1419_, 2, v_stop_1388_);
v___x_1405_ = v_reuseFailAlloc_1419_;
goto v_reusejp_1404_;
}
v_reusejp_1404_:
{
if (!lean_is_scalar(v___x_1401_))
{
lean_object* v_val_1414_; lean_object* v___f_1415_; lean_object* v___f_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; 
lean_del_object(v___x_1384_);
lean_del_object(v___x_1380_);
v_val_1414_ = lean_ctor_get(v___x_1401_, 0);
lean_inc(v_val_1414_);
lean_dec_ref_known(v___x_1401_, 1);
v___f_1415_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__3___boxed), 6, 5);
lean_closure_set(v___f_1415_, 0, v_fst_1378_);
lean_closure_set(v___f_1415_, 1, v_fst_1382_);
lean_closure_set(v___f_1415_, 2, v___x_1402_);
lean_closure_set(v___f_1415_, 3, v___x_1405_);
lean_closure_set(v___f_1415_, 4, v_toPure_1370_);
v___f_1416_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__4___boxed), 7, 2);
lean_closure_set(v___f_1416_, 0, v_val_1414_);
lean_closure_set(v___f_1416_, 1, v_a_1373_);
v___x_1417_ = lean_apply_2(v_inst_1371_, lean_box(0), v___f_1416_);
v___x_1418_ = lean_apply_4(v_toBind_1372_, lean_box(0), lean_box(0), v___x_1417_, v___f_1415_);
return v___x_1418_;
}
else
{
lean_object* v___x_1407_; 
lean_dec_ref(v_a_1373_);
lean_dec(v_toBind_1372_);
lean_dec(v_inst_1371_);
if (v_isShared_1385_ == 0)
{
lean_ctor_set(v___x_1384_, 1, v___x_1405_);
v___x_1407_ = v___x_1384_;
goto v_reusejp_1406_;
}
else
{
lean_object* v_reuseFailAlloc_1413_; 
v_reuseFailAlloc_1413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1413_, 0, v_fst_1382_);
lean_ctor_set(v_reuseFailAlloc_1413_, 1, v___x_1405_);
v___x_1407_ = v_reuseFailAlloc_1413_;
goto v_reusejp_1406_;
}
v_reusejp_1406_:
{
lean_object* v___x_1409_; 
if (v_isShared_1381_ == 0)
{
lean_ctor_set(v___x_1380_, 1, v___x_1407_);
v___x_1409_ = v___x_1380_;
goto v_reusejp_1408_;
}
else
{
lean_object* v_reuseFailAlloc_1412_; 
v_reuseFailAlloc_1412_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1412_, 0, v_fst_1378_);
lean_ctor_set(v_reuseFailAlloc_1412_, 1, v___x_1407_);
v___x_1409_ = v_reuseFailAlloc_1412_;
goto v_reusejp_1408_;
}
v_reusejp_1408_:
{
lean_object* v___x_1410_; lean_object* v___x_1411_; 
v___x_1410_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1410_, 0, v___x_1409_);
v___x_1411_ = lean_apply_2(v_toPure_1370_, lean_box(0), v___x_1410_);
return v___x_1411_;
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
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__6(lean_object* v_toPure_1428_, lean_object* v_____do__lift_1429_){
_start:
{
lean_object* v___x_1430_; 
v___x_1430_ = lean_apply_2(v_toPure_1428_, lean_box(0), v_____do__lift_1429_);
return v___x_1430_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__7(lean_object* v_toPure_1431_, lean_object* v_____do__lift_1432_){
_start:
{
lean_object* v___x_1433_; 
v___x_1433_ = lean_apply_2(v_toPure_1431_, lean_box(0), v_____do__lift_1432_);
return v___x_1433_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_transform___redArg___lam__8(lean_object* v_heq_1434_, lean_object* v_fst_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_, lean_object* v___y_1438_, lean_object* v___y_1439_){
_start:
{
return l_Lean_mkArrow(v_heq_1434_, v_fst_1435_, v___y_1438_, v___y_1439_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__8___boxed(lean_object* v_heq_1443_, lean_object* v_fst_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_){
_start:
{
lean_object* v_res_1450_; 
{
struct lean_results_1 _res = l_Lean_Meta_MatcherApp_transform___redArg___lam__8(v_heq_1443_, v_fst_1444_, v___y_1445_, v___y_1446_, v___y_1447_, v___y_1448_);
v_res_1450_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1450_, 0, _res.v0);
}
lean_dec(v___y_1448_);
lean_dec_ref(v___y_1447_);
lean_dec(v___y_1446_);
lean_dec_ref(v___y_1445_);
return v_res_1450_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__9(lean_object* v_heq_1453_, lean_object* v_fst_1454_, lean_object* v_fst_1455_, lean_object* v___x_1456_, lean_object* v___x_1457_, lean_object* v_toPure_1458_, lean_object* v_____x_1459_){
_start:
{
uint8_t v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; 
v___x_1460_ = l_Lean_Expr_isHEq(v_heq_1453_);
v___x_1461_ = lean_box(v___x_1460_);
v___x_1462_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1462_, 0, v___x_1461_);
v___x_1463_ = lean_array_push(v_fst_1454_, v___x_1462_);
v___x_1464_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__9___closed__0));
v___x_1465_ = lean_array_push(v_fst_1455_, v___x_1464_);
v___x_1466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1466_, 0, v___x_1456_);
lean_ctor_set(v___x_1466_, 1, v___x_1457_);
v___x_1467_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1467_, 0, v___x_1465_);
lean_ctor_set(v___x_1467_, 1, v___x_1466_);
v___x_1468_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1468_, 0, v___x_1463_);
lean_ctor_set(v___x_1468_, 1, v___x_1467_);
v___x_1469_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1469_, 0, v_____x_1459_);
lean_ctor_set(v___x_1469_, 1, v___x_1468_);
v___x_1470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1470_, 0, v___x_1469_);
v___x_1471_ = lean_apply_2(v_toPure_1458_, lean_box(0), v___x_1470_);
return v___x_1471_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__9___boxed(lean_object* v_heq_1472_, lean_object* v_fst_1473_, lean_object* v_fst_1474_, lean_object* v___x_1475_, lean_object* v___x_1476_, lean_object* v_toPure_1477_, lean_object* v_____x_1478_){
_start:
{
lean_object* v_res_1479_; 
v_res_1479_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__9(v_heq_1472_, v_fst_1473_, v_fst_1474_, v___x_1475_, v___x_1476_, v_toPure_1477_, v_____x_1478_);
lean_dec_ref(v_heq_1472_);
return v_res_1479_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__10(lean_object* v_fst_1480_, lean_object* v_fst_1481_, lean_object* v_fst_1482_, lean_object* v___x_1483_, lean_object* v___x_1484_, lean_object* v_toPure_1485_, lean_object* v_inst_1486_, lean_object* v_toBind_1487_, lean_object* v_heq_1488_){
_start:
{
lean_object* v___f_1489_; lean_object* v___f_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; 
lean_inc_ref(v_heq_1488_);
v___f_1489_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__8___boxed), 7, 2);
lean_closure_set(v___f_1489_, 0, v_heq_1488_);
lean_closure_set(v___f_1489_, 1, v_fst_1480_);
v___f_1490_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__9___boxed), 7, 6);
lean_closure_set(v___f_1490_, 0, v_heq_1488_);
lean_closure_set(v___f_1490_, 1, v_fst_1481_);
lean_closure_set(v___f_1490_, 2, v_fst_1482_);
lean_closure_set(v___f_1490_, 3, v___x_1483_);
lean_closure_set(v___f_1490_, 4, v___x_1484_);
lean_closure_set(v___f_1490_, 5, v_toPure_1485_);
v___x_1491_ = lean_apply_2(v_inst_1486_, lean_box(0), v___f_1489_);
v___x_1492_ = lean_apply_4(v_toBind_1487_, lean_box(0), lean_box(0), v___x_1491_, v___f_1490_);
return v___x_1492_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__11(lean_object* v___x_1493_, lean_object* v_a_1494_, lean_object* v_inst_1495_, lean_object* v_toBind_1496_, lean_object* v___f_1497_, lean_object* v_fst_1498_, lean_object* v_fst_1499_, lean_object* v___x_1500_, lean_object* v___x_1501_, lean_object* v___x_1502_, lean_object* v_fst_1503_, lean_object* v_toPure_1504_, uint8_t v_isCasesOn_1505_, uint8_t v_____do__lift_1506_){
_start:
{
if (v_isCasesOn_1505_ == 0)
{
goto v___jp_1511_;
}
else
{
uint8_t v___x_1521_; 
v___x_1521_ = l_Lean_Expr_isFVar(v___x_1493_);
if (v___x_1521_ == 0)
{
goto v___jp_1511_;
}
else
{
lean_dec(v_toPure_1504_);
lean_dec(v_fst_1503_);
lean_dec_ref(v___x_1502_);
lean_dec_ref(v___x_1501_);
lean_dec(v___x_1500_);
lean_dec(v_fst_1499_);
lean_dec(v_fst_1498_);
goto v___jp_1507_;
}
}
v___jp_1507_:
{
lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; 
v___x_1508_ = lean_alloc_closure((void*)(l_Lean_Meta_mkEqHEq___boxed), 7, 2);
lean_closure_set(v___x_1508_, 0, v___x_1493_);
lean_closure_set(v___x_1508_, 1, v_a_1494_);
v___x_1509_ = lean_apply_2(v_inst_1495_, lean_box(0), v___x_1508_);
v___x_1510_ = lean_apply_4(v_toBind_1496_, lean_box(0), lean_box(0), v___x_1509_, v___f_1497_);
return v___x_1510_;
}
v___jp_1511_:
{
if (v_____do__lift_1506_ == 0)
{
lean_dec(v_toPure_1504_);
lean_dec(v_fst_1503_);
lean_dec_ref(v___x_1502_);
lean_dec_ref(v___x_1501_);
lean_dec(v___x_1500_);
lean_dec(v_fst_1499_);
lean_dec(v_fst_1498_);
goto v___jp_1507_;
}
else
{
lean_object* v___x_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; 
lean_dec(v___f_1497_);
lean_dec(v_toBind_1496_);
lean_dec(v_inst_1495_);
lean_dec_ref(v_a_1494_);
lean_dec_ref(v___x_1493_);
v___x_1512_ = lean_box(0);
v___x_1513_ = lean_array_push(v_fst_1498_, v___x_1512_);
v___x_1514_ = lean_array_push(v_fst_1499_, v___x_1500_);
v___x_1515_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1515_, 0, v___x_1501_);
lean_ctor_set(v___x_1515_, 1, v___x_1502_);
v___x_1516_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1516_, 0, v___x_1514_);
lean_ctor_set(v___x_1516_, 1, v___x_1515_);
v___x_1517_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1517_, 0, v___x_1513_);
lean_ctor_set(v___x_1517_, 1, v___x_1516_);
v___x_1518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1518_, 0, v_fst_1503_);
lean_ctor_set(v___x_1518_, 1, v___x_1517_);
v___x_1519_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1519_, 0, v___x_1518_);
v___x_1520_ = lean_apply_2(v_toPure_1504_, lean_box(0), v___x_1519_);
return v___x_1520_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__11___boxed(lean_object* v___x_1522_, lean_object* v_a_1523_, lean_object* v_inst_1524_, lean_object* v_toBind_1525_, lean_object* v___f_1526_, lean_object* v_fst_1527_, lean_object* v_fst_1528_, lean_object* v___x_1529_, lean_object* v___x_1530_, lean_object* v___x_1531_, lean_object* v_fst_1532_, lean_object* v_toPure_1533_, lean_object* v_isCasesOn_1534_, lean_object* v_____do__lift_1535_){
_start:
{
uint8_t v_isCasesOn_boxed_1536_; uint8_t v_____do__lift_12625__boxed_1537_; lean_object* v_res_1538_; 
v_isCasesOn_boxed_1536_ = lean_unbox(v_isCasesOn_1534_);
v_____do__lift_12625__boxed_1537_ = lean_unbox(v_____do__lift_1535_);
v_res_1538_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__11(v___x_1522_, v_a_1523_, v_inst_1524_, v_toBind_1525_, v___f_1526_, v_fst_1527_, v_fst_1528_, v___x_1529_, v___x_1530_, v___x_1531_, v_fst_1532_, v_toPure_1533_, v_isCasesOn_boxed_1536_, v_____do__lift_12625__boxed_1537_);
return v_res_1538_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__12(lean_object* v_toPure_1539_, uint8_t v_addEqualities_1540_, lean_object* v_inst_1541_, lean_object* v_toBind_1542_, uint8_t v_isCasesOn_1543_, lean_object* v_a_1544_, lean_object* v_x_1545_, lean_object* v___y_1546_){
_start:
{
lean_object* v_snd_1547_; lean_object* v_snd_1548_; lean_object* v_snd_1549_; lean_object* v_snd_1550_; lean_object* v_fst_1551_; lean_object* v___x_1553_; uint8_t v_isShared_1554_; uint8_t v_isSharedCheck_1658_; 
v_snd_1547_ = lean_ctor_get(v___y_1546_, 1);
lean_inc(v_snd_1547_);
v_snd_1548_ = lean_ctor_get(v_snd_1547_, 1);
lean_inc(v_snd_1548_);
v_snd_1549_ = lean_ctor_get(v_snd_1548_, 1);
lean_inc(v_snd_1549_);
v_snd_1550_ = lean_ctor_get(v_snd_1549_, 1);
lean_inc(v_snd_1550_);
v_fst_1551_ = lean_ctor_get(v___y_1546_, 0);
v_isSharedCheck_1658_ = !lean_is_exclusive(v___y_1546_);
if (v_isSharedCheck_1658_ == 0)
{
lean_object* v_unused_1659_; 
v_unused_1659_ = lean_ctor_get(v___y_1546_, 1);
lean_dec(v_unused_1659_);
v___x_1553_ = v___y_1546_;
v_isShared_1554_ = v_isSharedCheck_1658_;
goto v_resetjp_1552_;
}
else
{
lean_inc(v_fst_1551_);
lean_dec(v___y_1546_);
v___x_1553_ = lean_box(0);
v_isShared_1554_ = v_isSharedCheck_1658_;
goto v_resetjp_1552_;
}
v_resetjp_1552_:
{
lean_object* v_fst_1555_; lean_object* v___x_1557_; uint8_t v_isShared_1558_; uint8_t v_isSharedCheck_1656_; 
v_fst_1555_ = lean_ctor_get(v_snd_1547_, 0);
v_isSharedCheck_1656_ = !lean_is_exclusive(v_snd_1547_);
if (v_isSharedCheck_1656_ == 0)
{
lean_object* v_unused_1657_; 
v_unused_1657_ = lean_ctor_get(v_snd_1547_, 1);
lean_dec(v_unused_1657_);
v___x_1557_ = v_snd_1547_;
v_isShared_1558_ = v_isSharedCheck_1656_;
goto v_resetjp_1556_;
}
else
{
lean_inc(v_fst_1555_);
lean_dec(v_snd_1547_);
v___x_1557_ = lean_box(0);
v_isShared_1558_ = v_isSharedCheck_1656_;
goto v_resetjp_1556_;
}
v_resetjp_1556_:
{
lean_object* v_fst_1559_; lean_object* v___x_1561_; uint8_t v_isShared_1562_; uint8_t v_isSharedCheck_1654_; 
v_fst_1559_ = lean_ctor_get(v_snd_1548_, 0);
v_isSharedCheck_1654_ = !lean_is_exclusive(v_snd_1548_);
if (v_isSharedCheck_1654_ == 0)
{
lean_object* v_unused_1655_; 
v_unused_1655_ = lean_ctor_get(v_snd_1548_, 1);
lean_dec(v_unused_1655_);
v___x_1561_ = v_snd_1548_;
v_isShared_1562_ = v_isSharedCheck_1654_;
goto v_resetjp_1560_;
}
else
{
lean_inc(v_fst_1559_);
lean_dec(v_snd_1548_);
v___x_1561_ = lean_box(0);
v_isShared_1562_ = v_isSharedCheck_1654_;
goto v_resetjp_1560_;
}
v_resetjp_1560_:
{
lean_object* v_fst_1563_; lean_object* v___x_1565_; uint8_t v_isShared_1566_; uint8_t v_isSharedCheck_1652_; 
v_fst_1563_ = lean_ctor_get(v_snd_1549_, 0);
v_isSharedCheck_1652_ = !lean_is_exclusive(v_snd_1549_);
if (v_isSharedCheck_1652_ == 0)
{
lean_object* v_unused_1653_; 
v_unused_1653_ = lean_ctor_get(v_snd_1549_, 1);
lean_dec(v_unused_1653_);
v___x_1565_ = v_snd_1549_;
v_isShared_1566_ = v_isSharedCheck_1652_;
goto v_resetjp_1564_;
}
else
{
lean_inc(v_fst_1563_);
lean_dec(v_snd_1549_);
v___x_1565_ = lean_box(0);
v_isShared_1566_ = v_isSharedCheck_1652_;
goto v_resetjp_1564_;
}
v_resetjp_1564_:
{
lean_object* v_array_1567_; lean_object* v_start_1568_; lean_object* v_stop_1569_; uint8_t v___x_1570_; 
v_array_1567_ = lean_ctor_get(v_snd_1550_, 0);
v_start_1568_ = lean_ctor_get(v_snd_1550_, 1);
v_stop_1569_ = lean_ctor_get(v_snd_1550_, 2);
v___x_1570_ = lean_nat_dec_lt(v_start_1568_, v_stop_1569_);
if (v___x_1570_ == 0)
{
lean_object* v___x_1572_; 
lean_dec_ref(v_a_1544_);
lean_dec(v_toBind_1542_);
lean_dec(v_inst_1541_);
if (v_isShared_1566_ == 0)
{
v___x_1572_ = v___x_1565_;
goto v_reusejp_1571_;
}
else
{
lean_object* v_reuseFailAlloc_1584_; 
v_reuseFailAlloc_1584_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1584_, 0, v_fst_1563_);
lean_ctor_set(v_reuseFailAlloc_1584_, 1, v_snd_1550_);
v___x_1572_ = v_reuseFailAlloc_1584_;
goto v_reusejp_1571_;
}
v_reusejp_1571_:
{
lean_object* v___x_1574_; 
if (v_isShared_1562_ == 0)
{
lean_ctor_set(v___x_1561_, 1, v___x_1572_);
v___x_1574_ = v___x_1561_;
goto v_reusejp_1573_;
}
else
{
lean_object* v_reuseFailAlloc_1583_; 
v_reuseFailAlloc_1583_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1583_, 0, v_fst_1559_);
lean_ctor_set(v_reuseFailAlloc_1583_, 1, v___x_1572_);
v___x_1574_ = v_reuseFailAlloc_1583_;
goto v_reusejp_1573_;
}
v_reusejp_1573_:
{
lean_object* v___x_1576_; 
if (v_isShared_1558_ == 0)
{
lean_ctor_set(v___x_1557_, 1, v___x_1574_);
v___x_1576_ = v___x_1557_;
goto v_reusejp_1575_;
}
else
{
lean_object* v_reuseFailAlloc_1582_; 
v_reuseFailAlloc_1582_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1582_, 0, v_fst_1555_);
lean_ctor_set(v_reuseFailAlloc_1582_, 1, v___x_1574_);
v___x_1576_ = v_reuseFailAlloc_1582_;
goto v_reusejp_1575_;
}
v_reusejp_1575_:
{
lean_object* v___x_1578_; 
if (v_isShared_1554_ == 0)
{
lean_ctor_set(v___x_1553_, 1, v___x_1576_);
v___x_1578_ = v___x_1553_;
goto v_reusejp_1577_;
}
else
{
lean_object* v_reuseFailAlloc_1581_; 
v_reuseFailAlloc_1581_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1581_, 0, v_fst_1551_);
lean_ctor_set(v_reuseFailAlloc_1581_, 1, v___x_1576_);
v___x_1578_ = v_reuseFailAlloc_1581_;
goto v_reusejp_1577_;
}
v_reusejp_1577_:
{
lean_object* v___x_1579_; lean_object* v___x_1580_; 
v___x_1579_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1579_, 0, v___x_1578_);
v___x_1580_ = lean_apply_2(v_toPure_1539_, lean_box(0), v___x_1579_);
return v___x_1580_;
}
}
}
}
}
else
{
lean_object* v___x_1586_; uint8_t v_isShared_1587_; uint8_t v_isSharedCheck_1648_; 
lean_inc(v_stop_1569_);
lean_inc(v_start_1568_);
lean_inc_ref(v_array_1567_);
v_isSharedCheck_1648_ = !lean_is_exclusive(v_snd_1550_);
if (v_isSharedCheck_1648_ == 0)
{
lean_object* v_unused_1649_; lean_object* v_unused_1650_; lean_object* v_unused_1651_; 
v_unused_1649_ = lean_ctor_get(v_snd_1550_, 2);
lean_dec(v_unused_1649_);
v_unused_1650_ = lean_ctor_get(v_snd_1550_, 1);
lean_dec(v_unused_1650_);
v_unused_1651_ = lean_ctor_get(v_snd_1550_, 0);
lean_dec(v_unused_1651_);
v___x_1586_ = v_snd_1550_;
v_isShared_1587_ = v_isSharedCheck_1648_;
goto v_resetjp_1585_;
}
else
{
lean_dec(v_snd_1550_);
v___x_1586_ = lean_box(0);
v_isShared_1587_ = v_isSharedCheck_1648_;
goto v_resetjp_1585_;
}
v_resetjp_1585_:
{
lean_object* v_array_1588_; lean_object* v_start_1589_; lean_object* v_stop_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1595_; 
v_array_1588_ = lean_ctor_get(v_fst_1563_, 0);
v_start_1589_ = lean_ctor_get(v_fst_1563_, 1);
v_stop_1590_ = lean_ctor_get(v_fst_1563_, 2);
v___x_1591_ = lean_array_fget(v_array_1567_, v_start_1568_);
v___x_1592_ = lean_unsigned_to_nat(1u);
v___x_1593_ = lean_nat_add(v_start_1568_, v___x_1592_);
lean_dec(v_start_1568_);
if (v_isShared_1587_ == 0)
{
lean_ctor_set(v___x_1586_, 1, v___x_1593_);
v___x_1595_ = v___x_1586_;
goto v_reusejp_1594_;
}
else
{
lean_object* v_reuseFailAlloc_1647_; 
v_reuseFailAlloc_1647_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1647_, 0, v_array_1567_);
lean_ctor_set(v_reuseFailAlloc_1647_, 1, v___x_1593_);
lean_ctor_set(v_reuseFailAlloc_1647_, 2, v_stop_1569_);
v___x_1595_ = v_reuseFailAlloc_1647_;
goto v_reusejp_1594_;
}
v_reusejp_1594_:
{
uint8_t v___x_1596_; 
v___x_1596_ = lean_nat_dec_lt(v_start_1589_, v_stop_1590_);
if (v___x_1596_ == 0)
{
lean_object* v___x_1598_; 
lean_dec(v___x_1591_);
lean_dec_ref(v_a_1544_);
lean_dec(v_toBind_1542_);
lean_dec(v_inst_1541_);
if (v_isShared_1566_ == 0)
{
lean_ctor_set(v___x_1565_, 1, v___x_1595_);
v___x_1598_ = v___x_1565_;
goto v_reusejp_1597_;
}
else
{
lean_object* v_reuseFailAlloc_1610_; 
v_reuseFailAlloc_1610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1610_, 0, v_fst_1563_);
lean_ctor_set(v_reuseFailAlloc_1610_, 1, v___x_1595_);
v___x_1598_ = v_reuseFailAlloc_1610_;
goto v_reusejp_1597_;
}
v_reusejp_1597_:
{
lean_object* v___x_1600_; 
if (v_isShared_1562_ == 0)
{
lean_ctor_set(v___x_1561_, 1, v___x_1598_);
v___x_1600_ = v___x_1561_;
goto v_reusejp_1599_;
}
else
{
lean_object* v_reuseFailAlloc_1609_; 
v_reuseFailAlloc_1609_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1609_, 0, v_fst_1559_);
lean_ctor_set(v_reuseFailAlloc_1609_, 1, v___x_1598_);
v___x_1600_ = v_reuseFailAlloc_1609_;
goto v_reusejp_1599_;
}
v_reusejp_1599_:
{
lean_object* v___x_1602_; 
if (v_isShared_1558_ == 0)
{
lean_ctor_set(v___x_1557_, 1, v___x_1600_);
v___x_1602_ = v___x_1557_;
goto v_reusejp_1601_;
}
else
{
lean_object* v_reuseFailAlloc_1608_; 
v_reuseFailAlloc_1608_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1608_, 0, v_fst_1555_);
lean_ctor_set(v_reuseFailAlloc_1608_, 1, v___x_1600_);
v___x_1602_ = v_reuseFailAlloc_1608_;
goto v_reusejp_1601_;
}
v_reusejp_1601_:
{
lean_object* v___x_1604_; 
if (v_isShared_1554_ == 0)
{
lean_ctor_set(v___x_1553_, 1, v___x_1602_);
v___x_1604_ = v___x_1553_;
goto v_reusejp_1603_;
}
else
{
lean_object* v_reuseFailAlloc_1607_; 
v_reuseFailAlloc_1607_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1607_, 0, v_fst_1551_);
lean_ctor_set(v_reuseFailAlloc_1607_, 1, v___x_1602_);
v___x_1604_ = v_reuseFailAlloc_1607_;
goto v_reusejp_1603_;
}
v_reusejp_1603_:
{
lean_object* v___x_1605_; lean_object* v___x_1606_; 
v___x_1605_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1605_, 0, v___x_1604_);
v___x_1606_ = lean_apply_2(v_toPure_1539_, lean_box(0), v___x_1605_);
return v___x_1606_;
}
}
}
}
}
else
{
lean_object* v___x_1612_; uint8_t v_isShared_1613_; uint8_t v_isSharedCheck_1643_; 
lean_inc(v_stop_1590_);
lean_inc(v_start_1589_);
lean_inc_ref(v_array_1588_);
v_isSharedCheck_1643_ = !lean_is_exclusive(v_fst_1563_);
if (v_isSharedCheck_1643_ == 0)
{
lean_object* v_unused_1644_; lean_object* v_unused_1645_; lean_object* v_unused_1646_; 
v_unused_1644_ = lean_ctor_get(v_fst_1563_, 2);
lean_dec(v_unused_1644_);
v_unused_1645_ = lean_ctor_get(v_fst_1563_, 1);
lean_dec(v_unused_1645_);
v_unused_1646_ = lean_ctor_get(v_fst_1563_, 0);
lean_dec(v_unused_1646_);
v___x_1612_ = v_fst_1563_;
v_isShared_1613_ = v_isSharedCheck_1643_;
goto v_resetjp_1611_;
}
else
{
lean_dec(v_fst_1563_);
v___x_1612_ = lean_box(0);
v_isShared_1613_ = v_isSharedCheck_1643_;
goto v_resetjp_1611_;
}
v_resetjp_1611_:
{
lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1617_; 
v___x_1614_ = lean_array_fget(v_array_1588_, v_start_1589_);
v___x_1615_ = lean_nat_add(v_start_1589_, v___x_1592_);
lean_dec(v_start_1589_);
if (v_isShared_1613_ == 0)
{
lean_ctor_set(v___x_1612_, 1, v___x_1615_);
v___x_1617_ = v___x_1612_;
goto v_reusejp_1616_;
}
else
{
lean_object* v_reuseFailAlloc_1642_; 
v_reuseFailAlloc_1642_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1642_, 0, v_array_1588_);
lean_ctor_set(v_reuseFailAlloc_1642_, 1, v___x_1615_);
lean_ctor_set(v_reuseFailAlloc_1642_, 2, v_stop_1590_);
v___x_1617_ = v_reuseFailAlloc_1642_;
goto v_reusejp_1616_;
}
v_reusejp_1616_:
{
if (v_addEqualities_1540_ == 0)
{
lean_dec(v___x_1614_);
lean_dec_ref(v_a_1544_);
lean_dec(v_toBind_1542_);
lean_dec(v_inst_1541_);
goto v___jp_1618_;
}
else
{
if (!lean_is_scalar(v___x_1591_))
{
lean_dec(v___x_1614_);
lean_dec_ref(v_a_1544_);
lean_dec(v_toBind_1542_);
lean_dec(v_inst_1541_);
goto v___jp_1618_;
}
else
{
lean_object* v___f_1636_; lean_object* v___x_1637_; lean_object* v___f_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; 
lean_del_object(v___x_1565_);
lean_del_object(v___x_1561_);
lean_del_object(v___x_1557_);
lean_del_object(v___x_1553_);
lean_inc_n(v_toBind_1542_, 2);
lean_inc_n(v_inst_1541_, 2);
lean_inc(v_toPure_1539_);
lean_inc_ref(v___x_1595_);
lean_inc_ref(v___x_1617_);
lean_inc(v_fst_1559_);
lean_inc(v_fst_1555_);
lean_inc(v_fst_1551_);
v___f_1636_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__10), 9, 8);
lean_closure_set(v___f_1636_, 0, v_fst_1551_);
lean_closure_set(v___f_1636_, 1, v_fst_1555_);
lean_closure_set(v___f_1636_, 2, v_fst_1559_);
lean_closure_set(v___f_1636_, 3, v___x_1617_);
lean_closure_set(v___f_1636_, 4, v___x_1595_);
lean_closure_set(v___f_1636_, 5, v_toPure_1539_);
lean_closure_set(v___f_1636_, 6, v_inst_1541_);
lean_closure_set(v___f_1636_, 7, v_toBind_1542_);
v___x_1637_ = lean_box(v_isCasesOn_1543_);
lean_inc_ref(v_a_1544_);
v___f_1638_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__11___boxed), 14, 13);
lean_closure_set(v___f_1638_, 0, v___x_1614_);
lean_closure_set(v___f_1638_, 1, v_a_1544_);
lean_closure_set(v___f_1638_, 2, v_inst_1541_);
lean_closure_set(v___f_1638_, 3, v_toBind_1542_);
lean_closure_set(v___f_1638_, 4, v___f_1636_);
lean_closure_set(v___f_1638_, 5, v_fst_1555_);
lean_closure_set(v___f_1638_, 6, v_fst_1559_);
lean_closure_set(v___f_1638_, 7, v___x_1591_);
lean_closure_set(v___f_1638_, 8, v___x_1617_);
lean_closure_set(v___f_1638_, 9, v___x_1595_);
lean_closure_set(v___f_1638_, 10, v_fst_1551_);
lean_closure_set(v___f_1638_, 11, v_toPure_1539_);
lean_closure_set(v___f_1638_, 12, v___x_1637_);
v___x_1639_ = lean_alloc_closure((void*)(l_Lean_Meta_isProof___boxed), 6, 1);
lean_closure_set(v___x_1639_, 0, v_a_1544_);
v___x_1640_ = lean_apply_2(v_inst_1541_, lean_box(0), v___x_1639_);
v___x_1641_ = lean_apply_4(v_toBind_1542_, lean_box(0), lean_box(0), v___x_1640_, v___f_1638_);
return v___x_1641_;
}
}
v___jp_1618_:
{
lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1623_; 
v___x_1619_ = lean_box(0);
v___x_1620_ = lean_array_push(v_fst_1555_, v___x_1619_);
v___x_1621_ = lean_array_push(v_fst_1559_, v___x_1591_);
if (v_isShared_1566_ == 0)
{
lean_ctor_set(v___x_1565_, 1, v___x_1595_);
lean_ctor_set(v___x_1565_, 0, v___x_1617_);
v___x_1623_ = v___x_1565_;
goto v_reusejp_1622_;
}
else
{
lean_object* v_reuseFailAlloc_1635_; 
v_reuseFailAlloc_1635_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1635_, 0, v___x_1617_);
lean_ctor_set(v_reuseFailAlloc_1635_, 1, v___x_1595_);
v___x_1623_ = v_reuseFailAlloc_1635_;
goto v_reusejp_1622_;
}
v_reusejp_1622_:
{
lean_object* v___x_1625_; 
if (v_isShared_1562_ == 0)
{
lean_ctor_set(v___x_1561_, 1, v___x_1623_);
lean_ctor_set(v___x_1561_, 0, v___x_1621_);
v___x_1625_ = v___x_1561_;
goto v_reusejp_1624_;
}
else
{
lean_object* v_reuseFailAlloc_1634_; 
v_reuseFailAlloc_1634_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1634_, 0, v___x_1621_);
lean_ctor_set(v_reuseFailAlloc_1634_, 1, v___x_1623_);
v___x_1625_ = v_reuseFailAlloc_1634_;
goto v_reusejp_1624_;
}
v_reusejp_1624_:
{
lean_object* v___x_1627_; 
if (v_isShared_1558_ == 0)
{
lean_ctor_set(v___x_1557_, 1, v___x_1625_);
lean_ctor_set(v___x_1557_, 0, v___x_1620_);
v___x_1627_ = v___x_1557_;
goto v_reusejp_1626_;
}
else
{
lean_object* v_reuseFailAlloc_1633_; 
v_reuseFailAlloc_1633_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1633_, 0, v___x_1620_);
lean_ctor_set(v_reuseFailAlloc_1633_, 1, v___x_1625_);
v___x_1627_ = v_reuseFailAlloc_1633_;
goto v_reusejp_1626_;
}
v_reusejp_1626_:
{
lean_object* v___x_1629_; 
if (v_isShared_1554_ == 0)
{
lean_ctor_set(v___x_1553_, 1, v___x_1627_);
v___x_1629_ = v___x_1553_;
goto v_reusejp_1628_;
}
else
{
lean_object* v_reuseFailAlloc_1632_; 
v_reuseFailAlloc_1632_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1632_, 0, v_fst_1551_);
lean_ctor_set(v_reuseFailAlloc_1632_, 1, v___x_1627_);
v___x_1629_ = v_reuseFailAlloc_1632_;
goto v_reusejp_1628_;
}
v_reusejp_1628_:
{
lean_object* v___x_1630_; lean_object* v___x_1631_; 
v___x_1630_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1630_, 0, v___x_1629_);
v___x_1631_ = lean_apply_2(v_toPure_1539_, lean_box(0), v___x_1630_);
return v___x_1631_;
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
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__12___boxed(lean_object* v_toPure_1660_, lean_object* v_addEqualities_1661_, lean_object* v_inst_1662_, lean_object* v_toBind_1663_, lean_object* v_isCasesOn_1664_, lean_object* v_a_1665_, lean_object* v_x_1666_, lean_object* v___y_1667_){
_start:
{
uint8_t v_addEqualities_boxed_1668_; uint8_t v_isCasesOn_boxed_1669_; lean_object* v_res_1670_; 
v_addEqualities_boxed_1668_ = lean_unbox(v_addEqualities_1661_);
v_isCasesOn_boxed_1669_ = lean_unbox(v_isCasesOn_1664_);
v_res_1670_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__12(v_toPure_1660_, v_addEqualities_boxed_1668_, v_inst_1662_, v_toBind_1663_, v_isCasesOn_boxed_1669_, v_a_1665_, v_x_1666_, v___y_1667_);
return v_res_1670_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__13(lean_object* v_fst_1671_, lean_object* v_fst_1672_, lean_object* v_____do__lift_1673_, lean_object* v_toPure_1674_, lean_object* v_____do__lift_1675_){
_start:
{
lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___x_1679_; 
v___x_1676_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1676_, 0, v_fst_1671_);
lean_ctor_set(v___x_1676_, 1, v_fst_1672_);
v___x_1677_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1677_, 0, v_____do__lift_1675_);
lean_ctor_set(v___x_1677_, 1, v___x_1676_);
v___x_1678_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1678_, 0, v_____do__lift_1673_);
lean_ctor_set(v___x_1678_, 1, v___x_1677_);
v___x_1679_ = lean_apply_2(v_toPure_1674_, lean_box(0), v___x_1678_);
return v___x_1679_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__14(lean_object* v_fst_1680_, lean_object* v_fst_1681_, lean_object* v_toPure_1682_, lean_object* v_fst_1683_, lean_object* v_inst_1684_, lean_object* v_toBind_1685_, lean_object* v_____do__lift_1686_){
_start:
{
lean_object* v___f_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; 
v___f_1687_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__13), 5, 4);
lean_closure_set(v___f_1687_, 0, v_fst_1680_);
lean_closure_set(v___f_1687_, 1, v_fst_1681_);
lean_closure_set(v___f_1687_, 2, v_____do__lift_1686_);
lean_closure_set(v___f_1687_, 3, v_toPure_1682_);
v___x_1688_ = lean_alloc_closure((void*)(l_Lean_Meta_getLevel___boxed), 6, 1);
lean_closure_set(v___x_1688_, 0, v_fst_1683_);
v___x_1689_ = lean_apply_2(v_inst_1684_, lean_box(0), v___x_1688_);
v___x_1690_ = lean_apply_4(v_toBind_1685_, lean_box(0), lean_box(0), v___x_1689_, v___f_1687_);
return v___x_1690_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__15(lean_object* v_toPure_1691_, lean_object* v_inst_1692_, lean_object* v_toBind_1693_, lean_object* v_motiveArgs_1694_, lean_object* v_____s_1695_){
_start:
{
lean_object* v_snd_1696_; lean_object* v_snd_1697_; lean_object* v_fst_1698_; lean_object* v_fst_1699_; lean_object* v_fst_1700_; lean_object* v___f_1701_; uint8_t v___x_1702_; uint8_t v___x_1703_; uint8_t v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; 
v_snd_1696_ = lean_ctor_get(v_____s_1695_, 1);
lean_inc(v_snd_1696_);
v_snd_1697_ = lean_ctor_get(v_snd_1696_, 1);
lean_inc(v_snd_1697_);
v_fst_1698_ = lean_ctor_get(v_____s_1695_, 0);
lean_inc_n(v_fst_1698_, 2);
lean_dec_ref(v_____s_1695_);
v_fst_1699_ = lean_ctor_get(v_snd_1696_, 0);
lean_inc(v_fst_1699_);
lean_dec(v_snd_1696_);
v_fst_1700_ = lean_ctor_get(v_snd_1697_, 0);
lean_inc(v_fst_1700_);
lean_dec(v_snd_1697_);
lean_inc(v_toBind_1693_);
lean_inc(v_inst_1692_);
v___f_1701_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__14), 7, 6);
lean_closure_set(v___f_1701_, 0, v_fst_1699_);
lean_closure_set(v___f_1701_, 1, v_fst_1700_);
lean_closure_set(v___f_1701_, 2, v_toPure_1691_);
lean_closure_set(v___f_1701_, 3, v_fst_1698_);
lean_closure_set(v___f_1701_, 4, v_inst_1692_);
lean_closure_set(v___f_1701_, 5, v_toBind_1693_);
v___x_1702_ = 0;
v___x_1703_ = 1;
v___x_1704_ = 1;
v___x_1705_ = lean_box(v___x_1702_);
v___x_1706_ = lean_box(v___x_1703_);
v___x_1707_ = lean_box(v___x_1702_);
v___x_1708_ = lean_box(v___x_1703_);
v___x_1709_ = lean_box(v___x_1704_);
v___x_1710_ = lean_alloc_closure((void*)(l_Lean_Meta_mkLambdaFVars___boxed), 12, 7);
lean_closure_set(v___x_1710_, 0, v_motiveArgs_1694_);
lean_closure_set(v___x_1710_, 1, v_fst_1698_);
lean_closure_set(v___x_1710_, 2, v___x_1705_);
lean_closure_set(v___x_1710_, 3, v___x_1706_);
lean_closure_set(v___x_1710_, 4, v___x_1707_);
lean_closure_set(v___x_1710_, 5, v___x_1708_);
lean_closure_set(v___x_1710_, 6, v___x_1709_);
v___x_1711_ = lean_apply_2(v_inst_1692_, lean_box(0), v___x_1710_);
v___x_1712_ = lean_apply_4(v_toBind_1693_, lean_box(0), lean_box(0), v___x_1711_, v___f_1701_);
return v___x_1712_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__16(lean_object* v_toMatcherInfo_1715_, lean_object* v_discrs_x27_1716_, lean_object* v_motiveArgs_1717_, lean_object* v_inst_1718_, lean_object* v___f_1719_, lean_object* v_toBind_1720_, lean_object* v___f_1721_, lean_object* v_motiveBody_x27_1722_){
_start:
{
lean_object* v_discrInfos_1723_; lean_object* v___x_1724_; lean_object* v_addHEqualities_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; size_t v_sz_1734_; size_t v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; 
v_discrInfos_1723_ = lean_ctor_get(v_toMatcherInfo_1715_, 4);
lean_inc_ref(v_discrInfos_1723_);
lean_dec_ref(v_toMatcherInfo_1715_);
v___x_1724_ = lean_unsigned_to_nat(0u);
v_addHEqualities_1725_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__16___closed__0));
v___x_1726_ = lean_array_get_size(v_discrs_x27_1716_);
v___x_1727_ = l_Array_toSubarray___redArg(v_discrs_x27_1716_, v___x_1724_, v___x_1726_);
v___x_1728_ = lean_array_get_size(v_discrInfos_1723_);
v___x_1729_ = l_Array_toSubarray___redArg(v_discrInfos_1723_, v___x_1724_, v___x_1728_);
v___x_1730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1730_, 0, v___x_1727_);
lean_ctor_set(v___x_1730_, 1, v___x_1729_);
v___x_1731_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1731_, 0, v_addHEqualities_1725_);
lean_ctor_set(v___x_1731_, 1, v___x_1730_);
v___x_1732_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1732_, 0, v_addHEqualities_1725_);
lean_ctor_set(v___x_1732_, 1, v___x_1731_);
v___x_1733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1733_, 0, v_motiveBody_x27_1722_);
lean_ctor_set(v___x_1733_, 1, v___x_1732_);
v_sz_1734_ = lean_array_size(v_motiveArgs_1717_);
v___x_1735_ = ((size_t)0ULL);
v___x_1736_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_1718_, v_motiveArgs_1717_, v___f_1719_, v_sz_1734_, v___x_1735_, v___x_1733_);
v___x_1737_ = lean_apply_4(v_toBind_1720_, lean_box(0), lean_box(0), v___x_1736_, v___f_1721_);
return v___x_1737_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__17(lean_object* v_onMotive_1738_, lean_object* v_motiveArgs_1739_, lean_object* v_motiveBody_1740_, lean_object* v_toBind_1741_, lean_object* v___f_1742_, lean_object* v_____r_1743_){
_start:
{
lean_object* v___x_1744_; lean_object* v___x_1745_; 
v___x_1744_ = lean_apply_2(v_onMotive_1738_, v_motiveArgs_1739_, v_motiveBody_1740_);
v___x_1745_ = lean_apply_4(v_toBind_1741_, lean_box(0), lean_box(0), v___x_1744_, v___f_1742_);
return v___x_1745_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__18(lean_object* v___f_1746_, lean_object* v_____r_1747_){
_start:
{
lean_object* v___x_1748_; 
v___x_1748_ = lean_apply_1(v___f_1746_, v_____r_1747_);
return v___x_1748_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__19(lean_object* v_toPure_1749_, lean_object* v_inst_1750_, lean_object* v_toBind_1751_, lean_object* v_toMatcherInfo_1752_, lean_object* v_discrs_x27_1753_, lean_object* v_inst_1754_, lean_object* v___f_1755_, lean_object* v_onMotive_1756_, lean_object* v_discrs_1757_, lean_object* v_inst_1758_, lean_object* v_motiveArgs_1759_, lean_object* v_motiveBody_1760_){
_start:
{
lean_object* v___f_1761_; lean_object* v___f_1762_; lean_object* v___f_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; uint8_t v___x_1766_; 
lean_inc_ref_n(v_motiveArgs_1759_, 3);
lean_inc_n(v_toBind_1751_, 3);
v___f_1761_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__15), 5, 4);
lean_closure_set(v___f_1761_, 0, v_toPure_1749_);
lean_closure_set(v___f_1761_, 1, v_inst_1750_);
lean_closure_set(v___f_1761_, 2, v_toBind_1751_);
lean_closure_set(v___f_1761_, 3, v_motiveArgs_1759_);
lean_inc_ref(v_inst_1754_);
v___f_1762_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__16), 8, 7);
lean_closure_set(v___f_1762_, 0, v_toMatcherInfo_1752_);
lean_closure_set(v___f_1762_, 1, v_discrs_x27_1753_);
lean_closure_set(v___f_1762_, 2, v_motiveArgs_1759_);
lean_closure_set(v___f_1762_, 3, v_inst_1754_);
lean_closure_set(v___f_1762_, 4, v___f_1755_);
lean_closure_set(v___f_1762_, 5, v_toBind_1751_);
lean_closure_set(v___f_1762_, 6, v___f_1761_);
lean_inc_ref(v___f_1762_);
lean_inc_ref(v_motiveBody_1760_);
lean_inc(v_onMotive_1756_);
v___f_1763_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__17), 6, 5);
lean_closure_set(v___f_1763_, 0, v_onMotive_1756_);
lean_closure_set(v___f_1763_, 1, v_motiveArgs_1759_);
lean_closure_set(v___f_1763_, 2, v_motiveBody_1760_);
lean_closure_set(v___f_1763_, 3, v_toBind_1751_);
lean_closure_set(v___f_1763_, 4, v___f_1762_);
v___x_1764_ = lean_array_get_size(v_motiveArgs_1759_);
v___x_1765_ = lean_array_get_size(v_discrs_1757_);
v___x_1766_ = lean_nat_dec_eq(v___x_1764_, v___x_1765_);
if (v___x_1766_ == 0)
{
lean_object* v___f_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; 
lean_dec_ref(v___f_1762_);
lean_dec_ref(v_motiveBody_1760_);
lean_dec_ref(v_motiveArgs_1759_);
lean_dec(v_onMotive_1756_);
v___f_1767_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__18), 2, 1);
lean_closure_set(v___f_1767_, 0, v___f_1763_);
v___x_1768_ = lean_obj_once(&l_Lean_Meta_MatcherApp_addArg___lam__0___closed__3, &l_Lean_Meta_MatcherApp_addArg___lam__0___closed__3_once, _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__3);
v___x_1769_ = l_Nat_reprFast(v___x_1765_);
v___x_1770_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1770_, 0, v___x_1769_);
v___x_1771_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1771_, 0, v___x_1770_);
v___x_1772_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1772_, 0, v___x_1768_);
lean_ctor_set(v___x_1772_, 1, v___x_1771_);
v___x_1773_ = lean_obj_once(&l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5, &l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5_once, _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5);
v___x_1774_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1774_, 0, v___x_1772_);
lean_ctor_set(v___x_1774_, 1, v___x_1773_);
v___x_1775_ = l_Lean_throwError___redArg(v_inst_1754_, v_inst_1758_, v___x_1774_);
v___x_1776_ = lean_apply_4(v_toBind_1751_, lean_box(0), lean_box(0), v___x_1775_, v___f_1767_);
return v___x_1776_;
}
else
{
lean_object* v___x_1777_; lean_object* v___x_1778_; 
lean_dec_ref(v___f_1763_);
lean_dec_ref(v_inst_1758_);
lean_dec_ref(v_inst_1754_);
v___x_1777_ = lean_box(0);
v___x_1778_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__17(v_onMotive_1756_, v_motiveArgs_1759_, v_motiveBody_1760_, v_toBind_1751_, v___f_1762_, v___x_1777_);
return v___x_1778_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__19___boxed(lean_object* v_toPure_1779_, lean_object* v_inst_1780_, lean_object* v_toBind_1781_, lean_object* v_toMatcherInfo_1782_, lean_object* v_discrs_x27_1783_, lean_object* v_inst_1784_, lean_object* v___f_1785_, lean_object* v_onMotive_1786_, lean_object* v_discrs_1787_, lean_object* v_inst_1788_, lean_object* v_motiveArgs_1789_, lean_object* v_motiveBody_1790_){
_start:
{
lean_object* v_res_1791_; 
v_res_1791_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__19(v_toPure_1779_, v_inst_1780_, v_toBind_1781_, v_toMatcherInfo_1782_, v_discrs_x27_1783_, v_inst_1784_, v___f_1785_, v_onMotive_1786_, v_discrs_1787_, v_inst_1788_, v_motiveArgs_1789_, v_motiveBody_1790_);
lean_dec_ref(v_discrs_1787_);
return v_res_1791_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__20(lean_object* v_fst_1792_, lean_object* v_numParams_1793_, lean_object* v_numDiscrs_1794_, lean_object* v_altInfos_1795_, lean_object* v_uElimPos_x3f_1796_, lean_object* v_snd_1797_, lean_object* v_overlaps_1798_, lean_object* v_matcherName_1799_, lean_object* v_matcherLevels_1800_, lean_object* v_params_x27_1801_, lean_object* v_fst_1802_, lean_object* v_discrs_x27_1803_, lean_object* v_fst_1804_, lean_object* v_toPure_1805_, lean_object* v_____do__lift_1806_){
_start:
{
lean_object* v_remaining_x27_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; 
v_remaining_x27_1807_ = l_Array_append___redArg(v_fst_1792_, v_____do__lift_1806_);
v___x_1808_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1808_, 0, v_numParams_1793_);
lean_ctor_set(v___x_1808_, 1, v_numDiscrs_1794_);
lean_ctor_set(v___x_1808_, 2, v_altInfos_1795_);
lean_ctor_set(v___x_1808_, 3, v_uElimPos_x3f_1796_);
lean_ctor_set(v___x_1808_, 4, v_snd_1797_);
lean_ctor_set(v___x_1808_, 5, v_overlaps_1798_);
v___x_1809_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_1809_, 0, v___x_1808_);
lean_ctor_set(v___x_1809_, 1, v_matcherName_1799_);
lean_ctor_set(v___x_1809_, 2, v_matcherLevels_1800_);
lean_ctor_set(v___x_1809_, 3, v_params_x27_1801_);
lean_ctor_set(v___x_1809_, 4, v_fst_1802_);
lean_ctor_set(v___x_1809_, 5, v_discrs_x27_1803_);
lean_ctor_set(v___x_1809_, 6, v_fst_1804_);
lean_ctor_set(v___x_1809_, 7, v_remaining_x27_1807_);
v___x_1810_ = lean_apply_2(v_toPure_1805_, lean_box(0), v___x_1809_);
return v___x_1810_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__20___boxed(lean_object* v_fst_1811_, lean_object* v_numParams_1812_, lean_object* v_numDiscrs_1813_, lean_object* v_altInfos_1814_, lean_object* v_uElimPos_x3f_1815_, lean_object* v_snd_1816_, lean_object* v_overlaps_1817_, lean_object* v_matcherName_1818_, lean_object* v_matcherLevels_1819_, lean_object* v_params_x27_1820_, lean_object* v_fst_1821_, lean_object* v_discrs_x27_1822_, lean_object* v_fst_1823_, lean_object* v_toPure_1824_, lean_object* v_____do__lift_1825_){
_start:
{
lean_object* v_res_1826_; 
v_res_1826_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__20(v_fst_1811_, v_numParams_1812_, v_numDiscrs_1813_, v_altInfos_1814_, v_uElimPos_x3f_1815_, v_snd_1816_, v_overlaps_1817_, v_matcherName_1818_, v_matcherLevels_1819_, v_params_x27_1820_, v_fst_1821_, v_discrs_x27_1822_, v_fst_1823_, v_toPure_1824_, v_____do__lift_1825_);
lean_dec_ref(v_____do__lift_1825_);
return v_res_1826_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__21(lean_object* v_fst_1827_, lean_object* v_numParams_1828_, lean_object* v_numDiscrs_1829_, lean_object* v_altInfos_1830_, lean_object* v_uElimPos_x3f_1831_, lean_object* v_snd_1832_, lean_object* v_overlaps_1833_, lean_object* v_matcherName_1834_, lean_object* v_matcherLevels_1835_, lean_object* v_params_x27_1836_, lean_object* v_fst_1837_, lean_object* v_discrs_x27_1838_, lean_object* v_toPure_1839_, lean_object* v_onRemaining_1840_, lean_object* v_remaining_1841_, lean_object* v_toBind_1842_, lean_object* v_____s_1843_){
_start:
{
lean_object* v_fst_1844_; lean_object* v___f_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; 
v_fst_1844_ = lean_ctor_get(v_____s_1843_, 0);
lean_inc(v_fst_1844_);
lean_dec_ref(v_____s_1843_);
v___f_1845_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__20___boxed), 15, 14);
lean_closure_set(v___f_1845_, 0, v_fst_1827_);
lean_closure_set(v___f_1845_, 1, v_numParams_1828_);
lean_closure_set(v___f_1845_, 2, v_numDiscrs_1829_);
lean_closure_set(v___f_1845_, 3, v_altInfos_1830_);
lean_closure_set(v___f_1845_, 4, v_uElimPos_x3f_1831_);
lean_closure_set(v___f_1845_, 5, v_snd_1832_);
lean_closure_set(v___f_1845_, 6, v_overlaps_1833_);
lean_closure_set(v___f_1845_, 7, v_matcherName_1834_);
lean_closure_set(v___f_1845_, 8, v_matcherLevels_1835_);
lean_closure_set(v___f_1845_, 9, v_params_x27_1836_);
lean_closure_set(v___f_1845_, 10, v_fst_1837_);
lean_closure_set(v___f_1845_, 11, v_discrs_x27_1838_);
lean_closure_set(v___f_1845_, 12, v_fst_1844_);
lean_closure_set(v___f_1845_, 13, v_toPure_1839_);
v___x_1846_ = lean_apply_1(v_onRemaining_1840_, v_remaining_1841_);
v___x_1847_ = lean_apply_4(v_toBind_1842_, lean_box(0), lean_box(0), v___x_1846_, v___f_1845_);
return v___x_1847_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__21___boxed(lean_object** _args){
lean_object* v_fst_1848_ = _args[0];
lean_object* v_numParams_1849_ = _args[1];
lean_object* v_numDiscrs_1850_ = _args[2];
lean_object* v_altInfos_1851_ = _args[3];
lean_object* v_uElimPos_x3f_1852_ = _args[4];
lean_object* v_snd_1853_ = _args[5];
lean_object* v_overlaps_1854_ = _args[6];
lean_object* v_matcherName_1855_ = _args[7];
lean_object* v_matcherLevels_1856_ = _args[8];
lean_object* v_params_x27_1857_ = _args[9];
lean_object* v_fst_1858_ = _args[10];
lean_object* v_discrs_x27_1859_ = _args[11];
lean_object* v_toPure_1860_ = _args[12];
lean_object* v_onRemaining_1861_ = _args[13];
lean_object* v_remaining_1862_ = _args[14];
lean_object* v_toBind_1863_ = _args[15];
lean_object* v_____s_1864_ = _args[16];
_start:
{
lean_object* v_res_1865_; 
v_res_1865_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__21(v_fst_1848_, v_numParams_1849_, v_numDiscrs_1850_, v_altInfos_1851_, v_uElimPos_x3f_1852_, v_snd_1853_, v_overlaps_1854_, v_matcherName_1855_, v_matcherLevels_1856_, v_params_x27_1857_, v_fst_1858_, v_discrs_x27_1859_, v_toPure_1860_, v_onRemaining_1861_, v_remaining_1862_, v_toBind_1863_, v_____s_1864_);
return v_res_1865_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__22(lean_object* v_toPure_1866_, lean_object* v_next_1867_, lean_object* v_G_1868_, lean_object* v_____do__lift_1869_){
_start:
{
if (lean_ptr_tag(v_____do__lift_1869_) == 0)
{
lean_object* v_a_1870_; lean_object* v___x_1871_; 
lean_dec(v_G_1868_);
v_a_1870_ = lean_ctor_get(v_____do__lift_1869_, 0);
lean_inc(v_a_1870_);
lean_dec_ref_known(v_____do__lift_1869_, 1);
v___x_1871_ = lean_apply_2(v_toPure_1866_, lean_box(0), v_a_1870_);
return v___x_1871_;
}
else
{
lean_object* v_a_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; 
lean_dec(v_toPure_1866_);
v_a_1872_ = lean_ctor_get(v_____do__lift_1869_, 0);
lean_inc(v_a_1872_);
lean_dec_ref_known(v_____do__lift_1869_, 1);
v___x_1873_ = lean_unsigned_to_nat(1u);
v___x_1874_ = lean_nat_add(v_next_1867_, v___x_1873_);
v___x_1875_ = lean_apply_4(v_G_1868_, v___x_1874_, v_a_1872_, lean_box(0), lean_box(0));
return v___x_1875_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__22___boxed(lean_object* v_toPure_1876_, lean_object* v_next_1877_, lean_object* v_G_1878_, lean_object* v_____do__lift_1879_){
_start:
{
lean_object* v_res_1880_; 
v_res_1880_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__22(v_toPure_1876_, v_next_1877_, v_G_1878_, v_____do__lift_1879_);
lean_dec(v_next_1877_);
return v_res_1880_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__23(lean_object* v_xs_1881_, lean_object* v_ys4_1882_, uint8_t v___x_1883_, uint8_t v___x_1884_, lean_object* v_inst_1885_, lean_object* v_alt_x27_1886_){
_start:
{
lean_object* v___x_1887_; uint8_t v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; 
v___x_1887_ = l_Array_append___redArg(v_xs_1881_, v_ys4_1882_);
v___x_1888_ = 1;
v___x_1889_ = lean_box(v___x_1883_);
v___x_1890_ = lean_box(v___x_1884_);
v___x_1891_ = lean_box(v___x_1883_);
v___x_1892_ = lean_box(v___x_1884_);
v___x_1893_ = lean_box(v___x_1888_);
v___x_1894_ = lean_alloc_closure((void*)(l_Lean_Meta_mkLambdaFVars___boxed), 12, 7);
lean_closure_set(v___x_1894_, 0, v___x_1887_);
lean_closure_set(v___x_1894_, 1, v_alt_x27_1886_);
lean_closure_set(v___x_1894_, 2, v___x_1889_);
lean_closure_set(v___x_1894_, 3, v___x_1890_);
lean_closure_set(v___x_1894_, 4, v___x_1891_);
lean_closure_set(v___x_1894_, 5, v___x_1892_);
lean_closure_set(v___x_1894_, 6, v___x_1893_);
v___x_1895_ = lean_apply_2(v_inst_1885_, lean_box(0), v___x_1894_);
return v___x_1895_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__23___boxed(lean_object* v_xs_1896_, lean_object* v_ys4_1897_, lean_object* v___x_1898_, lean_object* v___x_1899_, lean_object* v_inst_1900_, lean_object* v_alt_x27_1901_){
_start:
{
uint8_t v___x_13078__boxed_1902_; uint8_t v___x_13079__boxed_1903_; lean_object* v_res_1904_; 
v___x_13078__boxed_1902_ = lean_unbox(v___x_1898_);
v___x_13079__boxed_1903_ = lean_unbox(v___x_1899_);
v_res_1904_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__23(v_xs_1896_, v_ys4_1897_, v___x_13078__boxed_1902_, v___x_13079__boxed_1903_, v_inst_1900_, v_alt_x27_1901_);
lean_dec_ref(v_ys4_1897_);
return v_res_1904_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__24(lean_object* v_xs_1905_, lean_object* v_remaining_x27_1906_, lean_object* v_ys4_1907_, lean_object* v_onAlt_1908_, lean_object* v_next_1909_, lean_object* v_altType_1910_, lean_object* v_toBind_1911_, lean_object* v___f_1912_, lean_object* v_alt_1913_){
_start:
{
lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; 
lean_inc_ref(v_remaining_x27_1906_);
lean_inc_ref(v_xs_1905_);
v___x_1914_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1914_, 0, v_xs_1905_);
lean_ctor_set(v___x_1914_, 1, v_xs_1905_);
lean_ctor_set(v___x_1914_, 2, v_remaining_x27_1906_);
lean_ctor_set(v___x_1914_, 3, v_remaining_x27_1906_);
lean_ctor_set(v___x_1914_, 4, v_ys4_1907_);
v___x_1915_ = lean_apply_4(v_onAlt_1908_, v_next_1909_, v_altType_1910_, v___x_1914_, v_alt_1913_);
v___x_1916_ = lean_apply_4(v_toBind_1911_, lean_box(0), lean_box(0), v___x_1915_, v___f_1912_);
return v___x_1916_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__25(lean_object* v___x_1917_, lean_object* v_xs_1918_, lean_object* v_inst_1919_, lean_object* v_toBind_1920_, lean_object* v___f_1921_, lean_object* v_inst_1922_, lean_object* v_inst_1923_, lean_object* v_names_1924_){
_start:
{
lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; 
lean_inc_ref(v_xs_1918_);
v___x_1925_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateLambda___boxed), 7, 2);
lean_closure_set(v___x_1925_, 0, v___x_1917_);
lean_closure_set(v___x_1925_, 1, v_xs_1918_);
v___x_1926_ = lean_apply_2(v_inst_1919_, lean_box(0), v___x_1925_);
v___x_1927_ = lean_apply_4(v_toBind_1920_, lean_box(0), lean_box(0), v___x_1926_, v___f_1921_);
v___x_1928_ = l_Lean_Meta_MatcherApp_withUserNames___redArg(v_inst_1922_, v_inst_1923_, v_xs_1918_, v_names_1924_, v___x_1927_);
return v___x_1928_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__26(lean_object* v_xs_1929_, uint8_t v___x_1930_, uint8_t v___x_1931_, lean_object* v_inst_1932_, lean_object* v_remaining_x27_1933_, lean_object* v_onAlt_1934_, lean_object* v_next_1935_, lean_object* v_toBind_1936_, lean_object* v___x_1937_, lean_object* v_inst_1938_, lean_object* v_inst_1939_, lean_object* v___f_1940_, lean_object* v_ys4_1941_, lean_object* v_altType_1942_){
_start:
{
lean_object* v___x_1943_; lean_object* v___x_1944_; lean_object* v___f_1945_; lean_object* v___f_1946_; lean_object* v___f_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; 
v___x_1943_ = lean_box(v___x_1930_);
v___x_1944_ = lean_box(v___x_1931_);
lean_inc(v_inst_1932_);
lean_inc_ref(v_ys4_1941_);
lean_inc_ref_n(v_xs_1929_, 2);
v___f_1945_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__23___boxed), 6, 5);
lean_closure_set(v___f_1945_, 0, v_xs_1929_);
lean_closure_set(v___f_1945_, 1, v_ys4_1941_);
lean_closure_set(v___f_1945_, 2, v___x_1943_);
lean_closure_set(v___f_1945_, 3, v___x_1944_);
lean_closure_set(v___f_1945_, 4, v_inst_1932_);
lean_inc_n(v_toBind_1936_, 2);
v___f_1946_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__24), 9, 8);
lean_closure_set(v___f_1946_, 0, v_xs_1929_);
lean_closure_set(v___f_1946_, 1, v_remaining_x27_1933_);
lean_closure_set(v___f_1946_, 2, v_ys4_1941_);
lean_closure_set(v___f_1946_, 3, v_onAlt_1934_);
lean_closure_set(v___f_1946_, 4, v_next_1935_);
lean_closure_set(v___f_1946_, 5, v_altType_1942_);
lean_closure_set(v___f_1946_, 6, v_toBind_1936_);
lean_closure_set(v___f_1946_, 7, v___f_1945_);
lean_inc_ref(v_inst_1939_);
lean_inc_ref(v_inst_1938_);
lean_inc_ref(v___x_1937_);
v___f_1947_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__25), 8, 7);
lean_closure_set(v___f_1947_, 0, v___x_1937_);
lean_closure_set(v___f_1947_, 1, v_xs_1929_);
lean_closure_set(v___f_1947_, 2, v_inst_1932_);
lean_closure_set(v___f_1947_, 3, v_toBind_1936_);
lean_closure_set(v___f_1947_, 4, v___f_1946_);
lean_closure_set(v___f_1947_, 5, v_inst_1938_);
lean_closure_set(v___f_1947_, 6, v_inst_1939_);
v___x_1948_ = l_Lean_Meta_lambdaTelescope___redArg(v_inst_1938_, v_inst_1939_, v___x_1937_, v___f_1940_, v___x_1930_);
v___x_1949_ = lean_apply_4(v_toBind_1936_, lean_box(0), lean_box(0), v___x_1948_, v___f_1947_);
return v___x_1949_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__26___boxed(lean_object* v_xs_1950_, lean_object* v___x_1951_, lean_object* v___x_1952_, lean_object* v_inst_1953_, lean_object* v_remaining_x27_1954_, lean_object* v_onAlt_1955_, lean_object* v_next_1956_, lean_object* v_toBind_1957_, lean_object* v___x_1958_, lean_object* v_inst_1959_, lean_object* v_inst_1960_, lean_object* v___f_1961_, lean_object* v_ys4_1962_, lean_object* v_altType_1963_){
_start:
{
uint8_t v___x_13131__boxed_1964_; uint8_t v___x_13132__boxed_1965_; lean_object* v_res_1966_; 
v___x_13131__boxed_1964_ = lean_unbox(v___x_1951_);
v___x_13132__boxed_1965_ = lean_unbox(v___x_1952_);
v_res_1966_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__26(v_xs_1950_, v___x_13131__boxed_1964_, v___x_13132__boxed_1965_, v_inst_1953_, v_remaining_x27_1954_, v_onAlt_1955_, v_next_1956_, v_toBind_1957_, v___x_1958_, v_inst_1959_, v_inst_1960_, v___f_1961_, v_ys4_1962_, v_altType_1963_);
return v_res_1966_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__27(uint8_t v___x_1967_, uint8_t v___x_1968_, lean_object* v_inst_1969_, lean_object* v_remaining_x27_1970_, lean_object* v_onAlt_1971_, lean_object* v_next_1972_, lean_object* v_toBind_1973_, lean_object* v___x_1974_, lean_object* v_inst_1975_, lean_object* v_inst_1976_, lean_object* v___f_1977_, lean_object* v_fst_1978_, lean_object* v_xs_1979_, lean_object* v_altType_1980_){
_start:
{
lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___f_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; 
v___x_1981_ = lean_box(v___x_1967_);
v___x_1982_ = lean_box(v___x_1968_);
lean_inc_ref(v_inst_1976_);
lean_inc_ref(v_inst_1975_);
v___f_1983_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__26___boxed), 14, 12);
lean_closure_set(v___f_1983_, 0, v_xs_1979_);
lean_closure_set(v___f_1983_, 1, v___x_1981_);
lean_closure_set(v___f_1983_, 2, v___x_1982_);
lean_closure_set(v___f_1983_, 3, v_inst_1969_);
lean_closure_set(v___f_1983_, 4, v_remaining_x27_1970_);
lean_closure_set(v___f_1983_, 5, v_onAlt_1971_);
lean_closure_set(v___f_1983_, 6, v_next_1972_);
lean_closure_set(v___f_1983_, 7, v_toBind_1973_);
lean_closure_set(v___f_1983_, 8, v___x_1974_);
lean_closure_set(v___f_1983_, 9, v_inst_1975_);
lean_closure_set(v___f_1983_, 10, v_inst_1976_);
lean_closure_set(v___f_1983_, 11, v___f_1977_);
v___x_1984_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1984_, 0, v_fst_1978_);
v___x_1985_ = l_Lean_Meta_forallBoundedTelescope___redArg(v_inst_1975_, v_inst_1976_, v_altType_1980_, v___x_1984_, v___f_1983_, v___x_1967_, v___x_1967_);
return v___x_1985_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__27___boxed(lean_object* v___x_1986_, lean_object* v___x_1987_, lean_object* v_inst_1988_, lean_object* v_remaining_x27_1989_, lean_object* v_onAlt_1990_, lean_object* v_next_1991_, lean_object* v_toBind_1992_, lean_object* v___x_1993_, lean_object* v_inst_1994_, lean_object* v_inst_1995_, lean_object* v___f_1996_, lean_object* v_fst_1997_, lean_object* v_xs_1998_, lean_object* v_altType_1999_){
_start:
{
uint8_t v___x_13166__boxed_2000_; uint8_t v___x_13167__boxed_2001_; lean_object* v_res_2002_; 
v___x_13166__boxed_2000_ = lean_unbox(v___x_1986_);
v___x_13167__boxed_2001_ = lean_unbox(v___x_1987_);
v_res_2002_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__27(v___x_13166__boxed_2000_, v___x_13167__boxed_2001_, v_inst_1988_, v_remaining_x27_1989_, v_onAlt_1990_, v_next_1991_, v_toBind_1992_, v___x_1993_, v_inst_1994_, v_inst_1995_, v___f_1996_, v_fst_1997_, v_xs_1998_, v_altType_1999_);
return v_res_2002_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__28(lean_object* v_fst_2003_, lean_object* v___x_2004_, lean_object* v___x_2005_, lean_object* v___x_2006_, lean_object* v_toPure_2007_, lean_object* v_alt_x27_2008_){
_start:
{
lean_object* v___x_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; 
v___x_2009_ = lean_array_push(v_fst_2003_, v_alt_x27_2008_);
v___x_2010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2010_, 0, v___x_2004_);
lean_ctor_set(v___x_2010_, 1, v___x_2005_);
v___x_2011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2011_, 0, v___x_2006_);
lean_ctor_set(v___x_2011_, 1, v___x_2010_);
v___x_2012_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2012_, 0, v___x_2009_);
lean_ctor_set(v___x_2012_, 1, v___x_2011_);
v___x_2013_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2013_, 0, v___x_2012_);
v___x_2014_ = lean_apply_2(v_toPure_2007_, lean_box(0), v___x_2013_);
return v___x_2014_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__29(lean_object* v___x_2015_, lean_object* v_toPure_2016_, lean_object* v_toBind_2017_, lean_object* v___f_2018_, uint8_t v___x_2019_, uint8_t v___x_2020_, lean_object* v_inst_2021_, lean_object* v_remaining_x27_2022_, lean_object* v_onAlt_2023_, lean_object* v_inst_2024_, lean_object* v_inst_2025_, lean_object* v___f_2026_, lean_object* v_fst_2027_, lean_object* v_next_2028_, lean_object* v_acc_2029_, lean_object* v_h_2030_, lean_object* v_G_2031_){
_start:
{
uint8_t v___x_2032_; 
v___x_2032_ = lean_nat_dec_lt(v_next_2028_, v___x_2015_);
if (v___x_2032_ == 0)
{
lean_object* v___x_2033_; 
lean_dec(v_G_2031_);
lean_dec(v_next_2028_);
lean_dec(v_fst_2027_);
lean_dec(v___f_2026_);
lean_dec_ref(v_inst_2025_);
lean_dec_ref(v_inst_2024_);
lean_dec(v_onAlt_2023_);
lean_dec_ref(v_remaining_x27_2022_);
lean_dec(v_inst_2021_);
lean_dec(v___f_2018_);
lean_dec(v_toBind_2017_);
v___x_2033_ = lean_apply_2(v_toPure_2016_, lean_box(0), v_acc_2029_);
return v___x_2033_;
}
else
{
lean_object* v_snd_2034_; lean_object* v_snd_2035_; lean_object* v_snd_2036_; lean_object* v_fst_2037_; lean_object* v___x_2039_; uint8_t v_isShared_2040_; uint8_t v_isSharedCheck_2147_; 
v_snd_2034_ = lean_ctor_get(v_acc_2029_, 1);
lean_inc(v_snd_2034_);
v_snd_2035_ = lean_ctor_get(v_snd_2034_, 1);
lean_inc(v_snd_2035_);
v_snd_2036_ = lean_ctor_get(v_snd_2035_, 1);
lean_inc(v_snd_2036_);
v_fst_2037_ = lean_ctor_get(v_acc_2029_, 0);
v_isSharedCheck_2147_ = !lean_is_exclusive(v_acc_2029_);
if (v_isSharedCheck_2147_ == 0)
{
lean_object* v_unused_2148_; 
v_unused_2148_ = lean_ctor_get(v_acc_2029_, 1);
lean_dec(v_unused_2148_);
v___x_2039_ = v_acc_2029_;
v_isShared_2040_ = v_isSharedCheck_2147_;
goto v_resetjp_2038_;
}
else
{
lean_inc(v_fst_2037_);
lean_dec(v_acc_2029_);
v___x_2039_ = lean_box(0);
v_isShared_2040_ = v_isSharedCheck_2147_;
goto v_resetjp_2038_;
}
v_resetjp_2038_:
{
lean_object* v_fst_2041_; lean_object* v___x_2043_; uint8_t v_isShared_2044_; uint8_t v_isSharedCheck_2145_; 
v_fst_2041_ = lean_ctor_get(v_snd_2034_, 0);
v_isSharedCheck_2145_ = !lean_is_exclusive(v_snd_2034_);
if (v_isSharedCheck_2145_ == 0)
{
lean_object* v_unused_2146_; 
v_unused_2146_ = lean_ctor_get(v_snd_2034_, 1);
lean_dec(v_unused_2146_);
v___x_2043_ = v_snd_2034_;
v_isShared_2044_ = v_isSharedCheck_2145_;
goto v_resetjp_2042_;
}
else
{
lean_inc(v_fst_2041_);
lean_dec(v_snd_2034_);
v___x_2043_ = lean_box(0);
v_isShared_2044_ = v_isSharedCheck_2145_;
goto v_resetjp_2042_;
}
v_resetjp_2042_:
{
lean_object* v_fst_2045_; lean_object* v___x_2047_; uint8_t v_isShared_2048_; uint8_t v_isSharedCheck_2143_; 
v_fst_2045_ = lean_ctor_get(v_snd_2035_, 0);
v_isSharedCheck_2143_ = !lean_is_exclusive(v_snd_2035_);
if (v_isSharedCheck_2143_ == 0)
{
lean_object* v_unused_2144_; 
v_unused_2144_ = lean_ctor_get(v_snd_2035_, 1);
lean_dec(v_unused_2144_);
v___x_2047_ = v_snd_2035_;
v_isShared_2048_ = v_isSharedCheck_2143_;
goto v_resetjp_2046_;
}
else
{
lean_inc(v_fst_2045_);
lean_dec(v_snd_2035_);
v___x_2047_ = lean_box(0);
v_isShared_2048_ = v_isSharedCheck_2143_;
goto v_resetjp_2046_;
}
v_resetjp_2046_:
{
lean_object* v_array_2049_; lean_object* v_start_2050_; lean_object* v_stop_2051_; lean_object* v___f_2052_; lean_object* v___y_2054_; uint8_t v___x_2057_; 
v_array_2049_ = lean_ctor_get(v_snd_2036_, 0);
v_start_2050_ = lean_ctor_get(v_snd_2036_, 1);
v_stop_2051_ = lean_ctor_get(v_snd_2036_, 2);
lean_inc(v_next_2028_);
lean_inc(v_toPure_2016_);
v___f_2052_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__22___boxed), 4, 3);
lean_closure_set(v___f_2052_, 0, v_toPure_2016_);
lean_closure_set(v___f_2052_, 1, v_next_2028_);
lean_closure_set(v___f_2052_, 2, v_G_2031_);
v___x_2057_ = lean_nat_dec_lt(v_start_2050_, v_stop_2051_);
if (v___x_2057_ == 0)
{
lean_object* v___x_2059_; 
lean_dec(v_next_2028_);
lean_dec(v_fst_2027_);
lean_dec(v___f_2026_);
lean_dec_ref(v_inst_2025_);
lean_dec_ref(v_inst_2024_);
lean_dec(v_onAlt_2023_);
lean_dec_ref(v_remaining_x27_2022_);
lean_dec(v_inst_2021_);
if (v_isShared_2048_ == 0)
{
v___x_2059_ = v___x_2047_;
goto v_reusejp_2058_;
}
else
{
lean_object* v_reuseFailAlloc_2068_; 
v_reuseFailAlloc_2068_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2068_, 0, v_fst_2045_);
lean_ctor_set(v_reuseFailAlloc_2068_, 1, v_snd_2036_);
v___x_2059_ = v_reuseFailAlloc_2068_;
goto v_reusejp_2058_;
}
v_reusejp_2058_:
{
lean_object* v___x_2061_; 
if (v_isShared_2044_ == 0)
{
lean_ctor_set(v___x_2043_, 1, v___x_2059_);
v___x_2061_ = v___x_2043_;
goto v_reusejp_2060_;
}
else
{
lean_object* v_reuseFailAlloc_2067_; 
v_reuseFailAlloc_2067_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2067_, 0, v_fst_2041_);
lean_ctor_set(v_reuseFailAlloc_2067_, 1, v___x_2059_);
v___x_2061_ = v_reuseFailAlloc_2067_;
goto v_reusejp_2060_;
}
v_reusejp_2060_:
{
lean_object* v___x_2063_; 
if (v_isShared_2040_ == 0)
{
lean_ctor_set(v___x_2039_, 1, v___x_2061_);
v___x_2063_ = v___x_2039_;
goto v_reusejp_2062_;
}
else
{
lean_object* v_reuseFailAlloc_2066_; 
v_reuseFailAlloc_2066_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2066_, 0, v_fst_2037_);
lean_ctor_set(v_reuseFailAlloc_2066_, 1, v___x_2061_);
v___x_2063_ = v_reuseFailAlloc_2066_;
goto v_reusejp_2062_;
}
v_reusejp_2062_:
{
lean_object* v___x_2064_; lean_object* v___x_2065_; 
v___x_2064_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2064_, 0, v___x_2063_);
v___x_2065_ = lean_apply_2(v_toPure_2016_, lean_box(0), v___x_2064_);
v___y_2054_ = v___x_2065_;
goto v___jp_2053_;
}
}
}
}
else
{
lean_object* v___x_2070_; uint8_t v_isShared_2071_; uint8_t v_isSharedCheck_2139_; 
lean_inc(v_stop_2051_);
lean_inc(v_start_2050_);
lean_inc_ref(v_array_2049_);
v_isSharedCheck_2139_ = !lean_is_exclusive(v_snd_2036_);
if (v_isSharedCheck_2139_ == 0)
{
lean_object* v_unused_2140_; lean_object* v_unused_2141_; lean_object* v_unused_2142_; 
v_unused_2140_ = lean_ctor_get(v_snd_2036_, 2);
lean_dec(v_unused_2140_);
v_unused_2141_ = lean_ctor_get(v_snd_2036_, 1);
lean_dec(v_unused_2141_);
v_unused_2142_ = lean_ctor_get(v_snd_2036_, 0);
lean_dec(v_unused_2142_);
v___x_2070_ = v_snd_2036_;
v_isShared_2071_ = v_isSharedCheck_2139_;
goto v_resetjp_2069_;
}
else
{
lean_dec(v_snd_2036_);
v___x_2070_ = lean_box(0);
v_isShared_2071_ = v_isSharedCheck_2139_;
goto v_resetjp_2069_;
}
v_resetjp_2069_:
{
lean_object* v_array_2072_; lean_object* v_start_2073_; lean_object* v_stop_2074_; lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2079_; 
v_array_2072_ = lean_ctor_get(v_fst_2045_, 0);
v_start_2073_ = lean_ctor_get(v_fst_2045_, 1);
v_stop_2074_ = lean_ctor_get(v_fst_2045_, 2);
v___x_2075_ = lean_array_fget(v_array_2049_, v_start_2050_);
v___x_2076_ = lean_unsigned_to_nat(1u);
v___x_2077_ = lean_nat_add(v_start_2050_, v___x_2076_);
lean_dec(v_start_2050_);
if (v_isShared_2071_ == 0)
{
lean_ctor_set(v___x_2070_, 1, v___x_2077_);
v___x_2079_ = v___x_2070_;
goto v_reusejp_2078_;
}
else
{
lean_object* v_reuseFailAlloc_2138_; 
v_reuseFailAlloc_2138_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2138_, 0, v_array_2049_);
lean_ctor_set(v_reuseFailAlloc_2138_, 1, v___x_2077_);
lean_ctor_set(v_reuseFailAlloc_2138_, 2, v_stop_2051_);
v___x_2079_ = v_reuseFailAlloc_2138_;
goto v_reusejp_2078_;
}
v_reusejp_2078_:
{
uint8_t v___x_2080_; 
v___x_2080_ = lean_nat_dec_lt(v_start_2073_, v_stop_2074_);
if (v___x_2080_ == 0)
{
lean_object* v___x_2082_; 
lean_dec(v___x_2075_);
lean_dec(v_next_2028_);
lean_dec(v_fst_2027_);
lean_dec(v___f_2026_);
lean_dec_ref(v_inst_2025_);
lean_dec_ref(v_inst_2024_);
lean_dec(v_onAlt_2023_);
lean_dec_ref(v_remaining_x27_2022_);
lean_dec(v_inst_2021_);
if (v_isShared_2048_ == 0)
{
lean_ctor_set(v___x_2047_, 1, v___x_2079_);
v___x_2082_ = v___x_2047_;
goto v_reusejp_2081_;
}
else
{
lean_object* v_reuseFailAlloc_2091_; 
v_reuseFailAlloc_2091_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2091_, 0, v_fst_2045_);
lean_ctor_set(v_reuseFailAlloc_2091_, 1, v___x_2079_);
v___x_2082_ = v_reuseFailAlloc_2091_;
goto v_reusejp_2081_;
}
v_reusejp_2081_:
{
lean_object* v___x_2084_; 
if (v_isShared_2044_ == 0)
{
lean_ctor_set(v___x_2043_, 1, v___x_2082_);
v___x_2084_ = v___x_2043_;
goto v_reusejp_2083_;
}
else
{
lean_object* v_reuseFailAlloc_2090_; 
v_reuseFailAlloc_2090_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2090_, 0, v_fst_2041_);
lean_ctor_set(v_reuseFailAlloc_2090_, 1, v___x_2082_);
v___x_2084_ = v_reuseFailAlloc_2090_;
goto v_reusejp_2083_;
}
v_reusejp_2083_:
{
lean_object* v___x_2086_; 
if (v_isShared_2040_ == 0)
{
lean_ctor_set(v___x_2039_, 1, v___x_2084_);
v___x_2086_ = v___x_2039_;
goto v_reusejp_2085_;
}
else
{
lean_object* v_reuseFailAlloc_2089_; 
v_reuseFailAlloc_2089_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2089_, 0, v_fst_2037_);
lean_ctor_set(v_reuseFailAlloc_2089_, 1, v___x_2084_);
v___x_2086_ = v_reuseFailAlloc_2089_;
goto v_reusejp_2085_;
}
v_reusejp_2085_:
{
lean_object* v___x_2087_; lean_object* v___x_2088_; 
v___x_2087_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2087_, 0, v___x_2086_);
v___x_2088_ = lean_apply_2(v_toPure_2016_, lean_box(0), v___x_2087_);
v___y_2054_ = v___x_2088_;
goto v___jp_2053_;
}
}
}
}
else
{
lean_object* v___x_2093_; uint8_t v_isShared_2094_; uint8_t v_isSharedCheck_2134_; 
lean_inc(v_stop_2074_);
lean_inc(v_start_2073_);
lean_inc_ref(v_array_2072_);
v_isSharedCheck_2134_ = !lean_is_exclusive(v_fst_2045_);
if (v_isSharedCheck_2134_ == 0)
{
lean_object* v_unused_2135_; lean_object* v_unused_2136_; lean_object* v_unused_2137_; 
v_unused_2135_ = lean_ctor_get(v_fst_2045_, 2);
lean_dec(v_unused_2135_);
v_unused_2136_ = lean_ctor_get(v_fst_2045_, 1);
lean_dec(v_unused_2136_);
v_unused_2137_ = lean_ctor_get(v_fst_2045_, 0);
lean_dec(v_unused_2137_);
v___x_2093_ = v_fst_2045_;
v_isShared_2094_ = v_isSharedCheck_2134_;
goto v_resetjp_2092_;
}
else
{
lean_dec(v_fst_2045_);
v___x_2093_ = lean_box(0);
v_isShared_2094_ = v_isSharedCheck_2134_;
goto v_resetjp_2092_;
}
v_resetjp_2092_:
{
lean_object* v_array_2095_; lean_object* v_start_2096_; lean_object* v_stop_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; lean_object* v___x_2101_; 
v_array_2095_ = lean_ctor_get(v_fst_2041_, 0);
v_start_2096_ = lean_ctor_get(v_fst_2041_, 1);
v_stop_2097_ = lean_ctor_get(v_fst_2041_, 2);
v___x_2098_ = lean_array_fget(v_array_2072_, v_start_2073_);
v___x_2099_ = lean_nat_add(v_start_2073_, v___x_2076_);
lean_dec(v_start_2073_);
if (v_isShared_2094_ == 0)
{
lean_ctor_set(v___x_2093_, 1, v___x_2099_);
v___x_2101_ = v___x_2093_;
goto v_reusejp_2100_;
}
else
{
lean_object* v_reuseFailAlloc_2133_; 
v_reuseFailAlloc_2133_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2133_, 0, v_array_2072_);
lean_ctor_set(v_reuseFailAlloc_2133_, 1, v___x_2099_);
lean_ctor_set(v_reuseFailAlloc_2133_, 2, v_stop_2074_);
v___x_2101_ = v_reuseFailAlloc_2133_;
goto v_reusejp_2100_;
}
v_reusejp_2100_:
{
uint8_t v___x_2102_; 
v___x_2102_ = lean_nat_dec_lt(v_start_2096_, v_stop_2097_);
if (v___x_2102_ == 0)
{
lean_object* v___x_2104_; 
lean_dec(v___x_2098_);
lean_dec(v___x_2075_);
lean_dec(v_next_2028_);
lean_dec(v_fst_2027_);
lean_dec(v___f_2026_);
lean_dec_ref(v_inst_2025_);
lean_dec_ref(v_inst_2024_);
lean_dec(v_onAlt_2023_);
lean_dec_ref(v_remaining_x27_2022_);
lean_dec(v_inst_2021_);
if (v_isShared_2048_ == 0)
{
lean_ctor_set(v___x_2047_, 1, v___x_2079_);
lean_ctor_set(v___x_2047_, 0, v___x_2101_);
v___x_2104_ = v___x_2047_;
goto v_reusejp_2103_;
}
else
{
lean_object* v_reuseFailAlloc_2113_; 
v_reuseFailAlloc_2113_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2113_, 0, v___x_2101_);
lean_ctor_set(v_reuseFailAlloc_2113_, 1, v___x_2079_);
v___x_2104_ = v_reuseFailAlloc_2113_;
goto v_reusejp_2103_;
}
v_reusejp_2103_:
{
lean_object* v___x_2106_; 
if (v_isShared_2044_ == 0)
{
lean_ctor_set(v___x_2043_, 1, v___x_2104_);
v___x_2106_ = v___x_2043_;
goto v_reusejp_2105_;
}
else
{
lean_object* v_reuseFailAlloc_2112_; 
v_reuseFailAlloc_2112_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2112_, 0, v_fst_2041_);
lean_ctor_set(v_reuseFailAlloc_2112_, 1, v___x_2104_);
v___x_2106_ = v_reuseFailAlloc_2112_;
goto v_reusejp_2105_;
}
v_reusejp_2105_:
{
lean_object* v___x_2108_; 
if (v_isShared_2040_ == 0)
{
lean_ctor_set(v___x_2039_, 1, v___x_2106_);
v___x_2108_ = v___x_2039_;
goto v_reusejp_2107_;
}
else
{
lean_object* v_reuseFailAlloc_2111_; 
v_reuseFailAlloc_2111_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2111_, 0, v_fst_2037_);
lean_ctor_set(v_reuseFailAlloc_2111_, 1, v___x_2106_);
v___x_2108_ = v_reuseFailAlloc_2111_;
goto v_reusejp_2107_;
}
v_reusejp_2107_:
{
lean_object* v___x_2109_; lean_object* v___x_2110_; 
v___x_2109_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2109_, 0, v___x_2108_);
v___x_2110_ = lean_apply_2(v_toPure_2016_, lean_box(0), v___x_2109_);
v___y_2054_ = v___x_2110_;
goto v___jp_2053_;
}
}
}
}
else
{
lean_object* v___x_2115_; uint8_t v_isShared_2116_; uint8_t v_isSharedCheck_2129_; 
lean_inc(v_stop_2097_);
lean_inc(v_start_2096_);
lean_inc_ref(v_array_2095_);
lean_del_object(v___x_2047_);
lean_del_object(v___x_2043_);
lean_del_object(v___x_2039_);
v_isSharedCheck_2129_ = !lean_is_exclusive(v_fst_2041_);
if (v_isSharedCheck_2129_ == 0)
{
lean_object* v_unused_2130_; lean_object* v_unused_2131_; lean_object* v_unused_2132_; 
v_unused_2130_ = lean_ctor_get(v_fst_2041_, 2);
lean_dec(v_unused_2130_);
v_unused_2131_ = lean_ctor_get(v_fst_2041_, 1);
lean_dec(v_unused_2131_);
v_unused_2132_ = lean_ctor_get(v_fst_2041_, 0);
lean_dec(v_unused_2132_);
v___x_2115_ = v_fst_2041_;
v_isShared_2116_ = v_isSharedCheck_2129_;
goto v_resetjp_2114_;
}
else
{
lean_dec(v_fst_2041_);
v___x_2115_ = lean_box(0);
v_isShared_2116_ = v_isSharedCheck_2129_;
goto v_resetjp_2114_;
}
v_resetjp_2114_:
{
lean_object* v___x_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; lean_object* v___f_2120_; lean_object* v___x_2121_; lean_object* v___x_2123_; 
v___x_2117_ = lean_array_fget_borrowed(v_array_2095_, v_start_2096_);
v___x_2118_ = lean_box(v___x_2019_);
v___x_2119_ = lean_box(v___x_2020_);
lean_inc_ref(v_inst_2025_);
lean_inc_ref(v_inst_2024_);
lean_inc(v___x_2117_);
lean_inc(v_toBind_2017_);
v___f_2120_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__27___boxed), 14, 12);
lean_closure_set(v___f_2120_, 0, v___x_2118_);
lean_closure_set(v___f_2120_, 1, v___x_2119_);
lean_closure_set(v___f_2120_, 2, v_inst_2021_);
lean_closure_set(v___f_2120_, 3, v_remaining_x27_2022_);
lean_closure_set(v___f_2120_, 4, v_onAlt_2023_);
lean_closure_set(v___f_2120_, 5, v_next_2028_);
lean_closure_set(v___f_2120_, 6, v_toBind_2017_);
lean_closure_set(v___f_2120_, 7, v___x_2117_);
lean_closure_set(v___f_2120_, 8, v_inst_2024_);
lean_closure_set(v___f_2120_, 9, v_inst_2025_);
lean_closure_set(v___f_2120_, 10, v___f_2026_);
lean_closure_set(v___f_2120_, 11, v_fst_2027_);
v___x_2121_ = lean_nat_add(v_start_2096_, v___x_2076_);
lean_dec(v_start_2096_);
if (v_isShared_2116_ == 0)
{
lean_ctor_set(v___x_2115_, 1, v___x_2121_);
v___x_2123_ = v___x_2115_;
goto v_reusejp_2122_;
}
else
{
lean_object* v_reuseFailAlloc_2128_; 
v_reuseFailAlloc_2128_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2128_, 0, v_array_2095_);
lean_ctor_set(v_reuseFailAlloc_2128_, 1, v___x_2121_);
lean_ctor_set(v_reuseFailAlloc_2128_, 2, v_stop_2097_);
v___x_2123_ = v_reuseFailAlloc_2128_;
goto v_reusejp_2122_;
}
v_reusejp_2122_:
{
lean_object* v___f_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; 
v___f_2124_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__28), 6, 5);
lean_closure_set(v___f_2124_, 0, v_fst_2037_);
lean_closure_set(v___f_2124_, 1, v___x_2101_);
lean_closure_set(v___f_2124_, 2, v___x_2079_);
lean_closure_set(v___f_2124_, 3, v___x_2123_);
lean_closure_set(v___f_2124_, 4, v_toPure_2016_);
v___x_2125_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2125_, 0, v___x_2098_);
v___x_2126_ = l_Lean_Meta_forallBoundedTelescope___redArg(v_inst_2024_, v_inst_2025_, v___x_2075_, v___x_2125_, v___f_2120_, v___x_2019_, v___x_2019_);
lean_inc(v_toBind_2017_);
v___x_2127_ = lean_apply_4(v_toBind_2017_, lean_box(0), lean_box(0), v___x_2126_, v___f_2124_);
v___y_2054_ = v___x_2127_;
goto v___jp_2053_;
}
}
}
}
}
}
}
}
}
v___jp_2053_:
{
lean_object* v___x_2055_; lean_object* v___x_2056_; 
lean_inc(v_toBind_2017_);
v___x_2055_ = lean_apply_4(v_toBind_2017_, lean_box(0), lean_box(0), v___y_2054_, v___f_2018_);
v___x_2056_ = lean_apply_4(v_toBind_2017_, lean_box(0), lean_box(0), v___x_2055_, v___f_2052_);
return v___x_2056_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__29___boxed(lean_object** _args){
lean_object* v___x_2149_ = _args[0];
lean_object* v_toPure_2150_ = _args[1];
lean_object* v_toBind_2151_ = _args[2];
lean_object* v___f_2152_ = _args[3];
lean_object* v___x_2153_ = _args[4];
lean_object* v___x_2154_ = _args[5];
lean_object* v_inst_2155_ = _args[6];
lean_object* v_remaining_x27_2156_ = _args[7];
lean_object* v_onAlt_2157_ = _args[8];
lean_object* v_inst_2158_ = _args[9];
lean_object* v_inst_2159_ = _args[10];
lean_object* v___f_2160_ = _args[11];
lean_object* v_fst_2161_ = _args[12];
lean_object* v_next_2162_ = _args[13];
lean_object* v_acc_2163_ = _args[14];
lean_object* v_h_2164_ = _args[15];
lean_object* v_G_2165_ = _args[16];
_start:
{
uint8_t v___x_13217__boxed_2166_; uint8_t v___x_13218__boxed_2167_; lean_object* v_res_2168_; 
v___x_13217__boxed_2166_ = lean_unbox(v___x_2153_);
v___x_13218__boxed_2167_ = lean_unbox(v___x_2154_);
v_res_2168_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__29(v___x_2149_, v_toPure_2150_, v_toBind_2151_, v___f_2152_, v___x_13217__boxed_2166_, v___x_13218__boxed_2167_, v_inst_2155_, v_remaining_x27_2156_, v_onAlt_2157_, v_inst_2158_, v_inst_2159_, v___f_2160_, v_fst_2161_, v_next_2162_, v_acc_2163_, v_h_2164_, v_G_2165_);
lean_dec(v___x_2149_);
return v_res_2168_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__30(lean_object* v_matcherApp_2169_, lean_object* v_alts_2170_, lean_object* v___x_2171_, lean_object* v___x_2172_, lean_object* v_remaining_x27_2173_, lean_object* v___f_2174_, lean_object* v_toBind_2175_, lean_object* v___f_2176_, lean_object* v_altTypes_2177_){
_start:
{
lean_object* v___x_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; lean_object* v___x_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; lean_object* v___x_2187_; lean_object* v___x_2188_; 
v___x_2178_ = l_Lean_Meta_MatcherApp_altNumParams(v_matcherApp_2169_);
v___x_2179_ = lean_array_get_size(v___x_2178_);
v___x_2180_ = lean_array_get_size(v_altTypes_2177_);
lean_inc_n(v___x_2171_, 3);
v___x_2181_ = l_Array_toSubarray___redArg(v_alts_2170_, v___x_2171_, v___x_2172_);
v___x_2182_ = l_Array_toSubarray___redArg(v___x_2178_, v___x_2171_, v___x_2179_);
v___x_2183_ = l_Array_toSubarray___redArg(v_altTypes_2177_, v___x_2171_, v___x_2180_);
v___x_2184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2184_, 0, v___x_2182_);
lean_ctor_set(v___x_2184_, 1, v___x_2183_);
v___x_2185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2185_, 0, v___x_2181_);
lean_ctor_set(v___x_2185_, 1, v___x_2184_);
v___x_2186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2186_, 0, v_remaining_x27_2173_);
lean_ctor_set(v___x_2186_, 1, v___x_2185_);
v___x_2187_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_2174_, v___x_2171_, v___x_2186_, lean_box(0));
v___x_2188_ = lean_apply_4(v_toBind_2175_, lean_box(0), lean_box(0), v___x_2187_, v___f_2176_);
return v___x_2188_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__31(lean_object* v_alts_2189_, lean_object* v_toPure_2190_, lean_object* v_toBind_2191_, lean_object* v___f_2192_, uint8_t v___x_2193_, uint8_t v___x_2194_, lean_object* v_inst_2195_, lean_object* v_remaining_x27_2196_, lean_object* v_onAlt_2197_, lean_object* v_inst_2198_, lean_object* v_inst_2199_, lean_object* v___f_2200_, lean_object* v_fst_2201_, lean_object* v_matcherApp_2202_, lean_object* v___x_2203_, lean_object* v___f_2204_, lean_object* v_aux_2205_, lean_object* v_____r_2206_){
_start:
{
lean_object* v___x_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___f_2210_; lean_object* v___f_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; 
v___x_2207_ = lean_array_get_size(v_alts_2189_);
v___x_2208_ = lean_box(v___x_2193_);
v___x_2209_ = lean_box(v___x_2194_);
lean_inc_ref(v_remaining_x27_2196_);
lean_inc(v_inst_2195_);
lean_inc_n(v_toBind_2191_, 2);
v___f_2210_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__29___boxed), 17, 13);
lean_closure_set(v___f_2210_, 0, v___x_2207_);
lean_closure_set(v___f_2210_, 1, v_toPure_2190_);
lean_closure_set(v___f_2210_, 2, v_toBind_2191_);
lean_closure_set(v___f_2210_, 3, v___f_2192_);
lean_closure_set(v___f_2210_, 4, v___x_2208_);
lean_closure_set(v___f_2210_, 5, v___x_2209_);
lean_closure_set(v___f_2210_, 6, v_inst_2195_);
lean_closure_set(v___f_2210_, 7, v_remaining_x27_2196_);
lean_closure_set(v___f_2210_, 8, v_onAlt_2197_);
lean_closure_set(v___f_2210_, 9, v_inst_2198_);
lean_closure_set(v___f_2210_, 10, v_inst_2199_);
lean_closure_set(v___f_2210_, 11, v___f_2200_);
lean_closure_set(v___f_2210_, 12, v_fst_2201_);
v___f_2211_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__30), 9, 8);
lean_closure_set(v___f_2211_, 0, v_matcherApp_2202_);
lean_closure_set(v___f_2211_, 1, v_alts_2189_);
lean_closure_set(v___f_2211_, 2, v___x_2203_);
lean_closure_set(v___f_2211_, 3, v___x_2207_);
lean_closure_set(v___f_2211_, 4, v_remaining_x27_2196_);
lean_closure_set(v___f_2211_, 5, v___f_2210_);
lean_closure_set(v___f_2211_, 6, v_toBind_2191_);
lean_closure_set(v___f_2211_, 7, v___f_2204_);
v___x_2212_ = lean_alloc_closure((void*)(l_Lean_Meta_inferArgumentTypesN___boxed), 7, 2);
lean_closure_set(v___x_2212_, 0, v___x_2207_);
lean_closure_set(v___x_2212_, 1, v_aux_2205_);
v___x_2213_ = lean_apply_2(v_inst_2195_, lean_box(0), v___x_2212_);
v___x_2214_ = lean_apply_4(v_toBind_2191_, lean_box(0), lean_box(0), v___x_2213_, v___f_2211_);
return v___x_2214_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__31___boxed(lean_object** _args){
lean_object* v_alts_2215_ = _args[0];
lean_object* v_toPure_2216_ = _args[1];
lean_object* v_toBind_2217_ = _args[2];
lean_object* v___f_2218_ = _args[3];
lean_object* v___x_2219_ = _args[4];
lean_object* v___x_2220_ = _args[5];
lean_object* v_inst_2221_ = _args[6];
lean_object* v_remaining_x27_2222_ = _args[7];
lean_object* v_onAlt_2223_ = _args[8];
lean_object* v_inst_2224_ = _args[9];
lean_object* v_inst_2225_ = _args[10];
lean_object* v___f_2226_ = _args[11];
lean_object* v_fst_2227_ = _args[12];
lean_object* v_matcherApp_2228_ = _args[13];
lean_object* v___x_2229_ = _args[14];
lean_object* v___f_2230_ = _args[15];
lean_object* v_aux_2231_ = _args[16];
lean_object* v_____r_2232_ = _args[17];
_start:
{
uint8_t v___x_13474__boxed_2233_; uint8_t v___x_13475__boxed_2234_; lean_object* v_res_2235_; 
v___x_13474__boxed_2233_ = lean_unbox(v___x_2219_);
v___x_13475__boxed_2234_ = lean_unbox(v___x_2220_);
v_res_2235_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__31(v_alts_2215_, v_toPure_2216_, v_toBind_2217_, v___f_2218_, v___x_13474__boxed_2233_, v___x_13475__boxed_2234_, v_inst_2221_, v_remaining_x27_2222_, v_onAlt_2223_, v_inst_2224_, v_inst_2225_, v___f_2226_, v_fst_2227_, v_matcherApp_2228_, v___x_2229_, v___f_2230_, v_aux_2231_, v_____r_2232_);
return v_res_2235_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__32(lean_object* v___x_2236_, lean_object* v_e_2237_){
_start:
{
lean_object* v___x_2238_; lean_object* v___x_2239_; 
v___x_2238_ = l_Lean_indentD(v_e_2237_);
v___x_2239_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2239_, 0, v___x_2236_);
lean_ctor_set(v___x_2239_, 1, v___x_2238_);
return v___x_2239_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_transform___redArg___lam__33(lean_object* v___x_2240_, lean_object* v___f_2241_, lean_object* v_runInBase_2242_, lean_object* v___y_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_){
_start:
{
lean_object* v___x_2248_; 
v___x_2248_ = lean_apply_2(v_runInBase_2242_, lean_box(0), v___x_2240_);
return l_Lean_Meta_mapErrorImp___redArg(v___x_2248_, v___f_2241_, v___y_2243_, v___y_2244_, v___y_2245_, v___y_2246_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__33___boxed(lean_object* v___x_2251_, lean_object* v___f_2252_, lean_object* v_runInBase_2253_, lean_object* v___y_2254_, lean_object* v___y_2255_, lean_object* v___y_2256_, lean_object* v___y_2257_, lean_object* v___y_2258_){
_start:
{
lean_object* v_res_2259_; 
{
struct lean_results_1 _res = l_Lean_Meta_MatcherApp_transform___redArg___lam__33(v___x_2251_, v___f_2252_, v_runInBase_2253_, v___y_2254_, v___y_2255_, v___y_2256_, v___y_2257_);
v_res_2259_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2259_, 0, _res.v0);
}
lean_dec(v___y_2257_);
lean_dec_ref(v___y_2256_);
lean_dec(v___y_2255_);
lean_dec_ref(v___y_2254_);
return v_res_2259_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__35(lean_object* v_toPure_2260_, lean_object* v_next_2261_, lean_object* v_G_2262_, lean_object* v_____do__lift_2263_){
_start:
{
if (lean_ptr_tag(v_____do__lift_2263_) == 0)
{
lean_object* v_a_2264_; lean_object* v___x_2265_; 
lean_dec(v_G_2262_);
v_a_2264_ = lean_ctor_get(v_____do__lift_2263_, 0);
lean_inc(v_a_2264_);
lean_dec_ref_known(v_____do__lift_2263_, 1);
v___x_2265_ = lean_apply_2(v_toPure_2260_, lean_box(0), v_a_2264_);
return v___x_2265_;
}
else
{
lean_object* v_a_2266_; lean_object* v___x_2267_; lean_object* v___x_2268_; lean_object* v___x_2269_; 
lean_dec(v_toPure_2260_);
v_a_2266_ = lean_ctor_get(v_____do__lift_2263_, 0);
lean_inc(v_a_2266_);
lean_dec_ref_known(v_____do__lift_2263_, 1);
v___x_2267_ = lean_unsigned_to_nat(1u);
v___x_2268_ = lean_nat_add(v_next_2261_, v___x_2267_);
v___x_2269_ = lean_apply_4(v_G_2262_, v___x_2268_, v_a_2266_, lean_box(0), lean_box(0));
return v___x_2269_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__35___boxed(lean_object* v_toPure_2270_, lean_object* v_next_2271_, lean_object* v_G_2272_, lean_object* v_____do__lift_2273_){
_start:
{
lean_object* v_res_2274_; 
v_res_2274_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__35(v_toPure_2270_, v_next_2271_, v_G_2272_, v_____do__lift_2273_);
lean_dec(v_next_2271_);
return v_res_2274_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__5(void){
_start:
{
lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; 
v___x_2283_ = lean_box(0);
v___x_2284_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__4));
v___x_2285_ = l_Lean_mkConst(v___x_2284_, v___x_2283_);
return v___x_2285_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__6(void){
_start:
{
lean_object* v___x_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; 
v___x_2286_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__5, &l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__5_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__5);
v___x_2287_ = lean_unsigned_to_nat(2u);
v___x_2288_ = lean_mk_empty_array_with_capacity(v___x_2287_);
v___x_2289_ = lean_array_push(v___x_2288_, v___x_2286_);
return v___x_2289_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__34(lean_object* v___x_2290_, lean_object* v_toPure_2291_, lean_object* v_inst_2292_, lean_object* v_alt_x27_2293_){
_start:
{
uint8_t v_hasUnitThunk_2294_; 
v_hasUnitThunk_2294_ = lean_ctor_get_uint8(v___x_2290_, sizeof(void*)*2);
if (v_hasUnitThunk_2294_ == 0)
{
lean_object* v___x_2295_; 
lean_dec(v_inst_2292_);
v___x_2295_ = lean_apply_2(v_toPure_2291_, lean_box(0), v_alt_x27_2293_);
return v___x_2295_;
}
else
{
lean_object* v___x_2296_; lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; 
lean_dec(v_toPure_2291_);
v___x_2296_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__2));
v___x_2297_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__6, &l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__6_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__6);
v___x_2298_ = lean_array_push(v___x_2297_, v_alt_x27_2293_);
v___x_2299_ = lean_alloc_closure((void*)(l_Lean_Meta_mkAppM___boxed), 7, 2);
lean_closure_set(v___x_2299_, 0, v___x_2296_);
lean_closure_set(v___x_2299_, 1, v___x_2298_);
v___x_2300_ = lean_apply_2(v_inst_2292_, lean_box(0), v___x_2299_);
return v___x_2300_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__34___boxed(lean_object* v___x_2301_, lean_object* v_toPure_2302_, lean_object* v_inst_2303_, lean_object* v_alt_x27_2304_){
_start:
{
lean_object* v_res_2305_; 
v_res_2305_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__34(v___x_2301_, v_toPure_2302_, v_inst_2303_, v_alt_x27_2304_);
lean_dec_ref(v___x_2301_);
return v_res_2305_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__36(lean_object* v_ys_2306_, lean_object* v_ys2_2307_, lean_object* v_ys3_2308_, lean_object* v_ys4_2309_, uint8_t v___x_2310_, uint8_t v_useSplitter_2311_, lean_object* v_inst_2312_, lean_object* v_alt_x27_2313_){
_start:
{
lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v___x_2316_; uint8_t v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; lean_object* v___x_2324_; 
v___x_2314_ = l_Array_append___redArg(v_ys_2306_, v_ys2_2307_);
v___x_2315_ = l_Array_append___redArg(v___x_2314_, v_ys3_2308_);
v___x_2316_ = l_Array_append___redArg(v___x_2315_, v_ys4_2309_);
v___x_2317_ = 1;
v___x_2318_ = lean_box(v___x_2310_);
v___x_2319_ = lean_box(v_useSplitter_2311_);
v___x_2320_ = lean_box(v___x_2310_);
v___x_2321_ = lean_box(v_useSplitter_2311_);
v___x_2322_ = lean_box(v___x_2317_);
v___x_2323_ = lean_alloc_closure((void*)(l_Lean_Meta_mkLambdaFVars___boxed), 12, 7);
lean_closure_set(v___x_2323_, 0, v___x_2316_);
lean_closure_set(v___x_2323_, 1, v_alt_x27_2313_);
lean_closure_set(v___x_2323_, 2, v___x_2318_);
lean_closure_set(v___x_2323_, 3, v___x_2319_);
lean_closure_set(v___x_2323_, 4, v___x_2320_);
lean_closure_set(v___x_2323_, 5, v___x_2321_);
lean_closure_set(v___x_2323_, 6, v___x_2322_);
v___x_2324_ = lean_apply_2(v_inst_2312_, lean_box(0), v___x_2323_);
return v___x_2324_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__36___boxed(lean_object* v_ys_2325_, lean_object* v_ys2_2326_, lean_object* v_ys3_2327_, lean_object* v_ys4_2328_, lean_object* v___x_2329_, lean_object* v_useSplitter_2330_, lean_object* v_inst_2331_, lean_object* v_alt_x27_2332_){
_start:
{
uint8_t v___x_13632__boxed_2333_; uint8_t v_useSplitter_boxed_2334_; lean_object* v_res_2335_; 
v___x_13632__boxed_2333_ = lean_unbox(v___x_2329_);
v_useSplitter_boxed_2334_ = lean_unbox(v_useSplitter_2330_);
v_res_2335_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__36(v_ys_2325_, v_ys2_2326_, v_ys3_2327_, v_ys4_2328_, v___x_13632__boxed_2333_, v_useSplitter_boxed_2334_, v_inst_2331_, v_alt_x27_2332_);
lean_dec_ref(v_ys4_2328_);
lean_dec_ref(v_ys3_2327_);
lean_dec_ref(v_ys2_2326_);
return v_res_2335_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__37(lean_object* v_args_2336_, lean_object* v_ys_2337_, lean_object* v_ys2_2338_, lean_object* v_ys3_2339_, lean_object* v_ys4_2340_, lean_object* v_onAlt_2341_, lean_object* v_next_2342_, lean_object* v_altType_2343_, lean_object* v_toBind_2344_, lean_object* v___f_2345_, lean_object* v_alt_2346_){
_start:
{
lean_object* v___x_2347_; lean_object* v___x_2348_; lean_object* v___x_2349_; 
v___x_2347_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2347_, 0, v_args_2336_);
lean_ctor_set(v___x_2347_, 1, v_ys_2337_);
lean_ctor_set(v___x_2347_, 2, v_ys2_2338_);
lean_ctor_set(v___x_2347_, 3, v_ys3_2339_);
lean_ctor_set(v___x_2347_, 4, v_ys4_2340_);
v___x_2348_ = lean_apply_4(v_onAlt_2341_, v_next_2342_, v_altType_2343_, v___x_2347_, v_alt_2346_);
v___x_2349_ = lean_apply_4(v_toBind_2344_, lean_box(0), lean_box(0), v___x_2348_, v___f_2345_);
return v___x_2349_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__38(lean_object* v_toMonadExceptOf_2350_, lean_object* v_ys_2351_, lean_object* v_ys2_2352_, lean_object* v_ys3_2353_, uint8_t v___x_2354_, uint8_t v_useSplitter_2355_, lean_object* v_inst_2356_, lean_object* v_args_2357_, lean_object* v_onAlt_2358_, lean_object* v_next_2359_, lean_object* v_toBind_2360_, lean_object* v___x_2361_, lean_object* v___f_2362_, lean_object* v_ys4_2363_, lean_object* v_altType_2364_){
_start:
{
lean_object* v_tryCatch_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___f_2368_; lean_object* v___f_2369_; lean_object* v___x_2370_; lean_object* v___x_2371_; lean_object* v___x_2372_; lean_object* v___x_2373_; lean_object* v___x_2374_; 
v_tryCatch_2365_ = lean_ctor_get(v_toMonadExceptOf_2350_, 1);
lean_inc(v_tryCatch_2365_);
lean_dec_ref(v_toMonadExceptOf_2350_);
v___x_2366_ = lean_box(v___x_2354_);
v___x_2367_ = lean_box(v_useSplitter_2355_);
lean_inc(v_inst_2356_);
lean_inc_ref(v_ys4_2363_);
lean_inc_ref_n(v_ys3_2353_, 2);
lean_inc_ref(v_ys2_2352_);
lean_inc_ref(v_ys_2351_);
v___f_2368_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__36___boxed), 8, 7);
lean_closure_set(v___f_2368_, 0, v_ys_2351_);
lean_closure_set(v___f_2368_, 1, v_ys2_2352_);
lean_closure_set(v___f_2368_, 2, v_ys3_2353_);
lean_closure_set(v___f_2368_, 3, v_ys4_2363_);
lean_closure_set(v___f_2368_, 4, v___x_2366_);
lean_closure_set(v___f_2368_, 5, v___x_2367_);
lean_closure_set(v___f_2368_, 6, v_inst_2356_);
lean_inc(v_toBind_2360_);
lean_inc_ref(v_args_2357_);
v___f_2369_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__37), 11, 10);
lean_closure_set(v___f_2369_, 0, v_args_2357_);
lean_closure_set(v___f_2369_, 1, v_ys_2351_);
lean_closure_set(v___f_2369_, 2, v_ys2_2352_);
lean_closure_set(v___f_2369_, 3, v_ys3_2353_);
lean_closure_set(v___f_2369_, 4, v_ys4_2363_);
lean_closure_set(v___f_2369_, 5, v_onAlt_2358_);
lean_closure_set(v___f_2369_, 6, v_next_2359_);
lean_closure_set(v___f_2369_, 7, v_altType_2364_);
lean_closure_set(v___f_2369_, 8, v_toBind_2360_);
lean_closure_set(v___f_2369_, 9, v___f_2368_);
v___x_2370_ = l_Array_append___redArg(v_args_2357_, v_ys3_2353_);
lean_dec_ref(v_ys3_2353_);
v___x_2371_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateLambda___boxed), 7, 2);
lean_closure_set(v___x_2371_, 0, v___x_2361_);
lean_closure_set(v___x_2371_, 1, v___x_2370_);
v___x_2372_ = lean_apply_2(v_inst_2356_, lean_box(0), v___x_2371_);
v___x_2373_ = lean_apply_3(v_tryCatch_2365_, lean_box(0), v___x_2372_, v___f_2362_);
v___x_2374_ = lean_apply_4(v_toBind_2360_, lean_box(0), lean_box(0), v___x_2373_, v___f_2369_);
return v___x_2374_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__38___boxed(lean_object* v_toMonadExceptOf_2375_, lean_object* v_ys_2376_, lean_object* v_ys2_2377_, lean_object* v_ys3_2378_, lean_object* v___x_2379_, lean_object* v_useSplitter_2380_, lean_object* v_inst_2381_, lean_object* v_args_2382_, lean_object* v_onAlt_2383_, lean_object* v_next_2384_, lean_object* v_toBind_2385_, lean_object* v___x_2386_, lean_object* v___f_2387_, lean_object* v_ys4_2388_, lean_object* v_altType_2389_){
_start:
{
uint8_t v___x_13668__boxed_2390_; uint8_t v_useSplitter_boxed_2391_; lean_object* v_res_2392_; 
v___x_13668__boxed_2390_ = lean_unbox(v___x_2379_);
v_useSplitter_boxed_2391_ = lean_unbox(v_useSplitter_2380_);
v_res_2392_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__38(v_toMonadExceptOf_2375_, v_ys_2376_, v_ys2_2377_, v_ys3_2378_, v___x_13668__boxed_2390_, v_useSplitter_boxed_2391_, v_inst_2381_, v_args_2382_, v_onAlt_2383_, v_next_2384_, v_toBind_2385_, v___x_2386_, v___f_2387_, v_ys4_2388_, v_altType_2389_);
return v_res_2392_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__39(lean_object* v_toMonadExceptOf_2393_, lean_object* v_ys_2394_, lean_object* v_ys2_2395_, uint8_t v___x_2396_, uint8_t v_useSplitter_2397_, lean_object* v_inst_2398_, lean_object* v_args_2399_, lean_object* v_onAlt_2400_, lean_object* v_next_2401_, lean_object* v_toBind_2402_, lean_object* v___x_2403_, lean_object* v___f_2404_, lean_object* v_fst_2405_, lean_object* v_inst_2406_, lean_object* v_inst_2407_, lean_object* v_ys3_2408_, lean_object* v_altType_2409_){
_start:
{
lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___f_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; 
v___x_2410_ = lean_box(v___x_2396_);
v___x_2411_ = lean_box(v_useSplitter_2397_);
v___f_2412_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__38___boxed), 15, 13);
lean_closure_set(v___f_2412_, 0, v_toMonadExceptOf_2393_);
lean_closure_set(v___f_2412_, 1, v_ys_2394_);
lean_closure_set(v___f_2412_, 2, v_ys2_2395_);
lean_closure_set(v___f_2412_, 3, v_ys3_2408_);
lean_closure_set(v___f_2412_, 4, v___x_2410_);
lean_closure_set(v___f_2412_, 5, v___x_2411_);
lean_closure_set(v___f_2412_, 6, v_inst_2398_);
lean_closure_set(v___f_2412_, 7, v_args_2399_);
lean_closure_set(v___f_2412_, 8, v_onAlt_2400_);
lean_closure_set(v___f_2412_, 9, v_next_2401_);
lean_closure_set(v___f_2412_, 10, v_toBind_2402_);
lean_closure_set(v___f_2412_, 11, v___x_2403_);
lean_closure_set(v___f_2412_, 12, v___f_2404_);
v___x_2413_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2413_, 0, v_fst_2405_);
v___x_2414_ = l_Lean_Meta_forallBoundedTelescope___redArg(v_inst_2406_, v_inst_2407_, v_altType_2409_, v___x_2413_, v___f_2412_, v___x_2396_, v___x_2396_);
return v___x_2414_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__39___boxed(lean_object** _args){
lean_object* v_toMonadExceptOf_2415_ = _args[0];
lean_object* v_ys_2416_ = _args[1];
lean_object* v_ys2_2417_ = _args[2];
lean_object* v___x_2418_ = _args[3];
lean_object* v_useSplitter_2419_ = _args[4];
lean_object* v_inst_2420_ = _args[5];
lean_object* v_args_2421_ = _args[6];
lean_object* v_onAlt_2422_ = _args[7];
lean_object* v_next_2423_ = _args[8];
lean_object* v_toBind_2424_ = _args[9];
lean_object* v___x_2425_ = _args[10];
lean_object* v___f_2426_ = _args[11];
lean_object* v_fst_2427_ = _args[12];
lean_object* v_inst_2428_ = _args[13];
lean_object* v_inst_2429_ = _args[14];
lean_object* v_ys3_2430_ = _args[15];
lean_object* v_altType_2431_ = _args[16];
_start:
{
uint8_t v___x_13698__boxed_2432_; uint8_t v_useSplitter_boxed_2433_; lean_object* v_res_2434_; 
v___x_13698__boxed_2432_ = lean_unbox(v___x_2418_);
v_useSplitter_boxed_2433_ = lean_unbox(v_useSplitter_2419_);
v_res_2434_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__39(v_toMonadExceptOf_2415_, v_ys_2416_, v_ys2_2417_, v___x_13698__boxed_2432_, v_useSplitter_boxed_2433_, v_inst_2420_, v_args_2421_, v_onAlt_2422_, v_next_2423_, v_toBind_2424_, v___x_2425_, v___f_2426_, v_fst_2427_, v_inst_2428_, v_inst_2429_, v_ys3_2430_, v_altType_2431_);
return v_res_2434_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__40(lean_object* v_toMonadExceptOf_2435_, lean_object* v_ys_2436_, uint8_t v___x_2437_, uint8_t v_useSplitter_2438_, lean_object* v_inst_2439_, lean_object* v_args_2440_, lean_object* v_onAlt_2441_, lean_object* v_next_2442_, lean_object* v_toBind_2443_, lean_object* v___x_2444_, lean_object* v___f_2445_, lean_object* v_fst_2446_, lean_object* v_inst_2447_, lean_object* v_inst_2448_, lean_object* v_numDiscrEqs_2449_, lean_object* v_ys2_2450_, lean_object* v_altType_2451_){
_start:
{
lean_object* v___x_2452_; lean_object* v___x_2453_; lean_object* v___f_2454_; lean_object* v___x_2455_; lean_object* v___x_2456_; 
v___x_2452_ = lean_box(v___x_2437_);
v___x_2453_ = lean_box(v_useSplitter_2438_);
lean_inc_ref(v_inst_2448_);
lean_inc_ref(v_inst_2447_);
v___f_2454_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__39___boxed), 17, 15);
lean_closure_set(v___f_2454_, 0, v_toMonadExceptOf_2435_);
lean_closure_set(v___f_2454_, 1, v_ys_2436_);
lean_closure_set(v___f_2454_, 2, v_ys2_2450_);
lean_closure_set(v___f_2454_, 3, v___x_2452_);
lean_closure_set(v___f_2454_, 4, v___x_2453_);
lean_closure_set(v___f_2454_, 5, v_inst_2439_);
lean_closure_set(v___f_2454_, 6, v_args_2440_);
lean_closure_set(v___f_2454_, 7, v_onAlt_2441_);
lean_closure_set(v___f_2454_, 8, v_next_2442_);
lean_closure_set(v___f_2454_, 9, v_toBind_2443_);
lean_closure_set(v___f_2454_, 10, v___x_2444_);
lean_closure_set(v___f_2454_, 11, v___f_2445_);
lean_closure_set(v___f_2454_, 12, v_fst_2446_);
lean_closure_set(v___f_2454_, 13, v_inst_2447_);
lean_closure_set(v___f_2454_, 14, v_inst_2448_);
v___x_2455_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2455_, 0, v_numDiscrEqs_2449_);
v___x_2456_ = l_Lean_Meta_forallBoundedTelescope___redArg(v_inst_2447_, v_inst_2448_, v_altType_2451_, v___x_2455_, v___f_2454_, v___x_2437_, v___x_2437_);
return v___x_2456_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__40___boxed(lean_object** _args){
lean_object* v_toMonadExceptOf_2457_ = _args[0];
lean_object* v_ys_2458_ = _args[1];
lean_object* v___x_2459_ = _args[2];
lean_object* v_useSplitter_2460_ = _args[3];
lean_object* v_inst_2461_ = _args[4];
lean_object* v_args_2462_ = _args[5];
lean_object* v_onAlt_2463_ = _args[6];
lean_object* v_next_2464_ = _args[7];
lean_object* v_toBind_2465_ = _args[8];
lean_object* v___x_2466_ = _args[9];
lean_object* v___f_2467_ = _args[10];
lean_object* v_fst_2468_ = _args[11];
lean_object* v_inst_2469_ = _args[12];
lean_object* v_inst_2470_ = _args[13];
lean_object* v_numDiscrEqs_2471_ = _args[14];
lean_object* v_ys2_2472_ = _args[15];
lean_object* v_altType_2473_ = _args[16];
_start:
{
uint8_t v___x_13726__boxed_2474_; uint8_t v_useSplitter_boxed_2475_; lean_object* v_res_2476_; 
v___x_13726__boxed_2474_ = lean_unbox(v___x_2459_);
v_useSplitter_boxed_2475_ = lean_unbox(v_useSplitter_2460_);
v_res_2476_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__40(v_toMonadExceptOf_2457_, v_ys_2458_, v___x_13726__boxed_2474_, v_useSplitter_boxed_2475_, v_inst_2461_, v_args_2462_, v_onAlt_2463_, v_next_2464_, v_toBind_2465_, v___x_2466_, v___f_2467_, v_fst_2468_, v_inst_2469_, v_inst_2470_, v_numDiscrEqs_2471_, v_ys2_2472_, v_altType_2473_);
return v_res_2476_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__41(lean_object* v_numOverlaps_2477_, lean_object* v_inst_2478_, lean_object* v_inst_2479_, lean_object* v___f_2480_, uint8_t v___x_2481_, lean_object* v_toBind_2482_, lean_object* v___f_2483_, lean_object* v_altType_2484_){
_start:
{
lean_object* v___x_2485_; lean_object* v___x_2486_; lean_object* v___x_2487_; 
v___x_2485_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2485_, 0, v_numOverlaps_2477_);
v___x_2486_ = l_Lean_Meta_forallBoundedTelescope___redArg(v_inst_2478_, v_inst_2479_, v_altType_2484_, v___x_2485_, v___f_2480_, v___x_2481_, v___x_2481_);
v___x_2487_ = lean_apply_4(v_toBind_2482_, lean_box(0), lean_box(0), v___x_2486_, v___f_2483_);
return v___x_2487_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__41___boxed(lean_object* v_numOverlaps_2488_, lean_object* v_inst_2489_, lean_object* v_inst_2490_, lean_object* v___f_2491_, lean_object* v___x_2492_, lean_object* v_toBind_2493_, lean_object* v___f_2494_, lean_object* v_altType_2495_){
_start:
{
uint8_t v___x_13757__boxed_2496_; lean_object* v_res_2497_; 
v___x_13757__boxed_2496_ = lean_unbox(v___x_2492_);
v_res_2497_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__41(v_numOverlaps_2488_, v_inst_2489_, v_inst_2490_, v___f_2491_, v___x_13757__boxed_2496_, v_toBind_2493_, v___f_2494_, v_altType_2495_);
return v_res_2497_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__42(lean_object* v___f_2498_, lean_object* v_altType_2499_){
_start:
{
lean_object* v___x_2500_; 
v___x_2500_ = lean_apply_1(v___f_2498_, v_altType_2499_);
return v___x_2500_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__2(void){
_start:
{
lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; 
v___x_2505_ = lean_box(0);
v___x_2506_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__1));
v___x_2507_ = l_Lean_mkConst(v___x_2506_, v___x_2505_);
return v___x_2507_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__44(uint8_t v_hasUnitThunk_2508_, lean_object* v_toPure_2509_, lean_object* v_toBind_2510_, lean_object* v___f_2511_, lean_object* v___x_2512_, lean_object* v_inst_2513_, lean_object* v___f_2514_, lean_object* v_altType_2515_){
_start:
{
if (v_hasUnitThunk_2508_ == 0)
{
lean_object* v___x_2516_; lean_object* v___x_2517_; 
lean_dec(v___f_2514_);
lean_dec(v_inst_2513_);
v___x_2516_ = lean_apply_2(v_toPure_2509_, lean_box(0), v_altType_2515_);
v___x_2517_ = lean_apply_4(v_toBind_2510_, lean_box(0), lean_box(0), v___x_2516_, v___f_2511_);
return v___x_2517_;
}
else
{
lean_object* v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; 
lean_dec(v___f_2511_);
lean_dec(v_toPure_2509_);
v___x_2518_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__2, &l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__2_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__2);
v___x_2519_ = lean_mk_empty_array_with_capacity(v___x_2512_);
v___x_2520_ = lean_array_push(v___x_2519_, v___x_2518_);
v___x_2521_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateForall___boxed), 7, 2);
lean_closure_set(v___x_2521_, 0, v_altType_2515_);
lean_closure_set(v___x_2521_, 1, v___x_2520_);
v___x_2522_ = lean_apply_2(v_inst_2513_, lean_box(0), v___x_2521_);
v___x_2523_ = lean_apply_4(v_toBind_2510_, lean_box(0), lean_box(0), v___x_2522_, v___f_2514_);
return v___x_2523_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__44___boxed(lean_object* v_hasUnitThunk_2524_, lean_object* v_toPure_2525_, lean_object* v_toBind_2526_, lean_object* v___f_2527_, lean_object* v___x_2528_, lean_object* v_inst_2529_, lean_object* v___f_2530_, lean_object* v_altType_2531_){
_start:
{
uint8_t v_hasUnitThunk_boxed_2532_; lean_object* v_res_2533_; 
v_hasUnitThunk_boxed_2532_ = lean_unbox(v_hasUnitThunk_2524_);
v_res_2533_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__44(v_hasUnitThunk_boxed_2532_, v_toPure_2525_, v_toBind_2526_, v___f_2527_, v___x_2528_, v_inst_2529_, v___f_2530_, v_altType_2531_);
lean_dec(v___x_2528_);
return v_res_2533_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__3(void){
_start:
{
lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; 
v___x_2537_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__2));
v___x_2538_ = lean_unsigned_to_nat(8u);
v___x_2539_ = lean_unsigned_to_nat(365u);
v___x_2540_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__1));
v___x_2541_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__0));
v___x_2542_ = l_mkPanicMessageWithDecl(v___x_2541_, v___x_2540_, v___x_2539_, v___x_2538_, v___x_2537_);
return v___x_2542_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__43(lean_object* v___x_2543_, lean_object* v___x_2544_, lean_object* v_toMonadExceptOf_2545_, uint8_t v___x_2546_, uint8_t v_useSplitter_2547_, lean_object* v_inst_2548_, lean_object* v_onAlt_2549_, lean_object* v_next_2550_, lean_object* v_toBind_2551_, lean_object* v___x_2552_, lean_object* v___f_2553_, lean_object* v_fst_2554_, lean_object* v_inst_2555_, lean_object* v_inst_2556_, lean_object* v_numDiscrEqs_2557_, lean_object* v___f_2558_, lean_object* v_toPure_2559_, lean_object* v___x_2560_, lean_object* v___x_2561_, lean_object* v_ys_2562_, lean_object* v_args_2563_){
_start:
{
lean_object* v_numFields_2564_; lean_object* v_numOverlaps_2565_; uint8_t v_hasUnitThunk_2566_; lean_object* v___x_2567_; uint8_t v___x_2568_; 
v_numFields_2564_ = lean_ctor_get(v___x_2543_, 0);
lean_inc(v_numFields_2564_);
v_numOverlaps_2565_ = lean_ctor_get(v___x_2543_, 1);
lean_inc(v_numOverlaps_2565_);
v_hasUnitThunk_2566_ = lean_ctor_get_uint8(v___x_2543_, sizeof(void*)*2);
lean_dec_ref(v___x_2543_);
v___x_2567_ = lean_array_get_size(v_ys_2562_);
v___x_2568_ = lean_nat_dec_eq(v___x_2567_, v_numFields_2564_);
lean_dec(v_numFields_2564_);
if (v___x_2568_ == 0)
{
lean_object* v___x_2569_; lean_object* v___x_2570_; 
lean_dec(v_numOverlaps_2565_);
lean_dec_ref(v_args_2563_);
lean_dec_ref(v_ys_2562_);
lean_dec_ref(v___x_2561_);
lean_dec(v___x_2560_);
lean_dec(v_toPure_2559_);
lean_dec(v___f_2558_);
lean_dec(v_numDiscrEqs_2557_);
lean_dec_ref(v_inst_2556_);
lean_dec_ref(v_inst_2555_);
lean_dec(v_fst_2554_);
lean_dec(v___f_2553_);
lean_dec_ref(v___x_2552_);
lean_dec(v_toBind_2551_);
lean_dec(v_next_2550_);
lean_dec(v_onAlt_2549_);
lean_dec(v_inst_2548_);
lean_dec_ref(v_toMonadExceptOf_2545_);
v___x_2569_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__3, &l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__3_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__3);
v___x_2570_ = l_panic___redArg(v___x_2544_, v___x_2569_);
return v___x_2570_;
}
else
{
lean_object* v___x_2571_; lean_object* v___x_2572_; lean_object* v___f_2573_; lean_object* v___x_2574_; lean_object* v___f_2575_; lean_object* v___f_2576_; lean_object* v___x_2577_; lean_object* v___f_2578_; lean_object* v___x_2579_; lean_object* v___x_2580_; lean_object* v___x_2581_; 
v___x_2571_ = lean_box(v___x_2546_);
v___x_2572_ = lean_box(v_useSplitter_2547_);
lean_inc_ref(v_inst_2556_);
lean_inc_ref(v_inst_2555_);
lean_inc_n(v_toBind_2551_, 3);
lean_inc_n(v_inst_2548_, 2);
lean_inc_ref(v_ys_2562_);
v___f_2573_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__40___boxed), 17, 15);
lean_closure_set(v___f_2573_, 0, v_toMonadExceptOf_2545_);
lean_closure_set(v___f_2573_, 1, v_ys_2562_);
lean_closure_set(v___f_2573_, 2, v___x_2571_);
lean_closure_set(v___f_2573_, 3, v___x_2572_);
lean_closure_set(v___f_2573_, 4, v_inst_2548_);
lean_closure_set(v___f_2573_, 5, v_args_2563_);
lean_closure_set(v___f_2573_, 6, v_onAlt_2549_);
lean_closure_set(v___f_2573_, 7, v_next_2550_);
lean_closure_set(v___f_2573_, 8, v_toBind_2551_);
lean_closure_set(v___f_2573_, 9, v___x_2552_);
lean_closure_set(v___f_2573_, 10, v___f_2553_);
lean_closure_set(v___f_2573_, 11, v_fst_2554_);
lean_closure_set(v___f_2573_, 12, v_inst_2555_);
lean_closure_set(v___f_2573_, 13, v_inst_2556_);
lean_closure_set(v___f_2573_, 14, v_numDiscrEqs_2557_);
v___x_2574_ = lean_box(v___x_2546_);
v___f_2575_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__41___boxed), 8, 7);
lean_closure_set(v___f_2575_, 0, v_numOverlaps_2565_);
lean_closure_set(v___f_2575_, 1, v_inst_2555_);
lean_closure_set(v___f_2575_, 2, v_inst_2556_);
lean_closure_set(v___f_2575_, 3, v___f_2573_);
lean_closure_set(v___f_2575_, 4, v___x_2574_);
lean_closure_set(v___f_2575_, 5, v_toBind_2551_);
lean_closure_set(v___f_2575_, 6, v___f_2558_);
v___f_2576_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__42), 2, 1);
lean_closure_set(v___f_2576_, 0, v___f_2575_);
v___x_2577_ = lean_box(v_hasUnitThunk_2566_);
lean_inc_ref(v___f_2576_);
v___f_2578_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__44___boxed), 8, 7);
lean_closure_set(v___f_2578_, 0, v___x_2577_);
lean_closure_set(v___f_2578_, 1, v_toPure_2559_);
lean_closure_set(v___f_2578_, 2, v_toBind_2551_);
lean_closure_set(v___f_2578_, 3, v___f_2576_);
lean_closure_set(v___f_2578_, 4, v___x_2560_);
lean_closure_set(v___f_2578_, 5, v_inst_2548_);
lean_closure_set(v___f_2578_, 6, v___f_2576_);
v___x_2579_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateForall___boxed), 7, 2);
lean_closure_set(v___x_2579_, 0, v___x_2561_);
lean_closure_set(v___x_2579_, 1, v_ys_2562_);
v___x_2580_ = lean_apply_2(v_inst_2548_, lean_box(0), v___x_2579_);
v___x_2581_ = lean_apply_4(v_toBind_2551_, lean_box(0), lean_box(0), v___x_2580_, v___f_2578_);
return v___x_2581_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__43___boxed(lean_object** _args){
lean_object* v___x_2582_ = _args[0];
lean_object* v___x_2583_ = _args[1];
lean_object* v_toMonadExceptOf_2584_ = _args[2];
lean_object* v___x_2585_ = _args[3];
lean_object* v_useSplitter_2586_ = _args[4];
lean_object* v_inst_2587_ = _args[5];
lean_object* v_onAlt_2588_ = _args[6];
lean_object* v_next_2589_ = _args[7];
lean_object* v_toBind_2590_ = _args[8];
lean_object* v___x_2591_ = _args[9];
lean_object* v___f_2592_ = _args[10];
lean_object* v_fst_2593_ = _args[11];
lean_object* v_inst_2594_ = _args[12];
lean_object* v_inst_2595_ = _args[13];
lean_object* v_numDiscrEqs_2596_ = _args[14];
lean_object* v___f_2597_ = _args[15];
lean_object* v_toPure_2598_ = _args[16];
lean_object* v___x_2599_ = _args[17];
lean_object* v___x_2600_ = _args[18];
lean_object* v_ys_2601_ = _args[19];
lean_object* v_args_2602_ = _args[20];
_start:
{
uint8_t v___x_13849__boxed_2603_; uint8_t v_useSplitter_boxed_2604_; lean_object* v_res_2605_; 
v___x_13849__boxed_2603_ = lean_unbox(v___x_2585_);
v_useSplitter_boxed_2604_ = lean_unbox(v_useSplitter_2586_);
v_res_2605_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__43(v___x_2582_, v___x_2583_, v_toMonadExceptOf_2584_, v___x_13849__boxed_2603_, v_useSplitter_boxed_2604_, v_inst_2587_, v_onAlt_2588_, v_next_2589_, v_toBind_2590_, v___x_2591_, v___f_2592_, v_fst_2593_, v_inst_2594_, v_inst_2595_, v_numDiscrEqs_2596_, v___f_2597_, v_toPure_2598_, v___x_2599_, v___x_2600_, v_ys_2601_, v_args_2602_);
lean_dec(v___x_2583_);
return v_res_2605_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__45(lean_object* v_fst_2606_, lean_object* v___x_2607_, lean_object* v___x_2608_, lean_object* v___x_2609_, lean_object* v___x_2610_, lean_object* v___x_2611_, lean_object* v_toPure_2612_, lean_object* v_alt_x27_2613_){
_start:
{
lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; lean_object* v___x_2621_; 
v___x_2614_ = lean_array_push(v_fst_2606_, v_alt_x27_2613_);
v___x_2615_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2615_, 0, v___x_2607_);
lean_ctor_set(v___x_2615_, 1, v___x_2608_);
v___x_2616_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2616_, 0, v___x_2609_);
lean_ctor_set(v___x_2616_, 1, v___x_2615_);
v___x_2617_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2617_, 0, v___x_2610_);
lean_ctor_set(v___x_2617_, 1, v___x_2616_);
v___x_2618_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2618_, 0, v___x_2611_);
lean_ctor_set(v___x_2618_, 1, v___x_2617_);
v___x_2619_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2619_, 0, v___x_2614_);
lean_ctor_set(v___x_2619_, 1, v___x_2618_);
v___x_2620_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2620_, 0, v___x_2619_);
v___x_2621_ = lean_apply_2(v_toPure_2612_, lean_box(0), v___x_2620_);
return v___x_2621_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__46___closed__1(void){
_start:
{
lean_object* v___x_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2627_; lean_object* v___x_2628_; 
v___x_2623_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__46___closed__0));
v___x_2624_ = lean_unsigned_to_nat(6u);
v___x_2625_ = lean_unsigned_to_nat(363u);
v___x_2626_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__1));
v___x_2627_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__0));
v___x_2628_ = l_mkPanicMessageWithDecl(v___x_2627_, v___x_2626_, v___x_2625_, v___x_2624_, v___x_2623_);
return v___x_2628_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__46(lean_object* v___x_2629_, lean_object* v_toPure_2630_, lean_object* v_toBind_2631_, lean_object* v___f_2632_, lean_object* v___x_2633_, lean_object* v___x_2634_, lean_object* v_inst_2635_, lean_object* v___x_2636_, lean_object* v_toMonadExceptOf_2637_, uint8_t v___x_2638_, uint8_t v_useSplitter_2639_, lean_object* v_onAlt_2640_, lean_object* v___f_2641_, lean_object* v_fst_2642_, lean_object* v_inst_2643_, lean_object* v_inst_2644_, lean_object* v_numDiscrEqs_2645_, lean_object* v_next_2646_, lean_object* v_acc_2647_, lean_object* v_h_2648_, lean_object* v_G_2649_){
_start:
{
uint8_t v___x_2650_; 
v___x_2650_ = lean_nat_dec_lt(v_next_2646_, v___x_2629_);
if (v___x_2650_ == 0)
{
lean_object* v___x_2651_; 
lean_dec(v_G_2649_);
lean_dec(v_next_2646_);
lean_dec(v_numDiscrEqs_2645_);
lean_dec_ref(v_inst_2644_);
lean_dec_ref(v_inst_2643_);
lean_dec(v_fst_2642_);
lean_dec(v___f_2641_);
lean_dec(v_onAlt_2640_);
lean_dec_ref(v_toMonadExceptOf_2637_);
lean_dec(v___x_2636_);
lean_dec(v_inst_2635_);
lean_dec(v___f_2632_);
lean_dec(v_toBind_2631_);
v___x_2651_ = lean_apply_2(v_toPure_2630_, lean_box(0), v_acc_2647_);
return v___x_2651_;
}
else
{
lean_object* v_snd_2652_; lean_object* v_snd_2653_; lean_object* v_snd_2654_; lean_object* v_snd_2655_; lean_object* v_snd_2656_; lean_object* v_fst_2657_; lean_object* v___x_2659_; uint8_t v_isShared_2660_; uint8_t v_isSharedCheck_2867_; 
v_snd_2652_ = lean_ctor_get(v_acc_2647_, 1);
lean_inc(v_snd_2652_);
v_snd_2653_ = lean_ctor_get(v_snd_2652_, 1);
lean_inc(v_snd_2653_);
v_snd_2654_ = lean_ctor_get(v_snd_2653_, 1);
lean_inc(v_snd_2654_);
v_snd_2655_ = lean_ctor_get(v_snd_2654_, 1);
lean_inc(v_snd_2655_);
v_snd_2656_ = lean_ctor_get(v_snd_2655_, 1);
lean_inc(v_snd_2656_);
v_fst_2657_ = lean_ctor_get(v_acc_2647_, 0);
v_isSharedCheck_2867_ = !lean_is_exclusive(v_acc_2647_);
if (v_isSharedCheck_2867_ == 0)
{
lean_object* v_unused_2868_; 
v_unused_2868_ = lean_ctor_get(v_acc_2647_, 1);
lean_dec(v_unused_2868_);
v___x_2659_ = v_acc_2647_;
v_isShared_2660_ = v_isSharedCheck_2867_;
goto v_resetjp_2658_;
}
else
{
lean_inc(v_fst_2657_);
lean_dec(v_acc_2647_);
v___x_2659_ = lean_box(0);
v_isShared_2660_ = v_isSharedCheck_2867_;
goto v_resetjp_2658_;
}
v_resetjp_2658_:
{
lean_object* v_fst_2661_; lean_object* v___x_2663_; uint8_t v_isShared_2664_; uint8_t v_isSharedCheck_2865_; 
v_fst_2661_ = lean_ctor_get(v_snd_2652_, 0);
v_isSharedCheck_2865_ = !lean_is_exclusive(v_snd_2652_);
if (v_isSharedCheck_2865_ == 0)
{
lean_object* v_unused_2866_; 
v_unused_2866_ = lean_ctor_get(v_snd_2652_, 1);
lean_dec(v_unused_2866_);
v___x_2663_ = v_snd_2652_;
v_isShared_2664_ = v_isSharedCheck_2865_;
goto v_resetjp_2662_;
}
else
{
lean_inc(v_fst_2661_);
lean_dec(v_snd_2652_);
v___x_2663_ = lean_box(0);
v_isShared_2664_ = v_isSharedCheck_2865_;
goto v_resetjp_2662_;
}
v_resetjp_2662_:
{
lean_object* v_fst_2665_; lean_object* v___x_2667_; uint8_t v_isShared_2668_; uint8_t v_isSharedCheck_2863_; 
v_fst_2665_ = lean_ctor_get(v_snd_2653_, 0);
v_isSharedCheck_2863_ = !lean_is_exclusive(v_snd_2653_);
if (v_isSharedCheck_2863_ == 0)
{
lean_object* v_unused_2864_; 
v_unused_2864_ = lean_ctor_get(v_snd_2653_, 1);
lean_dec(v_unused_2864_);
v___x_2667_ = v_snd_2653_;
v_isShared_2668_ = v_isSharedCheck_2863_;
goto v_resetjp_2666_;
}
else
{
lean_inc(v_fst_2665_);
lean_dec(v_snd_2653_);
v___x_2667_ = lean_box(0);
v_isShared_2668_ = v_isSharedCheck_2863_;
goto v_resetjp_2666_;
}
v_resetjp_2666_:
{
lean_object* v_fst_2669_; lean_object* v___x_2671_; uint8_t v_isShared_2672_; uint8_t v_isSharedCheck_2861_; 
v_fst_2669_ = lean_ctor_get(v_snd_2654_, 0);
v_isSharedCheck_2861_ = !lean_is_exclusive(v_snd_2654_);
if (v_isSharedCheck_2861_ == 0)
{
lean_object* v_unused_2862_; 
v_unused_2862_ = lean_ctor_get(v_snd_2654_, 1);
lean_dec(v_unused_2862_);
v___x_2671_ = v_snd_2654_;
v_isShared_2672_ = v_isSharedCheck_2861_;
goto v_resetjp_2670_;
}
else
{
lean_inc(v_fst_2669_);
lean_dec(v_snd_2654_);
v___x_2671_ = lean_box(0);
v_isShared_2672_ = v_isSharedCheck_2861_;
goto v_resetjp_2670_;
}
v_resetjp_2670_:
{
lean_object* v_fst_2673_; lean_object* v___x_2675_; uint8_t v_isShared_2676_; uint8_t v_isSharedCheck_2859_; 
v_fst_2673_ = lean_ctor_get(v_snd_2655_, 0);
v_isSharedCheck_2859_ = !lean_is_exclusive(v_snd_2655_);
if (v_isSharedCheck_2859_ == 0)
{
lean_object* v_unused_2860_; 
v_unused_2860_ = lean_ctor_get(v_snd_2655_, 1);
lean_dec(v_unused_2860_);
v___x_2675_ = v_snd_2655_;
v_isShared_2676_ = v_isSharedCheck_2859_;
goto v_resetjp_2674_;
}
else
{
lean_inc(v_fst_2673_);
lean_dec(v_snd_2655_);
v___x_2675_ = lean_box(0);
v_isShared_2676_ = v_isSharedCheck_2859_;
goto v_resetjp_2674_;
}
v_resetjp_2674_:
{
lean_object* v_array_2677_; lean_object* v_start_2678_; lean_object* v_stop_2679_; lean_object* v___f_2680_; lean_object* v___y_2682_; uint8_t v___x_2685_; 
v_array_2677_ = lean_ctor_get(v_snd_2656_, 0);
v_start_2678_ = lean_ctor_get(v_snd_2656_, 1);
v_stop_2679_ = lean_ctor_get(v_snd_2656_, 2);
lean_inc(v_next_2646_);
lean_inc(v_toPure_2630_);
v___f_2680_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__35___boxed), 4, 3);
lean_closure_set(v___f_2680_, 0, v_toPure_2630_);
lean_closure_set(v___f_2680_, 1, v_next_2646_);
lean_closure_set(v___f_2680_, 2, v_G_2649_);
v___x_2685_ = lean_nat_dec_lt(v_start_2678_, v_stop_2679_);
if (v___x_2685_ == 0)
{
lean_object* v___x_2687_; 
lean_dec(v_next_2646_);
lean_dec(v_numDiscrEqs_2645_);
lean_dec_ref(v_inst_2644_);
lean_dec_ref(v_inst_2643_);
lean_dec(v_fst_2642_);
lean_dec(v___f_2641_);
lean_dec(v_onAlt_2640_);
lean_dec_ref(v_toMonadExceptOf_2637_);
lean_dec(v___x_2636_);
lean_dec(v_inst_2635_);
if (v_isShared_2676_ == 0)
{
v___x_2687_ = v___x_2675_;
goto v_reusejp_2686_;
}
else
{
lean_object* v_reuseFailAlloc_2702_; 
v_reuseFailAlloc_2702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2702_, 0, v_fst_2673_);
lean_ctor_set(v_reuseFailAlloc_2702_, 1, v_snd_2656_);
v___x_2687_ = v_reuseFailAlloc_2702_;
goto v_reusejp_2686_;
}
v_reusejp_2686_:
{
lean_object* v___x_2689_; 
if (v_isShared_2672_ == 0)
{
lean_ctor_set(v___x_2671_, 1, v___x_2687_);
v___x_2689_ = v___x_2671_;
goto v_reusejp_2688_;
}
else
{
lean_object* v_reuseFailAlloc_2701_; 
v_reuseFailAlloc_2701_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2701_, 0, v_fst_2669_);
lean_ctor_set(v_reuseFailAlloc_2701_, 1, v___x_2687_);
v___x_2689_ = v_reuseFailAlloc_2701_;
goto v_reusejp_2688_;
}
v_reusejp_2688_:
{
lean_object* v___x_2691_; 
if (v_isShared_2668_ == 0)
{
lean_ctor_set(v___x_2667_, 1, v___x_2689_);
v___x_2691_ = v___x_2667_;
goto v_reusejp_2690_;
}
else
{
lean_object* v_reuseFailAlloc_2700_; 
v_reuseFailAlloc_2700_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2700_, 0, v_fst_2665_);
lean_ctor_set(v_reuseFailAlloc_2700_, 1, v___x_2689_);
v___x_2691_ = v_reuseFailAlloc_2700_;
goto v_reusejp_2690_;
}
v_reusejp_2690_:
{
lean_object* v___x_2693_; 
if (v_isShared_2664_ == 0)
{
lean_ctor_set(v___x_2663_, 1, v___x_2691_);
v___x_2693_ = v___x_2663_;
goto v_reusejp_2692_;
}
else
{
lean_object* v_reuseFailAlloc_2699_; 
v_reuseFailAlloc_2699_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2699_, 0, v_fst_2661_);
lean_ctor_set(v_reuseFailAlloc_2699_, 1, v___x_2691_);
v___x_2693_ = v_reuseFailAlloc_2699_;
goto v_reusejp_2692_;
}
v_reusejp_2692_:
{
lean_object* v___x_2695_; 
if (v_isShared_2660_ == 0)
{
lean_ctor_set(v___x_2659_, 1, v___x_2693_);
v___x_2695_ = v___x_2659_;
goto v_reusejp_2694_;
}
else
{
lean_object* v_reuseFailAlloc_2698_; 
v_reuseFailAlloc_2698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2698_, 0, v_fst_2657_);
lean_ctor_set(v_reuseFailAlloc_2698_, 1, v___x_2693_);
v___x_2695_ = v_reuseFailAlloc_2698_;
goto v_reusejp_2694_;
}
v_reusejp_2694_:
{
lean_object* v___x_2696_; lean_object* v___x_2697_; 
v___x_2696_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2696_, 0, v___x_2695_);
v___x_2697_ = lean_apply_2(v_toPure_2630_, lean_box(0), v___x_2696_);
v___y_2682_ = v___x_2697_;
goto v___jp_2681_;
}
}
}
}
}
}
else
{
lean_object* v___x_2704_; uint8_t v_isShared_2705_; uint8_t v_isSharedCheck_2855_; 
lean_inc(v_stop_2679_);
lean_inc(v_start_2678_);
lean_inc_ref(v_array_2677_);
v_isSharedCheck_2855_ = !lean_is_exclusive(v_snd_2656_);
if (v_isSharedCheck_2855_ == 0)
{
lean_object* v_unused_2856_; lean_object* v_unused_2857_; lean_object* v_unused_2858_; 
v_unused_2856_ = lean_ctor_get(v_snd_2656_, 2);
lean_dec(v_unused_2856_);
v_unused_2857_ = lean_ctor_get(v_snd_2656_, 1);
lean_dec(v_unused_2857_);
v_unused_2858_ = lean_ctor_get(v_snd_2656_, 0);
lean_dec(v_unused_2858_);
v___x_2704_ = v_snd_2656_;
v_isShared_2705_ = v_isSharedCheck_2855_;
goto v_resetjp_2703_;
}
else
{
lean_dec(v_snd_2656_);
v___x_2704_ = lean_box(0);
v_isShared_2705_ = v_isSharedCheck_2855_;
goto v_resetjp_2703_;
}
v_resetjp_2703_:
{
lean_object* v_array_2706_; lean_object* v_start_2707_; lean_object* v_stop_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; lean_object* v___x_2711_; lean_object* v___x_2713_; 
v_array_2706_ = lean_ctor_get(v_fst_2673_, 0);
v_start_2707_ = lean_ctor_get(v_fst_2673_, 1);
v_stop_2708_ = lean_ctor_get(v_fst_2673_, 2);
v___x_2709_ = lean_array_fget(v_array_2677_, v_start_2678_);
v___x_2710_ = lean_unsigned_to_nat(1u);
v___x_2711_ = lean_nat_add(v_start_2678_, v___x_2710_);
lean_dec(v_start_2678_);
if (v_isShared_2705_ == 0)
{
lean_ctor_set(v___x_2704_, 1, v___x_2711_);
v___x_2713_ = v___x_2704_;
goto v_reusejp_2712_;
}
else
{
lean_object* v_reuseFailAlloc_2854_; 
v_reuseFailAlloc_2854_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2854_, 0, v_array_2677_);
lean_ctor_set(v_reuseFailAlloc_2854_, 1, v___x_2711_);
lean_ctor_set(v_reuseFailAlloc_2854_, 2, v_stop_2679_);
v___x_2713_ = v_reuseFailAlloc_2854_;
goto v_reusejp_2712_;
}
v_reusejp_2712_:
{
uint8_t v___x_2714_; 
v___x_2714_ = lean_nat_dec_lt(v_start_2707_, v_stop_2708_);
if (v___x_2714_ == 0)
{
lean_object* v___x_2716_; 
lean_dec(v___x_2709_);
lean_dec(v_next_2646_);
lean_dec(v_numDiscrEqs_2645_);
lean_dec_ref(v_inst_2644_);
lean_dec_ref(v_inst_2643_);
lean_dec(v_fst_2642_);
lean_dec(v___f_2641_);
lean_dec(v_onAlt_2640_);
lean_dec_ref(v_toMonadExceptOf_2637_);
lean_dec(v___x_2636_);
lean_dec(v_inst_2635_);
if (v_isShared_2676_ == 0)
{
lean_ctor_set(v___x_2675_, 1, v___x_2713_);
v___x_2716_ = v___x_2675_;
goto v_reusejp_2715_;
}
else
{
lean_object* v_reuseFailAlloc_2731_; 
v_reuseFailAlloc_2731_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2731_, 0, v_fst_2673_);
lean_ctor_set(v_reuseFailAlloc_2731_, 1, v___x_2713_);
v___x_2716_ = v_reuseFailAlloc_2731_;
goto v_reusejp_2715_;
}
v_reusejp_2715_:
{
lean_object* v___x_2718_; 
if (v_isShared_2672_ == 0)
{
lean_ctor_set(v___x_2671_, 1, v___x_2716_);
v___x_2718_ = v___x_2671_;
goto v_reusejp_2717_;
}
else
{
lean_object* v_reuseFailAlloc_2730_; 
v_reuseFailAlloc_2730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2730_, 0, v_fst_2669_);
lean_ctor_set(v_reuseFailAlloc_2730_, 1, v___x_2716_);
v___x_2718_ = v_reuseFailAlloc_2730_;
goto v_reusejp_2717_;
}
v_reusejp_2717_:
{
lean_object* v___x_2720_; 
if (v_isShared_2668_ == 0)
{
lean_ctor_set(v___x_2667_, 1, v___x_2718_);
v___x_2720_ = v___x_2667_;
goto v_reusejp_2719_;
}
else
{
lean_object* v_reuseFailAlloc_2729_; 
v_reuseFailAlloc_2729_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2729_, 0, v_fst_2665_);
lean_ctor_set(v_reuseFailAlloc_2729_, 1, v___x_2718_);
v___x_2720_ = v_reuseFailAlloc_2729_;
goto v_reusejp_2719_;
}
v_reusejp_2719_:
{
lean_object* v___x_2722_; 
if (v_isShared_2664_ == 0)
{
lean_ctor_set(v___x_2663_, 1, v___x_2720_);
v___x_2722_ = v___x_2663_;
goto v_reusejp_2721_;
}
else
{
lean_object* v_reuseFailAlloc_2728_; 
v_reuseFailAlloc_2728_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2728_, 0, v_fst_2661_);
lean_ctor_set(v_reuseFailAlloc_2728_, 1, v___x_2720_);
v___x_2722_ = v_reuseFailAlloc_2728_;
goto v_reusejp_2721_;
}
v_reusejp_2721_:
{
lean_object* v___x_2724_; 
if (v_isShared_2660_ == 0)
{
lean_ctor_set(v___x_2659_, 1, v___x_2722_);
v___x_2724_ = v___x_2659_;
goto v_reusejp_2723_;
}
else
{
lean_object* v_reuseFailAlloc_2727_; 
v_reuseFailAlloc_2727_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2727_, 0, v_fst_2657_);
lean_ctor_set(v_reuseFailAlloc_2727_, 1, v___x_2722_);
v___x_2724_ = v_reuseFailAlloc_2727_;
goto v_reusejp_2723_;
}
v_reusejp_2723_:
{
lean_object* v___x_2725_; lean_object* v___x_2726_; 
v___x_2725_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2725_, 0, v___x_2724_);
v___x_2726_ = lean_apply_2(v_toPure_2630_, lean_box(0), v___x_2725_);
v___y_2682_ = v___x_2726_;
goto v___jp_2681_;
}
}
}
}
}
}
else
{
lean_object* v___x_2733_; uint8_t v_isShared_2734_; uint8_t v_isSharedCheck_2850_; 
lean_inc(v_stop_2708_);
lean_inc(v_start_2707_);
lean_inc_ref(v_array_2706_);
v_isSharedCheck_2850_ = !lean_is_exclusive(v_fst_2673_);
if (v_isSharedCheck_2850_ == 0)
{
lean_object* v_unused_2851_; lean_object* v_unused_2852_; lean_object* v_unused_2853_; 
v_unused_2851_ = lean_ctor_get(v_fst_2673_, 2);
lean_dec(v_unused_2851_);
v_unused_2852_ = lean_ctor_get(v_fst_2673_, 1);
lean_dec(v_unused_2852_);
v_unused_2853_ = lean_ctor_get(v_fst_2673_, 0);
lean_dec(v_unused_2853_);
v___x_2733_ = v_fst_2673_;
v_isShared_2734_ = v_isSharedCheck_2850_;
goto v_resetjp_2732_;
}
else
{
lean_dec(v_fst_2673_);
v___x_2733_ = lean_box(0);
v_isShared_2734_ = v_isSharedCheck_2850_;
goto v_resetjp_2732_;
}
v_resetjp_2732_:
{
lean_object* v_array_2735_; lean_object* v_start_2736_; lean_object* v_stop_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; lean_object* v___x_2741_; 
v_array_2735_ = lean_ctor_get(v_fst_2669_, 0);
v_start_2736_ = lean_ctor_get(v_fst_2669_, 1);
v_stop_2737_ = lean_ctor_get(v_fst_2669_, 2);
v___x_2738_ = lean_array_fget(v_array_2706_, v_start_2707_);
v___x_2739_ = lean_nat_add(v_start_2707_, v___x_2710_);
lean_dec(v_start_2707_);
if (v_isShared_2734_ == 0)
{
lean_ctor_set(v___x_2733_, 1, v___x_2739_);
v___x_2741_ = v___x_2733_;
goto v_reusejp_2740_;
}
else
{
lean_object* v_reuseFailAlloc_2849_; 
v_reuseFailAlloc_2849_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2849_, 0, v_array_2706_);
lean_ctor_set(v_reuseFailAlloc_2849_, 1, v___x_2739_);
lean_ctor_set(v_reuseFailAlloc_2849_, 2, v_stop_2708_);
v___x_2741_ = v_reuseFailAlloc_2849_;
goto v_reusejp_2740_;
}
v_reusejp_2740_:
{
uint8_t v___x_2742_; 
v___x_2742_ = lean_nat_dec_lt(v_start_2736_, v_stop_2737_);
if (v___x_2742_ == 0)
{
lean_object* v___x_2744_; 
lean_dec(v___x_2738_);
lean_dec(v___x_2709_);
lean_dec(v_next_2646_);
lean_dec(v_numDiscrEqs_2645_);
lean_dec_ref(v_inst_2644_);
lean_dec_ref(v_inst_2643_);
lean_dec(v_fst_2642_);
lean_dec(v___f_2641_);
lean_dec(v_onAlt_2640_);
lean_dec_ref(v_toMonadExceptOf_2637_);
lean_dec(v___x_2636_);
lean_dec(v_inst_2635_);
if (v_isShared_2676_ == 0)
{
lean_ctor_set(v___x_2675_, 1, v___x_2713_);
lean_ctor_set(v___x_2675_, 0, v___x_2741_);
v___x_2744_ = v___x_2675_;
goto v_reusejp_2743_;
}
else
{
lean_object* v_reuseFailAlloc_2759_; 
v_reuseFailAlloc_2759_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2759_, 0, v___x_2741_);
lean_ctor_set(v_reuseFailAlloc_2759_, 1, v___x_2713_);
v___x_2744_ = v_reuseFailAlloc_2759_;
goto v_reusejp_2743_;
}
v_reusejp_2743_:
{
lean_object* v___x_2746_; 
if (v_isShared_2672_ == 0)
{
lean_ctor_set(v___x_2671_, 1, v___x_2744_);
v___x_2746_ = v___x_2671_;
goto v_reusejp_2745_;
}
else
{
lean_object* v_reuseFailAlloc_2758_; 
v_reuseFailAlloc_2758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2758_, 0, v_fst_2669_);
lean_ctor_set(v_reuseFailAlloc_2758_, 1, v___x_2744_);
v___x_2746_ = v_reuseFailAlloc_2758_;
goto v_reusejp_2745_;
}
v_reusejp_2745_:
{
lean_object* v___x_2748_; 
if (v_isShared_2668_ == 0)
{
lean_ctor_set(v___x_2667_, 1, v___x_2746_);
v___x_2748_ = v___x_2667_;
goto v_reusejp_2747_;
}
else
{
lean_object* v_reuseFailAlloc_2757_; 
v_reuseFailAlloc_2757_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2757_, 0, v_fst_2665_);
lean_ctor_set(v_reuseFailAlloc_2757_, 1, v___x_2746_);
v___x_2748_ = v_reuseFailAlloc_2757_;
goto v_reusejp_2747_;
}
v_reusejp_2747_:
{
lean_object* v___x_2750_; 
if (v_isShared_2664_ == 0)
{
lean_ctor_set(v___x_2663_, 1, v___x_2748_);
v___x_2750_ = v___x_2663_;
goto v_reusejp_2749_;
}
else
{
lean_object* v_reuseFailAlloc_2756_; 
v_reuseFailAlloc_2756_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2756_, 0, v_fst_2661_);
lean_ctor_set(v_reuseFailAlloc_2756_, 1, v___x_2748_);
v___x_2750_ = v_reuseFailAlloc_2756_;
goto v_reusejp_2749_;
}
v_reusejp_2749_:
{
lean_object* v___x_2752_; 
if (v_isShared_2660_ == 0)
{
lean_ctor_set(v___x_2659_, 1, v___x_2750_);
v___x_2752_ = v___x_2659_;
goto v_reusejp_2751_;
}
else
{
lean_object* v_reuseFailAlloc_2755_; 
v_reuseFailAlloc_2755_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2755_, 0, v_fst_2657_);
lean_ctor_set(v_reuseFailAlloc_2755_, 1, v___x_2750_);
v___x_2752_ = v_reuseFailAlloc_2755_;
goto v_reusejp_2751_;
}
v_reusejp_2751_:
{
lean_object* v___x_2753_; lean_object* v___x_2754_; 
v___x_2753_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2753_, 0, v___x_2752_);
v___x_2754_ = lean_apply_2(v_toPure_2630_, lean_box(0), v___x_2753_);
v___y_2682_ = v___x_2754_;
goto v___jp_2681_;
}
}
}
}
}
}
else
{
lean_object* v___x_2761_; uint8_t v_isShared_2762_; uint8_t v_isSharedCheck_2845_; 
lean_inc(v_stop_2737_);
lean_inc(v_start_2736_);
lean_inc_ref(v_array_2735_);
v_isSharedCheck_2845_ = !lean_is_exclusive(v_fst_2669_);
if (v_isSharedCheck_2845_ == 0)
{
lean_object* v_unused_2846_; lean_object* v_unused_2847_; lean_object* v_unused_2848_; 
v_unused_2846_ = lean_ctor_get(v_fst_2669_, 2);
lean_dec(v_unused_2846_);
v_unused_2847_ = lean_ctor_get(v_fst_2669_, 1);
lean_dec(v_unused_2847_);
v_unused_2848_ = lean_ctor_get(v_fst_2669_, 0);
lean_dec(v_unused_2848_);
v___x_2761_ = v_fst_2669_;
v_isShared_2762_ = v_isSharedCheck_2845_;
goto v_resetjp_2760_;
}
else
{
lean_dec(v_fst_2669_);
v___x_2761_ = lean_box(0);
v_isShared_2762_ = v_isSharedCheck_2845_;
goto v_resetjp_2760_;
}
v_resetjp_2760_:
{
lean_object* v_array_2763_; lean_object* v_start_2764_; lean_object* v_stop_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; lean_object* v___x_2769_; 
v_array_2763_ = lean_ctor_get(v_fst_2665_, 0);
v_start_2764_ = lean_ctor_get(v_fst_2665_, 1);
v_stop_2765_ = lean_ctor_get(v_fst_2665_, 2);
v___x_2766_ = lean_array_fget(v_array_2735_, v_start_2736_);
v___x_2767_ = lean_nat_add(v_start_2736_, v___x_2710_);
lean_dec(v_start_2736_);
if (v_isShared_2762_ == 0)
{
lean_ctor_set(v___x_2761_, 1, v___x_2767_);
v___x_2769_ = v___x_2761_;
goto v_reusejp_2768_;
}
else
{
lean_object* v_reuseFailAlloc_2844_; 
v_reuseFailAlloc_2844_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2844_, 0, v_array_2735_);
lean_ctor_set(v_reuseFailAlloc_2844_, 1, v___x_2767_);
lean_ctor_set(v_reuseFailAlloc_2844_, 2, v_stop_2737_);
v___x_2769_ = v_reuseFailAlloc_2844_;
goto v_reusejp_2768_;
}
v_reusejp_2768_:
{
uint8_t v___x_2770_; 
v___x_2770_ = lean_nat_dec_lt(v_start_2764_, v_stop_2765_);
if (v___x_2770_ == 0)
{
lean_object* v___x_2772_; 
lean_dec(v___x_2766_);
lean_dec(v___x_2738_);
lean_dec(v___x_2709_);
lean_dec(v_next_2646_);
lean_dec(v_numDiscrEqs_2645_);
lean_dec_ref(v_inst_2644_);
lean_dec_ref(v_inst_2643_);
lean_dec(v_fst_2642_);
lean_dec(v___f_2641_);
lean_dec(v_onAlt_2640_);
lean_dec_ref(v_toMonadExceptOf_2637_);
lean_dec(v___x_2636_);
lean_dec(v_inst_2635_);
if (v_isShared_2676_ == 0)
{
lean_ctor_set(v___x_2675_, 1, v___x_2713_);
lean_ctor_set(v___x_2675_, 0, v___x_2741_);
v___x_2772_ = v___x_2675_;
goto v_reusejp_2771_;
}
else
{
lean_object* v_reuseFailAlloc_2787_; 
v_reuseFailAlloc_2787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2787_, 0, v___x_2741_);
lean_ctor_set(v_reuseFailAlloc_2787_, 1, v___x_2713_);
v___x_2772_ = v_reuseFailAlloc_2787_;
goto v_reusejp_2771_;
}
v_reusejp_2771_:
{
lean_object* v___x_2774_; 
if (v_isShared_2672_ == 0)
{
lean_ctor_set(v___x_2671_, 1, v___x_2772_);
lean_ctor_set(v___x_2671_, 0, v___x_2769_);
v___x_2774_ = v___x_2671_;
goto v_reusejp_2773_;
}
else
{
lean_object* v_reuseFailAlloc_2786_; 
v_reuseFailAlloc_2786_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2786_, 0, v___x_2769_);
lean_ctor_set(v_reuseFailAlloc_2786_, 1, v___x_2772_);
v___x_2774_ = v_reuseFailAlloc_2786_;
goto v_reusejp_2773_;
}
v_reusejp_2773_:
{
lean_object* v___x_2776_; 
if (v_isShared_2668_ == 0)
{
lean_ctor_set(v___x_2667_, 1, v___x_2774_);
v___x_2776_ = v___x_2667_;
goto v_reusejp_2775_;
}
else
{
lean_object* v_reuseFailAlloc_2785_; 
v_reuseFailAlloc_2785_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2785_, 0, v_fst_2665_);
lean_ctor_set(v_reuseFailAlloc_2785_, 1, v___x_2774_);
v___x_2776_ = v_reuseFailAlloc_2785_;
goto v_reusejp_2775_;
}
v_reusejp_2775_:
{
lean_object* v___x_2778_; 
if (v_isShared_2664_ == 0)
{
lean_ctor_set(v___x_2663_, 1, v___x_2776_);
v___x_2778_ = v___x_2663_;
goto v_reusejp_2777_;
}
else
{
lean_object* v_reuseFailAlloc_2784_; 
v_reuseFailAlloc_2784_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2784_, 0, v_fst_2661_);
lean_ctor_set(v_reuseFailAlloc_2784_, 1, v___x_2776_);
v___x_2778_ = v_reuseFailAlloc_2784_;
goto v_reusejp_2777_;
}
v_reusejp_2777_:
{
lean_object* v___x_2780_; 
if (v_isShared_2660_ == 0)
{
lean_ctor_set(v___x_2659_, 1, v___x_2778_);
v___x_2780_ = v___x_2659_;
goto v_reusejp_2779_;
}
else
{
lean_object* v_reuseFailAlloc_2783_; 
v_reuseFailAlloc_2783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2783_, 0, v_fst_2657_);
lean_ctor_set(v_reuseFailAlloc_2783_, 1, v___x_2778_);
v___x_2780_ = v_reuseFailAlloc_2783_;
goto v_reusejp_2779_;
}
v_reusejp_2779_:
{
lean_object* v___x_2781_; lean_object* v___x_2782_; 
v___x_2781_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2781_, 0, v___x_2780_);
v___x_2782_ = lean_apply_2(v_toPure_2630_, lean_box(0), v___x_2781_);
v___y_2682_ = v___x_2782_;
goto v___jp_2681_;
}
}
}
}
}
}
else
{
lean_object* v___x_2789_; uint8_t v_isShared_2790_; uint8_t v_isSharedCheck_2840_; 
lean_inc(v_stop_2765_);
lean_inc(v_start_2764_);
lean_inc_ref(v_array_2763_);
v_isSharedCheck_2840_ = !lean_is_exclusive(v_fst_2665_);
if (v_isSharedCheck_2840_ == 0)
{
lean_object* v_unused_2841_; lean_object* v_unused_2842_; lean_object* v_unused_2843_; 
v_unused_2841_ = lean_ctor_get(v_fst_2665_, 2);
lean_dec(v_unused_2841_);
v_unused_2842_ = lean_ctor_get(v_fst_2665_, 1);
lean_dec(v_unused_2842_);
v_unused_2843_ = lean_ctor_get(v_fst_2665_, 0);
lean_dec(v_unused_2843_);
v___x_2789_ = v_fst_2665_;
v_isShared_2790_ = v_isSharedCheck_2840_;
goto v_resetjp_2788_;
}
else
{
lean_dec(v_fst_2665_);
v___x_2789_ = lean_box(0);
v_isShared_2790_ = v_isSharedCheck_2840_;
goto v_resetjp_2788_;
}
v_resetjp_2788_:
{
lean_object* v_array_2791_; lean_object* v_start_2792_; lean_object* v_stop_2793_; lean_object* v___x_2794_; lean_object* v___x_2795_; lean_object* v___x_2797_; 
v_array_2791_ = lean_ctor_get(v_fst_2661_, 0);
v_start_2792_ = lean_ctor_get(v_fst_2661_, 1);
v_stop_2793_ = lean_ctor_get(v_fst_2661_, 2);
v___x_2794_ = lean_array_fget(v_array_2763_, v_start_2764_);
v___x_2795_ = lean_nat_add(v_start_2764_, v___x_2710_);
lean_dec(v_start_2764_);
if (v_isShared_2790_ == 0)
{
lean_ctor_set(v___x_2789_, 1, v___x_2795_);
v___x_2797_ = v___x_2789_;
goto v_reusejp_2796_;
}
else
{
lean_object* v_reuseFailAlloc_2839_; 
v_reuseFailAlloc_2839_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2839_, 0, v_array_2763_);
lean_ctor_set(v_reuseFailAlloc_2839_, 1, v___x_2795_);
lean_ctor_set(v_reuseFailAlloc_2839_, 2, v_stop_2765_);
v___x_2797_ = v_reuseFailAlloc_2839_;
goto v_reusejp_2796_;
}
v_reusejp_2796_:
{
uint8_t v___x_2798_; 
v___x_2798_ = lean_nat_dec_lt(v_start_2792_, v_stop_2793_);
if (v___x_2798_ == 0)
{
lean_object* v___x_2800_; 
lean_dec(v___x_2794_);
lean_dec(v___x_2766_);
lean_dec(v___x_2738_);
lean_dec(v___x_2709_);
lean_dec(v_next_2646_);
lean_dec(v_numDiscrEqs_2645_);
lean_dec_ref(v_inst_2644_);
lean_dec_ref(v_inst_2643_);
lean_dec(v_fst_2642_);
lean_dec(v___f_2641_);
lean_dec(v_onAlt_2640_);
lean_dec_ref(v_toMonadExceptOf_2637_);
lean_dec(v___x_2636_);
lean_dec(v_inst_2635_);
if (v_isShared_2676_ == 0)
{
lean_ctor_set(v___x_2675_, 1, v___x_2713_);
lean_ctor_set(v___x_2675_, 0, v___x_2741_);
v___x_2800_ = v___x_2675_;
goto v_reusejp_2799_;
}
else
{
lean_object* v_reuseFailAlloc_2815_; 
v_reuseFailAlloc_2815_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2815_, 0, v___x_2741_);
lean_ctor_set(v_reuseFailAlloc_2815_, 1, v___x_2713_);
v___x_2800_ = v_reuseFailAlloc_2815_;
goto v_reusejp_2799_;
}
v_reusejp_2799_:
{
lean_object* v___x_2802_; 
if (v_isShared_2672_ == 0)
{
lean_ctor_set(v___x_2671_, 1, v___x_2800_);
lean_ctor_set(v___x_2671_, 0, v___x_2769_);
v___x_2802_ = v___x_2671_;
goto v_reusejp_2801_;
}
else
{
lean_object* v_reuseFailAlloc_2814_; 
v_reuseFailAlloc_2814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2814_, 0, v___x_2769_);
lean_ctor_set(v_reuseFailAlloc_2814_, 1, v___x_2800_);
v___x_2802_ = v_reuseFailAlloc_2814_;
goto v_reusejp_2801_;
}
v_reusejp_2801_:
{
lean_object* v___x_2804_; 
if (v_isShared_2668_ == 0)
{
lean_ctor_set(v___x_2667_, 1, v___x_2802_);
lean_ctor_set(v___x_2667_, 0, v___x_2797_);
v___x_2804_ = v___x_2667_;
goto v_reusejp_2803_;
}
else
{
lean_object* v_reuseFailAlloc_2813_; 
v_reuseFailAlloc_2813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2813_, 0, v___x_2797_);
lean_ctor_set(v_reuseFailAlloc_2813_, 1, v___x_2802_);
v___x_2804_ = v_reuseFailAlloc_2813_;
goto v_reusejp_2803_;
}
v_reusejp_2803_:
{
lean_object* v___x_2806_; 
if (v_isShared_2664_ == 0)
{
lean_ctor_set(v___x_2663_, 1, v___x_2804_);
v___x_2806_ = v___x_2663_;
goto v_reusejp_2805_;
}
else
{
lean_object* v_reuseFailAlloc_2812_; 
v_reuseFailAlloc_2812_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2812_, 0, v_fst_2661_);
lean_ctor_set(v_reuseFailAlloc_2812_, 1, v___x_2804_);
v___x_2806_ = v_reuseFailAlloc_2812_;
goto v_reusejp_2805_;
}
v_reusejp_2805_:
{
lean_object* v___x_2808_; 
if (v_isShared_2660_ == 0)
{
lean_ctor_set(v___x_2659_, 1, v___x_2806_);
v___x_2808_ = v___x_2659_;
goto v_reusejp_2807_;
}
else
{
lean_object* v_reuseFailAlloc_2811_; 
v_reuseFailAlloc_2811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2811_, 0, v_fst_2657_);
lean_ctor_set(v_reuseFailAlloc_2811_, 1, v___x_2806_);
v___x_2808_ = v_reuseFailAlloc_2811_;
goto v_reusejp_2807_;
}
v_reusejp_2807_:
{
lean_object* v___x_2809_; lean_object* v___x_2810_; 
v___x_2809_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2809_, 0, v___x_2808_);
v___x_2810_ = lean_apply_2(v_toPure_2630_, lean_box(0), v___x_2809_);
v___y_2682_ = v___x_2810_;
goto v___jp_2681_;
}
}
}
}
}
}
else
{
lean_object* v___x_2817_; uint8_t v_isShared_2818_; uint8_t v_isSharedCheck_2835_; 
lean_inc(v_stop_2793_);
lean_inc(v_start_2792_);
lean_inc_ref(v_array_2791_);
lean_del_object(v___x_2675_);
lean_del_object(v___x_2671_);
lean_del_object(v___x_2667_);
lean_del_object(v___x_2663_);
lean_del_object(v___x_2659_);
v_isSharedCheck_2835_ = !lean_is_exclusive(v_fst_2661_);
if (v_isSharedCheck_2835_ == 0)
{
lean_object* v_unused_2836_; lean_object* v_unused_2837_; lean_object* v_unused_2838_; 
v_unused_2836_ = lean_ctor_get(v_fst_2661_, 2);
lean_dec(v_unused_2836_);
v_unused_2837_ = lean_ctor_get(v_fst_2661_, 1);
lean_dec(v_unused_2837_);
v_unused_2838_ = lean_ctor_get(v_fst_2661_, 0);
lean_dec(v_unused_2838_);
v___x_2817_ = v_fst_2661_;
v_isShared_2818_ = v_isSharedCheck_2835_;
goto v_resetjp_2816_;
}
else
{
lean_dec(v_fst_2661_);
v___x_2817_ = lean_box(0);
v_isShared_2818_ = v_isSharedCheck_2835_;
goto v_resetjp_2816_;
}
v_resetjp_2816_:
{
lean_object* v_numOverlaps_2819_; uint8_t v___x_2820_; 
v_numOverlaps_2819_ = lean_ctor_get(v___x_2794_, 1);
v___x_2820_ = lean_nat_dec_eq(v_numOverlaps_2819_, v___x_2633_);
if (v___x_2820_ == 0)
{
lean_object* v___x_2821_; lean_object* v___x_2822_; 
lean_del_object(v___x_2817_);
lean_dec_ref(v___x_2797_);
lean_dec(v___x_2794_);
lean_dec(v_stop_2793_);
lean_dec(v_start_2792_);
lean_dec_ref(v_array_2791_);
lean_dec_ref(v___x_2769_);
lean_dec(v___x_2766_);
lean_dec_ref(v___x_2741_);
lean_dec(v___x_2738_);
lean_dec_ref(v___x_2713_);
lean_dec(v___x_2709_);
lean_dec(v_fst_2657_);
lean_dec(v_next_2646_);
lean_dec(v_numDiscrEqs_2645_);
lean_dec_ref(v_inst_2644_);
lean_dec_ref(v_inst_2643_);
lean_dec(v_fst_2642_);
lean_dec(v___f_2641_);
lean_dec(v_onAlt_2640_);
lean_dec_ref(v_toMonadExceptOf_2637_);
lean_dec(v___x_2636_);
lean_dec(v_inst_2635_);
lean_dec(v_toPure_2630_);
v___x_2821_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__46___closed__1, &l_Lean_Meta_MatcherApp_transform___redArg___lam__46___closed__1_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__46___closed__1);
v___x_2822_ = l_panic___redArg(v___x_2634_, v___x_2821_);
v___y_2682_ = v___x_2822_;
goto v___jp_2681_;
}
else
{
lean_object* v___f_2823_; lean_object* v___x_2824_; lean_object* v___x_2825_; lean_object* v___x_2826_; lean_object* v___f_2827_; lean_object* v___x_2828_; lean_object* v___x_2830_; 
lean_inc(v_inst_2635_);
lean_inc_n(v_toPure_2630_, 2);
lean_inc(v___x_2766_);
v___f_2823_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__34___boxed), 4, 3);
lean_closure_set(v___f_2823_, 0, v___x_2766_);
lean_closure_set(v___f_2823_, 1, v_toPure_2630_);
lean_closure_set(v___f_2823_, 2, v_inst_2635_);
v___x_2824_ = lean_array_fget_borrowed(v_array_2791_, v_start_2792_);
v___x_2825_ = lean_box(v___x_2638_);
v___x_2826_ = lean_box(v_useSplitter_2639_);
lean_inc_ref(v_inst_2644_);
lean_inc_ref(v_inst_2643_);
lean_inc(v___x_2824_);
lean_inc(v_toBind_2631_);
v___f_2827_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__43___boxed), 21, 19);
lean_closure_set(v___f_2827_, 0, v___x_2766_);
lean_closure_set(v___f_2827_, 1, v___x_2636_);
lean_closure_set(v___f_2827_, 2, v_toMonadExceptOf_2637_);
lean_closure_set(v___f_2827_, 3, v___x_2825_);
lean_closure_set(v___f_2827_, 4, v___x_2826_);
lean_closure_set(v___f_2827_, 5, v_inst_2635_);
lean_closure_set(v___f_2827_, 6, v_onAlt_2640_);
lean_closure_set(v___f_2827_, 7, v_next_2646_);
lean_closure_set(v___f_2827_, 8, v_toBind_2631_);
lean_closure_set(v___f_2827_, 9, v___x_2824_);
lean_closure_set(v___f_2827_, 10, v___f_2641_);
lean_closure_set(v___f_2827_, 11, v_fst_2642_);
lean_closure_set(v___f_2827_, 12, v_inst_2643_);
lean_closure_set(v___f_2827_, 13, v_inst_2644_);
lean_closure_set(v___f_2827_, 14, v_numDiscrEqs_2645_);
lean_closure_set(v___f_2827_, 15, v___f_2823_);
lean_closure_set(v___f_2827_, 16, v_toPure_2630_);
lean_closure_set(v___f_2827_, 17, v___x_2710_);
lean_closure_set(v___f_2827_, 18, v___x_2709_);
v___x_2828_ = lean_nat_add(v_start_2792_, v___x_2710_);
lean_dec(v_start_2792_);
if (v_isShared_2818_ == 0)
{
lean_ctor_set(v___x_2817_, 1, v___x_2828_);
v___x_2830_ = v___x_2817_;
goto v_reusejp_2829_;
}
else
{
lean_object* v_reuseFailAlloc_2834_; 
v_reuseFailAlloc_2834_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2834_, 0, v_array_2791_);
lean_ctor_set(v_reuseFailAlloc_2834_, 1, v___x_2828_);
lean_ctor_set(v_reuseFailAlloc_2834_, 2, v_stop_2793_);
v___x_2830_ = v_reuseFailAlloc_2834_;
goto v_reusejp_2829_;
}
v_reusejp_2829_:
{
lean_object* v___f_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; 
v___f_2831_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__45), 8, 7);
lean_closure_set(v___f_2831_, 0, v_fst_2657_);
lean_closure_set(v___f_2831_, 1, v___x_2741_);
lean_closure_set(v___f_2831_, 2, v___x_2713_);
lean_closure_set(v___f_2831_, 3, v___x_2769_);
lean_closure_set(v___f_2831_, 4, v___x_2797_);
lean_closure_set(v___f_2831_, 5, v___x_2830_);
lean_closure_set(v___f_2831_, 6, v_toPure_2630_);
v___x_2832_ = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___redArg(v_inst_2644_, v_inst_2643_, v___x_2738_, v___x_2794_, v___f_2827_);
lean_inc(v_toBind_2631_);
v___x_2833_ = lean_apply_4(v_toBind_2631_, lean_box(0), lean_box(0), v___x_2832_, v___f_2831_);
v___y_2682_ = v___x_2833_;
goto v___jp_2681_;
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
}
}
}
}
}
}
v___jp_2681_:
{
lean_object* v___x_2683_; lean_object* v___x_2684_; 
lean_inc(v_toBind_2631_);
v___x_2683_ = lean_apply_4(v_toBind_2631_, lean_box(0), lean_box(0), v___y_2682_, v___f_2632_);
v___x_2684_ = lean_apply_4(v_toBind_2631_, lean_box(0), lean_box(0), v___x_2683_, v___f_2680_);
return v___x_2684_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__46___boxed(lean_object** _args){
lean_object* v___x_2869_ = _args[0];
lean_object* v_toPure_2870_ = _args[1];
lean_object* v_toBind_2871_ = _args[2];
lean_object* v___f_2872_ = _args[3];
lean_object* v___x_2873_ = _args[4];
lean_object* v___x_2874_ = _args[5];
lean_object* v_inst_2875_ = _args[6];
lean_object* v___x_2876_ = _args[7];
lean_object* v_toMonadExceptOf_2877_ = _args[8];
lean_object* v___x_2878_ = _args[9];
lean_object* v_useSplitter_2879_ = _args[10];
lean_object* v_onAlt_2880_ = _args[11];
lean_object* v___f_2881_ = _args[12];
lean_object* v_fst_2882_ = _args[13];
lean_object* v_inst_2883_ = _args[14];
lean_object* v_inst_2884_ = _args[15];
lean_object* v_numDiscrEqs_2885_ = _args[16];
lean_object* v_next_2886_ = _args[17];
lean_object* v_acc_2887_ = _args[18];
lean_object* v_h_2888_ = _args[19];
lean_object* v_G_2889_ = _args[20];
_start:
{
uint8_t v___x_13967__boxed_2890_; uint8_t v_useSplitter_boxed_2891_; lean_object* v_res_2892_; 
v___x_13967__boxed_2890_ = lean_unbox(v___x_2878_);
v_useSplitter_boxed_2891_ = lean_unbox(v_useSplitter_2879_);
v_res_2892_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__46(v___x_2869_, v_toPure_2870_, v_toBind_2871_, v___f_2872_, v___x_2873_, v___x_2874_, v_inst_2875_, v___x_2876_, v_toMonadExceptOf_2877_, v___x_13967__boxed_2890_, v_useSplitter_boxed_2891_, v_onAlt_2880_, v___f_2881_, v_fst_2882_, v_inst_2883_, v_inst_2884_, v_numDiscrEqs_2885_, v_next_2886_, v_acc_2887_, v_h_2888_, v_G_2889_);
lean_dec(v___x_2874_);
lean_dec(v___x_2873_);
lean_dec(v___x_2869_);
return v_res_2892_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__47(lean_object* v_fst_2893_, lean_object* v_numParams_2894_, lean_object* v_numDiscrs_2895_, lean_object* v_altInfos_2896_, lean_object* v_uElimPos_x3f_2897_, lean_object* v_snd_2898_, lean_object* v_overlaps_2899_, lean_object* v_levels_2900_, lean_object* v_name_2901_, lean_object* v_params_x27_2902_, lean_object* v_fst_2903_, lean_object* v_discrs_x27_2904_, lean_object* v_fst_2905_, lean_object* v_toPure_2906_, lean_object* v_____do__lift_2907_){
_start:
{
lean_object* v_remaining_x27_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; lean_object* v___x_2911_; lean_object* v___x_2912_; 
v_remaining_x27_2908_ = l_Array_append___redArg(v_fst_2893_, v_____do__lift_2907_);
v___x_2909_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2909_, 0, v_numParams_2894_);
lean_ctor_set(v___x_2909_, 1, v_numDiscrs_2895_);
lean_ctor_set(v___x_2909_, 2, v_altInfos_2896_);
lean_ctor_set(v___x_2909_, 3, v_uElimPos_x3f_2897_);
lean_ctor_set(v___x_2909_, 4, v_snd_2898_);
lean_ctor_set(v___x_2909_, 5, v_overlaps_2899_);
v___x_2910_ = lean_array_mk(v_levels_2900_);
v___x_2911_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_2911_, 0, v___x_2909_);
lean_ctor_set(v___x_2911_, 1, v_name_2901_);
lean_ctor_set(v___x_2911_, 2, v___x_2910_);
lean_ctor_set(v___x_2911_, 3, v_params_x27_2902_);
lean_ctor_set(v___x_2911_, 4, v_fst_2903_);
lean_ctor_set(v___x_2911_, 5, v_discrs_x27_2904_);
lean_ctor_set(v___x_2911_, 6, v_fst_2905_);
lean_ctor_set(v___x_2911_, 7, v_remaining_x27_2908_);
v___x_2912_ = lean_apply_2(v_toPure_2906_, lean_box(0), v___x_2911_);
return v___x_2912_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__47___boxed(lean_object* v_fst_2913_, lean_object* v_numParams_2914_, lean_object* v_numDiscrs_2915_, lean_object* v_altInfos_2916_, lean_object* v_uElimPos_x3f_2917_, lean_object* v_snd_2918_, lean_object* v_overlaps_2919_, lean_object* v_levels_2920_, lean_object* v_name_2921_, lean_object* v_params_x27_2922_, lean_object* v_fst_2923_, lean_object* v_discrs_x27_2924_, lean_object* v_fst_2925_, lean_object* v_toPure_2926_, lean_object* v_____do__lift_2927_){
_start:
{
lean_object* v_res_2928_; 
v_res_2928_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__47(v_fst_2913_, v_numParams_2914_, v_numDiscrs_2915_, v_altInfos_2916_, v_uElimPos_x3f_2917_, v_snd_2918_, v_overlaps_2919_, v_levels_2920_, v_name_2921_, v_params_x27_2922_, v_fst_2923_, v_discrs_x27_2924_, v_fst_2925_, v_toPure_2926_, v_____do__lift_2927_);
lean_dec_ref(v_____do__lift_2927_);
return v_res_2928_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__48(lean_object* v_fst_2929_, lean_object* v_numParams_2930_, lean_object* v_numDiscrs_2931_, lean_object* v_altInfos_2932_, lean_object* v_uElimPos_x3f_2933_, lean_object* v_snd_2934_, lean_object* v_overlaps_2935_, lean_object* v_levels_2936_, lean_object* v_name_2937_, lean_object* v_params_x27_2938_, lean_object* v_fst_2939_, lean_object* v_discrs_x27_2940_, lean_object* v_toPure_2941_, lean_object* v_onRemaining_2942_, lean_object* v_remaining_2943_, lean_object* v_toBind_2944_, lean_object* v_____s_2945_){
_start:
{
lean_object* v_fst_2946_; lean_object* v___f_2947_; lean_object* v___x_2948_; lean_object* v___x_2949_; 
v_fst_2946_ = lean_ctor_get(v_____s_2945_, 0);
lean_inc(v_fst_2946_);
lean_dec_ref(v_____s_2945_);
v___f_2947_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__47___boxed), 15, 14);
lean_closure_set(v___f_2947_, 0, v_fst_2929_);
lean_closure_set(v___f_2947_, 1, v_numParams_2930_);
lean_closure_set(v___f_2947_, 2, v_numDiscrs_2931_);
lean_closure_set(v___f_2947_, 3, v_altInfos_2932_);
lean_closure_set(v___f_2947_, 4, v_uElimPos_x3f_2933_);
lean_closure_set(v___f_2947_, 5, v_snd_2934_);
lean_closure_set(v___f_2947_, 6, v_overlaps_2935_);
lean_closure_set(v___f_2947_, 7, v_levels_2936_);
lean_closure_set(v___f_2947_, 8, v_name_2937_);
lean_closure_set(v___f_2947_, 9, v_params_x27_2938_);
lean_closure_set(v___f_2947_, 10, v_fst_2939_);
lean_closure_set(v___f_2947_, 11, v_discrs_x27_2940_);
lean_closure_set(v___f_2947_, 12, v_fst_2946_);
lean_closure_set(v___f_2947_, 13, v_toPure_2941_);
v___x_2948_ = lean_apply_1(v_onRemaining_2942_, v_remaining_2943_);
v___x_2949_ = lean_apply_4(v_toBind_2944_, lean_box(0), lean_box(0), v___x_2948_, v___f_2947_);
return v___x_2949_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__48___boxed(lean_object** _args){
lean_object* v_fst_2950_ = _args[0];
lean_object* v_numParams_2951_ = _args[1];
lean_object* v_numDiscrs_2952_ = _args[2];
lean_object* v_altInfos_2953_ = _args[3];
lean_object* v_uElimPos_x3f_2954_ = _args[4];
lean_object* v_snd_2955_ = _args[5];
lean_object* v_overlaps_2956_ = _args[6];
lean_object* v_levels_2957_ = _args[7];
lean_object* v_name_2958_ = _args[8];
lean_object* v_params_x27_2959_ = _args[9];
lean_object* v_fst_2960_ = _args[10];
lean_object* v_discrs_x27_2961_ = _args[11];
lean_object* v_toPure_2962_ = _args[12];
lean_object* v_onRemaining_2963_ = _args[13];
lean_object* v_remaining_2964_ = _args[14];
lean_object* v_toBind_2965_ = _args[15];
lean_object* v_____s_2966_ = _args[16];
_start:
{
lean_object* v_res_2967_; 
v_res_2967_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__48(v_fst_2950_, v_numParams_2951_, v_numDiscrs_2952_, v_altInfos_2953_, v_uElimPos_x3f_2954_, v_snd_2955_, v_overlaps_2956_, v_levels_2957_, v_name_2958_, v_params_x27_2959_, v_fst_2960_, v_discrs_x27_2961_, v_toPure_2962_, v_onRemaining_2963_, v_remaining_2964_, v_toBind_2965_, v_____s_2966_);
return v_res_2967_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__49(lean_object* v_fst_2968_, lean_object* v_numParams_2969_, lean_object* v_numDiscrs_2970_, lean_object* v_altInfos_2971_, lean_object* v_uElimPos_x3f_2972_, lean_object* v_snd_2973_, lean_object* v_overlaps_2974_, lean_object* v_levels_2975_, lean_object* v_name_2976_, lean_object* v_params_x27_2977_, lean_object* v_fst_2978_, lean_object* v_discrs_x27_2979_, lean_object* v_toPure_2980_, lean_object* v_onRemaining_2981_, lean_object* v_remaining_2982_, lean_object* v_toBind_2983_, lean_object* v_altInfos_2984_, lean_object* v_origAltTypes_2985_, lean_object* v_alts_2986_, lean_object* v___x_2987_, lean_object* v___x_2988_, lean_object* v_remaining_x27_2989_, lean_object* v___f_2990_, lean_object* v_altTypes_2991_){
_start:
{
lean_object* v___f_2992_; lean_object* v___x_2993_; lean_object* v___x_2994_; lean_object* v___x_2995_; lean_object* v___x_2996_; lean_object* v___x_2997_; lean_object* v___x_2998_; lean_object* v___x_2999_; lean_object* v___x_3000_; lean_object* v___x_3001_; lean_object* v___x_3002_; lean_object* v___x_3003_; lean_object* v___x_3004_; lean_object* v___x_3005_; lean_object* v___x_3006_; lean_object* v___x_3007_; lean_object* v___x_3008_; 
lean_inc(v_toBind_2983_);
lean_inc_ref(v_altInfos_2971_);
v___f_2992_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__48___boxed), 17, 16);
lean_closure_set(v___f_2992_, 0, v_fst_2968_);
lean_closure_set(v___f_2992_, 1, v_numParams_2969_);
lean_closure_set(v___f_2992_, 2, v_numDiscrs_2970_);
lean_closure_set(v___f_2992_, 3, v_altInfos_2971_);
lean_closure_set(v___f_2992_, 4, v_uElimPos_x3f_2972_);
lean_closure_set(v___f_2992_, 5, v_snd_2973_);
lean_closure_set(v___f_2992_, 6, v_overlaps_2974_);
lean_closure_set(v___f_2992_, 7, v_levels_2975_);
lean_closure_set(v___f_2992_, 8, v_name_2976_);
lean_closure_set(v___f_2992_, 9, v_params_x27_2977_);
lean_closure_set(v___f_2992_, 10, v_fst_2978_);
lean_closure_set(v___f_2992_, 11, v_discrs_x27_2979_);
lean_closure_set(v___f_2992_, 12, v_toPure_2980_);
lean_closure_set(v___f_2992_, 13, v_onRemaining_2981_);
lean_closure_set(v___f_2992_, 14, v_remaining_2982_);
lean_closure_set(v___f_2992_, 15, v_toBind_2983_);
v___x_2993_ = lean_array_get_size(v_altInfos_2971_);
v___x_2994_ = lean_array_get_size(v_altInfos_2984_);
v___x_2995_ = lean_array_get_size(v_origAltTypes_2985_);
v___x_2996_ = lean_array_get_size(v_altTypes_2991_);
lean_inc_n(v___x_2987_, 5);
v___x_2997_ = l_Array_toSubarray___redArg(v_alts_2986_, v___x_2987_, v___x_2988_);
v___x_2998_ = l_Array_toSubarray___redArg(v_altInfos_2971_, v___x_2987_, v___x_2993_);
v___x_2999_ = l_Array_toSubarray___redArg(v_altInfos_2984_, v___x_2987_, v___x_2994_);
v___x_3000_ = l_Array_toSubarray___redArg(v_origAltTypes_2985_, v___x_2987_, v___x_2995_);
v___x_3001_ = l_Array_toSubarray___redArg(v_altTypes_2991_, v___x_2987_, v___x_2996_);
v___x_3002_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3002_, 0, v___x_3000_);
lean_ctor_set(v___x_3002_, 1, v___x_3001_);
v___x_3003_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3003_, 0, v___x_2999_);
lean_ctor_set(v___x_3003_, 1, v___x_3002_);
v___x_3004_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3004_, 0, v___x_2998_);
lean_ctor_set(v___x_3004_, 1, v___x_3003_);
v___x_3005_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3005_, 0, v___x_2997_);
lean_ctor_set(v___x_3005_, 1, v___x_3004_);
v___x_3006_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3006_, 0, v_remaining_x27_2989_);
lean_ctor_set(v___x_3006_, 1, v___x_3005_);
v___x_3007_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_2990_, v___x_2987_, v___x_3006_, lean_box(0));
v___x_3008_ = lean_apply_4(v_toBind_2983_, lean_box(0), lean_box(0), v___x_3007_, v___f_2992_);
return v___x_3008_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__49___boxed(lean_object** _args){
lean_object* v_fst_3009_ = _args[0];
lean_object* v_numParams_3010_ = _args[1];
lean_object* v_numDiscrs_3011_ = _args[2];
lean_object* v_altInfos_3012_ = _args[3];
lean_object* v_uElimPos_x3f_3013_ = _args[4];
lean_object* v_snd_3014_ = _args[5];
lean_object* v_overlaps_3015_ = _args[6];
lean_object* v_levels_3016_ = _args[7];
lean_object* v_name_3017_ = _args[8];
lean_object* v_params_x27_3018_ = _args[9];
lean_object* v_fst_3019_ = _args[10];
lean_object* v_discrs_x27_3020_ = _args[11];
lean_object* v_toPure_3021_ = _args[12];
lean_object* v_onRemaining_3022_ = _args[13];
lean_object* v_remaining_3023_ = _args[14];
lean_object* v_toBind_3024_ = _args[15];
lean_object* v_altInfos_3025_ = _args[16];
lean_object* v_origAltTypes_3026_ = _args[17];
lean_object* v_alts_3027_ = _args[18];
lean_object* v___x_3028_ = _args[19];
lean_object* v___x_3029_ = _args[20];
lean_object* v_remaining_x27_3030_ = _args[21];
lean_object* v___f_3031_ = _args[22];
lean_object* v_altTypes_3032_ = _args[23];
_start:
{
lean_object* v_res_3033_; 
v_res_3033_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__49(v_fst_3009_, v_numParams_3010_, v_numDiscrs_3011_, v_altInfos_3012_, v_uElimPos_x3f_3013_, v_snd_3014_, v_overlaps_3015_, v_levels_3016_, v_name_3017_, v_params_x27_3018_, v_fst_3019_, v_discrs_x27_3020_, v_toPure_3021_, v_onRemaining_3022_, v_remaining_3023_, v_toBind_3024_, v_altInfos_3025_, v_origAltTypes_3026_, v_alts_3027_, v___x_3028_, v___x_3029_, v_remaining_x27_3030_, v___f_3031_, v_altTypes_3032_);
return v_res_3033_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__50(lean_object* v___x_3034_, lean_object* v_aux2_3035_, lean_object* v_inst_3036_, lean_object* v_toBind_3037_, lean_object* v___f_3038_, lean_object* v_____r_3039_){
_start:
{
lean_object* v___x_3040_; lean_object* v___x_3041_; lean_object* v___x_3042_; 
v___x_3040_ = lean_alloc_closure((void*)(l_Lean_Meta_inferArgumentTypesN___boxed), 7, 2);
lean_closure_set(v___x_3040_, 0, v___x_3034_);
lean_closure_set(v___x_3040_, 1, v_aux2_3035_);
v___x_3041_ = lean_apply_2(v_inst_3036_, lean_box(0), v___x_3040_);
v___x_3042_ = lean_apply_4(v_toBind_3037_, lean_box(0), lean_box(0), v___x_3041_, v___f_3038_);
return v___x_3042_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__53___closed__1(void){
_start:
{
lean_object* v___x_3044_; lean_object* v___x_3045_; 
v___x_3044_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__53___closed__0));
v___x_3045_ = l_Lean_stringToMessageData(v___x_3044_);
return v___x_3045_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__53(lean_object* v_params_x27_3046_, lean_object* v_fst_3047_, lean_object* v_discrs_x27_3048_, lean_object* v_fst_3049_, lean_object* v_numParams_3050_, lean_object* v_numDiscrs_3051_, lean_object* v_altInfos_3052_, lean_object* v_snd_3053_, lean_object* v_overlaps_3054_, lean_object* v_toPure_3055_, lean_object* v_onRemaining_3056_, lean_object* v_remaining_3057_, lean_object* v_toBind_3058_, lean_object* v_origAltTypes_3059_, lean_object* v_alts_3060_, lean_object* v___x_3061_, lean_object* v___x_3062_, lean_object* v_remaining_x27_3063_, lean_object* v___f_3064_, lean_object* v_inst_3065_, lean_object* v___x_3066_, uint8_t v___x_3067_, lean_object* v_liftWith_3068_, lean_object* v_restoreM_3069_, lean_object* v_splitter_3070_){
_start:
{
lean_object* v_name_3071_; lean_object* v_levels_3072_; lean_object* v_uElimPos_x3f_3073_; lean_object* v_altInfos_3074_; lean_object* v___x_3075_; lean_object* v_aux2_3076_; lean_object* v_aux2_3077_; lean_object* v_aux2_3078_; lean_object* v___x_3079_; lean_object* v___f_3080_; lean_object* v___f_3081_; lean_object* v___x_3082_; lean_object* v___x_3083_; lean_object* v___x_3084_; lean_object* v___f_3085_; lean_object* v___x_3086_; lean_object* v___x_3087_; lean_object* v___x_3088_; lean_object* v___f_3089_; lean_object* v___x_3090_; lean_object* v___x_3091_; lean_object* v___x_3092_; lean_object* v___x_3093_; 
v_name_3071_ = lean_ctor_get(v_splitter_3070_, 0);
lean_inc_n(v_name_3071_, 2);
v_levels_3072_ = lean_ctor_get(v_splitter_3070_, 1);
lean_inc_n(v_levels_3072_, 2);
v_uElimPos_x3f_3073_ = lean_ctor_get(v_splitter_3070_, 2);
lean_inc(v_uElimPos_x3f_3073_);
v_altInfos_3074_ = lean_ctor_get(v_splitter_3070_, 3);
lean_inc_ref(v_altInfos_3074_);
lean_dec_ref(v_splitter_3070_);
v___x_3075_ = l_Lean_mkConst(v_name_3071_, v_levels_3072_);
v_aux2_3076_ = l_Lean_mkAppN(v___x_3075_, v_params_x27_3046_);
lean_inc_ref(v_fst_3047_);
v_aux2_3077_ = l_Lean_Expr_app___override(v_aux2_3076_, v_fst_3047_);
v_aux2_3078_ = l_Lean_mkAppN(v_aux2_3077_, v_discrs_x27_3048_);
lean_inc_ref_n(v_aux2_3078_, 2);
v___x_3079_ = l_Lean_indentExpr(v_aux2_3078_);
lean_inc(v___x_3062_);
lean_inc_n(v_toBind_3058_, 3);
v___f_3080_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__49___boxed), 24, 23);
lean_closure_set(v___f_3080_, 0, v_fst_3049_);
lean_closure_set(v___f_3080_, 1, v_numParams_3050_);
lean_closure_set(v___f_3080_, 2, v_numDiscrs_3051_);
lean_closure_set(v___f_3080_, 3, v_altInfos_3052_);
lean_closure_set(v___f_3080_, 4, v_uElimPos_x3f_3073_);
lean_closure_set(v___f_3080_, 5, v_snd_3053_);
lean_closure_set(v___f_3080_, 6, v_overlaps_3054_);
lean_closure_set(v___f_3080_, 7, v_levels_3072_);
lean_closure_set(v___f_3080_, 8, v_name_3071_);
lean_closure_set(v___f_3080_, 9, v_params_x27_3046_);
lean_closure_set(v___f_3080_, 10, v_fst_3047_);
lean_closure_set(v___f_3080_, 11, v_discrs_x27_3048_);
lean_closure_set(v___f_3080_, 12, v_toPure_3055_);
lean_closure_set(v___f_3080_, 13, v_onRemaining_3056_);
lean_closure_set(v___f_3080_, 14, v_remaining_3057_);
lean_closure_set(v___f_3080_, 15, v_toBind_3058_);
lean_closure_set(v___f_3080_, 16, v_altInfos_3074_);
lean_closure_set(v___f_3080_, 17, v_origAltTypes_3059_);
lean_closure_set(v___f_3080_, 18, v_alts_3060_);
lean_closure_set(v___f_3080_, 19, v___x_3061_);
lean_closure_set(v___f_3080_, 20, v___x_3062_);
lean_closure_set(v___f_3080_, 21, v_remaining_x27_3063_);
lean_closure_set(v___f_3080_, 22, v___f_3064_);
lean_inc(v_inst_3065_);
v___f_3081_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__50), 6, 5);
lean_closure_set(v___f_3081_, 0, v___x_3062_);
lean_closure_set(v___f_3081_, 1, v_aux2_3078_);
lean_closure_set(v___f_3081_, 2, v_inst_3065_);
lean_closure_set(v___f_3081_, 3, v_toBind_3058_);
lean_closure_set(v___f_3081_, 4, v___f_3080_);
v___x_3082_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__53___closed__1, &l_Lean_Meta_MatcherApp_transform___redArg___lam__53___closed__1_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__53___closed__1);
v___x_3083_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3083_, 0, v___x_3082_);
lean_ctor_set(v___x_3083_, 1, v___x_3079_);
v___x_3084_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3084_, 0, v___x_3083_);
lean_ctor_set(v___x_3084_, 1, v___x_3066_);
v___f_3085_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__32), 2, 1);
lean_closure_set(v___f_3085_, 0, v___x_3084_);
v___x_3086_ = lean_box(v___x_3067_);
v___x_3087_ = lean_alloc_closure((void*)(l_Lean_Meta_check___boxed), 7, 2);
lean_closure_set(v___x_3087_, 0, v_aux2_3078_);
lean_closure_set(v___x_3087_, 1, v___x_3086_);
v___x_3088_ = lean_apply_2(v_inst_3065_, lean_box(0), v___x_3087_);
v___f_3089_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__33___boxed), 8, 2);
lean_closure_set(v___f_3089_, 0, v___x_3088_);
lean_closure_set(v___f_3089_, 1, v___f_3085_);
v___x_3090_ = lean_apply_2(v_liftWith_3068_, lean_box(0), v___f_3089_);
v___x_3091_ = lean_apply_1(v_restoreM_3069_, lean_box(0));
v___x_3092_ = lean_apply_4(v_toBind_3058_, lean_box(0), lean_box(0), v___x_3090_, v___x_3091_);
v___x_3093_ = lean_apply_4(v_toBind_3058_, lean_box(0), lean_box(0), v___x_3092_, v___f_3081_);
return v___x_3093_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__53___boxed(lean_object** _args){
lean_object* v_params_x27_3094_ = _args[0];
lean_object* v_fst_3095_ = _args[1];
lean_object* v_discrs_x27_3096_ = _args[2];
lean_object* v_fst_3097_ = _args[3];
lean_object* v_numParams_3098_ = _args[4];
lean_object* v_numDiscrs_3099_ = _args[5];
lean_object* v_altInfos_3100_ = _args[6];
lean_object* v_snd_3101_ = _args[7];
lean_object* v_overlaps_3102_ = _args[8];
lean_object* v_toPure_3103_ = _args[9];
lean_object* v_onRemaining_3104_ = _args[10];
lean_object* v_remaining_3105_ = _args[11];
lean_object* v_toBind_3106_ = _args[12];
lean_object* v_origAltTypes_3107_ = _args[13];
lean_object* v_alts_3108_ = _args[14];
lean_object* v___x_3109_ = _args[15];
lean_object* v___x_3110_ = _args[16];
lean_object* v_remaining_x27_3111_ = _args[17];
lean_object* v___f_3112_ = _args[18];
lean_object* v_inst_3113_ = _args[19];
lean_object* v___x_3114_ = _args[20];
lean_object* v___x_3115_ = _args[21];
lean_object* v_liftWith_3116_ = _args[22];
lean_object* v_restoreM_3117_ = _args[23];
lean_object* v_splitter_3118_ = _args[24];
_start:
{
uint8_t v___x_14492__boxed_3119_; lean_object* v_res_3120_; 
v___x_14492__boxed_3119_ = lean_unbox(v___x_3115_);
v_res_3120_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__53(v_params_x27_3094_, v_fst_3095_, v_discrs_x27_3096_, v_fst_3097_, v_numParams_3098_, v_numDiscrs_3099_, v_altInfos_3100_, v_snd_3101_, v_overlaps_3102_, v_toPure_3103_, v_onRemaining_3104_, v_remaining_3105_, v_toBind_3106_, v_origAltTypes_3107_, v_alts_3108_, v___x_3109_, v___x_3110_, v_remaining_x27_3111_, v___f_3112_, v_inst_3113_, v___x_3114_, v___x_14492__boxed_3119_, v_liftWith_3116_, v_restoreM_3117_, v_splitter_3118_);
return v_res_3120_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__51(lean_object* v_params_x27_3121_, lean_object* v_fst_3122_, lean_object* v_discrs_x27_3123_, lean_object* v_fst_3124_, lean_object* v_numParams_3125_, lean_object* v_numDiscrs_3126_, lean_object* v_altInfos_3127_, lean_object* v_snd_3128_, lean_object* v_overlaps_3129_, lean_object* v_toPure_3130_, lean_object* v_onRemaining_3131_, lean_object* v_remaining_3132_, lean_object* v_toBind_3133_, lean_object* v_alts_3134_, lean_object* v___x_3135_, lean_object* v___x_3136_, lean_object* v_remaining_x27_3137_, lean_object* v___f_3138_, lean_object* v_inst_3139_, lean_object* v___x_3140_, uint8_t v___x_3141_, lean_object* v_liftWith_3142_, lean_object* v_restoreM_3143_, lean_object* v_matcherName_3144_, lean_object* v___x_3145_, lean_object* v_origAltTypes_3146_){
_start:
{
lean_object* v___x_3147_; lean_object* v___f_3148_; lean_object* v___x_3149_; lean_object* v___x_3150_; lean_object* v___x_3151_; 
v___x_3147_ = lean_box(v___x_3141_);
lean_inc(v_inst_3139_);
lean_inc(v_toBind_3133_);
v___f_3148_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__53___boxed), 25, 24);
lean_closure_set(v___f_3148_, 0, v_params_x27_3121_);
lean_closure_set(v___f_3148_, 1, v_fst_3122_);
lean_closure_set(v___f_3148_, 2, v_discrs_x27_3123_);
lean_closure_set(v___f_3148_, 3, v_fst_3124_);
lean_closure_set(v___f_3148_, 4, v_numParams_3125_);
lean_closure_set(v___f_3148_, 5, v_numDiscrs_3126_);
lean_closure_set(v___f_3148_, 6, v_altInfos_3127_);
lean_closure_set(v___f_3148_, 7, v_snd_3128_);
lean_closure_set(v___f_3148_, 8, v_overlaps_3129_);
lean_closure_set(v___f_3148_, 9, v_toPure_3130_);
lean_closure_set(v___f_3148_, 10, v_onRemaining_3131_);
lean_closure_set(v___f_3148_, 11, v_remaining_3132_);
lean_closure_set(v___f_3148_, 12, v_toBind_3133_);
lean_closure_set(v___f_3148_, 13, v_origAltTypes_3146_);
lean_closure_set(v___f_3148_, 14, v_alts_3134_);
lean_closure_set(v___f_3148_, 15, v___x_3135_);
lean_closure_set(v___f_3148_, 16, v___x_3136_);
lean_closure_set(v___f_3148_, 17, v_remaining_x27_3137_);
lean_closure_set(v___f_3148_, 18, v___f_3138_);
lean_closure_set(v___f_3148_, 19, v_inst_3139_);
lean_closure_set(v___f_3148_, 20, v___x_3140_);
lean_closure_set(v___f_3148_, 21, v___x_3147_);
lean_closure_set(v___f_3148_, 22, v_liftWith_3142_);
lean_closure_set(v___f_3148_, 23, v_restoreM_3143_);
v___x_3149_ = lean_alloc_closure((void*)(l_Lean_Meta_Match_getSplitter___boxed), 7, 2);
lean_closure_set(v___x_3149_, 0, v_matcherName_3144_);
lean_closure_set(v___x_3149_, 1, v___x_3145_);
v___x_3150_ = lean_apply_2(v_inst_3139_, lean_box(0), v___x_3149_);
v___x_3151_ = lean_apply_4(v_toBind_3133_, lean_box(0), lean_box(0), v___x_3150_, v___f_3148_);
return v___x_3151_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__51___boxed(lean_object** _args){
lean_object* v_params_x27_3152_ = _args[0];
lean_object* v_fst_3153_ = _args[1];
lean_object* v_discrs_x27_3154_ = _args[2];
lean_object* v_fst_3155_ = _args[3];
lean_object* v_numParams_3156_ = _args[4];
lean_object* v_numDiscrs_3157_ = _args[5];
lean_object* v_altInfos_3158_ = _args[6];
lean_object* v_snd_3159_ = _args[7];
lean_object* v_overlaps_3160_ = _args[8];
lean_object* v_toPure_3161_ = _args[9];
lean_object* v_onRemaining_3162_ = _args[10];
lean_object* v_remaining_3163_ = _args[11];
lean_object* v_toBind_3164_ = _args[12];
lean_object* v_alts_3165_ = _args[13];
lean_object* v___x_3166_ = _args[14];
lean_object* v___x_3167_ = _args[15];
lean_object* v_remaining_x27_3168_ = _args[16];
lean_object* v___f_3169_ = _args[17];
lean_object* v_inst_3170_ = _args[18];
lean_object* v___x_3171_ = _args[19];
lean_object* v___x_3172_ = _args[20];
lean_object* v_liftWith_3173_ = _args[21];
lean_object* v_restoreM_3174_ = _args[22];
lean_object* v_matcherName_3175_ = _args[23];
lean_object* v___x_3176_ = _args[24];
lean_object* v_origAltTypes_3177_ = _args[25];
_start:
{
uint8_t v___x_14551__boxed_3178_; lean_object* v_res_3179_; 
v___x_14551__boxed_3178_ = lean_unbox(v___x_3172_);
v_res_3179_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__51(v_params_x27_3152_, v_fst_3153_, v_discrs_x27_3154_, v_fst_3155_, v_numParams_3156_, v_numDiscrs_3157_, v_altInfos_3158_, v_snd_3159_, v_overlaps_3160_, v_toPure_3161_, v_onRemaining_3162_, v_remaining_3163_, v_toBind_3164_, v_alts_3165_, v___x_3166_, v___x_3167_, v_remaining_x27_3168_, v___f_3169_, v_inst_3170_, v___x_3171_, v___x_14551__boxed_3178_, v_liftWith_3173_, v_restoreM_3174_, v_matcherName_3175_, v___x_3176_, v_origAltTypes_3177_);
return v_res_3179_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__52(lean_object* v_alts_3180_, lean_object* v_toPure_3181_, lean_object* v_toBind_3182_, lean_object* v___f_3183_, lean_object* v___x_3184_, lean_object* v___x_3185_, lean_object* v_inst_3186_, lean_object* v___x_3187_, lean_object* v_toMonadExceptOf_3188_, uint8_t v___x_3189_, uint8_t v_useSplitter_3190_, lean_object* v_onAlt_3191_, lean_object* v___f_3192_, lean_object* v_fst_3193_, lean_object* v_inst_3194_, lean_object* v_inst_3195_, lean_object* v_numDiscrEqs_3196_, lean_object* v_params_x27_3197_, lean_object* v_fst_3198_, lean_object* v_discrs_x27_3199_, lean_object* v_fst_3200_, lean_object* v_numParams_3201_, lean_object* v_numDiscrs_3202_, lean_object* v_altInfos_3203_, lean_object* v_snd_3204_, lean_object* v_overlaps_3205_, lean_object* v_onRemaining_3206_, lean_object* v_remaining_3207_, lean_object* v_remaining_x27_3208_, lean_object* v___x_3209_, uint8_t v___x_3210_, lean_object* v_liftWith_3211_, lean_object* v_restoreM_3212_, lean_object* v_matcherName_3213_, lean_object* v___x_3214_, lean_object* v_aux1_3215_, lean_object* v_____r_3216_){
_start:
{
lean_object* v___x_3217_; lean_object* v___x_3218_; lean_object* v___x_3219_; lean_object* v___f_3220_; lean_object* v___x_3221_; lean_object* v___f_3222_; lean_object* v___x_3223_; lean_object* v___x_3224_; lean_object* v___x_3225_; 
v___x_3217_ = lean_array_get_size(v_alts_3180_);
v___x_3218_ = lean_box(v___x_3189_);
v___x_3219_ = lean_box(v_useSplitter_3190_);
lean_inc_n(v_inst_3186_, 2);
lean_inc(v___x_3184_);
lean_inc_n(v_toBind_3182_, 2);
lean_inc(v_toPure_3181_);
v___f_3220_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__46___boxed), 21, 17);
lean_closure_set(v___f_3220_, 0, v___x_3217_);
lean_closure_set(v___f_3220_, 1, v_toPure_3181_);
lean_closure_set(v___f_3220_, 2, v_toBind_3182_);
lean_closure_set(v___f_3220_, 3, v___f_3183_);
lean_closure_set(v___f_3220_, 4, v___x_3184_);
lean_closure_set(v___f_3220_, 5, v___x_3185_);
lean_closure_set(v___f_3220_, 6, v_inst_3186_);
lean_closure_set(v___f_3220_, 7, v___x_3187_);
lean_closure_set(v___f_3220_, 8, v_toMonadExceptOf_3188_);
lean_closure_set(v___f_3220_, 9, v___x_3218_);
lean_closure_set(v___f_3220_, 10, v___x_3219_);
lean_closure_set(v___f_3220_, 11, v_onAlt_3191_);
lean_closure_set(v___f_3220_, 12, v___f_3192_);
lean_closure_set(v___f_3220_, 13, v_fst_3193_);
lean_closure_set(v___f_3220_, 14, v_inst_3194_);
lean_closure_set(v___f_3220_, 15, v_inst_3195_);
lean_closure_set(v___f_3220_, 16, v_numDiscrEqs_3196_);
v___x_3221_ = lean_box(v___x_3210_);
v___f_3222_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__51___boxed), 26, 25);
lean_closure_set(v___f_3222_, 0, v_params_x27_3197_);
lean_closure_set(v___f_3222_, 1, v_fst_3198_);
lean_closure_set(v___f_3222_, 2, v_discrs_x27_3199_);
lean_closure_set(v___f_3222_, 3, v_fst_3200_);
lean_closure_set(v___f_3222_, 4, v_numParams_3201_);
lean_closure_set(v___f_3222_, 5, v_numDiscrs_3202_);
lean_closure_set(v___f_3222_, 6, v_altInfos_3203_);
lean_closure_set(v___f_3222_, 7, v_snd_3204_);
lean_closure_set(v___f_3222_, 8, v_overlaps_3205_);
lean_closure_set(v___f_3222_, 9, v_toPure_3181_);
lean_closure_set(v___f_3222_, 10, v_onRemaining_3206_);
lean_closure_set(v___f_3222_, 11, v_remaining_3207_);
lean_closure_set(v___f_3222_, 12, v_toBind_3182_);
lean_closure_set(v___f_3222_, 13, v_alts_3180_);
lean_closure_set(v___f_3222_, 14, v___x_3184_);
lean_closure_set(v___f_3222_, 15, v___x_3217_);
lean_closure_set(v___f_3222_, 16, v_remaining_x27_3208_);
lean_closure_set(v___f_3222_, 17, v___f_3220_);
lean_closure_set(v___f_3222_, 18, v_inst_3186_);
lean_closure_set(v___f_3222_, 19, v___x_3209_);
lean_closure_set(v___f_3222_, 20, v___x_3221_);
lean_closure_set(v___f_3222_, 21, v_liftWith_3211_);
lean_closure_set(v___f_3222_, 22, v_restoreM_3212_);
lean_closure_set(v___f_3222_, 23, v_matcherName_3213_);
lean_closure_set(v___f_3222_, 24, v___x_3214_);
v___x_3223_ = lean_alloc_closure((void*)(l_Lean_Meta_inferArgumentTypesN___boxed), 7, 2);
lean_closure_set(v___x_3223_, 0, v___x_3217_);
lean_closure_set(v___x_3223_, 1, v_aux1_3215_);
v___x_3224_ = lean_apply_2(v_inst_3186_, lean_box(0), v___x_3223_);
v___x_3225_ = lean_apply_4(v_toBind_3182_, lean_box(0), lean_box(0), v___x_3224_, v___f_3222_);
return v___x_3225_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__52___boxed(lean_object** _args){
lean_object* v_alts_3226_ = _args[0];
lean_object* v_toPure_3227_ = _args[1];
lean_object* v_toBind_3228_ = _args[2];
lean_object* v___f_3229_ = _args[3];
lean_object* v___x_3230_ = _args[4];
lean_object* v___x_3231_ = _args[5];
lean_object* v_inst_3232_ = _args[6];
lean_object* v___x_3233_ = _args[7];
lean_object* v_toMonadExceptOf_3234_ = _args[8];
lean_object* v___x_3235_ = _args[9];
lean_object* v_useSplitter_3236_ = _args[10];
lean_object* v_onAlt_3237_ = _args[11];
lean_object* v___f_3238_ = _args[12];
lean_object* v_fst_3239_ = _args[13];
lean_object* v_inst_3240_ = _args[14];
lean_object* v_inst_3241_ = _args[15];
lean_object* v_numDiscrEqs_3242_ = _args[16];
lean_object* v_params_x27_3243_ = _args[17];
lean_object* v_fst_3244_ = _args[18];
lean_object* v_discrs_x27_3245_ = _args[19];
lean_object* v_fst_3246_ = _args[20];
lean_object* v_numParams_3247_ = _args[21];
lean_object* v_numDiscrs_3248_ = _args[22];
lean_object* v_altInfos_3249_ = _args[23];
lean_object* v_snd_3250_ = _args[24];
lean_object* v_overlaps_3251_ = _args[25];
lean_object* v_onRemaining_3252_ = _args[26];
lean_object* v_remaining_3253_ = _args[27];
lean_object* v_remaining_x27_3254_ = _args[28];
lean_object* v___x_3255_ = _args[29];
lean_object* v___x_3256_ = _args[30];
lean_object* v_liftWith_3257_ = _args[31];
lean_object* v_restoreM_3258_ = _args[32];
lean_object* v_matcherName_3259_ = _args[33];
lean_object* v___x_3260_ = _args[34];
lean_object* v_aux1_3261_ = _args[35];
lean_object* v_____r_3262_ = _args[36];
_start:
{
uint8_t v___x_14586__boxed_3263_; uint8_t v_useSplitter_boxed_3264_; uint8_t v___x_14593__boxed_3265_; lean_object* v_res_3266_; 
v___x_14586__boxed_3263_ = lean_unbox(v___x_3235_);
v_useSplitter_boxed_3264_ = lean_unbox(v_useSplitter_3236_);
v___x_14593__boxed_3265_ = lean_unbox(v___x_3256_);
v_res_3266_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__52(v_alts_3226_, v_toPure_3227_, v_toBind_3228_, v___f_3229_, v___x_3230_, v___x_3231_, v_inst_3232_, v___x_3233_, v_toMonadExceptOf_3234_, v___x_14586__boxed_3263_, v_useSplitter_boxed_3264_, v_onAlt_3237_, v___f_3238_, v_fst_3239_, v_inst_3240_, v_inst_3241_, v_numDiscrEqs_3242_, v_params_x27_3243_, v_fst_3244_, v_discrs_x27_3245_, v_fst_3246_, v_numParams_3247_, v_numDiscrs_3248_, v_altInfos_3249_, v_snd_3250_, v_overlaps_3251_, v_onRemaining_3252_, v_remaining_3253_, v_remaining_x27_3254_, v___x_3255_, v___x_14593__boxed_3265_, v_liftWith_3257_, v_restoreM_3258_, v_matcherName_3259_, v___x_3260_, v_aux1_3261_, v_____r_3262_);
return v_res_3266_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__1(void){
_start:
{
lean_object* v___x_3268_; lean_object* v___x_3269_; 
v___x_3268_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__0));
v___x_3269_ = l_Lean_stringToMessageData(v___x_3268_);
return v___x_3269_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__3(void){
_start:
{
lean_object* v___x_3271_; lean_object* v___x_3272_; 
v___x_3271_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__2));
v___x_3272_ = l_Lean_stringToMessageData(v___x_3271_);
return v___x_3272_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__5(void){
_start:
{
lean_object* v___x_3274_; lean_object* v___x_3275_; 
v___x_3274_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__4));
v___x_3275_ = l_Lean_stringToMessageData(v___x_3274_);
return v___x_3275_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__55(lean_object* v_numParams_3276_, lean_object* v_numDiscrs_3277_, lean_object* v_altInfos_3278_, lean_object* v_uElimPos_x3f_3279_, lean_object* v_snd_3280_, lean_object* v_overlaps_3281_, lean_object* v_matcherName_3282_, lean_object* v_matcherLevels_3283_, lean_object* v_params_x27_3284_, lean_object* v_fst_3285_, lean_object* v_discrs_x27_3286_, lean_object* v_toPure_3287_, lean_object* v_onRemaining_3288_, lean_object* v_remaining_3289_, lean_object* v_toBind_3290_, lean_object* v_inst_3291_, lean_object* v_alts_3292_, lean_object* v___f_3293_, uint8_t v___x_3294_, lean_object* v_inst_3295_, lean_object* v_remaining_x27_3296_, lean_object* v_onAlt_3297_, lean_object* v_inst_3298_, lean_object* v___f_3299_, lean_object* v_matcherApp_3300_, lean_object* v___x_3301_, uint8_t v_useSplitter_3302_, uint8_t v_isCasesOn_3303_, lean_object* v___f_3304_, lean_object* v___x_3305_, lean_object* v___x_3306_, lean_object* v_toMonadExceptOf_3307_, lean_object* v___f_3308_, lean_object* v_numDiscrEqs_3309_, lean_object* v_____s_3310_){
_start:
{
lean_object* v_snd_3311_; lean_object* v_fst_3312_; lean_object* v___x_3314_; uint8_t v_isShared_3315_; uint8_t v_isSharedCheck_3378_; 
v_snd_3311_ = lean_ctor_get(v_____s_3310_, 1);
v_fst_3312_ = lean_ctor_get(v_____s_3310_, 0);
v_isSharedCheck_3378_ = !lean_is_exclusive(v_____s_3310_);
if (v_isSharedCheck_3378_ == 0)
{
v___x_3314_ = v_____s_3310_;
v_isShared_3315_ = v_isSharedCheck_3378_;
goto v_resetjp_3313_;
}
else
{
lean_inc(v_snd_3311_);
lean_inc(v_fst_3312_);
lean_dec(v_____s_3310_);
v___x_3314_ = lean_box(0);
v_isShared_3315_ = v_isSharedCheck_3378_;
goto v_resetjp_3313_;
}
v_resetjp_3313_:
{
lean_object* v_fst_3316_; lean_object* v___x_3318_; uint8_t v_isShared_3319_; uint8_t v_isSharedCheck_3376_; 
v_fst_3316_ = lean_ctor_get(v_snd_3311_, 0);
v_isSharedCheck_3376_ = !lean_is_exclusive(v_snd_3311_);
if (v_isSharedCheck_3376_ == 0)
{
lean_object* v_unused_3377_; 
v_unused_3377_ = lean_ctor_get(v_snd_3311_, 1);
lean_dec(v_unused_3377_);
v___x_3318_ = v_snd_3311_;
v_isShared_3319_ = v_isSharedCheck_3376_;
goto v_resetjp_3317_;
}
else
{
lean_inc(v_fst_3316_);
lean_dec(v_snd_3311_);
v___x_3318_ = lean_box(0);
v_isShared_3319_ = v_isSharedCheck_3376_;
goto v_resetjp_3317_;
}
v_resetjp_3317_:
{
lean_object* v___f_3320_; 
lean_inc(v_toBind_3290_);
lean_inc_ref(v_remaining_3289_);
lean_inc(v_onRemaining_3288_);
lean_inc(v_toPure_3287_);
lean_inc_ref(v_discrs_x27_3286_);
lean_inc_ref(v_fst_3285_);
lean_inc_ref(v_params_x27_3284_);
lean_inc_ref(v_matcherLevels_3283_);
lean_inc(v_matcherName_3282_);
lean_inc_ref(v_overlaps_3281_);
lean_inc_ref(v_snd_3280_);
lean_inc_ref(v_altInfos_3278_);
lean_inc(v_numDiscrs_3277_);
lean_inc(v_numParams_3276_);
lean_inc(v_fst_3312_);
v___f_3320_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__21___boxed), 17, 16);
lean_closure_set(v___f_3320_, 0, v_fst_3312_);
lean_closure_set(v___f_3320_, 1, v_numParams_3276_);
lean_closure_set(v___f_3320_, 2, v_numDiscrs_3277_);
lean_closure_set(v___f_3320_, 3, v_altInfos_3278_);
lean_closure_set(v___f_3320_, 4, v_uElimPos_x3f_3279_);
lean_closure_set(v___f_3320_, 5, v_snd_3280_);
lean_closure_set(v___f_3320_, 6, v_overlaps_3281_);
lean_closure_set(v___f_3320_, 7, v_matcherName_3282_);
lean_closure_set(v___f_3320_, 8, v_matcherLevels_3283_);
lean_closure_set(v___f_3320_, 9, v_params_x27_3284_);
lean_closure_set(v___f_3320_, 10, v_fst_3285_);
lean_closure_set(v___f_3320_, 11, v_discrs_x27_3286_);
lean_closure_set(v___f_3320_, 12, v_toPure_3287_);
lean_closure_set(v___f_3320_, 13, v_onRemaining_3288_);
lean_closure_set(v___f_3320_, 14, v_remaining_3289_);
lean_closure_set(v___f_3320_, 15, v_toBind_3290_);
if (v_useSplitter_3302_ == 0)
{
lean_del_object(v___x_3314_);
lean_dec(v_fst_3312_);
lean_dec(v_numDiscrEqs_3309_);
lean_dec(v___f_3308_);
lean_dec_ref(v_toMonadExceptOf_3307_);
lean_dec(v___x_3306_);
lean_dec(v___x_3305_);
lean_dec(v___f_3304_);
lean_dec_ref(v_remaining_3289_);
lean_dec(v_onRemaining_3288_);
lean_dec_ref(v_overlaps_3281_);
lean_dec_ref(v_snd_3280_);
lean_dec_ref(v_altInfos_3278_);
lean_dec(v_numDiscrs_3277_);
lean_dec(v_numParams_3276_);
goto v___jp_3321_;
}
else
{
if (v_isCasesOn_3303_ == 0)
{
lean_object* v_liftWith_3348_; lean_object* v_restoreM_3349_; lean_object* v___x_3350_; lean_object* v___x_3351_; lean_object* v_aux1_3352_; lean_object* v_aux1_3353_; lean_object* v_aux1_3354_; lean_object* v___x_3355_; lean_object* v___x_3356_; lean_object* v___x_3358_; 
lean_dec_ref(v___f_3320_);
lean_del_object(v___x_3318_);
lean_dec_ref(v_matcherApp_3300_);
lean_dec(v___f_3299_);
lean_dec(v___f_3293_);
v_liftWith_3348_ = lean_ctor_get(v_inst_3291_, 0);
lean_inc(v_liftWith_3348_);
v_restoreM_3349_ = lean_ctor_get(v_inst_3291_, 1);
lean_inc(v_restoreM_3349_);
v___x_3350_ = lean_array_to_list(v_matcherLevels_3283_);
lean_inc(v___x_3350_);
lean_inc(v_matcherName_3282_);
v___x_3351_ = l_Lean_mkConst(v_matcherName_3282_, v___x_3350_);
v_aux1_3352_ = l_Lean_mkAppN(v___x_3351_, v_params_x27_3284_);
lean_inc_ref(v_fst_3285_);
v_aux1_3353_ = l_Lean_Expr_app___override(v_aux1_3352_, v_fst_3285_);
v_aux1_3354_ = l_Lean_mkAppN(v_aux1_3353_, v_discrs_x27_3286_);
lean_inc_ref(v_aux1_3354_);
v___x_3355_ = l_Lean_indentExpr(v_aux1_3354_);
v___x_3356_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__3, &l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__3_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__3);
if (v_isShared_3315_ == 0)
{
lean_ctor_set_tag(v___x_3314_, 8);
lean_ctor_set(v___x_3314_, 1, v___x_3355_);
lean_ctor_set(v___x_3314_, 0, v___x_3356_);
v___x_3358_ = v___x_3314_;
goto v_reusejp_3357_;
}
else
{
lean_object* v_reuseFailAlloc_3375_; 
v_reuseFailAlloc_3375_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3375_, 0, v___x_3356_);
lean_ctor_set(v_reuseFailAlloc_3375_, 1, v___x_3355_);
v___x_3358_ = v_reuseFailAlloc_3375_;
goto v_reusejp_3357_;
}
v_reusejp_3357_:
{
lean_object* v___x_3359_; lean_object* v___x_3360_; lean_object* v___f_3361_; uint8_t v___x_3362_; lean_object* v___x_3363_; lean_object* v___x_3364_; lean_object* v___x_3365_; lean_object* v___f_3366_; lean_object* v___x_3367_; lean_object* v___x_3368_; lean_object* v___x_3369_; lean_object* v___f_3370_; lean_object* v___x_3371_; lean_object* v___x_3372_; lean_object* v___x_3373_; lean_object* v___x_3374_; 
v___x_3359_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__5, &l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__5_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__5);
v___x_3360_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3360_, 0, v___x_3358_);
lean_ctor_set(v___x_3360_, 1, v___x_3359_);
v___f_3361_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__32), 2, 1);
lean_closure_set(v___f_3361_, 0, v___x_3360_);
v___x_3362_ = 0;
v___x_3363_ = lean_box(v___x_3294_);
v___x_3364_ = lean_box(v_useSplitter_3302_);
v___x_3365_ = lean_box(v___x_3362_);
lean_inc_ref(v_aux1_3354_);
lean_inc(v_restoreM_3349_);
lean_inc(v_liftWith_3348_);
lean_inc(v_inst_3295_);
lean_inc_n(v_toBind_3290_, 2);
v___f_3366_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__52___boxed), 37, 36);
lean_closure_set(v___f_3366_, 0, v_alts_3292_);
lean_closure_set(v___f_3366_, 1, v_toPure_3287_);
lean_closure_set(v___f_3366_, 2, v_toBind_3290_);
lean_closure_set(v___f_3366_, 3, v___f_3304_);
lean_closure_set(v___f_3366_, 4, v___x_3301_);
lean_closure_set(v___f_3366_, 5, v___x_3305_);
lean_closure_set(v___f_3366_, 6, v_inst_3295_);
lean_closure_set(v___f_3366_, 7, v___x_3306_);
lean_closure_set(v___f_3366_, 8, v_toMonadExceptOf_3307_);
lean_closure_set(v___f_3366_, 9, v___x_3363_);
lean_closure_set(v___f_3366_, 10, v___x_3364_);
lean_closure_set(v___f_3366_, 11, v_onAlt_3297_);
lean_closure_set(v___f_3366_, 12, v___f_3308_);
lean_closure_set(v___f_3366_, 13, v_fst_3316_);
lean_closure_set(v___f_3366_, 14, v_inst_3291_);
lean_closure_set(v___f_3366_, 15, v_inst_3298_);
lean_closure_set(v___f_3366_, 16, v_numDiscrEqs_3309_);
lean_closure_set(v___f_3366_, 17, v_params_x27_3284_);
lean_closure_set(v___f_3366_, 18, v_fst_3285_);
lean_closure_set(v___f_3366_, 19, v_discrs_x27_3286_);
lean_closure_set(v___f_3366_, 20, v_fst_3312_);
lean_closure_set(v___f_3366_, 21, v_numParams_3276_);
lean_closure_set(v___f_3366_, 22, v_numDiscrs_3277_);
lean_closure_set(v___f_3366_, 23, v_altInfos_3278_);
lean_closure_set(v___f_3366_, 24, v_snd_3280_);
lean_closure_set(v___f_3366_, 25, v_overlaps_3281_);
lean_closure_set(v___f_3366_, 26, v_onRemaining_3288_);
lean_closure_set(v___f_3366_, 27, v_remaining_3289_);
lean_closure_set(v___f_3366_, 28, v_remaining_x27_3296_);
lean_closure_set(v___f_3366_, 29, v___x_3359_);
lean_closure_set(v___f_3366_, 30, v___x_3365_);
lean_closure_set(v___f_3366_, 31, v_liftWith_3348_);
lean_closure_set(v___f_3366_, 32, v_restoreM_3349_);
lean_closure_set(v___f_3366_, 33, v_matcherName_3282_);
lean_closure_set(v___f_3366_, 34, v___x_3350_);
lean_closure_set(v___f_3366_, 35, v_aux1_3354_);
v___x_3367_ = lean_box(v___x_3362_);
v___x_3368_ = lean_alloc_closure((void*)(l_Lean_Meta_check___boxed), 7, 2);
lean_closure_set(v___x_3368_, 0, v_aux1_3354_);
lean_closure_set(v___x_3368_, 1, v___x_3367_);
v___x_3369_ = lean_apply_2(v_inst_3295_, lean_box(0), v___x_3368_);
v___f_3370_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__33___boxed), 8, 2);
lean_closure_set(v___f_3370_, 0, v___x_3369_);
lean_closure_set(v___f_3370_, 1, v___f_3361_);
v___x_3371_ = lean_apply_2(v_liftWith_3348_, lean_box(0), v___f_3370_);
v___x_3372_ = lean_apply_1(v_restoreM_3349_, lean_box(0));
v___x_3373_ = lean_apply_4(v_toBind_3290_, lean_box(0), lean_box(0), v___x_3371_, v___x_3372_);
v___x_3374_ = lean_apply_4(v_toBind_3290_, lean_box(0), lean_box(0), v___x_3373_, v___f_3366_);
return v___x_3374_;
}
}
else
{
lean_del_object(v___x_3314_);
lean_dec(v_fst_3312_);
lean_dec(v_numDiscrEqs_3309_);
lean_dec(v___f_3308_);
lean_dec_ref(v_toMonadExceptOf_3307_);
lean_dec(v___x_3306_);
lean_dec(v___x_3305_);
lean_dec(v___f_3304_);
lean_dec_ref(v_remaining_3289_);
lean_dec(v_onRemaining_3288_);
lean_dec_ref(v_overlaps_3281_);
lean_dec_ref(v_snd_3280_);
lean_dec_ref(v_altInfos_3278_);
lean_dec(v_numDiscrs_3277_);
lean_dec(v_numParams_3276_);
goto v___jp_3321_;
}
}
v___jp_3321_:
{
lean_object* v_liftWith_3322_; lean_object* v_restoreM_3323_; lean_object* v___x_3324_; lean_object* v___x_3325_; lean_object* v_aux_3326_; lean_object* v_aux_3327_; lean_object* v_aux_3328_; lean_object* v___x_3329_; uint8_t v___x_3330_; lean_object* v___x_3331_; lean_object* v___x_3332_; lean_object* v___f_3333_; lean_object* v___x_3334_; lean_object* v___x_3336_; 
v_liftWith_3322_ = lean_ctor_get(v_inst_3291_, 0);
lean_inc(v_liftWith_3322_);
v_restoreM_3323_ = lean_ctor_get(v_inst_3291_, 1);
lean_inc(v_restoreM_3323_);
v___x_3324_ = lean_array_to_list(v_matcherLevels_3283_);
v___x_3325_ = l_Lean_mkConst(v_matcherName_3282_, v___x_3324_);
v_aux_3326_ = l_Lean_mkAppN(v___x_3325_, v_params_x27_3284_);
lean_dec_ref(v_params_x27_3284_);
v_aux_3327_ = l_Lean_Expr_app___override(v_aux_3326_, v_fst_3285_);
v_aux_3328_ = l_Lean_mkAppN(v_aux_3327_, v_discrs_x27_3286_);
lean_dec_ref(v_discrs_x27_3286_);
lean_inc_ref_n(v_aux_3328_, 2);
v___x_3329_ = l_Lean_indentExpr(v_aux_3328_);
v___x_3330_ = 1;
v___x_3331_ = lean_box(v___x_3294_);
v___x_3332_ = lean_box(v___x_3330_);
lean_inc(v_inst_3295_);
lean_inc(v_toBind_3290_);
v___f_3333_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__31___boxed), 18, 17);
lean_closure_set(v___f_3333_, 0, v_alts_3292_);
lean_closure_set(v___f_3333_, 1, v_toPure_3287_);
lean_closure_set(v___f_3333_, 2, v_toBind_3290_);
lean_closure_set(v___f_3333_, 3, v___f_3293_);
lean_closure_set(v___f_3333_, 4, v___x_3331_);
lean_closure_set(v___f_3333_, 5, v___x_3332_);
lean_closure_set(v___f_3333_, 6, v_inst_3295_);
lean_closure_set(v___f_3333_, 7, v_remaining_x27_3296_);
lean_closure_set(v___f_3333_, 8, v_onAlt_3297_);
lean_closure_set(v___f_3333_, 9, v_inst_3291_);
lean_closure_set(v___f_3333_, 10, v_inst_3298_);
lean_closure_set(v___f_3333_, 11, v___f_3299_);
lean_closure_set(v___f_3333_, 12, v_fst_3316_);
lean_closure_set(v___f_3333_, 13, v_matcherApp_3300_);
lean_closure_set(v___f_3333_, 14, v___x_3301_);
lean_closure_set(v___f_3333_, 15, v___f_3320_);
lean_closure_set(v___f_3333_, 16, v_aux_3328_);
v___x_3334_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__1, &l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__1_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__1);
if (v_isShared_3319_ == 0)
{
lean_ctor_set_tag(v___x_3318_, 8);
lean_ctor_set(v___x_3318_, 1, v___x_3329_);
lean_ctor_set(v___x_3318_, 0, v___x_3334_);
v___x_3336_ = v___x_3318_;
goto v_reusejp_3335_;
}
else
{
lean_object* v_reuseFailAlloc_3347_; 
v_reuseFailAlloc_3347_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3347_, 0, v___x_3334_);
lean_ctor_set(v_reuseFailAlloc_3347_, 1, v___x_3329_);
v___x_3336_ = v_reuseFailAlloc_3347_;
goto v_reusejp_3335_;
}
v_reusejp_3335_:
{
lean_object* v___f_3337_; uint8_t v___x_3338_; lean_object* v___x_3339_; lean_object* v___x_3340_; lean_object* v___x_3341_; lean_object* v___f_3342_; lean_object* v___x_3343_; lean_object* v___x_3344_; lean_object* v___x_3345_; lean_object* v___x_3346_; 
v___f_3337_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__32), 2, 1);
lean_closure_set(v___f_3337_, 0, v___x_3336_);
v___x_3338_ = 0;
v___x_3339_ = lean_box(v___x_3338_);
v___x_3340_ = lean_alloc_closure((void*)(l_Lean_Meta_check___boxed), 7, 2);
lean_closure_set(v___x_3340_, 0, v_aux_3328_);
lean_closure_set(v___x_3340_, 1, v___x_3339_);
v___x_3341_ = lean_apply_2(v_inst_3295_, lean_box(0), v___x_3340_);
v___f_3342_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__33___boxed), 8, 2);
lean_closure_set(v___f_3342_, 0, v___x_3341_);
lean_closure_set(v___f_3342_, 1, v___f_3337_);
v___x_3343_ = lean_apply_2(v_liftWith_3322_, lean_box(0), v___f_3342_);
v___x_3344_ = lean_apply_1(v_restoreM_3323_, lean_box(0));
lean_inc(v_toBind_3290_);
v___x_3345_ = lean_apply_4(v_toBind_3290_, lean_box(0), lean_box(0), v___x_3343_, v___x_3344_);
v___x_3346_ = lean_apply_4(v_toBind_3290_, lean_box(0), lean_box(0), v___x_3345_, v___f_3333_);
return v___x_3346_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__55___boxed(lean_object** _args){
lean_object* v_numParams_3379_ = _args[0];
lean_object* v_numDiscrs_3380_ = _args[1];
lean_object* v_altInfos_3381_ = _args[2];
lean_object* v_uElimPos_x3f_3382_ = _args[3];
lean_object* v_snd_3383_ = _args[4];
lean_object* v_overlaps_3384_ = _args[5];
lean_object* v_matcherName_3385_ = _args[6];
lean_object* v_matcherLevels_3386_ = _args[7];
lean_object* v_params_x27_3387_ = _args[8];
lean_object* v_fst_3388_ = _args[9];
lean_object* v_discrs_x27_3389_ = _args[10];
lean_object* v_toPure_3390_ = _args[11];
lean_object* v_onRemaining_3391_ = _args[12];
lean_object* v_remaining_3392_ = _args[13];
lean_object* v_toBind_3393_ = _args[14];
lean_object* v_inst_3394_ = _args[15];
lean_object* v_alts_3395_ = _args[16];
lean_object* v___f_3396_ = _args[17];
lean_object* v___x_3397_ = _args[18];
lean_object* v_inst_3398_ = _args[19];
lean_object* v_remaining_x27_3399_ = _args[20];
lean_object* v_onAlt_3400_ = _args[21];
lean_object* v_inst_3401_ = _args[22];
lean_object* v___f_3402_ = _args[23];
lean_object* v_matcherApp_3403_ = _args[24];
lean_object* v___x_3404_ = _args[25];
lean_object* v_useSplitter_3405_ = _args[26];
lean_object* v_isCasesOn_3406_ = _args[27];
lean_object* v___f_3407_ = _args[28];
lean_object* v___x_3408_ = _args[29];
lean_object* v___x_3409_ = _args[30];
lean_object* v_toMonadExceptOf_3410_ = _args[31];
lean_object* v___f_3411_ = _args[32];
lean_object* v_numDiscrEqs_3412_ = _args[33];
lean_object* v_____s_3413_ = _args[34];
_start:
{
uint8_t v___x_14666__boxed_3414_; uint8_t v_useSplitter_boxed_3415_; uint8_t v_isCasesOn_boxed_3416_; lean_object* v_res_3417_; 
v___x_14666__boxed_3414_ = lean_unbox(v___x_3397_);
v_useSplitter_boxed_3415_ = lean_unbox(v_useSplitter_3405_);
v_isCasesOn_boxed_3416_ = lean_unbox(v_isCasesOn_3406_);
v_res_3417_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__55(v_numParams_3379_, v_numDiscrs_3380_, v_altInfos_3381_, v_uElimPos_x3f_3382_, v_snd_3383_, v_overlaps_3384_, v_matcherName_3385_, v_matcherLevels_3386_, v_params_x27_3387_, v_fst_3388_, v_discrs_x27_3389_, v_toPure_3390_, v_onRemaining_3391_, v_remaining_3392_, v_toBind_3393_, v_inst_3394_, v_alts_3395_, v___f_3396_, v___x_14666__boxed_3414_, v_inst_3398_, v_remaining_x27_3399_, v_onAlt_3400_, v_inst_3401_, v___f_3402_, v_matcherApp_3403_, v___x_3404_, v_useSplitter_boxed_3415_, v_isCasesOn_boxed_3416_, v___f_3407_, v___x_3408_, v___x_3409_, v_toMonadExceptOf_3410_, v___f_3411_, v_numDiscrEqs_3412_, v_____s_3413_);
return v_res_3417_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__54(lean_object* v_numParams_3418_, lean_object* v_numDiscrs_3419_, lean_object* v_altInfos_3420_, lean_object* v_uElimPos_x3f_3421_, lean_object* v_snd_3422_, lean_object* v_overlaps_3423_, lean_object* v_matcherName_3424_, lean_object* v_params_x27_3425_, lean_object* v_fst_3426_, lean_object* v_discrs_x27_3427_, lean_object* v_toPure_3428_, lean_object* v_onRemaining_3429_, lean_object* v_remaining_3430_, lean_object* v_toBind_3431_, lean_object* v_inst_3432_, lean_object* v_alts_3433_, lean_object* v___f_3434_, uint8_t v___x_3435_, lean_object* v_inst_3436_, lean_object* v_onAlt_3437_, lean_object* v_inst_3438_, lean_object* v___f_3439_, lean_object* v_matcherApp_3440_, uint8_t v_useSplitter_3441_, uint8_t v_isCasesOn_3442_, lean_object* v___f_3443_, lean_object* v___x_3444_, lean_object* v___x_3445_, lean_object* v_toMonadExceptOf_3446_, lean_object* v___f_3447_, lean_object* v_numDiscrEqs_3448_, lean_object* v_fst_3449_, lean_object* v___f_3450_, lean_object* v_matcherLevels_3451_){
_start:
{
lean_object* v___x_3452_; lean_object* v_remaining_x27_3453_; lean_object* v___x_3454_; lean_object* v___x_3455_; lean_object* v___x_3456_; lean_object* v___f_3457_; lean_object* v___x_3458_; lean_object* v___x_3459_; lean_object* v___x_3460_; lean_object* v___x_3461_; lean_object* v___x_3462_; lean_object* v___x_3463_; size_t v_sz_3464_; size_t v___x_3465_; lean_object* v___x_3466_; lean_object* v___x_3467_; 
v___x_3452_ = lean_unsigned_to_nat(0u);
v_remaining_x27_3453_ = ((lean_object*)(l_Lean_Meta_MatcherApp_refineThrough___lam__0___closed__0));
v___x_3454_ = lean_box(v___x_3435_);
v___x_3455_ = lean_box(v_useSplitter_3441_);
v___x_3456_ = lean_box(v_isCasesOn_3442_);
lean_inc_ref(v_inst_3438_);
lean_inc(v_toBind_3431_);
lean_inc_ref(v_discrs_x27_3427_);
v___f_3457_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__55___boxed), 35, 34);
lean_closure_set(v___f_3457_, 0, v_numParams_3418_);
lean_closure_set(v___f_3457_, 1, v_numDiscrs_3419_);
lean_closure_set(v___f_3457_, 2, v_altInfos_3420_);
lean_closure_set(v___f_3457_, 3, v_uElimPos_x3f_3421_);
lean_closure_set(v___f_3457_, 4, v_snd_3422_);
lean_closure_set(v___f_3457_, 5, v_overlaps_3423_);
lean_closure_set(v___f_3457_, 6, v_matcherName_3424_);
lean_closure_set(v___f_3457_, 7, v_matcherLevels_3451_);
lean_closure_set(v___f_3457_, 8, v_params_x27_3425_);
lean_closure_set(v___f_3457_, 9, v_fst_3426_);
lean_closure_set(v___f_3457_, 10, v_discrs_x27_3427_);
lean_closure_set(v___f_3457_, 11, v_toPure_3428_);
lean_closure_set(v___f_3457_, 12, v_onRemaining_3429_);
lean_closure_set(v___f_3457_, 13, v_remaining_3430_);
lean_closure_set(v___f_3457_, 14, v_toBind_3431_);
lean_closure_set(v___f_3457_, 15, v_inst_3432_);
lean_closure_set(v___f_3457_, 16, v_alts_3433_);
lean_closure_set(v___f_3457_, 17, v___f_3434_);
lean_closure_set(v___f_3457_, 18, v___x_3454_);
lean_closure_set(v___f_3457_, 19, v_inst_3436_);
lean_closure_set(v___f_3457_, 20, v_remaining_x27_3453_);
lean_closure_set(v___f_3457_, 21, v_onAlt_3437_);
lean_closure_set(v___f_3457_, 22, v_inst_3438_);
lean_closure_set(v___f_3457_, 23, v___f_3439_);
lean_closure_set(v___f_3457_, 24, v_matcherApp_3440_);
lean_closure_set(v___f_3457_, 25, v___x_3452_);
lean_closure_set(v___f_3457_, 26, v___x_3455_);
lean_closure_set(v___f_3457_, 27, v___x_3456_);
lean_closure_set(v___f_3457_, 28, v___f_3443_);
lean_closure_set(v___f_3457_, 29, v___x_3444_);
lean_closure_set(v___f_3457_, 30, v___x_3445_);
lean_closure_set(v___f_3457_, 31, v_toMonadExceptOf_3446_);
lean_closure_set(v___f_3457_, 32, v___f_3447_);
lean_closure_set(v___f_3457_, 33, v_numDiscrEqs_3448_);
v___x_3458_ = l_Array_reverse___redArg(v_fst_3449_);
v___x_3459_ = lean_array_get_size(v___x_3458_);
v___x_3460_ = l_Array_toSubarray___redArg(v___x_3458_, v___x_3452_, v___x_3459_);
v___x_3461_ = l_Array_reverse___redArg(v_discrs_x27_3427_);
v___x_3462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3462_, 0, v___x_3452_);
lean_ctor_set(v___x_3462_, 1, v___x_3460_);
v___x_3463_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3463_, 0, v_remaining_x27_3453_);
lean_ctor_set(v___x_3463_, 1, v___x_3462_);
v_sz_3464_ = lean_array_size(v___x_3461_);
v___x_3465_ = ((size_t)0ULL);
v___x_3466_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_3438_, v___x_3461_, v___f_3450_, v_sz_3464_, v___x_3465_, v___x_3463_);
v___x_3467_ = lean_apply_4(v_toBind_3431_, lean_box(0), lean_box(0), v___x_3466_, v___f_3457_);
return v___x_3467_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__54___boxed(lean_object** _args){
lean_object* v_numParams_3468_ = _args[0];
lean_object* v_numDiscrs_3469_ = _args[1];
lean_object* v_altInfos_3470_ = _args[2];
lean_object* v_uElimPos_x3f_3471_ = _args[3];
lean_object* v_snd_3472_ = _args[4];
lean_object* v_overlaps_3473_ = _args[5];
lean_object* v_matcherName_3474_ = _args[6];
lean_object* v_params_x27_3475_ = _args[7];
lean_object* v_fst_3476_ = _args[8];
lean_object* v_discrs_x27_3477_ = _args[9];
lean_object* v_toPure_3478_ = _args[10];
lean_object* v_onRemaining_3479_ = _args[11];
lean_object* v_remaining_3480_ = _args[12];
lean_object* v_toBind_3481_ = _args[13];
lean_object* v_inst_3482_ = _args[14];
lean_object* v_alts_3483_ = _args[15];
lean_object* v___f_3484_ = _args[16];
lean_object* v___x_3485_ = _args[17];
lean_object* v_inst_3486_ = _args[18];
lean_object* v_onAlt_3487_ = _args[19];
lean_object* v_inst_3488_ = _args[20];
lean_object* v___f_3489_ = _args[21];
lean_object* v_matcherApp_3490_ = _args[22];
lean_object* v_useSplitter_3491_ = _args[23];
lean_object* v_isCasesOn_3492_ = _args[24];
lean_object* v___f_3493_ = _args[25];
lean_object* v___x_3494_ = _args[26];
lean_object* v___x_3495_ = _args[27];
lean_object* v_toMonadExceptOf_3496_ = _args[28];
lean_object* v___f_3497_ = _args[29];
lean_object* v_numDiscrEqs_3498_ = _args[30];
lean_object* v_fst_3499_ = _args[31];
lean_object* v___f_3500_ = _args[32];
lean_object* v_matcherLevels_3501_ = _args[33];
_start:
{
uint8_t v___x_14828__boxed_3502_; uint8_t v_useSplitter_boxed_3503_; uint8_t v_isCasesOn_boxed_3504_; lean_object* v_res_3505_; 
v___x_14828__boxed_3502_ = lean_unbox(v___x_3485_);
v_useSplitter_boxed_3503_ = lean_unbox(v_useSplitter_3491_);
v_isCasesOn_boxed_3504_ = lean_unbox(v_isCasesOn_3492_);
v_res_3505_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__54(v_numParams_3468_, v_numDiscrs_3469_, v_altInfos_3470_, v_uElimPos_x3f_3471_, v_snd_3472_, v_overlaps_3473_, v_matcherName_3474_, v_params_x27_3475_, v_fst_3476_, v_discrs_x27_3477_, v_toPure_3478_, v_onRemaining_3479_, v_remaining_3480_, v_toBind_3481_, v_inst_3482_, v_alts_3483_, v___f_3484_, v___x_14828__boxed_3502_, v_inst_3486_, v_onAlt_3487_, v_inst_3488_, v___f_3489_, v_matcherApp_3490_, v_useSplitter_boxed_3503_, v_isCasesOn_boxed_3504_, v___f_3493_, v___x_3494_, v___x_3495_, v_toMonadExceptOf_3496_, v___f_3497_, v_numDiscrEqs_3498_, v_fst_3499_, v___f_3500_, v_matcherLevels_3501_);
return v_res_3505_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__56(lean_object* v___f_3506_, lean_object* v_matcherLevels_3507_){
_start:
{
lean_object* v___x_3508_; 
v___x_3508_ = lean_apply_1(v___f_3506_, v_matcherLevels_3507_);
return v___x_3508_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__58(lean_object* v_toMatcherInfo_3509_, lean_object* v_matcherName_3510_, lean_object* v_params_x27_3511_, lean_object* v_discrs_x27_3512_, lean_object* v_toPure_3513_, lean_object* v_onRemaining_3514_, lean_object* v_remaining_3515_, lean_object* v_toBind_3516_, lean_object* v_inst_3517_, lean_object* v_alts_3518_, lean_object* v___f_3519_, uint8_t v___x_3520_, lean_object* v_inst_3521_, lean_object* v_onAlt_3522_, lean_object* v_inst_3523_, lean_object* v___f_3524_, lean_object* v_matcherApp_3525_, uint8_t v_useSplitter_3526_, uint8_t v_isCasesOn_3527_, lean_object* v___f_3528_, lean_object* v___x_3529_, lean_object* v___x_3530_, lean_object* v_toMonadExceptOf_3531_, lean_object* v___f_3532_, lean_object* v_numDiscrEqs_3533_, lean_object* v___f_3534_, lean_object* v_matcherLevels_3535_, lean_object* v_____x_3536_){
_start:
{
lean_object* v_snd_3537_; lean_object* v_snd_3538_; lean_object* v_fst_3539_; lean_object* v_fst_3540_; lean_object* v_fst_3541_; lean_object* v_snd_3542_; lean_object* v_numParams_3543_; lean_object* v_numDiscrs_3544_; lean_object* v_altInfos_3545_; lean_object* v_uElimPos_x3f_3546_; lean_object* v_overlaps_3547_; lean_object* v___x_3548_; lean_object* v___x_3549_; lean_object* v___x_3550_; lean_object* v___f_3551_; 
v_snd_3537_ = lean_ctor_get(v_____x_3536_, 1);
lean_inc(v_snd_3537_);
v_snd_3538_ = lean_ctor_get(v_snd_3537_, 1);
lean_inc(v_snd_3538_);
v_fst_3539_ = lean_ctor_get(v_____x_3536_, 0);
lean_inc(v_fst_3539_);
lean_dec_ref(v_____x_3536_);
v_fst_3540_ = lean_ctor_get(v_snd_3537_, 0);
lean_inc(v_fst_3540_);
lean_dec(v_snd_3537_);
v_fst_3541_ = lean_ctor_get(v_snd_3538_, 0);
lean_inc(v_fst_3541_);
v_snd_3542_ = lean_ctor_get(v_snd_3538_, 1);
lean_inc(v_snd_3542_);
lean_dec(v_snd_3538_);
v_numParams_3543_ = lean_ctor_get(v_toMatcherInfo_3509_, 0);
lean_inc(v_numParams_3543_);
v_numDiscrs_3544_ = lean_ctor_get(v_toMatcherInfo_3509_, 1);
lean_inc(v_numDiscrs_3544_);
v_altInfos_3545_ = lean_ctor_get(v_toMatcherInfo_3509_, 2);
lean_inc_ref(v_altInfos_3545_);
v_uElimPos_x3f_3546_ = lean_ctor_get(v_toMatcherInfo_3509_, 3);
lean_inc_n(v_uElimPos_x3f_3546_, 2);
v_overlaps_3547_ = lean_ctor_get(v_toMatcherInfo_3509_, 5);
lean_inc_ref(v_overlaps_3547_);
lean_dec_ref(v_toMatcherInfo_3509_);
v___x_3548_ = lean_box(v___x_3520_);
v___x_3549_ = lean_box(v_useSplitter_3526_);
v___x_3550_ = lean_box(v_isCasesOn_3527_);
lean_inc(v_toBind_3516_);
lean_inc(v_toPure_3513_);
v___f_3551_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__54___boxed), 34, 33);
lean_closure_set(v___f_3551_, 0, v_numParams_3543_);
lean_closure_set(v___f_3551_, 1, v_numDiscrs_3544_);
lean_closure_set(v___f_3551_, 2, v_altInfos_3545_);
lean_closure_set(v___f_3551_, 3, v_uElimPos_x3f_3546_);
lean_closure_set(v___f_3551_, 4, v_snd_3542_);
lean_closure_set(v___f_3551_, 5, v_overlaps_3547_);
lean_closure_set(v___f_3551_, 6, v_matcherName_3510_);
lean_closure_set(v___f_3551_, 7, v_params_x27_3511_);
lean_closure_set(v___f_3551_, 8, v_fst_3539_);
lean_closure_set(v___f_3551_, 9, v_discrs_x27_3512_);
lean_closure_set(v___f_3551_, 10, v_toPure_3513_);
lean_closure_set(v___f_3551_, 11, v_onRemaining_3514_);
lean_closure_set(v___f_3551_, 12, v_remaining_3515_);
lean_closure_set(v___f_3551_, 13, v_toBind_3516_);
lean_closure_set(v___f_3551_, 14, v_inst_3517_);
lean_closure_set(v___f_3551_, 15, v_alts_3518_);
lean_closure_set(v___f_3551_, 16, v___f_3519_);
lean_closure_set(v___f_3551_, 17, v___x_3548_);
lean_closure_set(v___f_3551_, 18, v_inst_3521_);
lean_closure_set(v___f_3551_, 19, v_onAlt_3522_);
lean_closure_set(v___f_3551_, 20, v_inst_3523_);
lean_closure_set(v___f_3551_, 21, v___f_3524_);
lean_closure_set(v___f_3551_, 22, v_matcherApp_3525_);
lean_closure_set(v___f_3551_, 23, v___x_3549_);
lean_closure_set(v___f_3551_, 24, v___x_3550_);
lean_closure_set(v___f_3551_, 25, v___f_3528_);
lean_closure_set(v___f_3551_, 26, v___x_3529_);
lean_closure_set(v___f_3551_, 27, v___x_3530_);
lean_closure_set(v___f_3551_, 28, v_toMonadExceptOf_3531_);
lean_closure_set(v___f_3551_, 29, v___f_3532_);
lean_closure_set(v___f_3551_, 30, v_numDiscrEqs_3533_);
lean_closure_set(v___f_3551_, 31, v_fst_3541_);
lean_closure_set(v___f_3551_, 32, v___f_3534_);
if (!lean_is_scalar(v_uElimPos_x3f_3546_))
{
lean_object* v_val_3555_; lean_object* v___f_3556_; lean_object* v___x_3557_; lean_object* v___x_3558_; lean_object* v___x_3559_; 
v_val_3555_ = lean_ctor_get(v_uElimPos_x3f_3546_, 0);
lean_inc(v_val_3555_);
lean_dec_ref_known(v_uElimPos_x3f_3546_, 1);
v___f_3556_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__56), 2, 1);
lean_closure_set(v___f_3556_, 0, v___f_3551_);
v___x_3557_ = lean_array_set(v_matcherLevels_3535_, v_val_3555_, v_fst_3540_);
lean_dec(v_val_3555_);
v___x_3558_ = lean_apply_2(v_toPure_3513_, lean_box(0), v___x_3557_);
v___x_3559_ = lean_apply_4(v_toBind_3516_, lean_box(0), lean_box(0), v___x_3558_, v___f_3556_);
return v___x_3559_;
}
else
{
lean_object* v___f_3552_; lean_object* v___x_3553_; lean_object* v___x_3554_; 
lean_dec(v_fst_3540_);
v___f_3552_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__56), 2, 1);
lean_closure_set(v___f_3552_, 0, v___f_3551_);
v___x_3553_ = lean_apply_2(v_toPure_3513_, lean_box(0), v_matcherLevels_3535_);
v___x_3554_ = lean_apply_4(v_toBind_3516_, lean_box(0), lean_box(0), v___x_3553_, v___f_3552_);
return v___x_3554_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__58___boxed(lean_object** _args){
lean_object* v_toMatcherInfo_3560_ = _args[0];
lean_object* v_matcherName_3561_ = _args[1];
lean_object* v_params_x27_3562_ = _args[2];
lean_object* v_discrs_x27_3563_ = _args[3];
lean_object* v_toPure_3564_ = _args[4];
lean_object* v_onRemaining_3565_ = _args[5];
lean_object* v_remaining_3566_ = _args[6];
lean_object* v_toBind_3567_ = _args[7];
lean_object* v_inst_3568_ = _args[8];
lean_object* v_alts_3569_ = _args[9];
lean_object* v___f_3570_ = _args[10];
lean_object* v___x_3571_ = _args[11];
lean_object* v_inst_3572_ = _args[12];
lean_object* v_onAlt_3573_ = _args[13];
lean_object* v_inst_3574_ = _args[14];
lean_object* v___f_3575_ = _args[15];
lean_object* v_matcherApp_3576_ = _args[16];
lean_object* v_useSplitter_3577_ = _args[17];
lean_object* v_isCasesOn_3578_ = _args[18];
lean_object* v___f_3579_ = _args[19];
lean_object* v___x_3580_ = _args[20];
lean_object* v___x_3581_ = _args[21];
lean_object* v_toMonadExceptOf_3582_ = _args[22];
lean_object* v___f_3583_ = _args[23];
lean_object* v_numDiscrEqs_3584_ = _args[24];
lean_object* v___f_3585_ = _args[25];
lean_object* v_matcherLevels_3586_ = _args[26];
lean_object* v_____x_3587_ = _args[27];
_start:
{
uint8_t v___x_14900__boxed_3588_; uint8_t v_useSplitter_boxed_3589_; uint8_t v_isCasesOn_boxed_3590_; lean_object* v_res_3591_; 
v___x_14900__boxed_3588_ = lean_unbox(v___x_3571_);
v_useSplitter_boxed_3589_ = lean_unbox(v_useSplitter_3577_);
v_isCasesOn_boxed_3590_ = lean_unbox(v_isCasesOn_3578_);
v_res_3591_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__58(v_toMatcherInfo_3560_, v_matcherName_3561_, v_params_x27_3562_, v_discrs_x27_3563_, v_toPure_3564_, v_onRemaining_3565_, v_remaining_3566_, v_toBind_3567_, v_inst_3568_, v_alts_3569_, v___f_3570_, v___x_14900__boxed_3588_, v_inst_3572_, v_onAlt_3573_, v_inst_3574_, v___f_3575_, v_matcherApp_3576_, v_useSplitter_boxed_3589_, v_isCasesOn_boxed_3590_, v___f_3579_, v___x_3580_, v___x_3581_, v_toMonadExceptOf_3582_, v___f_3583_, v_numDiscrEqs_3584_, v___f_3585_, v_matcherLevels_3586_, v_____x_3587_);
return v_res_3591_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__57(lean_object* v_toPure_3592_, lean_object* v_inst_3593_, lean_object* v_toBind_3594_, lean_object* v_toMatcherInfo_3595_, lean_object* v_inst_3596_, lean_object* v___f_3597_, lean_object* v_onMotive_3598_, lean_object* v_discrs_3599_, lean_object* v_inst_3600_, lean_object* v_matcherName_3601_, lean_object* v_params_x27_3602_, lean_object* v_onRemaining_3603_, lean_object* v_remaining_3604_, lean_object* v_inst_3605_, lean_object* v_alts_3606_, lean_object* v___f_3607_, lean_object* v_onAlt_3608_, lean_object* v___f_3609_, lean_object* v_matcherApp_3610_, uint8_t v_useSplitter_3611_, uint8_t v_isCasesOn_3612_, lean_object* v___f_3613_, lean_object* v___x_3614_, lean_object* v___x_3615_, lean_object* v_toMonadExceptOf_3616_, lean_object* v___f_3617_, lean_object* v_numDiscrEqs_3618_, lean_object* v___f_3619_, lean_object* v_matcherLevels_3620_, lean_object* v_motive_3621_, lean_object* v_discrs_x27_3622_){
_start:
{
lean_object* v___f_3623_; uint8_t v___x_3624_; lean_object* v___x_3625_; lean_object* v___x_3626_; lean_object* v___x_3627_; lean_object* v___f_3628_; lean_object* v___x_3629_; lean_object* v___x_3630_; 
lean_inc_ref_n(v_inst_3596_, 2);
lean_inc_ref(v_discrs_x27_3622_);
lean_inc_ref(v_toMatcherInfo_3595_);
lean_inc_n(v_toBind_3594_, 2);
lean_inc(v_inst_3593_);
lean_inc(v_toPure_3592_);
v___f_3623_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__19___boxed), 12, 10);
lean_closure_set(v___f_3623_, 0, v_toPure_3592_);
lean_closure_set(v___f_3623_, 1, v_inst_3593_);
lean_closure_set(v___f_3623_, 2, v_toBind_3594_);
lean_closure_set(v___f_3623_, 3, v_toMatcherInfo_3595_);
lean_closure_set(v___f_3623_, 4, v_discrs_x27_3622_);
lean_closure_set(v___f_3623_, 5, v_inst_3596_);
lean_closure_set(v___f_3623_, 6, v___f_3597_);
lean_closure_set(v___f_3623_, 7, v_onMotive_3598_);
lean_closure_set(v___f_3623_, 8, v_discrs_3599_);
lean_closure_set(v___f_3623_, 9, v_inst_3600_);
v___x_3624_ = 0;
v___x_3625_ = lean_box(v___x_3624_);
v___x_3626_ = lean_box(v_useSplitter_3611_);
v___x_3627_ = lean_box(v_isCasesOn_3612_);
lean_inc_ref(v_inst_3605_);
v___f_3628_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__58___boxed), 28, 27);
lean_closure_set(v___f_3628_, 0, v_toMatcherInfo_3595_);
lean_closure_set(v___f_3628_, 1, v_matcherName_3601_);
lean_closure_set(v___f_3628_, 2, v_params_x27_3602_);
lean_closure_set(v___f_3628_, 3, v_discrs_x27_3622_);
lean_closure_set(v___f_3628_, 4, v_toPure_3592_);
lean_closure_set(v___f_3628_, 5, v_onRemaining_3603_);
lean_closure_set(v___f_3628_, 6, v_remaining_3604_);
lean_closure_set(v___f_3628_, 7, v_toBind_3594_);
lean_closure_set(v___f_3628_, 8, v_inst_3605_);
lean_closure_set(v___f_3628_, 9, v_alts_3606_);
lean_closure_set(v___f_3628_, 10, v___f_3607_);
lean_closure_set(v___f_3628_, 11, v___x_3625_);
lean_closure_set(v___f_3628_, 12, v_inst_3593_);
lean_closure_set(v___f_3628_, 13, v_onAlt_3608_);
lean_closure_set(v___f_3628_, 14, v_inst_3596_);
lean_closure_set(v___f_3628_, 15, v___f_3609_);
lean_closure_set(v___f_3628_, 16, v_matcherApp_3610_);
lean_closure_set(v___f_3628_, 17, v___x_3626_);
lean_closure_set(v___f_3628_, 18, v___x_3627_);
lean_closure_set(v___f_3628_, 19, v___f_3613_);
lean_closure_set(v___f_3628_, 20, v___x_3614_);
lean_closure_set(v___f_3628_, 21, v___x_3615_);
lean_closure_set(v___f_3628_, 22, v_toMonadExceptOf_3616_);
lean_closure_set(v___f_3628_, 23, v___f_3617_);
lean_closure_set(v___f_3628_, 24, v_numDiscrEqs_3618_);
lean_closure_set(v___f_3628_, 25, v___f_3619_);
lean_closure_set(v___f_3628_, 26, v_matcherLevels_3620_);
v___x_3629_ = l_Lean_Meta_lambdaTelescope___redArg(v_inst_3605_, v_inst_3596_, v_motive_3621_, v___f_3623_, v___x_3624_);
v___x_3630_ = lean_apply_4(v_toBind_3594_, lean_box(0), lean_box(0), v___x_3629_, v___f_3628_);
return v___x_3630_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__57___boxed(lean_object** _args){
lean_object* v_toPure_3631_ = _args[0];
lean_object* v_inst_3632_ = _args[1];
lean_object* v_toBind_3633_ = _args[2];
lean_object* v_toMatcherInfo_3634_ = _args[3];
lean_object* v_inst_3635_ = _args[4];
lean_object* v___f_3636_ = _args[5];
lean_object* v_onMotive_3637_ = _args[6];
lean_object* v_discrs_3638_ = _args[7];
lean_object* v_inst_3639_ = _args[8];
lean_object* v_matcherName_3640_ = _args[9];
lean_object* v_params_x27_3641_ = _args[10];
lean_object* v_onRemaining_3642_ = _args[11];
lean_object* v_remaining_3643_ = _args[12];
lean_object* v_inst_3644_ = _args[13];
lean_object* v_alts_3645_ = _args[14];
lean_object* v___f_3646_ = _args[15];
lean_object* v_onAlt_3647_ = _args[16];
lean_object* v___f_3648_ = _args[17];
lean_object* v_matcherApp_3649_ = _args[18];
lean_object* v_useSplitter_3650_ = _args[19];
lean_object* v_isCasesOn_3651_ = _args[20];
lean_object* v___f_3652_ = _args[21];
lean_object* v___x_3653_ = _args[22];
lean_object* v___x_3654_ = _args[23];
lean_object* v_toMonadExceptOf_3655_ = _args[24];
lean_object* v___f_3656_ = _args[25];
lean_object* v_numDiscrEqs_3657_ = _args[26];
lean_object* v___f_3658_ = _args[27];
lean_object* v_matcherLevels_3659_ = _args[28];
lean_object* v_motive_3660_ = _args[29];
lean_object* v_discrs_x27_3661_ = _args[30];
_start:
{
uint8_t v_useSplitter_boxed_3662_; uint8_t v_isCasesOn_boxed_3663_; lean_object* v_res_3664_; 
v_useSplitter_boxed_3662_ = lean_unbox(v_useSplitter_3650_);
v_isCasesOn_boxed_3663_ = lean_unbox(v_isCasesOn_3651_);
v_res_3664_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__57(v_toPure_3631_, v_inst_3632_, v_toBind_3633_, v_toMatcherInfo_3634_, v_inst_3635_, v___f_3636_, v_onMotive_3637_, v_discrs_3638_, v_inst_3639_, v_matcherName_3640_, v_params_x27_3641_, v_onRemaining_3642_, v_remaining_3643_, v_inst_3644_, v_alts_3645_, v___f_3646_, v_onAlt_3647_, v___f_3648_, v_matcherApp_3649_, v_useSplitter_boxed_3662_, v_isCasesOn_boxed_3663_, v___f_3652_, v___x_3653_, v___x_3654_, v_toMonadExceptOf_3655_, v___f_3656_, v_numDiscrEqs_3657_, v___f_3658_, v_matcherLevels_3659_, v_motive_3660_, v_discrs_x27_3661_);
return v_res_3664_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__59(lean_object* v_toPure_3665_, lean_object* v_inst_3666_, lean_object* v_toBind_3667_, lean_object* v_toMatcherInfo_3668_, lean_object* v_inst_3669_, lean_object* v___f_3670_, lean_object* v_onMotive_3671_, lean_object* v_discrs_3672_, lean_object* v_inst_3673_, lean_object* v_matcherName_3674_, lean_object* v_onRemaining_3675_, lean_object* v_remaining_3676_, lean_object* v_inst_3677_, lean_object* v_alts_3678_, lean_object* v___f_3679_, lean_object* v_onAlt_3680_, lean_object* v___f_3681_, lean_object* v_matcherApp_3682_, uint8_t v_useSplitter_3683_, uint8_t v_isCasesOn_3684_, lean_object* v___f_3685_, lean_object* v___x_3686_, lean_object* v___x_3687_, lean_object* v_toMonadExceptOf_3688_, lean_object* v___f_3689_, lean_object* v_numDiscrEqs_3690_, lean_object* v___f_3691_, lean_object* v_matcherLevels_3692_, lean_object* v_motive_3693_, lean_object* v_onParams_3694_, lean_object* v_params_x27_3695_){
_start:
{
lean_object* v___x_3696_; lean_object* v___x_3697_; lean_object* v___f_3698_; size_t v_sz_3699_; size_t v___x_3700_; lean_object* v___x_3701_; lean_object* v___x_3702_; 
v___x_3696_ = lean_box(v_useSplitter_3683_);
v___x_3697_ = lean_box(v_isCasesOn_3684_);
lean_inc_ref(v_discrs_3672_);
lean_inc_ref(v_inst_3669_);
lean_inc(v_toBind_3667_);
v___f_3698_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__57___boxed), 31, 30);
lean_closure_set(v___f_3698_, 0, v_toPure_3665_);
lean_closure_set(v___f_3698_, 1, v_inst_3666_);
lean_closure_set(v___f_3698_, 2, v_toBind_3667_);
lean_closure_set(v___f_3698_, 3, v_toMatcherInfo_3668_);
lean_closure_set(v___f_3698_, 4, v_inst_3669_);
lean_closure_set(v___f_3698_, 5, v___f_3670_);
lean_closure_set(v___f_3698_, 6, v_onMotive_3671_);
lean_closure_set(v___f_3698_, 7, v_discrs_3672_);
lean_closure_set(v___f_3698_, 8, v_inst_3673_);
lean_closure_set(v___f_3698_, 9, v_matcherName_3674_);
lean_closure_set(v___f_3698_, 10, v_params_x27_3695_);
lean_closure_set(v___f_3698_, 11, v_onRemaining_3675_);
lean_closure_set(v___f_3698_, 12, v_remaining_3676_);
lean_closure_set(v___f_3698_, 13, v_inst_3677_);
lean_closure_set(v___f_3698_, 14, v_alts_3678_);
lean_closure_set(v___f_3698_, 15, v___f_3679_);
lean_closure_set(v___f_3698_, 16, v_onAlt_3680_);
lean_closure_set(v___f_3698_, 17, v___f_3681_);
lean_closure_set(v___f_3698_, 18, v_matcherApp_3682_);
lean_closure_set(v___f_3698_, 19, v___x_3696_);
lean_closure_set(v___f_3698_, 20, v___x_3697_);
lean_closure_set(v___f_3698_, 21, v___f_3685_);
lean_closure_set(v___f_3698_, 22, v___x_3686_);
lean_closure_set(v___f_3698_, 23, v___x_3687_);
lean_closure_set(v___f_3698_, 24, v_toMonadExceptOf_3688_);
lean_closure_set(v___f_3698_, 25, v___f_3689_);
lean_closure_set(v___f_3698_, 26, v_numDiscrEqs_3690_);
lean_closure_set(v___f_3698_, 27, v___f_3691_);
lean_closure_set(v___f_3698_, 28, v_matcherLevels_3692_);
lean_closure_set(v___f_3698_, 29, v_motive_3693_);
v_sz_3699_ = lean_array_size(v_discrs_3672_);
v___x_3700_ = ((size_t)0ULL);
v___x_3701_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_3669_, v_onParams_3694_, v_sz_3699_, v___x_3700_, v_discrs_3672_);
v___x_3702_ = lean_apply_4(v_toBind_3667_, lean_box(0), lean_box(0), v___x_3701_, v___f_3698_);
return v___x_3702_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__59___boxed(lean_object** _args){
lean_object* v_toPure_3703_ = _args[0];
lean_object* v_inst_3704_ = _args[1];
lean_object* v_toBind_3705_ = _args[2];
lean_object* v_toMatcherInfo_3706_ = _args[3];
lean_object* v_inst_3707_ = _args[4];
lean_object* v___f_3708_ = _args[5];
lean_object* v_onMotive_3709_ = _args[6];
lean_object* v_discrs_3710_ = _args[7];
lean_object* v_inst_3711_ = _args[8];
lean_object* v_matcherName_3712_ = _args[9];
lean_object* v_onRemaining_3713_ = _args[10];
lean_object* v_remaining_3714_ = _args[11];
lean_object* v_inst_3715_ = _args[12];
lean_object* v_alts_3716_ = _args[13];
lean_object* v___f_3717_ = _args[14];
lean_object* v_onAlt_3718_ = _args[15];
lean_object* v___f_3719_ = _args[16];
lean_object* v_matcherApp_3720_ = _args[17];
lean_object* v_useSplitter_3721_ = _args[18];
lean_object* v_isCasesOn_3722_ = _args[19];
lean_object* v___f_3723_ = _args[20];
lean_object* v___x_3724_ = _args[21];
lean_object* v___x_3725_ = _args[22];
lean_object* v_toMonadExceptOf_3726_ = _args[23];
lean_object* v___f_3727_ = _args[24];
lean_object* v_numDiscrEqs_3728_ = _args[25];
lean_object* v___f_3729_ = _args[26];
lean_object* v_matcherLevels_3730_ = _args[27];
lean_object* v_motive_3731_ = _args[28];
lean_object* v_onParams_3732_ = _args[29];
lean_object* v_params_x27_3733_ = _args[30];
_start:
{
uint8_t v_useSplitter_boxed_3734_; uint8_t v_isCasesOn_boxed_3735_; lean_object* v_res_3736_; 
v_useSplitter_boxed_3734_ = lean_unbox(v_useSplitter_3721_);
v_isCasesOn_boxed_3735_ = lean_unbox(v_isCasesOn_3722_);
v_res_3736_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__59(v_toPure_3703_, v_inst_3704_, v_toBind_3705_, v_toMatcherInfo_3706_, v_inst_3707_, v___f_3708_, v_onMotive_3709_, v_discrs_3710_, v_inst_3711_, v_matcherName_3712_, v_onRemaining_3713_, v_remaining_3714_, v_inst_3715_, v_alts_3716_, v___f_3717_, v_onAlt_3718_, v___f_3719_, v_matcherApp_3720_, v_useSplitter_boxed_3734_, v_isCasesOn_boxed_3735_, v___f_3723_, v___x_3724_, v___x_3725_, v_toMonadExceptOf_3726_, v___f_3727_, v_numDiscrEqs_3728_, v___f_3729_, v_matcherLevels_3730_, v_motive_3731_, v_onParams_3732_, v_params_x27_3733_);
return v_res_3736_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__60(lean_object* v_toPure_3737_, lean_object* v_inst_3738_, lean_object* v_toBind_3739_, lean_object* v_toMatcherInfo_3740_, lean_object* v_inst_3741_, lean_object* v___f_3742_, lean_object* v_onMotive_3743_, lean_object* v_discrs_3744_, lean_object* v_inst_3745_, lean_object* v_matcherName_3746_, lean_object* v_onRemaining_3747_, lean_object* v_remaining_3748_, lean_object* v_inst_3749_, lean_object* v_alts_3750_, lean_object* v___f_3751_, lean_object* v_onAlt_3752_, lean_object* v___f_3753_, lean_object* v_matcherApp_3754_, uint8_t v_useSplitter_3755_, uint8_t v_isCasesOn_3756_, lean_object* v___f_3757_, lean_object* v___x_3758_, lean_object* v___x_3759_, lean_object* v_toMonadExceptOf_3760_, lean_object* v___f_3761_, lean_object* v___f_3762_, lean_object* v_matcherLevels_3763_, lean_object* v_motive_3764_, lean_object* v_onParams_3765_, lean_object* v_params_3766_, lean_object* v_numDiscrEqs_3767_){
_start:
{
lean_object* v___x_3768_; lean_object* v___x_3769_; lean_object* v___f_3770_; size_t v_sz_3771_; size_t v___x_3772_; lean_object* v___x_3773_; lean_object* v___x_3774_; 
v___x_3768_ = lean_box(v_useSplitter_3755_);
v___x_3769_ = lean_box(v_isCasesOn_3756_);
lean_inc(v_onParams_3765_);
lean_inc_ref(v_inst_3741_);
lean_inc(v_toBind_3739_);
v___f_3770_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__59___boxed), 31, 30);
lean_closure_set(v___f_3770_, 0, v_toPure_3737_);
lean_closure_set(v___f_3770_, 1, v_inst_3738_);
lean_closure_set(v___f_3770_, 2, v_toBind_3739_);
lean_closure_set(v___f_3770_, 3, v_toMatcherInfo_3740_);
lean_closure_set(v___f_3770_, 4, v_inst_3741_);
lean_closure_set(v___f_3770_, 5, v___f_3742_);
lean_closure_set(v___f_3770_, 6, v_onMotive_3743_);
lean_closure_set(v___f_3770_, 7, v_discrs_3744_);
lean_closure_set(v___f_3770_, 8, v_inst_3745_);
lean_closure_set(v___f_3770_, 9, v_matcherName_3746_);
lean_closure_set(v___f_3770_, 10, v_onRemaining_3747_);
lean_closure_set(v___f_3770_, 11, v_remaining_3748_);
lean_closure_set(v___f_3770_, 12, v_inst_3749_);
lean_closure_set(v___f_3770_, 13, v_alts_3750_);
lean_closure_set(v___f_3770_, 14, v___f_3751_);
lean_closure_set(v___f_3770_, 15, v_onAlt_3752_);
lean_closure_set(v___f_3770_, 16, v___f_3753_);
lean_closure_set(v___f_3770_, 17, v_matcherApp_3754_);
lean_closure_set(v___f_3770_, 18, v___x_3768_);
lean_closure_set(v___f_3770_, 19, v___x_3769_);
lean_closure_set(v___f_3770_, 20, v___f_3757_);
lean_closure_set(v___f_3770_, 21, v___x_3758_);
lean_closure_set(v___f_3770_, 22, v___x_3759_);
lean_closure_set(v___f_3770_, 23, v_toMonadExceptOf_3760_);
lean_closure_set(v___f_3770_, 24, v___f_3761_);
lean_closure_set(v___f_3770_, 25, v_numDiscrEqs_3767_);
lean_closure_set(v___f_3770_, 26, v___f_3762_);
lean_closure_set(v___f_3770_, 27, v_matcherLevels_3763_);
lean_closure_set(v___f_3770_, 28, v_motive_3764_);
lean_closure_set(v___f_3770_, 29, v_onParams_3765_);
v_sz_3771_ = lean_array_size(v_params_3766_);
v___x_3772_ = ((size_t)0ULL);
v___x_3773_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v_inst_3741_, v_onParams_3765_, v_sz_3771_, v___x_3772_, v_params_3766_);
v___x_3774_ = lean_apply_4(v_toBind_3739_, lean_box(0), lean_box(0), v___x_3773_, v___f_3770_);
return v___x_3774_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__60___boxed(lean_object** _args){
lean_object* v_toPure_3775_ = _args[0];
lean_object* v_inst_3776_ = _args[1];
lean_object* v_toBind_3777_ = _args[2];
lean_object* v_toMatcherInfo_3778_ = _args[3];
lean_object* v_inst_3779_ = _args[4];
lean_object* v___f_3780_ = _args[5];
lean_object* v_onMotive_3781_ = _args[6];
lean_object* v_discrs_3782_ = _args[7];
lean_object* v_inst_3783_ = _args[8];
lean_object* v_matcherName_3784_ = _args[9];
lean_object* v_onRemaining_3785_ = _args[10];
lean_object* v_remaining_3786_ = _args[11];
lean_object* v_inst_3787_ = _args[12];
lean_object* v_alts_3788_ = _args[13];
lean_object* v___f_3789_ = _args[14];
lean_object* v_onAlt_3790_ = _args[15];
lean_object* v___f_3791_ = _args[16];
lean_object* v_matcherApp_3792_ = _args[17];
lean_object* v_useSplitter_3793_ = _args[18];
lean_object* v_isCasesOn_3794_ = _args[19];
lean_object* v___f_3795_ = _args[20];
lean_object* v___x_3796_ = _args[21];
lean_object* v___x_3797_ = _args[22];
lean_object* v_toMonadExceptOf_3798_ = _args[23];
lean_object* v___f_3799_ = _args[24];
lean_object* v___f_3800_ = _args[25];
lean_object* v_matcherLevels_3801_ = _args[26];
lean_object* v_motive_3802_ = _args[27];
lean_object* v_onParams_3803_ = _args[28];
lean_object* v_params_3804_ = _args[29];
lean_object* v_numDiscrEqs_3805_ = _args[30];
_start:
{
uint8_t v_useSplitter_boxed_3806_; uint8_t v_isCasesOn_boxed_3807_; lean_object* v_res_3808_; 
v_useSplitter_boxed_3806_ = lean_unbox(v_useSplitter_3793_);
v_isCasesOn_boxed_3807_ = lean_unbox(v_isCasesOn_3794_);
v_res_3808_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__60(v_toPure_3775_, v_inst_3776_, v_toBind_3777_, v_toMatcherInfo_3778_, v_inst_3779_, v___f_3780_, v_onMotive_3781_, v_discrs_3782_, v_inst_3783_, v_matcherName_3784_, v_onRemaining_3785_, v_remaining_3786_, v_inst_3787_, v_alts_3788_, v___f_3789_, v_onAlt_3790_, v___f_3791_, v_matcherApp_3792_, v_useSplitter_boxed_3806_, v_isCasesOn_boxed_3807_, v___f_3795_, v___x_3796_, v___x_3797_, v_toMonadExceptOf_3798_, v___f_3799_, v___f_3800_, v_matcherLevels_3801_, v_motive_3802_, v_onParams_3803_, v_params_3804_, v_numDiscrEqs_3805_);
return v_res_3808_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__61(lean_object* v___f_3809_, lean_object* v_numDiscrEqs_3810_){
_start:
{
lean_object* v___x_3811_; 
v___x_3811_ = lean_apply_1(v___f_3809_, v_numDiscrEqs_3810_);
return v___x_3811_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__1(void){
_start:
{
lean_object* v___x_3813_; lean_object* v___x_3814_; 
v___x_3813_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__0));
v___x_3814_ = l_Lean_stringToMessageData(v___x_3813_);
return v___x_3814_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__3(void){
_start:
{
lean_object* v___x_3816_; lean_object* v___x_3817_; 
v___x_3816_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__2));
v___x_3817_ = l_Lean_stringToMessageData(v___x_3816_);
return v___x_3817_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__63(lean_object* v_matcherName_3818_, lean_object* v_inst_3819_, lean_object* v_inst_3820_, lean_object* v_toBind_3821_, lean_object* v___f_3822_, lean_object* v_toPure_3823_, lean_object* v___f_3824_, lean_object* v_____do__lift_3825_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3825_))
{
lean_object* v_val_3833_; lean_object* v___x_3834_; lean_object* v___x_3835_; lean_object* v___x_3836_; 
lean_dec(v___f_3822_);
lean_dec_ref(v_inst_3820_);
lean_dec_ref(v_inst_3819_);
lean_dec(v_matcherName_3818_);
v_val_3833_ = lean_ctor_get(v_____do__lift_3825_, 0);
v___x_3834_ = l_Lean_Meta_Match_MatcherInfo_getNumDiscrEqs(v_val_3833_);
v___x_3835_ = lean_apply_2(v_toPure_3823_, lean_box(0), v___x_3834_);
v___x_3836_ = lean_apply_4(v_toBind_3821_, lean_box(0), lean_box(0), v___x_3835_, v___f_3824_);
return v___x_3836_;
}
else
{
lean_object* v___x_3826_; lean_object* v___x_3827_; lean_object* v___x_3828_; lean_object* v___x_3829_; lean_object* v___x_3830_; lean_object* v___x_3831_; lean_object* v___x_3832_; 
lean_dec(v___f_3824_);
lean_dec(v_toPure_3823_);
v___x_3826_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__1, &l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__1_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__1);
v___x_3827_ = l_Lean_MessageData_ofName(v_matcherName_3818_);
v___x_3828_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3828_, 0, v___x_3826_);
lean_ctor_set(v___x_3828_, 1, v___x_3827_);
v___x_3829_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__3, &l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__3_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__3);
v___x_3830_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3830_, 0, v___x_3828_);
lean_ctor_set(v___x_3830_, 1, v___x_3829_);
v___x_3831_ = l_Lean_throwError___redArg(v_inst_3819_, v_inst_3820_, v___x_3830_);
v___x_3832_ = lean_apply_4(v_toBind_3821_, lean_box(0), lean_box(0), v___x_3831_, v___f_3822_);
return v___x_3832_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__63___boxed(lean_object* v_matcherName_3837_, lean_object* v_inst_3838_, lean_object* v_inst_3839_, lean_object* v_toBind_3840_, lean_object* v___f_3841_, lean_object* v_toPure_3842_, lean_object* v___f_3843_, lean_object* v_____do__lift_3844_){
_start:
{
lean_object* v_res_3845_; 
v_res_3845_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__63(v_matcherName_3837_, v_inst_3838_, v_inst_3839_, v_toBind_3840_, v___f_3841_, v_toPure_3842_, v___f_3843_, v_____do__lift_3844_);
lean_dec(v_____do__lift_3844_);
return v_res_3845_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__64(lean_object* v_matcherApp_3846_, lean_object* v_toPure_3847_, uint8_t v_addEqualities_3848_, lean_object* v_inst_3849_, lean_object* v_toBind_3850_, lean_object* v_inst_3851_, lean_object* v_onMotive_3852_, lean_object* v_inst_3853_, lean_object* v_onRemaining_3854_, lean_object* v_inst_3855_, lean_object* v___f_3856_, lean_object* v_onAlt_3857_, lean_object* v___f_3858_, uint8_t v_useSplitter_3859_, lean_object* v___f_3860_, lean_object* v___x_3861_, lean_object* v___x_3862_, lean_object* v_toMonadExceptOf_3863_, lean_object* v___f_3864_, lean_object* v___f_3865_, lean_object* v_onParams_3866_, lean_object* v_inst_3867_, lean_object* v_____do__lift_3868_){
_start:
{
lean_object* v_toMatcherInfo_3869_; lean_object* v_matcherName_3870_; lean_object* v_matcherLevels_3871_; lean_object* v_params_3872_; lean_object* v_motive_3873_; lean_object* v_discrs_3874_; lean_object* v_alts_3875_; lean_object* v_remaining_3876_; uint8_t v_isCasesOn_3877_; lean_object* v___x_3878_; lean_object* v___x_3879_; lean_object* v___f_3880_; lean_object* v___x_3881_; lean_object* v___x_3882_; lean_object* v___f_3883_; 
v_toMatcherInfo_3869_ = lean_ctor_get(v_matcherApp_3846_, 0);
lean_inc_ref(v_toMatcherInfo_3869_);
v_matcherName_3870_ = lean_ctor_get(v_matcherApp_3846_, 1);
lean_inc_n(v_matcherName_3870_, 3);
v_matcherLevels_3871_ = lean_ctor_get(v_matcherApp_3846_, 2);
lean_inc_ref(v_matcherLevels_3871_);
v_params_3872_ = lean_ctor_get(v_matcherApp_3846_, 3);
lean_inc_ref(v_params_3872_);
v_motive_3873_ = lean_ctor_get(v_matcherApp_3846_, 4);
lean_inc_ref(v_motive_3873_);
v_discrs_3874_ = lean_ctor_get(v_matcherApp_3846_, 5);
lean_inc_ref(v_discrs_3874_);
v_alts_3875_ = lean_ctor_get(v_matcherApp_3846_, 6);
lean_inc_ref(v_alts_3875_);
v_remaining_3876_ = lean_ctor_get(v_matcherApp_3846_, 7);
lean_inc_ref(v_remaining_3876_);
v_isCasesOn_3877_ = l_Lean_isCasesOnRecursor(v_____do__lift_3868_, v_matcherName_3870_);
v___x_3878_ = lean_box(v_addEqualities_3848_);
v___x_3879_ = lean_box(v_isCasesOn_3877_);
lean_inc_n(v_toBind_3850_, 2);
lean_inc(v_inst_3849_);
lean_inc_n(v_toPure_3847_, 2);
v___f_3880_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__12___boxed), 8, 5);
lean_closure_set(v___f_3880_, 0, v_toPure_3847_);
lean_closure_set(v___f_3880_, 1, v___x_3878_);
lean_closure_set(v___f_3880_, 2, v_inst_3849_);
lean_closure_set(v___f_3880_, 3, v_toBind_3850_);
lean_closure_set(v___f_3880_, 4, v___x_3879_);
v___x_3881_ = lean_box(v_useSplitter_3859_);
v___x_3882_ = lean_box(v_isCasesOn_3877_);
lean_inc_ref(v_inst_3853_);
lean_inc_ref(v_inst_3851_);
v___f_3883_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__60___boxed), 31, 30);
lean_closure_set(v___f_3883_, 0, v_toPure_3847_);
lean_closure_set(v___f_3883_, 1, v_inst_3849_);
lean_closure_set(v___f_3883_, 2, v_toBind_3850_);
lean_closure_set(v___f_3883_, 3, v_toMatcherInfo_3869_);
lean_closure_set(v___f_3883_, 4, v_inst_3851_);
lean_closure_set(v___f_3883_, 5, v___f_3880_);
lean_closure_set(v___f_3883_, 6, v_onMotive_3852_);
lean_closure_set(v___f_3883_, 7, v_discrs_3874_);
lean_closure_set(v___f_3883_, 8, v_inst_3853_);
lean_closure_set(v___f_3883_, 9, v_matcherName_3870_);
lean_closure_set(v___f_3883_, 10, v_onRemaining_3854_);
lean_closure_set(v___f_3883_, 11, v_remaining_3876_);
lean_closure_set(v___f_3883_, 12, v_inst_3855_);
lean_closure_set(v___f_3883_, 13, v_alts_3875_);
lean_closure_set(v___f_3883_, 14, v___f_3856_);
lean_closure_set(v___f_3883_, 15, v_onAlt_3857_);
lean_closure_set(v___f_3883_, 16, v___f_3858_);
lean_closure_set(v___f_3883_, 17, v_matcherApp_3846_);
lean_closure_set(v___f_3883_, 18, v___x_3881_);
lean_closure_set(v___f_3883_, 19, v___x_3882_);
lean_closure_set(v___f_3883_, 20, v___f_3860_);
lean_closure_set(v___f_3883_, 21, v___x_3861_);
lean_closure_set(v___f_3883_, 22, v___x_3862_);
lean_closure_set(v___f_3883_, 23, v_toMonadExceptOf_3863_);
lean_closure_set(v___f_3883_, 24, v___f_3864_);
lean_closure_set(v___f_3883_, 25, v___f_3865_);
lean_closure_set(v___f_3883_, 26, v_matcherLevels_3871_);
lean_closure_set(v___f_3883_, 27, v_motive_3873_);
lean_closure_set(v___f_3883_, 28, v_onParams_3866_);
lean_closure_set(v___f_3883_, 29, v_params_3872_);
if (v_isCasesOn_3877_ == 0)
{
lean_object* v___f_3884_; lean_object* v___f_3885_; lean_object* v___x_3886_; lean_object* v___x_3887_; 
v___f_3884_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__61), 2, 1);
lean_closure_set(v___f_3884_, 0, v___f_3883_);
lean_inc_ref(v___f_3884_);
lean_inc(v_toBind_3850_);
lean_inc_ref(v_inst_3851_);
lean_inc(v_matcherName_3870_);
v___f_3885_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__63___boxed), 8, 7);
lean_closure_set(v___f_3885_, 0, v_matcherName_3870_);
lean_closure_set(v___f_3885_, 1, v_inst_3851_);
lean_closure_set(v___f_3885_, 2, v_inst_3853_);
lean_closure_set(v___f_3885_, 3, v_toBind_3850_);
lean_closure_set(v___f_3885_, 4, v___f_3884_);
lean_closure_set(v___f_3885_, 5, v_toPure_3847_);
lean_closure_set(v___f_3885_, 6, v___f_3884_);
v___x_3886_ = l_Lean_Meta_getMatcherInfo_x3f___redArg(v_inst_3851_, v_inst_3867_, v_matcherName_3870_);
v___x_3887_ = lean_apply_4(v_toBind_3850_, lean_box(0), lean_box(0), v___x_3886_, v___f_3885_);
return v___x_3887_;
}
else
{
lean_object* v___f_3888_; lean_object* v___x_3889_; lean_object* v___x_3890_; lean_object* v___x_3891_; 
lean_dec(v_matcherName_3870_);
lean_dec_ref(v_inst_3867_);
lean_dec_ref(v_inst_3853_);
lean_dec_ref(v_inst_3851_);
v___f_3888_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__61), 2, 1);
lean_closure_set(v___f_3888_, 0, v___f_3883_);
v___x_3889_ = lean_unsigned_to_nat(0u);
v___x_3890_ = lean_apply_2(v_toPure_3847_, lean_box(0), v___x_3889_);
v___x_3891_ = lean_apply_4(v_toBind_3850_, lean_box(0), lean_box(0), v___x_3890_, v___f_3888_);
return v___x_3891_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___lam__64___boxed(lean_object** _args){
lean_object* v_matcherApp_3892_ = _args[0];
lean_object* v_toPure_3893_ = _args[1];
lean_object* v_addEqualities_3894_ = _args[2];
lean_object* v_inst_3895_ = _args[3];
lean_object* v_toBind_3896_ = _args[4];
lean_object* v_inst_3897_ = _args[5];
lean_object* v_onMotive_3898_ = _args[6];
lean_object* v_inst_3899_ = _args[7];
lean_object* v_onRemaining_3900_ = _args[8];
lean_object* v_inst_3901_ = _args[9];
lean_object* v___f_3902_ = _args[10];
lean_object* v_onAlt_3903_ = _args[11];
lean_object* v___f_3904_ = _args[12];
lean_object* v_useSplitter_3905_ = _args[13];
lean_object* v___f_3906_ = _args[14];
lean_object* v___x_3907_ = _args[15];
lean_object* v___x_3908_ = _args[16];
lean_object* v_toMonadExceptOf_3909_ = _args[17];
lean_object* v___f_3910_ = _args[18];
lean_object* v___f_3911_ = _args[19];
lean_object* v_onParams_3912_ = _args[20];
lean_object* v_inst_3913_ = _args[21];
lean_object* v_____do__lift_3914_ = _args[22];
_start:
{
uint8_t v_addEqualities_boxed_3915_; uint8_t v_useSplitter_boxed_3916_; lean_object* v_res_3917_; 
v_addEqualities_boxed_3915_ = lean_unbox(v_addEqualities_3894_);
v_useSplitter_boxed_3916_ = lean_unbox(v_useSplitter_3905_);
v_res_3917_ = l_Lean_Meta_MatcherApp_transform___redArg___lam__64(v_matcherApp_3892_, v_toPure_3893_, v_addEqualities_boxed_3915_, v_inst_3895_, v_toBind_3896_, v_inst_3897_, v_onMotive_3898_, v_inst_3899_, v_onRemaining_3900_, v_inst_3901_, v___f_3902_, v_onAlt_3903_, v___f_3904_, v_useSplitter_boxed_3916_, v___f_3906_, v___x_3907_, v___x_3908_, v_toMonadExceptOf_3909_, v___f_3910_, v___f_3911_, v_onParams_3912_, v_inst_3913_, v_____do__lift_3914_);
lean_dec_ref(v_____do__lift_3914_);
return v_res_3917_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__0(void){
_start:
{
lean_object* v___x_3918_; 
v___x_3918_ = l_Subarray_empty___redArg();
return v___x_3918_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__1(void){
_start:
{
lean_object* v___x_3919_; lean_object* v___x_3920_; 
v___x_3919_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__0, &l_Lean_Meta_MatcherApp_transform___redArg___closed__0_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__0);
v___x_3920_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3920_, 0, v___x_3919_);
lean_ctor_set(v___x_3920_, 1, v___x_3919_);
return v___x_3920_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__2(void){
_start:
{
lean_object* v___x_3921_; lean_object* v___x_3922_; lean_object* v___x_3923_; 
v___x_3921_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__1, &l_Lean_Meta_MatcherApp_transform___redArg___closed__1_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__1);
v___x_3922_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__0, &l_Lean_Meta_MatcherApp_transform___redArg___closed__0_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__0);
v___x_3923_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3923_, 0, v___x_3922_);
lean_ctor_set(v___x_3923_, 1, v___x_3921_);
return v___x_3923_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__3(void){
_start:
{
lean_object* v___x_3924_; 
v___x_3924_ = l_Array_instInhabited___redArg();
return v___x_3924_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__4(void){
_start:
{
lean_object* v___x_3925_; lean_object* v___x_3926_; lean_object* v___x_3927_; 
v___x_3925_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__2, &l_Lean_Meta_MatcherApp_transform___redArg___closed__2_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__2);
v___x_3926_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__0, &l_Lean_Meta_MatcherApp_transform___redArg___closed__0_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__0);
v___x_3927_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3927_, 0, v___x_3926_);
lean_ctor_set(v___x_3927_, 1, v___x_3925_);
return v___x_3927_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__5(void){
_start:
{
lean_object* v___x_3928_; lean_object* v___x_3929_; lean_object* v___x_3930_; 
v___x_3928_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__4, &l_Lean_Meta_MatcherApp_transform___redArg___closed__4_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__4);
v___x_3929_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__0, &l_Lean_Meta_MatcherApp_transform___redArg___closed__0_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__0);
v___x_3930_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3930_, 0, v___x_3929_);
lean_ctor_set(v___x_3930_, 1, v___x_3928_);
return v___x_3930_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__6(void){
_start:
{
lean_object* v___x_3931_; lean_object* v___x_3932_; lean_object* v___x_3933_; 
v___x_3931_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__5, &l_Lean_Meta_MatcherApp_transform___redArg___closed__5_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__5);
v___x_3932_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__3, &l_Lean_Meta_MatcherApp_transform___redArg___closed__3_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__3);
v___x_3933_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3933_, 0, v___x_3932_);
lean_ctor_set(v___x_3933_, 1, v___x_3931_);
return v___x_3933_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__7(void){
_start:
{
lean_object* v___x_3934_; lean_object* v___x_3935_; 
v___x_3934_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__6, &l_Lean_Meta_MatcherApp_transform___redArg___closed__6_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__6);
v___x_3935_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3935_, 0, v___x_3934_);
return v___x_3935_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg(lean_object* v_inst_3936_, lean_object* v_inst_3937_, lean_object* v_inst_3938_, lean_object* v_inst_3939_, lean_object* v_inst_3940_, lean_object* v_matcherApp_3941_, uint8_t v_useSplitter_3942_, uint8_t v_addEqualities_3943_, lean_object* v_onParams_3944_, lean_object* v_onMotive_3945_, lean_object* v_onAlt_3946_, lean_object* v_onRemaining_3947_){
_start:
{
lean_object* v_toApplicative_3948_; lean_object* v_toBind_3949_; lean_object* v_getEnv_3950_; lean_object* v_toPure_3951_; lean_object* v_toMonadExceptOf_3952_; lean_object* v___x_3953_; lean_object* v___x_3954_; lean_object* v___f_3955_; lean_object* v___f_3956_; lean_object* v___f_3957_; lean_object* v___x_3958_; lean_object* v___f_3959_; lean_object* v___f_3960_; lean_object* v___f_3961_; lean_object* v___x_3962_; lean_object* v___x_3963_; lean_object* v___x_3964_; lean_object* v___f_3965_; lean_object* v___x_3966_; 
v_toApplicative_3948_ = lean_ctor_get(v_inst_3938_, 0);
v_toBind_3949_ = lean_ctor_get(v_inst_3938_, 1);
lean_inc_n(v_toBind_3949_, 3);
v_getEnv_3950_ = lean_ctor_get(v_inst_3940_, 0);
lean_inc(v_getEnv_3950_);
v_toPure_3951_ = lean_ctor_get(v_toApplicative_3948_, 1);
lean_inc_n(v_toPure_3951_, 4);
v_toMonadExceptOf_3952_ = lean_ctor_get(v_inst_3939_, 0);
lean_inc_ref(v_toMonadExceptOf_3952_);
v___x_3953_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__7, &l_Lean_Meta_MatcherApp_transform___redArg___closed__7_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__7);
lean_inc_ref_n(v_inst_3938_, 4);
v___x_3954_ = l_instInhabitedOfMonad___redArg(v_inst_3938_, v___x_3953_);
lean_inc_ref(v_inst_3939_);
v___f_3955_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3955_, 0, v_inst_3938_);
lean_closure_set(v___f_3955_, 1, v_inst_3939_);
lean_inc_n(v_inst_3936_, 2);
v___f_3956_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_3956_, 0, v_inst_3936_);
v___f_3957_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_3957_, 0, v_inst_3938_);
lean_closure_set(v___f_3957_, 1, v___f_3956_);
v___x_3958_ = l_Lean_instInhabitedExpr;
v___f_3959_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__5), 6, 3);
lean_closure_set(v___f_3959_, 0, v_toPure_3951_);
lean_closure_set(v___f_3959_, 1, v_inst_3936_);
lean_closure_set(v___f_3959_, 2, v_toBind_3949_);
v___f_3960_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__6), 2, 1);
lean_closure_set(v___f_3960_, 0, v_toPure_3951_);
v___f_3961_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__7), 2, 1);
lean_closure_set(v___f_3961_, 0, v_toPure_3951_);
v___x_3962_ = l_instInhabitedOfMonad___redArg(v_inst_3938_, v___x_3958_);
v___x_3963_ = lean_box(v_addEqualities_3943_);
v___x_3964_ = lean_box(v_useSplitter_3942_);
v___f_3965_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__64___boxed), 23, 22);
lean_closure_set(v___f_3965_, 0, v_matcherApp_3941_);
lean_closure_set(v___f_3965_, 1, v_toPure_3951_);
lean_closure_set(v___f_3965_, 2, v___x_3963_);
lean_closure_set(v___f_3965_, 3, v_inst_3936_);
lean_closure_set(v___f_3965_, 4, v_toBind_3949_);
lean_closure_set(v___f_3965_, 5, v_inst_3938_);
lean_closure_set(v___f_3965_, 6, v_onMotive_3945_);
lean_closure_set(v___f_3965_, 7, v_inst_3939_);
lean_closure_set(v___f_3965_, 8, v_onRemaining_3947_);
lean_closure_set(v___f_3965_, 9, v_inst_3937_);
lean_closure_set(v___f_3965_, 10, v___f_3961_);
lean_closure_set(v___f_3965_, 11, v_onAlt_3946_);
lean_closure_set(v___f_3965_, 12, v___f_3957_);
lean_closure_set(v___f_3965_, 13, v___x_3964_);
lean_closure_set(v___f_3965_, 14, v___f_3960_);
lean_closure_set(v___f_3965_, 15, v___x_3954_);
lean_closure_set(v___f_3965_, 16, v___x_3962_);
lean_closure_set(v___f_3965_, 17, v_toMonadExceptOf_3952_);
lean_closure_set(v___f_3965_, 18, v___f_3955_);
lean_closure_set(v___f_3965_, 19, v___f_3959_);
lean_closure_set(v___f_3965_, 20, v_onParams_3944_);
lean_closure_set(v___f_3965_, 21, v_inst_3940_);
v___x_3966_ = lean_apply_4(v_toBind_3949_, lean_box(0), lean_box(0), v_getEnv_3950_, v___f_3965_);
return v___x_3966_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___redArg___boxed(lean_object* v_inst_3967_, lean_object* v_inst_3968_, lean_object* v_inst_3969_, lean_object* v_inst_3970_, lean_object* v_inst_3971_, lean_object* v_matcherApp_3972_, lean_object* v_useSplitter_3973_, lean_object* v_addEqualities_3974_, lean_object* v_onParams_3975_, lean_object* v_onMotive_3976_, lean_object* v_onAlt_3977_, lean_object* v_onRemaining_3978_){
_start:
{
uint8_t v_useSplitter_boxed_3979_; uint8_t v_addEqualities_boxed_3980_; lean_object* v_res_3981_; 
v_useSplitter_boxed_3979_ = lean_unbox(v_useSplitter_3973_);
v_addEqualities_boxed_3980_ = lean_unbox(v_addEqualities_3974_);
v_res_3981_ = l_Lean_Meta_MatcherApp_transform___redArg(v_inst_3967_, v_inst_3968_, v_inst_3969_, v_inst_3970_, v_inst_3971_, v_matcherApp_3972_, v_useSplitter_boxed_3979_, v_addEqualities_boxed_3980_, v_onParams_3975_, v_onMotive_3976_, v_onAlt_3977_, v_onRemaining_3978_);
return v_res_3981_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform(lean_object* v_n_3982_, lean_object* v_inst_3983_, lean_object* v_inst_3984_, lean_object* v_inst_3985_, lean_object* v_inst_3986_, lean_object* v_inst_3987_, lean_object* v_inst_3988_, lean_object* v_inst_3989_, lean_object* v_inst_3990_, lean_object* v_matcherApp_3991_, uint8_t v_useSplitter_3992_, uint8_t v_addEqualities_3993_, lean_object* v_onParams_3994_, lean_object* v_onMotive_3995_, lean_object* v_onAlt_3996_, lean_object* v_onRemaining_3997_){
_start:
{
lean_object* v___x_3998_; 
v___x_3998_ = l_Lean_Meta_MatcherApp_transform___redArg(v_inst_3983_, v_inst_3984_, v_inst_3985_, v_inst_3986_, v_inst_3987_, v_matcherApp_3991_, v_useSplitter_3992_, v_addEqualities_3993_, v_onParams_3994_, v_onMotive_3995_, v_onAlt_3996_, v_onRemaining_3997_);
return v___x_3998_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___boxed(lean_object* v_n_3999_, lean_object* v_inst_4000_, lean_object* v_inst_4001_, lean_object* v_inst_4002_, lean_object* v_inst_4003_, lean_object* v_inst_4004_, lean_object* v_inst_4005_, lean_object* v_inst_4006_, lean_object* v_inst_4007_, lean_object* v_matcherApp_4008_, lean_object* v_useSplitter_4009_, lean_object* v_addEqualities_4010_, lean_object* v_onParams_4011_, lean_object* v_onMotive_4012_, lean_object* v_onAlt_4013_, lean_object* v_onRemaining_4014_){
_start:
{
uint8_t v_useSplitter_boxed_4015_; uint8_t v_addEqualities_boxed_4016_; lean_object* v_res_4017_; 
v_useSplitter_boxed_4015_ = lean_unbox(v_useSplitter_4009_);
v_addEqualities_boxed_4016_ = lean_unbox(v_addEqualities_4010_);
v_res_4017_ = l_Lean_Meta_MatcherApp_transform(v_n_3999_, v_inst_4000_, v_inst_4001_, v_inst_4002_, v_inst_4003_, v_inst_4004_, v_inst_4005_, v_inst_4006_, v_inst_4007_, v_matcherApp_4008_, v_useSplitter_boxed_4015_, v_addEqualities_boxed_4016_, v_onParams_4011_, v_onMotive_4012_, v_onAlt_4013_, v_onRemaining_4014_);
lean_dec_ref(v_inst_4007_);
lean_dec(v_inst_4006_);
lean_dec_ref(v_inst_4005_);
return v_res_4017_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_inferMatchType___lam__0(lean_object* v___y_4018_, lean_object* v___y_4019_, lean_object* v___y_4020_, lean_object* v___y_4021_, lean_object* v___y_4022_){
_start:
{
uint8_t v_tag_4024_; 
v_tag_4024_ = 0;
struct lean_results_1 _res = {v___y_4018_, v_tag_4024_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__0___boxed(lean_object* v___y_4025_, lean_object* v___y_4026_, lean_object* v___y_4027_, lean_object* v___y_4028_, lean_object* v___y_4029_, lean_object* v___y_4030_){
_start:
{
lean_object* v_res_4031_; 
{
struct lean_results_1 _res = l_Lean_Meta_MatcherApp_inferMatchType___lam__0(v___y_4025_, v___y_4026_, v___y_4027_, v___y_4028_, v___y_4029_);
v_res_4031_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4031_, 0, _res.v0);
}
lean_dec(v___y_4029_);
lean_dec_ref(v___y_4028_);
lean_dec(v___y_4027_);
lean_dec_ref(v___y_4026_);
return v_res_4031_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_inferMatchType___lam__1(lean_object* v___y_4032_, lean_object* v___y_4033_, lean_object* v___y_4034_, lean_object* v___y_4035_, lean_object* v___y_4036_){
_start:
{
uint8_t v_tag_4038_; 
v_tag_4038_ = 0;
struct lean_results_1 _res = {v___y_4032_, v_tag_4038_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__1___boxed(lean_object* v___y_4039_, lean_object* v___y_4040_, lean_object* v___y_4041_, lean_object* v___y_4042_, lean_object* v___y_4043_, lean_object* v___y_4044_){
_start:
{
lean_object* v_res_4045_; 
{
struct lean_results_1 _res = l_Lean_Meta_MatcherApp_inferMatchType___lam__1(v___y_4039_, v___y_4040_, v___y_4041_, v___y_4042_, v___y_4043_);
v_res_4045_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4045_, 0, _res.v0);
}
lean_dec(v___y_4043_);
lean_dec_ref(v___y_4042_);
lean_dec(v___y_4041_);
lean_dec_ref(v___y_4040_);
return v_res_4045_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1_spec__11(lean_object* v_opts_4046_, lean_object* v_opt_4047_){
_start:
{
lean_object* v_name_4048_; lean_object* v_defValue_4049_; lean_object* v_map_4050_; lean_object* v___x_4051_; 
v_name_4048_ = lean_ctor_get(v_opt_4047_, 0);
v_defValue_4049_ = lean_ctor_get(v_opt_4047_, 1);
v_map_4050_ = lean_ctor_get(v_opts_4046_, 0);
v___x_4051_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_4050_, v_name_4048_);
if (!lean_is_scalar(v___x_4051_))
{
lean_object* v_val_4053_; 
v_val_4053_ = lean_ctor_get(v___x_4051_, 0);
lean_inc(v_val_4053_);
lean_dec_ref_known(v___x_4051_, 1);
if (lean_obj_tag(v_val_4053_) == 1)
{
uint8_t v_v_4054_; 
v_v_4054_ = lean_ctor_get_uint8(v_val_4053_, 0);
lean_dec_ref_known(v_val_4053_, 0);
return v_v_4054_;
}
else
{
uint8_t v___x_4055_; 
lean_dec(v_val_4053_);
v___x_4055_ = lean_unbox(v_defValue_4049_);
return v___x_4055_;
}
}
else
{
uint8_t v___x_4052_; 
v___x_4052_ = lean_unbox(v_defValue_4049_);
return v___x_4052_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1_spec__11___boxed(lean_object* v_opts_4056_, lean_object* v_opt_4057_){
_start:
{
uint8_t v_res_4058_; lean_object* v_r_4059_; 
v_res_4058_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1_spec__11(v_opts_4056_, v_opt_4057_);
lean_dec_ref(v_opt_4057_);
lean_dec_ref(v_opts_4056_);
v_r_4059_ = lean_box(v_res_4058_);
return v_r_4059_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0(uint8_t v_suppressElabErrors_4068_, lean_object* v_x_4069_){
_start:
{
if (lean_obj_tag(v_x_4069_) == 1)
{
lean_object* v_pre_4070_; 
v_pre_4070_ = lean_ctor_get(v_x_4069_, 0);
switch(lean_obj_tag(v_pre_4070_))
{
case 1:
{
lean_object* v_pre_4071_; 
v_pre_4071_ = lean_ctor_get(v_pre_4070_, 0);
switch(lean_obj_tag(v_pre_4071_))
{
case 0:
{
lean_object* v_str_4072_; lean_object* v_str_4073_; lean_object* v___x_4074_; uint8_t v___x_4075_; 
v_str_4072_ = lean_ctor_get(v_x_4069_, 1);
v_str_4073_ = lean_ctor_get(v_pre_4070_, 1);
v___x_4074_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__0));
v___x_4075_ = lean_string_dec_eq(v_str_4073_, v___x_4074_);
if (v___x_4075_ == 0)
{
lean_object* v___x_4076_; uint8_t v___x_4077_; 
v___x_4076_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__1));
v___x_4077_ = lean_string_dec_eq(v_str_4073_, v___x_4076_);
if (v___x_4077_ == 0)
{
return v___x_4077_;
}
else
{
lean_object* v___x_4078_; uint8_t v___x_4079_; 
v___x_4078_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__2));
v___x_4079_ = lean_string_dec_eq(v_str_4072_, v___x_4078_);
if (v___x_4079_ == 0)
{
return v___x_4079_;
}
else
{
return v_suppressElabErrors_4068_;
}
}
}
else
{
lean_object* v___x_4080_; uint8_t v___x_4081_; 
v___x_4080_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__3));
v___x_4081_ = lean_string_dec_eq(v_str_4072_, v___x_4080_);
if (v___x_4081_ == 0)
{
return v___x_4081_;
}
else
{
return v_suppressElabErrors_4068_;
}
}
}
case 1:
{
lean_object* v_pre_4082_; 
v_pre_4082_ = lean_ctor_get(v_pre_4071_, 0);
if (lean_obj_tag(v_pre_4082_) == 0)
{
lean_object* v_str_4083_; lean_object* v_str_4084_; lean_object* v_str_4085_; lean_object* v___x_4086_; uint8_t v___x_4087_; 
v_str_4083_ = lean_ctor_get(v_x_4069_, 1);
v_str_4084_ = lean_ctor_get(v_pre_4070_, 1);
v_str_4085_ = lean_ctor_get(v_pre_4071_, 1);
v___x_4086_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__4));
v___x_4087_ = lean_string_dec_eq(v_str_4085_, v___x_4086_);
if (v___x_4087_ == 0)
{
return v___x_4087_;
}
else
{
lean_object* v___x_4088_; uint8_t v___x_4089_; 
v___x_4088_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__5));
v___x_4089_ = lean_string_dec_eq(v_str_4084_, v___x_4088_);
if (v___x_4089_ == 0)
{
return v___x_4089_;
}
else
{
lean_object* v___x_4090_; uint8_t v___x_4091_; 
v___x_4090_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__6));
v___x_4091_ = lean_string_dec_eq(v_str_4083_, v___x_4090_);
if (v___x_4091_ == 0)
{
return v___x_4091_;
}
else
{
return v_suppressElabErrors_4068_;
}
}
}
}
else
{
uint8_t v___x_4092_; 
v___x_4092_ = 0;
return v___x_4092_;
}
}
default: 
{
uint8_t v___x_4093_; 
v___x_4093_ = 0;
return v___x_4093_;
}
}
}
case 0:
{
lean_object* v_str_4094_; lean_object* v___x_4095_; uint8_t v___x_4096_; 
v_str_4094_ = lean_ctor_get(v_x_4069_, 1);
v___x_4095_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___closed__7));
v___x_4096_ = lean_string_dec_eq(v_str_4094_, v___x_4095_);
if (v___x_4096_ == 0)
{
return v___x_4096_;
}
else
{
return v_suppressElabErrors_4068_;
}
}
default: 
{
uint8_t v___x_4097_; 
v___x_4097_ = 0;
return v___x_4097_;
}
}
}
else
{
uint8_t v___x_4098_; 
v___x_4098_ = 0;
return v___x_4098_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___boxed(lean_object* v_suppressElabErrors_4099_, lean_object* v_x_4100_){
_start:
{
uint8_t v_suppressElabErrors_boxed_4101_; uint8_t v_res_4102_; lean_object* v_r_4103_; 
v_suppressElabErrors_boxed_4101_ = lean_unbox(v_suppressElabErrors_4099_);
v_res_4102_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0(v_suppressElabErrors_boxed_4101_, v_x_4100_);
lean_dec(v_x_4100_);
v_r_4103_ = lean_box(v_res_4102_);
return v_r_4103_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1(lean_object* v_ref_4105_, lean_object* v_msgData_4106_, uint8_t v_severity_4107_, uint8_t v_isSilent_4108_, lean_object* v___y_4109_, lean_object* v___y_4110_, lean_object* v___y_4111_, lean_object* v___y_4112_){
_start:
{
lean_object* v___y_4115_; uint8_t v___y_4116_; uint8_t v___y_4117_; lean_object* v___y_4118_; lean_object* v___y_4119_; lean_object* v___y_4120_; lean_object* v___y_4121_; lean_object* v_toCold_4122_; lean_object* v___y_4123_; lean_object* v___y_4152_; lean_object* v___y_4153_; lean_object* v___y_4154_; uint8_t v___y_4155_; uint8_t v___y_4156_; lean_object* v___y_4157_; uint8_t v___y_4158_; lean_object* v___y_4159_; lean_object* v___y_4173_; lean_object* v___y_4174_; uint8_t v___y_4175_; uint8_t v___y_4176_; uint8_t v___y_4177_; lean_object* v___y_4178_; lean_object* v___y_4179_; uint8_t v___y_4183_; uint8_t v___y_4184_; uint8_t v___x_4194_; uint8_t v___y_4196_; uint8_t v___x_4202_; 
v___x_4194_ = 2;
v___x_4202_ = l_Lean_instBEqMessageSeverity_beq(v_severity_4107_, v___x_4194_);
if (v___x_4202_ == 0)
{
v___y_4196_ = v___x_4202_;
goto v___jp_4195_;
}
else
{
uint8_t v___x_4203_; 
lean_inc_ref(v_msgData_4106_);
v___x_4203_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_4106_);
if (v___x_4203_ == 0)
{
v___y_4196_ = v___x_4203_;
goto v___jp_4195_;
}
else
{
lean_object* v___x_4204_; uint8_t v_tag_4205_; 
lean_dec_ref(v_msgData_4106_);
v___x_4204_ = lean_box(0);
v_tag_4205_ = 0;
struct lean_results_1 _res = {v___x_4204_, v_tag_4205_};
return _res;
}
}
v___jp_4114_:
{
lean_object* v_currNamespace_4124_; lean_object* v_openDecls_4125_; lean_object* v___x_4126_; lean_object* v___x_4127_; lean_object* v___x_4128_; lean_object* v___x_4129_; lean_object* v_env_4130_; lean_object* v_nextMacroScope_4131_; lean_object* v_ngen_4132_; lean_object* v_auxDeclNGen_4133_; lean_object* v_traceState_4134_; lean_object* v_cache_4135_; lean_object* v_recordedDeps_4136_; lean_object* v_messages_4137_; lean_object* v_infoState_4138_; lean_object* v_snapshotTasks_4139_; lean_object* v___x_4141_; uint8_t v_isShared_4142_; uint8_t v_isSharedCheck_4150_; 
v_currNamespace_4124_ = lean_ctor_get(v_toCold_4122_, 4);
v_openDecls_4125_ = lean_ctor_get(v_toCold_4122_, 5);
lean_inc(v_openDecls_4125_);
lean_inc(v_currNamespace_4124_);
v___x_4126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4126_, 0, v_currNamespace_4124_);
lean_ctor_set(v___x_4126_, 1, v_openDecls_4125_);
v___x_4127_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_4127_, 0, v___x_4126_);
lean_ctor_set(v___x_4127_, 1, v___y_4119_);
lean_inc_ref(v___y_4118_);
lean_inc_ref(v___y_4115_);
v___x_4128_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_4128_, 0, v___y_4115_);
lean_ctor_set(v___x_4128_, 1, v___y_4121_);
lean_ctor_set(v___x_4128_, 2, v___y_4120_);
lean_ctor_set(v___x_4128_, 3, v___y_4118_);
lean_ctor_set(v___x_4128_, 4, v___x_4127_);
lean_ctor_set_uint8(v___x_4128_, sizeof(void*)*5, v___y_4117_);
lean_ctor_set_uint8(v___x_4128_, sizeof(void*)*5 + 1, v___y_4116_);
lean_ctor_set_uint8(v___x_4128_, sizeof(void*)*5 + 2, v_isSilent_4108_);
v___x_4129_ = lean_st_ref_take(v___y_4123_);
v_env_4130_ = lean_ctor_get(v___x_4129_, 0);
v_nextMacroScope_4131_ = lean_ctor_get(v___x_4129_, 1);
v_ngen_4132_ = lean_ctor_get(v___x_4129_, 2);
v_auxDeclNGen_4133_ = lean_ctor_get(v___x_4129_, 3);
v_traceState_4134_ = lean_ctor_get(v___x_4129_, 4);
v_cache_4135_ = lean_ctor_get(v___x_4129_, 5);
v_recordedDeps_4136_ = lean_ctor_get(v___x_4129_, 6);
v_messages_4137_ = lean_ctor_get(v___x_4129_, 7);
v_infoState_4138_ = lean_ctor_get(v___x_4129_, 8);
v_snapshotTasks_4139_ = lean_ctor_get(v___x_4129_, 9);
v_isSharedCheck_4150_ = !lean_is_exclusive(v___x_4129_);
if (v_isSharedCheck_4150_ == 0)
{
v___x_4141_ = v___x_4129_;
v_isShared_4142_ = v_isSharedCheck_4150_;
goto v_resetjp_4140_;
}
else
{
lean_inc(v_snapshotTasks_4139_);
lean_inc(v_infoState_4138_);
lean_inc(v_messages_4137_);
lean_inc(v_recordedDeps_4136_);
lean_inc(v_cache_4135_);
lean_inc(v_traceState_4134_);
lean_inc(v_auxDeclNGen_4133_);
lean_inc(v_ngen_4132_);
lean_inc(v_nextMacroScope_4131_);
lean_inc(v_env_4130_);
lean_dec(v___x_4129_);
v___x_4141_ = lean_box(0);
v_isShared_4142_ = v_isSharedCheck_4150_;
goto v_resetjp_4140_;
}
v_resetjp_4140_:
{
lean_object* v___x_4143_; lean_object* v___x_4144_; lean_object* v___x_4146_; 
v___x_4143_ = lean_box(0);
v___x_4144_ = l_Lean_MessageLog_add(v___x_4128_, v_messages_4137_);
if (v_isShared_4142_ == 0)
{
lean_ctor_set(v___x_4141_, 7, v___x_4144_);
v___x_4146_ = v___x_4141_;
goto v_reusejp_4145_;
}
else
{
lean_object* v_reuseFailAlloc_4149_; 
v_reuseFailAlloc_4149_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4149_, 0, v_env_4130_);
lean_ctor_set(v_reuseFailAlloc_4149_, 1, v_nextMacroScope_4131_);
lean_ctor_set(v_reuseFailAlloc_4149_, 2, v_ngen_4132_);
lean_ctor_set(v_reuseFailAlloc_4149_, 3, v_auxDeclNGen_4133_);
lean_ctor_set(v_reuseFailAlloc_4149_, 4, v_traceState_4134_);
lean_ctor_set(v_reuseFailAlloc_4149_, 5, v_cache_4135_);
lean_ctor_set(v_reuseFailAlloc_4149_, 6, v_recordedDeps_4136_);
lean_ctor_set(v_reuseFailAlloc_4149_, 7, v___x_4144_);
lean_ctor_set(v_reuseFailAlloc_4149_, 8, v_infoState_4138_);
lean_ctor_set(v_reuseFailAlloc_4149_, 9, v_snapshotTasks_4139_);
v___x_4146_ = v_reuseFailAlloc_4149_;
goto v_reusejp_4145_;
}
v_reusejp_4145_:
{
lean_object* v___x_4147_; uint8_t v_tag_4148_; 
v___x_4147_ = lean_st_ref_put(v___y_4123_, v___x_4146_);
v_tag_4148_ = 0;
struct lean_results_1 _res = {v___x_4143_, v_tag_4148_};
return _res;
}
}
}
v___jp_4151_:
{
lean_object* v_fileName_4160_; lean_object* v_fileMap_4161_; lean_object* v___x_4162_; lean_object* v___y_4163_; uint8_t v___y_4164_; lean_object* v___x_4165_; lean_object* v___x_4166_; lean_object* v___x_4167_; lean_object* v___x_4168_; 
v_fileName_4160_ = lean_ctor_get(v___y_4154_, 0);
v_fileMap_4161_ = lean_ctor_get(v___y_4154_, 1);
v___x_4162_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_4106_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0_spec__0(v___x_4162_, v___y_4109_, v___y_4110_, v___y_4111_, v___y_4112_);
v___y_4163_ = _res.v0;
v___y_4164_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_4161_, 2);
v___x_4165_ = l_Lean_FileMap_toPosition(v_fileMap_4161_, v___y_4157_);
lean_dec(v___y_4157_);
v___x_4166_ = l_Lean_FileMap_toPosition(v_fileMap_4161_, v___y_4159_);
lean_dec(v___y_4159_);
v___x_4167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4167_, 0, v___x_4166_);
v___x_4168_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___closed__0));
if (v___y_4158_ == 0)
{
lean_dec_ref(v___y_4153_);
v___y_4115_ = v_fileName_4160_;
v___y_4116_ = v___y_4155_;
v___y_4117_ = v___y_4156_;
v___y_4118_ = v___x_4168_;
v___y_4119_ = v___y_4163_;
v___y_4120_ = v___x_4167_;
v___y_4121_ = v___x_4165_;
v_toCold_4122_ = v___y_4152_;
v___y_4123_ = v___y_4112_;
goto v___jp_4114_;
}
else
{
uint8_t v___x_4169_; 
lean_inc(v___y_4163_);
v___x_4169_ = l_Lean_MessageData_hasTag(v___y_4153_, v___y_4163_);
if (v___x_4169_ == 0)
{
lean_object* v___x_4170_; uint8_t v_tag_4171_; 
lean_dec_ref_known(v___x_4167_, 1);
lean_dec_ref(v___x_4165_);
lean_dec(v___y_4163_);
v___x_4170_ = lean_box(0);
v_tag_4171_ = 0;
struct lean_results_1 _res = {v___x_4170_, v_tag_4171_};
return _res;
}
else
{
v___y_4115_ = v_fileName_4160_;
v___y_4116_ = v___y_4155_;
v___y_4117_ = v___y_4156_;
v___y_4118_ = v___x_4168_;
v___y_4119_ = v___y_4163_;
v___y_4120_ = v___x_4167_;
v___y_4121_ = v___x_4165_;
v_toCold_4122_ = v___y_4152_;
v___y_4123_ = v___y_4112_;
goto v___jp_4114_;
}
}
}
v___jp_4172_:
{
lean_object* v___x_4180_; 
v___x_4180_ = l_Lean_Syntax_getTailPos_x3f(v___y_4178_, v___y_4177_);
lean_dec(v___y_4178_);
if (!lean_is_scalar(v___x_4180_))
{
lean_object* v_val_4181_; 
v_val_4181_ = lean_ctor_get(v___x_4180_, 0);
lean_inc(v_val_4181_);
lean_dec_ref_known(v___x_4180_, 1);
v___y_4152_ = v___y_4173_;
v___y_4153_ = v___y_4174_;
v___y_4154_ = v___y_4173_;
v___y_4155_ = v___y_4176_;
v___y_4156_ = v___y_4177_;
v___y_4157_ = v___y_4179_;
v___y_4158_ = v___y_4175_;
v___y_4159_ = v_val_4181_;
goto v___jp_4151_;
}
else
{
lean_inc(v___y_4179_);
v___y_4152_ = v___y_4173_;
v___y_4153_ = v___y_4174_;
v___y_4154_ = v___y_4173_;
v___y_4155_ = v___y_4176_;
v___y_4156_ = v___y_4177_;
v___y_4157_ = v___y_4179_;
v___y_4158_ = v___y_4175_;
v___y_4159_ = v___y_4179_;
goto v___jp_4151_;
}
}
v___jp_4182_:
{
lean_object* v_toCold_4185_; lean_object* v_ref_4186_; uint8_t v_suppressElabErrors_4187_; lean_object* v___x_4188_; lean_object* v___f_4189_; lean_object* v_ref_4190_; lean_object* v___x_4191_; 
v_toCold_4185_ = lean_ctor_get(v___y_4111_, 0);
v_ref_4186_ = lean_ctor_get(v___y_4111_, 2);
v_suppressElabErrors_4187_ = lean_ctor_get_uint8(v___y_4111_, sizeof(void*)*3 + 2);
v___x_4188_ = lean_box(v_suppressElabErrors_4187_);
v___f_4189_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4189_, 0, v___x_4188_);
v_ref_4190_ = l_Lean_replaceRef(v_ref_4105_, v_ref_4186_);
v___x_4191_ = l_Lean_Syntax_getPos_x3f(v_ref_4190_, v___y_4183_);
if (!lean_is_scalar(v___x_4191_))
{
lean_object* v_val_4193_; 
v_val_4193_ = lean_ctor_get(v___x_4191_, 0);
lean_inc(v_val_4193_);
lean_dec_ref_known(v___x_4191_, 1);
v___y_4173_ = v_toCold_4185_;
v___y_4174_ = v___f_4189_;
v___y_4175_ = v_suppressElabErrors_4187_;
v___y_4176_ = v___y_4184_;
v___y_4177_ = v___y_4183_;
v___y_4178_ = v_ref_4190_;
v___y_4179_ = v_val_4193_;
goto v___jp_4172_;
}
else
{
lean_object* v___x_4192_; 
v___x_4192_ = lean_unsigned_to_nat(0u);
v___y_4173_ = v_toCold_4185_;
v___y_4174_ = v___f_4189_;
v___y_4175_ = v_suppressElabErrors_4187_;
v___y_4176_ = v___y_4184_;
v___y_4177_ = v___y_4183_;
v___y_4178_ = v_ref_4190_;
v___y_4179_ = v___x_4192_;
goto v___jp_4172_;
}
}
v___jp_4195_:
{
uint8_t v___x_4197_; uint8_t v___x_4198_; 
v___x_4197_ = 1;
v___x_4198_ = l_Lean_instBEqMessageSeverity_beq(v_severity_4107_, v___x_4197_);
if (v___x_4198_ == 0)
{
v___y_4183_ = v___y_4196_;
v___y_4184_ = v_severity_4107_;
goto v___jp_4182_;
}
else
{
lean_object* v___x_4199_; lean_object* v___x_4200_; uint8_t v___x_4201_; 
v___x_4199_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4111_);
v___x_4200_ = l_Lean_warningAsError;
v___x_4201_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1_spec__11(v___x_4199_, v___x_4200_);
lean_dec_ref(v___x_4199_);
if (v___x_4201_ == 0)
{
v___y_4183_ = v___y_4196_;
v___y_4184_ = v_severity_4107_;
goto v___jp_4182_;
}
else
{
v___y_4183_ = v___y_4196_;
v___y_4184_ = v___x_4194_;
goto v___jp_4182_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1___boxed(lean_object* v_ref_4206_, lean_object* v_msgData_4207_, lean_object* v_severity_4208_, lean_object* v_isSilent_4209_, lean_object* v___y_4210_, lean_object* v___y_4211_, lean_object* v___y_4212_, lean_object* v___y_4213_, lean_object* v___y_4214_){
_start:
{
uint8_t v_severity_boxed_4215_; uint8_t v_isSilent_boxed_4216_; lean_object* v_res_4217_; 
v_severity_boxed_4215_ = lean_unbox(v_severity_4208_);
v_isSilent_boxed_4216_ = lean_unbox(v_isSilent_4209_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1(v_ref_4206_, v_msgData_4207_, v_severity_boxed_4215_, v_isSilent_boxed_4216_, v___y_4210_, v___y_4211_, v___y_4212_, v___y_4213_);
v_res_4217_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4217_, 0, _res.v0);
}
lean_dec(v___y_4213_);
lean_dec_ref(v___y_4212_);
lean_dec(v___y_4211_);
lean_dec_ref(v___y_4210_);
lean_dec(v_ref_4206_);
return v_res_4217_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0(lean_object* v_msgData_4218_, uint8_t v_severity_4219_, uint8_t v_isSilent_4220_, lean_object* v___y_4221_, lean_object* v___y_4222_, lean_object* v___y_4223_, lean_object* v___y_4224_){
_start:
{
lean_object* v_ref_4226_; 
v_ref_4226_ = lean_ctor_get(v___y_4223_, 2);
return l_Lean_logAt___at___00Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0_spec__1(v_ref_4226_, v_msgData_4218_, v_severity_4219_, v_isSilent_4220_, v___y_4221_, v___y_4222_, v___y_4223_, v___y_4224_);
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0___boxed(lean_object* v_msgData_4229_, lean_object* v_severity_4230_, lean_object* v_isSilent_4231_, lean_object* v___y_4232_, lean_object* v___y_4233_, lean_object* v___y_4234_, lean_object* v___y_4235_, lean_object* v___y_4236_){
_start:
{
uint8_t v_severity_boxed_4237_; uint8_t v_isSilent_boxed_4238_; lean_object* v_res_4239_; 
v_severity_boxed_4237_ = lean_unbox(v_severity_4230_);
v_isSilent_boxed_4238_ = lean_unbox(v_isSilent_4231_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0(v_msgData_4229_, v_severity_boxed_4237_, v_isSilent_boxed_4238_, v___y_4232_, v___y_4233_, v___y_4234_, v___y_4235_);
v_res_4239_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4239_, 0, _res.v0);
}
lean_dec(v___y_4235_);
lean_dec_ref(v___y_4234_);
lean_dec(v___y_4233_);
lean_dec_ref(v___y_4232_);
return v_res_4239_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0(lean_object* v_msgData_4240_, lean_object* v___y_4241_, lean_object* v___y_4242_, lean_object* v___y_4243_, lean_object* v___y_4244_){
_start:
{
uint8_t v___x_4246_; uint8_t v___x_4247_; 
v___x_4246_ = 0;
v___x_4247_ = 0;
return l_Lean_log___at___00Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0_spec__0(v_msgData_4240_, v___x_4246_, v___x_4247_, v___y_4241_, v___y_4242_, v___y_4243_, v___y_4244_);
}
}
LEAN_EXPORT lean_object* l_Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0___boxed(lean_object* v_msgData_4250_, lean_object* v___y_4251_, lean_object* v___y_4252_, lean_object* v___y_4253_, lean_object* v___y_4254_, lean_object* v___y_4255_){
_start:
{
lean_object* v_res_4256_; 
{
struct lean_results_1 _res = l_Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0(v_msgData_4250_, v___y_4251_, v___y_4252_, v___y_4253_, v___y_4254_);
v_res_4256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4256_, 0, _res.v0);
}
lean_dec(v___y_4254_);
lean_dec_ref(v___y_4253_);
lean_dec(v___y_4252_);
lean_dec_ref(v___y_4251_);
return v_res_4256_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_inferMatchType___lam__2___closed__1(void){
_start:
{
lean_object* v___x_4258_; lean_object* v___x_4259_; 
v___x_4258_ = ((lean_object*)(l_Lean_Meta_MatcherApp_inferMatchType___lam__2___closed__0));
v___x_4259_ = l_Lean_stringToMessageData(v___x_4258_);
return v___x_4259_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_inferMatchType___lam__2(uint8_t v___x_4260_, lean_object* v___altIdx_4261_, lean_object* v_expAltType_4262_, lean_object* v___altFVars_4263_, lean_object* v_alt_4264_, lean_object* v___y_4265_, lean_object* v___y_4266_, lean_object* v___y_4267_, lean_object* v___y_4268_){
_start:
{
lean_object* v___x_4270_; 
lean_inc_ref(v_alt_4264_);
v___x_4270_ = lean_infer_type(v_alt_4264_, v___y_4265_, v___y_4266_, v___y_4267_, v___y_4268_);
if (lean_ptr_tag(v___x_4270_) == 0)
{
lean_object* v_a_4271_; lean_object* v___x_4273_; uint8_t v_isShared_4274_; uint8_t v_isSharedCheck_4305_; 
v_a_4271_ = lean_ctor_get(v___x_4270_, 0);
v_isSharedCheck_4305_ = !lean_is_exclusive(v___x_4270_);
if (v_isSharedCheck_4305_ == 0)
{
v___x_4273_ = v___x_4270_;
v_isShared_4274_ = v_isSharedCheck_4305_;
goto v_resetjp_4272_;
}
else
{
lean_inc(v_a_4271_);
lean_dec(v___x_4270_);
v___x_4273_ = lean_box(0);
v_isShared_4274_ = v_isSharedCheck_4305_;
goto v_resetjp_4272_;
}
v_resetjp_4272_:
{
lean_object* v___y_4275_; uint8_t v___y_4276_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_expAltType_4262_, v_a_4271_, v___y_4265_, v___y_4266_, v___y_4267_, v___y_4268_);
v___y_4275_ = _res.v0;
v___y_4276_ = _res.v1;
}
if (v___y_4276_ == 0)
{
lean_object* v___x_4277_; lean_object* v___y_4278_; uint8_t v___y_4279_; 
v___x_4277_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_4275_, v___x_4277_, v___y_4265_, v___y_4266_, v___y_4267_, v___y_4268_);
v___y_4278_ = _res.v0;
v___y_4279_ = _res.v1;
}
if (v___y_4279_ == 0)
{
lean_object* v___x_4280_; lean_object* v___y_4281_; uint8_t v___y_4282_; 
v___x_4280_ = l_Lean_Expr_mvarId_x21(v___y_4278_);
{
struct lean_results_1 _res = l_Lean_Meta_Split_simpMatchTarget(v___x_4280_, v___y_4265_, v___y_4266_, v___y_4267_, v___y_4268_);
v___y_4281_ = _res.v0;
v___y_4282_ = _res.v1;
}
if (v___y_4282_ == 0)
{
lean_object* v___y_4283_; uint8_t v___y_4284_; 
lean_inc(v___y_4281_);
{
struct lean_results_1 _res = l_Lean_MVarId_refl(v___y_4281_, v___x_4260_, v___y_4265_, v___y_4266_, v___y_4267_, v___y_4268_);
v___y_4283_ = _res.v0;
v___y_4284_ = _res.v1;
}
if (v___y_4284_ == 0)
{
lean_dec(v___y_4283_);
lean_dec(v___y_4281_);
lean_del_object(v___x_4273_);
return l_Lean_Meta_mkEqMPR(v___y_4278_, v_alt_4264_, v___y_4265_, v___y_4266_, v___y_4267_, v___y_4268_);
}
else
{
uint8_t v___x_4287_; 
v___x_4287_ = l_Lean_Exception_isInterrupt(v___y_4283_);
if (v___x_4287_ == 0)
{
uint8_t v___x_4288_; 
lean_inc(v___y_4283_);
v___x_4288_ = l_Lean_Exception_isRuntime(v___y_4283_);
if (v___x_4288_ == 0)
{
lean_object* v___x_4289_; lean_object* v___x_4291_; 
lean_dec(v___y_4283_);
v___x_4289_ = lean_obj_once(&l_Lean_Meta_MatcherApp_inferMatchType___lam__2___closed__1, &l_Lean_Meta_MatcherApp_inferMatchType___lam__2___closed__1_once, _init_l_Lean_Meta_MatcherApp_inferMatchType___lam__2___closed__1);
lean_inc(v___y_4281_);
if (v_isShared_4274_ == 0)
{
lean_ctor_set_tag(v___x_4273_, 2);
lean_ctor_set(v___x_4273_, 0, v___y_4281_);
v___x_4291_ = v___x_4273_;
goto v_reusejp_4290_;
}
else
{
lean_object* v_reuseFailAlloc_4301_; 
v_reuseFailAlloc_4301_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4301_, 0, v___y_4281_);
v___x_4291_ = v_reuseFailAlloc_4301_;
goto v_reusejp_4290_;
}
v_reusejp_4290_:
{
lean_object* v___x_4292_; lean_object* v___y_4293_; uint8_t v___y_4294_; 
v___x_4292_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4292_, 0, v___x_4289_);
lean_ctor_set(v___x_4292_, 1, v___x_4291_);
{
struct lean_results_1 _res = l_Lean_logInfo___at___00Lean_Meta_MatcherApp_inferMatchType_spec__0(v___x_4292_, v___y_4265_, v___y_4266_, v___y_4267_, v___y_4268_);
v___y_4293_ = _res.v0;
v___y_4294_ = _res.v1;
}
if (v___y_4294_ == 0)
{
lean_object* v___y_4295_; uint8_t v___y_4296_; 
lean_dec(v___y_4293_);
{
struct lean_results_1 _res = l_Lean_MVarId_admit(v___y_4281_, v___x_4260_, v___y_4265_, v___y_4266_, v___y_4267_, v___y_4268_);
v___y_4295_ = _res.v0;
v___y_4296_ = _res.v1;
}
if (v___y_4296_ == 0)
{
lean_dec(v___y_4295_);
return l_Lean_Meta_mkEqMPR(v___y_4278_, v_alt_4264_, v___y_4265_, v___y_4266_, v___y_4267_, v___y_4268_);
}
else
{
uint8_t v_tag_4299_; 
lean_dec(v___y_4278_);
lean_dec_ref(v_alt_4264_);
v_tag_4299_ = 1;
struct lean_results_1 _res = {v___y_4295_, v_tag_4299_};
return _res;
}
}
else
{
uint8_t v_tag_4300_; 
lean_dec(v___y_4281_);
lean_dec(v___y_4278_);
lean_dec_ref(v_alt_4264_);
v_tag_4300_ = 1;
struct lean_results_1 _res = {v___y_4293_, v_tag_4300_};
return _res;
}
}
}
else
{
uint8_t v_tag_4302_; 
lean_dec(v___y_4281_);
lean_dec(v___y_4278_);
lean_del_object(v___x_4273_);
lean_dec_ref(v_alt_4264_);
v_tag_4302_ = 1;
struct lean_results_1 _res = {v___y_4283_, v_tag_4302_};
return _res;
}
}
else
{
uint8_t v_tag_4303_; 
lean_dec(v___y_4281_);
lean_dec(v___y_4278_);
lean_del_object(v___x_4273_);
lean_dec_ref(v_alt_4264_);
v_tag_4303_ = 1;
struct lean_results_1 _res = {v___y_4283_, v_tag_4303_};
return _res;
}
}
}
else
{
uint8_t v_tag_4304_; 
lean_dec(v___y_4278_);
lean_del_object(v___x_4273_);
lean_dec_ref(v_alt_4264_);
v_tag_4304_ = 1;
struct lean_results_1 _res = {v___y_4281_, v_tag_4304_};
return _res;
}
}
else
{
lean_del_object(v___x_4273_);
lean_dec_ref(v_alt_4264_);
struct lean_results_1 _res = {v___y_4278_, v___y_4279_};
return _res;
}
}
else
{
lean_del_object(v___x_4273_);
lean_dec_ref(v_alt_4264_);
struct lean_results_1 _res = {v___y_4275_, v___y_4276_};
return _res;
}
}
}
else
{
lean_dec_ref(v_alt_4264_);
lean_dec_ref(v_expAltType_4262_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4270_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4270_);
lean_dec_ref(v___x_4270_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__2___boxed(lean_object* v___x_4306_, lean_object* v___altIdx_4307_, lean_object* v_expAltType_4308_, lean_object* v___altFVars_4309_, lean_object* v_alt_4310_, lean_object* v___y_4311_, lean_object* v___y_4312_, lean_object* v___y_4313_, lean_object* v___y_4314_, lean_object* v___y_4315_){
_start:
{
uint8_t v___x_30766__boxed_4316_; lean_object* v_res_4317_; 
v___x_30766__boxed_4316_ = lean_unbox(v___x_4306_);
{
struct lean_results_1 _res = l_Lean_Meta_MatcherApp_inferMatchType___lam__2(v___x_30766__boxed_4316_, v___altIdx_4307_, v_expAltType_4308_, v___altFVars_4309_, v_alt_4310_, v___y_4311_, v___y_4312_, v___y_4313_, v___y_4314_);
v_res_4317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4317_, 0, _res.v0);
}
lean_dec(v___y_4314_);
lean_dec_ref(v___y_4313_);
lean_dec(v___y_4312_);
lean_dec_ref(v___y_4311_);
lean_dec_ref(v___altFVars_4309_);
lean_dec(v___altIdx_4307_);
return v_res_4317_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___lam__0(lean_object* v___x_4318_, lean_object* v_e_4319_){
_start:
{
uint8_t v___x_4320_; 
v___x_4320_ = l_Lean_Expr_hasFVar(v_e_4319_);
if (v___x_4320_ == 0)
{
uint8_t v___x_4321_; 
v___x_4321_ = 2;
return v___x_4321_;
}
else
{
if (lean_ptr_tag(v_e_4319_) == 1)
{
lean_object* v_fvarId_4322_; lean_object* v___x_4323_; uint8_t v___x_4324_; 
v_fvarId_4322_ = lean_ctor_get(v_e_4319_, 0);
v___x_4323_ = l_Lean_Expr_fvarId_x21(v___x_4318_);
v___x_4324_ = l_Lean_instBEqFVarId_beq(v_fvarId_4322_, v___x_4323_);
lean_dec(v___x_4323_);
if (v___x_4324_ == 0)
{
uint8_t v___x_4325_; 
v___x_4325_ = 1;
return v___x_4325_;
}
else
{
uint8_t v___x_4326_; 
v___x_4326_ = 0;
return v___x_4326_;
}
}
else
{
uint8_t v___x_4327_; 
v___x_4327_ = 1;
return v___x_4327_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___lam__0___boxed(lean_object* v___x_4328_, lean_object* v_e_4329_){
_start:
{
uint8_t v_res_4330_; lean_object* v_r_4331_; 
v_res_4330_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___lam__0(v___x_4328_, v_e_4329_);
lean_dec_ref(v_e_4329_);
lean_dec_ref(v___x_4328_);
v_r_4331_ = lean_box(v_res_4330_);
return v_r_4331_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1(lean_object* v___x_4332_, lean_object* v_e_4333_){
_start:
{
uint8_t v___x_4334_; lean_object* v_d_4336_; lean_object* v_b_4337_; 
v___x_4334_ = l_Lean_Expr_hasFVar(v_e_4333_);
if (v___x_4334_ == 0)
{
return v___x_4334_;
}
else
{
switch(lean_ptr_tag(v_e_4333_))
{
case 7:
{
lean_object* v_binderType_4340_; lean_object* v_body_4341_; 
v_binderType_4340_ = lean_ctor_get(v_e_4333_, 1);
v_body_4341_ = lean_ctor_get(v_e_4333_, 2);
v_d_4336_ = v_binderType_4340_;
v_b_4337_ = v_body_4341_;
goto v___jp_4335_;
}
case 6:
{
lean_object* v_binderType_4342_; lean_object* v_body_4343_; 
v_binderType_4342_ = lean_ctor_get(v_e_4333_, 1);
v_body_4343_ = lean_ctor_get(v_e_4333_, 2);
v_d_4336_ = v_binderType_4342_;
v_b_4337_ = v_body_4343_;
goto v___jp_4335_;
}
case 10:
{
lean_object* v_expr_4344_; 
v_expr_4344_ = lean_ctor_get(v_e_4333_, 1);
v_e_4333_ = v_expr_4344_;
goto _start;
}
case 11:
{
lean_object* v_struct_4346_; 
v_struct_4346_ = lean_ctor_get(v_e_4333_, 2);
v_e_4333_ = v_struct_4346_;
goto _start;
}
case 8:
{
lean_object* v_type_4348_; lean_object* v_value_4349_; lean_object* v_body_4350_; uint8_t v___x_4351_; 
v_type_4348_ = lean_ctor_get(v_e_4333_, 1);
v_value_4349_ = lean_ctor_get(v_e_4333_, 2);
v_body_4350_ = lean_ctor_get(v_e_4333_, 3);
v___x_4351_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1(v___x_4332_, v_type_4348_);
if (v___x_4351_ == 0)
{
uint8_t v___x_4352_; 
v___x_4352_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1(v___x_4332_, v_value_4349_);
if (v___x_4352_ == 0)
{
v_e_4333_ = v_body_4350_;
goto _start;
}
else
{
return v___x_4334_;
}
}
else
{
return v___x_4334_;
}
}
case 5:
{
lean_object* v_fn_4354_; lean_object* v_arg_4355_; uint8_t v___x_4356_; 
v_fn_4354_ = lean_ctor_get(v_e_4333_, 0);
v_arg_4355_ = lean_ctor_get(v_e_4333_, 1);
v___x_4356_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1(v___x_4332_, v_fn_4354_);
if (v___x_4356_ == 0)
{
v_e_4333_ = v_arg_4355_;
goto _start;
}
else
{
return v___x_4334_;
}
}
default: 
{
if (lean_ptr_tag(v_e_4333_) == 1)
{
lean_object* v_fvarId_4358_; lean_object* v___x_4359_; uint8_t v___x_4360_; 
v_fvarId_4358_ = lean_ctor_get(v_e_4333_, 0);
v___x_4359_ = l_Lean_Expr_fvarId_x21(v___x_4332_);
v___x_4360_ = l_Lean_instBEqFVarId_beq(v_fvarId_4358_, v___x_4359_);
lean_dec(v___x_4359_);
return v___x_4360_;
}
else
{
uint8_t v___x_4361_; 
v___x_4361_ = 0;
return v___x_4361_;
}
}
}
}
v___jp_4335_:
{
uint8_t v___x_4338_; 
v___x_4338_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1(v___x_4332_, v_d_4336_);
if (v___x_4338_ == 0)
{
v_e_4333_ = v_b_4337_;
goto _start;
}
else
{
return v___x_4334_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1___boxed(lean_object* v___x_4362_, lean_object* v_e_4363_){
_start:
{
uint8_t v_res_4364_; lean_object* v_r_4365_; 
v_res_4364_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1(v___x_4362_, v_e_4363_);
lean_dec_ref(v_e_4363_);
lean_dec_ref(v___x_4362_);
v_r_4365_ = lean_box(v_res_4364_);
return v_r_4365_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_4367_; lean_object* v___x_4368_; 
v___x_4367_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__0));
v___x_4368_ = l_Lean_stringToMessageData(v___x_4367_);
return v___x_4368_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__3(void){
_start:
{
lean_object* v___x_4370_; lean_object* v___x_4371_; 
v___x_4370_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__2));
v___x_4371_ = l_Lean_stringToMessageData(v___x_4370_);
return v___x_4371_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__5(void){
_start:
{
lean_object* v___x_4373_; lean_object* v___x_4374_; 
v___x_4373_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__4));
v___x_4374_ = l_Lean_stringToMessageData(v___x_4373_);
return v___x_4374_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg(lean_object* v_a_4375_, lean_object* v_a_4376_, lean_object* v_a_4377_, lean_object* v_b_4378_, lean_object* v___y_4379_, lean_object* v___y_4380_, lean_object* v___y_4381_, lean_object* v___y_4382_){
_start:
{
lean_object* v_array_4384_; lean_object* v_start_4385_; lean_object* v_stop_4386_; lean_object* v___x_4388_; uint8_t v_isShared_4389_; uint8_t v_isSharedCheck_4428_; 
v_array_4384_ = lean_ctor_get(v_a_4377_, 0);
v_start_4385_ = lean_ctor_get(v_a_4377_, 1);
v_stop_4386_ = lean_ctor_get(v_a_4377_, 2);
v_isSharedCheck_4428_ = !lean_is_exclusive(v_a_4377_);
if (v_isSharedCheck_4428_ == 0)
{
v___x_4388_ = v_a_4377_;
v_isShared_4389_ = v_isSharedCheck_4428_;
goto v_resetjp_4387_;
}
else
{
lean_inc(v_stop_4386_);
lean_inc(v_start_4385_);
lean_inc(v_array_4384_);
lean_dec(v_a_4377_);
v___x_4388_ = lean_box(0);
v_isShared_4389_ = v_isSharedCheck_4428_;
goto v_resetjp_4387_;
}
v_resetjp_4387_:
{
uint8_t v___x_4390_; 
v___x_4390_ = lean_nat_dec_lt(v_start_4385_, v_stop_4386_);
if (v___x_4390_ == 0)
{
uint8_t v_tag_4391_; 
lean_del_object(v___x_4388_);
lean_dec(v_stop_4386_);
lean_dec(v_start_4385_);
lean_dec_ref(v_array_4384_);
lean_dec_ref(v_a_4376_);
lean_dec_ref(v_a_4375_);
v_tag_4391_ = 0;
struct lean_results_1 _res = {v_b_4378_, v_tag_4391_};
return _res;
}
else
{
lean_object* v___x_4392_; lean_object* v___x_4393_; lean_object* v___x_4394_; lean_object* v___x_4396_; 
v___x_4392_ = lean_box(0);
v___x_4393_ = lean_unsigned_to_nat(1u);
v___x_4394_ = lean_nat_add(v_start_4385_, v___x_4393_);
lean_inc_ref(v_array_4384_);
if (v_isShared_4389_ == 0)
{
lean_ctor_set(v___x_4388_, 1, v___x_4394_);
v___x_4396_ = v___x_4388_;
goto v_reusejp_4395_;
}
else
{
lean_object* v_reuseFailAlloc_4427_; 
v_reuseFailAlloc_4427_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4427_, 0, v_array_4384_);
lean_ctor_set(v_reuseFailAlloc_4427_, 1, v___x_4394_);
lean_ctor_set(v_reuseFailAlloc_4427_, 2, v_stop_4386_);
v___x_4396_ = v_reuseFailAlloc_4427_;
goto v_reusejp_4395_;
}
v_reusejp_4395_:
{
uint8_t v___x_4397_; 
v___x_4397_ = l_Lean_Expr_hasFVar(v_a_4375_);
if (v___x_4397_ == 0)
{
lean_dec(v_start_4385_);
lean_dec_ref(v_array_4384_);
v_a_4377_ = v___x_4396_;
v_b_4378_ = v___x_4392_;
goto _start;
}
else
{
lean_object* v___x_4400_; uint32_t v___x_4417_; uint32_t v___x_4418_; uint8_t v___x_4419_; 
v___x_4400_ = lean_array_fget(v_array_4384_, v_start_4385_);
lean_dec(v_start_4385_);
lean_dec_ref(v_array_4384_);
v___x_4417_ = l_Lean_Expr_approxDepth(v_a_4375_);
v___x_4418_ = 6;
v___x_4419_ = lean_uint32_dec_lt(v___x_4417_, v___x_4418_);
if (v___x_4419_ == 0)
{
lean_object* v___f_4420_; lean_object* v___x_4421_; 
lean_inc(v___x_4400_);
v___f_4420_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4420_, 0, v___x_4400_);
v___x_4421_ = lean_find_ext_expr(v___f_4420_, v_a_4375_);
lean_dec_ref(v___f_4420_);
if (!lean_is_scalar(v___x_4421_))
{
lean_dec_ref_known(v___x_4421_, 1);
goto v___jp_4401_;
}
else
{
lean_dec(v___x_4400_);
v_a_4377_ = v___x_4396_;
v_b_4378_ = v___x_4392_;
goto _start;
}
}
else
{
uint8_t v___x_4424_; 
v___x_4424_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1(v___x_4400_, v_a_4375_);
if (v___x_4424_ == 0)
{
lean_dec(v___x_4400_);
v_a_4377_ = v___x_4396_;
v_b_4378_ = v___x_4392_;
goto _start;
}
else
{
goto v___jp_4401_;
}
}
v___jp_4401_:
{
lean_object* v___x_4402_; lean_object* v___x_4403_; lean_object* v___x_4404_; lean_object* v___x_4405_; lean_object* v___x_4406_; lean_object* v___x_4407_; lean_object* v___x_4408_; lean_object* v___x_4409_; lean_object* v___x_4410_; lean_object* v___x_4411_; lean_object* v___x_4412_; lean_object* v___y_4413_; uint8_t v___y_4414_; 
v___x_4402_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__1);
lean_inc_ref(v_a_4375_);
v___x_4403_ = l_Lean_MessageData_ofExpr(v_a_4375_);
v___x_4404_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4404_, 0, v___x_4402_);
lean_ctor_set(v___x_4404_, 1, v___x_4403_);
v___x_4405_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__3, &l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__3_once, _init_l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__3);
v___x_4406_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4406_, 0, v___x_4404_);
lean_ctor_set(v___x_4406_, 1, v___x_4405_);
lean_inc_ref(v_a_4376_);
v___x_4407_ = l_Lean_MessageData_ofExpr(v_a_4376_);
v___x_4408_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4408_, 0, v___x_4406_);
lean_ctor_set(v___x_4408_, 1, v___x_4407_);
v___x_4409_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__5, &l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__5_once, _init_l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__5);
v___x_4410_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4410_, 0, v___x_4408_);
lean_ctor_set(v___x_4410_, 1, v___x_4409_);
v___x_4411_ = l_Lean_MessageData_ofExpr(v___x_4400_);
v___x_4412_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4412_, 0, v___x_4410_);
lean_ctor_set(v___x_4412_, 1, v___x_4411_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_4412_, v___y_4379_, v___y_4380_, v___y_4381_, v___y_4382_);
v___y_4413_ = _res.v0;
v___y_4414_ = _res.v1;
}
if (v___y_4414_ == 0)
{
lean_dec(v___y_4413_);
v_a_4377_ = v___x_4396_;
v_b_4378_ = v___x_4392_;
goto _start;
}
else
{
lean_dec_ref(v___x_4396_);
lean_dec_ref(v_a_4376_);
lean_dec_ref(v_a_4375_);
struct lean_results_1 _res = {v___y_4413_, v___y_4414_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___boxed(lean_object* v_a_4429_, lean_object* v_a_4430_, lean_object* v_a_4431_, lean_object* v_b_4432_, lean_object* v___y_4433_, lean_object* v___y_4434_, lean_object* v___y_4435_, lean_object* v___y_4436_, lean_object* v___y_4437_){
_start:
{
lean_object* v_res_4438_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg(v_a_4429_, v_a_4430_, v_a_4431_, v_b_4432_, v___y_4433_, v___y_4434_, v___y_4435_, v___y_4436_);
v_res_4438_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4438_, 0, _res.v0);
}
lean_dec(v___y_4436_);
lean_dec_ref(v___y_4435_);
lean_dec(v___y_4434_);
lean_dec_ref(v___y_4433_);
return v_res_4438_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg(lean_object* v_a_4439_, lean_object* v_a_4440_, lean_object* v_a_4441_, lean_object* v_b_4442_, lean_object* v___y_4443_, lean_object* v___y_4444_, lean_object* v___y_4445_, lean_object* v___y_4446_){
_start:
{
lean_object* v_array_4448_; lean_object* v_start_4449_; lean_object* v_stop_4450_; lean_object* v___x_4452_; uint8_t v_isShared_4453_; uint8_t v_isSharedCheck_4492_; 
v_array_4448_ = lean_ctor_get(v_a_4441_, 0);
v_start_4449_ = lean_ctor_get(v_a_4441_, 1);
v_stop_4450_ = lean_ctor_get(v_a_4441_, 2);
v_isSharedCheck_4492_ = !lean_is_exclusive(v_a_4441_);
if (v_isSharedCheck_4492_ == 0)
{
v___x_4452_ = v_a_4441_;
v_isShared_4453_ = v_isSharedCheck_4492_;
goto v_resetjp_4451_;
}
else
{
lean_inc(v_stop_4450_);
lean_inc(v_start_4449_);
lean_inc(v_array_4448_);
lean_dec(v_a_4441_);
v___x_4452_ = lean_box(0);
v_isShared_4453_ = v_isSharedCheck_4492_;
goto v_resetjp_4451_;
}
v_resetjp_4451_:
{
uint8_t v___x_4454_; 
v___x_4454_ = lean_nat_dec_lt(v_start_4449_, v_stop_4450_);
if (v___x_4454_ == 0)
{
uint8_t v_tag_4455_; 
lean_del_object(v___x_4452_);
lean_dec(v_stop_4450_);
lean_dec(v_start_4449_);
lean_dec_ref(v_array_4448_);
lean_dec_ref(v_a_4440_);
lean_dec_ref(v_a_4439_);
v_tag_4455_ = 0;
struct lean_results_1 _res = {v_b_4442_, v_tag_4455_};
return _res;
}
else
{
lean_object* v___x_4456_; lean_object* v___x_4457_; lean_object* v___x_4458_; lean_object* v___x_4460_; 
v___x_4456_ = lean_box(0);
v___x_4457_ = lean_unsigned_to_nat(1u);
v___x_4458_ = lean_nat_add(v_start_4449_, v___x_4457_);
lean_inc_ref(v_array_4448_);
if (v_isShared_4453_ == 0)
{
lean_ctor_set(v___x_4452_, 1, v___x_4458_);
v___x_4460_ = v___x_4452_;
goto v_reusejp_4459_;
}
else
{
lean_object* v_reuseFailAlloc_4491_; 
v_reuseFailAlloc_4491_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4491_, 0, v_array_4448_);
lean_ctor_set(v_reuseFailAlloc_4491_, 1, v___x_4458_);
lean_ctor_set(v_reuseFailAlloc_4491_, 2, v_stop_4450_);
v___x_4460_ = v_reuseFailAlloc_4491_;
goto v_reusejp_4459_;
}
v_reusejp_4459_:
{
uint8_t v___x_4461_; 
v___x_4461_ = l_Lean_Expr_hasFVar(v_a_4439_);
if (v___x_4461_ == 0)
{
lean_dec(v_start_4449_);
lean_dec_ref(v_array_4448_);
return l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg(v_a_4439_, v_a_4440_, v___x_4460_, v___x_4456_, v___y_4443_, v___y_4444_, v___y_4445_, v___y_4446_);
}
else
{
lean_object* v___x_4464_; uint32_t v___x_4481_; uint32_t v___x_4482_; uint8_t v___x_4483_; 
v___x_4464_ = lean_array_fget(v_array_4448_, v_start_4449_);
lean_dec(v_start_4449_);
lean_dec_ref(v_array_4448_);
v___x_4481_ = l_Lean_Expr_approxDepth(v_a_4439_);
v___x_4482_ = 6;
v___x_4483_ = lean_uint32_dec_lt(v___x_4481_, v___x_4482_);
if (v___x_4483_ == 0)
{
lean_object* v___f_4484_; lean_object* v___x_4485_; 
lean_inc(v___x_4464_);
v___f_4484_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4484_, 0, v___x_4464_);
v___x_4485_ = lean_find_ext_expr(v___f_4484_, v_a_4439_);
lean_dec_ref(v___f_4484_);
if (!lean_is_scalar(v___x_4485_))
{
lean_dec_ref_known(v___x_4485_, 1);
goto v___jp_4465_;
}
else
{
lean_dec(v___x_4464_);
return l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg(v_a_4439_, v_a_4440_, v___x_4460_, v___x_4456_, v___y_4443_, v___y_4444_, v___y_4445_, v___y_4446_);
}
}
else
{
uint8_t v___x_4488_; 
v___x_4488_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Meta_MatcherApp_inferMatchType_spec__1(v___x_4464_, v_a_4439_);
if (v___x_4488_ == 0)
{
lean_dec(v___x_4464_);
return l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg(v_a_4439_, v_a_4440_, v___x_4460_, v___x_4456_, v___y_4443_, v___y_4444_, v___y_4445_, v___y_4446_);
}
else
{
goto v___jp_4465_;
}
}
v___jp_4465_:
{
lean_object* v___x_4466_; lean_object* v___x_4467_; lean_object* v___x_4468_; lean_object* v___x_4469_; lean_object* v___x_4470_; lean_object* v___x_4471_; lean_object* v___x_4472_; lean_object* v___x_4473_; lean_object* v___x_4474_; lean_object* v___x_4475_; lean_object* v___x_4476_; lean_object* v___y_4477_; uint8_t v___y_4478_; 
v___x_4466_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__1);
lean_inc_ref(v_a_4439_);
v___x_4467_ = l_Lean_MessageData_ofExpr(v_a_4439_);
v___x_4468_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4468_, 0, v___x_4466_);
lean_ctor_set(v___x_4468_, 1, v___x_4467_);
v___x_4469_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__3, &l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__3_once, _init_l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__3);
v___x_4470_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4470_, 0, v___x_4468_);
lean_ctor_set(v___x_4470_, 1, v___x_4469_);
lean_inc_ref(v_a_4440_);
v___x_4471_ = l_Lean_MessageData_ofExpr(v_a_4440_);
v___x_4472_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4472_, 0, v___x_4470_);
lean_ctor_set(v___x_4472_, 1, v___x_4471_);
v___x_4473_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__5, &l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__5_once, _init_l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg___closed__5);
v___x_4474_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4474_, 0, v___x_4472_);
lean_ctor_set(v___x_4474_, 1, v___x_4473_);
v___x_4475_ = l_Lean_MessageData_ofExpr(v___x_4464_);
v___x_4476_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4476_, 0, v___x_4474_);
lean_ctor_set(v___x_4476_, 1, v___x_4475_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_4476_, v___y_4443_, v___y_4444_, v___y_4445_, v___y_4446_);
v___y_4477_ = _res.v0;
v___y_4478_ = _res.v1;
}
if (v___y_4478_ == 0)
{
lean_dec(v___y_4477_);
return l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg(v_a_4439_, v_a_4440_, v___x_4460_, v___x_4456_, v___y_4443_, v___y_4444_, v___y_4445_, v___y_4446_);
}
else
{
lean_dec_ref(v___x_4460_);
lean_dec_ref(v_a_4440_);
lean_dec_ref(v_a_4439_);
struct lean_results_1 _res = {v___y_4477_, v___y_4478_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg___boxed(lean_object* v_a_4493_, lean_object* v_a_4494_, lean_object* v_a_4495_, lean_object* v_b_4496_, lean_object* v___y_4497_, lean_object* v___y_4498_, lean_object* v___y_4499_, lean_object* v___y_4500_, lean_object* v___y_4501_){
_start:
{
lean_object* v_res_4502_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg(v_a_4493_, v_a_4494_, v_a_4495_, v_b_4496_, v___y_4497_, v___y_4498_, v___y_4499_, v___y_4500_);
v_res_4502_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4502_, 0, _res.v0);
}
lean_dec(v___y_4500_);
lean_dec_ref(v___y_4499_);
lean_dec(v___y_4498_);
lean_dec_ref(v___y_4497_);
return v_res_4502_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg___lam__0(lean_object* v_nExtra_4503_, lean_object* v_v_4504_, uint8_t v___x_4505_, uint8_t v___x_4506_, uint8_t v___x_4507_, lean_object* v_xs_4508_, lean_object* v_termAltBody_4509_, lean_object* v___y_4510_, lean_object* v___y_4511_, lean_object* v___y_4512_, lean_object* v___y_4513_){
_start:
{
lean_object* v___x_4515_; lean_object* v___x_4516_; lean_object* v___x_4517_; lean_object* v___x_4518_; lean_object* v___x_4519_; lean_object* v___x_4520_; 
v___x_4515_ = lean_array_get_size(v_xs_4508_);
v___x_4516_ = lean_nat_sub(v___x_4515_, v_nExtra_4503_);
v___x_4517_ = lean_unsigned_to_nat(0u);
lean_inc(v___x_4516_);
lean_inc_ref(v_xs_4508_);
v___x_4518_ = l_Array_toSubarray___redArg(v_xs_4508_, v___x_4517_, v___x_4516_);
v___x_4519_ = l_Array_toSubarray___redArg(v_xs_4508_, v___x_4516_, v___x_4515_);
v___x_4520_ = lean_infer_type(v_termAltBody_4509_, v___y_4510_, v___y_4511_, v___y_4512_, v___y_4513_);
if (lean_ptr_tag(v___x_4520_) == 0)
{
lean_object* v_a_4521_; lean_object* v___x_4522_; lean_object* v___y_4523_; uint8_t v___y_4524_; 
v_a_4521_ = lean_ctor_get(v___x_4520_, 0);
lean_inc_n(v_a_4521_, 2);
lean_dec_ref_known(v___x_4520_, 1);
v___x_4522_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg(v_a_4521_, v_v_4504_, v___x_4519_, v___x_4522_, v___y_4510_, v___y_4511_, v___y_4512_, v___y_4513_);
v___y_4523_ = _res.v0;
v___y_4524_ = _res.v1;
}
if (v___y_4524_ == 0)
{
lean_object* v___x_4525_; lean_object* v___y_4526_; uint8_t v___y_4527_; 
lean_dec(v___y_4523_);
v___x_4525_ = l_Subarray_copy___redArg(v___x_4518_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_4525_, v_a_4521_, v___x_4505_, v___x_4506_, v___x_4505_, v___x_4506_, v___x_4507_, v___y_4510_, v___y_4511_, v___y_4512_, v___y_4513_);
v___y_4526_ = _res.v0;
v___y_4527_ = _res.v1;
}
lean_dec_ref(v___x_4525_);
struct lean_results_1 _res = {v___y_4526_, v___y_4527_};
return _res;
}
else
{
uint8_t v_tag_4528_; 
lean_dec(v_a_4521_);
lean_dec_ref(v___x_4518_);
v_tag_4528_ = 1;
struct lean_results_1 _res = {v___y_4523_, v_tag_4528_};
return _res;
}
}
else
{
lean_dec_ref(v___x_4519_);
lean_dec_ref(v___x_4518_);
lean_dec(v_v_4504_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4520_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4520_);
lean_dec_ref(v___x_4520_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg___lam__0___boxed(lean_object* v_nExtra_4529_, lean_object* v_v_4530_, lean_object* v___x_4531_, lean_object* v___x_4532_, lean_object* v___x_4533_, lean_object* v_xs_4534_, lean_object* v_termAltBody_4535_, lean_object* v___y_4536_, lean_object* v___y_4537_, lean_object* v___y_4538_, lean_object* v___y_4539_, lean_object* v___y_4540_){
_start:
{
uint8_t v___x_31215__boxed_4541_; uint8_t v___x_31216__boxed_4542_; uint8_t v___x_31217__boxed_4543_; lean_object* v_res_4544_; 
v___x_31215__boxed_4541_ = lean_unbox(v___x_4531_);
v___x_31216__boxed_4542_ = lean_unbox(v___x_4532_);
v___x_31217__boxed_4543_ = lean_unbox(v___x_4533_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg___lam__0(v_nExtra_4529_, v_v_4530_, v___x_31215__boxed_4541_, v___x_31216__boxed_4542_, v___x_31217__boxed_4543_, v_xs_4534_, v_termAltBody_4535_, v___y_4536_, v___y_4537_, v___y_4538_, v___y_4539_);
v_res_4544_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4544_, 0, _res.v0);
}
lean_dec(v___y_4539_);
lean_dec_ref(v___y_4538_);
lean_dec(v___y_4537_);
lean_dec_ref(v___y_4536_);
lean_dec(v_nExtra_4529_);
return v_res_4544_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg(lean_object* v_nExtra_4545_, lean_object* v_matcherApp_4546_, size_t v_sz_4547_, size_t v_i_4548_, lean_object* v_bs_4549_, lean_object* v___y_4550_, lean_object* v___y_4551_, lean_object* v___y_4552_, lean_object* v___y_4553_){
_start:
{
uint8_t v___x_4555_; 
v___x_4555_ = lean_usize_dec_lt(v_i_4548_, v_sz_4547_);
if (v___x_4555_ == 0)
{
uint8_t v_tag_4556_; 
lean_dec_ref(v_matcherApp_4546_);
lean_dec(v_nExtra_4545_);
v_tag_4556_ = 0;
struct lean_results_1 _res = {v_bs_4549_, v_tag_4556_};
return _res;
}
else
{
uint8_t v___x_4557_; uint8_t v___x_4558_; lean_object* v___x_4559_; lean_object* v_v_4560_; lean_object* v___x_4561_; lean_object* v___x_4562_; lean_object* v___x_4563_; lean_object* v___f_4564_; lean_object* v_bs_x27_4565_; lean_object* v___x_4566_; lean_object* v___x_4567_; lean_object* v___x_4568_; lean_object* v___x_4569_; lean_object* v___y_4570_; uint8_t v___y_4571_; 
v___x_4557_ = 0;
v___x_4558_ = 1;
v___x_4559_ = lean_unsigned_to_nat(0u);
v_v_4560_ = lean_array_uget(v_bs_4549_, v_i_4548_);
v___x_4561_ = lean_box(v___x_4557_);
v___x_4562_ = lean_box(v___x_4555_);
v___x_4563_ = lean_box(v___x_4558_);
lean_inc(v_v_4560_);
lean_inc(v_nExtra_4545_);
v___f_4564_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg___lam__0___boxed), 12, 5);
lean_closure_set(v___f_4564_, 0, v_nExtra_4545_);
lean_closure_set(v___f_4564_, 1, v_v_4560_);
lean_closure_set(v___f_4564_, 2, v___x_4561_);
lean_closure_set(v___f_4564_, 3, v___x_4562_);
lean_closure_set(v___f_4564_, 4, v___x_4563_);
v_bs_x27_4565_ = lean_array_uset(v_bs_4549_, v_i_4548_, v___x_4559_);
v___x_4566_ = lean_usize_to_nat(v_i_4548_);
lean_inc_ref(v_matcherApp_4546_);
v___x_4567_ = l_Lean_Meta_MatcherApp_altNumParams(v_matcherApp_4546_);
v___x_4568_ = lean_array_get(v___x_4559_, v___x_4567_, v___x_4566_);
lean_dec(v___x_4566_);
lean_dec_ref(v___x_4567_);
v___x_4569_ = lean_nat_add(v___x_4568_, v_nExtra_4545_);
lean_dec(v___x_4568_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__1___redArg(v_v_4560_, v___x_4569_, v___f_4564_, v___x_4557_, v___y_4550_, v___y_4551_, v___y_4552_, v___y_4553_);
v___y_4570_ = _res.v0;
v___y_4571_ = _res.v1;
}
if (v___y_4571_ == 0)
{
size_t v___x_4572_; size_t v___x_4573_; lean_object* v___x_4574_; 
v___x_4572_ = ((size_t)1ULL);
v___x_4573_ = lean_usize_add(v_i_4548_, v___x_4572_);
v___x_4574_ = lean_array_uset(v_bs_x27_4565_, v_i_4548_, v___y_4570_);
v_i_4548_ = v___x_4573_;
v_bs_4549_ = v___x_4574_;
goto _start;
}
else
{
uint8_t v_tag_4577_; 
lean_dec_ref(v_bs_x27_4565_);
lean_dec_ref(v_matcherApp_4546_);
lean_dec(v_nExtra_4545_);
v_tag_4577_ = 1;
struct lean_results_1 _res = {v___y_4570_, v_tag_4577_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg___boxed(lean_object* v_nExtra_4578_, lean_object* v_matcherApp_4579_, lean_object* v_sz_4580_, lean_object* v_i_4581_, lean_object* v_bs_4582_, lean_object* v___y_4583_, lean_object* v___y_4584_, lean_object* v___y_4585_, lean_object* v___y_4586_, lean_object* v___y_4587_){
_start:
{
size_t v_sz_boxed_4588_; size_t v_i_boxed_4589_; lean_object* v_res_4590_; 
v_sz_boxed_4588_ = lean_unbox_usize(v_sz_4580_);
lean_dec(v_sz_4580_);
v_i_boxed_4589_ = lean_unbox_usize(v_i_4581_);
lean_dec(v_i_4581_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg(v_nExtra_4578_, v_matcherApp_4579_, v_sz_boxed_4588_, v_i_boxed_4589_, v_bs_4582_, v___y_4583_, v___y_4584_, v___y_4585_, v___y_4586_);
v_res_4590_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4590_, 0, _res.v0);
}
lean_dec(v___y_4586_);
lean_dec_ref(v___y_4585_);
lean_dec(v___y_4584_);
lean_dec_ref(v___y_4583_);
return v_res_4590_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__0(void){
_start:
{
lean_object* v___x_4591_; lean_object* v___x_4592_; 
v___x_4591_ = lean_box(0);
v___x_4592_ = l_Lean_Expr_sort___override(v___x_4591_);
return v___x_4592_;
}
}
static lean_object* _init_l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__1(void){
_start:
{
lean_object* v___x_4593_; lean_object* v___x_4594_; 
v___x_4593_ = lean_box(0);
v___x_4594_ = l_Lean_Level_succ___override(v___x_4593_);
return v___x_4594_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_inferMatchType___lam__3(lean_object* v_nExtra_4595_, uint8_t v___x_4596_, uint8_t v___x_4597_, lean_object* v_alts_4598_, lean_object* v_matcherApp_4599_, lean_object* v_toMatcherInfo_4600_, lean_object* v_matcherName_4601_, lean_object* v_params_4602_, lean_object* v_matcherLevels_4603_, lean_object* v_motiveArgs_4604_, lean_object* v_body_4605_, lean_object* v___y_4606_, lean_object* v___y_4607_, lean_object* v___y_4608_, lean_object* v___y_4609_){
_start:
{
lean_object* v___y_4611_; uint8_t v___y_4612_; 
lean_inc(v_nExtra_4595_);
{
struct lean_results_1 _res = l_Lean_Meta_arrowDomainsN(v_nExtra_4595_, v_body_4605_, v___y_4606_, v___y_4607_, v___y_4608_, v___y_4609_);
v___y_4611_ = _res.v0;
v___y_4612_ = _res.v1;
}
if (v___y_4612_ == 0)
{
lean_object* v___x_4613_; uint8_t v___x_4614_; lean_object* v___y_4615_; uint8_t v___y_4616_; 
v___x_4613_ = lean_obj_once(&l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__0, &l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__0_once, _init_l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__0);
v___x_4614_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_motiveArgs_4604_, v___x_4613_, v___x_4596_, v___x_4597_, v___x_4596_, v___x_4597_, v___x_4614_, v___y_4606_, v___y_4607_, v___y_4608_, v___y_4609_);
v___y_4615_ = _res.v0;
v___y_4616_ = _res.v1;
}
if (v___y_4616_ == 0)
{
size_t v_sz_4617_; size_t v___x_4618_; lean_object* v___y_4619_; uint8_t v___y_4620_; 
v_sz_4617_ = lean_array_size(v_alts_4598_);
v___x_4618_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg(v_nExtra_4595_, v_matcherApp_4599_, v_sz_4617_, v___x_4618_, v_alts_4598_, v___y_4606_, v___y_4607_, v___y_4608_, v___y_4609_);
v___y_4619_ = _res.v0;
v___y_4620_ = _res.v1;
}
if (v___y_4620_ == 0)
{
lean_object* v_matcherLevels_4622_; lean_object* v___y_4623_; lean_object* v___y_4624_; lean_object* v_uElimPos_x3f_4630_; 
v_uElimPos_x3f_4630_ = lean_ctor_get(v_toMatcherInfo_4600_, 3);
if (!lean_is_scalar(v_uElimPos_x3f_4630_))
{
lean_object* v_val_4631_; lean_object* v___x_4632_; lean_object* v___x_4633_; 
v_val_4631_ = lean_ctor_get(v_uElimPos_x3f_4630_, 0);
v___x_4632_ = lean_obj_once(&l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__1, &l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__1_once, _init_l_Lean_Meta_MatcherApp_inferMatchType___lam__3___closed__1);
v___x_4633_ = lean_array_set(v_matcherLevels_4603_, v_val_4631_, v___x_4632_);
v_matcherLevels_4622_ = v___x_4633_;
v___y_4623_ = v___y_4608_;
v___y_4624_ = v___y_4609_;
goto v___jp_4621_;
}
else
{
v_matcherLevels_4622_ = v_matcherLevels_4603_;
v___y_4623_ = v___y_4608_;
v___y_4624_ = v___y_4609_;
goto v___jp_4621_;
}
v___jp_4621_:
{
lean_object* v___x_4625_; lean_object* v___x_4626_; lean_object* v___x_4627_; lean_object* v___y_4628_; uint8_t v___y_4629_; 
v___x_4625_ = ((lean_object*)(l_Lean_Meta_MatcherApp_refineThrough___lam__0___closed__0));
v___x_4626_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_4626_, 0, v_toMatcherInfo_4600_);
lean_ctor_set(v___x_4626_, 1, v_matcherName_4601_);
lean_ctor_set(v___x_4626_, 2, v_matcherLevels_4622_);
lean_ctor_set(v___x_4626_, 3, v_params_4602_);
lean_ctor_set(v___x_4626_, 4, v___y_4615_);
lean_ctor_set(v___x_4626_, 5, v_motiveArgs_4604_);
lean_ctor_set(v___x_4626_, 6, v___y_4619_);
lean_ctor_set(v___x_4626_, 7, v___x_4625_);
v___x_4627_ = l_Lean_Meta_MatcherApp_toExpr(v___x_4626_);
{
struct lean_results_1 _res = l_Lean_mkArrowN(v___y_4611_, v___x_4627_, v___y_4623_, v___y_4624_);
v___y_4628_ = _res.v0;
v___y_4629_ = _res.v1;
}
lean_dec(v___y_4611_);
struct lean_results_1 _res = {v___y_4628_, v___y_4629_};
return _res;
}
}
else
{
uint8_t v_tag_4634_; 
lean_dec(v___y_4615_);
lean_dec(v___y_4611_);
lean_dec_ref(v_motiveArgs_4604_);
lean_dec_ref(v_matcherLevels_4603_);
lean_dec_ref(v_params_4602_);
lean_dec(v_matcherName_4601_);
lean_dec_ref(v_toMatcherInfo_4600_);
v_tag_4634_ = 1;
struct lean_results_1 _res = {v___y_4619_, v_tag_4634_};
return _res;
}
}
else
{
lean_dec(v___y_4611_);
lean_dec_ref(v_motiveArgs_4604_);
lean_dec_ref(v_matcherLevels_4603_);
lean_dec_ref(v_params_4602_);
lean_dec(v_matcherName_4601_);
lean_dec_ref(v_toMatcherInfo_4600_);
lean_dec_ref(v_matcherApp_4599_);
lean_dec_ref(v_alts_4598_);
lean_dec(v_nExtra_4595_);
struct lean_results_1 _res = {v___y_4615_, v___y_4616_};
return _res;
}
}
else
{
uint8_t v_tag_4635_; 
lean_dec_ref(v_motiveArgs_4604_);
lean_dec_ref(v_matcherLevels_4603_);
lean_dec_ref(v_params_4602_);
lean_dec(v_matcherName_4601_);
lean_dec_ref(v_toMatcherInfo_4600_);
lean_dec_ref(v_matcherApp_4599_);
lean_dec_ref(v_alts_4598_);
lean_dec(v_nExtra_4595_);
v_tag_4635_ = 1;
struct lean_results_1 _res = {v___y_4611_, v_tag_4635_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___lam__3___boxed(lean_object* v_nExtra_4636_, lean_object* v___x_4637_, lean_object* v___x_4638_, lean_object* v_alts_4639_, lean_object* v_matcherApp_4640_, lean_object* v_toMatcherInfo_4641_, lean_object* v_matcherName_4642_, lean_object* v_params_4643_, lean_object* v_matcherLevels_4644_, lean_object* v_motiveArgs_4645_, lean_object* v_body_4646_, lean_object* v___y_4647_, lean_object* v___y_4648_, lean_object* v___y_4649_, lean_object* v___y_4650_, lean_object* v___y_4651_){
_start:
{
uint8_t v___x_31351__boxed_4652_; uint8_t v___x_31352__boxed_4653_; lean_object* v_res_4654_; 
v___x_31351__boxed_4652_ = lean_unbox(v___x_4637_);
v___x_31352__boxed_4653_ = lean_unbox(v___x_4638_);
{
struct lean_results_1 _res = l_Lean_Meta_MatcherApp_inferMatchType___lam__3(v_nExtra_4636_, v___x_31351__boxed_4652_, v___x_31352__boxed_4653_, v_alts_4639_, v_matcherApp_4640_, v_toMatcherInfo_4641_, v_matcherName_4642_, v_params_4643_, v_matcherLevels_4644_, v_motiveArgs_4645_, v_body_4646_, v___y_4647_, v___y_4648_, v___y_4649_, v___y_4650_);
v_res_4654_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4654_, 0, _res.v0);
}
lean_dec(v___y_4650_);
lean_dec_ref(v___y_4649_);
lean_dec(v___y_4648_);
lean_dec_ref(v___y_4647_);
return v_res_4654_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__7(lean_object* v_onParams_4655_, size_t v_sz_4656_, size_t v_i_4657_, lean_object* v_bs_4658_, lean_object* v___y_4659_, lean_object* v___y_4660_, lean_object* v___y_4661_, lean_object* v___y_4662_){
_start:
{
uint8_t v___x_4664_; 
v___x_4664_ = lean_usize_dec_lt(v_i_4657_, v_sz_4656_);
if (v___x_4664_ == 0)
{
uint8_t v_tag_4665_; 
lean_dec_ref(v_onParams_4655_);
v_tag_4665_ = 0;
struct lean_results_1 _res = {v_bs_4658_, v_tag_4665_};
return _res;
}
else
{
lean_object* v_v_4666_; lean_object* v___x_4667_; lean_object* v_bs_x27_4668_; lean_object* v___x_4669_; 
v_v_4666_ = lean_array_uget(v_bs_4658_, v_i_4657_);
v___x_4667_ = lean_unsigned_to_nat(0u);
v_bs_x27_4668_ = lean_array_uset(v_bs_4658_, v_i_4657_, v___x_4667_);
lean_inc_ref(v_onParams_4655_);
lean_inc(v___y_4662_);
lean_inc_ref(v___y_4661_);
lean_inc(v___y_4660_);
lean_inc_ref(v___y_4659_);
v___x_4669_ = lean_apply_6(v_onParams_4655_, v_v_4666_, v___y_4659_, v___y_4660_, v___y_4661_, v___y_4662_, lean_box(0));
if (lean_ptr_tag(v___x_4669_) == 0)
{
lean_object* v_a_4670_; size_t v___x_4671_; size_t v___x_4672_; lean_object* v___x_4673_; 
v_a_4670_ = lean_ctor_get(v___x_4669_, 0);
lean_inc(v_a_4670_);
lean_dec_ref_known(v___x_4669_, 1);
v___x_4671_ = ((size_t)1ULL);
v___x_4672_ = lean_usize_add(v_i_4657_, v___x_4671_);
v___x_4673_ = lean_array_uset(v_bs_x27_4668_, v_i_4657_, v_a_4670_);
v_i_4657_ = v___x_4672_;
v_bs_4658_ = v___x_4673_;
goto _start;
}
else
{
lean_object* v_a_4676_; uint8_t v_tag_4677_; 
lean_dec_ref(v_bs_x27_4668_);
lean_dec_ref(v_onParams_4655_);
v_a_4676_ = lean_ctor_get(v___x_4669_, 0);
lean_inc(v_a_4676_);
lean_dec_ref_known(v___x_4669_, 1);
v_tag_4677_ = 1;
struct lean_results_1 _res = {v_a_4676_, v_tag_4677_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__7___boxed(lean_object* v_onParams_4678_, lean_object* v_sz_4679_, lean_object* v_i_4680_, lean_object* v_bs_4681_, lean_object* v___y_4682_, lean_object* v___y_4683_, lean_object* v___y_4684_, lean_object* v___y_4685_, lean_object* v___y_4686_){
_start:
{
size_t v_sz_boxed_4687_; size_t v_i_boxed_4688_; lean_object* v_res_4689_; 
v_sz_boxed_4687_ = lean_unbox_usize(v_sz_4679_);
lean_dec(v_sz_4679_);
v_i_boxed_4688_ = lean_unbox_usize(v_i_4680_);
lean_dec(v_i_4680_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__7(v_onParams_4678_, v_sz_boxed_4687_, v_i_boxed_4688_, v_bs_4681_, v___y_4682_, v___y_4683_, v___y_4684_, v___y_4685_);
v_res_4689_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4689_, 0, _res.v0);
}
lean_dec(v___y_4685_);
lean_dec_ref(v___y_4684_);
lean_dec(v___y_4683_);
lean_dec_ref(v___y_4682_);
return v_res_4689_;
}
}
static lean_object* _init_l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__0(void){
_start:
{
lean_object* v___x_4690_; 
v___x_4690_ = l_instMonadEIO___redArg();
return v___x_4690_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13(lean_object* v_msg_4695_, lean_object* v___y_4696_, lean_object* v___y_4697_, lean_object* v___y_4698_, lean_object* v___y_4699_){
_start:
{
lean_object* v___x_4701_; lean_object* v___x_4702_; lean_object* v_toApplicative_4703_; lean_object* v___x_4705_; uint8_t v_isShared_4706_; uint8_t v_isSharedCheck_4764_; 
v___x_4701_ = lean_obj_once(&l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__0, &l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__0_once, _init_l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__0);
v___x_4702_ = l_StateRefT_x27_instMonad___redArg(v___x_4701_);
v_toApplicative_4703_ = lean_ctor_get(v___x_4702_, 0);
v_isSharedCheck_4764_ = !lean_is_exclusive(v___x_4702_);
if (v_isSharedCheck_4764_ == 0)
{
lean_object* v_unused_4765_; 
v_unused_4765_ = lean_ctor_get(v___x_4702_, 1);
lean_dec(v_unused_4765_);
v___x_4705_ = v___x_4702_;
v_isShared_4706_ = v_isSharedCheck_4764_;
goto v_resetjp_4704_;
}
else
{
lean_inc(v_toApplicative_4703_);
lean_dec(v___x_4702_);
v___x_4705_ = lean_box(0);
v_isShared_4706_ = v_isSharedCheck_4764_;
goto v_resetjp_4704_;
}
v_resetjp_4704_:
{
lean_object* v_toFunctor_4707_; lean_object* v_toSeq_4708_; lean_object* v_toSeqLeft_4709_; lean_object* v_toSeqRight_4710_; lean_object* v___x_4712_; uint8_t v_isShared_4713_; uint8_t v_isSharedCheck_4762_; 
v_toFunctor_4707_ = lean_ctor_get(v_toApplicative_4703_, 0);
v_toSeq_4708_ = lean_ctor_get(v_toApplicative_4703_, 2);
v_toSeqLeft_4709_ = lean_ctor_get(v_toApplicative_4703_, 3);
v_toSeqRight_4710_ = lean_ctor_get(v_toApplicative_4703_, 4);
v_isSharedCheck_4762_ = !lean_is_exclusive(v_toApplicative_4703_);
if (v_isSharedCheck_4762_ == 0)
{
lean_object* v_unused_4763_; 
v_unused_4763_ = lean_ctor_get(v_toApplicative_4703_, 1);
lean_dec(v_unused_4763_);
v___x_4712_ = v_toApplicative_4703_;
v_isShared_4713_ = v_isSharedCheck_4762_;
goto v_resetjp_4711_;
}
else
{
lean_inc(v_toSeqRight_4710_);
lean_inc(v_toSeqLeft_4709_);
lean_inc(v_toSeq_4708_);
lean_inc(v_toFunctor_4707_);
lean_dec(v_toApplicative_4703_);
v___x_4712_ = lean_box(0);
v_isShared_4713_ = v_isSharedCheck_4762_;
goto v_resetjp_4711_;
}
v_resetjp_4711_:
{
lean_object* v___f_4714_; lean_object* v___f_4715_; lean_object* v___f_4716_; lean_object* v___f_4717_; lean_object* v___x_4718_; lean_object* v___f_4719_; lean_object* v___f_4720_; lean_object* v___f_4721_; lean_object* v___x_4723_; 
v___f_4714_ = ((lean_object*)(l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__1));
v___f_4715_ = ((lean_object*)(l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__2));
lean_inc_ref(v_toFunctor_4707_);
v___f_4716_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_4716_, 0, v_toFunctor_4707_);
v___f_4717_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4717_, 0, v_toFunctor_4707_);
v___x_4718_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4718_, 0, v___f_4716_);
lean_ctor_set(v___x_4718_, 1, v___f_4717_);
v___f_4719_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4719_, 0, v_toSeqRight_4710_);
v___f_4720_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_4720_, 0, v_toSeqLeft_4709_);
v___f_4721_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4721_, 0, v_toSeq_4708_);
if (v_isShared_4713_ == 0)
{
lean_ctor_set(v___x_4712_, 4, v___f_4719_);
lean_ctor_set(v___x_4712_, 3, v___f_4720_);
lean_ctor_set(v___x_4712_, 2, v___f_4721_);
lean_ctor_set(v___x_4712_, 1, v___f_4714_);
lean_ctor_set(v___x_4712_, 0, v___x_4718_);
v___x_4723_ = v___x_4712_;
goto v_reusejp_4722_;
}
else
{
lean_object* v_reuseFailAlloc_4761_; 
v_reuseFailAlloc_4761_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4761_, 0, v___x_4718_);
lean_ctor_set(v_reuseFailAlloc_4761_, 1, v___f_4714_);
lean_ctor_set(v_reuseFailAlloc_4761_, 2, v___f_4721_);
lean_ctor_set(v_reuseFailAlloc_4761_, 3, v___f_4720_);
lean_ctor_set(v_reuseFailAlloc_4761_, 4, v___f_4719_);
v___x_4723_ = v_reuseFailAlloc_4761_;
goto v_reusejp_4722_;
}
v_reusejp_4722_:
{
lean_object* v___x_4725_; 
if (v_isShared_4706_ == 0)
{
lean_ctor_set(v___x_4705_, 1, v___f_4715_);
lean_ctor_set(v___x_4705_, 0, v___x_4723_);
v___x_4725_ = v___x_4705_;
goto v_reusejp_4724_;
}
else
{
lean_object* v_reuseFailAlloc_4760_; 
v_reuseFailAlloc_4760_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4760_, 0, v___x_4723_);
lean_ctor_set(v_reuseFailAlloc_4760_, 1, v___f_4715_);
v___x_4725_ = v_reuseFailAlloc_4760_;
goto v_reusejp_4724_;
}
v_reusejp_4724_:
{
lean_object* v___x_4726_; lean_object* v_toApplicative_4727_; lean_object* v___x_4729_; uint8_t v_isShared_4730_; uint8_t v_isSharedCheck_4758_; 
v___x_4726_ = l_StateRefT_x27_instMonad___redArg(v___x_4725_);
v_toApplicative_4727_ = lean_ctor_get(v___x_4726_, 0);
v_isSharedCheck_4758_ = !lean_is_exclusive(v___x_4726_);
if (v_isSharedCheck_4758_ == 0)
{
lean_object* v_unused_4759_; 
v_unused_4759_ = lean_ctor_get(v___x_4726_, 1);
lean_dec(v_unused_4759_);
v___x_4729_ = v___x_4726_;
v_isShared_4730_ = v_isSharedCheck_4758_;
goto v_resetjp_4728_;
}
else
{
lean_inc(v_toApplicative_4727_);
lean_dec(v___x_4726_);
v___x_4729_ = lean_box(0);
v_isShared_4730_ = v_isSharedCheck_4758_;
goto v_resetjp_4728_;
}
v_resetjp_4728_:
{
lean_object* v_toFunctor_4731_; lean_object* v_toSeq_4732_; lean_object* v_toSeqLeft_4733_; lean_object* v_toSeqRight_4734_; lean_object* v___x_4736_; uint8_t v_isShared_4737_; uint8_t v_isSharedCheck_4756_; 
v_toFunctor_4731_ = lean_ctor_get(v_toApplicative_4727_, 0);
v_toSeq_4732_ = lean_ctor_get(v_toApplicative_4727_, 2);
v_toSeqLeft_4733_ = lean_ctor_get(v_toApplicative_4727_, 3);
v_toSeqRight_4734_ = lean_ctor_get(v_toApplicative_4727_, 4);
v_isSharedCheck_4756_ = !lean_is_exclusive(v_toApplicative_4727_);
if (v_isSharedCheck_4756_ == 0)
{
lean_object* v_unused_4757_; 
v_unused_4757_ = lean_ctor_get(v_toApplicative_4727_, 1);
lean_dec(v_unused_4757_);
v___x_4736_ = v_toApplicative_4727_;
v_isShared_4737_ = v_isSharedCheck_4756_;
goto v_resetjp_4735_;
}
else
{
lean_inc(v_toSeqRight_4734_);
lean_inc(v_toSeqLeft_4733_);
lean_inc(v_toSeq_4732_);
lean_inc(v_toFunctor_4731_);
lean_dec(v_toApplicative_4727_);
v___x_4736_ = lean_box(0);
v_isShared_4737_ = v_isSharedCheck_4756_;
goto v_resetjp_4735_;
}
v_resetjp_4735_:
{
lean_object* v___f_4738_; lean_object* v___f_4739_; lean_object* v___f_4740_; lean_object* v___f_4741_; lean_object* v___x_4742_; lean_object* v___f_4743_; lean_object* v___f_4744_; lean_object* v___f_4745_; lean_object* v___x_4747_; 
v___f_4738_ = ((lean_object*)(l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__3));
v___f_4739_ = ((lean_object*)(l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__4));
lean_inc_ref(v_toFunctor_4731_);
v___f_4740_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_4740_, 0, v_toFunctor_4731_);
v___f_4741_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4741_, 0, v_toFunctor_4731_);
v___x_4742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4742_, 0, v___f_4740_);
lean_ctor_set(v___x_4742_, 1, v___f_4741_);
v___f_4743_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4743_, 0, v_toSeqRight_4734_);
v___f_4744_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_4744_, 0, v_toSeqLeft_4733_);
v___f_4745_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4745_, 0, v_toSeq_4732_);
if (v_isShared_4737_ == 0)
{
lean_ctor_set(v___x_4736_, 4, v___f_4743_);
lean_ctor_set(v___x_4736_, 3, v___f_4744_);
lean_ctor_set(v___x_4736_, 2, v___f_4745_);
lean_ctor_set(v___x_4736_, 1, v___f_4738_);
lean_ctor_set(v___x_4736_, 0, v___x_4742_);
v___x_4747_ = v___x_4736_;
goto v_reusejp_4746_;
}
else
{
lean_object* v_reuseFailAlloc_4755_; 
v_reuseFailAlloc_4755_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4755_, 0, v___x_4742_);
lean_ctor_set(v_reuseFailAlloc_4755_, 1, v___f_4738_);
lean_ctor_set(v_reuseFailAlloc_4755_, 2, v___f_4745_);
lean_ctor_set(v_reuseFailAlloc_4755_, 3, v___f_4744_);
lean_ctor_set(v_reuseFailAlloc_4755_, 4, v___f_4743_);
v___x_4747_ = v_reuseFailAlloc_4755_;
goto v_reusejp_4746_;
}
v_reusejp_4746_:
{
lean_object* v___x_4749_; 
if (v_isShared_4730_ == 0)
{
lean_ctor_set(v___x_4729_, 1, v___f_4739_);
lean_ctor_set(v___x_4729_, 0, v___x_4747_);
v___x_4749_ = v___x_4729_;
goto v_reusejp_4748_;
}
else
{
lean_object* v_reuseFailAlloc_4754_; 
v_reuseFailAlloc_4754_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4754_, 0, v___x_4747_);
lean_ctor_set(v_reuseFailAlloc_4754_, 1, v___f_4739_);
v___x_4749_ = v_reuseFailAlloc_4754_;
goto v_reusejp_4748_;
}
v_reusejp_4748_:
{
lean_object* v___x_4750_; lean_object* v___x_4751_; lean_object* v___x_26125__overap_4752_; lean_object* v___x_4753_; 
v___x_4750_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___closed__7, &l_Lean_Meta_MatcherApp_transform___redArg___closed__7_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___closed__7);
v___x_4751_ = l_instInhabitedOfMonad___redArg(v___x_4749_, v___x_4750_);
v___x_26125__overap_4752_ = lean_panic_fn_borrowed(v___x_4751_, v_msg_4695_);
lean_dec(v___x_4751_);
lean_inc(v___y_4699_);
lean_inc_ref(v___y_4698_);
lean_inc(v___y_4697_);
lean_inc_ref(v___y_4696_);
v___x_4753_ = lean_apply_5(v___x_26125__overap_4752_, v___y_4696_, v___y_4697_, v___y_4698_, v___y_4699_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4753_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4753_);
lean_dec_ref(v___x_4753_);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___boxed(lean_object* v_msg_4766_, lean_object* v___y_4767_, lean_object* v___y_4768_, lean_object* v___y_4769_, lean_object* v___y_4770_, lean_object* v___y_4771_){
_start:
{
lean_object* v_res_4772_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13(v_msg_4766_, v___y_4767_, v___y_4768_, v___y_4769_, v___y_4770_);
v_res_4772_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4772_, 0, _res.v0);
}
lean_dec(v___y_4770_);
lean_dec_ref(v___y_4769_);
lean_dec(v___y_4768_);
lean_dec_ref(v___y_4767_);
return v_res_4772_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__12(lean_object* v_msg_4773_, lean_object* v___y_4774_, lean_object* v___y_4775_, lean_object* v___y_4776_, lean_object* v___y_4777_){
_start:
{
lean_object* v___x_4779_; lean_object* v___x_4780_; lean_object* v_toApplicative_4781_; lean_object* v___x_4783_; uint8_t v_isShared_4784_; uint8_t v_isSharedCheck_4842_; 
v___x_4779_ = lean_obj_once(&l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__0, &l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__0_once, _init_l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__0);
v___x_4780_ = l_StateRefT_x27_instMonad___redArg(v___x_4779_);
v_toApplicative_4781_ = lean_ctor_get(v___x_4780_, 0);
v_isSharedCheck_4842_ = !lean_is_exclusive(v___x_4780_);
if (v_isSharedCheck_4842_ == 0)
{
lean_object* v_unused_4843_; 
v_unused_4843_ = lean_ctor_get(v___x_4780_, 1);
lean_dec(v_unused_4843_);
v___x_4783_ = v___x_4780_;
v_isShared_4784_ = v_isSharedCheck_4842_;
goto v_resetjp_4782_;
}
else
{
lean_inc(v_toApplicative_4781_);
lean_dec(v___x_4780_);
v___x_4783_ = lean_box(0);
v_isShared_4784_ = v_isSharedCheck_4842_;
goto v_resetjp_4782_;
}
v_resetjp_4782_:
{
lean_object* v_toFunctor_4785_; lean_object* v_toSeq_4786_; lean_object* v_toSeqLeft_4787_; lean_object* v_toSeqRight_4788_; lean_object* v___x_4790_; uint8_t v_isShared_4791_; uint8_t v_isSharedCheck_4840_; 
v_toFunctor_4785_ = lean_ctor_get(v_toApplicative_4781_, 0);
v_toSeq_4786_ = lean_ctor_get(v_toApplicative_4781_, 2);
v_toSeqLeft_4787_ = lean_ctor_get(v_toApplicative_4781_, 3);
v_toSeqRight_4788_ = lean_ctor_get(v_toApplicative_4781_, 4);
v_isSharedCheck_4840_ = !lean_is_exclusive(v_toApplicative_4781_);
if (v_isSharedCheck_4840_ == 0)
{
lean_object* v_unused_4841_; 
v_unused_4841_ = lean_ctor_get(v_toApplicative_4781_, 1);
lean_dec(v_unused_4841_);
v___x_4790_ = v_toApplicative_4781_;
v_isShared_4791_ = v_isSharedCheck_4840_;
goto v_resetjp_4789_;
}
else
{
lean_inc(v_toSeqRight_4788_);
lean_inc(v_toSeqLeft_4787_);
lean_inc(v_toSeq_4786_);
lean_inc(v_toFunctor_4785_);
lean_dec(v_toApplicative_4781_);
v___x_4790_ = lean_box(0);
v_isShared_4791_ = v_isSharedCheck_4840_;
goto v_resetjp_4789_;
}
v_resetjp_4789_:
{
lean_object* v___f_4792_; lean_object* v___f_4793_; lean_object* v___f_4794_; lean_object* v___f_4795_; lean_object* v___x_4796_; lean_object* v___f_4797_; lean_object* v___f_4798_; lean_object* v___f_4799_; lean_object* v___x_4801_; 
v___f_4792_ = ((lean_object*)(l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__1));
v___f_4793_ = ((lean_object*)(l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__2));
lean_inc_ref(v_toFunctor_4785_);
v___f_4794_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_4794_, 0, v_toFunctor_4785_);
v___f_4795_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4795_, 0, v_toFunctor_4785_);
v___x_4796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4796_, 0, v___f_4794_);
lean_ctor_set(v___x_4796_, 1, v___f_4795_);
v___f_4797_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4797_, 0, v_toSeqRight_4788_);
v___f_4798_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_4798_, 0, v_toSeqLeft_4787_);
v___f_4799_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4799_, 0, v_toSeq_4786_);
if (v_isShared_4791_ == 0)
{
lean_ctor_set(v___x_4790_, 4, v___f_4797_);
lean_ctor_set(v___x_4790_, 3, v___f_4798_);
lean_ctor_set(v___x_4790_, 2, v___f_4799_);
lean_ctor_set(v___x_4790_, 1, v___f_4792_);
lean_ctor_set(v___x_4790_, 0, v___x_4796_);
v___x_4801_ = v___x_4790_;
goto v_reusejp_4800_;
}
else
{
lean_object* v_reuseFailAlloc_4839_; 
v_reuseFailAlloc_4839_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4839_, 0, v___x_4796_);
lean_ctor_set(v_reuseFailAlloc_4839_, 1, v___f_4792_);
lean_ctor_set(v_reuseFailAlloc_4839_, 2, v___f_4799_);
lean_ctor_set(v_reuseFailAlloc_4839_, 3, v___f_4798_);
lean_ctor_set(v_reuseFailAlloc_4839_, 4, v___f_4797_);
v___x_4801_ = v_reuseFailAlloc_4839_;
goto v_reusejp_4800_;
}
v_reusejp_4800_:
{
lean_object* v___x_4803_; 
if (v_isShared_4784_ == 0)
{
lean_ctor_set(v___x_4783_, 1, v___f_4793_);
lean_ctor_set(v___x_4783_, 0, v___x_4801_);
v___x_4803_ = v___x_4783_;
goto v_reusejp_4802_;
}
else
{
lean_object* v_reuseFailAlloc_4838_; 
v_reuseFailAlloc_4838_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4838_, 0, v___x_4801_);
lean_ctor_set(v_reuseFailAlloc_4838_, 1, v___f_4793_);
v___x_4803_ = v_reuseFailAlloc_4838_;
goto v_reusejp_4802_;
}
v_reusejp_4802_:
{
lean_object* v___x_4804_; lean_object* v_toApplicative_4805_; lean_object* v___x_4807_; uint8_t v_isShared_4808_; uint8_t v_isSharedCheck_4836_; 
v___x_4804_ = l_StateRefT_x27_instMonad___redArg(v___x_4803_);
v_toApplicative_4805_ = lean_ctor_get(v___x_4804_, 0);
v_isSharedCheck_4836_ = !lean_is_exclusive(v___x_4804_);
if (v_isSharedCheck_4836_ == 0)
{
lean_object* v_unused_4837_; 
v_unused_4837_ = lean_ctor_get(v___x_4804_, 1);
lean_dec(v_unused_4837_);
v___x_4807_ = v___x_4804_;
v_isShared_4808_ = v_isSharedCheck_4836_;
goto v_resetjp_4806_;
}
else
{
lean_inc(v_toApplicative_4805_);
lean_dec(v___x_4804_);
v___x_4807_ = lean_box(0);
v_isShared_4808_ = v_isSharedCheck_4836_;
goto v_resetjp_4806_;
}
v_resetjp_4806_:
{
lean_object* v_toFunctor_4809_; lean_object* v_toSeq_4810_; lean_object* v_toSeqLeft_4811_; lean_object* v_toSeqRight_4812_; lean_object* v___x_4814_; uint8_t v_isShared_4815_; uint8_t v_isSharedCheck_4834_; 
v_toFunctor_4809_ = lean_ctor_get(v_toApplicative_4805_, 0);
v_toSeq_4810_ = lean_ctor_get(v_toApplicative_4805_, 2);
v_toSeqLeft_4811_ = lean_ctor_get(v_toApplicative_4805_, 3);
v_toSeqRight_4812_ = lean_ctor_get(v_toApplicative_4805_, 4);
v_isSharedCheck_4834_ = !lean_is_exclusive(v_toApplicative_4805_);
if (v_isSharedCheck_4834_ == 0)
{
lean_object* v_unused_4835_; 
v_unused_4835_ = lean_ctor_get(v_toApplicative_4805_, 1);
lean_dec(v_unused_4835_);
v___x_4814_ = v_toApplicative_4805_;
v_isShared_4815_ = v_isSharedCheck_4834_;
goto v_resetjp_4813_;
}
else
{
lean_inc(v_toSeqRight_4812_);
lean_inc(v_toSeqLeft_4811_);
lean_inc(v_toSeq_4810_);
lean_inc(v_toFunctor_4809_);
lean_dec(v_toApplicative_4805_);
v___x_4814_ = lean_box(0);
v_isShared_4815_ = v_isSharedCheck_4834_;
goto v_resetjp_4813_;
}
v_resetjp_4813_:
{
lean_object* v___f_4816_; lean_object* v___f_4817_; lean_object* v___f_4818_; lean_object* v___f_4819_; lean_object* v___x_4820_; lean_object* v___f_4821_; lean_object* v___f_4822_; lean_object* v___f_4823_; lean_object* v___x_4825_; 
v___f_4816_ = ((lean_object*)(l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__3));
v___f_4817_ = ((lean_object*)(l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___closed__4));
lean_inc_ref(v_toFunctor_4809_);
v___f_4818_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_4818_, 0, v_toFunctor_4809_);
v___f_4819_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4819_, 0, v_toFunctor_4809_);
v___x_4820_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4820_, 0, v___f_4818_);
lean_ctor_set(v___x_4820_, 1, v___f_4819_);
v___f_4821_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4821_, 0, v_toSeqRight_4812_);
v___f_4822_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_4822_, 0, v_toSeqLeft_4811_);
v___f_4823_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4823_, 0, v_toSeq_4810_);
if (v_isShared_4815_ == 0)
{
lean_ctor_set(v___x_4814_, 4, v___f_4821_);
lean_ctor_set(v___x_4814_, 3, v___f_4822_);
lean_ctor_set(v___x_4814_, 2, v___f_4823_);
lean_ctor_set(v___x_4814_, 1, v___f_4816_);
lean_ctor_set(v___x_4814_, 0, v___x_4820_);
v___x_4825_ = v___x_4814_;
goto v_reusejp_4824_;
}
else
{
lean_object* v_reuseFailAlloc_4833_; 
v_reuseFailAlloc_4833_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4833_, 0, v___x_4820_);
lean_ctor_set(v_reuseFailAlloc_4833_, 1, v___f_4816_);
lean_ctor_set(v_reuseFailAlloc_4833_, 2, v___f_4823_);
lean_ctor_set(v_reuseFailAlloc_4833_, 3, v___f_4822_);
lean_ctor_set(v_reuseFailAlloc_4833_, 4, v___f_4821_);
v___x_4825_ = v_reuseFailAlloc_4833_;
goto v_reusejp_4824_;
}
v_reusejp_4824_:
{
lean_object* v___x_4827_; 
if (v_isShared_4808_ == 0)
{
lean_ctor_set(v___x_4807_, 1, v___f_4817_);
lean_ctor_set(v___x_4807_, 0, v___x_4825_);
v___x_4827_ = v___x_4807_;
goto v_reusejp_4826_;
}
else
{
lean_object* v_reuseFailAlloc_4832_; 
v_reuseFailAlloc_4832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4832_, 0, v___x_4825_);
lean_ctor_set(v_reuseFailAlloc_4832_, 1, v___f_4817_);
v___x_4827_ = v_reuseFailAlloc_4832_;
goto v_reusejp_4826_;
}
v_reusejp_4826_:
{
lean_object* v___x_4828_; lean_object* v___x_4829_; lean_object* v___x_26105__overap_4830_; lean_object* v___x_4831_; 
v___x_4828_ = l_Lean_instInhabitedExpr;
v___x_4829_ = l_instInhabitedOfMonad___redArg(v___x_4827_, v___x_4828_);
v___x_26105__overap_4830_ = lean_panic_fn_borrowed(v___x_4829_, v_msg_4773_);
lean_dec(v___x_4829_);
lean_inc(v___y_4777_);
lean_inc_ref(v___y_4776_);
lean_inc(v___y_4775_);
lean_inc_ref(v___y_4774_);
v___x_4831_ = lean_apply_5(v___x_26105__overap_4830_, v___y_4774_, v___y_4775_, v___y_4776_, v___y_4777_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4831_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4831_);
lean_dec_ref(v___x_4831_);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__12___boxed(lean_object* v_msg_4844_, lean_object* v___y_4845_, lean_object* v___y_4846_, lean_object* v___y_4847_, lean_object* v___y_4848_, lean_object* v___y_4849_){
_start:
{
lean_object* v_res_4850_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__12(v_msg_4844_, v___y_4845_, v___y_4846_, v___y_4847_, v___y_4848_);
v_res_4850_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4850_, 0, _res.v0);
}
lean_dec(v___y_4848_);
lean_dec_ref(v___y_4847_);
lean_dec(v___y_4846_);
lean_dec_ref(v___y_4845_);
return v_res_4850_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__5(lean_object* v_args_4851_, lean_object* v_ys_4852_, lean_object* v_ys2_4853_, lean_object* v_ys3_4854_, lean_object* v_onAlt_4855_, lean_object* v_a_4856_, uint8_t v___x_4857_, uint8_t v_useSplitter_4858_, lean_object* v___x_4859_, lean_object* v_ys4_4860_, lean_object* v_altType_4861_, lean_object* v___y_4862_, lean_object* v___y_4863_, lean_object* v___y_4864_, lean_object* v___y_4865_){
_start:
{
lean_object* v_a_4868_; lean_object* v___x_4878_; lean_object* v___y_4879_; uint8_t v___y_4880_; 
lean_inc_ref(v_args_4851_);
v___x_4878_ = l_Array_append___redArg(v_args_4851_, v_ys3_4854_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateLambda(v___x_4859_, v___x_4878_, v___y_4862_, v___y_4863_, v___y_4864_, v___y_4865_);
v___y_4879_ = _res.v0;
v___y_4880_ = _res.v1;
}
lean_dec_ref(v___x_4878_);
if (v___y_4880_ == 0)
{
v_a_4868_ = v___y_4879_;
goto v___jp_4867_;
}
else
{
uint8_t v___x_4881_; 
v___x_4881_ = l_Lean_Exception_isInterrupt(v___y_4879_);
if (v___x_4881_ == 0)
{
uint8_t v___x_4882_; 
lean_inc(v___y_4879_);
v___x_4882_ = l_Lean_Exception_isRuntime(v___y_4879_);
if (v___x_4882_ == 0)
{
lean_object* v___x_4883_; lean_object* v___y_4884_; uint8_t v___y_4885_; 
lean_dec(v___y_4879_);
v___x_4883_ = lean_obj_once(&l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__3, &l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__3_once, _init_l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts___lam__1___closed__3);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_4883_, v___y_4862_, v___y_4863_, v___y_4864_, v___y_4865_);
v___y_4884_ = _res.v0;
v___y_4885_ = _res.v1;
}
if (v___y_4885_ == 0)
{
v_a_4868_ = v___y_4884_;
goto v___jp_4867_;
}
else
{
lean_dec_ref(v_altType_4861_);
lean_dec_ref(v_ys4_4860_);
lean_dec(v_a_4856_);
lean_dec_ref(v_onAlt_4855_);
lean_dec_ref(v_ys3_4854_);
lean_dec_ref(v_ys2_4853_);
lean_dec_ref(v_ys_4852_);
lean_dec_ref(v_args_4851_);
struct lean_results_1 _res = {v___y_4884_, v___y_4885_};
return _res;
}
}
else
{
lean_dec_ref(v_altType_4861_);
lean_dec_ref(v_ys4_4860_);
lean_dec(v_a_4856_);
lean_dec_ref(v_onAlt_4855_);
lean_dec_ref(v_ys3_4854_);
lean_dec_ref(v_ys2_4853_);
lean_dec_ref(v_ys_4852_);
lean_dec_ref(v_args_4851_);
struct lean_results_1 _res = {v___y_4879_, v___y_4880_};
return _res;
}
}
else
{
lean_dec_ref(v_altType_4861_);
lean_dec_ref(v_ys4_4860_);
lean_dec(v_a_4856_);
lean_dec_ref(v_onAlt_4855_);
lean_dec_ref(v_ys3_4854_);
lean_dec_ref(v_ys2_4853_);
lean_dec_ref(v_ys_4852_);
lean_dec_ref(v_args_4851_);
struct lean_results_1 _res = {v___y_4879_, v___y_4880_};
return _res;
}
}
v___jp_4867_:
{
lean_object* v___x_4869_; lean_object* v___x_4870_; 
lean_inc_ref(v_ys4_4860_);
lean_inc_ref(v_ys3_4854_);
lean_inc_ref(v_ys2_4853_);
lean_inc_ref(v_ys_4852_);
v___x_4869_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4869_, 0, v_args_4851_);
lean_ctor_set(v___x_4869_, 1, v_ys_4852_);
lean_ctor_set(v___x_4869_, 2, v_ys2_4853_);
lean_ctor_set(v___x_4869_, 3, v_ys3_4854_);
lean_ctor_set(v___x_4869_, 4, v_ys4_4860_);
lean_inc(v___y_4865_);
lean_inc_ref(v___y_4864_);
lean_inc(v___y_4863_);
lean_inc_ref(v___y_4862_);
v___x_4870_ = lean_apply_9(v_onAlt_4855_, v_a_4856_, v_altType_4861_, v___x_4869_, v_a_4868_, v___y_4862_, v___y_4863_, v___y_4864_, v___y_4865_, lean_box(0));
if (lean_ptr_tag(v___x_4870_) == 0)
{
lean_object* v_a_4871_; lean_object* v___x_4872_; lean_object* v___x_4873_; lean_object* v___x_4874_; uint8_t v___x_4875_; lean_object* v___y_4876_; uint8_t v___y_4877_; 
v_a_4871_ = lean_ctor_get(v___x_4870_, 0);
lean_inc(v_a_4871_);
lean_dec_ref_known(v___x_4870_, 1);
v___x_4872_ = l_Array_append___redArg(v_ys_4852_, v_ys2_4853_);
lean_dec_ref(v_ys2_4853_);
v___x_4873_ = l_Array_append___redArg(v___x_4872_, v_ys3_4854_);
lean_dec_ref(v_ys3_4854_);
v___x_4874_ = l_Array_append___redArg(v___x_4873_, v_ys4_4860_);
lean_dec_ref(v_ys4_4860_);
v___x_4875_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_4874_, v_a_4871_, v___x_4857_, v_useSplitter_4858_, v___x_4857_, v_useSplitter_4858_, v___x_4875_, v___y_4862_, v___y_4863_, v___y_4864_, v___y_4865_);
v___y_4876_ = _res.v0;
v___y_4877_ = _res.v1;
}
lean_dec_ref(v___x_4874_);
struct lean_results_1 _res = {v___y_4876_, v___y_4877_};
return _res;
}
else
{
lean_dec_ref(v_ys4_4860_);
lean_dec_ref(v_ys3_4854_);
lean_dec_ref(v_ys2_4853_);
lean_dec_ref(v_ys_4852_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4870_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4870_);
lean_dec_ref(v___x_4870_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__5___boxed(lean_object* v_args_4886_, lean_object* v_ys_4887_, lean_object* v_ys2_4888_, lean_object* v_ys3_4889_, lean_object* v_onAlt_4890_, lean_object* v_a_4891_, lean_object* v___x_4892_, lean_object* v_useSplitter_4893_, lean_object* v___x_4894_, lean_object* v_ys4_4895_, lean_object* v_altType_4896_, lean_object* v___y_4897_, lean_object* v___y_4898_, lean_object* v___y_4899_, lean_object* v___y_4900_, lean_object* v___y_4901_){
_start:
{
uint8_t v___x_31757__boxed_4902_; uint8_t v_useSplitter_boxed_4903_; lean_object* v_res_4904_; 
v___x_31757__boxed_4902_ = lean_unbox(v___x_4892_);
v_useSplitter_boxed_4903_ = lean_unbox(v_useSplitter_4893_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__5(v_args_4886_, v_ys_4887_, v_ys2_4888_, v_ys3_4889_, v_onAlt_4890_, v_a_4891_, v___x_31757__boxed_4902_, v_useSplitter_boxed_4903_, v___x_4894_, v_ys4_4895_, v_altType_4896_, v___y_4897_, v___y_4898_, v___y_4899_, v___y_4900_);
v_res_4904_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4904_, 0, _res.v0);
}
lean_dec(v___y_4900_);
lean_dec_ref(v___y_4899_);
lean_dec(v___y_4898_);
lean_dec_ref(v___y_4897_);
return v_res_4904_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__1(lean_object* v_args_4905_, lean_object* v_ys_4906_, lean_object* v_ys2_4907_, lean_object* v_onAlt_4908_, lean_object* v_a_4909_, uint8_t v___x_4910_, uint8_t v_useSplitter_4911_, lean_object* v___x_4912_, lean_object* v_extraEqualities_4913_, lean_object* v_ys3_4914_, lean_object* v_altType_4915_, lean_object* v___y_4916_, lean_object* v___y_4917_, lean_object* v___y_4918_, lean_object* v___y_4919_){
_start:
{
lean_object* v___x_4921_; lean_object* v___x_4922_; lean_object* v___f_4923_; lean_object* v___x_4924_; 
v___x_4921_ = lean_box(v___x_4910_);
v___x_4922_ = lean_box(v_useSplitter_4911_);
v___f_4923_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__5___boxed), 16, 9);
lean_closure_set(v___f_4923_, 0, v_args_4905_);
lean_closure_set(v___f_4923_, 1, v_ys_4906_);
lean_closure_set(v___f_4923_, 2, v_ys2_4907_);
lean_closure_set(v___f_4923_, 3, v_ys3_4914_);
lean_closure_set(v___f_4923_, 4, v_onAlt_4908_);
lean_closure_set(v___f_4923_, 5, v_a_4909_);
lean_closure_set(v___f_4923_, 6, v___x_4921_);
lean_closure_set(v___f_4923_, 7, v___x_4922_);
lean_closure_set(v___f_4923_, 8, v___x_4912_);
v___x_4924_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4924_, 0, v_extraEqualities_4913_);
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___redArg(v_altType_4915_, v___x_4924_, v___f_4923_, v___x_4910_, v___x_4910_, v___y_4916_, v___y_4917_, v___y_4918_, v___y_4919_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__1___boxed(lean_object* v_args_4927_, lean_object* v_ys_4928_, lean_object* v_ys2_4929_, lean_object* v_onAlt_4930_, lean_object* v_a_4931_, lean_object* v___x_4932_, lean_object* v_useSplitter_4933_, lean_object* v___x_4934_, lean_object* v_extraEqualities_4935_, lean_object* v_ys3_4936_, lean_object* v_altType_4937_, lean_object* v___y_4938_, lean_object* v___y_4939_, lean_object* v___y_4940_, lean_object* v___y_4941_, lean_object* v___y_4942_){
_start:
{
uint8_t v___x_31820__boxed_4943_; uint8_t v_useSplitter_boxed_4944_; lean_object* v_res_4945_; 
v___x_31820__boxed_4943_ = lean_unbox(v___x_4932_);
v_useSplitter_boxed_4944_ = lean_unbox(v_useSplitter_4933_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__1(v_args_4927_, v_ys_4928_, v_ys2_4929_, v_onAlt_4930_, v_a_4931_, v___x_31820__boxed_4943_, v_useSplitter_boxed_4944_, v___x_4934_, v_extraEqualities_4935_, v_ys3_4936_, v_altType_4937_, v___y_4938_, v___y_4939_, v___y_4940_, v___y_4941_);
v_res_4945_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4945_, 0, _res.v0);
}
lean_dec(v___y_4941_);
lean_dec_ref(v___y_4940_);
lean_dec(v___y_4939_);
lean_dec_ref(v___y_4938_);
return v_res_4945_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__2(lean_object* v_args_4946_, lean_object* v_ys_4947_, lean_object* v_onAlt_4948_, lean_object* v_a_4949_, uint8_t v___x_4950_, uint8_t v_useSplitter_4951_, lean_object* v___x_4952_, lean_object* v_extraEqualities_4953_, lean_object* v_numDiscrEqs_4954_, lean_object* v_ys2_4955_, lean_object* v_altType_4956_, lean_object* v___y_4957_, lean_object* v___y_4958_, lean_object* v___y_4959_, lean_object* v___y_4960_){
_start:
{
lean_object* v___x_4962_; lean_object* v___x_4963_; lean_object* v___f_4964_; lean_object* v___x_4965_; 
v___x_4962_ = lean_box(v___x_4950_);
v___x_4963_ = lean_box(v_useSplitter_4951_);
v___f_4964_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__1___boxed), 16, 9);
lean_closure_set(v___f_4964_, 0, v_args_4946_);
lean_closure_set(v___f_4964_, 1, v_ys_4947_);
lean_closure_set(v___f_4964_, 2, v_ys2_4955_);
lean_closure_set(v___f_4964_, 3, v_onAlt_4948_);
lean_closure_set(v___f_4964_, 4, v_a_4949_);
lean_closure_set(v___f_4964_, 5, v___x_4962_);
lean_closure_set(v___f_4964_, 6, v___x_4963_);
lean_closure_set(v___f_4964_, 7, v___x_4952_);
lean_closure_set(v___f_4964_, 8, v_extraEqualities_4953_);
v___x_4965_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4965_, 0, v_numDiscrEqs_4954_);
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___redArg(v_altType_4956_, v___x_4965_, v___f_4964_, v___x_4950_, v___x_4950_, v___y_4957_, v___y_4958_, v___y_4959_, v___y_4960_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__2___boxed(lean_object* v_args_4968_, lean_object* v_ys_4969_, lean_object* v_onAlt_4970_, lean_object* v_a_4971_, lean_object* v___x_4972_, lean_object* v_useSplitter_4973_, lean_object* v___x_4974_, lean_object* v_extraEqualities_4975_, lean_object* v_numDiscrEqs_4976_, lean_object* v_ys2_4977_, lean_object* v_altType_4978_, lean_object* v___y_4979_, lean_object* v___y_4980_, lean_object* v___y_4981_, lean_object* v___y_4982_, lean_object* v___y_4983_){
_start:
{
uint8_t v___x_31855__boxed_4984_; uint8_t v_useSplitter_boxed_4985_; lean_object* v_res_4986_; 
v___x_31855__boxed_4984_ = lean_unbox(v___x_4972_);
v_useSplitter_boxed_4985_ = lean_unbox(v_useSplitter_4973_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__2(v_args_4968_, v_ys_4969_, v_onAlt_4970_, v_a_4971_, v___x_31855__boxed_4984_, v_useSplitter_boxed_4985_, v___x_4974_, v_extraEqualities_4975_, v_numDiscrEqs_4976_, v_ys2_4977_, v_altType_4978_, v___y_4979_, v___y_4980_, v___y_4981_, v___y_4982_);
v_res_4986_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4986_, 0, _res.v0);
}
lean_dec(v___y_4982_);
lean_dec_ref(v___y_4981_);
lean_dec(v___y_4980_);
lean_dec_ref(v___y_4979_);
return v_res_4986_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__3(lean_object* v___x_4987_, lean_object* v_onAlt_4988_, lean_object* v_a_4989_, uint8_t v___x_4990_, uint8_t v_useSplitter_4991_, lean_object* v___x_4992_, lean_object* v_extraEqualities_4993_, lean_object* v_numDiscrEqs_4994_, lean_object* v___x_4995_, lean_object* v___x_4996_, lean_object* v_ys_4997_, lean_object* v_args_4998_, lean_object* v___y_4999_, lean_object* v___y_5000_, lean_object* v___y_5001_, lean_object* v___y_5002_){
_start:
{
lean_object* v_numFields_5004_; lean_object* v_numOverlaps_5005_; uint8_t v_hasUnitThunk_5006_; lean_object* v___x_5007_; uint8_t v___x_5008_; 
v_numFields_5004_ = lean_ctor_get(v___x_4987_, 0);
v_numOverlaps_5005_ = lean_ctor_get(v___x_4987_, 1);
v_hasUnitThunk_5006_ = lean_ctor_get_uint8(v___x_4987_, sizeof(void*)*2);
v___x_5007_ = lean_array_get_size(v_ys_4997_);
v___x_5008_ = lean_nat_dec_eq(v___x_5007_, v_numFields_5004_);
if (v___x_5008_ == 0)
{
lean_object* v___x_5009_; 
lean_dec_ref(v_args_4998_);
lean_dec_ref(v_ys_4997_);
lean_dec_ref(v___x_4995_);
lean_dec(v_numDiscrEqs_4994_);
lean_dec(v_extraEqualities_4993_);
lean_dec_ref(v___x_4992_);
lean_dec(v_a_4989_);
lean_dec_ref(v_onAlt_4988_);
v___x_5009_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__3, &l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__3_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__43___closed__3);
return l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__12(v___x_5009_, v___y_4999_, v___y_5000_, v___y_5001_, v___y_5002_);
}
else
{
lean_object* v___x_5012_; lean_object* v___x_5013_; lean_object* v___f_5014_; lean_object* v_altType_5016_; lean_object* v___y_5017_; lean_object* v___y_5018_; lean_object* v___y_5019_; lean_object* v___y_5020_; lean_object* v___y_5031_; uint8_t v___y_5032_; 
v___x_5012_ = lean_box(v___x_4990_);
v___x_5013_ = lean_box(v_useSplitter_4991_);
lean_inc_ref(v_ys_4997_);
v___f_5014_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__2___boxed), 16, 9);
lean_closure_set(v___f_5014_, 0, v_args_4998_);
lean_closure_set(v___f_5014_, 1, v_ys_4997_);
lean_closure_set(v___f_5014_, 2, v_onAlt_4988_);
lean_closure_set(v___f_5014_, 3, v_a_4989_);
lean_closure_set(v___f_5014_, 4, v___x_5012_);
lean_closure_set(v___f_5014_, 5, v___x_5013_);
lean_closure_set(v___f_5014_, 6, v___x_4992_);
lean_closure_set(v___f_5014_, 7, v_extraEqualities_4993_);
lean_closure_set(v___f_5014_, 8, v_numDiscrEqs_4994_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateForall(v___x_4995_, v_ys_4997_, v___y_4999_, v___y_5000_, v___y_5001_, v___y_5002_);
v___y_5031_ = _res.v0;
v___y_5032_ = _res.v1;
}
lean_dec_ref(v_ys_4997_);
if (v___y_5032_ == 0)
{
if (v_hasUnitThunk_5006_ == 0)
{
v_altType_5016_ = v___y_5031_;
v___y_5017_ = v___y_4999_;
v___y_5018_ = v___y_5000_;
v___y_5019_ = v___y_5001_;
v___y_5020_ = v___y_5002_;
goto v___jp_5015_;
}
else
{
lean_object* v___x_5033_; lean_object* v___x_5034_; lean_object* v___x_5035_; lean_object* v___y_5036_; uint8_t v___y_5037_; 
v___x_5033_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__2, &l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__2_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__44___closed__2);
v___x_5034_ = lean_mk_empty_array_with_capacity(v___x_4996_);
v___x_5035_ = lean_array_push(v___x_5034_, v___x_5033_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateForall(v___y_5031_, v___x_5035_, v___y_4999_, v___y_5000_, v___y_5001_, v___y_5002_);
v___y_5036_ = _res.v0;
v___y_5037_ = _res.v1;
}
lean_dec_ref(v___x_5035_);
if (v___y_5037_ == 0)
{
v_altType_5016_ = v___y_5036_;
v___y_5017_ = v___y_4999_;
v___y_5018_ = v___y_5000_;
v___y_5019_ = v___y_5001_;
v___y_5020_ = v___y_5002_;
goto v___jp_5015_;
}
else
{
lean_dec_ref(v___f_5014_);
struct lean_results_1 _res = {v___y_5036_, v___y_5037_};
return _res;
}
}
}
else
{
lean_dec_ref(v___f_5014_);
struct lean_results_1 _res = {v___y_5031_, v___y_5032_};
return _res;
}
v___jp_5015_:
{
lean_object* v___x_5021_; lean_object* v___y_5022_; uint8_t v___y_5023_; 
lean_inc(v_numOverlaps_5005_);
v___x_5021_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5021_, 0, v_numOverlaps_5005_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___redArg(v_altType_5016_, v___x_5021_, v___f_5014_, v___x_4990_, v___x_4990_, v___y_5017_, v___y_5018_, v___y_5019_, v___y_5020_);
v___y_5022_ = _res.v0;
v___y_5023_ = _res.v1;
}
if (v___y_5023_ == 0)
{
if (v_hasUnitThunk_5006_ == 0)
{
struct lean_results_1 _res = {v___y_5022_, v___y_5023_};
return _res;
}
else
{
lean_object* v___x_5024_; lean_object* v___x_5025_; lean_object* v___x_5026_; lean_object* v___x_5027_; lean_object* v___x_5028_; 
v___x_5024_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__2));
v___x_5025_ = lean_unsigned_to_nat(2u);
v___x_5026_ = lean_mk_empty_array_with_capacity(v___x_5025_);
lean_dec_ref(v___x_5026_);
v___x_5027_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__6, &l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__6_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__34___closed__6);
v___x_5028_ = lean_array_push(v___x_5027_, v___y_5022_);
return l_Lean_Meta_mkAppM(v___x_5024_, v___x_5028_, v___y_5017_, v___y_5018_, v___y_5019_, v___y_5020_);
}
}
else
{
struct lean_results_1 _res = {v___y_5022_, v___y_5023_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__3___boxed(lean_object** _args){
lean_object* v___x_5038_ = _args[0];
lean_object* v_onAlt_5039_ = _args[1];
lean_object* v_a_5040_ = _args[2];
lean_object* v___x_5041_ = _args[3];
lean_object* v_useSplitter_5042_ = _args[4];
lean_object* v___x_5043_ = _args[5];
lean_object* v_extraEqualities_5044_ = _args[6];
lean_object* v_numDiscrEqs_5045_ = _args[7];
lean_object* v___x_5046_ = _args[8];
lean_object* v___x_5047_ = _args[9];
lean_object* v_ys_5048_ = _args[10];
lean_object* v_args_5049_ = _args[11];
lean_object* v___y_5050_ = _args[12];
lean_object* v___y_5051_ = _args[13];
lean_object* v___y_5052_ = _args[14];
lean_object* v___y_5053_ = _args[15];
lean_object* v___y_5054_ = _args[16];
_start:
{
uint8_t v___x_31931__boxed_5055_; uint8_t v_useSplitter_boxed_5056_; lean_object* v_res_5057_; 
v___x_31931__boxed_5055_ = lean_unbox(v___x_5041_);
v_useSplitter_boxed_5056_ = lean_unbox(v_useSplitter_5042_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__3(v___x_5038_, v_onAlt_5039_, v_a_5040_, v___x_31931__boxed_5055_, v_useSplitter_boxed_5056_, v___x_5043_, v_extraEqualities_5044_, v_numDiscrEqs_5045_, v___x_5046_, v___x_5047_, v_ys_5048_, v_args_5049_, v___y_5050_, v___y_5051_, v___y_5052_, v___y_5053_);
v_res_5057_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5057_, 0, _res.v0);
}
lean_dec(v___y_5053_);
lean_dec_ref(v___y_5052_);
lean_dec(v___y_5051_);
lean_dec_ref(v___y_5050_);
lean_dec(v___x_5047_);
lean_dec_ref(v___x_5038_);
return v_res_5057_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__0(lean_object* v___x_5058_, lean_object* v___y_5059_, lean_object* v___y_5060_, lean_object* v___y_5061_, lean_object* v___y_5062_){
_start:
{
uint8_t v_tag_5064_; 
v_tag_5064_ = 0;
struct lean_results_1 _res = {v___x_5058_, v_tag_5064_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__0___boxed(lean_object* v___x_5065_, lean_object* v___y_5066_, lean_object* v___y_5067_, lean_object* v___y_5068_, lean_object* v___y_5069_, lean_object* v___y_5070_){
_start:
{
lean_object* v_res_5071_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__0(v___x_5065_, v___y_5066_, v___y_5067_, v___y_5068_, v___y_5069_);
v_res_5071_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5071_, 0, _res.v0);
}
lean_dec(v___y_5069_);
lean_dec_ref(v___y_5068_);
lean_dec(v___y_5067_);
lean_dec_ref(v___y_5066_);
return v_res_5071_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__0(lean_object* v_k_5072_, lean_object* v_ys_5073_, lean_object* v_args_5074_, lean_object* v___mask_5075_, lean_object* v___bodyType_5076_, lean_object* v___y_5077_, lean_object* v___y_5078_, lean_object* v___y_5079_, lean_object* v___y_5080_){
_start:
{
lean_object* v___x_5082_; 
lean_inc(v___y_5080_);
lean_inc_ref(v___y_5079_);
lean_inc(v___y_5078_);
lean_inc_ref(v___y_5077_);
v___x_5082_ = lean_apply_7(v_k_5072_, v_ys_5073_, v_args_5074_, v___y_5077_, v___y_5078_, v___y_5079_, v___y_5080_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_5082_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_5082_);
lean_dec_ref(v___x_5082_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__0___boxed(lean_object* v_k_5083_, lean_object* v_ys_5084_, lean_object* v_args_5085_, lean_object* v___mask_5086_, lean_object* v___bodyType_5087_, lean_object* v___y_5088_, lean_object* v___y_5089_, lean_object* v___y_5090_, lean_object* v___y_5091_, lean_object* v___y_5092_){
_start:
{
lean_object* v_res_5093_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__0(v_k_5083_, v_ys_5084_, v_args_5085_, v___mask_5086_, v___bodyType_5087_, v___y_5088_, v___y_5089_, v___y_5090_, v___y_5091_);
v_res_5093_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5093_, 0, _res.v0);
}
lean_dec(v___y_5091_);
lean_dec_ref(v___y_5090_);
lean_dec(v___y_5089_);
lean_dec_ref(v___y_5088_);
lean_dec_ref(v___bodyType_5087_);
lean_dec_ref(v___mask_5086_);
return v_res_5093_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg(lean_object* v_origAltType_5094_, lean_object* v_altInfo_5095_, lean_object* v_k_5096_, lean_object* v___y_5097_, lean_object* v___y_5098_, lean_object* v___y_5099_, lean_object* v___y_5100_){
_start:
{
lean_object* v___f_5102_; lean_object* v___y_5103_; uint8_t v___y_5104_; 
v___f_5102_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___lam__0___boxed), 10, 1);
lean_closure_set(v___f_5102_, 0, v_k_5096_);
{
struct lean_results_1 _res = l_Lean_Meta_Match_forallAltVarsTelescope___redArg(v_origAltType_5094_, v_altInfo_5095_, v___f_5102_, v___y_5097_, v___y_5098_, v___y_5099_, v___y_5100_);
v___y_5103_ = _res.v0;
v___y_5104_ = _res.v1;
}
if (v___y_5104_ == 0)
{
uint8_t v_tag_5105_; 
v_tag_5105_ = 0;
struct lean_results_1 _res = {v___y_5103_, v_tag_5105_};
return _res;
}
else
{
uint8_t v_tag_5106_; 
v_tag_5106_ = 1;
struct lean_results_1 _res = {v___y_5103_, v_tag_5106_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg___boxed(lean_object* v_origAltType_5107_, lean_object* v_altInfo_5108_, lean_object* v_k_5109_, lean_object* v___y_5110_, lean_object* v___y_5111_, lean_object* v___y_5112_, lean_object* v___y_5113_, lean_object* v___y_5114_){
_start:
{
lean_object* v_res_5115_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg(v_origAltType_5107_, v_altInfo_5108_, v_k_5109_, v___y_5110_, v___y_5111_, v___y_5112_, v___y_5113_);
v_res_5115_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5115_, 0, _res.v0);
}
lean_dec(v___y_5113_);
lean_dec_ref(v___y_5112_);
lean_dec(v___y_5111_);
lean_dec_ref(v___y_5110_);
return v_res_5115_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__4(lean_object* v___x_5116_, lean_object* v___x_5117_, lean_object* v___f_5118_, lean_object* v_fst_5119_, lean_object* v___x_5120_, lean_object* v___x_5121_, lean_object* v___x_5122_, lean_object* v___x_5123_, lean_object* v___x_5124_, lean_object* v___y_5125_, lean_object* v___y_5126_, lean_object* v___y_5127_, lean_object* v___y_5128_){
_start:
{
lean_object* v___y_5130_; uint8_t v___y_5131_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg(v___x_5116_, v___x_5117_, v___f_5118_, v___y_5125_, v___y_5126_, v___y_5127_, v___y_5128_);
v___y_5130_ = _res.v0;
v___y_5131_ = _res.v1;
}
if (v___y_5131_ == 0)
{
lean_object* v___x_5132_; lean_object* v___x_5133_; lean_object* v___x_5134_; lean_object* v___x_5135_; lean_object* v___x_5136_; lean_object* v___x_5137_; lean_object* v___x_5138_; uint8_t v_tag_5139_; 
v___x_5132_ = lean_array_push(v_fst_5119_, v___y_5130_);
v___x_5133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5133_, 0, v___x_5120_);
lean_ctor_set(v___x_5133_, 1, v___x_5121_);
v___x_5134_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5134_, 0, v___x_5122_);
lean_ctor_set(v___x_5134_, 1, v___x_5133_);
v___x_5135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5135_, 0, v___x_5123_);
lean_ctor_set(v___x_5135_, 1, v___x_5134_);
v___x_5136_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5136_, 0, v___x_5124_);
lean_ctor_set(v___x_5136_, 1, v___x_5135_);
v___x_5137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5137_, 0, v___x_5132_);
lean_ctor_set(v___x_5137_, 1, v___x_5136_);
v___x_5138_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5138_, 0, v___x_5137_);
v_tag_5139_ = 0;
struct lean_results_1 _res = {v___x_5138_, v_tag_5139_};
return _res;
}
else
{
uint8_t v_tag_5140_; 
lean_dec_ref(v___x_5124_);
lean_dec_ref(v___x_5123_);
lean_dec_ref(v___x_5122_);
lean_dec_ref(v___x_5121_);
lean_dec_ref(v___x_5120_);
lean_dec(v_fst_5119_);
v_tag_5140_ = 1;
struct lean_results_1 _res = {v___y_5130_, v_tag_5140_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__4___boxed(lean_object* v___x_5141_, lean_object* v___x_5142_, lean_object* v___f_5143_, lean_object* v_fst_5144_, lean_object* v___x_5145_, lean_object* v___x_5146_, lean_object* v___x_5147_, lean_object* v___x_5148_, lean_object* v___x_5149_, lean_object* v___y_5150_, lean_object* v___y_5151_, lean_object* v___y_5152_, lean_object* v___y_5153_, lean_object* v___y_5154_){
_start:
{
lean_object* v_res_5155_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__4(v___x_5141_, v___x_5142_, v___f_5143_, v_fst_5144_, v___x_5145_, v___x_5146_, v___x_5147_, v___x_5148_, v___x_5149_, v___y_5150_, v___y_5151_, v___y_5152_, v___y_5153_);
v_res_5155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5155_, 0, _res.v0);
}
lean_dec(v___y_5153_);
lean_dec_ref(v___y_5152_);
lean_dec(v___y_5151_);
lean_dec_ref(v___y_5150_);
return v_res_5155_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg(lean_object* v_upperBound_5156_, lean_object* v_onAlt_5157_, uint8_t v_useSplitter_5158_, lean_object* v_extraEqualities_5159_, lean_object* v_numDiscrEqs_5160_, lean_object* v_a_5161_, lean_object* v_b_5162_, lean_object* v___y_5163_, lean_object* v___y_5164_, lean_object* v___y_5165_, lean_object* v___y_5166_){
_start:
{
lean_object* v___y_5169_; uint8_t v___x_5181_; 
v___x_5181_ = lean_nat_dec_lt(v_a_5161_, v_upperBound_5156_);
if (v___x_5181_ == 0)
{
uint8_t v_tag_5182_; 
lean_dec(v_a_5161_);
lean_dec(v_numDiscrEqs_5160_);
lean_dec(v_extraEqualities_5159_);
lean_dec_ref(v_onAlt_5157_);
v_tag_5182_ = 0;
struct lean_results_1 _res = {v_b_5162_, v_tag_5182_};
return _res;
}
else
{
lean_object* v_snd_5183_; lean_object* v_snd_5184_; lean_object* v_snd_5185_; lean_object* v_snd_5186_; lean_object* v_snd_5187_; lean_object* v_fst_5188_; lean_object* v___x_5190_; uint8_t v_isShared_5191_; uint8_t v_isSharedCheck_5392_; 
v_snd_5183_ = lean_ctor_get(v_b_5162_, 1);
lean_inc(v_snd_5183_);
v_snd_5184_ = lean_ctor_get(v_snd_5183_, 1);
lean_inc(v_snd_5184_);
v_snd_5185_ = lean_ctor_get(v_snd_5184_, 1);
lean_inc(v_snd_5185_);
v_snd_5186_ = lean_ctor_get(v_snd_5185_, 1);
lean_inc(v_snd_5186_);
v_snd_5187_ = lean_ctor_get(v_snd_5186_, 1);
lean_inc(v_snd_5187_);
v_fst_5188_ = lean_ctor_get(v_b_5162_, 0);
v_isSharedCheck_5392_ = !lean_is_exclusive(v_b_5162_);
if (v_isSharedCheck_5392_ == 0)
{
lean_object* v_unused_5393_; 
v_unused_5393_ = lean_ctor_get(v_b_5162_, 1);
lean_dec(v_unused_5393_);
v___x_5190_ = v_b_5162_;
v_isShared_5191_ = v_isSharedCheck_5392_;
goto v_resetjp_5189_;
}
else
{
lean_inc(v_fst_5188_);
lean_dec(v_b_5162_);
v___x_5190_ = lean_box(0);
v_isShared_5191_ = v_isSharedCheck_5392_;
goto v_resetjp_5189_;
}
v_resetjp_5189_:
{
lean_object* v_fst_5192_; lean_object* v___x_5194_; uint8_t v_isShared_5195_; uint8_t v_isSharedCheck_5390_; 
v_fst_5192_ = lean_ctor_get(v_snd_5183_, 0);
v_isSharedCheck_5390_ = !lean_is_exclusive(v_snd_5183_);
if (v_isSharedCheck_5390_ == 0)
{
lean_object* v_unused_5391_; 
v_unused_5391_ = lean_ctor_get(v_snd_5183_, 1);
lean_dec(v_unused_5391_);
v___x_5194_ = v_snd_5183_;
v_isShared_5195_ = v_isSharedCheck_5390_;
goto v_resetjp_5193_;
}
else
{
lean_inc(v_fst_5192_);
lean_dec(v_snd_5183_);
v___x_5194_ = lean_box(0);
v_isShared_5195_ = v_isSharedCheck_5390_;
goto v_resetjp_5193_;
}
v_resetjp_5193_:
{
lean_object* v_fst_5196_; lean_object* v___x_5198_; uint8_t v_isShared_5199_; uint8_t v_isSharedCheck_5388_; 
v_fst_5196_ = lean_ctor_get(v_snd_5184_, 0);
v_isSharedCheck_5388_ = !lean_is_exclusive(v_snd_5184_);
if (v_isSharedCheck_5388_ == 0)
{
lean_object* v_unused_5389_; 
v_unused_5389_ = lean_ctor_get(v_snd_5184_, 1);
lean_dec(v_unused_5389_);
v___x_5198_ = v_snd_5184_;
v_isShared_5199_ = v_isSharedCheck_5388_;
goto v_resetjp_5197_;
}
else
{
lean_inc(v_fst_5196_);
lean_dec(v_snd_5184_);
v___x_5198_ = lean_box(0);
v_isShared_5199_ = v_isSharedCheck_5388_;
goto v_resetjp_5197_;
}
v_resetjp_5197_:
{
lean_object* v_fst_5200_; lean_object* v___x_5202_; uint8_t v_isShared_5203_; uint8_t v_isSharedCheck_5386_; 
v_fst_5200_ = lean_ctor_get(v_snd_5185_, 0);
v_isSharedCheck_5386_ = !lean_is_exclusive(v_snd_5185_);
if (v_isSharedCheck_5386_ == 0)
{
lean_object* v_unused_5387_; 
v_unused_5387_ = lean_ctor_get(v_snd_5185_, 1);
lean_dec(v_unused_5387_);
v___x_5202_ = v_snd_5185_;
v_isShared_5203_ = v_isSharedCheck_5386_;
goto v_resetjp_5201_;
}
else
{
lean_inc(v_fst_5200_);
lean_dec(v_snd_5185_);
v___x_5202_ = lean_box(0);
v_isShared_5203_ = v_isSharedCheck_5386_;
goto v_resetjp_5201_;
}
v_resetjp_5201_:
{
lean_object* v_fst_5204_; lean_object* v___x_5206_; uint8_t v_isShared_5207_; uint8_t v_isSharedCheck_5384_; 
v_fst_5204_ = lean_ctor_get(v_snd_5186_, 0);
v_isSharedCheck_5384_ = !lean_is_exclusive(v_snd_5186_);
if (v_isSharedCheck_5384_ == 0)
{
lean_object* v_unused_5385_; 
v_unused_5385_ = lean_ctor_get(v_snd_5186_, 1);
lean_dec(v_unused_5385_);
v___x_5206_ = v_snd_5186_;
v_isShared_5207_ = v_isSharedCheck_5384_;
goto v_resetjp_5205_;
}
else
{
lean_inc(v_fst_5204_);
lean_dec(v_snd_5186_);
v___x_5206_ = lean_box(0);
v_isShared_5207_ = v_isSharedCheck_5384_;
goto v_resetjp_5205_;
}
v_resetjp_5205_:
{
lean_object* v_array_5208_; lean_object* v_start_5209_; lean_object* v_stop_5210_; uint8_t v___x_5211_; 
v_array_5208_ = lean_ctor_get(v_snd_5187_, 0);
v_start_5209_ = lean_ctor_get(v_snd_5187_, 1);
v_stop_5210_ = lean_ctor_get(v_snd_5187_, 2);
v___x_5211_ = lean_nat_dec_lt(v_start_5209_, v_stop_5210_);
if (v___x_5211_ == 0)
{
lean_object* v___x_5213_; 
if (v_isShared_5207_ == 0)
{
v___x_5213_ = v___x_5206_;
goto v_reusejp_5212_;
}
else
{
lean_object* v_reuseFailAlloc_5228_; 
v_reuseFailAlloc_5228_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5228_, 0, v_fst_5204_);
lean_ctor_set(v_reuseFailAlloc_5228_, 1, v_snd_5187_);
v___x_5213_ = v_reuseFailAlloc_5228_;
goto v_reusejp_5212_;
}
v_reusejp_5212_:
{
lean_object* v___x_5215_; 
if (v_isShared_5203_ == 0)
{
lean_ctor_set(v___x_5202_, 1, v___x_5213_);
v___x_5215_ = v___x_5202_;
goto v_reusejp_5214_;
}
else
{
lean_object* v_reuseFailAlloc_5227_; 
v_reuseFailAlloc_5227_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5227_, 0, v_fst_5200_);
lean_ctor_set(v_reuseFailAlloc_5227_, 1, v___x_5213_);
v___x_5215_ = v_reuseFailAlloc_5227_;
goto v_reusejp_5214_;
}
v_reusejp_5214_:
{
lean_object* v___x_5217_; 
if (v_isShared_5199_ == 0)
{
lean_ctor_set(v___x_5198_, 1, v___x_5215_);
v___x_5217_ = v___x_5198_;
goto v_reusejp_5216_;
}
else
{
lean_object* v_reuseFailAlloc_5226_; 
v_reuseFailAlloc_5226_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5226_, 0, v_fst_5196_);
lean_ctor_set(v_reuseFailAlloc_5226_, 1, v___x_5215_);
v___x_5217_ = v_reuseFailAlloc_5226_;
goto v_reusejp_5216_;
}
v_reusejp_5216_:
{
lean_object* v___x_5219_; 
if (v_isShared_5195_ == 0)
{
lean_ctor_set(v___x_5194_, 1, v___x_5217_);
v___x_5219_ = v___x_5194_;
goto v_reusejp_5218_;
}
else
{
lean_object* v_reuseFailAlloc_5225_; 
v_reuseFailAlloc_5225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5225_, 0, v_fst_5192_);
lean_ctor_set(v_reuseFailAlloc_5225_, 1, v___x_5217_);
v___x_5219_ = v_reuseFailAlloc_5225_;
goto v_reusejp_5218_;
}
v_reusejp_5218_:
{
lean_object* v___x_5221_; 
if (v_isShared_5191_ == 0)
{
lean_ctor_set(v___x_5190_, 1, v___x_5219_);
v___x_5221_ = v___x_5190_;
goto v_reusejp_5220_;
}
else
{
lean_object* v_reuseFailAlloc_5224_; 
v_reuseFailAlloc_5224_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5224_, 0, v_fst_5188_);
lean_ctor_set(v_reuseFailAlloc_5224_, 1, v___x_5219_);
v___x_5221_ = v_reuseFailAlloc_5224_;
goto v_reusejp_5220_;
}
v_reusejp_5220_:
{
lean_object* v___x_5222_; lean_object* v___f_5223_; 
v___x_5222_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5222_, 0, v___x_5221_);
v___f_5223_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_5223_, 0, v___x_5222_);
v___y_5169_ = v___f_5223_;
goto v___jp_5168_;
}
}
}
}
}
}
else
{
lean_object* v___x_5230_; uint8_t v_isShared_5231_; uint8_t v_isSharedCheck_5380_; 
lean_inc(v_stop_5210_);
lean_inc(v_start_5209_);
lean_inc_ref(v_array_5208_);
v_isSharedCheck_5380_ = !lean_is_exclusive(v_snd_5187_);
if (v_isSharedCheck_5380_ == 0)
{
lean_object* v_unused_5381_; lean_object* v_unused_5382_; lean_object* v_unused_5383_; 
v_unused_5381_ = lean_ctor_get(v_snd_5187_, 2);
lean_dec(v_unused_5381_);
v_unused_5382_ = lean_ctor_get(v_snd_5187_, 1);
lean_dec(v_unused_5382_);
v_unused_5383_ = lean_ctor_get(v_snd_5187_, 0);
lean_dec(v_unused_5383_);
v___x_5230_ = v_snd_5187_;
v_isShared_5231_ = v_isSharedCheck_5380_;
goto v_resetjp_5229_;
}
else
{
lean_dec(v_snd_5187_);
v___x_5230_ = lean_box(0);
v_isShared_5231_ = v_isSharedCheck_5380_;
goto v_resetjp_5229_;
}
v_resetjp_5229_:
{
lean_object* v_array_5232_; lean_object* v_start_5233_; lean_object* v_stop_5234_; lean_object* v___x_5235_; lean_object* v___x_5236_; lean_object* v___x_5237_; lean_object* v___x_5239_; 
v_array_5232_ = lean_ctor_get(v_fst_5204_, 0);
v_start_5233_ = lean_ctor_get(v_fst_5204_, 1);
v_stop_5234_ = lean_ctor_get(v_fst_5204_, 2);
v___x_5235_ = lean_array_fget(v_array_5208_, v_start_5209_);
v___x_5236_ = lean_unsigned_to_nat(1u);
v___x_5237_ = lean_nat_add(v_start_5209_, v___x_5236_);
lean_dec(v_start_5209_);
if (v_isShared_5231_ == 0)
{
lean_ctor_set(v___x_5230_, 1, v___x_5237_);
v___x_5239_ = v___x_5230_;
goto v_reusejp_5238_;
}
else
{
lean_object* v_reuseFailAlloc_5379_; 
v_reuseFailAlloc_5379_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5379_, 0, v_array_5208_);
lean_ctor_set(v_reuseFailAlloc_5379_, 1, v___x_5237_);
lean_ctor_set(v_reuseFailAlloc_5379_, 2, v_stop_5210_);
v___x_5239_ = v_reuseFailAlloc_5379_;
goto v_reusejp_5238_;
}
v_reusejp_5238_:
{
uint8_t v___x_5240_; 
v___x_5240_ = lean_nat_dec_lt(v_start_5233_, v_stop_5234_);
if (v___x_5240_ == 0)
{
lean_object* v___x_5242_; 
lean_dec(v___x_5235_);
if (v_isShared_5207_ == 0)
{
lean_ctor_set(v___x_5206_, 1, v___x_5239_);
v___x_5242_ = v___x_5206_;
goto v_reusejp_5241_;
}
else
{
lean_object* v_reuseFailAlloc_5257_; 
v_reuseFailAlloc_5257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5257_, 0, v_fst_5204_);
lean_ctor_set(v_reuseFailAlloc_5257_, 1, v___x_5239_);
v___x_5242_ = v_reuseFailAlloc_5257_;
goto v_reusejp_5241_;
}
v_reusejp_5241_:
{
lean_object* v___x_5244_; 
if (v_isShared_5203_ == 0)
{
lean_ctor_set(v___x_5202_, 1, v___x_5242_);
v___x_5244_ = v___x_5202_;
goto v_reusejp_5243_;
}
else
{
lean_object* v_reuseFailAlloc_5256_; 
v_reuseFailAlloc_5256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5256_, 0, v_fst_5200_);
lean_ctor_set(v_reuseFailAlloc_5256_, 1, v___x_5242_);
v___x_5244_ = v_reuseFailAlloc_5256_;
goto v_reusejp_5243_;
}
v_reusejp_5243_:
{
lean_object* v___x_5246_; 
if (v_isShared_5199_ == 0)
{
lean_ctor_set(v___x_5198_, 1, v___x_5244_);
v___x_5246_ = v___x_5198_;
goto v_reusejp_5245_;
}
else
{
lean_object* v_reuseFailAlloc_5255_; 
v_reuseFailAlloc_5255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5255_, 0, v_fst_5196_);
lean_ctor_set(v_reuseFailAlloc_5255_, 1, v___x_5244_);
v___x_5246_ = v_reuseFailAlloc_5255_;
goto v_reusejp_5245_;
}
v_reusejp_5245_:
{
lean_object* v___x_5248_; 
if (v_isShared_5195_ == 0)
{
lean_ctor_set(v___x_5194_, 1, v___x_5246_);
v___x_5248_ = v___x_5194_;
goto v_reusejp_5247_;
}
else
{
lean_object* v_reuseFailAlloc_5254_; 
v_reuseFailAlloc_5254_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5254_, 0, v_fst_5192_);
lean_ctor_set(v_reuseFailAlloc_5254_, 1, v___x_5246_);
v___x_5248_ = v_reuseFailAlloc_5254_;
goto v_reusejp_5247_;
}
v_reusejp_5247_:
{
lean_object* v___x_5250_; 
if (v_isShared_5191_ == 0)
{
lean_ctor_set(v___x_5190_, 1, v___x_5248_);
v___x_5250_ = v___x_5190_;
goto v_reusejp_5249_;
}
else
{
lean_object* v_reuseFailAlloc_5253_; 
v_reuseFailAlloc_5253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5253_, 0, v_fst_5188_);
lean_ctor_set(v_reuseFailAlloc_5253_, 1, v___x_5248_);
v___x_5250_ = v_reuseFailAlloc_5253_;
goto v_reusejp_5249_;
}
v_reusejp_5249_:
{
lean_object* v___x_5251_; lean_object* v___f_5252_; 
v___x_5251_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5251_, 0, v___x_5250_);
v___f_5252_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_5252_, 0, v___x_5251_);
v___y_5169_ = v___f_5252_;
goto v___jp_5168_;
}
}
}
}
}
}
else
{
lean_object* v___x_5259_; uint8_t v_isShared_5260_; uint8_t v_isSharedCheck_5375_; 
lean_inc(v_stop_5234_);
lean_inc(v_start_5233_);
lean_inc_ref(v_array_5232_);
v_isSharedCheck_5375_ = !lean_is_exclusive(v_fst_5204_);
if (v_isSharedCheck_5375_ == 0)
{
lean_object* v_unused_5376_; lean_object* v_unused_5377_; lean_object* v_unused_5378_; 
v_unused_5376_ = lean_ctor_get(v_fst_5204_, 2);
lean_dec(v_unused_5376_);
v_unused_5377_ = lean_ctor_get(v_fst_5204_, 1);
lean_dec(v_unused_5377_);
v_unused_5378_ = lean_ctor_get(v_fst_5204_, 0);
lean_dec(v_unused_5378_);
v___x_5259_ = v_fst_5204_;
v_isShared_5260_ = v_isSharedCheck_5375_;
goto v_resetjp_5258_;
}
else
{
lean_dec(v_fst_5204_);
v___x_5259_ = lean_box(0);
v_isShared_5260_ = v_isSharedCheck_5375_;
goto v_resetjp_5258_;
}
v_resetjp_5258_:
{
lean_object* v_array_5261_; lean_object* v_start_5262_; lean_object* v_stop_5263_; lean_object* v___x_5264_; lean_object* v___x_5265_; lean_object* v___x_5267_; 
v_array_5261_ = lean_ctor_get(v_fst_5200_, 0);
v_start_5262_ = lean_ctor_get(v_fst_5200_, 1);
v_stop_5263_ = lean_ctor_get(v_fst_5200_, 2);
v___x_5264_ = lean_array_fget(v_array_5232_, v_start_5233_);
v___x_5265_ = lean_nat_add(v_start_5233_, v___x_5236_);
lean_dec(v_start_5233_);
if (v_isShared_5260_ == 0)
{
lean_ctor_set(v___x_5259_, 1, v___x_5265_);
v___x_5267_ = v___x_5259_;
goto v_reusejp_5266_;
}
else
{
lean_object* v_reuseFailAlloc_5374_; 
v_reuseFailAlloc_5374_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5374_, 0, v_array_5232_);
lean_ctor_set(v_reuseFailAlloc_5374_, 1, v___x_5265_);
lean_ctor_set(v_reuseFailAlloc_5374_, 2, v_stop_5234_);
v___x_5267_ = v_reuseFailAlloc_5374_;
goto v_reusejp_5266_;
}
v_reusejp_5266_:
{
uint8_t v___x_5268_; 
v___x_5268_ = lean_nat_dec_lt(v_start_5262_, v_stop_5263_);
if (v___x_5268_ == 0)
{
lean_object* v___x_5270_; 
lean_dec(v___x_5264_);
lean_dec(v___x_5235_);
if (v_isShared_5207_ == 0)
{
lean_ctor_set(v___x_5206_, 1, v___x_5239_);
lean_ctor_set(v___x_5206_, 0, v___x_5267_);
v___x_5270_ = v___x_5206_;
goto v_reusejp_5269_;
}
else
{
lean_object* v_reuseFailAlloc_5285_; 
v_reuseFailAlloc_5285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5285_, 0, v___x_5267_);
lean_ctor_set(v_reuseFailAlloc_5285_, 1, v___x_5239_);
v___x_5270_ = v_reuseFailAlloc_5285_;
goto v_reusejp_5269_;
}
v_reusejp_5269_:
{
lean_object* v___x_5272_; 
if (v_isShared_5203_ == 0)
{
lean_ctor_set(v___x_5202_, 1, v___x_5270_);
v___x_5272_ = v___x_5202_;
goto v_reusejp_5271_;
}
else
{
lean_object* v_reuseFailAlloc_5284_; 
v_reuseFailAlloc_5284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5284_, 0, v_fst_5200_);
lean_ctor_set(v_reuseFailAlloc_5284_, 1, v___x_5270_);
v___x_5272_ = v_reuseFailAlloc_5284_;
goto v_reusejp_5271_;
}
v_reusejp_5271_:
{
lean_object* v___x_5274_; 
if (v_isShared_5199_ == 0)
{
lean_ctor_set(v___x_5198_, 1, v___x_5272_);
v___x_5274_ = v___x_5198_;
goto v_reusejp_5273_;
}
else
{
lean_object* v_reuseFailAlloc_5283_; 
v_reuseFailAlloc_5283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5283_, 0, v_fst_5196_);
lean_ctor_set(v_reuseFailAlloc_5283_, 1, v___x_5272_);
v___x_5274_ = v_reuseFailAlloc_5283_;
goto v_reusejp_5273_;
}
v_reusejp_5273_:
{
lean_object* v___x_5276_; 
if (v_isShared_5195_ == 0)
{
lean_ctor_set(v___x_5194_, 1, v___x_5274_);
v___x_5276_ = v___x_5194_;
goto v_reusejp_5275_;
}
else
{
lean_object* v_reuseFailAlloc_5282_; 
v_reuseFailAlloc_5282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5282_, 0, v_fst_5192_);
lean_ctor_set(v_reuseFailAlloc_5282_, 1, v___x_5274_);
v___x_5276_ = v_reuseFailAlloc_5282_;
goto v_reusejp_5275_;
}
v_reusejp_5275_:
{
lean_object* v___x_5278_; 
if (v_isShared_5191_ == 0)
{
lean_ctor_set(v___x_5190_, 1, v___x_5276_);
v___x_5278_ = v___x_5190_;
goto v_reusejp_5277_;
}
else
{
lean_object* v_reuseFailAlloc_5281_; 
v_reuseFailAlloc_5281_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5281_, 0, v_fst_5188_);
lean_ctor_set(v_reuseFailAlloc_5281_, 1, v___x_5276_);
v___x_5278_ = v_reuseFailAlloc_5281_;
goto v_reusejp_5277_;
}
v_reusejp_5277_:
{
lean_object* v___x_5279_; lean_object* v___f_5280_; 
v___x_5279_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5279_, 0, v___x_5278_);
v___f_5280_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_5280_, 0, v___x_5279_);
v___y_5169_ = v___f_5280_;
goto v___jp_5168_;
}
}
}
}
}
}
else
{
lean_object* v___x_5287_; uint8_t v_isShared_5288_; uint8_t v_isSharedCheck_5370_; 
lean_inc(v_stop_5263_);
lean_inc(v_start_5262_);
lean_inc_ref(v_array_5261_);
v_isSharedCheck_5370_ = !lean_is_exclusive(v_fst_5200_);
if (v_isSharedCheck_5370_ == 0)
{
lean_object* v_unused_5371_; lean_object* v_unused_5372_; lean_object* v_unused_5373_; 
v_unused_5371_ = lean_ctor_get(v_fst_5200_, 2);
lean_dec(v_unused_5371_);
v_unused_5372_ = lean_ctor_get(v_fst_5200_, 1);
lean_dec(v_unused_5372_);
v_unused_5373_ = lean_ctor_get(v_fst_5200_, 0);
lean_dec(v_unused_5373_);
v___x_5287_ = v_fst_5200_;
v_isShared_5288_ = v_isSharedCheck_5370_;
goto v_resetjp_5286_;
}
else
{
lean_dec(v_fst_5200_);
v___x_5287_ = lean_box(0);
v_isShared_5288_ = v_isSharedCheck_5370_;
goto v_resetjp_5286_;
}
v_resetjp_5286_:
{
lean_object* v_array_5289_; lean_object* v_start_5290_; lean_object* v_stop_5291_; lean_object* v___x_5292_; lean_object* v___x_5293_; lean_object* v___x_5295_; 
v_array_5289_ = lean_ctor_get(v_fst_5196_, 0);
v_start_5290_ = lean_ctor_get(v_fst_5196_, 1);
v_stop_5291_ = lean_ctor_get(v_fst_5196_, 2);
v___x_5292_ = lean_array_fget(v_array_5261_, v_start_5262_);
v___x_5293_ = lean_nat_add(v_start_5262_, v___x_5236_);
lean_dec(v_start_5262_);
if (v_isShared_5288_ == 0)
{
lean_ctor_set(v___x_5287_, 1, v___x_5293_);
v___x_5295_ = v___x_5287_;
goto v_reusejp_5294_;
}
else
{
lean_object* v_reuseFailAlloc_5369_; 
v_reuseFailAlloc_5369_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5369_, 0, v_array_5261_);
lean_ctor_set(v_reuseFailAlloc_5369_, 1, v___x_5293_);
lean_ctor_set(v_reuseFailAlloc_5369_, 2, v_stop_5263_);
v___x_5295_ = v_reuseFailAlloc_5369_;
goto v_reusejp_5294_;
}
v_reusejp_5294_:
{
uint8_t v___x_5296_; 
v___x_5296_ = lean_nat_dec_lt(v_start_5290_, v_stop_5291_);
if (v___x_5296_ == 0)
{
lean_object* v___x_5298_; 
lean_dec(v___x_5292_);
lean_dec(v___x_5264_);
lean_dec(v___x_5235_);
if (v_isShared_5207_ == 0)
{
lean_ctor_set(v___x_5206_, 1, v___x_5239_);
lean_ctor_set(v___x_5206_, 0, v___x_5267_);
v___x_5298_ = v___x_5206_;
goto v_reusejp_5297_;
}
else
{
lean_object* v_reuseFailAlloc_5313_; 
v_reuseFailAlloc_5313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5313_, 0, v___x_5267_);
lean_ctor_set(v_reuseFailAlloc_5313_, 1, v___x_5239_);
v___x_5298_ = v_reuseFailAlloc_5313_;
goto v_reusejp_5297_;
}
v_reusejp_5297_:
{
lean_object* v___x_5300_; 
if (v_isShared_5203_ == 0)
{
lean_ctor_set(v___x_5202_, 1, v___x_5298_);
lean_ctor_set(v___x_5202_, 0, v___x_5295_);
v___x_5300_ = v___x_5202_;
goto v_reusejp_5299_;
}
else
{
lean_object* v_reuseFailAlloc_5312_; 
v_reuseFailAlloc_5312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5312_, 0, v___x_5295_);
lean_ctor_set(v_reuseFailAlloc_5312_, 1, v___x_5298_);
v___x_5300_ = v_reuseFailAlloc_5312_;
goto v_reusejp_5299_;
}
v_reusejp_5299_:
{
lean_object* v___x_5302_; 
if (v_isShared_5199_ == 0)
{
lean_ctor_set(v___x_5198_, 1, v___x_5300_);
v___x_5302_ = v___x_5198_;
goto v_reusejp_5301_;
}
else
{
lean_object* v_reuseFailAlloc_5311_; 
v_reuseFailAlloc_5311_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5311_, 0, v_fst_5196_);
lean_ctor_set(v_reuseFailAlloc_5311_, 1, v___x_5300_);
v___x_5302_ = v_reuseFailAlloc_5311_;
goto v_reusejp_5301_;
}
v_reusejp_5301_:
{
lean_object* v___x_5304_; 
if (v_isShared_5195_ == 0)
{
lean_ctor_set(v___x_5194_, 1, v___x_5302_);
v___x_5304_ = v___x_5194_;
goto v_reusejp_5303_;
}
else
{
lean_object* v_reuseFailAlloc_5310_; 
v_reuseFailAlloc_5310_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5310_, 0, v_fst_5192_);
lean_ctor_set(v_reuseFailAlloc_5310_, 1, v___x_5302_);
v___x_5304_ = v_reuseFailAlloc_5310_;
goto v_reusejp_5303_;
}
v_reusejp_5303_:
{
lean_object* v___x_5306_; 
if (v_isShared_5191_ == 0)
{
lean_ctor_set(v___x_5190_, 1, v___x_5304_);
v___x_5306_ = v___x_5190_;
goto v_reusejp_5305_;
}
else
{
lean_object* v_reuseFailAlloc_5309_; 
v_reuseFailAlloc_5309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5309_, 0, v_fst_5188_);
lean_ctor_set(v_reuseFailAlloc_5309_, 1, v___x_5304_);
v___x_5306_ = v_reuseFailAlloc_5309_;
goto v_reusejp_5305_;
}
v_reusejp_5305_:
{
lean_object* v___x_5307_; lean_object* v___f_5308_; 
v___x_5307_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5307_, 0, v___x_5306_);
v___f_5308_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_5308_, 0, v___x_5307_);
v___y_5169_ = v___f_5308_;
goto v___jp_5168_;
}
}
}
}
}
}
else
{
lean_object* v___x_5315_; uint8_t v_isShared_5316_; uint8_t v_isSharedCheck_5365_; 
lean_inc(v_stop_5291_);
lean_inc(v_start_5290_);
lean_inc_ref(v_array_5289_);
v_isSharedCheck_5365_ = !lean_is_exclusive(v_fst_5196_);
if (v_isSharedCheck_5365_ == 0)
{
lean_object* v_unused_5366_; lean_object* v_unused_5367_; lean_object* v_unused_5368_; 
v_unused_5366_ = lean_ctor_get(v_fst_5196_, 2);
lean_dec(v_unused_5366_);
v_unused_5367_ = lean_ctor_get(v_fst_5196_, 1);
lean_dec(v_unused_5367_);
v_unused_5368_ = lean_ctor_get(v_fst_5196_, 0);
lean_dec(v_unused_5368_);
v___x_5315_ = v_fst_5196_;
v_isShared_5316_ = v_isSharedCheck_5365_;
goto v_resetjp_5314_;
}
else
{
lean_dec(v_fst_5196_);
v___x_5315_ = lean_box(0);
v_isShared_5316_ = v_isSharedCheck_5365_;
goto v_resetjp_5314_;
}
v_resetjp_5314_:
{
lean_object* v_array_5317_; lean_object* v_start_5318_; lean_object* v_stop_5319_; lean_object* v___x_5320_; lean_object* v___x_5321_; lean_object* v___x_5323_; 
v_array_5317_ = lean_ctor_get(v_fst_5192_, 0);
v_start_5318_ = lean_ctor_get(v_fst_5192_, 1);
v_stop_5319_ = lean_ctor_get(v_fst_5192_, 2);
v___x_5320_ = lean_array_fget(v_array_5289_, v_start_5290_);
v___x_5321_ = lean_nat_add(v_start_5290_, v___x_5236_);
lean_dec(v_start_5290_);
if (v_isShared_5316_ == 0)
{
lean_ctor_set(v___x_5315_, 1, v___x_5321_);
v___x_5323_ = v___x_5315_;
goto v_reusejp_5322_;
}
else
{
lean_object* v_reuseFailAlloc_5364_; 
v_reuseFailAlloc_5364_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5364_, 0, v_array_5289_);
lean_ctor_set(v_reuseFailAlloc_5364_, 1, v___x_5321_);
lean_ctor_set(v_reuseFailAlloc_5364_, 2, v_stop_5291_);
v___x_5323_ = v_reuseFailAlloc_5364_;
goto v_reusejp_5322_;
}
v_reusejp_5322_:
{
uint8_t v___x_5324_; 
v___x_5324_ = lean_nat_dec_lt(v_start_5318_, v_stop_5319_);
if (v___x_5324_ == 0)
{
lean_object* v___x_5326_; 
lean_dec(v___x_5320_);
lean_dec(v___x_5292_);
lean_dec(v___x_5264_);
lean_dec(v___x_5235_);
if (v_isShared_5207_ == 0)
{
lean_ctor_set(v___x_5206_, 1, v___x_5239_);
lean_ctor_set(v___x_5206_, 0, v___x_5267_);
v___x_5326_ = v___x_5206_;
goto v_reusejp_5325_;
}
else
{
lean_object* v_reuseFailAlloc_5341_; 
v_reuseFailAlloc_5341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5341_, 0, v___x_5267_);
lean_ctor_set(v_reuseFailAlloc_5341_, 1, v___x_5239_);
v___x_5326_ = v_reuseFailAlloc_5341_;
goto v_reusejp_5325_;
}
v_reusejp_5325_:
{
lean_object* v___x_5328_; 
if (v_isShared_5203_ == 0)
{
lean_ctor_set(v___x_5202_, 1, v___x_5326_);
lean_ctor_set(v___x_5202_, 0, v___x_5295_);
v___x_5328_ = v___x_5202_;
goto v_reusejp_5327_;
}
else
{
lean_object* v_reuseFailAlloc_5340_; 
v_reuseFailAlloc_5340_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5340_, 0, v___x_5295_);
lean_ctor_set(v_reuseFailAlloc_5340_, 1, v___x_5326_);
v___x_5328_ = v_reuseFailAlloc_5340_;
goto v_reusejp_5327_;
}
v_reusejp_5327_:
{
lean_object* v___x_5330_; 
if (v_isShared_5199_ == 0)
{
lean_ctor_set(v___x_5198_, 1, v___x_5328_);
lean_ctor_set(v___x_5198_, 0, v___x_5323_);
v___x_5330_ = v___x_5198_;
goto v_reusejp_5329_;
}
else
{
lean_object* v_reuseFailAlloc_5339_; 
v_reuseFailAlloc_5339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5339_, 0, v___x_5323_);
lean_ctor_set(v_reuseFailAlloc_5339_, 1, v___x_5328_);
v___x_5330_ = v_reuseFailAlloc_5339_;
goto v_reusejp_5329_;
}
v_reusejp_5329_:
{
lean_object* v___x_5332_; 
if (v_isShared_5195_ == 0)
{
lean_ctor_set(v___x_5194_, 1, v___x_5330_);
v___x_5332_ = v___x_5194_;
goto v_reusejp_5331_;
}
else
{
lean_object* v_reuseFailAlloc_5338_; 
v_reuseFailAlloc_5338_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5338_, 0, v_fst_5192_);
lean_ctor_set(v_reuseFailAlloc_5338_, 1, v___x_5330_);
v___x_5332_ = v_reuseFailAlloc_5338_;
goto v_reusejp_5331_;
}
v_reusejp_5331_:
{
lean_object* v___x_5334_; 
if (v_isShared_5191_ == 0)
{
lean_ctor_set(v___x_5190_, 1, v___x_5332_);
v___x_5334_ = v___x_5190_;
goto v_reusejp_5333_;
}
else
{
lean_object* v_reuseFailAlloc_5337_; 
v_reuseFailAlloc_5337_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5337_, 0, v_fst_5188_);
lean_ctor_set(v_reuseFailAlloc_5337_, 1, v___x_5332_);
v___x_5334_ = v_reuseFailAlloc_5337_;
goto v_reusejp_5333_;
}
v_reusejp_5333_:
{
lean_object* v___x_5335_; lean_object* v___f_5336_; 
v___x_5335_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5335_, 0, v___x_5334_);
v___f_5336_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_5336_, 0, v___x_5335_);
v___y_5169_ = v___f_5336_;
goto v___jp_5168_;
}
}
}
}
}
}
else
{
lean_object* v___x_5343_; uint8_t v_isShared_5344_; uint8_t v_isSharedCheck_5360_; 
lean_inc(v_stop_5319_);
lean_inc(v_start_5318_);
lean_inc_ref(v_array_5317_);
lean_del_object(v___x_5206_);
lean_del_object(v___x_5202_);
lean_del_object(v___x_5198_);
lean_del_object(v___x_5194_);
lean_del_object(v___x_5190_);
v_isSharedCheck_5360_ = !lean_is_exclusive(v_fst_5192_);
if (v_isSharedCheck_5360_ == 0)
{
lean_object* v_unused_5361_; lean_object* v_unused_5362_; lean_object* v_unused_5363_; 
v_unused_5361_ = lean_ctor_get(v_fst_5192_, 2);
lean_dec(v_unused_5361_);
v_unused_5362_ = lean_ctor_get(v_fst_5192_, 1);
lean_dec(v_unused_5362_);
v_unused_5363_ = lean_ctor_get(v_fst_5192_, 0);
lean_dec(v_unused_5363_);
v___x_5343_ = v_fst_5192_;
v_isShared_5344_ = v_isSharedCheck_5360_;
goto v_resetjp_5342_;
}
else
{
lean_dec(v_fst_5192_);
v___x_5343_ = lean_box(0);
v_isShared_5344_ = v_isSharedCheck_5360_;
goto v_resetjp_5342_;
}
v_resetjp_5342_:
{
lean_object* v_numOverlaps_5345_; lean_object* v___x_5346_; uint8_t v___x_5347_; 
v_numOverlaps_5345_ = lean_ctor_get(v___x_5320_, 1);
v___x_5346_ = lean_unsigned_to_nat(0u);
v___x_5347_ = lean_nat_dec_eq(v_numOverlaps_5345_, v___x_5346_);
if (v___x_5347_ == 0)
{
lean_object* v___x_5348_; lean_object* v___x_5349_; 
lean_del_object(v___x_5343_);
lean_dec_ref(v___x_5323_);
lean_dec(v___x_5320_);
lean_dec(v_stop_5319_);
lean_dec(v_start_5318_);
lean_dec_ref(v_array_5317_);
lean_dec_ref(v___x_5295_);
lean_dec(v___x_5292_);
lean_dec_ref(v___x_5267_);
lean_dec(v___x_5264_);
lean_dec_ref(v___x_5239_);
lean_dec(v___x_5235_);
lean_dec(v_fst_5188_);
v___x_5348_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__46___closed__1, &l_Lean_Meta_MatcherApp_transform___redArg___lam__46___closed__1_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__46___closed__1);
v___x_5349_ = lean_alloc_closure((void*)(l_panic___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__13___boxed), 6, 1);
lean_closure_set(v___x_5349_, 0, v___x_5348_);
v___y_5169_ = v___x_5349_;
goto v___jp_5168_;
}
else
{
uint8_t v___x_5350_; lean_object* v___x_5351_; lean_object* v___x_5352_; lean_object* v___x_5353_; lean_object* v___f_5354_; lean_object* v___x_5355_; lean_object* v___x_5357_; 
v___x_5350_ = 0;
v___x_5351_ = lean_array_fget_borrowed(v_array_5317_, v_start_5318_);
v___x_5352_ = lean_box(v___x_5350_);
v___x_5353_ = lean_box(v_useSplitter_5158_);
lean_inc(v_numDiscrEqs_5160_);
lean_inc(v_extraEqualities_5159_);
lean_inc(v___x_5351_);
lean_inc(v_a_5161_);
lean_inc_ref(v_onAlt_5157_);
v___f_5354_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__3___boxed), 17, 10);
lean_closure_set(v___f_5354_, 0, v___x_5292_);
lean_closure_set(v___f_5354_, 1, v_onAlt_5157_);
lean_closure_set(v___f_5354_, 2, v_a_5161_);
lean_closure_set(v___f_5354_, 3, v___x_5352_);
lean_closure_set(v___f_5354_, 4, v___x_5353_);
lean_closure_set(v___f_5354_, 5, v___x_5351_);
lean_closure_set(v___f_5354_, 6, v_extraEqualities_5159_);
lean_closure_set(v___f_5354_, 7, v_numDiscrEqs_5160_);
lean_closure_set(v___f_5354_, 8, v___x_5235_);
lean_closure_set(v___f_5354_, 9, v___x_5236_);
v___x_5355_ = lean_nat_add(v_start_5318_, v___x_5236_);
lean_dec(v_start_5318_);
if (v_isShared_5344_ == 0)
{
lean_ctor_set(v___x_5343_, 1, v___x_5355_);
v___x_5357_ = v___x_5343_;
goto v_reusejp_5356_;
}
else
{
lean_object* v_reuseFailAlloc_5359_; 
v_reuseFailAlloc_5359_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5359_, 0, v_array_5317_);
lean_ctor_set(v_reuseFailAlloc_5359_, 1, v___x_5355_);
lean_ctor_set(v_reuseFailAlloc_5359_, 2, v_stop_5319_);
v___x_5357_ = v_reuseFailAlloc_5359_;
goto v_reusejp_5356_;
}
v_reusejp_5356_:
{
lean_object* v___f_5358_; 
v___f_5358_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___lam__4___boxed), 14, 9);
lean_closure_set(v___f_5358_, 0, v___x_5264_);
lean_closure_set(v___f_5358_, 1, v___x_5320_);
lean_closure_set(v___f_5358_, 2, v___f_5354_);
lean_closure_set(v___f_5358_, 3, v_fst_5188_);
lean_closure_set(v___f_5358_, 4, v___x_5267_);
lean_closure_set(v___f_5358_, 5, v___x_5239_);
lean_closure_set(v___f_5358_, 6, v___x_5295_);
lean_closure_set(v___f_5358_, 7, v___x_5323_);
lean_closure_set(v___f_5358_, 8, v___x_5357_);
v___y_5169_ = v___f_5358_;
goto v___jp_5168_;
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
}
}
v___jp_5168_:
{
lean_object* v___x_5170_; 
lean_inc(v___y_5166_);
lean_inc_ref(v___y_5165_);
lean_inc(v___y_5164_);
lean_inc_ref(v___y_5163_);
v___x_5170_ = lean_apply_5(v___y_5169_, v___y_5163_, v___y_5164_, v___y_5165_, v___y_5166_, lean_box(0));
if (lean_ptr_tag(v___x_5170_) == 0)
{
lean_object* v_a_5171_; 
v_a_5171_ = lean_ctor_get(v___x_5170_, 0);
lean_inc(v_a_5171_);
lean_dec_ref_known(v___x_5170_, 1);
if (lean_obj_tag(v_a_5171_) == 0)
{
lean_object* v_a_5172_; uint8_t v_tag_5173_; 
lean_dec(v_a_5161_);
lean_dec(v_numDiscrEqs_5160_);
lean_dec(v_extraEqualities_5159_);
lean_dec_ref(v_onAlt_5157_);
v_a_5172_ = lean_ctor_get(v_a_5171_, 0);
lean_inc(v_a_5172_);
lean_dec_ref_known(v_a_5171_, 1);
v_tag_5173_ = 0;
struct lean_results_1 _res = {v_a_5172_, v_tag_5173_};
return _res;
}
else
{
lean_object* v_a_5174_; lean_object* v___x_5175_; lean_object* v___x_5176_; 
v_a_5174_ = lean_ctor_get(v_a_5171_, 0);
lean_inc(v_a_5174_);
lean_dec_ref_known(v_a_5171_, 1);
v___x_5175_ = lean_unsigned_to_nat(1u);
v___x_5176_ = lean_nat_add(v_a_5161_, v___x_5175_);
lean_dec(v_a_5161_);
v_a_5161_ = v___x_5176_;
v_b_5162_ = v_a_5174_;
goto _start;
}
}
else
{
lean_object* v_a_5179_; uint8_t v_tag_5180_; 
lean_dec(v_a_5161_);
lean_dec(v_numDiscrEqs_5160_);
lean_dec(v_extraEqualities_5159_);
lean_dec_ref(v_onAlt_5157_);
v_a_5179_ = lean_ctor_get(v___x_5170_, 0);
lean_inc(v_a_5179_);
lean_dec_ref_known(v___x_5170_, 1);
v_tag_5180_ = 1;
struct lean_results_1 _res = {v_a_5179_, v_tag_5180_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg___boxed(lean_object* v_upperBound_5394_, lean_object* v_onAlt_5395_, lean_object* v_useSplitter_5396_, lean_object* v_extraEqualities_5397_, lean_object* v_numDiscrEqs_5398_, lean_object* v_a_5399_, lean_object* v_b_5400_, lean_object* v___y_5401_, lean_object* v___y_5402_, lean_object* v___y_5403_, lean_object* v___y_5404_, lean_object* v___y_5405_){
_start:
{
uint8_t v_useSplitter_boxed_5406_; lean_object* v_res_5407_; 
v_useSplitter_boxed_5406_ = lean_unbox(v_useSplitter_5396_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg(v_upperBound_5394_, v_onAlt_5395_, v_useSplitter_boxed_5406_, v_extraEqualities_5397_, v_numDiscrEqs_5398_, v_a_5399_, v_b_5400_, v___y_5401_, v___y_5402_, v___y_5403_, v___y_5404_);
v_res_5407_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5407_, 0, _res.v0);
}
lean_dec(v___y_5404_);
lean_dec_ref(v___y_5403_);
lean_dec(v___y_5402_);
lean_dec_ref(v___y_5401_);
lean_dec(v_upperBound_5394_);
return v_res_5407_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__8(uint8_t v_addEqualities_5408_, uint8_t v_isCasesOn_5409_, lean_object* v_as_5410_, size_t v_sz_5411_, size_t v_i_5412_, lean_object* v_b_5413_, lean_object* v___y_5414_, lean_object* v___y_5415_, lean_object* v___y_5416_, lean_object* v___y_5417_){
_start:
{
lean_object* v_a_5420_; uint8_t v___x_5425_; 
v___x_5425_ = lean_usize_dec_lt(v_i_5412_, v_sz_5411_);
if (v___x_5425_ == 0)
{
uint8_t v_tag_5426_; 
v_tag_5426_ = 0;
struct lean_results_1 _res = {v_b_5413_, v_tag_5426_};
return _res;
}
else
{
lean_object* v_snd_5427_; lean_object* v_snd_5428_; lean_object* v_snd_5429_; lean_object* v_snd_5430_; lean_object* v_fst_5431_; lean_object* v___x_5433_; uint8_t v_isShared_5434_; uint8_t v_isSharedCheck_5559_; 
v_snd_5427_ = lean_ctor_get(v_b_5413_, 1);
lean_inc(v_snd_5427_);
v_snd_5428_ = lean_ctor_get(v_snd_5427_, 1);
lean_inc(v_snd_5428_);
v_snd_5429_ = lean_ctor_get(v_snd_5428_, 1);
lean_inc(v_snd_5429_);
v_snd_5430_ = lean_ctor_get(v_snd_5429_, 1);
lean_inc(v_snd_5430_);
v_fst_5431_ = lean_ctor_get(v_b_5413_, 0);
v_isSharedCheck_5559_ = !lean_is_exclusive(v_b_5413_);
if (v_isSharedCheck_5559_ == 0)
{
lean_object* v_unused_5560_; 
v_unused_5560_ = lean_ctor_get(v_b_5413_, 1);
lean_dec(v_unused_5560_);
v___x_5433_ = v_b_5413_;
v_isShared_5434_ = v_isSharedCheck_5559_;
goto v_resetjp_5432_;
}
else
{
lean_inc(v_fst_5431_);
lean_dec(v_b_5413_);
v___x_5433_ = lean_box(0);
v_isShared_5434_ = v_isSharedCheck_5559_;
goto v_resetjp_5432_;
}
v_resetjp_5432_:
{
lean_object* v_fst_5435_; lean_object* v___x_5437_; uint8_t v_isShared_5438_; uint8_t v_isSharedCheck_5557_; 
v_fst_5435_ = lean_ctor_get(v_snd_5427_, 0);
v_isSharedCheck_5557_ = !lean_is_exclusive(v_snd_5427_);
if (v_isSharedCheck_5557_ == 0)
{
lean_object* v_unused_5558_; 
v_unused_5558_ = lean_ctor_get(v_snd_5427_, 1);
lean_dec(v_unused_5558_);
v___x_5437_ = v_snd_5427_;
v_isShared_5438_ = v_isSharedCheck_5557_;
goto v_resetjp_5436_;
}
else
{
lean_inc(v_fst_5435_);
lean_dec(v_snd_5427_);
v___x_5437_ = lean_box(0);
v_isShared_5438_ = v_isSharedCheck_5557_;
goto v_resetjp_5436_;
}
v_resetjp_5436_:
{
lean_object* v_fst_5439_; lean_object* v___x_5441_; uint8_t v_isShared_5442_; uint8_t v_isSharedCheck_5555_; 
v_fst_5439_ = lean_ctor_get(v_snd_5428_, 0);
v_isSharedCheck_5555_ = !lean_is_exclusive(v_snd_5428_);
if (v_isSharedCheck_5555_ == 0)
{
lean_object* v_unused_5556_; 
v_unused_5556_ = lean_ctor_get(v_snd_5428_, 1);
lean_dec(v_unused_5556_);
v___x_5441_ = v_snd_5428_;
v_isShared_5442_ = v_isSharedCheck_5555_;
goto v_resetjp_5440_;
}
else
{
lean_inc(v_fst_5439_);
lean_dec(v_snd_5428_);
v___x_5441_ = lean_box(0);
v_isShared_5442_ = v_isSharedCheck_5555_;
goto v_resetjp_5440_;
}
v_resetjp_5440_:
{
lean_object* v_fst_5443_; lean_object* v___x_5445_; uint8_t v_isShared_5446_; uint8_t v_isSharedCheck_5553_; 
v_fst_5443_ = lean_ctor_get(v_snd_5429_, 0);
v_isSharedCheck_5553_ = !lean_is_exclusive(v_snd_5429_);
if (v_isSharedCheck_5553_ == 0)
{
lean_object* v_unused_5554_; 
v_unused_5554_ = lean_ctor_get(v_snd_5429_, 1);
lean_dec(v_unused_5554_);
v___x_5445_ = v_snd_5429_;
v_isShared_5446_ = v_isSharedCheck_5553_;
goto v_resetjp_5444_;
}
else
{
lean_inc(v_fst_5443_);
lean_dec(v_snd_5429_);
v___x_5445_ = lean_box(0);
v_isShared_5446_ = v_isSharedCheck_5553_;
goto v_resetjp_5444_;
}
v_resetjp_5444_:
{
lean_object* v_array_5447_; lean_object* v_start_5448_; lean_object* v_stop_5449_; uint8_t v___x_5450_; 
v_array_5447_ = lean_ctor_get(v_snd_5430_, 0);
v_start_5448_ = lean_ctor_get(v_snd_5430_, 1);
v_stop_5449_ = lean_ctor_get(v_snd_5430_, 2);
v___x_5450_ = lean_nat_dec_lt(v_start_5448_, v_stop_5449_);
if (v___x_5450_ == 0)
{
lean_object* v___x_5452_; 
if (v_isShared_5446_ == 0)
{
v___x_5452_ = v___x_5445_;
goto v_reusejp_5451_;
}
else
{
lean_object* v_reuseFailAlloc_5463_; 
v_reuseFailAlloc_5463_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5463_, 0, v_fst_5443_);
lean_ctor_set(v_reuseFailAlloc_5463_, 1, v_snd_5430_);
v___x_5452_ = v_reuseFailAlloc_5463_;
goto v_reusejp_5451_;
}
v_reusejp_5451_:
{
lean_object* v___x_5454_; 
if (v_isShared_5442_ == 0)
{
lean_ctor_set(v___x_5441_, 1, v___x_5452_);
v___x_5454_ = v___x_5441_;
goto v_reusejp_5453_;
}
else
{
lean_object* v_reuseFailAlloc_5462_; 
v_reuseFailAlloc_5462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5462_, 0, v_fst_5439_);
lean_ctor_set(v_reuseFailAlloc_5462_, 1, v___x_5452_);
v___x_5454_ = v_reuseFailAlloc_5462_;
goto v_reusejp_5453_;
}
v_reusejp_5453_:
{
lean_object* v___x_5456_; 
if (v_isShared_5438_ == 0)
{
lean_ctor_set(v___x_5437_, 1, v___x_5454_);
v___x_5456_ = v___x_5437_;
goto v_reusejp_5455_;
}
else
{
lean_object* v_reuseFailAlloc_5461_; 
v_reuseFailAlloc_5461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5461_, 0, v_fst_5435_);
lean_ctor_set(v_reuseFailAlloc_5461_, 1, v___x_5454_);
v___x_5456_ = v_reuseFailAlloc_5461_;
goto v_reusejp_5455_;
}
v_reusejp_5455_:
{
lean_object* v___x_5458_; 
if (v_isShared_5434_ == 0)
{
lean_ctor_set(v___x_5433_, 1, v___x_5456_);
v___x_5458_ = v___x_5433_;
goto v_reusejp_5457_;
}
else
{
lean_object* v_reuseFailAlloc_5460_; 
v_reuseFailAlloc_5460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5460_, 0, v_fst_5431_);
lean_ctor_set(v_reuseFailAlloc_5460_, 1, v___x_5456_);
v___x_5458_ = v_reuseFailAlloc_5460_;
goto v_reusejp_5457_;
}
v_reusejp_5457_:
{
uint8_t v_tag_5459_; 
v_tag_5459_ = 0;
struct lean_results_1 _res = {v___x_5458_, v_tag_5459_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_5465_; uint8_t v_isShared_5466_; uint8_t v_isSharedCheck_5549_; 
lean_inc(v_stop_5449_);
lean_inc(v_start_5448_);
lean_inc_ref(v_array_5447_);
v_isSharedCheck_5549_ = !lean_is_exclusive(v_snd_5430_);
if (v_isSharedCheck_5549_ == 0)
{
lean_object* v_unused_5550_; lean_object* v_unused_5551_; lean_object* v_unused_5552_; 
v_unused_5550_ = lean_ctor_get(v_snd_5430_, 2);
lean_dec(v_unused_5550_);
v_unused_5551_ = lean_ctor_get(v_snd_5430_, 1);
lean_dec(v_unused_5551_);
v_unused_5552_ = lean_ctor_get(v_snd_5430_, 0);
lean_dec(v_unused_5552_);
v___x_5465_ = v_snd_5430_;
v_isShared_5466_ = v_isSharedCheck_5549_;
goto v_resetjp_5464_;
}
else
{
lean_dec(v_snd_5430_);
v___x_5465_ = lean_box(0);
v_isShared_5466_ = v_isSharedCheck_5549_;
goto v_resetjp_5464_;
}
v_resetjp_5464_:
{
lean_object* v_array_5467_; lean_object* v_start_5468_; lean_object* v_stop_5469_; lean_object* v___x_5470_; lean_object* v___x_5471_; lean_object* v___x_5472_; lean_object* v___x_5474_; 
v_array_5467_ = lean_ctor_get(v_fst_5443_, 0);
v_start_5468_ = lean_ctor_get(v_fst_5443_, 1);
v_stop_5469_ = lean_ctor_get(v_fst_5443_, 2);
v___x_5470_ = lean_array_fget(v_array_5447_, v_start_5448_);
v___x_5471_ = lean_unsigned_to_nat(1u);
v___x_5472_ = lean_nat_add(v_start_5448_, v___x_5471_);
lean_dec(v_start_5448_);
if (v_isShared_5466_ == 0)
{
lean_ctor_set(v___x_5465_, 1, v___x_5472_);
v___x_5474_ = v___x_5465_;
goto v_reusejp_5473_;
}
else
{
lean_object* v_reuseFailAlloc_5548_; 
v_reuseFailAlloc_5548_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5548_, 0, v_array_5447_);
lean_ctor_set(v_reuseFailAlloc_5548_, 1, v___x_5472_);
lean_ctor_set(v_reuseFailAlloc_5548_, 2, v_stop_5449_);
v___x_5474_ = v_reuseFailAlloc_5548_;
goto v_reusejp_5473_;
}
v_reusejp_5473_:
{
uint8_t v___x_5475_; 
v___x_5475_ = lean_nat_dec_lt(v_start_5468_, v_stop_5469_);
if (v___x_5475_ == 0)
{
lean_object* v___x_5477_; 
lean_dec(v___x_5470_);
if (v_isShared_5446_ == 0)
{
lean_ctor_set(v___x_5445_, 1, v___x_5474_);
v___x_5477_ = v___x_5445_;
goto v_reusejp_5476_;
}
else
{
lean_object* v_reuseFailAlloc_5488_; 
v_reuseFailAlloc_5488_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5488_, 0, v_fst_5443_);
lean_ctor_set(v_reuseFailAlloc_5488_, 1, v___x_5474_);
v___x_5477_ = v_reuseFailAlloc_5488_;
goto v_reusejp_5476_;
}
v_reusejp_5476_:
{
lean_object* v___x_5479_; 
if (v_isShared_5442_ == 0)
{
lean_ctor_set(v___x_5441_, 1, v___x_5477_);
v___x_5479_ = v___x_5441_;
goto v_reusejp_5478_;
}
else
{
lean_object* v_reuseFailAlloc_5487_; 
v_reuseFailAlloc_5487_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5487_, 0, v_fst_5439_);
lean_ctor_set(v_reuseFailAlloc_5487_, 1, v___x_5477_);
v___x_5479_ = v_reuseFailAlloc_5487_;
goto v_reusejp_5478_;
}
v_reusejp_5478_:
{
lean_object* v___x_5481_; 
if (v_isShared_5438_ == 0)
{
lean_ctor_set(v___x_5437_, 1, v___x_5479_);
v___x_5481_ = v___x_5437_;
goto v_reusejp_5480_;
}
else
{
lean_object* v_reuseFailAlloc_5486_; 
v_reuseFailAlloc_5486_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5486_, 0, v_fst_5435_);
lean_ctor_set(v_reuseFailAlloc_5486_, 1, v___x_5479_);
v___x_5481_ = v_reuseFailAlloc_5486_;
goto v_reusejp_5480_;
}
v_reusejp_5480_:
{
lean_object* v___x_5483_; 
if (v_isShared_5434_ == 0)
{
lean_ctor_set(v___x_5433_, 1, v___x_5481_);
v___x_5483_ = v___x_5433_;
goto v_reusejp_5482_;
}
else
{
lean_object* v_reuseFailAlloc_5485_; 
v_reuseFailAlloc_5485_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5485_, 0, v_fst_5431_);
lean_ctor_set(v_reuseFailAlloc_5485_, 1, v___x_5481_);
v___x_5483_ = v_reuseFailAlloc_5485_;
goto v_reusejp_5482_;
}
v_reusejp_5482_:
{
uint8_t v_tag_5484_; 
v_tag_5484_ = 0;
struct lean_results_1 _res = {v___x_5483_, v_tag_5484_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_5490_; uint8_t v_isShared_5491_; uint8_t v_isSharedCheck_5544_; 
lean_inc(v_stop_5469_);
lean_inc(v_start_5468_);
lean_inc_ref(v_array_5467_);
v_isSharedCheck_5544_ = !lean_is_exclusive(v_fst_5443_);
if (v_isSharedCheck_5544_ == 0)
{
lean_object* v_unused_5545_; lean_object* v_unused_5546_; lean_object* v_unused_5547_; 
v_unused_5545_ = lean_ctor_get(v_fst_5443_, 2);
lean_dec(v_unused_5545_);
v_unused_5546_ = lean_ctor_get(v_fst_5443_, 1);
lean_dec(v_unused_5546_);
v_unused_5547_ = lean_ctor_get(v_fst_5443_, 0);
lean_dec(v_unused_5547_);
v___x_5490_ = v_fst_5443_;
v_isShared_5491_ = v_isSharedCheck_5544_;
goto v_resetjp_5489_;
}
else
{
lean_dec(v_fst_5443_);
v___x_5490_ = lean_box(0);
v_isShared_5491_ = v_isSharedCheck_5544_;
goto v_resetjp_5489_;
}
v_resetjp_5489_:
{
lean_object* v___x_5492_; lean_object* v___x_5493_; lean_object* v___x_5495_; 
v___x_5492_ = lean_array_fget(v_array_5467_, v_start_5468_);
v___x_5493_ = lean_nat_add(v_start_5468_, v___x_5471_);
lean_dec(v_start_5468_);
if (v_isShared_5491_ == 0)
{
lean_ctor_set(v___x_5490_, 1, v___x_5493_);
v___x_5495_ = v___x_5490_;
goto v_reusejp_5494_;
}
else
{
lean_object* v_reuseFailAlloc_5543_; 
v_reuseFailAlloc_5543_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5543_, 0, v_array_5467_);
lean_ctor_set(v_reuseFailAlloc_5543_, 1, v___x_5493_);
lean_ctor_set(v_reuseFailAlloc_5543_, 2, v_stop_5469_);
v___x_5495_ = v_reuseFailAlloc_5543_;
goto v_reusejp_5494_;
}
v_reusejp_5494_:
{
if (v_addEqualities_5408_ == 0)
{
lean_dec(v___x_5492_);
goto v___jp_5496_;
}
else
{
if (!lean_is_scalar(v___x_5470_))
{
lean_dec(v___x_5492_);
goto v___jp_5496_;
}
else
{
lean_object* v_a_5512_; lean_object* v___y_5513_; uint8_t v___y_5514_; 
lean_del_object(v___x_5445_);
lean_del_object(v___x_5441_);
lean_del_object(v___x_5437_);
lean_del_object(v___x_5433_);
v_a_5512_ = lean_array_uget_borrowed(v_as_5410_, v_i_5412_);
lean_inc(v_a_5512_);
{
struct lean_results_1 _res = l_Lean_Meta_isProof(v_a_5512_, v___y_5414_, v___y_5415_, v___y_5416_, v___y_5417_);
v___y_5513_ = _res.v0;
v___y_5514_ = _res.v1;
}
if (v___y_5514_ == 0)
{
if (v_isCasesOn_5409_ == 0)
{
goto v___jp_5532_;
}
else
{
uint8_t v___x_5541_; 
v___x_5541_ = l_Lean_Expr_isFVar(v___x_5492_);
if (v___x_5541_ == 0)
{
goto v___jp_5532_;
}
else
{
lean_dec(v___y_5513_);
goto v___jp_5515_;
}
}
v___jp_5515_:
{
lean_object* v___y_5516_; uint8_t v___y_5517_; 
lean_inc(v_a_5512_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqHEq(v___x_5492_, v_a_5512_, v___y_5414_, v___y_5415_, v___y_5416_, v___y_5417_);
v___y_5516_ = _res.v0;
v___y_5517_ = _res.v1;
}
if (v___y_5517_ == 0)
{
lean_object* v___y_5518_; uint8_t v___y_5519_; 
lean_inc(v___y_5516_);
{
struct lean_results_1 _res = l_Lean_mkArrow(v___y_5516_, v_fst_5431_, v___y_5416_, v___y_5417_);
v___y_5518_ = _res.v0;
v___y_5519_ = _res.v1;
}
if (v___y_5519_ == 0)
{
uint8_t v___x_5520_; lean_object* v___x_5521_; lean_object* v___x_5522_; lean_object* v___x_5523_; lean_object* v___x_5524_; lean_object* v___x_5525_; lean_object* v___x_5526_; lean_object* v___x_5527_; lean_object* v___x_5528_; lean_object* v___x_5529_; 
v___x_5520_ = l_Lean_Expr_isHEq(v___y_5516_);
lean_dec(v___y_5516_);
v___x_5521_ = lean_box(v___x_5520_);
v___x_5522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5522_, 0, v___x_5521_);
v___x_5523_ = lean_array_push(v_fst_5435_, v___x_5522_);
v___x_5524_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__9___closed__0));
v___x_5525_ = lean_array_push(v_fst_5439_, v___x_5524_);
v___x_5526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5526_, 0, v___x_5495_);
lean_ctor_set(v___x_5526_, 1, v___x_5474_);
v___x_5527_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5527_, 0, v___x_5525_);
lean_ctor_set(v___x_5527_, 1, v___x_5526_);
v___x_5528_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5528_, 0, v___x_5523_);
lean_ctor_set(v___x_5528_, 1, v___x_5527_);
v___x_5529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5529_, 0, v___y_5518_);
lean_ctor_set(v___x_5529_, 1, v___x_5528_);
v_a_5420_ = v___x_5529_;
goto v___jp_5419_;
}
else
{
uint8_t v_tag_5530_; 
lean_dec(v___y_5516_);
lean_dec_ref(v___x_5495_);
lean_dec_ref(v___x_5474_);
lean_dec(v_fst_5439_);
lean_dec(v_fst_5435_);
v_tag_5530_ = 1;
struct lean_results_1 _res = {v___y_5518_, v_tag_5530_};
return _res;
}
}
else
{
uint8_t v_tag_5531_; 
lean_dec_ref(v___x_5495_);
lean_dec_ref(v___x_5474_);
lean_dec(v_fst_5439_);
lean_dec(v_fst_5435_);
lean_dec(v_fst_5431_);
v_tag_5531_ = 1;
struct lean_results_1 _res = {v___y_5516_, v_tag_5531_};
return _res;
}
}
v___jp_5532_:
{
uint8_t v___x_5533_; 
v___x_5533_ = lean_unbox(v___y_5513_);
lean_dec(v___y_5513_);
if (v___x_5533_ == 0)
{
goto v___jp_5515_;
}
else
{
lean_object* v___x_5534_; lean_object* v___x_5535_; lean_object* v___x_5536_; lean_object* v___x_5537_; lean_object* v___x_5538_; lean_object* v___x_5539_; lean_object* v___x_5540_; 
lean_dec(v___x_5492_);
v___x_5534_ = lean_box(0);
v___x_5535_ = lean_array_push(v_fst_5435_, v___x_5534_);
v___x_5536_ = lean_array_push(v_fst_5439_, v___x_5470_);
v___x_5537_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5537_, 0, v___x_5495_);
lean_ctor_set(v___x_5537_, 1, v___x_5474_);
v___x_5538_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5538_, 0, v___x_5536_);
lean_ctor_set(v___x_5538_, 1, v___x_5537_);
v___x_5539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5539_, 0, v___x_5535_);
lean_ctor_set(v___x_5539_, 1, v___x_5538_);
v___x_5540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5540_, 0, v_fst_5431_);
lean_ctor_set(v___x_5540_, 1, v___x_5539_);
v_a_5420_ = v___x_5540_;
goto v___jp_5419_;
}
}
}
else
{
uint8_t v_tag_5542_; 
lean_dec_ref(v___x_5495_);
lean_dec(v___x_5492_);
lean_dec_ref(v___x_5474_);
lean_dec(v_fst_5439_);
lean_dec(v_fst_5435_);
lean_dec(v_fst_5431_);
v_tag_5542_ = 1;
struct lean_results_1 _res = {v___y_5513_, v_tag_5542_};
return _res;
}
}
}
v___jp_5496_:
{
lean_object* v___x_5497_; lean_object* v___x_5498_; lean_object* v___x_5499_; lean_object* v___x_5501_; 
v___x_5497_ = lean_box(0);
v___x_5498_ = lean_array_push(v_fst_5435_, v___x_5497_);
v___x_5499_ = lean_array_push(v_fst_5439_, v___x_5470_);
if (v_isShared_5446_ == 0)
{
lean_ctor_set(v___x_5445_, 1, v___x_5474_);
lean_ctor_set(v___x_5445_, 0, v___x_5495_);
v___x_5501_ = v___x_5445_;
goto v_reusejp_5500_;
}
else
{
lean_object* v_reuseFailAlloc_5511_; 
v_reuseFailAlloc_5511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5511_, 0, v___x_5495_);
lean_ctor_set(v_reuseFailAlloc_5511_, 1, v___x_5474_);
v___x_5501_ = v_reuseFailAlloc_5511_;
goto v_reusejp_5500_;
}
v_reusejp_5500_:
{
lean_object* v___x_5503_; 
if (v_isShared_5442_ == 0)
{
lean_ctor_set(v___x_5441_, 1, v___x_5501_);
lean_ctor_set(v___x_5441_, 0, v___x_5499_);
v___x_5503_ = v___x_5441_;
goto v_reusejp_5502_;
}
else
{
lean_object* v_reuseFailAlloc_5510_; 
v_reuseFailAlloc_5510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5510_, 0, v___x_5499_);
lean_ctor_set(v_reuseFailAlloc_5510_, 1, v___x_5501_);
v___x_5503_ = v_reuseFailAlloc_5510_;
goto v_reusejp_5502_;
}
v_reusejp_5502_:
{
lean_object* v___x_5505_; 
if (v_isShared_5438_ == 0)
{
lean_ctor_set(v___x_5437_, 1, v___x_5503_);
lean_ctor_set(v___x_5437_, 0, v___x_5498_);
v___x_5505_ = v___x_5437_;
goto v_reusejp_5504_;
}
else
{
lean_object* v_reuseFailAlloc_5509_; 
v_reuseFailAlloc_5509_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5509_, 0, v___x_5498_);
lean_ctor_set(v_reuseFailAlloc_5509_, 1, v___x_5503_);
v___x_5505_ = v_reuseFailAlloc_5509_;
goto v_reusejp_5504_;
}
v_reusejp_5504_:
{
lean_object* v___x_5507_; 
if (v_isShared_5434_ == 0)
{
lean_ctor_set(v___x_5433_, 1, v___x_5505_);
v___x_5507_ = v___x_5433_;
goto v_reusejp_5506_;
}
else
{
lean_object* v_reuseFailAlloc_5508_; 
v_reuseFailAlloc_5508_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5508_, 0, v_fst_5431_);
lean_ctor_set(v_reuseFailAlloc_5508_, 1, v___x_5505_);
v___x_5507_ = v_reuseFailAlloc_5508_;
goto v_reusejp_5506_;
}
v_reusejp_5506_:
{
v_a_5420_ = v___x_5507_;
goto v___jp_5419_;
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
}
}
}
}
}
}
v___jp_5419_:
{
size_t v___x_5421_; size_t v___x_5422_; 
v___x_5421_ = ((size_t)1ULL);
v___x_5422_ = lean_usize_add(v_i_5412_, v___x_5421_);
v_i_5412_ = v___x_5422_;
v_b_5413_ = v_a_5420_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__8___boxed(lean_object* v_addEqualities_5561_, lean_object* v_isCasesOn_5562_, lean_object* v_as_5563_, lean_object* v_sz_5564_, lean_object* v_i_5565_, lean_object* v_b_5566_, lean_object* v___y_5567_, lean_object* v___y_5568_, lean_object* v___y_5569_, lean_object* v___y_5570_, lean_object* v___y_5571_){
_start:
{
uint8_t v_addEqualities_boxed_5572_; uint8_t v_isCasesOn_boxed_5573_; size_t v_sz_boxed_5574_; size_t v_i_boxed_5575_; lean_object* v_res_5576_; 
v_addEqualities_boxed_5572_ = lean_unbox(v_addEqualities_5561_);
v_isCasesOn_boxed_5573_ = lean_unbox(v_isCasesOn_5562_);
v_sz_boxed_5574_ = lean_unbox_usize(v_sz_5564_);
lean_dec(v_sz_5564_);
v_i_boxed_5575_ = lean_unbox_usize(v_i_5565_);
lean_dec(v_i_5565_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__8(v_addEqualities_boxed_5572_, v_isCasesOn_boxed_5573_, v_as_5563_, v_sz_boxed_5574_, v_i_boxed_5575_, v_b_5566_, v___y_5567_, v___y_5568_, v___y_5569_, v___y_5570_);
v_res_5576_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5576_, 0, _res.v0);
}
lean_dec(v___y_5570_);
lean_dec_ref(v___y_5569_);
lean_dec(v___y_5568_);
lean_dec_ref(v___y_5567_);
lean_dec_ref(v_as_5563_);
return v_res_5576_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___lam__3(lean_object* v_onMotive_5577_, lean_object* v_toMatcherInfo_5578_, lean_object* v_a_5579_, uint8_t v_addEqualities_5580_, uint8_t v_isCasesOn_5581_, size_t v___x_5582_, lean_object* v_discrs_5583_, lean_object* v_motiveArgs_5584_, lean_object* v_motiveBody_5585_, lean_object* v___y_5586_, lean_object* v___y_5587_, lean_object* v___y_5588_, lean_object* v___y_5589_){
_start:
{
lean_object* v___x_5650_; lean_object* v___x_5651_; uint8_t v___x_5652_; 
v___x_5650_ = lean_array_get_size(v_motiveArgs_5584_);
v___x_5651_ = lean_array_get_size(v_discrs_5583_);
v___x_5652_ = lean_nat_dec_eq(v___x_5650_, v___x_5651_);
if (v___x_5652_ == 0)
{
lean_object* v___x_5653_; lean_object* v___x_5654_; lean_object* v___x_5655_; lean_object* v___x_5656_; lean_object* v___x_5657_; lean_object* v___x_5658_; lean_object* v___x_5659_; lean_object* v___y_5660_; uint8_t v___y_5661_; uint8_t v_tag_5662_; 
lean_dec_ref(v_motiveBody_5585_);
lean_dec_ref(v_motiveArgs_5584_);
lean_dec_ref(v_a_5579_);
lean_dec_ref(v_toMatcherInfo_5578_);
lean_dec_ref(v_onMotive_5577_);
v___x_5653_ = lean_obj_once(&l_Lean_Meta_MatcherApp_addArg___lam__0___closed__3, &l_Lean_Meta_MatcherApp_addArg___lam__0___closed__3_once, _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__3);
v___x_5654_ = l_Nat_reprFast(v___x_5651_);
v___x_5655_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5655_, 0, v___x_5654_);
v___x_5656_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5656_, 0, v___x_5655_);
v___x_5657_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5657_, 0, v___x_5653_);
lean_ctor_set(v___x_5657_, 1, v___x_5656_);
v___x_5658_ = lean_obj_once(&l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5, &l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5_once, _init_l_Lean_Meta_MatcherApp_addArg___lam__0___closed__5);
v___x_5659_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5659_, 0, v___x_5657_);
lean_ctor_set(v___x_5659_, 1, v___x_5658_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_5659_, v___y_5586_, v___y_5587_, v___y_5588_, v___y_5589_);
v___y_5660_ = _res.v0;
v___y_5661_ = _res.v1;
}
v_tag_5662_ = 1;
struct lean_results_1 _res = {v___y_5660_, v_tag_5662_};
return _res;
}
else
{
goto v___jp_5591_;
}
v___jp_5591_:
{
lean_object* v___x_5592_; 
lean_inc(v___y_5589_);
lean_inc_ref(v___y_5588_);
lean_inc(v___y_5587_);
lean_inc_ref(v___y_5586_);
lean_inc_ref(v_motiveArgs_5584_);
v___x_5592_ = lean_apply_7(v_onMotive_5577_, v_motiveArgs_5584_, v_motiveBody_5585_, v___y_5586_, v___y_5587_, v___y_5588_, v___y_5589_, lean_box(0));
if (lean_ptr_tag(v___x_5592_) == 0)
{
lean_object* v_a_5593_; lean_object* v_discrInfos_5594_; lean_object* v___x_5595_; lean_object* v_addHEqualities_5596_; lean_object* v___x_5597_; lean_object* v___x_5598_; lean_object* v___x_5599_; lean_object* v___x_5600_; lean_object* v___x_5601_; lean_object* v___x_5602_; lean_object* v___x_5603_; lean_object* v___x_5604_; size_t v_sz_5605_; lean_object* v___y_5606_; uint8_t v___y_5607_; 
v_a_5593_ = lean_ctor_get(v___x_5592_, 0);
lean_inc(v_a_5593_);
lean_dec_ref_known(v___x_5592_, 1);
v_discrInfos_5594_ = lean_ctor_get(v_toMatcherInfo_5578_, 4);
lean_inc_ref(v_discrInfos_5594_);
lean_dec_ref(v_toMatcherInfo_5578_);
v___x_5595_ = lean_unsigned_to_nat(0u);
v_addHEqualities_5596_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__16___closed__0));
v___x_5597_ = lean_array_get_size(v_a_5579_);
v___x_5598_ = l_Array_toSubarray___redArg(v_a_5579_, v___x_5595_, v___x_5597_);
v___x_5599_ = lean_array_get_size(v_discrInfos_5594_);
v___x_5600_ = l_Array_toSubarray___redArg(v_discrInfos_5594_, v___x_5595_, v___x_5599_);
v___x_5601_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5601_, 0, v___x_5598_);
lean_ctor_set(v___x_5601_, 1, v___x_5600_);
v___x_5602_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5602_, 0, v_addHEqualities_5596_);
lean_ctor_set(v___x_5602_, 1, v___x_5601_);
v___x_5603_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5603_, 0, v_addHEqualities_5596_);
lean_ctor_set(v___x_5603_, 1, v___x_5602_);
v___x_5604_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5604_, 0, v_a_5593_);
lean_ctor_set(v___x_5604_, 1, v___x_5603_);
v_sz_5605_ = lean_array_size(v_motiveArgs_5584_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__8(v_addEqualities_5580_, v_isCasesOn_5581_, v_motiveArgs_5584_, v_sz_5605_, v___x_5582_, v___x_5604_, v___y_5586_, v___y_5587_, v___y_5588_, v___y_5589_);
v___y_5606_ = _res.v0;
v___y_5607_ = _res.v1;
}
if (v___y_5607_ == 0)
{
lean_object* v_snd_5608_; lean_object* v_snd_5609_; lean_object* v_fst_5610_; lean_object* v___x_5612_; uint8_t v_isShared_5613_; uint8_t v_isSharedCheck_5645_; 
v_snd_5608_ = lean_ctor_get(v___y_5606_, 1);
lean_inc(v_snd_5608_);
v_snd_5609_ = lean_ctor_get(v_snd_5608_, 1);
lean_inc(v_snd_5609_);
v_fst_5610_ = lean_ctor_get(v___y_5606_, 0);
v_isSharedCheck_5645_ = !lean_is_exclusive(v___y_5606_);
if (v_isSharedCheck_5645_ == 0)
{
lean_object* v_unused_5646_; 
v_unused_5646_ = lean_ctor_get(v___y_5606_, 1);
lean_dec(v_unused_5646_);
v___x_5612_ = v___y_5606_;
v_isShared_5613_ = v_isSharedCheck_5645_;
goto v_resetjp_5611_;
}
else
{
lean_inc(v_fst_5610_);
lean_dec(v___y_5606_);
v___x_5612_ = lean_box(0);
v_isShared_5613_ = v_isSharedCheck_5645_;
goto v_resetjp_5611_;
}
v_resetjp_5611_:
{
lean_object* v_fst_5614_; lean_object* v___x_5616_; uint8_t v_isShared_5617_; uint8_t v_isSharedCheck_5643_; 
v_fst_5614_ = lean_ctor_get(v_snd_5608_, 0);
v_isSharedCheck_5643_ = !lean_is_exclusive(v_snd_5608_);
if (v_isSharedCheck_5643_ == 0)
{
lean_object* v_unused_5644_; 
v_unused_5644_ = lean_ctor_get(v_snd_5608_, 1);
lean_dec(v_unused_5644_);
v___x_5616_ = v_snd_5608_;
v_isShared_5617_ = v_isSharedCheck_5643_;
goto v_resetjp_5615_;
}
else
{
lean_inc(v_fst_5614_);
lean_dec(v_snd_5608_);
v___x_5616_ = lean_box(0);
v_isShared_5617_ = v_isSharedCheck_5643_;
goto v_resetjp_5615_;
}
v_resetjp_5615_:
{
lean_object* v_fst_5618_; lean_object* v___x_5620_; uint8_t v_isShared_5621_; uint8_t v_isSharedCheck_5641_; 
v_fst_5618_ = lean_ctor_get(v_snd_5609_, 0);
v_isSharedCheck_5641_ = !lean_is_exclusive(v_snd_5609_);
if (v_isSharedCheck_5641_ == 0)
{
lean_object* v_unused_5642_; 
v_unused_5642_ = lean_ctor_get(v_snd_5609_, 1);
lean_dec(v_unused_5642_);
v___x_5620_ = v_snd_5609_;
v_isShared_5621_ = v_isSharedCheck_5641_;
goto v_resetjp_5619_;
}
else
{
lean_inc(v_fst_5618_);
lean_dec(v_snd_5609_);
v___x_5620_ = lean_box(0);
v_isShared_5621_ = v_isSharedCheck_5641_;
goto v_resetjp_5619_;
}
v_resetjp_5619_:
{
uint8_t v___x_5622_; uint8_t v___x_5623_; uint8_t v___x_5624_; lean_object* v___y_5625_; uint8_t v___y_5626_; 
v___x_5622_ = 0;
v___x_5623_ = 1;
v___x_5624_ = 1;
lean_inc(v_fst_5610_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_motiveArgs_5584_, v_fst_5610_, v___x_5622_, v___x_5623_, v___x_5622_, v___x_5623_, v___x_5624_, v___y_5586_, v___y_5587_, v___y_5588_, v___y_5589_);
v___y_5625_ = _res.v0;
v___y_5626_ = _res.v1;
}
lean_dec_ref(v_motiveArgs_5584_);
if (v___y_5626_ == 0)
{
lean_object* v___y_5627_; uint8_t v___y_5628_; 
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_fst_5610_, v___y_5586_, v___y_5587_, v___y_5588_, v___y_5589_);
v___y_5627_ = _res.v0;
v___y_5628_ = _res.v1;
}
if (v___y_5628_ == 0)
{
lean_object* v___x_5630_; 
if (v_isShared_5621_ == 0)
{
lean_ctor_set(v___x_5620_, 1, v_fst_5618_);
lean_ctor_set(v___x_5620_, 0, v_fst_5614_);
v___x_5630_ = v___x_5620_;
goto v_reusejp_5629_;
}
else
{
lean_object* v_reuseFailAlloc_5638_; 
v_reuseFailAlloc_5638_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5638_, 0, v_fst_5614_);
lean_ctor_set(v_reuseFailAlloc_5638_, 1, v_fst_5618_);
v___x_5630_ = v_reuseFailAlloc_5638_;
goto v_reusejp_5629_;
}
v_reusejp_5629_:
{
lean_object* v___x_5632_; 
if (v_isShared_5617_ == 0)
{
lean_ctor_set(v___x_5616_, 1, v___x_5630_);
lean_ctor_set(v___x_5616_, 0, v___y_5627_);
v___x_5632_ = v___x_5616_;
goto v_reusejp_5631_;
}
else
{
lean_object* v_reuseFailAlloc_5637_; 
v_reuseFailAlloc_5637_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5637_, 0, v___y_5627_);
lean_ctor_set(v_reuseFailAlloc_5637_, 1, v___x_5630_);
v___x_5632_ = v_reuseFailAlloc_5637_;
goto v_reusejp_5631_;
}
v_reusejp_5631_:
{
lean_object* v___x_5634_; 
if (v_isShared_5613_ == 0)
{
lean_ctor_set(v___x_5612_, 1, v___x_5632_);
lean_ctor_set(v___x_5612_, 0, v___y_5625_);
v___x_5634_ = v___x_5612_;
goto v_reusejp_5633_;
}
else
{
lean_object* v_reuseFailAlloc_5636_; 
v_reuseFailAlloc_5636_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5636_, 0, v___y_5625_);
lean_ctor_set(v_reuseFailAlloc_5636_, 1, v___x_5632_);
v___x_5634_ = v_reuseFailAlloc_5636_;
goto v_reusejp_5633_;
}
v_reusejp_5633_:
{
uint8_t v_tag_5635_; 
v_tag_5635_ = 0;
struct lean_results_1 _res = {v___x_5634_, v_tag_5635_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_5639_; 
lean_dec(v___y_5625_);
lean_del_object(v___x_5620_);
lean_dec(v_fst_5618_);
lean_del_object(v___x_5616_);
lean_dec(v_fst_5614_);
lean_del_object(v___x_5612_);
v_tag_5639_ = 1;
struct lean_results_1 _res = {v___y_5627_, v_tag_5639_};
return _res;
}
}
else
{
uint8_t v_tag_5640_; 
lean_del_object(v___x_5620_);
lean_dec(v_fst_5618_);
lean_del_object(v___x_5616_);
lean_dec(v_fst_5614_);
lean_del_object(v___x_5612_);
lean_dec(v_fst_5610_);
v_tag_5640_ = 1;
struct lean_results_1 _res = {v___y_5625_, v_tag_5640_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_5647_; 
lean_dec_ref(v_motiveArgs_5584_);
v_tag_5647_ = 1;
struct lean_results_1 _res = {v___y_5606_, v_tag_5647_};
return _res;
}
}
else
{
lean_object* v_a_5648_; uint8_t v_tag_5649_; 
lean_dec_ref(v_motiveArgs_5584_);
lean_dec_ref(v_a_5579_);
lean_dec_ref(v_toMatcherInfo_5578_);
v_a_5648_ = lean_ctor_get(v___x_5592_, 0);
lean_inc(v_a_5648_);
lean_dec_ref_known(v___x_5592_, 1);
v_tag_5649_ = 1;
struct lean_results_1 _res = {v_a_5648_, v_tag_5649_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___lam__3___boxed(lean_object* v_onMotive_5663_, lean_object* v_toMatcherInfo_5664_, lean_object* v_a_5665_, lean_object* v_addEqualities_5666_, lean_object* v_isCasesOn_5667_, lean_object* v___x_5668_, lean_object* v_discrs_5669_, lean_object* v_motiveArgs_5670_, lean_object* v_motiveBody_5671_, lean_object* v___y_5672_, lean_object* v___y_5673_, lean_object* v___y_5674_, lean_object* v___y_5675_, lean_object* v___y_5676_){
_start:
{
uint8_t v_addEqualities_boxed_5677_; uint8_t v_isCasesOn_boxed_5678_; size_t v___x_32913__boxed_5679_; lean_object* v_res_5680_; 
v_addEqualities_boxed_5677_ = lean_unbox(v_addEqualities_5666_);
v_isCasesOn_boxed_5678_ = lean_unbox(v_isCasesOn_5667_);
v___x_32913__boxed_5679_ = lean_unbox_usize(v___x_5668_);
lean_dec(v___x_5668_);
{
struct lean_results_1 _res = l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___lam__3(v_onMotive_5663_, v_toMatcherInfo_5664_, v_a_5665_, v_addEqualities_boxed_5677_, v_isCasesOn_boxed_5678_, v___x_32913__boxed_5679_, v_discrs_5669_, v_motiveArgs_5670_, v_motiveBody_5671_, v___y_5672_, v___y_5673_, v___y_5674_, v___y_5675_);
v_res_5680_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5680_, 0, _res.v0);
}
lean_dec(v___y_5675_);
lean_dec_ref(v___y_5674_);
lean_dec(v___y_5673_);
lean_dec_ref(v___y_5672_);
lean_dec_ref(v_discrs_5669_);
return v_res_5680_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__9(lean_object* v_as_5681_, size_t v_sz_5682_, size_t v_i_5683_, lean_object* v_b_5684_, lean_object* v___y_5685_, lean_object* v___y_5686_, lean_object* v___y_5687_, lean_object* v___y_5688_){
_start:
{
lean_object* v_a_5691_; uint8_t v___x_5696_; 
v___x_5696_ = lean_usize_dec_lt(v_i_5683_, v_sz_5682_);
if (v___x_5696_ == 0)
{
uint8_t v_tag_5697_; 
v_tag_5697_ = 0;
struct lean_results_1 _res = {v_b_5684_, v_tag_5697_};
return _res;
}
else
{
lean_object* v_snd_5698_; lean_object* v_snd_5699_; lean_object* v_fst_5700_; lean_object* v___x_5702_; uint8_t v_isShared_5703_; uint8_t v_isSharedCheck_5754_; 
v_snd_5698_ = lean_ctor_get(v_b_5684_, 1);
lean_inc(v_snd_5698_);
v_snd_5699_ = lean_ctor_get(v_snd_5698_, 1);
lean_inc(v_snd_5699_);
v_fst_5700_ = lean_ctor_get(v_b_5684_, 0);
v_isSharedCheck_5754_ = !lean_is_exclusive(v_b_5684_);
if (v_isSharedCheck_5754_ == 0)
{
lean_object* v_unused_5755_; 
v_unused_5755_ = lean_ctor_get(v_b_5684_, 1);
lean_dec(v_unused_5755_);
v___x_5702_ = v_b_5684_;
v_isShared_5703_ = v_isSharedCheck_5754_;
goto v_resetjp_5701_;
}
else
{
lean_inc(v_fst_5700_);
lean_dec(v_b_5684_);
v___x_5702_ = lean_box(0);
v_isShared_5703_ = v_isSharedCheck_5754_;
goto v_resetjp_5701_;
}
v_resetjp_5701_:
{
lean_object* v_fst_5704_; lean_object* v___x_5706_; uint8_t v_isShared_5707_; uint8_t v_isSharedCheck_5752_; 
v_fst_5704_ = lean_ctor_get(v_snd_5698_, 0);
v_isSharedCheck_5752_ = !lean_is_exclusive(v_snd_5698_);
if (v_isSharedCheck_5752_ == 0)
{
lean_object* v_unused_5753_; 
v_unused_5753_ = lean_ctor_get(v_snd_5698_, 1);
lean_dec(v_unused_5753_);
v___x_5706_ = v_snd_5698_;
v_isShared_5707_ = v_isSharedCheck_5752_;
goto v_resetjp_5705_;
}
else
{
lean_inc(v_fst_5704_);
lean_dec(v_snd_5698_);
v___x_5706_ = lean_box(0);
v_isShared_5707_ = v_isSharedCheck_5752_;
goto v_resetjp_5705_;
}
v_resetjp_5705_:
{
lean_object* v_array_5708_; lean_object* v_start_5709_; lean_object* v_stop_5710_; uint8_t v___x_5711_; 
v_array_5708_ = lean_ctor_get(v_snd_5699_, 0);
v_start_5709_ = lean_ctor_get(v_snd_5699_, 1);
v_stop_5710_ = lean_ctor_get(v_snd_5699_, 2);
v___x_5711_ = lean_nat_dec_lt(v_start_5709_, v_stop_5710_);
if (v___x_5711_ == 0)
{
lean_object* v___x_5713_; 
if (v_isShared_5707_ == 0)
{
v___x_5713_ = v___x_5706_;
goto v_reusejp_5712_;
}
else
{
lean_object* v_reuseFailAlloc_5718_; 
v_reuseFailAlloc_5718_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5718_, 0, v_fst_5704_);
lean_ctor_set(v_reuseFailAlloc_5718_, 1, v_snd_5699_);
v___x_5713_ = v_reuseFailAlloc_5718_;
goto v_reusejp_5712_;
}
v_reusejp_5712_:
{
lean_object* v___x_5715_; 
if (v_isShared_5703_ == 0)
{
lean_ctor_set(v___x_5702_, 1, v___x_5713_);
v___x_5715_ = v___x_5702_;
goto v_reusejp_5714_;
}
else
{
lean_object* v_reuseFailAlloc_5717_; 
v_reuseFailAlloc_5717_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5717_, 0, v_fst_5700_);
lean_ctor_set(v_reuseFailAlloc_5717_, 1, v___x_5713_);
v___x_5715_ = v_reuseFailAlloc_5717_;
goto v_reusejp_5714_;
}
v_reusejp_5714_:
{
uint8_t v_tag_5716_; 
v_tag_5716_ = 0;
struct lean_results_1 _res = {v___x_5715_, v_tag_5716_};
return _res;
}
}
}
else
{
lean_object* v___x_5720_; uint8_t v_isShared_5721_; uint8_t v_isSharedCheck_5748_; 
lean_inc(v_stop_5710_);
lean_inc(v_start_5709_);
lean_inc_ref(v_array_5708_);
v_isSharedCheck_5748_ = !lean_is_exclusive(v_snd_5699_);
if (v_isSharedCheck_5748_ == 0)
{
lean_object* v_unused_5749_; lean_object* v_unused_5750_; lean_object* v_unused_5751_; 
v_unused_5749_ = lean_ctor_get(v_snd_5699_, 2);
lean_dec(v_unused_5749_);
v_unused_5750_ = lean_ctor_get(v_snd_5699_, 1);
lean_dec(v_unused_5750_);
v_unused_5751_ = lean_ctor_get(v_snd_5699_, 0);
lean_dec(v_unused_5751_);
v___x_5720_ = v_snd_5699_;
v_isShared_5721_ = v_isSharedCheck_5748_;
goto v_resetjp_5719_;
}
else
{
lean_dec(v_snd_5699_);
v___x_5720_ = lean_box(0);
v_isShared_5721_ = v_isSharedCheck_5748_;
goto v_resetjp_5719_;
}
v_resetjp_5719_:
{
lean_object* v___x_5722_; lean_object* v___x_5723_; lean_object* v___x_5724_; lean_object* v___x_5726_; 
v___x_5722_ = lean_array_fget(v_array_5708_, v_start_5709_);
v___x_5723_ = lean_unsigned_to_nat(1u);
v___x_5724_ = lean_nat_add(v_start_5709_, v___x_5723_);
lean_dec(v_start_5709_);
if (v_isShared_5721_ == 0)
{
lean_ctor_set(v___x_5720_, 1, v___x_5724_);
v___x_5726_ = v___x_5720_;
goto v_reusejp_5725_;
}
else
{
lean_object* v_reuseFailAlloc_5747_; 
v_reuseFailAlloc_5747_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5747_, 0, v_array_5708_);
lean_ctor_set(v_reuseFailAlloc_5747_, 1, v___x_5724_);
lean_ctor_set(v_reuseFailAlloc_5747_, 2, v_stop_5710_);
v___x_5726_ = v_reuseFailAlloc_5747_;
goto v_reusejp_5725_;
}
v_reusejp_5725_:
{
lean_object* v___y_5728_; 
if (!lean_is_scalar(v___x_5722_))
{
lean_object* v_val_5742_; lean_object* v_a_5743_; uint8_t v___x_5744_; 
v_val_5742_ = lean_ctor_get(v___x_5722_, 0);
lean_inc(v_val_5742_);
lean_dec_ref_known(v___x_5722_, 1);
v_a_5743_ = lean_array_uget_borrowed(v_as_5681_, v_i_5683_);
v___x_5744_ = lean_unbox(v_val_5742_);
lean_dec(v_val_5742_);
if (v___x_5744_ == 0)
{
lean_object* v___x_5745_; 
lean_inc(v_a_5743_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v_a_5743_, v___y_5685_, v___y_5686_, v___y_5687_, v___y_5688_);
v___x_5745_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_5745_, 0, _res.v0);
}
v___y_5728_ = v___x_5745_;
goto v___jp_5727_;
}
else
{
lean_object* v___x_5746_; 
lean_inc(v_a_5743_);
{
struct lean_results_1 _res = l_Lean_Meta_mkHEqRefl(v_a_5743_, v___y_5685_, v___y_5686_, v___y_5687_, v___y_5688_);
v___x_5746_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_5746_, 0, _res.v0);
}
v___y_5728_ = v___x_5746_;
goto v___jp_5727_;
}
}
else
{
lean_object* v___x_5740_; lean_object* v___x_5741_; 
lean_del_object(v___x_5706_);
lean_del_object(v___x_5702_);
v___x_5740_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5740_, 0, v_fst_5704_);
lean_ctor_set(v___x_5740_, 1, v___x_5726_);
v___x_5741_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5741_, 0, v_fst_5700_);
lean_ctor_set(v___x_5741_, 1, v___x_5740_);
v_a_5691_ = v___x_5741_;
goto v___jp_5690_;
}
v___jp_5727_:
{
if (lean_ptr_tag(v___y_5728_) == 0)
{
lean_object* v_a_5729_; lean_object* v___x_5730_; lean_object* v___x_5731_; lean_object* v___x_5733_; 
v_a_5729_ = lean_ctor_get(v___y_5728_, 0);
lean_inc(v_a_5729_);
lean_dec_ref_known(v___y_5728_, 1);
v___x_5730_ = lean_array_push(v_fst_5700_, v_a_5729_);
v___x_5731_ = lean_nat_add(v_fst_5704_, v___x_5723_);
lean_dec(v_fst_5704_);
if (v_isShared_5707_ == 0)
{
lean_ctor_set(v___x_5706_, 1, v___x_5726_);
lean_ctor_set(v___x_5706_, 0, v___x_5731_);
v___x_5733_ = v___x_5706_;
goto v_reusejp_5732_;
}
else
{
lean_object* v_reuseFailAlloc_5737_; 
v_reuseFailAlloc_5737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5737_, 0, v___x_5731_);
lean_ctor_set(v_reuseFailAlloc_5737_, 1, v___x_5726_);
v___x_5733_ = v_reuseFailAlloc_5737_;
goto v_reusejp_5732_;
}
v_reusejp_5732_:
{
lean_object* v___x_5735_; 
if (v_isShared_5703_ == 0)
{
lean_ctor_set(v___x_5702_, 1, v___x_5733_);
lean_ctor_set(v___x_5702_, 0, v___x_5730_);
v___x_5735_ = v___x_5702_;
goto v_reusejp_5734_;
}
else
{
lean_object* v_reuseFailAlloc_5736_; 
v_reuseFailAlloc_5736_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5736_, 0, v___x_5730_);
lean_ctor_set(v_reuseFailAlloc_5736_, 1, v___x_5733_);
v___x_5735_ = v_reuseFailAlloc_5736_;
goto v_reusejp_5734_;
}
v_reusejp_5734_:
{
v_a_5691_ = v___x_5735_;
goto v___jp_5690_;
}
}
}
else
{
lean_object* v_a_5738_; uint8_t v_tag_5739_; 
lean_dec_ref(v___x_5726_);
lean_del_object(v___x_5706_);
lean_dec(v_fst_5704_);
lean_del_object(v___x_5702_);
lean_dec(v_fst_5700_);
v_a_5738_ = lean_ctor_get(v___y_5728_, 0);
lean_inc(v_a_5738_);
lean_dec_ref_known(v___y_5728_, 1);
v_tag_5739_ = 1;
struct lean_results_1 _res = {v_a_5738_, v_tag_5739_};
return _res;
}
}
}
}
}
}
}
}
v___jp_5690_:
{
size_t v___x_5692_; size_t v___x_5693_; 
v___x_5692_ = ((size_t)1ULL);
v___x_5693_ = lean_usize_add(v_i_5683_, v___x_5692_);
v_i_5683_ = v___x_5693_;
v_b_5684_ = v_a_5691_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__9___boxed(lean_object* v_as_5756_, lean_object* v_sz_5757_, lean_object* v_i_5758_, lean_object* v_b_5759_, lean_object* v___y_5760_, lean_object* v___y_5761_, lean_object* v___y_5762_, lean_object* v___y_5763_, lean_object* v___y_5764_){
_start:
{
size_t v_sz_boxed_5765_; size_t v_i_boxed_5766_; lean_object* v_res_5767_; 
v_sz_boxed_5765_ = lean_unbox_usize(v_sz_5757_);
lean_dec(v_sz_5757_);
v_i_boxed_5766_ = lean_unbox_usize(v_i_5758_);
lean_dec(v_i_5758_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__9(v_as_5756_, v_sz_boxed_5765_, v_i_boxed_5766_, v_b_5759_, v___y_5760_, v___y_5761_, v___y_5762_, v___y_5763_);
v_res_5767_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5767_, 0, _res.v0);
}
lean_dec(v___y_5763_);
lean_dec_ref(v___y_5762_);
lean_dec(v___y_5761_);
lean_dec_ref(v___y_5760_);
lean_dec_ref(v_as_5756_);
return v_res_5767_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__0(lean_object* v___x_5768_, lean_object* v___y_5769_, lean_object* v___y_5770_, lean_object* v___y_5771_, lean_object* v___y_5772_){
_start:
{
uint8_t v_tag_5774_; 
v_tag_5774_ = 0;
struct lean_results_1 _res = {v___x_5768_, v_tag_5774_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__0___boxed(lean_object* v___x_5775_, lean_object* v___y_5776_, lean_object* v___y_5777_, lean_object* v___y_5778_, lean_object* v___y_5779_, lean_object* v___y_5780_){
_start:
{
lean_object* v_res_5781_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__0(v___x_5775_, v___y_5776_, v___y_5777_, v___y_5778_, v___y_5779_);
v_res_5781_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5781_, 0, _res.v0);
}
lean_dec(v___y_5779_);
lean_dec_ref(v___y_5778_);
lean_dec(v___y_5777_);
lean_dec_ref(v___y_5776_);
return v_res_5781_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__5(lean_object* v___x_5782_, lean_object* v___x_5783_, lean_object* v___f_5784_, uint8_t v___x_5785_, lean_object* v_fst_5786_, lean_object* v___x_5787_, lean_object* v___x_5788_, lean_object* v___x_5789_, lean_object* v___y_5790_, lean_object* v___y_5791_, lean_object* v___y_5792_, lean_object* v___y_5793_){
_start:
{
lean_object* v___y_5795_; uint8_t v___y_5796_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___redArg(v___x_5782_, v___x_5783_, v___f_5784_, v___x_5785_, v___x_5785_, v___y_5790_, v___y_5791_, v___y_5792_, v___y_5793_);
v___y_5795_ = _res.v0;
v___y_5796_ = _res.v1;
}
if (v___y_5796_ == 0)
{
lean_object* v___x_5797_; lean_object* v___x_5798_; lean_object* v___x_5799_; lean_object* v___x_5800_; lean_object* v___x_5801_; uint8_t v_tag_5802_; 
v___x_5797_ = lean_array_push(v_fst_5786_, v___y_5795_);
v___x_5798_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5798_, 0, v___x_5787_);
lean_ctor_set(v___x_5798_, 1, v___x_5788_);
v___x_5799_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5799_, 0, v___x_5789_);
lean_ctor_set(v___x_5799_, 1, v___x_5798_);
v___x_5800_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5800_, 0, v___x_5797_);
lean_ctor_set(v___x_5800_, 1, v___x_5799_);
v___x_5801_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5801_, 0, v___x_5800_);
v_tag_5802_ = 0;
struct lean_results_1 _res = {v___x_5801_, v_tag_5802_};
return _res;
}
else
{
uint8_t v_tag_5803_; 
lean_dec_ref(v___x_5789_);
lean_dec_ref(v___x_5788_);
lean_dec_ref(v___x_5787_);
lean_dec(v_fst_5786_);
v_tag_5803_ = 1;
struct lean_results_1 _res = {v___y_5795_, v_tag_5803_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__5___boxed(lean_object* v___x_5804_, lean_object* v___x_5805_, lean_object* v___f_5806_, lean_object* v___x_5807_, lean_object* v_fst_5808_, lean_object* v___x_5809_, lean_object* v___x_5810_, lean_object* v___x_5811_, lean_object* v___y_5812_, lean_object* v___y_5813_, lean_object* v___y_5814_, lean_object* v___y_5815_, lean_object* v___y_5816_){
_start:
{
uint8_t v___x_33227__boxed_5817_; lean_object* v_res_5818_; 
v___x_33227__boxed_5817_ = lean_unbox(v___x_5807_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__5(v___x_5804_, v___x_5805_, v___f_5806_, v___x_33227__boxed_5817_, v_fst_5808_, v___x_5809_, v___x_5810_, v___x_5811_, v___y_5812_, v___y_5813_, v___y_5814_, v___y_5815_);
v_res_5818_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5818_, 0, _res.v0);
}
lean_dec(v___y_5815_);
lean_dec_ref(v___y_5814_);
lean_dec(v___y_5813_);
lean_dec_ref(v___y_5812_);
return v_res_5818_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6___redArg(size_t v_sz_5819_, size_t v_i_5820_, lean_object* v_bs_5821_, lean_object* v___y_5822_, lean_object* v___y_5823_, lean_object* v___y_5824_){
_start:
{
uint8_t v___x_5826_; 
v___x_5826_ = lean_usize_dec_lt(v_i_5820_, v_sz_5819_);
if (v___x_5826_ == 0)
{
uint8_t v_tag_5827_; 
v_tag_5827_ = 0;
struct lean_results_1 _res = {v_bs_5821_, v_tag_5827_};
return _res;
}
else
{
lean_object* v_v_5828_; lean_object* v___x_5829_; lean_object* v_bs_x27_5830_; lean_object* v___x_5831_; lean_object* v___y_5832_; uint8_t v___y_5833_; 
v_v_5828_ = lean_array_uget(v_bs_5821_, v_i_5820_);
v___x_5829_ = lean_unsigned_to_nat(0u);
v_bs_x27_5830_ = lean_array_uset(v_bs_5821_, v_i_5820_, v___x_5829_);
v___x_5831_ = l_Lean_Expr_fvarId_x21(v_v_5828_);
lean_dec(v_v_5828_);
{
struct lean_results_1 _res = l_Lean_FVarId_getUserName___redArg(v___x_5831_, v___y_5822_, v___y_5823_, v___y_5824_);
v___y_5832_ = _res.v0;
v___y_5833_ = _res.v1;
}
if (v___y_5833_ == 0)
{
size_t v___x_5834_; size_t v___x_5835_; lean_object* v___x_5836_; 
v___x_5834_ = ((size_t)1ULL);
v___x_5835_ = lean_usize_add(v_i_5820_, v___x_5834_);
v___x_5836_ = lean_array_uset(v_bs_x27_5830_, v_i_5820_, v___y_5832_);
v_i_5820_ = v___x_5835_;
v_bs_5821_ = v___x_5836_;
goto _start;
}
else
{
uint8_t v_tag_5839_; 
lean_dec_ref(v_bs_x27_5830_);
v_tag_5839_ = 1;
struct lean_results_1 _res = {v___y_5832_, v_tag_5839_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6___redArg___boxed(lean_object* v_sz_5840_, lean_object* v_i_5841_, lean_object* v_bs_5842_, lean_object* v___y_5843_, lean_object* v___y_5844_, lean_object* v___y_5845_, lean_object* v___y_5846_){
_start:
{
size_t v_sz_boxed_5847_; size_t v_i_boxed_5848_; lean_object* v_res_5849_; 
v_sz_boxed_5847_ = lean_unbox_usize(v_sz_5840_);
lean_dec(v_sz_5840_);
v_i_boxed_5848_ = lean_unbox_usize(v_i_5841_);
lean_dec(v_i_5841_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6___redArg(v_sz_boxed_5847_, v_i_boxed_5848_, v_bs_5842_, v___y_5843_, v___y_5844_, v___y_5845_);
v_res_5849_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5849_, 0, _res.v0);
}
lean_dec(v___y_5845_);
lean_dec_ref(v___y_5844_);
lean_dec_ref(v___y_5843_);
return v_res_5849_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__3(lean_object* v_xs_5850_, lean_object* v_x_5851_, lean_object* v___y_5852_, lean_object* v___y_5853_, lean_object* v___y_5854_, lean_object* v___y_5855_){
_start:
{
size_t v_sz_5857_; size_t v___x_5858_; 
v_sz_5857_ = lean_array_size(v_xs_5850_);
v___x_5858_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6___redArg(v_sz_5857_, v___x_5858_, v_xs_5850_, v___y_5852_, v___y_5854_, v___y_5855_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__3___boxed(lean_object* v_xs_5861_, lean_object* v_x_5862_, lean_object* v___y_5863_, lean_object* v___y_5864_, lean_object* v___y_5865_, lean_object* v___y_5866_, lean_object* v___y_5867_){
_start:
{
lean_object* v_res_5868_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__3(v_xs_5861_, v_x_5862_, v___y_5863_, v___y_5864_, v___y_5865_, v___y_5866_);
v_res_5868_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5868_, 0, _res.v0);
}
lean_dec(v___y_5866_);
lean_dec_ref(v___y_5865_);
lean_dec(v___y_5864_);
lean_dec_ref(v___y_5863_);
lean_dec_ref(v_x_5862_);
return v_res_5868_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__1(lean_object* v___x_5869_, lean_object* v_xs_5870_, lean_object* v_remaining_x27_5871_, lean_object* v_ys4_5872_, lean_object* v_onAlt_5873_, lean_object* v_a_5874_, lean_object* v_altType_5875_, uint8_t v___x_5876_, uint8_t v___x_5877_, lean_object* v___y_5878_, lean_object* v___y_5879_, lean_object* v___y_5880_, lean_object* v___y_5881_){
_start:
{
lean_object* v___y_5883_; uint8_t v___y_5884_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateLambda(v___x_5869_, v_xs_5870_, v___y_5878_, v___y_5879_, v___y_5880_, v___y_5881_);
v___y_5883_ = _res.v0;
v___y_5884_ = _res.v1;
}
if (v___y_5884_ == 0)
{
lean_object* v___x_5885_; lean_object* v___x_5886_; 
lean_inc_ref(v_ys4_5872_);
lean_inc_ref(v_remaining_x27_5871_);
lean_inc_ref_n(v_xs_5870_, 2);
v___x_5885_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_5885_, 0, v_xs_5870_);
lean_ctor_set(v___x_5885_, 1, v_xs_5870_);
lean_ctor_set(v___x_5885_, 2, v_remaining_x27_5871_);
lean_ctor_set(v___x_5885_, 3, v_remaining_x27_5871_);
lean_ctor_set(v___x_5885_, 4, v_ys4_5872_);
lean_inc(v___y_5881_);
lean_inc_ref(v___y_5880_);
lean_inc(v___y_5879_);
lean_inc_ref(v___y_5878_);
v___x_5886_ = lean_apply_9(v_onAlt_5873_, v_a_5874_, v_altType_5875_, v___x_5885_, v___y_5883_, v___y_5878_, v___y_5879_, v___y_5880_, v___y_5881_, lean_box(0));
if (lean_ptr_tag(v___x_5886_) == 0)
{
lean_object* v_a_5887_; lean_object* v___x_5888_; uint8_t v___x_5889_; lean_object* v___y_5890_; uint8_t v___y_5891_; 
v_a_5887_ = lean_ctor_get(v___x_5886_, 0);
lean_inc(v_a_5887_);
lean_dec_ref_known(v___x_5886_, 1);
v___x_5888_ = l_Array_append___redArg(v_xs_5870_, v_ys4_5872_);
lean_dec_ref(v_ys4_5872_);
v___x_5889_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_5888_, v_a_5887_, v___x_5876_, v___x_5877_, v___x_5876_, v___x_5877_, v___x_5889_, v___y_5878_, v___y_5879_, v___y_5880_, v___y_5881_);
v___y_5890_ = _res.v0;
v___y_5891_ = _res.v1;
}
lean_dec(v___y_5881_);
lean_dec_ref(v___y_5880_);
lean_dec(v___y_5879_);
lean_dec_ref(v___y_5878_);
lean_dec_ref(v___x_5888_);
struct lean_results_1 _res = {v___y_5890_, v___y_5891_};
return _res;
}
else
{
lean_dec(v___y_5881_);
lean_dec_ref(v___y_5880_);
lean_dec(v___y_5879_);
lean_dec_ref(v___y_5878_);
lean_dec_ref(v_ys4_5872_);
lean_dec_ref(v_xs_5870_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_5886_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_5886_);
lean_dec_ref(v___x_5886_);
return _res;
}
}
else
{
lean_dec(v___y_5881_);
lean_dec_ref(v___y_5880_);
lean_dec(v___y_5879_);
lean_dec_ref(v___y_5878_);
lean_dec_ref(v_altType_5875_);
lean_dec(v_a_5874_);
lean_dec_ref(v_onAlt_5873_);
lean_dec_ref(v_ys4_5872_);
lean_dec_ref(v_remaining_x27_5871_);
lean_dec_ref(v_xs_5870_);
struct lean_results_1 _res = {v___y_5883_, v___y_5884_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__1___boxed(lean_object* v___x_5892_, lean_object* v_xs_5893_, lean_object* v_remaining_x27_5894_, lean_object* v_ys4_5895_, lean_object* v_onAlt_5896_, lean_object* v_a_5897_, lean_object* v_altType_5898_, lean_object* v___x_5899_, lean_object* v___x_5900_, lean_object* v___y_5901_, lean_object* v___y_5902_, lean_object* v___y_5903_, lean_object* v___y_5904_, lean_object* v___y_5905_){
_start:
{
uint8_t v___x_33351__boxed_5906_; uint8_t v___x_33352__boxed_5907_; lean_object* v_res_5908_; 
v___x_33351__boxed_5906_ = lean_unbox(v___x_5899_);
v___x_33352__boxed_5907_ = lean_unbox(v___x_5900_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__1(v___x_5892_, v_xs_5893_, v_remaining_x27_5894_, v_ys4_5895_, v_onAlt_5896_, v_a_5897_, v_altType_5898_, v___x_33351__boxed_5906_, v___x_33352__boxed_5907_, v___y_5901_, v___y_5902_, v___y_5903_, v___y_5904_);
v_res_5908_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5908_, 0, _res.v0);
}
return v_res_5908_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg(lean_object* v_fvars_5909_, lean_object* v_names_5910_, lean_object* v_k_5911_, lean_object* v___y_5912_, lean_object* v___y_5913_, lean_object* v___y_5914_, lean_object* v___y_5915_){
_start:
{
lean_object* v___y_5917_; uint8_t v___y_5918_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_withUserNamesImpl___redArg(v_fvars_5909_, v_names_5910_, v_k_5911_, v___y_5912_, v___y_5913_, v___y_5914_, v___y_5915_);
v___y_5917_ = _res.v0;
v___y_5918_ = _res.v1;
}
if (v___y_5918_ == 0)
{
uint8_t v_tag_5919_; 
v_tag_5919_ = 0;
struct lean_results_1 _res = {v___y_5917_, v_tag_5919_};
return _res;
}
else
{
uint8_t v_tag_5920_; 
v_tag_5920_ = 1;
struct lean_results_1 _res = {v___y_5917_, v_tag_5920_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg___boxed(lean_object* v_fvars_5921_, lean_object* v_names_5922_, lean_object* v_k_5923_, lean_object* v___y_5924_, lean_object* v___y_5925_, lean_object* v___y_5926_, lean_object* v___y_5927_, lean_object* v___y_5928_){
_start:
{
lean_object* v_res_5929_; 
{
struct lean_results_1 _res = l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg(v_fvars_5921_, v_names_5922_, v_k_5923_, v___y_5924_, v___y_5925_, v___y_5926_, v___y_5927_);
v_res_5929_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5929_, 0, _res.v0);
}
lean_dec(v___y_5927_);
lean_dec_ref(v___y_5926_);
lean_dec(v___y_5925_);
lean_dec_ref(v___y_5924_);
lean_dec_ref(v_names_5922_);
lean_dec_ref(v_fvars_5921_);
return v_res_5929_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__2(lean_object* v___x_5930_, lean_object* v_xs_5931_, lean_object* v_remaining_x27_5932_, lean_object* v_onAlt_5933_, lean_object* v_a_5934_, uint8_t v___x_5935_, uint8_t v___x_5936_, lean_object* v___f_5937_, lean_object* v_ys4_5938_, lean_object* v_altType_5939_, lean_object* v___y_5940_, lean_object* v___y_5941_, lean_object* v___y_5942_, lean_object* v___y_5943_){
_start:
{
lean_object* v___x_5945_; lean_object* v___x_5946_; lean_object* v___f_5947_; lean_object* v___y_5948_; uint8_t v___y_5949_; 
v___x_5945_ = lean_box(v___x_5935_);
v___x_5946_ = lean_box(v___x_5936_);
lean_inc_ref(v_xs_5931_);
lean_inc_ref(v___x_5930_);
v___f_5947_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__1___boxed), 14, 9);
lean_closure_set(v___f_5947_, 0, v___x_5930_);
lean_closure_set(v___f_5947_, 1, v_xs_5931_);
lean_closure_set(v___f_5947_, 2, v_remaining_x27_5932_);
lean_closure_set(v___f_5947_, 3, v_ys4_5938_);
lean_closure_set(v___f_5947_, 4, v_onAlt_5933_);
lean_closure_set(v___f_5947_, 5, v_a_5934_);
lean_closure_set(v___f_5947_, 6, v_altType_5939_);
lean_closure_set(v___f_5947_, 7, v___x_5945_);
lean_closure_set(v___f_5947_, 8, v___x_5946_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1___redArg(v___x_5930_, v___f_5937_, v___x_5935_, v___y_5940_, v___y_5941_, v___y_5942_, v___y_5943_);
v___y_5948_ = _res.v0;
v___y_5949_ = _res.v1;
}
if (v___y_5949_ == 0)
{
lean_object* v___y_5950_; uint8_t v___y_5951_; 
{
struct lean_results_1 _res = l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg(v_xs_5931_, v___y_5948_, v___f_5947_, v___y_5940_, v___y_5941_, v___y_5942_, v___y_5943_);
v___y_5950_ = _res.v0;
v___y_5951_ = _res.v1;
}
lean_dec(v___y_5948_);
lean_dec_ref(v_xs_5931_);
struct lean_results_1 _res = {v___y_5950_, v___y_5951_};
return _res;
}
else
{
uint8_t v_tag_5952_; 
lean_dec_ref(v___f_5947_);
lean_dec_ref(v_xs_5931_);
v_tag_5952_ = 1;
struct lean_results_1 _res = {v___y_5948_, v_tag_5952_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__2___boxed(lean_object* v___x_5953_, lean_object* v_xs_5954_, lean_object* v_remaining_x27_5955_, lean_object* v_onAlt_5956_, lean_object* v_a_5957_, lean_object* v___x_5958_, lean_object* v___x_5959_, lean_object* v___f_5960_, lean_object* v_ys4_5961_, lean_object* v_altType_5962_, lean_object* v___y_5963_, lean_object* v___y_5964_, lean_object* v___y_5965_, lean_object* v___y_5966_, lean_object* v___y_5967_){
_start:
{
uint8_t v___x_33426__boxed_5968_; uint8_t v___x_33427__boxed_5969_; lean_object* v_res_5970_; 
v___x_33426__boxed_5968_ = lean_unbox(v___x_5958_);
v___x_33427__boxed_5969_ = lean_unbox(v___x_5959_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__2(v___x_5953_, v_xs_5954_, v_remaining_x27_5955_, v_onAlt_5956_, v_a_5957_, v___x_33426__boxed_5968_, v___x_33427__boxed_5969_, v___f_5960_, v_ys4_5961_, v_altType_5962_, v___y_5963_, v___y_5964_, v___y_5965_, v___y_5966_);
v_res_5970_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5970_, 0, _res.v0);
}
lean_dec(v___y_5966_);
lean_dec_ref(v___y_5965_);
lean_dec(v___y_5964_);
lean_dec_ref(v___y_5963_);
return v_res_5970_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__4(lean_object* v___x_5971_, lean_object* v_remaining_x27_5972_, lean_object* v_onAlt_5973_, lean_object* v_a_5974_, uint8_t v___x_5975_, uint8_t v___x_5976_, lean_object* v___f_5977_, lean_object* v_extraEqualities_5978_, lean_object* v_xs_5979_, lean_object* v_altType_5980_, lean_object* v___y_5981_, lean_object* v___y_5982_, lean_object* v___y_5983_, lean_object* v___y_5984_){
_start:
{
lean_object* v___x_5986_; lean_object* v___x_5987_; lean_object* v___f_5988_; lean_object* v___x_5989_; 
v___x_5986_ = lean_box(v___x_5975_);
v___x_5987_ = lean_box(v___x_5976_);
v___f_5988_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__2___boxed), 15, 8);
lean_closure_set(v___f_5988_, 0, v___x_5971_);
lean_closure_set(v___f_5988_, 1, v_xs_5979_);
lean_closure_set(v___f_5988_, 2, v_remaining_x27_5972_);
lean_closure_set(v___f_5988_, 3, v_onAlt_5973_);
lean_closure_set(v___f_5988_, 4, v_a_5974_);
lean_closure_set(v___f_5988_, 5, v___x_5986_);
lean_closure_set(v___f_5988_, 6, v___x_5987_);
lean_closure_set(v___f_5988_, 7, v___f_5977_);
v___x_5989_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5989_, 0, v_extraEqualities_5978_);
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_MatcherApp_refineThrough_spec__1___redArg(v_altType_5980_, v___x_5989_, v___f_5988_, v___x_5975_, v___x_5975_, v___y_5981_, v___y_5982_, v___y_5983_, v___y_5984_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__4___boxed(lean_object* v___x_5992_, lean_object* v_remaining_x27_5993_, lean_object* v_onAlt_5994_, lean_object* v_a_5995_, lean_object* v___x_5996_, lean_object* v___x_5997_, lean_object* v___f_5998_, lean_object* v_extraEqualities_5999_, lean_object* v_xs_6000_, lean_object* v_altType_6001_, lean_object* v___y_6002_, lean_object* v___y_6003_, lean_object* v___y_6004_, lean_object* v___y_6005_, lean_object* v___y_6006_){
_start:
{
uint8_t v___x_33471__boxed_6007_; uint8_t v___x_33472__boxed_6008_; lean_object* v_res_6009_; 
v___x_33471__boxed_6007_ = lean_unbox(v___x_5996_);
v___x_33472__boxed_6008_ = lean_unbox(v___x_5997_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__4(v___x_5992_, v_remaining_x27_5993_, v_onAlt_5994_, v_a_5995_, v___x_33471__boxed_6007_, v___x_33472__boxed_6008_, v___f_5998_, v_extraEqualities_5999_, v_xs_6000_, v_altType_6001_, v___y_6002_, v___y_6003_, v___y_6004_, v___y_6005_);
v_res_6009_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6009_, 0, _res.v0);
}
lean_dec(v___y_6005_);
lean_dec_ref(v___y_6004_);
lean_dec(v___y_6003_);
lean_dec_ref(v___y_6002_);
return v_res_6009_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg(lean_object* v_upperBound_6011_, lean_object* v_onAlt_6012_, lean_object* v_extraEqualities_6013_, lean_object* v_a_6014_, lean_object* v_b_6015_, lean_object* v___y_6016_, lean_object* v___y_6017_, lean_object* v___y_6018_, lean_object* v___y_6019_){
_start:
{
lean_object* v___y_6022_; uint8_t v___x_6034_; 
v___x_6034_ = lean_nat_dec_lt(v_a_6014_, v_upperBound_6011_);
if (v___x_6034_ == 0)
{
uint8_t v_tag_6035_; 
lean_dec(v_a_6014_);
lean_dec(v_extraEqualities_6013_);
lean_dec_ref(v_onAlt_6012_);
v_tag_6035_ = 0;
struct lean_results_1 _res = {v_b_6015_, v_tag_6035_};
return _res;
}
else
{
lean_object* v_snd_6036_; lean_object* v_snd_6037_; lean_object* v_snd_6038_; lean_object* v_fst_6039_; lean_object* v___x_6041_; uint8_t v_isShared_6042_; uint8_t v_isSharedCheck_6146_; 
v_snd_6036_ = lean_ctor_get(v_b_6015_, 1);
lean_inc(v_snd_6036_);
v_snd_6037_ = lean_ctor_get(v_snd_6036_, 1);
lean_inc(v_snd_6037_);
v_snd_6038_ = lean_ctor_get(v_snd_6037_, 1);
lean_inc(v_snd_6038_);
v_fst_6039_ = lean_ctor_get(v_b_6015_, 0);
v_isSharedCheck_6146_ = !lean_is_exclusive(v_b_6015_);
if (v_isSharedCheck_6146_ == 0)
{
lean_object* v_unused_6147_; 
v_unused_6147_ = lean_ctor_get(v_b_6015_, 1);
lean_dec(v_unused_6147_);
v___x_6041_ = v_b_6015_;
v_isShared_6042_ = v_isSharedCheck_6146_;
goto v_resetjp_6040_;
}
else
{
lean_inc(v_fst_6039_);
lean_dec(v_b_6015_);
v___x_6041_ = lean_box(0);
v_isShared_6042_ = v_isSharedCheck_6146_;
goto v_resetjp_6040_;
}
v_resetjp_6040_:
{
lean_object* v_fst_6043_; lean_object* v___x_6045_; uint8_t v_isShared_6046_; uint8_t v_isSharedCheck_6144_; 
v_fst_6043_ = lean_ctor_get(v_snd_6036_, 0);
v_isSharedCheck_6144_ = !lean_is_exclusive(v_snd_6036_);
if (v_isSharedCheck_6144_ == 0)
{
lean_object* v_unused_6145_; 
v_unused_6145_ = lean_ctor_get(v_snd_6036_, 1);
lean_dec(v_unused_6145_);
v___x_6045_ = v_snd_6036_;
v_isShared_6046_ = v_isSharedCheck_6144_;
goto v_resetjp_6044_;
}
else
{
lean_inc(v_fst_6043_);
lean_dec(v_snd_6036_);
v___x_6045_ = lean_box(0);
v_isShared_6046_ = v_isSharedCheck_6144_;
goto v_resetjp_6044_;
}
v_resetjp_6044_:
{
lean_object* v_fst_6047_; lean_object* v___x_6049_; uint8_t v_isShared_6050_; uint8_t v_isSharedCheck_6142_; 
v_fst_6047_ = lean_ctor_get(v_snd_6037_, 0);
v_isSharedCheck_6142_ = !lean_is_exclusive(v_snd_6037_);
if (v_isSharedCheck_6142_ == 0)
{
lean_object* v_unused_6143_; 
v_unused_6143_ = lean_ctor_get(v_snd_6037_, 1);
lean_dec(v_unused_6143_);
v___x_6049_ = v_snd_6037_;
v_isShared_6050_ = v_isSharedCheck_6142_;
goto v_resetjp_6048_;
}
else
{
lean_inc(v_fst_6047_);
lean_dec(v_snd_6037_);
v___x_6049_ = lean_box(0);
v_isShared_6050_ = v_isSharedCheck_6142_;
goto v_resetjp_6048_;
}
v_resetjp_6048_:
{
lean_object* v_array_6051_; lean_object* v_start_6052_; lean_object* v_stop_6053_; uint8_t v___x_6054_; 
v_array_6051_ = lean_ctor_get(v_snd_6038_, 0);
v_start_6052_ = lean_ctor_get(v_snd_6038_, 1);
v_stop_6053_ = lean_ctor_get(v_snd_6038_, 2);
v___x_6054_ = lean_nat_dec_lt(v_start_6052_, v_stop_6053_);
if (v___x_6054_ == 0)
{
lean_object* v___x_6056_; 
if (v_isShared_6050_ == 0)
{
v___x_6056_ = v___x_6049_;
goto v_reusejp_6055_;
}
else
{
lean_object* v_reuseFailAlloc_6065_; 
v_reuseFailAlloc_6065_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6065_, 0, v_fst_6047_);
lean_ctor_set(v_reuseFailAlloc_6065_, 1, v_snd_6038_);
v___x_6056_ = v_reuseFailAlloc_6065_;
goto v_reusejp_6055_;
}
v_reusejp_6055_:
{
lean_object* v___x_6058_; 
if (v_isShared_6046_ == 0)
{
lean_ctor_set(v___x_6045_, 1, v___x_6056_);
v___x_6058_ = v___x_6045_;
goto v_reusejp_6057_;
}
else
{
lean_object* v_reuseFailAlloc_6064_; 
v_reuseFailAlloc_6064_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6064_, 0, v_fst_6043_);
lean_ctor_set(v_reuseFailAlloc_6064_, 1, v___x_6056_);
v___x_6058_ = v_reuseFailAlloc_6064_;
goto v_reusejp_6057_;
}
v_reusejp_6057_:
{
lean_object* v___x_6060_; 
if (v_isShared_6042_ == 0)
{
lean_ctor_set(v___x_6041_, 1, v___x_6058_);
v___x_6060_ = v___x_6041_;
goto v_reusejp_6059_;
}
else
{
lean_object* v_reuseFailAlloc_6063_; 
v_reuseFailAlloc_6063_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6063_, 0, v_fst_6039_);
lean_ctor_set(v_reuseFailAlloc_6063_, 1, v___x_6058_);
v___x_6060_ = v_reuseFailAlloc_6063_;
goto v_reusejp_6059_;
}
v_reusejp_6059_:
{
lean_object* v___x_6061_; lean_object* v___f_6062_; 
v___x_6061_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6061_, 0, v___x_6060_);
v___f_6062_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_6062_, 0, v___x_6061_);
v___y_6022_ = v___f_6062_;
goto v___jp_6021_;
}
}
}
}
else
{
lean_object* v___x_6067_; uint8_t v_isShared_6068_; uint8_t v_isSharedCheck_6138_; 
lean_inc(v_stop_6053_);
lean_inc(v_start_6052_);
lean_inc_ref(v_array_6051_);
v_isSharedCheck_6138_ = !lean_is_exclusive(v_snd_6038_);
if (v_isSharedCheck_6138_ == 0)
{
lean_object* v_unused_6139_; lean_object* v_unused_6140_; lean_object* v_unused_6141_; 
v_unused_6139_ = lean_ctor_get(v_snd_6038_, 2);
lean_dec(v_unused_6139_);
v_unused_6140_ = lean_ctor_get(v_snd_6038_, 1);
lean_dec(v_unused_6140_);
v_unused_6141_ = lean_ctor_get(v_snd_6038_, 0);
lean_dec(v_unused_6141_);
v___x_6067_ = v_snd_6038_;
v_isShared_6068_ = v_isSharedCheck_6138_;
goto v_resetjp_6066_;
}
else
{
lean_dec(v_snd_6038_);
v___x_6067_ = lean_box(0);
v_isShared_6068_ = v_isSharedCheck_6138_;
goto v_resetjp_6066_;
}
v_resetjp_6066_:
{
lean_object* v_array_6069_; lean_object* v_start_6070_; lean_object* v_stop_6071_; lean_object* v___x_6072_; lean_object* v___x_6073_; lean_object* v___x_6074_; lean_object* v___x_6076_; 
v_array_6069_ = lean_ctor_get(v_fst_6047_, 0);
v_start_6070_ = lean_ctor_get(v_fst_6047_, 1);
v_stop_6071_ = lean_ctor_get(v_fst_6047_, 2);
v___x_6072_ = lean_array_fget(v_array_6051_, v_start_6052_);
v___x_6073_ = lean_unsigned_to_nat(1u);
v___x_6074_ = lean_nat_add(v_start_6052_, v___x_6073_);
lean_dec(v_start_6052_);
if (v_isShared_6068_ == 0)
{
lean_ctor_set(v___x_6067_, 1, v___x_6074_);
v___x_6076_ = v___x_6067_;
goto v_reusejp_6075_;
}
else
{
lean_object* v_reuseFailAlloc_6137_; 
v_reuseFailAlloc_6137_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_6137_, 0, v_array_6051_);
lean_ctor_set(v_reuseFailAlloc_6137_, 1, v___x_6074_);
lean_ctor_set(v_reuseFailAlloc_6137_, 2, v_stop_6053_);
v___x_6076_ = v_reuseFailAlloc_6137_;
goto v_reusejp_6075_;
}
v_reusejp_6075_:
{
uint8_t v___x_6077_; 
v___x_6077_ = lean_nat_dec_lt(v_start_6070_, v_stop_6071_);
if (v___x_6077_ == 0)
{
lean_object* v___x_6079_; 
lean_dec(v___x_6072_);
if (v_isShared_6050_ == 0)
{
lean_ctor_set(v___x_6049_, 1, v___x_6076_);
v___x_6079_ = v___x_6049_;
goto v_reusejp_6078_;
}
else
{
lean_object* v_reuseFailAlloc_6088_; 
v_reuseFailAlloc_6088_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6088_, 0, v_fst_6047_);
lean_ctor_set(v_reuseFailAlloc_6088_, 1, v___x_6076_);
v___x_6079_ = v_reuseFailAlloc_6088_;
goto v_reusejp_6078_;
}
v_reusejp_6078_:
{
lean_object* v___x_6081_; 
if (v_isShared_6046_ == 0)
{
lean_ctor_set(v___x_6045_, 1, v___x_6079_);
v___x_6081_ = v___x_6045_;
goto v_reusejp_6080_;
}
else
{
lean_object* v_reuseFailAlloc_6087_; 
v_reuseFailAlloc_6087_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6087_, 0, v_fst_6043_);
lean_ctor_set(v_reuseFailAlloc_6087_, 1, v___x_6079_);
v___x_6081_ = v_reuseFailAlloc_6087_;
goto v_reusejp_6080_;
}
v_reusejp_6080_:
{
lean_object* v___x_6083_; 
if (v_isShared_6042_ == 0)
{
lean_ctor_set(v___x_6041_, 1, v___x_6081_);
v___x_6083_ = v___x_6041_;
goto v_reusejp_6082_;
}
else
{
lean_object* v_reuseFailAlloc_6086_; 
v_reuseFailAlloc_6086_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6086_, 0, v_fst_6039_);
lean_ctor_set(v_reuseFailAlloc_6086_, 1, v___x_6081_);
v___x_6083_ = v_reuseFailAlloc_6086_;
goto v_reusejp_6082_;
}
v_reusejp_6082_:
{
lean_object* v___x_6084_; lean_object* v___f_6085_; 
v___x_6084_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6084_, 0, v___x_6083_);
v___f_6085_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_6085_, 0, v___x_6084_);
v___y_6022_ = v___f_6085_;
goto v___jp_6021_;
}
}
}
}
else
{
lean_object* v___x_6090_; uint8_t v_isShared_6091_; uint8_t v_isSharedCheck_6133_; 
lean_inc(v_stop_6071_);
lean_inc(v_start_6070_);
lean_inc_ref(v_array_6069_);
v_isSharedCheck_6133_ = !lean_is_exclusive(v_fst_6047_);
if (v_isSharedCheck_6133_ == 0)
{
lean_object* v_unused_6134_; lean_object* v_unused_6135_; lean_object* v_unused_6136_; 
v_unused_6134_ = lean_ctor_get(v_fst_6047_, 2);
lean_dec(v_unused_6134_);
v_unused_6135_ = lean_ctor_get(v_fst_6047_, 1);
lean_dec(v_unused_6135_);
v_unused_6136_ = lean_ctor_get(v_fst_6047_, 0);
lean_dec(v_unused_6136_);
v___x_6090_ = v_fst_6047_;
v_isShared_6091_ = v_isSharedCheck_6133_;
goto v_resetjp_6089_;
}
else
{
lean_dec(v_fst_6047_);
v___x_6090_ = lean_box(0);
v_isShared_6091_ = v_isSharedCheck_6133_;
goto v_resetjp_6089_;
}
v_resetjp_6089_:
{
lean_object* v_array_6092_; lean_object* v_start_6093_; lean_object* v_stop_6094_; lean_object* v___x_6095_; lean_object* v___x_6096_; lean_object* v___x_6098_; 
v_array_6092_ = lean_ctor_get(v_fst_6043_, 0);
v_start_6093_ = lean_ctor_get(v_fst_6043_, 1);
v_stop_6094_ = lean_ctor_get(v_fst_6043_, 2);
v___x_6095_ = lean_array_fget(v_array_6069_, v_start_6070_);
v___x_6096_ = lean_nat_add(v_start_6070_, v___x_6073_);
lean_dec(v_start_6070_);
if (v_isShared_6091_ == 0)
{
lean_ctor_set(v___x_6090_, 1, v___x_6096_);
v___x_6098_ = v___x_6090_;
goto v_reusejp_6097_;
}
else
{
lean_object* v_reuseFailAlloc_6132_; 
v_reuseFailAlloc_6132_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_6132_, 0, v_array_6069_);
lean_ctor_set(v_reuseFailAlloc_6132_, 1, v___x_6096_);
lean_ctor_set(v_reuseFailAlloc_6132_, 2, v_stop_6071_);
v___x_6098_ = v_reuseFailAlloc_6132_;
goto v_reusejp_6097_;
}
v_reusejp_6097_:
{
uint8_t v___x_6099_; 
v___x_6099_ = lean_nat_dec_lt(v_start_6093_, v_stop_6094_);
if (v___x_6099_ == 0)
{
lean_object* v___x_6101_; 
lean_dec(v___x_6095_);
lean_dec(v___x_6072_);
if (v_isShared_6050_ == 0)
{
lean_ctor_set(v___x_6049_, 1, v___x_6076_);
lean_ctor_set(v___x_6049_, 0, v___x_6098_);
v___x_6101_ = v___x_6049_;
goto v_reusejp_6100_;
}
else
{
lean_object* v_reuseFailAlloc_6110_; 
v_reuseFailAlloc_6110_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6110_, 0, v___x_6098_);
lean_ctor_set(v_reuseFailAlloc_6110_, 1, v___x_6076_);
v___x_6101_ = v_reuseFailAlloc_6110_;
goto v_reusejp_6100_;
}
v_reusejp_6100_:
{
lean_object* v___x_6103_; 
if (v_isShared_6046_ == 0)
{
lean_ctor_set(v___x_6045_, 1, v___x_6101_);
v___x_6103_ = v___x_6045_;
goto v_reusejp_6102_;
}
else
{
lean_object* v_reuseFailAlloc_6109_; 
v_reuseFailAlloc_6109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6109_, 0, v_fst_6043_);
lean_ctor_set(v_reuseFailAlloc_6109_, 1, v___x_6101_);
v___x_6103_ = v_reuseFailAlloc_6109_;
goto v_reusejp_6102_;
}
v_reusejp_6102_:
{
lean_object* v___x_6105_; 
if (v_isShared_6042_ == 0)
{
lean_ctor_set(v___x_6041_, 1, v___x_6103_);
v___x_6105_ = v___x_6041_;
goto v_reusejp_6104_;
}
else
{
lean_object* v_reuseFailAlloc_6108_; 
v_reuseFailAlloc_6108_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6108_, 0, v_fst_6039_);
lean_ctor_set(v_reuseFailAlloc_6108_, 1, v___x_6103_);
v___x_6105_ = v_reuseFailAlloc_6108_;
goto v_reusejp_6104_;
}
v_reusejp_6104_:
{
lean_object* v___x_6106_; lean_object* v___f_6107_; 
v___x_6106_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6106_, 0, v___x_6105_);
v___f_6107_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_6107_, 0, v___x_6106_);
v___y_6022_ = v___f_6107_;
goto v___jp_6021_;
}
}
}
}
else
{
lean_object* v___x_6112_; uint8_t v_isShared_6113_; uint8_t v_isSharedCheck_6128_; 
lean_inc(v_stop_6094_);
lean_inc(v_start_6093_);
lean_inc_ref(v_array_6092_);
lean_del_object(v___x_6049_);
lean_del_object(v___x_6045_);
lean_del_object(v___x_6041_);
v_isSharedCheck_6128_ = !lean_is_exclusive(v_fst_6043_);
if (v_isSharedCheck_6128_ == 0)
{
lean_object* v_unused_6129_; lean_object* v_unused_6130_; lean_object* v_unused_6131_; 
v_unused_6129_ = lean_ctor_get(v_fst_6043_, 2);
lean_dec(v_unused_6129_);
v_unused_6130_ = lean_ctor_get(v_fst_6043_, 1);
lean_dec(v_unused_6130_);
v_unused_6131_ = lean_ctor_get(v_fst_6043_, 0);
lean_dec(v_unused_6131_);
v___x_6112_ = v_fst_6043_;
v_isShared_6113_ = v_isSharedCheck_6128_;
goto v_resetjp_6111_;
}
else
{
lean_dec(v_fst_6043_);
v___x_6112_ = lean_box(0);
v_isShared_6113_ = v_isSharedCheck_6128_;
goto v_resetjp_6111_;
}
v_resetjp_6111_:
{
lean_object* v___f_6114_; uint8_t v___x_6115_; lean_object* v_remaining_x27_6116_; lean_object* v___x_6117_; lean_object* v___x_6118_; lean_object* v___x_6119_; lean_object* v___f_6120_; lean_object* v___x_6121_; lean_object* v___x_6123_; 
v___f_6114_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___closed__0));
v___x_6115_ = 0;
v_remaining_x27_6116_ = ((lean_object*)(l_Lean_Meta_MatcherApp_refineThrough___lam__0___closed__0));
v___x_6117_ = lean_array_fget_borrowed(v_array_6092_, v_start_6093_);
v___x_6118_ = lean_box(v___x_6115_);
v___x_6119_ = lean_box(v___x_6099_);
lean_inc(v_extraEqualities_6013_);
lean_inc(v_a_6014_);
lean_inc_ref(v_onAlt_6012_);
lean_inc(v___x_6117_);
v___f_6120_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__4___boxed), 15, 8);
lean_closure_set(v___f_6120_, 0, v___x_6117_);
lean_closure_set(v___f_6120_, 1, v_remaining_x27_6116_);
lean_closure_set(v___f_6120_, 2, v_onAlt_6012_);
lean_closure_set(v___f_6120_, 3, v_a_6014_);
lean_closure_set(v___f_6120_, 4, v___x_6118_);
lean_closure_set(v___f_6120_, 5, v___x_6119_);
lean_closure_set(v___f_6120_, 6, v___f_6114_);
lean_closure_set(v___f_6120_, 7, v_extraEqualities_6013_);
v___x_6121_ = lean_nat_add(v_start_6093_, v___x_6073_);
lean_dec(v_start_6093_);
if (v_isShared_6113_ == 0)
{
lean_ctor_set(v___x_6112_, 1, v___x_6121_);
v___x_6123_ = v___x_6112_;
goto v_reusejp_6122_;
}
else
{
lean_object* v_reuseFailAlloc_6127_; 
v_reuseFailAlloc_6127_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_6127_, 0, v_array_6092_);
lean_ctor_set(v_reuseFailAlloc_6127_, 1, v___x_6121_);
lean_ctor_set(v_reuseFailAlloc_6127_, 2, v_stop_6094_);
v___x_6123_ = v_reuseFailAlloc_6127_;
goto v_reusejp_6122_;
}
v_reusejp_6122_:
{
lean_object* v___x_6124_; lean_object* v___x_6125_; lean_object* v___f_6126_; 
v___x_6124_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6124_, 0, v___x_6095_);
v___x_6125_ = lean_box(v___x_6115_);
v___f_6126_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___lam__5___boxed), 13, 8);
lean_closure_set(v___f_6126_, 0, v___x_6072_);
lean_closure_set(v___f_6126_, 1, v___x_6124_);
lean_closure_set(v___f_6126_, 2, v___f_6120_);
lean_closure_set(v___f_6126_, 3, v___x_6125_);
lean_closure_set(v___f_6126_, 4, v_fst_6039_);
lean_closure_set(v___f_6126_, 5, v___x_6098_);
lean_closure_set(v___f_6126_, 6, v___x_6076_);
lean_closure_set(v___f_6126_, 7, v___x_6123_);
v___y_6022_ = v___f_6126_;
goto v___jp_6021_;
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
}
}
}
v___jp_6021_:
{
lean_object* v___x_6023_; 
lean_inc(v___y_6019_);
lean_inc_ref(v___y_6018_);
lean_inc(v___y_6017_);
lean_inc_ref(v___y_6016_);
v___x_6023_ = lean_apply_5(v___y_6022_, v___y_6016_, v___y_6017_, v___y_6018_, v___y_6019_, lean_box(0));
if (lean_ptr_tag(v___x_6023_) == 0)
{
lean_object* v_a_6024_; 
v_a_6024_ = lean_ctor_get(v___x_6023_, 0);
lean_inc(v_a_6024_);
lean_dec_ref_known(v___x_6023_, 1);
if (lean_obj_tag(v_a_6024_) == 0)
{
lean_object* v_a_6025_; uint8_t v_tag_6026_; 
lean_dec(v_a_6014_);
lean_dec(v_extraEqualities_6013_);
lean_dec_ref(v_onAlt_6012_);
v_a_6025_ = lean_ctor_get(v_a_6024_, 0);
lean_inc(v_a_6025_);
lean_dec_ref_known(v_a_6024_, 1);
v_tag_6026_ = 0;
struct lean_results_1 _res = {v_a_6025_, v_tag_6026_};
return _res;
}
else
{
lean_object* v_a_6027_; lean_object* v___x_6028_; lean_object* v___x_6029_; 
v_a_6027_ = lean_ctor_get(v_a_6024_, 0);
lean_inc(v_a_6027_);
lean_dec_ref_known(v_a_6024_, 1);
v___x_6028_ = lean_unsigned_to_nat(1u);
v___x_6029_ = lean_nat_add(v_a_6014_, v___x_6028_);
lean_dec(v_a_6014_);
v_a_6014_ = v___x_6029_;
v_b_6015_ = v_a_6027_;
goto _start;
}
}
else
{
lean_object* v_a_6032_; uint8_t v_tag_6033_; 
lean_dec(v_a_6014_);
lean_dec(v_extraEqualities_6013_);
lean_dec_ref(v_onAlt_6012_);
v_a_6032_ = lean_ctor_get(v___x_6023_, 0);
lean_inc(v_a_6032_);
lean_dec_ref_known(v___x_6023_, 1);
v_tag_6033_ = 1;
struct lean_results_1 _res = {v_a_6032_, v_tag_6033_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg___boxed(lean_object* v_upperBound_6148_, lean_object* v_onAlt_6149_, lean_object* v_extraEqualities_6150_, lean_object* v_a_6151_, lean_object* v_b_6152_, lean_object* v___y_6153_, lean_object* v___y_6154_, lean_object* v___y_6155_, lean_object* v___y_6156_, lean_object* v___y_6157_){
_start:
{
lean_object* v_res_6158_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg(v_upperBound_6148_, v_onAlt_6149_, v_extraEqualities_6150_, v_a_6151_, v_b_6152_, v___y_6153_, v___y_6154_, v___y_6155_, v___y_6156_);
v_res_6158_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6158_, 0, _res.v0);
}
lean_dec(v___y_6156_);
lean_dec_ref(v___y_6155_);
lean_dec(v___y_6154_);
lean_dec_ref(v___y_6153_);
lean_dec(v_upperBound_6148_);
return v_res_6158_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__16___redArg(lean_object* v_declName_6159_, lean_object* v___y_6160_){
_start:
{
lean_object* v___x_6162_; lean_object* v_env_6163_; lean_object* v___x_6164_; uint8_t v_tag_6165_; 
v___x_6162_ = lean_st_ref_get(v___y_6160_);
v_env_6163_ = lean_ctor_get(v___x_6162_, 0);
lean_inc_ref(v_env_6163_);
lean_dec(v___x_6162_);
v___x_6164_ = l_Lean_Meta_Match_Extension_getMatcherInfo_x3f(v_env_6163_, v_declName_6159_);
lean_dec_ref(v_env_6163_);
v_tag_6165_ = 0;
struct lean_results_1 _res = {v___x_6164_, v_tag_6165_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__16___redArg___boxed(lean_object* v_declName_6166_, lean_object* v___y_6167_, lean_object* v___y_6168_){
_start:
{
lean_object* v_res_6169_; 
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__16___redArg(v_declName_6166_, v___y_6167_);
v_res_6169_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6169_, 0, _res.v0);
}
lean_dec(v___y_6167_);
return v_res_6169_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4(lean_object* v_matcherApp_6172_, uint8_t v_useSplitter_6173_, uint8_t v_addEqualities_6174_, lean_object* v_onParams_6175_, lean_object* v_onMotive_6176_, lean_object* v_onAlt_6177_, lean_object* v_onRemaining_6178_, lean_object* v___y_6179_, lean_object* v___y_6180_, lean_object* v___y_6181_, lean_object* v___y_6182_){
_start:
{
lean_object* v___x_6184_; lean_object* v_env_6185_; lean_object* v_toMatcherInfo_6186_; lean_object* v_matcherName_6187_; lean_object* v_matcherLevels_6188_; lean_object* v_params_6189_; lean_object* v_motive_6190_; lean_object* v_discrs_6191_; lean_object* v_alts_6192_; lean_object* v_remaining_6193_; lean_object* v___y_6195_; lean_object* v___y_6196_; lean_object* v___y_6197_; lean_object* v___y_6198_; lean_object* v___y_6199_; lean_object* v___y_6200_; lean_object* v___y_6201_; lean_object* v___y_6202_; lean_object* v___y_6203_; lean_object* v___y_6204_; lean_object* v___y_6205_; lean_object* v___y_6206_; lean_object* v___y_6207_; uint8_t v_isCasesOn_6260_; lean_object* v___y_6262_; lean_object* v___y_6263_; lean_object* v___y_6264_; lean_object* v___y_6265_; lean_object* v___y_6266_; lean_object* v___y_6267_; size_t v___y_6268_; lean_object* v_matcherLevels_6269_; lean_object* v___y_6270_; lean_object* v___y_6271_; lean_object* v___y_6272_; lean_object* v___y_6273_; lean_object* v_numDiscrEqs_6406_; lean_object* v___y_6407_; lean_object* v___y_6408_; lean_object* v___y_6409_; lean_object* v___y_6410_; 
v___x_6184_ = lean_st_ref_get(v___y_6182_);
v_env_6185_ = lean_ctor_get(v___x_6184_, 0);
lean_inc_ref(v_env_6185_);
lean_dec(v___x_6184_);
v_toMatcherInfo_6186_ = lean_ctor_get(v_matcherApp_6172_, 0);
lean_inc_ref(v_toMatcherInfo_6186_);
v_matcherName_6187_ = lean_ctor_get(v_matcherApp_6172_, 1);
lean_inc_n(v_matcherName_6187_, 2);
v_matcherLevels_6188_ = lean_ctor_get(v_matcherApp_6172_, 2);
v_params_6189_ = lean_ctor_get(v_matcherApp_6172_, 3);
v_motive_6190_ = lean_ctor_get(v_matcherApp_6172_, 4);
v_discrs_6191_ = lean_ctor_get(v_matcherApp_6172_, 5);
v_alts_6192_ = lean_ctor_get(v_matcherApp_6172_, 6);
lean_inc_ref(v_alts_6192_);
v_remaining_6193_ = lean_ctor_get(v_matcherApp_6172_, 7);
lean_inc_ref(v_remaining_6193_);
v_isCasesOn_6260_ = l_Lean_isCasesOnRecursor(v_env_6185_, v_matcherName_6187_);
lean_dec_ref(v_env_6185_);
if (v_isCasesOn_6260_ == 0)
{
lean_object* v___y_6440_; uint8_t v___y_6441_; 
lean_inc(v_matcherName_6187_);
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__16___redArg(v_matcherName_6187_, v___y_6182_);
v___y_6440_ = _res.v0;
v___y_6441_ = _res.v1;
}
if (!lean_is_scalar(v___y_6440_))
{
lean_object* v_val_6450_; lean_object* v___x_6451_; 
v_val_6450_ = lean_ctor_get(v___y_6440_, 0);
lean_inc(v_val_6450_);
lean_dec_ref_known(v___y_6440_, 1);
v___x_6451_ = l_Lean_Meta_Match_MatcherInfo_getNumDiscrEqs(v_val_6450_);
lean_dec(v_val_6450_);
v_numDiscrEqs_6406_ = v___x_6451_;
v___y_6407_ = v___y_6179_;
v___y_6408_ = v___y_6180_;
v___y_6409_ = v___y_6181_;
v___y_6410_ = v___y_6182_;
goto v___jp_6405_;
}
else
{
lean_object* v___x_6442_; lean_object* v___x_6443_; lean_object* v___x_6444_; lean_object* v___x_6445_; lean_object* v___x_6446_; lean_object* v___y_6447_; uint8_t v___y_6448_; uint8_t v_tag_6449_; 
lean_dec_ref(v_remaining_6193_);
lean_dec_ref(v_alts_6192_);
lean_dec_ref(v_toMatcherInfo_6186_);
lean_dec_ref(v_onRemaining_6178_);
lean_dec_ref(v_onAlt_6177_);
lean_dec_ref(v_onMotive_6176_);
lean_dec_ref(v_onParams_6175_);
lean_dec_ref(v_matcherApp_6172_);
v___x_6442_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__1, &l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__1_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__1);
v___x_6443_ = l_Lean_MessageData_ofName(v_matcherName_6187_);
v___x_6444_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6444_, 0, v___x_6442_);
lean_ctor_set(v___x_6444_, 1, v___x_6443_);
v___x_6445_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__3, &l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__3_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__63___closed__3);
v___x_6446_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6446_, 0, v___x_6444_);
lean_ctor_set(v___x_6446_, 1, v___x_6445_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_updateAlts_spec__0___redArg(v___x_6446_, v___y_6179_, v___y_6180_, v___y_6181_, v___y_6182_);
v___y_6447_ = _res.v0;
v___y_6448_ = _res.v1;
}
v_tag_6449_ = 1;
struct lean_results_1 _res = {v___y_6447_, v_tag_6449_};
return _res;
}
}
else
{
lean_object* v___x_6452_; 
v___x_6452_ = lean_unsigned_to_nat(0u);
v_numDiscrEqs_6406_ = v___x_6452_;
v___y_6407_ = v___y_6179_;
v___y_6408_ = v___y_6180_;
v___y_6409_ = v___y_6181_;
v___y_6410_ = v___y_6182_;
goto v___jp_6405_;
}
v___jp_6194_:
{
lean_object* v___x_6208_; lean_object* v___x_6209_; lean_object* v_aux_6210_; lean_object* v_aux_6211_; lean_object* v_aux_6212_; lean_object* v___x_6213_; lean_object* v___x_6214_; lean_object* v___x_6215_; lean_object* v___f_6216_; uint8_t v___x_6217_; lean_object* v___x_6218_; lean_object* v___x_6219_; lean_object* v___y_6220_; uint8_t v___y_6221_; 
lean_inc_ref(v___y_6198_);
v___x_6208_ = lean_array_to_list(v___y_6198_);
lean_inc(v_matcherName_6187_);
v___x_6209_ = l_Lean_mkConst(v_matcherName_6187_, v___x_6208_);
v_aux_6210_ = l_Lean_mkAppN(v___x_6209_, v___y_6199_);
lean_inc_ref(v___y_6207_);
v_aux_6211_ = l_Lean_Expr_app___override(v_aux_6210_, v___y_6207_);
v_aux_6212_ = l_Lean_mkAppN(v_aux_6211_, v___y_6204_);
v___x_6213_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__1, &l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__1_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__1);
lean_inc_ref_n(v_aux_6212_, 2);
v___x_6214_ = l_Lean_indentExpr(v_aux_6212_);
v___x_6215_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6215_, 0, v___x_6213_);
lean_ctor_set(v___x_6215_, 1, v___x_6214_);
v___f_6216_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__32), 2, 1);
lean_closure_set(v___f_6216_, 0, v___x_6215_);
v___x_6217_ = 0;
v___x_6218_ = lean_box(v___x_6217_);
v___x_6219_ = lean_alloc_closure((void*)(l_Lean_Meta_check___boxed), 7, 2);
lean_closure_set(v___x_6219_, 0, v_aux_6212_);
lean_closure_set(v___x_6219_, 1, v___x_6218_);
{
struct lean_results_1 _res = l_Lean_Meta_mapErrorImp___redArg(v___x_6219_, v___f_6216_, v___y_6202_, v___y_6200_, v___y_6206_, v___y_6201_);
v___y_6220_ = _res.v0;
v___y_6221_ = _res.v1;
}
if (v___y_6221_ == 0)
{
lean_object* v___x_6222_; lean_object* v___y_6223_; uint8_t v___y_6224_; 
lean_dec(v___y_6220_);
v___x_6222_ = lean_array_get_size(v_alts_6192_);
{
struct lean_results_1 _res = l_Lean_Meta_inferArgumentTypesN(v___x_6222_, v_aux_6212_, v___y_6202_, v___y_6200_, v___y_6206_, v___y_6201_);
v___y_6223_ = _res.v0;
v___y_6224_ = _res.v1;
}
if (v___y_6224_ == 0)
{
lean_object* v___x_6225_; lean_object* v___x_6226_; lean_object* v___x_6227_; lean_object* v___x_6228_; lean_object* v___x_6229_; lean_object* v___x_6230_; lean_object* v___x_6231_; lean_object* v___x_6232_; lean_object* v___x_6233_; lean_object* v___y_6234_; uint8_t v___y_6235_; 
v___x_6225_ = l_Lean_Meta_MatcherApp_altNumParams(v_matcherApp_6172_);
v___x_6226_ = lean_array_get_size(v___x_6225_);
v___x_6227_ = lean_array_get_size(v___y_6223_);
lean_inc_n(v___y_6205_, 3);
v___x_6228_ = l_Array_toSubarray___redArg(v_alts_6192_, v___y_6205_, v___x_6222_);
v___x_6229_ = l_Array_toSubarray___redArg(v___x_6225_, v___y_6205_, v___x_6226_);
v___x_6230_ = l_Array_toSubarray___redArg(v___y_6223_, v___y_6205_, v___x_6227_);
v___x_6231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6231_, 0, v___x_6229_);
lean_ctor_set(v___x_6231_, 1, v___x_6230_);
v___x_6232_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6232_, 0, v___x_6228_);
lean_ctor_set(v___x_6232_, 1, v___x_6231_);
lean_inc_ref(v___y_6195_);
v___x_6233_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6233_, 0, v___y_6195_);
lean_ctor_set(v___x_6233_, 1, v___x_6232_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg(v___x_6222_, v_onAlt_6177_, v___y_6196_, v___y_6205_, v___x_6233_, v___y_6202_, v___y_6200_, v___y_6206_, v___y_6201_);
v___y_6234_ = _res.v0;
v___y_6235_ = _res.v1;
}
if (v___y_6235_ == 0)
{
lean_object* v_fst_6236_; lean_object* v___x_6237_; 
v_fst_6236_ = lean_ctor_get(v___y_6234_, 0);
lean_inc(v_fst_6236_);
lean_dec(v___y_6234_);
lean_inc(v___y_6201_);
lean_inc_ref(v___y_6206_);
lean_inc(v___y_6200_);
lean_inc_ref(v___y_6202_);
v___x_6237_ = lean_apply_6(v_onRemaining_6178_, v_remaining_6193_, v___y_6202_, v___y_6200_, v___y_6206_, v___y_6201_, lean_box(0));
if (lean_ptr_tag(v___x_6237_) == 0)
{
lean_object* v_a_6238_; lean_object* v_numParams_6239_; lean_object* v_numDiscrs_6240_; lean_object* v_altInfos_6241_; lean_object* v_uElimPos_x3f_6242_; lean_object* v_overlaps_6243_; lean_object* v___x_6245_; uint8_t v_isShared_6246_; uint8_t v_isSharedCheck_6253_; 
v_a_6238_ = lean_ctor_get(v___x_6237_, 0);
lean_inc(v_a_6238_);
lean_dec_ref_known(v___x_6237_, 1);
v_numParams_6239_ = lean_ctor_get(v_toMatcherInfo_6186_, 0);
v_numDiscrs_6240_ = lean_ctor_get(v_toMatcherInfo_6186_, 1);
v_altInfos_6241_ = lean_ctor_get(v_toMatcherInfo_6186_, 2);
v_uElimPos_x3f_6242_ = lean_ctor_get(v_toMatcherInfo_6186_, 3);
v_overlaps_6243_ = lean_ctor_get(v_toMatcherInfo_6186_, 5);
v_isSharedCheck_6253_ = !lean_is_exclusive(v_toMatcherInfo_6186_);
if (v_isSharedCheck_6253_ == 0)
{
lean_object* v_unused_6254_; 
v_unused_6254_ = lean_ctor_get(v_toMatcherInfo_6186_, 4);
lean_dec(v_unused_6254_);
v___x_6245_ = v_toMatcherInfo_6186_;
v_isShared_6246_ = v_isSharedCheck_6253_;
goto v_resetjp_6244_;
}
else
{
lean_inc(v_overlaps_6243_);
lean_inc(v_uElimPos_x3f_6242_);
lean_inc(v_altInfos_6241_);
lean_inc(v_numDiscrs_6240_);
lean_inc(v_numParams_6239_);
lean_dec(v_toMatcherInfo_6186_);
v___x_6245_ = lean_box(0);
v_isShared_6246_ = v_isSharedCheck_6253_;
goto v_resetjp_6244_;
}
v_resetjp_6244_:
{
lean_object* v_remaining_x27_6247_; lean_object* v___x_6249_; 
v_remaining_x27_6247_ = l_Array_append___redArg(v___y_6197_, v_a_6238_);
lean_dec(v_a_6238_);
if (v_isShared_6246_ == 0)
{
lean_ctor_set(v___x_6245_, 4, v___y_6203_);
v___x_6249_ = v___x_6245_;
goto v_reusejp_6248_;
}
else
{
lean_object* v_reuseFailAlloc_6252_; 
v_reuseFailAlloc_6252_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_6252_, 0, v_numParams_6239_);
lean_ctor_set(v_reuseFailAlloc_6252_, 1, v_numDiscrs_6240_);
lean_ctor_set(v_reuseFailAlloc_6252_, 2, v_altInfos_6241_);
lean_ctor_set(v_reuseFailAlloc_6252_, 3, v_uElimPos_x3f_6242_);
lean_ctor_set(v_reuseFailAlloc_6252_, 4, v___y_6203_);
lean_ctor_set(v_reuseFailAlloc_6252_, 5, v_overlaps_6243_);
v___x_6249_ = v_reuseFailAlloc_6252_;
goto v_reusejp_6248_;
}
v_reusejp_6248_:
{
lean_object* v___x_6250_; uint8_t v_tag_6251_; 
v___x_6250_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_6250_, 0, v___x_6249_);
lean_ctor_set(v___x_6250_, 1, v_matcherName_6187_);
lean_ctor_set(v___x_6250_, 2, v___y_6198_);
lean_ctor_set(v___x_6250_, 3, v___y_6199_);
lean_ctor_set(v___x_6250_, 4, v___y_6207_);
lean_ctor_set(v___x_6250_, 5, v___y_6204_);
lean_ctor_set(v___x_6250_, 6, v_fst_6236_);
lean_ctor_set(v___x_6250_, 7, v_remaining_x27_6247_);
v_tag_6251_ = 0;
struct lean_results_1 _res = {v___x_6250_, v_tag_6251_};
return _res;
}
}
}
else
{
lean_object* v_a_6255_; uint8_t v_tag_6256_; 
lean_dec(v_fst_6236_);
lean_dec_ref(v___y_6207_);
lean_dec_ref(v___y_6204_);
lean_dec_ref(v___y_6203_);
lean_dec_ref(v___y_6199_);
lean_dec_ref(v___y_6198_);
lean_dec(v___y_6197_);
lean_dec(v_matcherName_6187_);
lean_dec_ref(v_toMatcherInfo_6186_);
v_a_6255_ = lean_ctor_get(v___x_6237_, 0);
lean_inc(v_a_6255_);
lean_dec_ref_known(v___x_6237_, 1);
v_tag_6256_ = 1;
struct lean_results_1 _res = {v_a_6255_, v_tag_6256_};
return _res;
}
}
else
{
uint8_t v_tag_6257_; 
lean_dec_ref(v___y_6207_);
lean_dec_ref(v___y_6204_);
lean_dec_ref(v___y_6203_);
lean_dec_ref(v___y_6199_);
lean_dec_ref(v___y_6198_);
lean_dec(v___y_6197_);
lean_dec_ref(v_remaining_6193_);
lean_dec(v_matcherName_6187_);
lean_dec_ref(v_toMatcherInfo_6186_);
lean_dec_ref(v_onRemaining_6178_);
v_tag_6257_ = 1;
struct lean_results_1 _res = {v___y_6234_, v_tag_6257_};
return _res;
}
}
else
{
uint8_t v_tag_6258_; 
lean_dec_ref(v___y_6207_);
lean_dec(v___y_6205_);
lean_dec_ref(v___y_6204_);
lean_dec_ref(v___y_6203_);
lean_dec_ref(v___y_6199_);
lean_dec_ref(v___y_6198_);
lean_dec(v___y_6197_);
lean_dec(v___y_6196_);
lean_dec_ref(v_remaining_6193_);
lean_dec_ref(v_alts_6192_);
lean_dec(v_matcherName_6187_);
lean_dec_ref(v_toMatcherInfo_6186_);
lean_dec_ref(v_onRemaining_6178_);
lean_dec_ref(v_onAlt_6177_);
lean_dec_ref(v_matcherApp_6172_);
v_tag_6258_ = 1;
struct lean_results_1 _res = {v___y_6223_, v_tag_6258_};
return _res;
}
}
else
{
uint8_t v_tag_6259_; 
lean_dec_ref(v_aux_6212_);
lean_dec_ref(v___y_6207_);
lean_dec(v___y_6205_);
lean_dec_ref(v___y_6204_);
lean_dec_ref(v___y_6203_);
lean_dec_ref(v___y_6199_);
lean_dec_ref(v___y_6198_);
lean_dec(v___y_6197_);
lean_dec(v___y_6196_);
lean_dec_ref(v_remaining_6193_);
lean_dec_ref(v_alts_6192_);
lean_dec(v_matcherName_6187_);
lean_dec_ref(v_toMatcherInfo_6186_);
lean_dec_ref(v_onRemaining_6178_);
lean_dec_ref(v_onAlt_6177_);
lean_dec_ref(v_matcherApp_6172_);
v_tag_6259_ = 1;
struct lean_results_1 _res = {v___y_6220_, v_tag_6259_};
return _res;
}
}
v___jp_6261_:
{
lean_object* v___x_6274_; lean_object* v_remaining_x27_6275_; lean_object* v___x_6276_; lean_object* v___x_6277_; lean_object* v___x_6278_; lean_object* v___x_6279_; lean_object* v___x_6280_; lean_object* v___x_6281_; size_t v_sz_6282_; lean_object* v___y_6283_; uint8_t v___y_6284_; 
v___x_6274_ = lean_unsigned_to_nat(0u);
v_remaining_x27_6275_ = ((lean_object*)(l_Lean_Meta_MatcherApp_refineThrough___lam__0___closed__0));
v___x_6276_ = l_Array_reverse___redArg(v___y_6264_);
v___x_6277_ = lean_array_get_size(v___x_6276_);
v___x_6278_ = l_Array_toSubarray___redArg(v___x_6276_, v___x_6274_, v___x_6277_);
lean_inc_ref(v___y_6263_);
v___x_6279_ = l_Array_reverse___redArg(v___y_6263_);
v___x_6280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6280_, 0, v___x_6274_);
lean_ctor_set(v___x_6280_, 1, v___x_6278_);
v___x_6281_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6281_, 0, v_remaining_x27_6275_);
lean_ctor_set(v___x_6281_, 1, v___x_6280_);
v_sz_6282_ = lean_array_size(v___x_6279_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__9(v___x_6279_, v_sz_6282_, v___y_6268_, v___x_6281_, v___y_6270_, v___y_6271_, v___y_6272_, v___y_6273_);
v___y_6283_ = _res.v0;
v___y_6284_ = _res.v1;
}
lean_dec_ref(v___x_6279_);
if (v___y_6284_ == 0)
{
lean_object* v_snd_6285_; 
v_snd_6285_ = lean_ctor_get(v___y_6283_, 1);
lean_inc(v_snd_6285_);
if (v_useSplitter_6173_ == 0)
{
lean_object* v_fst_6286_; lean_object* v_fst_6287_; 
lean_dec(v___y_6267_);
v_fst_6286_ = lean_ctor_get(v___y_6283_, 0);
lean_inc(v_fst_6286_);
lean_dec(v___y_6283_);
v_fst_6287_ = lean_ctor_get(v_snd_6285_, 0);
lean_inc(v_fst_6287_);
lean_dec(v_snd_6285_);
v___y_6195_ = v_remaining_x27_6275_;
v___y_6196_ = v_fst_6287_;
v___y_6197_ = v_fst_6286_;
v___y_6198_ = v_matcherLevels_6269_;
v___y_6199_ = v___y_6265_;
v___y_6200_ = v___y_6271_;
v___y_6201_ = v___y_6273_;
v___y_6202_ = v___y_6270_;
v___y_6203_ = v___y_6262_;
v___y_6204_ = v___y_6263_;
v___y_6205_ = v___x_6274_;
v___y_6206_ = v___y_6272_;
v___y_6207_ = v___y_6266_;
goto v___jp_6194_;
}
else
{
if (v_isCasesOn_6260_ == 0)
{
lean_object* v___x_6289_; uint8_t v_isShared_6290_; uint8_t v_isSharedCheck_6393_; 
v_isSharedCheck_6393_ = !lean_is_exclusive(v_matcherApp_6172_);
if (v_isSharedCheck_6393_ == 0)
{
lean_object* v_unused_6394_; lean_object* v_unused_6395_; lean_object* v_unused_6396_; lean_object* v_unused_6397_; lean_object* v_unused_6398_; lean_object* v_unused_6399_; lean_object* v_unused_6400_; lean_object* v_unused_6401_; 
v_unused_6394_ = lean_ctor_get(v_matcherApp_6172_, 7);
lean_dec(v_unused_6394_);
v_unused_6395_ = lean_ctor_get(v_matcherApp_6172_, 6);
lean_dec(v_unused_6395_);
v_unused_6396_ = lean_ctor_get(v_matcherApp_6172_, 5);
lean_dec(v_unused_6396_);
v_unused_6397_ = lean_ctor_get(v_matcherApp_6172_, 4);
lean_dec(v_unused_6397_);
v_unused_6398_ = lean_ctor_get(v_matcherApp_6172_, 3);
lean_dec(v_unused_6398_);
v_unused_6399_ = lean_ctor_get(v_matcherApp_6172_, 2);
lean_dec(v_unused_6399_);
v_unused_6400_ = lean_ctor_get(v_matcherApp_6172_, 1);
lean_dec(v_unused_6400_);
v_unused_6401_ = lean_ctor_get(v_matcherApp_6172_, 0);
lean_dec(v_unused_6401_);
v___x_6289_ = v_matcherApp_6172_;
v_isShared_6290_ = v_isSharedCheck_6393_;
goto v_resetjp_6288_;
}
else
{
lean_dec(v_matcherApp_6172_);
v___x_6289_ = lean_box(0);
v_isShared_6290_ = v_isSharedCheck_6393_;
goto v_resetjp_6288_;
}
v_resetjp_6288_:
{
lean_object* v_fst_6291_; lean_object* v___x_6293_; uint8_t v_isShared_6294_; uint8_t v_isSharedCheck_6391_; 
v_fst_6291_ = lean_ctor_get(v___y_6283_, 0);
v_isSharedCheck_6391_ = !lean_is_exclusive(v___y_6283_);
if (v_isSharedCheck_6391_ == 0)
{
lean_object* v_unused_6392_; 
v_unused_6392_ = lean_ctor_get(v___y_6283_, 1);
lean_dec(v_unused_6392_);
v___x_6293_ = v___y_6283_;
v_isShared_6294_ = v_isSharedCheck_6391_;
goto v_resetjp_6292_;
}
else
{
lean_inc(v_fst_6291_);
lean_dec(v___y_6283_);
v___x_6293_ = lean_box(0);
v_isShared_6294_ = v_isSharedCheck_6391_;
goto v_resetjp_6292_;
}
v_resetjp_6292_:
{
lean_object* v_fst_6295_; lean_object* v___x_6297_; uint8_t v_isShared_6298_; uint8_t v_isSharedCheck_6389_; 
v_fst_6295_ = lean_ctor_get(v_snd_6285_, 0);
v_isSharedCheck_6389_ = !lean_is_exclusive(v_snd_6285_);
if (v_isSharedCheck_6389_ == 0)
{
lean_object* v_unused_6390_; 
v_unused_6390_ = lean_ctor_get(v_snd_6285_, 1);
lean_dec(v_unused_6390_);
v___x_6297_ = v_snd_6285_;
v_isShared_6298_ = v_isSharedCheck_6389_;
goto v_resetjp_6296_;
}
else
{
lean_inc(v_fst_6295_);
lean_dec(v_snd_6285_);
v___x_6297_ = lean_box(0);
v_isShared_6298_ = v_isSharedCheck_6389_;
goto v_resetjp_6296_;
}
v_resetjp_6296_:
{
lean_object* v___x_6299_; lean_object* v___x_6300_; lean_object* v_aux1_6301_; lean_object* v_aux1_6302_; lean_object* v_aux1_6303_; lean_object* v___x_6304_; lean_object* v___x_6305_; lean_object* v___x_6306_; lean_object* v___x_6307_; lean_object* v___x_6308_; lean_object* v___f_6309_; uint8_t v___x_6310_; lean_object* v___x_6311_; lean_object* v___x_6312_; lean_object* v___y_6313_; uint8_t v___y_6314_; 
v___x_6299_ = lean_array_to_list(v_matcherLevels_6269_);
lean_inc(v___x_6299_);
lean_inc(v_matcherName_6187_);
v___x_6300_ = l_Lean_mkConst(v_matcherName_6187_, v___x_6299_);
v_aux1_6301_ = l_Lean_mkAppN(v___x_6300_, v___y_6265_);
lean_inc_ref(v___y_6266_);
v_aux1_6302_ = l_Lean_Expr_app___override(v_aux1_6301_, v___y_6266_);
v_aux1_6303_ = l_Lean_mkAppN(v_aux1_6302_, v___y_6263_);
v___x_6304_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__3, &l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__3_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__3);
lean_inc_ref_n(v_aux1_6303_, 2);
v___x_6305_ = l_Lean_indentExpr(v_aux1_6303_);
v___x_6306_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6306_, 0, v___x_6304_);
lean_ctor_set(v___x_6306_, 1, v___x_6305_);
v___x_6307_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__5, &l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__5_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__55___closed__5);
v___x_6308_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6308_, 0, v___x_6306_);
lean_ctor_set(v___x_6308_, 1, v___x_6307_);
v___f_6309_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__32), 2, 1);
lean_closure_set(v___f_6309_, 0, v___x_6308_);
v___x_6310_ = 0;
v___x_6311_ = lean_box(v___x_6310_);
v___x_6312_ = lean_alloc_closure((void*)(l_Lean_Meta_check___boxed), 7, 2);
lean_closure_set(v___x_6312_, 0, v_aux1_6303_);
lean_closure_set(v___x_6312_, 1, v___x_6311_);
{
struct lean_results_1 _res = l_Lean_Meta_mapErrorImp___redArg(v___x_6312_, v___f_6309_, v___y_6270_, v___y_6271_, v___y_6272_, v___y_6273_);
v___y_6313_ = _res.v0;
v___y_6314_ = _res.v1;
}
if (v___y_6314_ == 0)
{
lean_object* v___x_6315_; lean_object* v___y_6316_; uint8_t v___y_6317_; 
lean_dec(v___y_6313_);
v___x_6315_ = lean_array_get_size(v_alts_6192_);
{
struct lean_results_1 _res = l_Lean_Meta_inferArgumentTypesN(v___x_6315_, v_aux1_6303_, v___y_6270_, v___y_6271_, v___y_6272_, v___y_6273_);
v___y_6316_ = _res.v0;
v___y_6317_ = _res.v1;
}
if (v___y_6317_ == 0)
{
lean_object* v___y_6318_; uint8_t v___y_6319_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_getSplitter(v_matcherName_6187_, v___x_6299_, v___y_6270_, v___y_6271_, v___y_6272_, v___y_6273_);
v___y_6318_ = _res.v0;
v___y_6319_ = _res.v1;
}
if (v___y_6319_ == 0)
{
lean_object* v_name_6320_; lean_object* v_levels_6321_; lean_object* v_uElimPos_x3f_6322_; lean_object* v_altInfos_6323_; lean_object* v___x_6324_; lean_object* v_aux2_6325_; lean_object* v_aux2_6326_; lean_object* v_aux2_6327_; lean_object* v___x_6328_; lean_object* v___x_6329_; lean_object* v___x_6330_; lean_object* v___x_6331_; lean_object* v___f_6332_; lean_object* v___x_6333_; lean_object* v___x_6334_; lean_object* v___y_6335_; uint8_t v___y_6336_; 
v_name_6320_ = lean_ctor_get(v___y_6318_, 0);
lean_inc_n(v_name_6320_, 2);
v_levels_6321_ = lean_ctor_get(v___y_6318_, 1);
lean_inc_n(v_levels_6321_, 2);
v_uElimPos_x3f_6322_ = lean_ctor_get(v___y_6318_, 2);
lean_inc(v_uElimPos_x3f_6322_);
v_altInfos_6323_ = lean_ctor_get(v___y_6318_, 3);
lean_inc_ref(v_altInfos_6323_);
lean_dec(v___y_6318_);
v___x_6324_ = l_Lean_mkConst(v_name_6320_, v_levels_6321_);
v_aux2_6325_ = l_Lean_mkAppN(v___x_6324_, v___y_6265_);
lean_inc_ref(v___y_6266_);
v_aux2_6326_ = l_Lean_Expr_app___override(v_aux2_6325_, v___y_6266_);
v_aux2_6327_ = l_Lean_mkAppN(v_aux2_6326_, v___y_6263_);
v___x_6328_ = lean_obj_once(&l_Lean_Meta_MatcherApp_transform___redArg___lam__53___closed__1, &l_Lean_Meta_MatcherApp_transform___redArg___lam__53___closed__1_once, _init_l_Lean_Meta_MatcherApp_transform___redArg___lam__53___closed__1);
lean_inc_ref_n(v_aux2_6327_, 2);
v___x_6329_ = l_Lean_indentExpr(v_aux2_6327_);
v___x_6330_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6330_, 0, v___x_6328_);
lean_ctor_set(v___x_6330_, 1, v___x_6329_);
v___x_6331_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6331_, 0, v___x_6330_);
lean_ctor_set(v___x_6331_, 1, v___x_6307_);
v___f_6332_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___redArg___lam__32), 2, 1);
lean_closure_set(v___f_6332_, 0, v___x_6331_);
v___x_6333_ = lean_box(v___x_6310_);
v___x_6334_ = lean_alloc_closure((void*)(l_Lean_Meta_check___boxed), 7, 2);
lean_closure_set(v___x_6334_, 0, v_aux2_6327_);
lean_closure_set(v___x_6334_, 1, v___x_6333_);
{
struct lean_results_1 _res = l_Lean_Meta_mapErrorImp___redArg(v___x_6334_, v___f_6332_, v___y_6270_, v___y_6271_, v___y_6272_, v___y_6273_);
v___y_6335_ = _res.v0;
v___y_6336_ = _res.v1;
}
if (v___y_6336_ == 0)
{
lean_object* v___y_6337_; uint8_t v___y_6338_; 
lean_dec(v___y_6335_);
{
struct lean_results_1 _res = l_Lean_Meta_inferArgumentTypesN(v___x_6315_, v_aux2_6327_, v___y_6270_, v___y_6271_, v___y_6272_, v___y_6273_);
v___y_6337_ = _res.v0;
v___y_6338_ = _res.v1;
}
if (v___y_6338_ == 0)
{
lean_object* v_numParams_6339_; lean_object* v_numDiscrs_6340_; lean_object* v_altInfos_6341_; lean_object* v_overlaps_6342_; lean_object* v___x_6344_; uint8_t v_isShared_6345_; uint8_t v_isSharedCheck_6381_; 
v_numParams_6339_ = lean_ctor_get(v_toMatcherInfo_6186_, 0);
v_numDiscrs_6340_ = lean_ctor_get(v_toMatcherInfo_6186_, 1);
v_altInfos_6341_ = lean_ctor_get(v_toMatcherInfo_6186_, 2);
v_overlaps_6342_ = lean_ctor_get(v_toMatcherInfo_6186_, 5);
v_isSharedCheck_6381_ = !lean_is_exclusive(v_toMatcherInfo_6186_);
if (v_isSharedCheck_6381_ == 0)
{
lean_object* v_unused_6382_; lean_object* v_unused_6383_; 
v_unused_6382_ = lean_ctor_get(v_toMatcherInfo_6186_, 4);
lean_dec(v_unused_6382_);
v_unused_6383_ = lean_ctor_get(v_toMatcherInfo_6186_, 3);
lean_dec(v_unused_6383_);
v___x_6344_ = v_toMatcherInfo_6186_;
v_isShared_6345_ = v_isSharedCheck_6381_;
goto v_resetjp_6343_;
}
else
{
lean_inc(v_overlaps_6342_);
lean_inc(v_altInfos_6341_);
lean_inc(v_numDiscrs_6340_);
lean_inc(v_numParams_6339_);
lean_dec(v_toMatcherInfo_6186_);
v___x_6344_ = lean_box(0);
v_isShared_6345_ = v_isSharedCheck_6381_;
goto v_resetjp_6343_;
}
v_resetjp_6343_:
{
lean_object* v___x_6346_; lean_object* v___x_6347_; lean_object* v___x_6348_; lean_object* v___x_6349_; lean_object* v___x_6350_; lean_object* v___x_6351_; lean_object* v___x_6352_; lean_object* v___x_6353_; lean_object* v___x_6354_; lean_object* v___x_6356_; 
v___x_6346_ = lean_array_get_size(v_altInfos_6341_);
v___x_6347_ = lean_array_get_size(v_altInfos_6323_);
v___x_6348_ = lean_array_get_size(v___y_6316_);
v___x_6349_ = lean_array_get_size(v___y_6337_);
v___x_6350_ = l_Array_toSubarray___redArg(v_alts_6192_, v___x_6274_, v___x_6315_);
lean_inc_ref(v_altInfos_6341_);
v___x_6351_ = l_Array_toSubarray___redArg(v_altInfos_6341_, v___x_6274_, v___x_6346_);
v___x_6352_ = l_Array_toSubarray___redArg(v_altInfos_6323_, v___x_6274_, v___x_6347_);
v___x_6353_ = l_Array_toSubarray___redArg(v___y_6316_, v___x_6274_, v___x_6348_);
v___x_6354_ = l_Array_toSubarray___redArg(v___y_6337_, v___x_6274_, v___x_6349_);
if (v_isShared_6298_ == 0)
{
lean_ctor_set(v___x_6297_, 1, v___x_6354_);
lean_ctor_set(v___x_6297_, 0, v___x_6353_);
v___x_6356_ = v___x_6297_;
goto v_reusejp_6355_;
}
else
{
lean_object* v_reuseFailAlloc_6380_; 
v_reuseFailAlloc_6380_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6380_, 0, v___x_6353_);
lean_ctor_set(v_reuseFailAlloc_6380_, 1, v___x_6354_);
v___x_6356_ = v_reuseFailAlloc_6380_;
goto v_reusejp_6355_;
}
v_reusejp_6355_:
{
lean_object* v___x_6358_; 
if (v_isShared_6294_ == 0)
{
lean_ctor_set(v___x_6293_, 1, v___x_6356_);
lean_ctor_set(v___x_6293_, 0, v___x_6352_);
v___x_6358_ = v___x_6293_;
goto v_reusejp_6357_;
}
else
{
lean_object* v_reuseFailAlloc_6379_; 
v_reuseFailAlloc_6379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6379_, 0, v___x_6352_);
lean_ctor_set(v_reuseFailAlloc_6379_, 1, v___x_6356_);
v___x_6358_ = v_reuseFailAlloc_6379_;
goto v_reusejp_6357_;
}
v_reusejp_6357_:
{
lean_object* v___x_6359_; lean_object* v___x_6360_; lean_object* v___x_6361_; lean_object* v___y_6362_; uint8_t v___y_6363_; 
v___x_6359_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6359_, 0, v___x_6351_);
lean_ctor_set(v___x_6359_, 1, v___x_6358_);
v___x_6360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6360_, 0, v___x_6350_);
lean_ctor_set(v___x_6360_, 1, v___x_6359_);
v___x_6361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6361_, 0, v_remaining_x27_6275_);
lean_ctor_set(v___x_6361_, 1, v___x_6360_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg(v___x_6315_, v_onAlt_6177_, v_useSplitter_6173_, v_fst_6295_, v___y_6267_, v___x_6274_, v___x_6361_, v___y_6270_, v___y_6271_, v___y_6272_, v___y_6273_);
v___y_6362_ = _res.v0;
v___y_6363_ = _res.v1;
}
if (v___y_6363_ == 0)
{
lean_object* v_fst_6364_; lean_object* v___x_6365_; 
v_fst_6364_ = lean_ctor_get(v___y_6362_, 0);
lean_inc(v_fst_6364_);
lean_dec(v___y_6362_);
lean_inc(v___y_6273_);
lean_inc_ref(v___y_6272_);
lean_inc(v___y_6271_);
lean_inc_ref(v___y_6270_);
v___x_6365_ = lean_apply_6(v_onRemaining_6178_, v_remaining_6193_, v___y_6270_, v___y_6271_, v___y_6272_, v___y_6273_, lean_box(0));
if (lean_ptr_tag(v___x_6365_) == 0)
{
lean_object* v_a_6366_; lean_object* v_remaining_x27_6367_; lean_object* v___x_6369_; 
v_a_6366_ = lean_ctor_get(v___x_6365_, 0);
lean_inc(v_a_6366_);
lean_dec_ref_known(v___x_6365_, 1);
v_remaining_x27_6367_ = l_Array_append___redArg(v_fst_6291_, v_a_6366_);
lean_dec(v_a_6366_);
if (v_isShared_6345_ == 0)
{
lean_ctor_set(v___x_6344_, 4, v___y_6262_);
lean_ctor_set(v___x_6344_, 3, v_uElimPos_x3f_6322_);
v___x_6369_ = v___x_6344_;
goto v_reusejp_6368_;
}
else
{
lean_object* v_reuseFailAlloc_6375_; 
v_reuseFailAlloc_6375_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_6375_, 0, v_numParams_6339_);
lean_ctor_set(v_reuseFailAlloc_6375_, 1, v_numDiscrs_6340_);
lean_ctor_set(v_reuseFailAlloc_6375_, 2, v_altInfos_6341_);
lean_ctor_set(v_reuseFailAlloc_6375_, 3, v_uElimPos_x3f_6322_);
lean_ctor_set(v_reuseFailAlloc_6375_, 4, v___y_6262_);
lean_ctor_set(v_reuseFailAlloc_6375_, 5, v_overlaps_6342_);
v___x_6369_ = v_reuseFailAlloc_6375_;
goto v_reusejp_6368_;
}
v_reusejp_6368_:
{
lean_object* v___x_6370_; lean_object* v___x_6372_; 
v___x_6370_ = lean_array_mk(v_levels_6321_);
if (v_isShared_6290_ == 0)
{
lean_ctor_set(v___x_6289_, 7, v_remaining_x27_6367_);
lean_ctor_set(v___x_6289_, 6, v_fst_6364_);
lean_ctor_set(v___x_6289_, 5, v___y_6263_);
lean_ctor_set(v___x_6289_, 4, v___y_6266_);
lean_ctor_set(v___x_6289_, 3, v___y_6265_);
lean_ctor_set(v___x_6289_, 2, v___x_6370_);
lean_ctor_set(v___x_6289_, 1, v_name_6320_);
lean_ctor_set(v___x_6289_, 0, v___x_6369_);
v___x_6372_ = v___x_6289_;
goto v_reusejp_6371_;
}
else
{
lean_object* v_reuseFailAlloc_6374_; 
v_reuseFailAlloc_6374_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_6374_, 0, v___x_6369_);
lean_ctor_set(v_reuseFailAlloc_6374_, 1, v_name_6320_);
lean_ctor_set(v_reuseFailAlloc_6374_, 2, v___x_6370_);
lean_ctor_set(v_reuseFailAlloc_6374_, 3, v___y_6265_);
lean_ctor_set(v_reuseFailAlloc_6374_, 4, v___y_6266_);
lean_ctor_set(v_reuseFailAlloc_6374_, 5, v___y_6263_);
lean_ctor_set(v_reuseFailAlloc_6374_, 6, v_fst_6364_);
lean_ctor_set(v_reuseFailAlloc_6374_, 7, v_remaining_x27_6367_);
v___x_6372_ = v_reuseFailAlloc_6374_;
goto v_reusejp_6371_;
}
v_reusejp_6371_:
{
uint8_t v_tag_6373_; 
v_tag_6373_ = 0;
struct lean_results_1 _res = {v___x_6372_, v_tag_6373_};
return _res;
}
}
}
else
{
lean_object* v_a_6376_; uint8_t v_tag_6377_; 
lean_dec(v_fst_6364_);
lean_del_object(v___x_6344_);
lean_dec_ref(v_overlaps_6342_);
lean_dec_ref(v_altInfos_6341_);
lean_dec(v_numDiscrs_6340_);
lean_dec(v_numParams_6339_);
lean_dec(v_uElimPos_x3f_6322_);
lean_dec(v_levels_6321_);
lean_dec(v_name_6320_);
lean_dec(v_fst_6291_);
lean_del_object(v___x_6289_);
lean_dec_ref(v___y_6266_);
lean_dec_ref(v___y_6265_);
lean_dec_ref(v___y_6263_);
lean_dec_ref(v___y_6262_);
v_a_6376_ = lean_ctor_get(v___x_6365_, 0);
lean_inc(v_a_6376_);
lean_dec_ref_known(v___x_6365_, 1);
v_tag_6377_ = 1;
struct lean_results_1 _res = {v_a_6376_, v_tag_6377_};
return _res;
}
}
else
{
uint8_t v_tag_6378_; 
lean_del_object(v___x_6344_);
lean_dec_ref(v_overlaps_6342_);
lean_dec_ref(v_altInfos_6341_);
lean_dec(v_numDiscrs_6340_);
lean_dec(v_numParams_6339_);
lean_dec(v_uElimPos_x3f_6322_);
lean_dec(v_levels_6321_);
lean_dec(v_name_6320_);
lean_dec(v_fst_6291_);
lean_del_object(v___x_6289_);
lean_dec_ref(v___y_6266_);
lean_dec_ref(v___y_6265_);
lean_dec_ref(v___y_6263_);
lean_dec_ref(v___y_6262_);
lean_dec_ref(v_remaining_6193_);
lean_dec_ref(v_onRemaining_6178_);
v_tag_6378_ = 1;
struct lean_results_1 _res = {v___y_6362_, v_tag_6378_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_6384_; 
lean_dec_ref(v_altInfos_6323_);
lean_dec(v_uElimPos_x3f_6322_);
lean_dec(v_levels_6321_);
lean_dec(v_name_6320_);
lean_dec(v___y_6316_);
lean_del_object(v___x_6297_);
lean_dec(v_fst_6295_);
lean_del_object(v___x_6293_);
lean_dec(v_fst_6291_);
lean_del_object(v___x_6289_);
lean_dec(v___y_6267_);
lean_dec_ref(v___y_6266_);
lean_dec_ref(v___y_6265_);
lean_dec_ref(v___y_6263_);
lean_dec_ref(v___y_6262_);
lean_dec_ref(v_remaining_6193_);
lean_dec_ref(v_alts_6192_);
lean_dec_ref(v_toMatcherInfo_6186_);
lean_dec_ref(v_onRemaining_6178_);
lean_dec_ref(v_onAlt_6177_);
v_tag_6384_ = 1;
struct lean_results_1 _res = {v___y_6337_, v_tag_6384_};
return _res;
}
}
else
{
uint8_t v_tag_6385_; 
lean_dec_ref(v_aux2_6327_);
lean_dec_ref(v_altInfos_6323_);
lean_dec(v_uElimPos_x3f_6322_);
lean_dec(v_levels_6321_);
lean_dec(v_name_6320_);
lean_dec(v___y_6316_);
lean_del_object(v___x_6297_);
lean_dec(v_fst_6295_);
lean_del_object(v___x_6293_);
lean_dec(v_fst_6291_);
lean_del_object(v___x_6289_);
lean_dec(v___y_6267_);
lean_dec_ref(v___y_6266_);
lean_dec_ref(v___y_6265_);
lean_dec_ref(v___y_6263_);
lean_dec_ref(v___y_6262_);
lean_dec_ref(v_remaining_6193_);
lean_dec_ref(v_alts_6192_);
lean_dec_ref(v_toMatcherInfo_6186_);
lean_dec_ref(v_onRemaining_6178_);
lean_dec_ref(v_onAlt_6177_);
v_tag_6385_ = 1;
struct lean_results_1 _res = {v___y_6335_, v_tag_6385_};
return _res;
}
}
else
{
uint8_t v_tag_6386_; 
lean_dec(v___y_6316_);
lean_del_object(v___x_6297_);
lean_dec(v_fst_6295_);
lean_del_object(v___x_6293_);
lean_dec(v_fst_6291_);
lean_del_object(v___x_6289_);
lean_dec(v___y_6267_);
lean_dec_ref(v___y_6266_);
lean_dec_ref(v___y_6265_);
lean_dec_ref(v___y_6263_);
lean_dec_ref(v___y_6262_);
lean_dec_ref(v_remaining_6193_);
lean_dec_ref(v_alts_6192_);
lean_dec_ref(v_toMatcherInfo_6186_);
lean_dec_ref(v_onRemaining_6178_);
lean_dec_ref(v_onAlt_6177_);
v_tag_6386_ = 1;
struct lean_results_1 _res = {v___y_6318_, v_tag_6386_};
return _res;
}
}
else
{
uint8_t v_tag_6387_; 
lean_dec(v___x_6299_);
lean_del_object(v___x_6297_);
lean_dec(v_fst_6295_);
lean_del_object(v___x_6293_);
lean_dec(v_fst_6291_);
lean_del_object(v___x_6289_);
lean_dec(v___y_6267_);
lean_dec_ref(v___y_6266_);
lean_dec_ref(v___y_6265_);
lean_dec_ref(v___y_6263_);
lean_dec_ref(v___y_6262_);
lean_dec_ref(v_remaining_6193_);
lean_dec_ref(v_alts_6192_);
lean_dec(v_matcherName_6187_);
lean_dec_ref(v_toMatcherInfo_6186_);
lean_dec_ref(v_onRemaining_6178_);
lean_dec_ref(v_onAlt_6177_);
v_tag_6387_ = 1;
struct lean_results_1 _res = {v___y_6316_, v_tag_6387_};
return _res;
}
}
else
{
uint8_t v_tag_6388_; 
lean_dec_ref(v_aux1_6303_);
lean_dec(v___x_6299_);
lean_del_object(v___x_6297_);
lean_dec(v_fst_6295_);
lean_del_object(v___x_6293_);
lean_dec(v_fst_6291_);
lean_del_object(v___x_6289_);
lean_dec(v___y_6267_);
lean_dec_ref(v___y_6266_);
lean_dec_ref(v___y_6265_);
lean_dec_ref(v___y_6263_);
lean_dec_ref(v___y_6262_);
lean_dec_ref(v_remaining_6193_);
lean_dec_ref(v_alts_6192_);
lean_dec(v_matcherName_6187_);
lean_dec_ref(v_toMatcherInfo_6186_);
lean_dec_ref(v_onRemaining_6178_);
lean_dec_ref(v_onAlt_6177_);
v_tag_6388_ = 1;
struct lean_results_1 _res = {v___y_6313_, v_tag_6388_};
return _res;
}
}
}
}
}
else
{
lean_object* v_fst_6402_; lean_object* v_fst_6403_; 
lean_dec(v___y_6267_);
v_fst_6402_ = lean_ctor_get(v___y_6283_, 0);
lean_inc(v_fst_6402_);
lean_dec(v___y_6283_);
v_fst_6403_ = lean_ctor_get(v_snd_6285_, 0);
lean_inc(v_fst_6403_);
lean_dec(v_snd_6285_);
v___y_6195_ = v_remaining_x27_6275_;
v___y_6196_ = v_fst_6403_;
v___y_6197_ = v_fst_6402_;
v___y_6198_ = v_matcherLevels_6269_;
v___y_6199_ = v___y_6265_;
v___y_6200_ = v___y_6271_;
v___y_6201_ = v___y_6273_;
v___y_6202_ = v___y_6270_;
v___y_6203_ = v___y_6262_;
v___y_6204_ = v___y_6263_;
v___y_6205_ = v___x_6274_;
v___y_6206_ = v___y_6272_;
v___y_6207_ = v___y_6266_;
goto v___jp_6194_;
}
}
}
else
{
uint8_t v_tag_6404_; 
lean_dec_ref(v_matcherLevels_6269_);
lean_dec(v___y_6267_);
lean_dec_ref(v___y_6266_);
lean_dec_ref(v___y_6265_);
lean_dec_ref(v___y_6263_);
lean_dec_ref(v___y_6262_);
lean_dec_ref(v_remaining_6193_);
lean_dec_ref(v_alts_6192_);
lean_dec(v_matcherName_6187_);
lean_dec_ref(v_toMatcherInfo_6186_);
lean_dec_ref(v_onRemaining_6178_);
lean_dec_ref(v_onAlt_6177_);
lean_dec_ref(v_matcherApp_6172_);
v_tag_6404_ = 1;
struct lean_results_1 _res = {v___y_6283_, v_tag_6404_};
return _res;
}
}
v___jp_6405_:
{
size_t v_sz_6411_; size_t v___x_6412_; lean_object* v___y_6413_; uint8_t v___y_6414_; 
v_sz_6411_ = lean_array_size(v_params_6189_);
v___x_6412_ = ((size_t)0ULL);
lean_inc_ref(v_params_6189_);
lean_inc_ref(v_onParams_6175_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__7(v_onParams_6175_, v_sz_6411_, v___x_6412_, v_params_6189_, v___y_6407_, v___y_6408_, v___y_6409_, v___y_6410_);
v___y_6413_ = _res.v0;
v___y_6414_ = _res.v1;
}
if (v___y_6414_ == 0)
{
size_t v_sz_6415_; lean_object* v___y_6416_; uint8_t v___y_6417_; 
v_sz_6415_ = lean_array_size(v_discrs_6191_);
lean_inc_ref(v_discrs_6191_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__7(v_onParams_6175_, v_sz_6415_, v___x_6412_, v_discrs_6191_, v___y_6407_, v___y_6408_, v___y_6409_, v___y_6410_);
v___y_6416_ = _res.v0;
v___y_6417_ = _res.v1;
}
if (v___y_6417_ == 0)
{
lean_object* v___x_6418_; lean_object* v___x_6419_; lean_object* v___x_6420_; lean_object* v___f_6421_; uint8_t v___x_6422_; lean_object* v___y_6423_; uint8_t v___y_6424_; 
v___x_6418_ = lean_box(v_addEqualities_6174_);
v___x_6419_ = lean_box(v_isCasesOn_6260_);
v___x_6420_ = ((lean_object*)(l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___boxed__const__1));
lean_inc_ref(v_discrs_6191_);
lean_inc(v___y_6416_);
lean_inc_ref(v_toMatcherInfo_6186_);
v___f_6421_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___lam__3___boxed), 14, 7);
lean_closure_set(v___f_6421_, 0, v_onMotive_6176_);
lean_closure_set(v___f_6421_, 1, v_toMatcherInfo_6186_);
lean_closure_set(v___f_6421_, 2, v___y_6416_);
lean_closure_set(v___f_6421_, 3, v___x_6418_);
lean_closure_set(v___f_6421_, 4, v___x_6419_);
lean_closure_set(v___f_6421_, 5, v___x_6420_);
lean_closure_set(v___f_6421_, 6, v_discrs_6191_);
v___x_6422_ = 0;
lean_inc_ref(v_motive_6190_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Meta_MatcherApp_addArg_spec__1___redArg(v_motive_6190_, v___f_6421_, v___x_6422_, v___y_6407_, v___y_6408_, v___y_6409_, v___y_6410_);
v___y_6423_ = _res.v0;
v___y_6424_ = _res.v1;
}
if (v___y_6424_ == 0)
{
lean_object* v_snd_6425_; lean_object* v_snd_6426_; lean_object* v_uElimPos_x3f_6427_; 
v_snd_6425_ = lean_ctor_get(v___y_6423_, 1);
v_snd_6426_ = lean_ctor_get(v_snd_6425_, 1);
lean_inc(v_snd_6426_);
v_uElimPos_x3f_6427_ = lean_ctor_get(v_toMatcherInfo_6186_, 3);
if (!lean_is_scalar(v_uElimPos_x3f_6427_))
{
lean_object* v_fst_6431_; lean_object* v_fst_6432_; lean_object* v_fst_6433_; lean_object* v_snd_6434_; lean_object* v_val_6435_; lean_object* v___x_6436_; 
lean_inc(v_snd_6425_);
v_fst_6431_ = lean_ctor_get(v___y_6423_, 0);
lean_inc(v_fst_6431_);
lean_dec(v___y_6423_);
v_fst_6432_ = lean_ctor_get(v_snd_6425_, 0);
lean_inc(v_fst_6432_);
lean_dec(v_snd_6425_);
v_fst_6433_ = lean_ctor_get(v_snd_6426_, 0);
lean_inc(v_fst_6433_);
v_snd_6434_ = lean_ctor_get(v_snd_6426_, 1);
lean_inc(v_snd_6434_);
lean_dec(v_snd_6426_);
v_val_6435_ = lean_ctor_get(v_uElimPos_x3f_6427_, 0);
lean_inc_ref(v_matcherLevels_6188_);
v___x_6436_ = lean_array_set(v_matcherLevels_6188_, v_val_6435_, v_fst_6432_);
v___y_6262_ = v_snd_6434_;
v___y_6263_ = v___y_6416_;
v___y_6264_ = v_fst_6433_;
v___y_6265_ = v___y_6413_;
v___y_6266_ = v_fst_6431_;
v___y_6267_ = v_numDiscrEqs_6406_;
v___y_6268_ = v___x_6412_;
v_matcherLevels_6269_ = v___x_6436_;
v___y_6270_ = v___y_6407_;
v___y_6271_ = v___y_6408_;
v___y_6272_ = v___y_6409_;
v___y_6273_ = v___y_6410_;
goto v___jp_6261_;
}
else
{
lean_object* v_fst_6428_; lean_object* v_fst_6429_; lean_object* v_snd_6430_; 
v_fst_6428_ = lean_ctor_get(v___y_6423_, 0);
lean_inc(v_fst_6428_);
lean_dec(v___y_6423_);
v_fst_6429_ = lean_ctor_get(v_snd_6426_, 0);
lean_inc(v_fst_6429_);
v_snd_6430_ = lean_ctor_get(v_snd_6426_, 1);
lean_inc(v_snd_6430_);
lean_dec(v_snd_6426_);
lean_inc_ref(v_matcherLevels_6188_);
v___y_6262_ = v_snd_6430_;
v___y_6263_ = v___y_6416_;
v___y_6264_ = v_fst_6429_;
v___y_6265_ = v___y_6413_;
v___y_6266_ = v_fst_6428_;
v___y_6267_ = v_numDiscrEqs_6406_;
v___y_6268_ = v___x_6412_;
v_matcherLevels_6269_ = v_matcherLevels_6188_;
v___y_6270_ = v___y_6407_;
v___y_6271_ = v___y_6408_;
v___y_6272_ = v___y_6409_;
v___y_6273_ = v___y_6410_;
goto v___jp_6261_;
}
}
else
{
uint8_t v_tag_6437_; 
lean_dec(v___y_6416_);
lean_dec(v___y_6413_);
lean_dec(v_numDiscrEqs_6406_);
lean_dec_ref(v_remaining_6193_);
lean_dec_ref(v_alts_6192_);
lean_dec(v_matcherName_6187_);
lean_dec_ref(v_toMatcherInfo_6186_);
lean_dec_ref(v_onRemaining_6178_);
lean_dec_ref(v_onAlt_6177_);
lean_dec_ref(v_matcherApp_6172_);
v_tag_6437_ = 1;
struct lean_results_1 _res = {v___y_6423_, v_tag_6437_};
return _res;
}
}
else
{
uint8_t v_tag_6438_; 
lean_dec(v___y_6413_);
lean_dec(v_numDiscrEqs_6406_);
lean_dec_ref(v_remaining_6193_);
lean_dec_ref(v_alts_6192_);
lean_dec(v_matcherName_6187_);
lean_dec_ref(v_toMatcherInfo_6186_);
lean_dec_ref(v_onRemaining_6178_);
lean_dec_ref(v_onAlt_6177_);
lean_dec_ref(v_onMotive_6176_);
lean_dec_ref(v_matcherApp_6172_);
v_tag_6438_ = 1;
struct lean_results_1 _res = {v___y_6416_, v_tag_6438_};
return _res;
}
}
else
{
uint8_t v_tag_6439_; 
lean_dec(v_numDiscrEqs_6406_);
lean_dec_ref(v_remaining_6193_);
lean_dec_ref(v_alts_6192_);
lean_dec(v_matcherName_6187_);
lean_dec_ref(v_toMatcherInfo_6186_);
lean_dec_ref(v_onRemaining_6178_);
lean_dec_ref(v_onAlt_6177_);
lean_dec_ref(v_onMotive_6176_);
lean_dec_ref(v_onParams_6175_);
lean_dec_ref(v_matcherApp_6172_);
v_tag_6439_ = 1;
struct lean_results_1 _res = {v___y_6413_, v_tag_6439_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4___boxed(lean_object* v_matcherApp_6453_, lean_object* v_useSplitter_6454_, lean_object* v_addEqualities_6455_, lean_object* v_onParams_6456_, lean_object* v_onMotive_6457_, lean_object* v_onAlt_6458_, lean_object* v_onRemaining_6459_, lean_object* v___y_6460_, lean_object* v___y_6461_, lean_object* v___y_6462_, lean_object* v___y_6463_, lean_object* v___y_6464_){
_start:
{
uint8_t v_useSplitter_boxed_6465_; uint8_t v_addEqualities_boxed_6466_; lean_object* v_res_6467_; 
v_useSplitter_boxed_6465_ = lean_unbox(v_useSplitter_6454_);
v_addEqualities_boxed_6466_ = lean_unbox(v_addEqualities_6455_);
{
struct lean_results_1 _res = l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4(v_matcherApp_6453_, v_useSplitter_boxed_6465_, v_addEqualities_boxed_6466_, v_onParams_6456_, v_onMotive_6457_, v_onAlt_6458_, v_onRemaining_6459_, v___y_6460_, v___y_6461_, v___y_6462_, v___y_6463_);
v_res_6467_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6467_, 0, _res.v0);
}
lean_dec(v___y_6463_);
lean_dec_ref(v___y_6462_);
lean_dec(v___y_6461_);
lean_dec_ref(v___y_6460_);
return v_res_6467_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_inferMatchType(lean_object* v_matcherApp_6473_, lean_object* v_a_6474_, lean_object* v_a_6475_, lean_object* v_a_6476_, lean_object* v_a_6477_){
_start:
{
lean_object* v_toMatcherInfo_6479_; lean_object* v_matcherName_6480_; lean_object* v_matcherLevels_6481_; lean_object* v_params_6482_; lean_object* v_alts_6483_; lean_object* v_remaining_6484_; lean_object* v___f_6485_; lean_object* v___f_6486_; lean_object* v_nExtra_6487_; uint8_t v___x_6488_; lean_object* v___f_6489_; uint8_t v___x_6490_; lean_object* v___x_6491_; lean_object* v___x_6492_; lean_object* v___f_6493_; 
v_toMatcherInfo_6479_ = lean_ctor_get(v_matcherApp_6473_, 0);
v_matcherName_6480_ = lean_ctor_get(v_matcherApp_6473_, 1);
v_matcherLevels_6481_ = lean_ctor_get(v_matcherApp_6473_, 2);
v_params_6482_ = lean_ctor_get(v_matcherApp_6473_, 3);
v_alts_6483_ = lean_ctor_get(v_matcherApp_6473_, 6);
v_remaining_6484_ = lean_ctor_get(v_matcherApp_6473_, 7);
v___f_6485_ = ((lean_object*)(l_Lean_Meta_MatcherApp_inferMatchType___closed__0));
v___f_6486_ = ((lean_object*)(l_Lean_Meta_MatcherApp_inferMatchType___closed__1));
v_nExtra_6487_ = lean_array_get_size(v_remaining_6484_);
v___x_6488_ = 1;
v___f_6489_ = ((lean_object*)(l_Lean_Meta_MatcherApp_inferMatchType___closed__2));
v___x_6490_ = 0;
v___x_6491_ = lean_box(v___x_6490_);
v___x_6492_ = lean_box(v___x_6488_);
lean_inc_ref(v_matcherLevels_6481_);
lean_inc_ref(v_params_6482_);
lean_inc(v_matcherName_6480_);
lean_inc_ref(v_toMatcherInfo_6479_);
lean_inc_ref(v_matcherApp_6473_);
lean_inc_ref(v_alts_6483_);
v___f_6493_ = lean_alloc_closure((void*)(l_Lean_Meta_MatcherApp_inferMatchType___lam__3___boxed), 16, 9);
lean_closure_set(v___f_6493_, 0, v_nExtra_6487_);
lean_closure_set(v___f_6493_, 1, v___x_6491_);
lean_closure_set(v___f_6493_, 2, v___x_6492_);
lean_closure_set(v___f_6493_, 3, v_alts_6483_);
lean_closure_set(v___f_6493_, 4, v_matcherApp_6473_);
lean_closure_set(v___f_6493_, 5, v_toMatcherInfo_6479_);
lean_closure_set(v___f_6493_, 6, v_matcherName_6480_);
lean_closure_set(v___f_6493_, 7, v_params_6482_);
lean_closure_set(v___f_6493_, 8, v_matcherLevels_6481_);
return l_Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4(v_matcherApp_6473_, v___x_6488_, v___x_6490_, v___f_6485_, v___f_6493_, v___f_6489_, v___f_6486_, v_a_6474_, v_a_6475_, v_a_6476_, v_a_6477_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_inferMatchType___boxed(lean_object* v_matcherApp_6496_, lean_object* v_a_6497_, lean_object* v_a_6498_, lean_object* v_a_6499_, lean_object* v_a_6500_, lean_object* v_a_6501_){
_start:
{
lean_object* v_res_6502_; 
{
struct lean_results_1 _res = l_Lean_Meta_MatcherApp_inferMatchType(v_matcherApp_6496_, v_a_6497_, v_a_6498_, v_a_6499_, v_a_6500_);
v_res_6502_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6502_, 0, _res.v0);
}
lean_dec(v_a_6500_);
lean_dec_ref(v_a_6499_);
lean_dec(v_a_6498_);
lean_dec_ref(v_a_6497_);
return v_res_6502_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2(lean_object* v_a_6503_, lean_object* v_a_6504_, lean_object* v_inst_6505_, lean_object* v_R_6506_, lean_object* v_a_6507_, lean_object* v_b_6508_, lean_object* v_c_6509_, lean_object* v___y_6510_, lean_object* v___y_6511_, lean_object* v___y_6512_, lean_object* v___y_6513_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___redArg(v_a_6503_, v_a_6504_, v_a_6507_, v_b_6508_, v___y_6510_, v___y_6511_, v___y_6512_, v___y_6513_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2___boxed(lean_object* v_a_6517_, lean_object* v_a_6518_, lean_object* v_inst_6519_, lean_object* v_R_6520_, lean_object* v_a_6521_, lean_object* v_b_6522_, lean_object* v_c_6523_, lean_object* v___y_6524_, lean_object* v___y_6525_, lean_object* v___y_6526_, lean_object* v___y_6527_, lean_object* v___y_6528_){
_start:
{
lean_object* v_res_6529_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2(v_a_6517_, v_a_6518_, v_inst_6519_, v_R_6520_, v_a_6521_, v_b_6522_, v_c_6523_, v___y_6524_, v___y_6525_, v___y_6526_, v___y_6527_);
v_res_6529_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6529_, 0, _res.v0);
}
lean_dec(v___y_6527_);
lean_dec_ref(v___y_6526_);
lean_dec(v___y_6525_);
lean_dec_ref(v___y_6524_);
return v_res_6529_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3(lean_object* v_nExtra_6530_, lean_object* v_matcherApp_6531_, lean_object* v_as_6532_, size_t v_sz_6533_, size_t v_i_6534_, lean_object* v_bs_6535_, lean_object* v___y_6536_, lean_object* v___y_6537_, lean_object* v___y_6538_, lean_object* v___y_6539_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___redArg(v_nExtra_6530_, v_matcherApp_6531_, v_sz_6533_, v_i_6534_, v_bs_6535_, v___y_6536_, v___y_6537_, v___y_6538_, v___y_6539_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3___boxed(lean_object* v_nExtra_6543_, lean_object* v_matcherApp_6544_, lean_object* v_as_6545_, lean_object* v_sz_6546_, lean_object* v_i_6547_, lean_object* v_bs_6548_, lean_object* v___y_6549_, lean_object* v___y_6550_, lean_object* v___y_6551_, lean_object* v___y_6552_, lean_object* v___y_6553_){
_start:
{
size_t v_sz_boxed_6554_; size_t v_i_boxed_6555_; lean_object* v_res_6556_; 
v_sz_boxed_6554_ = lean_unbox_usize(v_sz_6546_);
lean_dec(v_sz_6546_);
v_i_boxed_6555_ = lean_unbox_usize(v_i_6547_);
lean_dec(v_i_6547_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_MatcherApp_inferMatchType_spec__3(v_nExtra_6543_, v_matcherApp_6544_, v_as_6545_, v_sz_boxed_6554_, v_i_boxed_6555_, v_bs_6548_, v___y_6549_, v___y_6550_, v___y_6551_, v___y_6552_);
v_res_6556_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6556_, 0, _res.v0);
}
lean_dec(v___y_6552_);
lean_dec_ref(v___y_6551_);
lean_dec(v___y_6550_);
lean_dec_ref(v___y_6549_);
lean_dec_ref(v_as_6545_);
return v_res_6556_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10(lean_object* v_00_u03b1_6557_, lean_object* v_fvars_6558_, lean_object* v_names_6559_, lean_object* v_k_6560_, lean_object* v___y_6561_, lean_object* v___y_6562_, lean_object* v___y_6563_, lean_object* v___y_6564_){
_start:
{
return l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___redArg(v_fvars_6558_, v_names_6559_, v_k_6560_, v___y_6561_, v___y_6562_, v___y_6563_, v___y_6564_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10___boxed(lean_object* v_00_u03b1_6568_, lean_object* v_fvars_6569_, lean_object* v_names_6570_, lean_object* v_k_6571_, lean_object* v___y_6572_, lean_object* v___y_6573_, lean_object* v___y_6574_, lean_object* v___y_6575_, lean_object* v___y_6576_){
_start:
{
lean_object* v_res_6577_; 
{
struct lean_results_1 _res = l_Lean_Meta_MatcherApp_withUserNames___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__10(v_00_u03b1_6568_, v_fvars_6569_, v_names_6570_, v_k_6571_, v___y_6572_, v___y_6573_, v___y_6574_, v___y_6575_);
v_res_6577_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6577_, 0, _res.v0);
}
lean_dec(v___y_6575_);
lean_dec_ref(v___y_6574_);
lean_dec(v___y_6573_);
lean_dec_ref(v___y_6572_);
lean_dec_ref(v_names_6570_);
lean_dec_ref(v_fvars_6569_);
return v_res_6577_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14(lean_object* v_00_u03b1_6578_, lean_object* v_origAltType_6579_, lean_object* v_altInfo_6580_, lean_object* v_k_6581_, lean_object* v___y_6582_, lean_object* v___y_6583_, lean_object* v___y_6584_, lean_object* v___y_6585_){
_start:
{
return l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___redArg(v_origAltType_6579_, v_altInfo_6580_, v_k_6581_, v___y_6582_, v___y_6583_, v___y_6584_, v___y_6585_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14___boxed(lean_object* v_00_u03b1_6589_, lean_object* v_origAltType_6590_, lean_object* v_altInfo_6591_, lean_object* v_k_6592_, lean_object* v___y_6593_, lean_object* v___y_6594_, lean_object* v___y_6595_, lean_object* v___y_6596_, lean_object* v___y_6597_){
_start:
{
lean_object* v_res_6598_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_MatcherApp_Transform_0__Lean_Meta_MatcherApp_forallAltTelescope_x27___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__14(v_00_u03b1_6589_, v_origAltType_6590_, v_altInfo_6591_, v_k_6592_, v___y_6593_, v___y_6594_, v___y_6595_, v___y_6596_);
v_res_6598_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6598_, 0, _res.v0);
}
lean_dec(v___y_6596_);
lean_dec_ref(v___y_6595_);
lean_dec(v___y_6594_);
lean_dec_ref(v___y_6593_);
return v_res_6598_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__16(lean_object* v_declName_6599_, lean_object* v___y_6600_, lean_object* v___y_6601_, lean_object* v___y_6602_, lean_object* v___y_6603_){
_start:
{
return l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__16___redArg(v_declName_6599_, v___y_6603_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__16___boxed(lean_object* v_declName_6607_, lean_object* v___y_6608_, lean_object* v___y_6609_, lean_object* v___y_6610_, lean_object* v___y_6611_, lean_object* v___y_6612_){
_start:
{
lean_object* v_res_6613_; 
{
struct lean_results_1 _res = l_Lean_Meta_getMatcherInfo_x3f___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__16(v_declName_6607_, v___y_6608_, v___y_6609_, v___y_6610_, v___y_6611_);
v_res_6613_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6613_, 0, _res.v0);
}
lean_dec(v___y_6611_);
lean_dec_ref(v___y_6610_);
lean_dec(v___y_6609_);
lean_dec_ref(v___y_6608_);
return v_res_6613_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3(lean_object* v_a_6614_, lean_object* v_a_6615_, lean_object* v_inst_6616_, lean_object* v_R_6617_, lean_object* v_a_6618_, lean_object* v_b_6619_, lean_object* v_c_6620_, lean_object* v___y_6621_, lean_object* v___y_6622_, lean_object* v___y_6623_, lean_object* v___y_6624_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___redArg(v_a_6614_, v_a_6615_, v_a_6618_, v_b_6619_, v___y_6621_, v___y_6622_, v___y_6623_, v___y_6624_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3___boxed(lean_object* v_a_6628_, lean_object* v_a_6629_, lean_object* v_inst_6630_, lean_object* v_R_6631_, lean_object* v_a_6632_, lean_object* v_b_6633_, lean_object* v_c_6634_, lean_object* v___y_6635_, lean_object* v___y_6636_, lean_object* v___y_6637_, lean_object* v___y_6638_, lean_object* v___y_6639_){
_start:
{
lean_object* v_res_6640_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_inferMatchType_spec__2_spec__3(v_a_6628_, v_a_6629_, v_inst_6630_, v_R_6631_, v_a_6632_, v_b_6633_, v_c_6634_, v___y_6635_, v___y_6636_, v___y_6637_, v___y_6638_);
v_res_6640_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6640_, 0, _res.v0);
}
lean_dec(v___y_6638_);
lean_dec_ref(v___y_6637_);
lean_dec(v___y_6636_);
lean_dec_ref(v___y_6635_);
return v_res_6640_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6(size_t v_sz_6641_, size_t v_i_6642_, lean_object* v_bs_6643_, lean_object* v___y_6644_, lean_object* v___y_6645_, lean_object* v___y_6646_, lean_object* v___y_6647_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6___redArg(v_sz_6641_, v_i_6642_, v_bs_6643_, v___y_6644_, v___y_6646_, v___y_6647_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6___boxed(lean_object* v_sz_6651_, lean_object* v_i_6652_, lean_object* v_bs_6653_, lean_object* v___y_6654_, lean_object* v___y_6655_, lean_object* v___y_6656_, lean_object* v___y_6657_, lean_object* v___y_6658_){
_start:
{
size_t v_sz_boxed_6659_; size_t v_i_boxed_6660_; lean_object* v_res_6661_; 
v_sz_boxed_6659_ = lean_unbox_usize(v_sz_6651_);
lean_dec(v_sz_6651_);
v_i_boxed_6660_ = lean_unbox_usize(v_i_6652_);
lean_dec(v_i_6652_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__6(v_sz_boxed_6659_, v_i_boxed_6660_, v_bs_6653_, v___y_6654_, v___y_6655_, v___y_6656_, v___y_6657_);
v_res_6661_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6661_, 0, _res.v0);
}
lean_dec(v___y_6657_);
lean_dec_ref(v___y_6656_);
lean_dec(v___y_6655_);
lean_dec_ref(v___y_6654_);
return v_res_6661_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11(lean_object* v_upperBound_6662_, lean_object* v_onAlt_6663_, lean_object* v_extraEqualities_6664_, lean_object* v_inst_6665_, lean_object* v_R_6666_, lean_object* v_a_6667_, lean_object* v_b_6668_, lean_object* v_c_6669_, lean_object* v___y_6670_, lean_object* v___y_6671_, lean_object* v___y_6672_, lean_object* v___y_6673_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___redArg(v_upperBound_6662_, v_onAlt_6663_, v_extraEqualities_6664_, v_a_6667_, v_b_6668_, v___y_6670_, v___y_6671_, v___y_6672_, v___y_6673_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11___boxed(lean_object* v_upperBound_6677_, lean_object* v_onAlt_6678_, lean_object* v_extraEqualities_6679_, lean_object* v_inst_6680_, lean_object* v_R_6681_, lean_object* v_a_6682_, lean_object* v_b_6683_, lean_object* v_c_6684_, lean_object* v___y_6685_, lean_object* v___y_6686_, lean_object* v___y_6687_, lean_object* v___y_6688_, lean_object* v___y_6689_){
_start:
{
lean_object* v_res_6690_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__11(v_upperBound_6677_, v_onAlt_6678_, v_extraEqualities_6679_, v_inst_6680_, v_R_6681_, v_a_6682_, v_b_6683_, v_c_6684_, v___y_6685_, v___y_6686_, v___y_6687_, v___y_6688_);
v_res_6690_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6690_, 0, _res.v0);
}
lean_dec(v___y_6688_);
lean_dec_ref(v___y_6687_);
lean_dec(v___y_6686_);
lean_dec_ref(v___y_6685_);
lean_dec(v_upperBound_6677_);
return v_res_6690_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15(lean_object* v_upperBound_6691_, lean_object* v_onAlt_6692_, uint8_t v_useSplitter_6693_, lean_object* v_extraEqualities_6694_, lean_object* v_numDiscrEqs_6695_, lean_object* v_inst_6696_, lean_object* v_R_6697_, lean_object* v_a_6698_, lean_object* v_b_6699_, lean_object* v_c_6700_, lean_object* v___y_6701_, lean_object* v___y_6702_, lean_object* v___y_6703_, lean_object* v___y_6704_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___redArg(v_upperBound_6691_, v_onAlt_6692_, v_useSplitter_6693_, v_extraEqualities_6694_, v_numDiscrEqs_6695_, v_a_6698_, v_b_6699_, v___y_6701_, v___y_6702_, v___y_6703_, v___y_6704_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15___boxed(lean_object* v_upperBound_6708_, lean_object* v_onAlt_6709_, lean_object* v_useSplitter_6710_, lean_object* v_extraEqualities_6711_, lean_object* v_numDiscrEqs_6712_, lean_object* v_inst_6713_, lean_object* v_R_6714_, lean_object* v_a_6715_, lean_object* v_b_6716_, lean_object* v_c_6717_, lean_object* v___y_6718_, lean_object* v___y_6719_, lean_object* v___y_6720_, lean_object* v___y_6721_, lean_object* v___y_6722_){
_start:
{
uint8_t v_useSplitter_boxed_6723_; lean_object* v_res_6724_; 
v_useSplitter_boxed_6723_ = lean_unbox(v_useSplitter_6710_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_MatcherApp_transform___at___00Lean_Meta_MatcherApp_inferMatchType_spec__4_spec__15(v_upperBound_6708_, v_onAlt_6709_, v_useSplitter_boxed_6723_, v_extraEqualities_6711_, v_numDiscrEqs_6712_, v_inst_6713_, v_R_6714_, v_a_6715_, v_b_6716_, v_c_6717_, v___y_6718_, v___y_6719_, v___y_6720_, v___y_6721_);
v_res_6724_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6724_, 0, _res.v0);
}
lean_dec(v___y_6721_);
lean_dec_ref(v___y_6720_);
lean_dec(v___y_6719_);
lean_dec_ref(v___y_6718_);
lean_dec(v_upperBound_6708_);
return v_res_6724_;
}
}
lean_object* runtime_initialize_Lean_Meta_Match_MatcherApp_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Match_MatchEqsExt(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Match_AltTelescopes(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Split(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Refl(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Match_MatcherApp_Transform(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Match_MatcherApp_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Match_MatchEqsExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Match_AltTelescopes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Split(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Refl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Match_MatcherApp_Transform(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Match_MatcherApp_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Match_MatchEqsExt(uint8_t builtin);
lean_object* initialize_Lean_Meta_Match_AltTelescopes(uint8_t builtin);
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Split(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Refl(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Match_MatcherApp_Transform(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Match_MatcherApp_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Match_MatchEqsExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Match_AltTelescopes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Split(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Refl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Match_MatcherApp_Transform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Match_MatcherApp_Transform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Match_MatcherApp_Transform(builtin);
}
#ifdef __cplusplus
}
#endif
